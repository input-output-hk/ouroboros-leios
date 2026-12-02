{
  pkgs,
  inputs,
  system,
  lib,
  ...
}:

let

  locales = {
    LANG = "en_US.UTF-8";
    LC_ALL = "en_US.UTF-8";
    LOCALE_ARCHIVE =
      if system == "x86_64-linux" then "${pkgs.glibcLocales}/lib/locale/locale-archive" else "";
  };

  inherit (inputs.leios-spec.packages.${system})
    agdaWithPkgs
    leiosSpec
    leiosDocs
    ;

  agda-web-docs-lib = import ./agda-web-docs-lib.nix { inherit pkgs lib; };

  enhancedLeiosDocs = pkgs.stdenv.mkDerivation {
    name = "enhanced-leios-docs";
    src = leiosDocs;
    nativeBuildInputs = [ agda-web-docs-lib ];

    configFile = pkgs.writeText "agda-docs.config.json" (
      builtins.toJSON {
        backButtonUrl = "/formal-spec/";
        modules = [
          "Leios"
          "Cardano"
          "Network"
          "Ouroboros"
        ];
        githubUrl = "https://github.com/input-output-hk/ouroboros-leios-formal-spec";
      }
    );

    buildPhase = ''
      mkdir -p build
      cp -r html/* build/
      chmod -R u+w build/

      agda-docs process -i build -c $configFile
    '';

    installPhase = ''
      mkdir -p $out
      cp -r build/* $out/
    '';
  };

  # The Praos formal spec as an Agda library, built with the same toolchain
  # as the Leios spec (mirrors ouroboros-leios-formal-spec's own praosSpec
  # derivation, since this repo doesn't carry the Praos wrapper's build). agda
  # --build-library checks every module in the library, so the parts
  # leios-trace-verifier doesn't consume (yet) are dropped: the empty
  # Everything (module name clashes with iog-prelude's), the Examples
  # (unsolved holes), Protocol.TraceVerifier (sole user of the
  # agda-irrelevance dependency) and the Properties theorems (to be
  # re-included for the safety/liveness transfer work).  Its
  # `*.Properties.Ext` modules that categorical-crypto also ships (unrelated
  # modules of the same names) are renamed to `*.Properties.PraosExt`, since
  # the verifier depends on both.
  praosSpec = pkgs.agdaPackages.mkDerivation {
    inherit (locales) LANG LC_ALL LOCALE_ARCHIVE;
    pname = "praos-spec";
    version = "0.1";
    src = inputs.praos-spec-src;
    meta = { };
    libraryFile = "praos-spec.agda-lib";
    everythingFile = "src/EverythingLeios.agda";
    postPatch = ''
      sed -i '/agda-irrelevance/d' praos-spec.agda-lib
      rm -r src/Everything.agda src/Examples \
            src/Protocol/TraceVerifier.agda src/Protocol/TraceVerifier \
            src/Properties
      for m in Data.List.Properties.Ext Data.Fin.Properties.Ext \
               Relation.Binary.PropositionalEquality.Properties.Ext; do
        f=src/$(echo "$m" | tr . /).agda
        [ -f "$f" ] || continue
        mv "$f" "$(dirname "$f")/PraosExt.agda"
        re=$(echo "$m" | sed 's/\./\\./g')
        grep -rlF "$m" src | xargs -r sed -i "s/$re\b/''${m%.Ext}.PraosExt/g"
      done
      {
        echo "module EverythingLeios where"
        echo "import Protocol.Semantics"
        echo "import Protocol.Assumptions"
      } > src/EverythingLeios.agda
    '';
    buildInputs = [
      (agdaWithPkgs.withPackages (p: [
        p.standard-library
        p.standard-library-classes
        p.standard-library-meta
        p.iog-prelude
      ]))
    ];
    # Without an explicit buildPhase, agdaPackages.mkDerivation's default
    # build+cleanup hooks assume plain nixpkgs' own Agda version, which
    # doesn't match the toolchain supplied via buildInputs (leios-spec's
    # agda-nix pin) — it fails removing a stale .agdai under the wrong
    # _build/<version> path. agdaTraceParser/hsTraceParser below sidestep the
    # same mismatch by overriding buildPhase too.
    buildPhase = ''
      agda src/EverythingLeios.agda
    '';
  };

  # The Cardano formal ledger spec as an Agda library, restricted to the
  # Dijkstra era and built with the same toolchain as the Leios spec.  The
  # other eras, the Conformance modules and the top-level literate documents
  # are dropped; Dijkstra only needs Conway's TokenAlgebra.Base and .Coin.
  # The patch replaces the reflective `derive-DecEq` for NativeScript (a
  # type nested through `List NativeScript`) with a hand-written instance:
  # with our standard-library-meta the derivation exhausts any reasonable
  # heap, while the ledger's own pin derives it in seconds.
  ledgerSpec = pkgs.agdaPackages.mkDerivation {
    inherit (locales) LANG LC_ALL LOCALE_ARCHIVE;
    pname = "formal-ledger";
    version = "dijkstra-0.1";
    src = inputs.formal-ledger-src;
    meta = { };
    libraryFile = "formal-ledger.agda-lib";
    everythingFile = "src/EverythingDijkstra.agda";
    patches = [ ./formal-ledger-nativescript-deceq.patch ];
    postPatch = ''
      keep=src/Ledger/Conway/Specification/TokenAlgebra
      mkdir -p tmp-keep
      mv $keep/Base.lagda.md $keep/Coin.lagda.md tmp-keep/
      rm -r src/Ledger/Conway src/Ledger/Conway.lagda.md \
            src/Ledger/PreConway src/Ledger/PreConway.lagda.md \
            src/Ledger.lagda.md src/Ledger/Introduction.lagda.md \
            src/EssentialAgda.lagda.md
      mkdir -p $keep
      mv tmp-keep/* $keep/
      rmdir tmp-keep
      {
        echo "module EverythingDijkstra where"
        echo "import Ledger.Dijkstra.Specification"
        echo "import Ledger.Dijkstra.Foreign"
      } > src/EverythingDijkstra.agda
    '';
    buildInputs = [
      (agdaWithPkgs.withPackages (p: [
        p.standard-library
        p.standard-library-classes
        p.standard-library-meta
        p.abstract-set-theory
        p.iog-prelude
      ]))
    ];
    # See praosSpec for why buildPhase is explicit.
    buildPhase = ''
      agda src/EverythingDijkstra.agda
    '';
  };

  agdaWithDeps = agdaWithPkgs.withPackages (p: [
    p.standard-library
    p.standard-library-classes
    p.standard-library-meta
    p.abstract-set-theory
    p.agda-categories
    p.iog-prelude
    p.categorical-crypto
    leiosSpec
    praosSpec
    ledgerSpec
  ]);

  agdaTraceParser = pkgs.agdaPackages.mkDerivation {
    inherit (locales) LANG LC_ALL LOCALE_ARCHIVE;
    pname = "trace-parser";
    name = "trace-parser"; # In principle, this should have a version number.
    src = ../leios-trace-verifier;
    meta = { };
    libraryFile = "trace-parser.agda-lib";
    everythingFile = "src/trace-parser.agda";
    buildInputs = [ agdaWithDeps ];
    buildPhase = ''
      agda src/trace-parser.agda
    '';
  };

  ledgerReplayAdapters = pkgs.runCommand "leios-ledger-replay-adapters" { } ''
      upstream=${inputs.cardano-ledger-replay-src}/libs/cardano-ledger-conformance/src/Test/Cardano/Ledger/Conformance
      dst=$out/Test/Cardano/Ledger/Conformance
      mkdir -p "$dst/SpecTranslate/Dijkstra"
      cp "$upstream/SpecTranslate/Base.hs" "$upstream/SpecTranslate/Core.hs" "$dst/SpecTranslate/"
      cp "$upstream/SpecTranslate/Dijkstra/"{Base,Cert,Deleg,GovCert,Ledger,Pool,Utxo}.hs "$dst/SpecTranslate/Dijkstra/"
      cp "$upstream/Utils.hs" "$dst/"
      # Keep translation independent of upstream test runners and instances.
      substituteInPlace "$dst/SpecTranslate/Dijkstra/Ledger.hs" \
        --replace-fail 'import Test.Cardano.Ledger.Conformance (toSpecRepTuple)' \
                       'import Test.Cardano.Ledger.Conformance.SpecTranslate.Base (toSpecRepTuple)'
      substituteInPlace "$dst/SpecTranslate/Dijkstra/Base.hs" \
        --replace-fail 'import Test.Cardano.Ledger.Conway.TreeDiff (showExpr)' "" \
        --replace-fail 'import Test.Cardano.Ledger.Dijkstra.TreeDiff ()' "" \
        --replace-fail 'showExpr' 'show'
      substituteInPlace "$dst/SpecTranslate/Base.hs" "$dst/Utils.hs" \
        --replace-fail 'Test.Cardano.Ledger.TreeDiff' 'Data.TreeDiff'
      # The pinned formal ledger stores a bootstrap key hash directly.
      substituteInPlace "$dst/SpecTranslate/Core.hs" \
        --replace-fail '(Agda.KeyHashObj <$> toSpecRep (bootstrapKeyHash addr))' \
                       'toSpecRep (bootstrapKeyHash addr)'
  '';

  hsTraceParser = pkgs.agdaPackages.mkDerivation {
    inherit (locales) LANG LC_ALL LOCALE_ARCHIVE;
    pname = "trace-parser-hs";
    name = "trace-parser-hs"; # In principle, this should have a version number.
    src = ../leios-trace-verifier;
    postPatch = ''
      mkdir -p hs-src/replay-src/Test
      cp -r ${ledgerReplayAdapters}/Test/. hs-src/replay-src/Test/
    '';
    meta = { };
    libraryFile = "trace-parser.agda-lib";
    everythingFile = "src/trace-parser.agda";
    buildInputs = [ agdaWithDeps ];
    buildPhase = ''
      agda --transliterate src/trace-parser.agda -c --ghc-dont-call-ghc --compile-dir hs-src/src
    '';
    installPhase = ''
      mkdir -p $out
      cp -r hs-src $out
    '';
  };
in
{
  inherit
    leiosSpec
    praosSpec
    ledgerSpec
    ledgerReplayAdapters
    agdaWithDeps
    agdaTraceParser
    hsTraceParser
    ;
}
// lib.optionalAttrs (system != "aarch64-linux") {
  inherit leiosDocs enhancedLeiosDocs;
}
