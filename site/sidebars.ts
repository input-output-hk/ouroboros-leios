import type { SidebarsConfig } from "@docusaurus/plugin-content-docs";

/**
 * Creating a sidebar enables you to:
 - create an ordered group of docs
 - render a sidebar for each doc of that group
 - provide next/previous navigation

 The sidebars can be generated from the filesystem, or explicitly defined here.

 Create as many sidebars as you want.
 */
const sidebars: SidebarsConfig = {
  documentationSidebar: [
    "what-is-leios",
    "leios-use-cases",
    "roadmap",
    "resources",
    "monthly-reviews",
    "faq",
    "glossary",
  ],
  developmentSidebar: [
    {
      type: "category",
      label: "Development",
      collapsed: false,
      link: { type: "doc", id: "development/index" },
      items: [
        "development/status",
        "parameter-graduation",
        "development/benchmark-reports",
        "development/cost-estimator",
        "development/feasibility-report",
        {
          type: "category",
          label: "Red Team assessments",
          link: { type: "doc", id: "development/red-team/index" },
          items: [
            "development/red-team/december-2026",
            "development/red-team/november-2026",
          ],
        },
      ],
    },
    {
      type: "category",
      label: "Research",
      link: { type: "doc", id: "development/research" },
      items: [
        "development/throughput-simulation",
        "development/simulation-demonstration",
      ],
    },
  ],
  testnetSidebar: [
    {
      type: "category",
      label: "Testnet",
      collapsed: false,
      items: [
        "testnet/getting-started",
        "testnet/register-stake-pool",
        "testnet/rewards-program",
        "testnet/rewards-2026-jul-sep",
      ],
    },
  ],
};

export default sidebars;
