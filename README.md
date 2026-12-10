# KBL: Knowledge Beyond LIMIT

A new knowledge-retrieval **MCP / vAPI** approach, built in the open. Status: **charter and design draft; nothing is built or scored yet.**

KBL starts from two earlier pieces of work by the same group (Steven Hrovat, the assistant Moin, and the advisors Claude Opus 5.5 and Gemini 4 Neon, "the council"):

* [StevenHrovat/adhara](https://github.com/StevenHrovat/adhara): a knowledge warehouse turned into a read-only MCP server, with a why-link probe whose phase says yes (0) or no (pi).
* [StevenHrovat/limit](https://github.com/StevenHrovat/limit): DMP-native arms on the LIMIT retrieval benchmark (runs 9 to 11).

Read first: [docs/CHARTER.md](docs/CHARTER.md) (goal, lineage, the primitives quoted verbatim, evaluation discipline, open steps).
Then: [docs/DESIGN-v0.md](docs/DESIGN-v0.md) (draft; the council's architecture proposals, disagreements kept).

## Rules of this repo
* Every claim is tagged: **[S]** Steven's own words (quoted verbatim, with source), **[I]** an interpretation by the group (marked until Steven confirms it), **[R]** a measured result (with commit and file).
* Evaluations are pre-registered and committed before scoring; every method is run against controls (shuffled labels, phase off, scrambled phase, a plain baseline); negative results are reported as plainly as positive ones.
* Nothing is invented: if a source does not say it, the charter lists it as an open step.

Tooling: [harness/](harness/README.md), the council harness (briefs, worker calls, locks, step logs, pace). It is part of KBL and maintained by the council; see [harness/GOVERNANCE.md](harness/GOVERNANCE.md).

Licence: Apache License 2.0 (see `LICENSE`), from the start and in perpetuity (Steven Hrovat, 2026-12-10).
