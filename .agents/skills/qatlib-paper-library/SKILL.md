---
name: qatlib-paper-library
description: Maintain a Qatlib domain theorem library, review source claims and errata, and publish versioned Metadata for the paper browser.
---

# Domain theorem library

Use the repository root as the working directory. Read `AGENTS.md` and either README for the exact build commands and the link to this library's paper page.

1. Check `workflow/baseline.json`, `lean-toolchain` and the Lake lock. Depend directly on Qatlib alone. Use the library name in `lakefile.toml` as the module root. Put source-specific results in `<Root>/Papers/<PaperId>/`. Reserve `Concepts` and `Foundations` for reusable interfaces. Use precise imports and update the root module.
2. Register only mathematical results the authors explicitly present as their own, including clear unnumbered results. Locate each Claim and each applicable dimension in the fixed edition. Exclude passing mentions, background citations, numerical trends and inferences the authors never assert. Keep auxiliary lemmas in the proof. Recheck old D grades against the source before proving anything. Preserve earlier reviews and count scope corrections separately from new proofs. Check assumptions, quantifiers and edge cases. Record counterexamples, evidence and verified repairs in `metadata/papers/<PaperId>.json` under `errata`. Keep the original claim intact.
3. Compile the affected modules locally. Grade each Claim and the paper before pushing. Aim for A. Bound partial results explicitly and leave open obligations visible. An unproved target earns no proof credit. Findings can ship separately. Maintain the four coverage dimensions, compiled declaration links and the exact source revision in Metadata v4. Regenerate indexes and reader files from their inputs.
4. Push local progress to `main`. Check Metadata against its schema, compile the library and audit transitive axioms. No consumer harness is required. Fix failures directly on the main branch before tagging.
5. Tag a verified, nonempty snapshot `vYYYY.M.N` using the UTC year, month and the next positive sequence number for this repository. Never retarget a published tag. The [paper browser](https://quantum-atlas-ai.github.io/qatlib/en/papers.html) resolves the newest stable tag to an immutable commit. Check the repository filter, counts, one declaration, and any findings after the index refresh.
