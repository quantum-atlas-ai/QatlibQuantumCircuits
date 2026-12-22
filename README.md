<div align="center">

# Qatlib · Quantum circuits and compilation

[简体中文](README.zh.md) · [Papers](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumCircuits) · [Findings](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumCircuits&tab=errata) · [Dependencies & builds](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?tab=build) · [Apache-2.0](LICENSE) · [NOTICE](NOTICE)

</div>

> [!WARNING]
> **Rapid development · Unstable.** Changes land on `main` after local checks and claim review. Repository-wide checks may still be running. Module paths, theorem statements and coverage can change. Pin a verified commit for reproducible work.

How much error does an approximate phase gate introduce when it is controlled? This library studies gate synthesis, connectivity constraints and the correctness of circuit transformations.

The [paper index](metadata/papers.json) links each record to its source edition, Lean declarations and proof coverage. Check the hypotheses and remaining gaps before reusing a result.

## Using this library

Install [elan](https://github.com/leanprover/elan), then clone the repository and enter its root directory.

```sh
git clone https://github.com/quantum-atlas-ai/QatlibQuantumCircuits.git
cd QatlibQuantumCircuits
```

The [toolchain](lean-toolchain) selects Lean 4.35.0. [Qatlib v2026.12.13](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.13) is the only direct [Lake dependency](lakefile.toml). You can build this library without cloning other domain repositories.

If the zero-ancilla amplitude approximates a unit phase within ε, the squared output error of the controlled preparation is at most ε² + 2ε under the stated norm bounds.

```lean
import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError

#check QatlibQuantumCircuits.AncillaCT12.controlled_error
```

[Theorem source](QatlibQuantumCircuits/Papers/AncillaCT12/ControlledError.lean)

The [bit-flip example](QatlibQuantumCircuits/Papers/SpinOrbit20/BitFlipChannel.lean) also illustrates a convention change. The optical model takes the flip probability, while the shared channel takes the probability of leaving the bit unchanged.

To build just this module, inspect its dependencies, fetch the required cache entries and then run Lake.

```sh
python3 -B scripts/check.py plan --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
python3 -B scripts/check.py cache --target QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
lake build +QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
```

## Papers and findings

We select mathematical results that the authors explicitly present as their own in the fixed edition, including clear unnumbered results. Each claim and each applicable dimension must be traceable to that text. We exclude background citations, passing references to applications, numerical trends and conclusions inferred by readers. Reviews, tutorials and textbooks help us locate primary sources.

**Checking the paper itself is a core task.** We test assumptions, proof steps and boundary cases. When a claim fails, we record the source location, affected claims, counterexample or derivation and any verified correction in the paper’s `errata`. A proof gap alone does not refute a claim.

We grade each claim and the paper before integration. We aim for A (full coverage). B and C identify partial results and their limits. D marks an unproved target and cannot count as a delivered proof. We check historical D grades against the source first. We report scope corrections, new proofs, counterexamples and corrected theorems separately.

Each [paper record](metadata/papers) stores findings in `errata`. The record distinguishes confirmed defects, documented observations and cases where review found no defect. [Open an issue](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/issues/new) with the source edition, page or equation, and supporting evidence.

### Source editions

With Python 3.11 or later, list the default selection from the [source list](workflow/batch-roster.json) before downloading. The downloader checks the local cache first. If available, it tries `qatlas parser`, then falls back to the recorded arXiv URL. Every PDF must match the recorded SHA-256 digest. Use `--batch 2` to select another batch.

```sh
python3 -B scripts/fetch_papers.py --list
python3 -B scripts/fetch_papers.py --download ../QatlibQuantumCircuits-papers
```

## Versions and paper browser

The [paper browser](https://quantum-atlas-ai.github.io/qatlib/en/papers.html?repo=QatlibQuantumCircuits) indexes papers, theorems and findings from this repository’s latest [`vYYYY.M.N` tag](https://github.com/quantum-atlas-ai/QatlibQuantumCircuits/tags). Each repository increments `N` independently within a UTC month. Pin a tag or commit for reuse. The `main` branch may contain newer work.

Paper-specific theorems live under `QatlibQuantumCircuits/Papers/<PaperId>/`. Shared interfaces belong in `Concepts/` or `Foundations/` as needed. Each [Metadata v4 paper record](metadata/papers) links the original claims, Lean declarations and findings. See the [maintenance guide](.agents/skills/qatlib-paper-library/SKILL.md).

Transferred modules preserve existing declaration names where possible. Import the local module path and use the exact theorem name shown in the paper browser. Some declarations retain the `Qatlib.Papers.` prefix.

## Verification

The [version record](workflow/baseline.json) pairs [Qatlib v2026.12.13](https://github.com/quantum-atlas-ai/qatlib/releases/tag/v2026.12.13) with [Metadata v2026.12.13](https://github.com/quantum-atlas-ai/qatlib-metadata/releases/tag/v2026.12.13). The [Lake manifest](lake-manifest.json) fixes transitive dependencies.

Two independent workflows run on relevant changes to `main` or on manual dispatch. [Metadata validation](.github/workflows/verify.yml) checks records against the pinned schemas and verifies indexes and browser data. Metadata-only changes require no compilation. [Lean verification](.github/workflows/lean.yml) builds the theorem library once and reuses its artifacts to audit transitive axioms. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

With the same toolchain and dependency lock, main builds can reuse a prior successful library build. Lake checks the traces and rebuilds stale modules. Run the Lean workflow manually to rebuild this library from the pinned upstream caches.

Use Python 3.11 or later with `jsonschema>=4.18,<5` and set `METADATA_CHECKOUT` to a local checkout of the Metadata version above. Run the checks you need.

```sh
python3 -B scripts/check_metadata.py --reference "$METADATA_CHECKOUT"
```

```sh
python3 -B scripts/check.py lint
python3 -B scripts/check.py cache
lake build
python3 -B scripts/check.py audit
```

[Qatlib](https://github.com/quantum-atlas-ai/qatlib) · [Metadata v4](metadata/manifest.json) · [Optional certificates](https://github.com/quantum-atlas-ai/qatlib-certificates)
