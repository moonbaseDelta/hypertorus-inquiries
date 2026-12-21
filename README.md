# Hypertorus Inquiries
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25280820.svg)](https://doi.org/10.5281/zenodo.25280820)
![License: GPL v3](https://img.shields.io/badge/license-GNU/GPLv3-blue) 



[Русская версия](README.ru.md)


## Status

This project is actively evolving and being refactored into a cleaner, reader-friendly form. The code inside `lean4-raw-workbench/` is a raw, "as-is" snapshot of mathematical explorations (written in standalone Lean 4 using only `Init`, with zero external dependencies and zero `sorry`s).

It started as a hands-on exercise to test Lean 4's capabilities for formalizing some of my older notes, which corresponds to the code and examples in `p01__Graph1_Binary`, `Graph2_Towers`, and `p04__Graph3_Ternary`. From there, the project took a fairly spontaneous yet productive turn. In its current state, the codebase can be read chronologically by following the `import` order and the example outputs in `Main.lean`, with the core results consolidated in the `s00__MembraneClaim` directory.

#### doc-gen4 can be found here: https://moonbasedelta.github.io/hypertorus-inquiries



Going forward, the codebase and results will be cleaned up into a clear structure, extracted into isolated data-type definitions, and packaged as Rust and Python libraries accompanied by a lightweight frontend for visually exploring these systems and objects.

> **Note:** This repository does not claim proofs of open number-theoretic conjectures in discrete natural numbers ($\mathbb{N}$); it focuses on structural properties and projection geometry within the projective (or modular) framework.


## Quickstart
```bash
cd lean4-raw-workbench
lake build Main
```

## Plans

- Refactoring and modularizing the Lean 4 codebase.
- Extracting computational routines into Rust and Python libraries.
- Building interactive browser-based visualizations.
- Writing human-readable overviews and diagrams in Typst (RU / EN).

## Collaboration & Media
Contributions, code reviews, and joint work on refactoring the base framework are welcome. Derivative articles, reviews, and videos based on this repository are permitted provided proper attribution is given (CITATION.cff, NOTICE) and the author is contacted beforehand for context.


## Visual Preview

![54-node p-adic structure transition map](assets/projection-transitions-54.webp)
*Example of preserving $p$-adic object invariants across structural basis transformations (54-node projection lattice).*



## License & Citation
Author: Vadim třetí (hogweed1 / GitHub: moonbaseDelta).
This codebase is licensed under the GNU General Public License v3.0 (LICENSE). See NOTICE for additional terms and scope of rights, and CITATION.cff for citation metadata.


