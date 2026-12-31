# Contributing

Read the [working guidance](../../AGENTS.md) and [provenance](../../PROVENANCE.md).
This project is independent of the book projects. Keep the committed Lean and Mathlib
`v4.34.0` pins, transitive revisions, compiler options and standard Mathlib linters.

Check the published article by page and result before changing a statement. In particular,
keep zero-weight atoms, the prior's support, and the two maximizations at Receiver ties
explicit. Document any changed scope or convention in [the source map](docs/source-map.md)
and [corrections](docs/corrections.md). Update the root imports, proof manifest, library
map and audited counts when the library changes.

Search the pinned Mathlib first. Use focused imports, document public results, and include
the Apache header and module documentation in each Lean file. Use UTF-8, LF and at most
100 characters per line. Keep the verifier and its failure-path tests unchanged. Proof
placeholders, custom axioms, `unsafe` shortcuts and `native_decide` are prohibited.

Run `lake build BayesianPersuasion.ModuleName` while developing. From this directory,
check the final snapshot with

```sh
lake build
python3 -m unittest discover -s scripts -p 'test_*.py' -v
python3 scripts/verify.py
```

The verifier rejects warnings and checks the transitive axioms of all inventoried
declarations against `propext`, `Classical.choice` and `Quot.sound`. Report what you
checked and distinguish this audit from source review.

Contribute only material you may release under Apache 2.0. Preserve third-party notices
and disclose AI assistance. Record reusable mathematical candidates and the prior-art
search in [UPSTREAM.md](../../UPSTREAM.md).
