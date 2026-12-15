# Counterexamples to Ulyanov’s conjecture on bicritical snarks

Rodrigue ROLAND
https://orcid.org/0009-0007-1319-7083

For each abelian group of order four, Ulyanov asked whether nonzero edge labels on a bicritical snark can realise every zero-sum vertex demand except the identically zero demand. A single hypohamiltonian snark on 66 vertices gives a negative answer for each group. The two impossible demands have the same support of size 16. On type 1 generalised Blanuša snarks the fraction of zero-sum demands that can be realised tends to zero as the order increases.

[Read the three-page preprint](Ulyanov_counterexamples.pdf) · [Lean certificates](lean/README.txt) · [Problem 7.1](https://arxiv.org/pdf/2511.02892#page=8)

From the lean directory, run `python verify.py` with Lean 4.36.0. The file Ulyanov.lean alone proves the counterexample. For the infinite family the correspondence between the different models is explained in the certificate guide.

To build the article with Typst 0.15.1, run `typst compile --ignore-system-fonts article.typ Ulyanov_counterexamples.pdf`.

OpenAI’s Codex assisted in finding the counterexamples, developing the proofs, drafting the manuscript and writing the Lean formalisation.

[Zenodo preprint and Lean archive](https://doi.org/10.5281/zenodo.25232883) · DOI 10.5281/zenodo.25232883
