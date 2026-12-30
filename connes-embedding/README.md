# The hyperfinite factor embeds in its ultrapower

Connes asked in 1976 whether every II₁ factor with separable predual embeds, with its trace, into an ultrapower of the
hyperfinite II₁ factor R. The answer is no. It follows from MIP* = RE (Ji, Natarajan, Vidick, Wright and Yuen), and Levene's
library proves it in Lean from the formalization of MIP* = RE by Vidick and others.

The theorem says that some factor does not have the property `TracialEmbedding`. That would also be true if nothing had it, so
[HyperfiniteEmbeds.lean](HyperfiniteEmbeds.lean) checks that something does. R embeds into its own ultrapower by constant
sequences, for every ultrafilter (`tracialEmbedding_R`).

This says nothing about the proof of the theorem. It shows only that the property is not empty.

Library: [levene-math/connes-embedding-lean](https://github.com/levene-math/connes-embedding-lean), commit `b1c4f74`, Lean
4.35.0-rc3.
