# Follow-ups to the formal proof of VP ≠ VNP

Anthropic's formalization of "VP ≠ VNP over every field" proves that every field falls into at least one of two cases, *flat*
or *contracting* (`Paper.thm_alt`), and treats each separately. Both are statements about *prices*, a class of metrics defined
from the spectral points of tensors over the field. A field is flat if every finite set of points in a Euclidean space, with
its distances, is a price.

These files are about which case occurs. The theorem VP ≠ VNP does not depend on them.

## [FieldRestriction.lean](FieldRestriction.lean): changing the field

| result, for a field homomorphism k → K | Lean |
|---|---|
| Every price over K is a price over k. | `Nc.Price.IsPrice.restrict` |
| If K is flat, so is k. If k is contracting, so is K. | `Paper.Flat.restrict`, `Paper.Contracting.lift` |
| If ℚ is contracting, so is every field of characteristic 0. If ℤ/p is, so is every field of characteristic p. | `Paper.Contracting.of_rat`, `Paper.Contracting.of_zmod` |

## [SqrtRank.lean](SqrtRank.lean): one metric decides the contracting case

| result | Lean |
|---|---|
| A field is *not* contracting if and only if √rank(a − b) is a price on the μ × μ matrices over 𝔽₂ for every μ ≥ 2. | `Paper.not_contracting_iff_sqrtRk` |

Whether it is a price, over any field, is not decided here.

## [EuclideanBridge.lean](EuclideanBridge.lean): two formalizations compared

OpenAI's library treats the same subject with its own definitions. This file writes OpenAI's operations on Anthropic's tensors
and compares them.

| result | Lean |
|---|---|
| The products, units and groupings agree by definition. The restriction orders are equivalent. | `Ov.Ten.omul_eq_mul`, `Ov.Ten.oone_eq_one`, `Ov.Ten.ogroup_eq_push`, `Ov.Ten.restr_iff_isRestriction` |
| Every spectral point with OpenAI's properties is one of Anthropic's. | `Ov.StrassenPoint.toSpec` |
| If every finite Euclidean configuration over K carries such a point, K is flat. | `Paper.flat_of_euclideanStrassenFlats` |
| The 4-cycle is a sum of two prices and is not a price, over any field. | `Paper.not_isPrice_c4`, `Paper.prices_not_add_closed` |

**What is left open.** OpenAI's library has a theorem that should supply the hypothesis of the third row for every field
(`UnboundedPrimeFieldFlats.all_dimensions`). That step is not proved here, because the two libraries need different versions of
Lean. So this file does not prove that every field is flat.

## [PadicEmbedding.lean](PadicEmbedding.lean): ℚ_p inside ℂ

The field ℚ_p embeds in ℂ (`PadicEmbedding.nonempty_ringHom`), and no embedding is continuous (`PadicEmbedding.not_continuous`).
So results that depend only on the field pass between the two, and results about norms or limits do not. This file uses only
Mathlib.

Library: [anthropics/formal-math](https://github.com/anthropics/formal-math), folder `vp-vnp`, commit `11b6c7e`, Lean 4.33.1.
Part 1 of `EuclideanBridge.lean` is copied from [openai/math](https://github.com/openai/math), commit `3344da5`, with the
changes listed at the top of the file.
