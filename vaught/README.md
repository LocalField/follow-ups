# What the perfect-set property says

Vaught's conjecture says that a complete first-order theory in a countable language has either countably many countable models
up to isomorphism, or continuum many. In 2026 Conant, Freitag, Harrison-Trainor and Terry gave a counterexample: a theory with
exactly ℵ₁ models and no perfect set of pairwise non-isomorphic ones. It comes with a Lean proof, which builds on that of
Ackerman, Freer and Knight.

The statement depends on the definition of `HasPerfectSet`. [PerfectSet.lean](PerfectSet.lean) checks that definition.

| result | Lean |
|---|---|
| For a countable language, `HasPerfectSet` holds exactly when there is a continuous family of pairwise non-isomorphic models indexed by the Cantor space. | `hasPerfectSet_of_cantorFamily`, `cantorFamily_of_hasPerfectSet` |
| If it holds, there are exactly 2^ℵ₀ models up to isomorphism. The continuum hypothesis is not used. | `card_isoClasses_eq_of_hasPerfectSet` |
| So the perfect-set form of the conjecture implies the form that counts models. | `statement_imp_cardinal` |
| It can hold: the empty theory in countably many unary predicates. | `witness_W0` |
| It can fail: the empty theory in the empty language. | `witness_fail` |

**What it leaves out.** The theory in the fourth row is not complete, and a complete example is not given. The proof of the
counterexample itself is not examined here.

Library: [MatthewHT/Vaughts-conjecture](https://github.com/MatthewHT/Vaughts-conjecture), commit `7caf260`, Lean 4.36.0.
