# Strong Bombieri–Lang, with the exceptional set made explicit

The strong Bombieri–Lang conjecture says that a variety X of general type over a number field has a proper closed subset Z such
that, over every finite extension, only finitely many rational points lie outside Z.

OpenAI's library has a proof of the conjecture, in two theorems:

- `strong_bombieri_lang`: only finitely many points lie outside a set `E`. If `E` were all of X, this would say nothing.
- `geometric_and_arithmetic_setup`: among other things, `E` is closed and is not all of X.

[LangProperClosed.lean](LangProperClosed.lean) combines them. `lang_proper_closed` is the usual statement, for finitely generated
fields of characteristic 0.

**What it rests on.** Both of OpenAI's theorems. The first is one of the statements the library sets out for independent
checking. The second is not, and we have not reviewed its wording in full. The manuscript behind them has not been refereed.

**What it leaves out.** A bound on the number of points, and a proof that any particular variety satisfies the hypothesis.

Library: [openai/math](https://github.com/openai/math), folder `lean`, commit `d8a83e95f`, Lean 4.34.1.
