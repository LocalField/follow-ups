# follow-ups

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25819277.svg)](https://doi.org/10.5281/zenodo.25819277)

Short Lean 4 proofs that build on other people's formalizations. Some prove a consequence. Others test whether a definition
in a large, new library means what it should.

Each folder works with one library, at one commit. None of these libraries is ours, and none is changed.

| folder | library | what is proved here |
|---|---|---|
| [hirschman-beckner](hirschman-beckner/) | [PaperLib](https://github.com/google-deepmind/formal-papers) (Google DeepMind) | The sharp entropic uncertainty inequality on ℝ, for Schwartz functions. |
| [vp-vnp](vp-vnp/) | [formal-math](https://github.com/anthropics/formal-math) (Anthropic) | How the two cases of the proof of VP ≠ VNP depend on the field, an exact test for one of them, and a comparison with OpenAI's definitions. |
| [vaught](vaught/) | [Vaughts-conjecture](https://github.com/MatthewHT/Vaughts-conjecture) (Conant, Freitag, Harrison-Trainor, Terry) | The library's perfect-set property is the usual one. It can hold, and it can fail. |
| [bombieri-lang](bombieri-lang/) | [openai/math](https://github.com/openai/math) (OpenAI) | The usual form of strong Bombieri–Lang, from two theorems of the library. |
| [connes-embedding](connes-embedding/) | [connes-embedding-lean](https://github.com/levene-math/connes-embedding-lean) (Levene) | The hyperfinite II₁ factor has the embedding property that the library's counterexample lacks. |

8 files, about 1,900 lines. No `sorry`, and no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, in our files and in
everything they use.

**What that does and doesn't mean.** Lean has checked every step down to the axioms. It has not checked that the libraries'
definitions say what their names suggest. Most of these libraries are recent, and much of their code was written by AI
systems. Each folder's README says which definitions its result rests on.

## Check them

```
./check.sh vaught     # one folder
./check.sh            # all of them
```

The script fetches the library at the right commit, builds the part we import, checks our files, and checks their axioms. It
needs `git` and [elan](https://github.com/leanprover/elan). Every library brings its own Mathlib, about 7 GB each, and OpenAI's
takes much longer to build than the others. That is also why there is no CI here.

## License

Apache-2.0. One file contains code copied from openai/math under the same license: see [NOTICE](NOTICE).
[PROVENANCE.md](PROVENANCE.md) says how this was made.

To cite it: [CITATION.cff](CITATION.cff), DOI [10.5281/zenodo.25819277](https://doi.org/10.5281/zenodo.25819277) (all versions) or
[10.5281/zenodo.25819278](https://doi.org/10.5281/zenodo.25819278) (v0.1.0).
