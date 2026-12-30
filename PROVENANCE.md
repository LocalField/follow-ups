# Provenance

I directed the research and design of the project with the help of various AI systems for drafting, design,
implementation, critique, and proof building, with Claude AI as the main assistant.

— Brody

The proofs are checked by the Lean kernel, inside the libraries they are written for. `check.sh` repeats that check and the
axiom audit.

## Source of the files

The files come from private working folders, and the development history is not included. The comments were rewritten for this
release. The code is unchanged.

| file | commit of the working folder |
|---|---|
| `hirschman-beckner/EntropicUncertainty.lean` | `06a6c30` |
| `vp-vnp/*.lean` | `c4c2c5d` |
| `vaught/PerfectSet.lean` | `ce29b21` |
| `bombieri-lang/LangProperClosed.lean` | `2271091` |
| `connes-embedding/HyperfiniteEmbeds.lean` | `2460476` |

Part 1 of `vp-vnp/EuclideanBridge.lean` is copied from [openai/math](https://github.com/openai/math) (Apache-2.0). See
[NOTICE](NOTICE).
