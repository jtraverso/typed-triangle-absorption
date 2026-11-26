# Sharp bounds for typed triangle absorbers of doubled ears

Juan Pablo Traverso Gianini

The eight declarations in [the registry comparison](comparator.doubled-ears.json) correspond to Appendix A of [the research note](https://www.alphaxiv.org/abs/2611.typed-triangle-absorbers-doubled-ears). Their proofs and finite certificates come from [the archived source revision](https://github.com/jtraverso/typed-triangle-absorption/tree/c7bae66dfd66370138d2f1a6ecc51d3aa29ea8e4). The finite examples have minima 18, 21 and 36. Section 4 of the note gives the general gluing argument.

## Lean source

The [statement file](DoubledEarsChallenge.lean) imports only Mathlib. The [solution](DoubledEarsSolution.lean) imports the proofs. Run `lake build DoubledEarsChallenge DoubledEarsSolution` and `lake comparator --config comparator.doubled-ears.json` from the repository root. The development also includes the sources for [Paper II](https://palomar-registry.org/entry.html?id=PALOMAR-2026-10-23-000013&version=1).
