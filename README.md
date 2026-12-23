# No single band takes the torus knot T(2,9) to its mirror image

Lean 4 proof of the order-nine case of [Chirally cosmetic bandings of two-strand torus links](https://hexagonmath.org/2612.06010v1) by [Mohan Kolli](https://orcid.org/0009-0008-0270-2045). Version 2.0.0.

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml) · Lean 4.37.0 · Mathlib and Tau Ceti as pinned in [lake-manifest.json](lake-manifest.json) · [Apache License 2.0](LICENSE)

A band attached to a knot is an embedded square that meets the knot exactly in two opposite edges. The band move deletes these two edges and adds the other two. Smoothing a crossing of a diagram is a band move. Which knots can be turned into their mirror image by one such move?

For $T(2,m)$ with odd $m>1$, [Moore and Vazquez](https://arxiv.org/abs/1806.02440) showed that among square-free $m$ only $m=5$ is possible. [Livingston](https://arxiv.org/abs/1809.07619) showed that only $m=5$ and $m=9$ are possible for any $m$, and wrote that the case of $T(2,9)$ is unknown. For $m=5$ there is a band, found by [Zeković](https://doi.org/10.2298/YJOR131210044Z). Here Lean proves that there is none for $m=9$.

Two earlier claims that $T(2,9)$ has no such band do not stand. [J. Yang](https://arxiv.org/abs/2108.06199) withdrew the paper in April 2025, and the [errata](https://arxiv.org/abs/2311.08676v2) to [T. Ito's article](https://doi.org/10.1090/proc/16964) say that its Theorem 2, on which the claim rests, is invalid. Neither is used here. Web searches on 22 December 2026 found no other proof. No specialist has checked whether the result is new.

## The statements

The theorems are in the namespace `ChiralBand`.

| Lean | Statement |
| --- | --- |
| `not_convertible_nine` | Let $K'$ be a smooth knot in $\mathbb R^3$ that is ambient isotopic to $T(2,9)$, and let $b$ be a smooth band attached to $K'$. Then the result of the band move is not ambient isotopic to $T(2,-9)$. |
| `not_convertible_neg_nine` | The same with $T(2,9)$ and $T(2,-9)$ exchanged. |
| `isSmoothKnot_torusKnot` | For odd $m$ the set `torusKnot m` is a smooth knot. |
| `torusKnot_neg` | `torusKnot (-m)` is the reflection of `torusKnot m` in the plane $z=0$. |
| `ambientIsotopic_equivalence` | Ambient isotopy is an equivalence relation. |
| `exists_band` | There is a smooth knot with a band attached to it. |

The last four are checks of the definitions. The definitions themselves come from the [formal statement of this problem](https://lefttosolve.com/p/arxiv-1809.07619) at Left to Solve, written by @myonlinecode1988. They are unchanged except for the namespace and the added word `noncomputable` before `torusKnot`. [Challenge.lean](Challenge.lean) explains how they model the question: knots are unoriented subsets of $\mathbb R^3$, isotopies are continuous families of homeomorphisms that start at the identity, and the band may have any number of half twists.

## What is not formalized

- The band for $T(2,5)$, and the theorems of Livingston, of Moore and Vazquez and of [Wu and Yang](https://arxiv.org/abs/2504.02325) on the other $m$. With them, $T(2,5)$ is the only knot $T(2,m)$, $m>1$, with such a band.
- The remark that smoothing a crossing is a band move, and the passage between $\mathbb R^3$ and $S^3$.
- Theorem 2 of the paper, which classifies distance-one surgeries between certain lens spaces, and its corollary for all links $T(2,n)$. The two arguments of the paper for order nine, one with a branched cover and one with rho invariants, are not formalized either. The Lean proof is a third one, outlined in the last section of the paper.

## How the proof goes

Suppose there is such a band.

1. **The cobordism.** Three-space with a point at infinity is the three-sphere. Its double covers branched along the two knots are lens spaces of order nine. The band gives a four-dimensional cobordism between them, and its fundamental group maps onto a group of order three. This defines a threefold cyclic cover of the cobordism.
2. **Closing the ends.** Both ends are closed by pieces over which the cover extends as a cyclic cover without branching. The result is a closed oriented topological four-manifold $M$ with a free threefold cover $M'$. This works because nine is divisible by the square of three. It fails for $T(2,5)$ and cyclic covers of degree five, because 25 does not divide 5. The charts of $M$ are `manifoldStep` in [JointWitness.lean](ChiralBand/Joint/JointWitness.lean).
3. **The bound.** Counting ranks and signs of the intersection forms gives $8\le3\sigma(M)-\sigma(M')\le16$. This is `forced_gap` in [LinkSignature.lean](ChiralBand/Joint/LinkSignature.lean).
4. **The signature law.** For a finite cover of a closed oriented manifold the signature is multiplicative, $\sigma(M')=3\sigma(M)$. This is `capped_law` in [End.lean](ChiralBand/Law/End.lean), and it contradicts step 3.

Steps 1 to 3 are in [ChiralBand/Joint](ChiralBand/Joint). For closed topological manifolds the signature law is known ([Ranicki](https://webhomes.maths.ed.ac.uk/~v1ranick/books/topman.pdf#page=254), Proposition 22.26(ii)), but it is not in Mathlib. The modules in [ChiralBand/Law](ChiralBand/Law) prove it for a class of covers that contains the one above. `Side.law` in [HoleStep.lean](ChiralBand/Law/HoleStep.lean) is the general form. The manifold is cut by a wall. The cover is trivial over one side, and on the other side there are two equivariant complex functions $z$ and $w$ whose common zeros are nondegenerate. Near the other zeros of $z$ the quotient $z/w$ is a submersion, and near those on the wall it does not change under the reflection in the wall. For $M$ and $M'$ these conditions are proved in [Stage.lean](ChiralBand/Law/Stage.lean) (`stage`), [Slab.lean](ChiralBand/Law/Slab.lean) (`wall`) and [Fits.lean](ChiralBand/Law/Fits.lean) (`local_side`, `sheets`). The law is proved as follows.

1. The common zeros are moved across the wall one at a time, until none is left (`Side.step`).
2. A closed manifold $K$ is glued from the part of the cover over the side with the functions and three mirror copies of that side. $K$ folds onto that side, and the cover is pulled back along the fold. The law for this cover of $K$ gives the law for the original cover ([FoldLaw.lean](ChiralBand/Law/FoldLaw.lean)).
3. Now $z=0$ is a framed surface in $K$. Three copies of $K$ are joined along it with a twist given by the direction of $w^3$. The joined manifold has three times the signature of $K$, and the same holds for the covers ([Join.lean](ChiralBand/Law/Join.lean), [JoinLaw.lean](ChiralBand/Law/JoinLaw.lean)).
4. The cover of the joined manifold is pulled back from cubing on a circle ([DuoLaw.lean](ChiralBand/Law/DuoLaw.lean)). For such covers the law follows by cutting along a level set ([CircleLaw.lean](ChiralBand/Law/CircleLaw.lean)).

The additivity of the signature under gluing comes from Poincaré duality on open sets ([OpenDuality.lean](ChiralBand/Law/OpenDuality.lean), [NovikovCore.lean](ChiralBand/Law/NovikovCore.lean)). The modules in `ChiralBand/Law` take cohomology, cap products and Poincaré duality from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The modules in `ChiralBand/Joint` use their own cap product on Mathlib's singular chains, and [Compare.lean](ChiralBand/Law/Compare.lean) proves that the two agree.

## Points to check first

1. **The statement.** The definitions in [Challenge.lean](Challenge.lean) take up about 60 lines.
2. **Where nine enters.** $T(2,5)$ has a band to its mirror image, so the proof must fail for five. For a prime $p$, a connected $p$-fold cyclic cover of the lens space $L(n,1)$ extends to an unbranched cyclic cover of a compact oriented filling only if $p^2$ divides $n$. [PlugCover.lean](ChiralBand/Joint/PlugCover.lean) (`orbit`) uses this for $n=9$ and $p=3$ in the form $(g^3)^3=1$.
3. **The two uses of `signature`.** `forced_gap` and `capped_law` must speak about the same manifold, cover and class in $H_4$, and this class must not be zero.

## Check the proof

On Linux with bubblewrap, Python 3 and [elan](https://github.com/leanprover/elan):

```sh
scripts/verify.sh
```

The [script](scripts/verify.sh) runs Comparator with the Lean kernel, NanoDa and con-ron. It compiles the parts of Tau Ceti that are needed and about 500 modules of this project, which takes about half an hour on four cores. For a plain build use `lake exe cache get` and `lake build`. The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` and no `native_decide`.

## Earlier versions

[Version 1.0.0](https://doi.org/10.5281/zenodo.25529011) is the same proof for Lean 4.33.1, with 297 files adapted from Tau Ceti and a newer Mathlib. A single-file form was submitted to Left to Solve as [pull request 335226](https://github.com/lefttosolve2/open-math-agents/pull/335226). Version 2.0.0 uses these libraries as dependencies, leaves out what the proof does not need, and adds the mirrored statement and the checks of the definitions.

## Who did what

Mohan Kolli directed the work and is responsible for this repository. AI systems wrote the proofs and the text. OpenAI Codex generated the first version of the modules in `ChiralBand/Joint`. Anthropic's Claude generated the modules in `ChiralBand/Law` and the checks of the definitions, ported everything to Lean 4.37.0, and wrote the statements in `Challenge.lean` and this text.

Separate AI agents compared the statements and this text with the paper and the proofs. No person has reviewed the proofs, the statements or the paper.
