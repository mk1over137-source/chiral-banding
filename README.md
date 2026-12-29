# No single band takes the torus knot T(2,9) to its mirror image

Lean 4 proof of the order-nine case of [Chirally cosmetic bandings of two-strand torus links](https://hexagonmath.org/2612.06010v1) by [Mohan Kolli](https://orcid.org/0009-0008-0270-2045). [Version 2.1.1](https://doi.org/10.5281/zenodo.25754562).

[Statements](Challenge.lean) · [Proofs](Solution.lean) · [Metadata](formalization.yaml) · Lean 4.37.1 · Mathlib as pinned in [lake-manifest.json](lake-manifest.json) · [Apache License 2.0](LICENSE)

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
2. **Closing the ends.** Both ends are closed by pieces over which the cover extends as a cyclic cover without branching. The result is a closed oriented topological four-manifold $M$ with a free threefold cover $M'$. This works because nine is divisible by the square of three. It fails for $T(2,5)$ and cyclic covers of degree five, because 25 does not divide 5. The charts of $M$ are `manifoldStep` in [Gap.lean](ChiralBand/Gap.lean).
3. **The bound.** Counting ranks and signs of the intersection forms gives $8\le3\sigma(M)-\sigma(M')\le16$. This is `forced_gap` in [Gap.lean](ChiralBand/Gap.lean).
4. **The signature law.** For a finite cover of a closed oriented manifold the signature is multiplicative, $\sigma(M')=3\sigma(M)$. This is `capped_law` in [End.lean](ChiralBand/Law/End.lean), and it contradicts step 3.

[Pillow.lean](ChiralBand/Pillow.lean) develops the boundary identifications. [Trace.lean](ChiralBand/Trace.lean) constructs the trace and its cover. [Degrees.lean](ChiralBand/Degrees.lean) and [Gap.lean](ChiralBand/Gap.lean) compute the maps and the resulting bound. [Pairing.lean](ChiralBand/Pairing.lean) develops the rational middle pairing. In [Covering.lean](ChiralBand/Covering.lean), `Germ.index_as` identifies the signature of this pairing with the one used in the bound. [End.lean](ChiralBand/Law/End.lean) applies the covering argument to these same classes. The proof needs multiplicativity for this particular cover. For the general theorem see [Ranicki, Proposition 22.26(ii)](https://webhomes.maths.ed.ac.uk/~v1ranick/books/topman.pdf#page=254).

## Points to check first

1. **The statement.** The definitions in [Challenge.lean](Challenge.lean) take up about 60 lines.
2. **Where nine enters.** $T(2,5)$ has a band to its mirror image, so the proof must fail for five. For a prime $p$, a connected $p$-fold cyclic cover of the lens space $L(n,1)$ extends to an unbranched cyclic cover of a compact oriented filling only if $p^2$ divides $n$. [Gap.lean](ChiralBand/Gap.lean) (`orbit`) uses this for $n=9$ and $p=3$ in the form $(g^3)^3=1$.
3. **The two uses of `signature`.** `forced_gap` and `capped_law` must speak about the same manifold, cover and class in $H_4$, and this class must not be zero.

## Check the proof

With [elan](https://github.com/leanprover/elan) installed, run these commands from the project root.

```sh
lake exe cache get
lake build Solution
lake env lean Verify.lean
lake env leanchecker -v ChiralBand Solution
```

[Verify.lean](Verify.lean) checks all six statements and prints their axiom dependencies. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The proof does not use `native_decide`. The separate reference file [Challenge.lean](Challenge.lean) contains six placeholders and is never imported by the solution.

On Linux with bubblewrap and Python 3, [scripts/verify.sh](scripts/verify.sh) runs Comparator with the Lean kernel, NanoDa and con-ron.

## Versions and attribution

- [2.1.1](https://doi.org/10.5281/zenodo.25754562) uses Lean modules throughout and splits the trace construction across two files. All six statements are unchanged. The proofs of `face_apply` and `pull_indices` now use public Mathlib lemmas about simplex coordinates and signatures. In `Covering.lean`, the submersion chart data and two map arguments are explicit.
- [2.1.0](https://doi.org/10.5281/zenodo.25754046) ports the compact proof merged in [Left to Solve PR 335226](https://github.com/lefttosolve2/open-math-agents/pull/335226) to Lean 4.37.1. The six statements and definitions are unchanged from 2.0.0. The proof includes the adapted library material credited in [Chains.lean](ChiralBand/Chains.lean).
- [2.0.0](https://github.com/mk1over137-source/chiral-banding/tree/9b34217d8d099e7aa79ad51c037912ba88ffe263) uses Lean 4.37.0 with Tau Ceti and Mathlib as dependencies. It adds the reflected statement and the four definition checks. [Palomar version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000032&version=1) records this earlier source.
- [1.0.0](https://doi.org/10.5281/zenodo.25529011) archives the original Lean 4.33.1 proof.

Mohan Kolli directed the work and is responsible for this repository. AI systems wrote the proofs and text. OpenAI Codex developed the first cobordism and signature bound arguments and prepared this compact port. Anthropic’s Claude developed the covering law and the definition checks, ported the development to Lean 4.37.0 and prepared the reference challenge using the Left to Solve definitions by @myonlinecode1988.

Separate AI agents reviewed the earlier version. No human specialist review is claimed.
