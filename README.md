# Connectivity of `(d + 2)`-Colourings for `d`-Degenerate Graphs (Lean 4)

Pure-Mathlib Lean 4 (`v4.35.0`) formalization of `CerecedaConjecture.cereceda_conjecture.variants.connected` from `google-deepmind/formal-conjectures`:

> For every $d$-degenerate graph $G$ on $n$ vertices, any two proper $(d+2)$-colourings $\alpha, \beta$ of $G$ are connected by a finite sequence of single-vertex proper recolouring steps.

## Proof Overview

By induction on the number of vertices $n$:
1. Pick a vertex $v$ of degree at most $d$ via $d$-degeneracy; the induced subgraph $G - v$ remains $d$-degenerate on $n - 1$ vertices.
2. Inductively connect $\alpha|_{G - v}$ to $\beta|_{G - v}$ by single-vertex recolouring steps on $G - v$.
3. Lift each step $u \mapsto c_{\mathrm{new}}$ ($u \neq v$) to $G$: if $v$ is adjacent to $u$ and currently has colour $c_{\mathrm{new}}$, first recolour $v$ to one of the $d + 2$ colours avoiding $c_{\mathrm{new}}$ and all at most $d$ neighbour colours of $v$, then recolour $u$ to $c_{\mathrm{new}}$.
4. Once all vertices outside $v$ match $\beta$, recolour $v$ to $\beta(v)$ in one final step.

## Verification

- Lean toolchain: `leanprover/lean4:v4.35.0`
- Strict build: `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true CerecedaRecoloringConnected.lean Solution.lean`
- Independent proof checking: `scripts/verify-comparator.sh` (`lake comparator` with `lean4`, `nanoda_bin`, `con-ron`, permitted axioms `propext`, `Quot.sound`, `Classical.choice`).
