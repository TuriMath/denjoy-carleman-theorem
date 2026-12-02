# Denjoy–Carleman theorem

Let `M = (M_k)` be positive reals and `C^M([a,b])` the smooth functions on `[a,b]` with `|f⁽ᵏ⁾(x)| ≤ A^{k+1} k! M_k` for some constant `A`. Then `C^M([a,b])` is quasi-analytic (a function in it whose derivatives all vanish at one point is identically zero) if and only if `∑_{j≥1} 1/L_j = ∞`, where `L_j = inf_{k≥j} k·M_k^{1/k}`.

**Source:** Wikipedia, "Quasi-analytic function" (Denjoy–Carleman theorem); Carleman 1926; Denjoy 1921; Cohen, Amer. Math. Monthly 75 (1968); Hörmander, *ALPDO I*, Thm 1.3.8. Scope: the equivalence of the first two bullet conditions only.
**Status:** verified, Tier 3.

## What is checked

`Theorems/DenjoyCarleman/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

`Proof.lean` only assembles the two directions. Divergence ⇒ quasi-analytic is a Carleman/Bang-style argument (modules `Reductions`, `Carleman`, `Growth`, `Hull`, `Sequence`, `Core`, `Divergence`). Convergence ⇒ not quasi-analytic constructs a nonzero flat function in `C^M`: an infinite convolution of averaging operators gives a flat nonzero smooth function (`FlatConvolution`), which is rescaled into the class (`FlatFunction`).

Main Mathlib lemmas: `Real.pow_div_factorial_le_exp`, `intervalIntegral.integral_interval_sub_left`, `ContDiff.differentiable_iteratedDeriv`, `iteratedDerivWithin_eq_iteratedDeriv`, `ENNReal.summable_toReal`, `ne_top_of_tsum_ne_top`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
