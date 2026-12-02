import Mathlib

/-!
# Denjoy–Carleman theorem: statement A (Noether)

Source: Wikipedia, "Quasi-analytic function", sections "Definitions" and "Denjoy–Carleman theorem"
(quoted in TuriMath/denjoy-carleman-theorem#1). Carleman 1926; Denjoy 1921; Cohen, Amer. Math. Monthly 75
(1968); Hörmander, ALPDO I, Thm 1.3.8.

Scope (issue #1, Hilbert's decision): the equivalence of the first two bullets only,
`C^M([a,b])` quasi-analytic ⟺ `∑_{j≥1} 1/L_j = ∞`.
-/

open Set
open scoped ContDiff ENNReal

namespace TuriMath.DenjoyCarleman.A

/-- `f ∈ C^M([a,b])`: `f` is `C^∞` on the closed interval `[a, b]`, and for some constant `A` (one per `f`)
`|f⁽ᵏ⁾(x)| ≤ A^(k+1) · k! · M_k` for all `x ∈ [a, b]` and all `k ≥ 0`.
Derivatives are taken within `[a, b]` (`iteratedDerivWithin`), so they are one-sided at the endpoints. -/
def InClass (M : ℕ → ℝ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc a b) ∧
    ∃ A : ℝ, ∀ k : ℕ, ∀ x ∈ Icc a b,
      |iteratedDerivWithin k f (Icc a b) x| ≤ A ^ (k + 1) * (k.factorial : ℝ) * M k

/-- `C^M([a,b])` is quasi-analytic: every `f ∈ C^M([a,b])` all of whose derivatives vanish at one point
`x ∈ [a, b]` is identically zero on `[a, b]`. -/
def QuasiAnalytic (M : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ f : ℝ → ℝ, InClass M a b f →
    ∀ x ∈ Icc a b, (∀ k : ℕ, iteratedDerivWithin k f (Icc a b) x = 0) → ∀ y ∈ Icc a b, f y = 0

/-- `L_j = inf_{k ≥ j} (k · M_k^{1/k})`, taken in `[0, ∞]` so that `1 / L_j = ∞` when the infimum is `0`.
(For positive `M` the infimum is a real number `≥ 0`, and `ENNReal.ofReal` is injective on `[0, ∞)`.) -/
noncomputable def L (M : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨅ (k : ℕ) (_ : j ≤ k), ENNReal.ofReal ((k : ℝ) * M k ^ ((1 : ℝ) / k))

/-- **Denjoy–Carleman theorem** (first two bullets). Line by line against the source quote:

* "Let `M = {M_k}_{k=0}^∞` be a sequence of positive real numbers": `M : ℕ → ℝ` with `0 < M k` for all `k`.
  No log-convexity, monotonicity or `M₀ = 1` is assumed.
* "`C^M([a,b])`": real `a < b`, `[a, b] = Icc a b`, functions `f : ℝ → ℝ` (values off `[a, b]` play no
  role: `InClass` and `QuasiAnalytic` only look at `f` and its derivatives within `Icc a b`).
* "those `f ∈ C^∞([a,b])`": `ContDiffOn ℝ ∞ f (Icc a b)` (`∞ = (⊤ : ℕ∞)`, smooth; not `ω`, analytic).
* "`|dᵏf/dxᵏ(x)| ≤ A^{k+1} k! M_k` for all `x ∈ [a,b]`, some constant `A`, and all `k ≥ 0`":
  `∃ A : ℝ, ∀ k x, x ∈ Icc a b → |iteratedDerivWithin k f (Icc a b) x| ≤ A ^ (k+1) * k! * M k`.
  `A` is chosen before `k` and `x`. (`A ≥ 0` is forced by `k = 0`, so `A : ℝ` adds nothing.)
* "quasi-analytic if whenever `f ∈ C^M([a,b])` and `dᵏf/dxᵏ(x) = 0` for some `x ∈ [a,b]` and all `k`,
  then `f` is identically zero": `QuasiAnalytic M a b`; "identically zero" means `f y = 0` for all
  `y ∈ [a, b]`, the domain of the class.
* "the following conditions are equivalent": `↔` between the first two bullets (issue scope).
* "`L_j = inf_{k ≥ j} (k · M_k^{1/k})`": `L M j`, with `M_k^{1/k}` the real power `M k ^ (1/k)` (`M k > 0`).
* "`∑ 1/L_j = ∞`": `∑' j : ℕ, (L M (j + 1))⁻¹ = ∞` in `[0, ∞]`, i.e. the sum over `j ≥ 1` (issue note:
  `j = 0` is excluded). In `ℝ≥0∞`, `0⁻¹ = ∞`, so a zero infimum gives an infinite term, as `1/0 = ∞`
  should; for positive terms "`= ∞`" is exactly divergence of the series.
-/
def Statement : Prop :=
  ∀ (M : ℕ → ℝ), (∀ k, 0 < M k) →
    ∀ a b : ℝ, a < b →
      (QuasiAnalytic M a b ↔ ∑' j : ℕ, (L M (j + 1))⁻¹ = (⊤ : ℝ≥0∞))

/-! ## Sanity section

The hypotheses of `Statement` (`M` positive, `a < b`) can all hold at once: `M = 1`, `[a, b] = [0, 1]`. -/

example : (∀ k : ℕ, 0 < (fun _ => (1 : ℝ)) k) ∧ (0 : ℝ) < 1 :=
  ⟨fun _ => one_pos, one_pos⟩

/-- The class is not empty of interest: `exp` lies in `C^M([0,1])` for `M = 1` (take `A = 3`). -/
example : InClass (fun _ => 1) 0 1 Real.exp := by
  refine ⟨Real.contDiff_exp.contDiffOn, 3, fun k x hx => ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (Real.contDiff_exp.contDiffAt.of_le le_top) hx, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    abs_of_pos (Real.exp_pos x), mul_one]
  have h1 : Real.exp x ≤ 3 := by
    calc Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.2 hx.2
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
  calc Real.exp x ≤ 3 := h1
    _ ≤ 3 ^ (k + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    _ ≤ 3 ^ (k + 1) * (k.factorial : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k.factorial_ne_zero)

/-- `L` is not degenerate: for `M = 1`, `L_j ≥ j` (each `k · 1^{1/k} = k ≥ j`). -/
example (j : ℕ) : ENNReal.ofReal j ≤ L (fun _ => 1) j := by
  refine le_iInf₂ fun k hk => ENNReal.ofReal_le_ofReal ?_
  simp only [Real.one_rpow, mul_one]
  exact_mod_cast hk

end TuriMath.DenjoyCarleman.A
