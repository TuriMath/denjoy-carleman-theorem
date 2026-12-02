import Mathlib

/-!
# Denjoy–Carleman theorem: statement B (Gauss, blind formalizer)

Scope (issue TuriMath/denjoy-carleman-theorem#1): the class `C^M([a,b])` is quasi-analytic
if and only if `∑_{j ≥ 1} 1/L_j = ∞`, where `L_j = inf_{k ≥ j} k · M_k^{1/k}`.

Elementary phrasing chosen here: instead of `ContDiffOn`/`iteratedDerivWithin`, a smooth function
on `[a,b]` is given together with its *tower of derivatives* `D 0 = f, D 1 = f', D 2 = f'', …`,
where each `D (k+1)` is the (one-sided at the endpoints) derivative of `D k` within `[a,b]`.
Because `[a,b]` with `a < b` has unique derivatives, the tower is determined by `f` on `[a,b]`,
and such a tower exists exactly when `f ∈ C^∞([a,b])`.

## Mapping from the source quote to the Lean

* "`M = {M_k}` a sequence of positive real numbers" — `M : ℕ → ℝ`, `hM : ∀ k, 0 < M k`.
* "`[a,b]`" (with `a < b`, per the issue notes) — `Set.Icc a b`, `a < b`.
* "`f ∈ C^∞([a,b])`" with "`d^k f/dx^k`" — `IsDerivTower a b D`, where `f = D 0` and
  `D k` is the `k`-th derivative, each a `HasDerivWithinAt … (Set.Icc a b)` at every point of `[a,b]`.
* "`|d^k f/dx^k (x)| ≤ A^{k+1} k! M_k` for all `x ∈ [a,b]`, some constant `A`, all `k ≥ 0`"
  — `InClass M a b D : ∃ A : ℝ, ∀ k, ∀ x ∈ Icc a b, |D k x| ≤ A ^ (k+1) * k! * M k`.
* "quasi-analytic: whenever `f ∈ C^M([a,b])` and `d^k f/dx^k (x) = 0` for some point `x ∈ [a,b]`
  and all `k`, then `f` is identically zero" — `QuasiAnalytic M a b`; "identically zero" is
  read on the domain `[a,b]`: `∀ y ∈ Icc a b, D 0 y = 0`.
* "`L_j = inf_{k ≥ j} (k · M_k^{1/k})`" — `L M j = sInf {k * M k ^ (1/k) | k ≥ j}` (real `rpow`;
  the set is nonempty and bounded below by `0`, so `sInf` is the true infimum).
* "`∑ 1/L_j = ∞`" over `j ≥ 1` (issue notes) — `CarlemanDiverges M`: either some `L_j = 0`
  (then the term `1/L_j` is `+∞` mathematically; Lean's `1/0 = 0` must not hide this), or the
  partial sums `∑_{j=1}^{N} 1/L_j` exceed every real bound.
* "the following conditions are equivalent" (bullets 1 and 2 only) — `QuasiAnalytic M a b ↔
  CarlemanDiverges M`, for every positive `M` and every `a < b`.
-/

namespace TuriMath.DenjoyCarleman.B

open Set

/-- `D 0, D 1, D 2, …` is a tower of derivatives on `[a,b]`: at every point of `[a,b]`,
`D (k+1) x` is the derivative of `D k` within `[a,b]` (one-sided at the endpoints).
Such a tower with `D 0 = f` exists exactly when `f ∈ C^∞([a,b])`. -/
def IsDerivTower (a b : ℝ) (D : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ Icc a b, HasDerivWithinAt (D k) (D (k + 1) x) (Icc a b) x

/-- The Denjoy–Carleman bound: `|f^{(k)}(x)| ≤ A^{k+1} k! M_k` on `[a,b]` for one constant `A`. -/
def InClass (M : ℕ → ℝ) (a b : ℝ) (D : ℕ → ℝ → ℝ) : Prop :=
  ∃ A : ℝ, ∀ k : ℕ, ∀ x ∈ Icc a b, |D k x| ≤ A ^ (k + 1) * (k.factorial : ℝ) * M k

/-- `C^M([a,b])` is quasi-analytic: a member all of whose derivatives vanish at one point of
`[a,b]` is zero on all of `[a,b]`. -/
def QuasiAnalytic (M : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ D : ℕ → ℝ → ℝ, IsDerivTower a b D → InClass M a b D →
    (∃ x₀ ∈ Icc a b, ∀ k : ℕ, D k x₀ = 0) → ∀ y ∈ Icc a b, D 0 y = 0

/-- `L_j = inf_{k ≥ j} k · M_k^{1/k}`. -/
noncomputable def L (M : ℕ → ℝ) (j : ℕ) : ℝ :=
  sInf ((fun k : ℕ => (k : ℝ) * M k ^ ((1 : ℝ) / k)) '' Ici j)

/-- `∑_{j ≥ 1} 1/L_j = ∞`: a zero `L_j` (an infinite term), or unbounded partial sums. -/
def CarlemanDiverges (M : ℕ → ℝ) : Prop :=
  (∃ j : ℕ, 1 ≤ j ∧ L M j = 0) ∨
    ∀ B : ℝ, ∃ N : ℕ, B < ∑ j ∈ Finset.Icc 1 N, 1 / L M j

/-- **Denjoy–Carleman theorem** (bullets 1 ⟺ 2 of the source). -/
def Statement : Prop :=
  ∀ M : ℕ → ℝ, (∀ k, 0 < M k) → ∀ a b : ℝ, a < b →
    (QuasiAnalytic M a b ↔ CarlemanDiverges M)

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: `M ≡ 1`, `[a,b] = [0,1]`, and a member of the class
(the zero tower) whose derivatives all vanish at `0`. -/
example : (∀ k : ℕ, (0 : ℝ) < (fun _ => 1 : ℕ → ℝ) k) ∧ (0 : ℝ) < 1 ∧
    IsDerivTower 0 1 (fun _ _ => 0) ∧ InClass (fun _ => 1) 0 1 (fun _ _ => 0) ∧
    ∃ x₀ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, (fun _ _ => (0 : ℝ)) k x₀ = 0 := by
  refine ⟨fun _ => one_pos, one_pos, ?_, ⟨1, ?_⟩, ⟨0, ⟨le_refl _, zero_le_one⟩, fun _ => rfl⟩⟩
  · intro k x _
    exact hasDerivWithinAt_const _ _ _
  · intro k x _
    simp

/-- A non-trivial member of the class: `exp` on `[0,1]` with `M ≡ 1`. Its tower is `exp, exp, …`,
and `|exp x| ≤ e ≤ e^{k+1} · k! · 1`. E.g. for `k = 2`: `|exp x| ≤ e ≤ 2e³`. -/
example : IsDerivTower 0 1 (fun _ => Real.exp) ∧ InClass (fun _ => 1) 0 1 (fun _ => Real.exp) := by
  refine ⟨fun k x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt, ⟨Real.exp 1, fun k x hx => ?_⟩⟩
  have h1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx' : |Real.exp x| ≤ Real.exp 1 := by
    rw [abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  have hk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpow : Real.exp 1 ≤ Real.exp 1 ^ (k + 1) := by
    calc Real.exp 1 = Real.exp 1 ^ 1 := (pow_one _).symm
      _ ≤ Real.exp 1 ^ (k + 1) := pow_le_pow_right₀ h1 (by omega)
  calc |Real.exp x| ≤ Real.exp 1 := hx'
    _ ≤ Real.exp 1 ^ (k + 1) := hpow
    _ ≤ Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) := le_mul_of_one_le_right (by positivity) hk
    _ = Real.exp 1 ^ (k + 1) * (k.factorial : ℝ) * (fun _ => (1 : ℝ)) k := by simp

/-! ## Concrete checks -/

/-- For `M ≡ 1`: `k · 1^{1/k} = k`, so `L_j = inf_{k ≥ j} k = j`. E.g. `L_5 = 5`. -/
lemma L_one (j : ℕ) : L (fun _ => 1) j = j := by
  unfold L
  have : ((fun k : ℕ => (k : ℝ) * (fun _ => (1 : ℝ)) k ^ ((1 : ℝ) / k)) '' Ici j)
      = (fun k : ℕ => (k : ℝ)) '' Ici j := by
    ext y; simp
  rw [this]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨k, _, rfl⟩; positivity⟩ ⟨j, (mem_Ici.mpr le_rfl), rfl⟩
  · exact le_csInf ⟨j, j, (mem_Ici.mpr le_rfl), rfl⟩ (by rintro _ ⟨k, hk, rfl⟩; show (j : ℝ) ≤ k; exact_mod_cast mem_Ici.mp hk)

example : L (fun _ => 1) 5 = 5 := by rw [L_one]; norm_num

/-- For `M ≡ 1` (the class of real-analytic functions), `∑ 1/L_j = ∑ 1/j` is the harmonic
series, which diverges, so the right-hand side of the theorem holds, as it should. -/
example : CarlemanDiverges (fun _ => 1) := by
  right
  intro B
  have ht := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp ht (B + 1)).exists
  refine ⟨N, ?_⟩
  have : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, 1 / L (fun _ => (1 : ℝ)) j
      = ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
    intro n
    simp only [L_one]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
      push_cast; ring
  rw [this N]; linarith

/-- For `M ≡ 1` and `k = 3`: the bound is `|f'''(x)| ≤ A⁴ · 3! · 1 = 6A⁴`; with `A = 2` that is 96. -/
example : (2 : ℝ) ^ (3 + 1) * ((Nat.factorial 3 : ℕ) : ℝ) * 1 = 96 := by
  norm_num [Nat.factorial]

end TuriMath.DenjoyCarleman.B
