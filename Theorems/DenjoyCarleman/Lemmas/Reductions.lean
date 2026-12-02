import Mathlib
import Theorems.DenjoyCarleman.A

/-!
# Lemma 1 (for #1): reductions and Taylor bounds for `C^M([a,b])`

1. `InClass` is invariant under translation `x ↦ x + c` and reflection `x ↦ -x` (same `M`).
2. Reduction: quasi-analyticity follows from the local statement "all derivatives vanish at `x₀` ⟹
   `f = 0` near `x₀` in `[a,b]`" (connectedness of `[a,b]`).
3. Taylor bound on one side of a flat point.
-/

open Set Filter Topology
open scoped ContDiff Pointwise

namespace TuriMath.DenjoyCarleman.Lemmas

open TuriMath.DenjoyCarleman.A

/-! ### Translation and reflection -/

/-- Translation: `f ∈ C^M([a,b])` ⟹ `f(· + c) ∈ C^M([a-c,b-c])`. -/
lemma InClass.comp_add_const {M : ℕ → ℝ} {a b : ℝ} {f : ℝ → ℝ} (hf : InClass M a b f) (c : ℝ) :
    InClass M (a - c) (b - c) (fun x => f (x + c)) := by
  obtain ⟨h1, A, hA⟩ := hf
  have hs : c +ᵥ Icc (a - c) (b - c) = Icc a b := by
    ext y; simp [mem_Icc]
  refine ⟨?_, A, fun k x hx => ?_⟩
  · have : ContDiffOn ℝ ∞ (fun x : ℝ => x + c) (Icc (a - c) (b - c)) :=
      (contDiff_id.add contDiff_const).contDiffOn
    refine h1.comp this (fun x hx => ?_)
    simp only [mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  · rw [iteratedDerivWithin_comp_add_const, hs]
    exact hA k _ (by simp only [mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2])

/-- Reflection: `f ∈ C^M([a,b])` ⟹ `f(-·) ∈ C^M([-b,-a])`. -/
lemma InClass.comp_neg {M : ℕ → ℝ} {a b : ℝ} {f : ℝ → ℝ} (hf : InClass M a b f) :
    InClass M (-b) (-a) (fun x => f (-x)) := by
  obtain ⟨h1, A, hA⟩ := hf
  have hs : -Icc (-b) (-a) = Icc a b := by rw [Set.neg_Icc, neg_neg, neg_neg]
  refine ⟨?_, A, fun k x hx => ?_⟩
  · have : ContDiffOn ℝ ∞ (fun x : ℝ => -x) (Icc (-b) (-a)) := contDiff_neg.contDiffOn
    refine h1.comp this (fun x hx => ?_)
    simp only [mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
  · rw [iteratedDerivWithin_comp_neg, hs]
    have hx' : -x ∈ Icc a b := by
      simp only [mem_Icc] at hx ⊢; constructor <;> linarith [hx.1, hx.2]
    have := hA k _ hx'
    simpa [abs_mul, abs_pow] using this

/-! ### Reduction to the local statement -/

/-- If `f =ᶠ 0` near `x` within `s`, so are all its iterated derivatives within `s`. -/
lemma iteratedDerivWithin_eventually_zero {f : ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (h : ∀ᶠ y in 𝓝[s] x, f y = 0) (k : ℕ) :
    ∀ᶠ y in 𝓝[s] x, iteratedDerivWithin k f s y = 0 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have ih2 := eventually_eventually_nhdsWithin.2 ih
    filter_upwards [ih2, eventually_mem_nhdsWithin] with y hy hys
    rw [iteratedDerivWithin_succ]
    have : (iteratedDerivWithin k f s) =ᶠ[𝓝[s] y] (fun _ => (0 : ℝ)) := hy
    rw [this.derivWithin_eq (this.self_of_nhdsWithin hys)]
    simp

/-- **Reduction lemma.** It suffices to prove the local statement: if `f ∈ C^M([a,b])` and all its
derivatives vanish at `x ∈ [a,b]`, then `f` vanishes on a neighbourhood of `x` in `[a,b]`. -/
theorem quasiAnalytic_of_local {M : ℕ → ℝ} {a b : ℝ} (hab : a < b)
    (hloc : ∀ f : ℝ → ℝ, InClass M a b f → ∀ x ∈ Icc a b,
      (∀ k : ℕ, iteratedDerivWithin k f (Icc a b) x = 0) → ∀ᶠ y in 𝓝[Icc a b] x, f y = 0) :
    QuasiAnalytic M a b := by
  intro f hf x₀ hx₀ hz y hy
  set s := Icc a b with hs
  let Z : Set ℝ := {p | ∀ k : ℕ, iteratedDerivWithin k f s p = 0}
  have hcont : ∀ k : ℕ, ContinuousOn (iteratedDerivWithin k f s) s := fun k =>
    hf.1.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) (uniqueDiffOn_Icc hab)
  have hZ : IsClosed (s ∩ Z) := by
    have : s ∩ Z = ⋂ k : ℕ, (s ∩ iteratedDerivWithin k f s ⁻¹' {0}) := by
      ext p; simp only [Z, mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun h i => ⟨h.1, h.2 i⟩, fun h => ⟨(h 0).1, fun i => (h i).2⟩⟩
    rw [this]
    refine isClosed_iInter fun k => ?_
    have := (hcont k).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℝ)))
    simpa [Set.inter_comm] using this
  by_contra hne
  have hyZ : y ∉ Z := by
    intro h
    exact hne (by simpa using (h 0))
  have hcov : s ⊆ (s ∩ Z) ∪ closure (s \ Z) := by
    intro p hp
    by_cases h : p ∈ Z
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (subset_closure ⟨hp, h⟩)
  obtain ⟨z, hzs, ⟨-, hzZ⟩, hzc⟩ := (isPreconnected_closed_iff.1 isPreconnected_Icc (s ∩ Z) (closure (s \ Z))
    hZ isClosed_closure hcov ⟨x₀, hx₀, hx₀, hz⟩ ⟨y, hy, subset_closure ⟨hy, hyZ⟩⟩)
  · have hev : ∀ᶠ w in 𝓝[s] z, f w = 0 := hloc f hf z hzs hzZ
    have h2 : ∀ᶠ w in 𝓝[s] z, ∀ k, iteratedDerivWithin k f s w = 0 := by
      filter_upwards [eventually_eventually_nhdsWithin.2 hev, eventually_mem_nhdsWithin] with w hw hws k
      exact (iteratedDerivWithin_eventually_zero hw k).self_of_nhdsWithin hws
    rw [eventually_nhdsWithin_iff] at h2
    obtain ⟨w, hw1, hw2⟩ := (mem_closure_iff_frequently.1 hzc).and_eventually h2 |>.exists
    exact hw1.2 (hw2 hw1.1)

/-! ### Taylor bound on one side of a flat point -/

/-- **Taylor bound.** If all derivatives of `f` (within `[a,b]`) vanish at `x₀`, and
`|f⁽ᵏ⁾| ≤ B` on `[x₀, x]`, then `|f⁽ʲ⁾(x)| ≤ B · (x - x₀)^(k-j) / (k-j)!` for `j ≤ k`.
Derivatives are one-sided at the endpoints (`iteratedDerivWithin`). -/
theorem taylor_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : ContDiffOn ℝ ∞ f (Icc a b))
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (hle : x₀ ≤ x)
    (hz : ∀ i : ℕ, iteratedDerivWithin i f (Icc a b) x₀ = 0)
    (k : ℕ) (B : ℝ) (hB : ∀ y ∈ Icc x₀ x, |iteratedDerivWithin k f (Icc a b) y| ≤ B)
    (j : ℕ) (hj : j ≤ k) :
    |iteratedDerivWithin j f (Icc a b) x| ≤ B * (x - x₀) ^ (k - j) / ((k - j).factorial : ℝ) := by
  set s := Icc a b with hs
  have hU : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab
  have hsub : Icc x₀ x ⊆ s := Icc_subset_Icc hx₀.1 hx.2
  have hcont : ∀ i : ℕ, ContinuousOn (iteratedDerivWithin i f s) s := fun i =>
    hf.continuousOn_iteratedDerivWithin (by exact_mod_cast le_top) hU
  have hder : ∀ i : ℕ, ∀ y ∈ Ico x₀ x,
      HasDerivWithinAt (iteratedDerivWithin i f s) (iteratedDerivWithin (i + 1) f s y) (Ici y) y := by
    intro i y hy
    have hys : y ∈ s := hsub ⟨hy.1, hy.2.le⟩
    have hd : DifferentiableOn ℝ (iteratedDerivWithin i f s) s :=
      hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast ENat.natCast_lt_top i) hU
    have h1 := (hd y hys).hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at h1
    refine h1.mono_of_mem_nhdsWithin ?_
    have : Icc y x ∈ 𝓝[Ici y] y := Icc_mem_nhdsGE hy.2
    exact mem_of_superset this (Icc_subset_Icc hys.1 hx.2)
  have key : ∀ n : ℕ, ∀ j : ℕ, j + n = k → ∀ y ∈ Icc x₀ x,
      |iteratedDerivWithin j f s y| ≤ B * (y - x₀) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hjk y hy
      have : j = k := by omega
      subst this
      simpa using hB y hy
    | succ n ih =>
      intro j hjk y hy
      have hfen := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
        (f := iteratedDerivWithin j f s) (f' := fun y => iteratedDerivWithin (j + 1) f s y)
        (a := x₀) (b := x) ((hcont j).mono hsub) (hder j)
        (B := fun y => B * (y - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (B' := fun y => B * (y - x₀) ^ n / (n.factorial : ℝ))
        (by simp [hz j]) (by fun_prop) ?_ ?_ hy
      · simpa using hfen
      · intro y hy
        have h1 : HasDerivAt (fun y : ℝ => B * (y - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ))
            (B * (((n + 1 : ℕ) : ℝ) * (y - x₀) ^ n) / ((n + 1).factorial : ℝ)) y := by
          have := (((hasDerivAt_id y).sub_const x₀).pow (n + 1)).const_mul B |>.div_const ((n + 1).factorial : ℝ)
          simpa using this
        have h2 : B * (((n + 1 : ℕ) : ℝ) * (y - x₀) ^ n) / ((n + 1).factorial : ℝ)
            = B * (y - x₀) ^ n / (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast
          have : (n.factorial : ℝ) ≠ 0 := by positivity
          field_simp
        rw [h2] at h1
        exact h1.hasDerivWithinAt
      · intro y hy
        exact ih (j + 1) (by omega) y ⟨hy.1, hy.2.le⟩
  have := key (k - j) j (by omega) x ⟨hle, le_rfl⟩
  simpa using this

end TuriMath.DenjoyCarleman.Lemmas
