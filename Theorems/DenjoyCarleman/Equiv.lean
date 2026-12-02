import Mathlib
import Theorems.DenjoyCarleman.A
import Theorems.DenjoyCarleman.B

/-!
# Denjoy–Carleman: statements A and B are equivalent (Euler)

Matching only: smoothness/tower, class membership, quasi-analyticity, `L_j` and divergence are
translated between the two formulations; the theorem itself is never proved here.
-/

open Set
open scoped ContDiff ENNReal

namespace TuriMath.DenjoyCarleman

/-- A derivative tower on `[a,b]` has `ContDiffOn ℝ n (D 0)` for every `n`. -/
lemma tower_contDiffOn {a b : ℝ} (hab : a < b) :
    ∀ (n : ℕ) (D : ℕ → ℝ → ℝ), B.IsDerivTower a b D → ContDiffOn ℝ n (D 0) (Icc a b) := by
  intro n
  induction n with
  | zero =>
    intro D hD
    simp only [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hD 0 x hx).continuousWithinAt
  | succ n ih =>
    intro D hD
    have hs := uniqueDiffOn_Icc hab
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs]
    refine ⟨fun x hx => (hD 0 x hx).differentiableWithinAt, by simp, ?_⟩
    have h1 : ContDiffOn ℝ n (fun x => D 1 x) (Icc a b) := ih (fun k => D (k + 1)) (fun k => hD (k + 1))
    refine h1.congr fun x hx => ?_
    exact (hD 0 x hx).derivWithin (hs x hx)

lemma tower_iter {a b : ℝ} (hab : a < b) (D : ℕ → ℝ → ℝ) (hD : B.IsDerivTower a b D) :
    ∀ k, ∀ x ∈ Icc a b, iteratedDerivWithin k (D 0) (Icc a b) x = D k x := by
  have hs := uniqueDiffOn_Icc hab
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [iteratedDerivWithin_succ]
    have : derivWithin (iteratedDerivWithin k (D 0) (Icc a b)) (Icc a b) x
        = derivWithin (D k) (Icc a b) x :=
      derivWithin_congr (fun y hy => ih y hy) (ih x hx)
    rw [this]
    exact (hD k x hx).derivWithin (hs x hx)

lemma qa_iff (M : ℕ → ℝ) {a b : ℝ} (hab : a < b) :
    A.QuasiAnalytic M a b ↔ B.QuasiAnalytic M a b := by
  have hs := uniqueDiffOn_Icc hab
  constructor
  · intro h D hD hcl ⟨x₀, hx₀, hz⟩ y hy
    have hit := tower_iter hab D hD
    have hcd : ContDiffOn ℝ ∞ (D 0) (Icc a b) :=
      contDiffOn_infty.2 fun n => tower_contDiffOn hab n D hD
    obtain ⟨A, hA⟩ := hcl
    have := h (D 0) ⟨hcd, A, fun k x hx => by rw [hit k x hx]; exact hA k x hx⟩ x₀ hx₀
      (fun k => by rw [hit k x₀ hx₀]; exact hz k) y hy
    exact this
  · intro h f ⟨hcd, A, hA⟩ x₀ hx₀ hz y hy
    have hdiff : ∀ k : ℕ, DifferentiableOn ℝ (iteratedDerivWithin k f (Icc a b)) (Icc a b) :=
      fun k => hcd.differentiableOn_iteratedDerivWithin (by exact_mod_cast (WithTop.coe_lt_coe.2 (by exact_mod_cast (ENat.natCast_lt_top k) : (k : ℕ∞) < ⊤))) hs
    have hT : B.IsDerivTower a b (fun k => iteratedDerivWithin k f (Icc a b)) := by
      intro k x hx
      have := ((hdiff k) x hx).hasDerivWithinAt
      rwa [← iteratedDerivWithin_succ] at this
    have := h _ hT ⟨A, hA⟩ ⟨x₀, hx₀, hz⟩ y hy
    simpa using this

/-- `L_A = ofReal L_B`. -/
lemma L_eq (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) (j : ℕ) :
    A.L M j = ENNReal.ofReal (B.L M j) := by
  unfold A.L B.L
  have hne : ((fun k : ℕ => (k : ℝ) * M k ^ ((1 : ℝ) / k)) '' Ici j).Nonempty :=
    ⟨_, j, mem_Ici.2 le_rfl, rfl⟩
  have hbdd : BddBelow ((fun k : ℕ => (k : ℝ) * M k ^ ((1 : ℝ) / k)) '' Ici j) :=
    ⟨0, by rintro _ ⟨k, _, rfl⟩; have := hM k; positivity⟩
  rw [Monotone.map_csInf_of_continuousAt ENNReal.continuous_ofReal.continuousAt
    ENNReal.ofReal_mono hne hbdd, ← Set.image_comp, sInf_image', ]
  rw [iInf_subtype]
  rfl


lemma L_nonneg (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) (j : ℕ) : 0 ≤ B.L M j := by
  unfold B.L
  refine le_csInf ⟨_, j, mem_Ici.2 le_rfl, rfl⟩ ?_
  rintro _ ⟨k, _, rfl⟩
  have := hM k
  positivity

lemma sum_Icc_eq_range (h : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, h j = ∑ i ∈ Finset.range N, h (i + 1) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

lemma div_iff (M : ℕ → ℝ) (hM : ∀ k, 0 < M k) :
    (∑' j : ℕ, (A.L M (j + 1))⁻¹ = (⊤ : ℝ≥0∞)) ↔ B.CarlemanDiverges M := by
  by_cases h : ∃ j : ℕ, 1 ≤ j ∧ B.L M j = 0
  · have hB : B.CarlemanDiverges M := Or.inl h
    refine ⟨fun _ => hB, fun _ => ?_⟩
    obtain ⟨j, hj, hz⟩ := h
    refine eq_top_iff.2 ?_
    have h1 : (A.L M j)⁻¹ = ⊤ := by rw [L_eq M hM, hz]; simp
    have := le_tsum (f := fun i : ℕ => (A.L M (i + 1))⁻¹) (j - 1)
    simp only [Nat.sub_add_cancel hj] at this
    rw [h1] at this
    exact this
  · push Not at h
    have hpos : ∀ i : ℕ, 0 < B.L M (i + 1) := fun i =>
      lt_of_le_of_ne (L_nonneg M hM _) (Ne.symm (h _ (by omega)))
    have hterm : ∀ i : ℕ, (A.L M (i + 1))⁻¹ = ENNReal.ofReal (1 / B.L M (i + 1)) := by
      intro i
      rw [L_eq M hM, one_div, ENNReal.ofReal_inv_of_pos (hpos i)]
    simp only [hterm]
    rw [ENNReal.tsum_eq_iSup_nat]
    have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, ENNReal.ofReal (1 / B.L M (i + 1))
        = ENNReal.ofReal (∑ i ∈ Finset.range n, 1 / B.L M (i + 1)) := fun n =>
      (ENNReal.ofReal_sum_of_nonneg fun i _ => (one_div_pos.2 (hpos i)).le).symm
    simp only [hs]
    unfold B.CarlemanDiverges
    have hno : ¬ ∃ j : ℕ, 1 ≤ j ∧ B.L M j = 0 := fun ⟨j, hj, hz⟩ => h j hj hz
    simp only [hno, false_or]
    simp only [sum_Icc_eq_range (fun j => 1 / B.L M j)]
    rw [iSup_eq_top]
    constructor
    · intro hT Bd
      obtain ⟨n, hn⟩ := hT (ENNReal.ofReal (max Bd 0 + 1)) (by simp)
      refine ⟨n, ?_⟩
      have hnn : (0:ℝ) ≤ ∑ i ∈ Finset.range n, 1 / B.L M (i + 1) :=
        Finset.sum_nonneg fun i _ => (one_div_pos.2 (hpos i)).le
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity : (0:ℝ) ≤ max Bd 0 + 1)).1 hn
      have := le_max_left Bd 0
      linarith
    · intro hT b hb
      lift b to NNReal using hb.ne
      obtain ⟨n, hn⟩ := hT b
      refine ⟨n, ?_⟩
      calc (b : ℝ≥0∞) = ENNReal.ofReal b := (ENNReal.ofReal_coe_nnreal).symm
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by simp) hn)).2 hn

/-- Statements A and B agree: matched hypothesis by hypothesis and conclusion by conclusion
(smoothness ↔ derivative tower, `L` in `[0,∞]` ↔ real `L`, `∑ = ∞` ↔ divergence). -/
theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · intro hA M hM a b hab
    rw [← qa_iff M hab, ← div_iff M hM]
    exact hA M hM a b hab
  · intro hB M hM a b hab
    rw [qa_iff M hab, div_iff M hM]
    exact hB M hM a b hab

end TuriMath.DenjoyCarleman
