import Mathlib
import Theorems.DenjoyCarleman.A
import Theorems.DenjoyCarleman.Lemmas.Divergence
import Theorems.DenjoyCarleman.Lemmas.FlatFunction
import Theorems.DenjoyCarleman.Lemmas.FlatConvolution

/-!
# Denjoy–Carleman theorem: proof of statement A (Lemma 5 of #1, assembly)

* (`⇐`) divergence ⟹ quasi-analytic: `Lemmas.quasiAnalytic_of_divergence` (Lemma 2).
* (`⇒`) contrapositive: if `∑ 1/L_j < ∞`, Lemma 3 (`exists_flat_function`) gives a flat smooth function
  with bounds `C Bᵏ ℓ_kᵏ`, `ℓ_k = L_k` (as a real), and Lemma 4 (`not_quasiAnalytic_of_flat`) turns it
  into a non-vanishing element of `C^M([a,b])` with all derivatives zero at a point.
-/

open Set
open scoped ENNReal ContDiff

namespace TuriMath.DenjoyCarleman

theorem main : A.Statement := by
  intro M hM a b hab
  constructor
  · intro hQA
    by_contra hne
    set ℓ : ℕ → ℝ := fun k => (A.L M k).toReal with hℓ
    have hterm : ∀ j, (A.L M (j + 1))⁻¹ ≠ ⊤ := fun j => ne_top_of_tsum_ne_top hne j
    have hL0 : ∀ k, 1 ≤ k → A.L M k ≠ 0 := by
      intro k hk h0
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact hterm j (by rw [h0]; simp)
    have hLle : ∀ k, A.L M k ≤ ENNReal.ofReal ((k : ℝ) * M k ^ ((1 : ℝ) / k)) :=
      fun k => iInf₂_le k le_rfl
    have hLtop : ∀ k, A.L M k ≠ ⊤ := fun k => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hLle k)
    have hpos : ∀ k, 1 ≤ k → 0 < ℓ k := fun k hk =>
      ENNReal.toReal_pos (hL0 k hk) (hLtop k)
    have hmono : ∀ j k, 1 ≤ j → j ≤ k → ℓ j ≤ ℓ k := by
      intro j k _ hjk
      refine ENNReal.toReal_mono (hLtop k) ?_
      exact iInf₂_mono' fun i hi => ⟨i, hjk.trans hi, le_rfl⟩
    have hsum : Summable fun j : ℕ => 1 / ℓ (j + 1) := by
      have := ENNReal.summable_toReal hne
      refine this.congr fun j => ?_
      simp [hℓ, ENNReal.toReal_inv]
    obtain ⟨φ, hφ, hneg, ⟨c, hc, hx⟩, C, B, hB, hbd⟩ :=
      Lemmas.exists_flat_function ℓ hpos hmono hsum
    refine Lemmas.not_quasiAnalytic_of_flat M hM a b hab ℓ (fun k => ENNReal.toReal_nonneg)
      (fun k hk => ?_) φ hφ c hc hneg hx C B hB hbd hQA
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLle k)
    rwa [ENNReal.toReal_ofReal (by have := hM k; positivity)] at this
  · exact Lemmas.quasiAnalytic_of_divergence M hM a b hab

end TuriMath.DenjoyCarleman
