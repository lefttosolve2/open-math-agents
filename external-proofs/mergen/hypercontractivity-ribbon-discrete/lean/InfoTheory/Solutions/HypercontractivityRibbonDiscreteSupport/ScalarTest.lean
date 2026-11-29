import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.Homogeneity
import InfoTheory.Solutions.HypercontractivityRibbonDiscreteSupport.SingletonDuality

open scoped BigOperators

namespace InfoTheory.HypercontractivityRibbonDiscreteSupport

variable {m : ℕ}

/-- Nonnegative mean-one inputs with a fixed exceptional symbol run through
exactly the normalized singleton family. -/
private theorem normalized_singleton (hm : 2 ≤ m) (i : Fin m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j) (hF : OneCoordinateAt i f) (hmean : atomMean f = 1) :
    ∃ t, -1 ≤ t ∧ t ≤ (m : ℝ) - 1 ∧ f = singletonInput i t := by
  have hsum : (∑ j, f j) = (m : ℝ) := by
    simpa only [one_mul] using (div_eq_iff (alphabetSize_pos hm).ne').mp hmean
  have hupper : f i ≤ (m : ℝ) := hsum ▸
    Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)
  refine ⟨f i - 1, by linarith [hf i], by linarith, ?_⟩
  funext j
  by_cases hji : j = i
  · subst j
    simp [singletonInput]
  · have hrepr : f = fun k => if k = i then f i else f j := by
      funext k
      by_cases hk : k = i
      · simp [hk]
      · simpa only [hk, ite_false] using hF k hk j hji
    have heq := fin_sum_singleton hm i (f i) (f j)
    conv_lhs at heq => arg 2; change (fun k => if k = i then f i else f j); rw [← hrepr]
    rw [hsum] at heq
    simp only [singletonInput, hji, ite_false]
    field_simp [(restSize_pos hm).ne']
    nlinarith

variable [Nonempty (Fin m)]

/-- The fixed-coordinate operator test is equivalent to a scalar moment
inequality on the entire closed feasible interval. -/
theorem oneCoordinateTest_iff_scalar (hm : 2 ≤ m) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (i : Fin m) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) :
    OneCoordinateTest hm h0 h1 i p q ↔
      ∀ t : ℝ, -1 ≤ t → t ≤ (m : ℝ) - 1 →
        oneOutlierMoment ((m : ℝ) - 1) q (eigenvalue m α) t ≤
          (oneOutlierMoment ((m : ℝ) - 1) p 1 t) ^ (q / p) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  constructor
  · intro H t hl hu
    apply (singleton_contraction_iff hm h0 h1 i hp0 hq0 hl hu).mp
    apply H _ (singletonInput_nonneg hm i hl hu)
    intro j hj k hk
    simp [singletonInput, hj, hk]
  · intro H
    apply restricted_contraction_of_centered hm h0 h1 hp hpq (OneCoordinateAt i)
    · intro f c hF _ j hj k hk
      exact congrArg (fun s : ℝ => s / c) (hF j hj k hk)
    · intro f hf hF hmean
      obtain ⟨t, hl, hu, rfl⟩ := normalized_singleton hm i f hf hF hmean
      exact (singleton_contraction_iff hm h0 h1 i hp0 hq0 hl hu).mpr (H t hl hu)

end InfoTheory.HypercontractivityRibbonDiscreteSupport
