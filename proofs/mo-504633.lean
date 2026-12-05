import OMAStatements.S_mo_504633
import Mathlib

namespace OMA.P504633
open MeasureTheory Metric
open scoped Pointwise

variable {n : ℕ}

lemma vol_homothety (K : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (ht : 0 ≤ t) :
    volume (e +ᵥ (t • ((-e) +ᵥ K))) = ENNReal.ofReal (t ^ n) * volume K := by
  rw [measure_vadd, Measure.addHaar_smul, measure_vadd, finrank_euclideanSpace_fin,
    abs_of_nonneg (pow_nonneg ht n)]

lemma mem_homothety (K : Set (EuclideanSpace ℝ (Fin n))) (hK : Convex ℝ K)
    (e : EuclideanSpace ℝ (Fin n)) (l : ℝ) (hl : 0 ≤ l) (k1 k2 : EuclideanSpace ℝ (Fin n))
    (h1 : k1 ∈ K) (h2 : k2 ∈ K) :
    k1 + l • (k2 - e) ∈ e +ᵥ ((1 + l) • ((-e) +ᵥ K)) := by
  have hc : Convex ℝ ((-e) +ᵥ K) := hK.vadd (-e)
  rw [hc.add_smul zero_le_one hl, one_smul]
  refine ⟨(k1 - e) + l • (k2 - e), ⟨k1 - e, ⟨k1, h1, by simp [sub_eq_neg_add]⟩, l • (k2 - e),
    ⟨k2 - e, ⟨k2, h2, by simp [sub_eq_neg_add]⟩, rfl⟩, rfl⟩, ?_⟩
  simp only [vadd_eq_add]
  abel

end OMA.P504633

open MeasureTheory Metric in
open scoped Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by
  intro n K hK hconv c d r ρ R hr hρ hR hball hsub V W
  have hcK : c ∈ K := hball (mem_closedBall_self hρ.le)
  have hVfin : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hW' : IsCompact (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    hK.add (isCompact_closedBall 0 r)
  have hWfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    hW'.measure_lt_top.ne
  have hl : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hm : 0 ≤ r / R := div_nonneg hr hR.le
  -- upper inclusion
  have hup : K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆
      c +ᵥ ((1 + r / ρ) • ((-c) +ᵥ K)) := by
    rintro _ ⟨k, hk, v, hv, rfl⟩
    rw [mem_closedBall, dist_zero_right] at hv
    by_cases hr0 : r = 0
    · have hv0 : v = 0 := norm_le_zero_iff.1 (hr0 ▸ hv)
      have := OMA.P504633.mem_homothety K hconv c (r / ρ) hl k c hk hcK
      simpa [hv0] using this
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      have hk2 : c + (ρ / r) • v ∈ K := by
        apply hball
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hρ hrpos)]
        calc ρ / r * ‖v‖ ≤ ρ / r * r := by gcongr
          _ = ρ := div_mul_cancel₀ ρ hr0
      have := OMA.P504633.mem_homothety K hconv c (r / ρ) hl k _ hk hk2
      have e : (r / ρ) • (c + (ρ / r) • v - c) = v := by
        rw [add_sub_cancel_left, smul_smul,
          show r / ρ * (ρ / r) = 1 by field_simp, one_smul]
      rw [e] at this
      exact this
  -- lower inclusion
  have hlow : d +ᵥ ((1 + r / R) • ((-d) +ᵥ K)) ⊆
      K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    have hc : Convex ℝ ((-d) +ᵥ K) := hconv.vadd (-d)
    rw [hc.add_smul zero_le_one hm, one_smul]
    rintro _ ⟨_, ⟨_, ⟨k1, hk1, rfl⟩, _, ⟨_, ⟨k2, hk2, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨k1, hk1, (r / R) • ((-d) +ᵥ k2), ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hm]
      have h2 := hsub hk2
      rw [mem_closedBall, dist_eq_norm] at h2
      have : ‖(-d) +ᵥ k2‖ ≤ R := by
        rw [vadd_eq_add, neg_add_eq_sub]; exact h2
      calc r / R * ‖(-d) +ᵥ k2‖ ≤ r / R * R := by gcongr
        _ = r := div_mul_cancel₀ r hR.ne'
    · simp only [vadd_eq_add]
      abel
  have hU := measure_mono (μ := volume) hup
  have hL := measure_mono (μ := volume) hlow
  rw [OMA.P504633.vol_homothety K c _ (by linarith)] at hU
  rw [OMA.P504633.vol_homothety K d _ (by linarith)] at hL
  have hU' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVfin) hU
  have hL' := ENNReal.toReal_mono hWfin hL
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by linarith) n)] at hU' hL'
  constructor
  · show ((1 + r / R) ^ n - 1) * (volume K).toReal ≤
      (volume (K + closedBall 0 r)).toReal - (volume K).toReal
    linarith
  · show (volume (K + closedBall 0 r)).toReal - (volume K).toReal ≤
      ((1 + r / ρ) ^ n - 1) * (volume K).toReal
    linarith
