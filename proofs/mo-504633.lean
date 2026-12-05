import OMAStatements.S_mo_504633
open OMA.S_mo_504633
open MeasureTheory Metric
open scoped Pointwise
namespace OMAAux_S_mo_504633
open MeasureTheory Metric
open scoped Pointwise
theorem main_aux :
    ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
      IsCompact K → Convex ℝ K →
      ∀ (c d : EuclideanSpace ℝ (Fin n)) (r ρ R : ℝ),
        0 ≤ r → 0 < ρ → 0 < R → closedBall c ρ ⊆ K → K ⊆ closedBall d R →
        let V := (volume K).toReal
        let W := (volume (K + closedBall 0 r)).toReal
        ((1 + r / R)^n - 1) * V ≤ W - V ∧
          W - V ≤ ((1 + r / ρ)^n - 1) * V  := by
  intro n K hKc hKx c d r ρ R hr hρ hR hcK hKR
  dsimp only
  have hcK' : c ∈ K := hcK (mem_closedBall_self hρ.le)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hvol : ∀ (t : ℝ), 0 ≤ t → ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n)),
      (volume (w +ᵥ t • S)).toReal = t ^ n * (volume S).toReal := by
    intro t ht S w
    rw [measure_vadd, Measure.addHaar_smul, hdim, abs_of_nonneg (pow_nonneg ht n),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht n)]
  have hfin : volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
    (hKc.add (isCompact_closedBall _ _)).measure_lt_top.ne
  have hup : K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ (-(r / ρ) • c) +ᵥ (1 + r / ρ) • K := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have hyr : ‖y‖ ≤ r := by simpa using hy
    have hz : c + (ρ / r) • y ∈ K := by
      apply hcK
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hρ.le hr)]
      rcases hr.eq_or_lt with h0 | h0
      · rw [← h0]; simpa using hρ.le
      · calc ρ / r * ‖y‖ ≤ ρ / r * r := mul_le_mul_of_nonneg_left hyr (div_nonneg hρ.le hr)
          _ = ρ := div_mul_cancel₀ ρ h0.ne'
    have hy' : (r / ρ) • (ρ / r) • y = y := by
      rcases hr.eq_or_lt with h0 | h0
      · have : y = 0 := by
          rw [← h0] at hyr
          exact norm_le_zero_iff.1 hyr
        simp [this]
      · rw [smul_smul]
        have : r / ρ * (ρ / r) = 1 := by field_simp
        rw [this, one_smul]
    have hmem : x + (r / ρ) • (c + (ρ / r) • y) ∈ (1 + r / ρ) • K := by
      rw [hKx.add_smul zero_le_one (div_nonneg hr hρ.le), one_smul]
      exact Set.add_mem_add hx (Set.smul_mem_smul_set hz)
    refine Set.mem_vadd_set.2 ⟨_, hmem, ?_⟩
    rw [smul_add, hy', vadd_eq_add, neg_smul]
    abel
  have hlow : ((r / R) • (-d)) +ᵥ (1 + r / R) • K ⊆ K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.1 hw
    rw [hKx.add_smul zero_le_one (div_nonneg hr hR.le), one_smul] at hu
    obtain ⟨x, hx, _, ⟨z, hz, rfl⟩, rfl⟩ := hu
    have hzd : ‖z - d‖ ≤ R := by
      have := hKR hz
      rwa [mem_closedBall, dist_eq_norm] at this
    have hb : (r / R) • (z - d) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hR.le)]
      calc r / R * ‖z - d‖ ≤ r / R * R := mul_le_mul_of_nonneg_left hzd (div_nonneg hr hR.le)
        _ = r := div_mul_cancel₀ r hR.ne'
    refine ⟨x, hx, _, hb, ?_⟩
    simp only [vadd_eq_add, smul_sub, smul_neg]
    abel
  have h1 : (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal
      ≤ (1 + r / ρ) ^ n * (volume K).toReal := by
    rw [← hvol (1 + r / ρ) (by positivity) K (-(r / ρ) • c)]
    refine ENNReal.toReal_mono ?_ (measure_mono hup)
    rw [measure_vadd, Measure.addHaar_smul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hKc.measure_lt_top.ne
  have h2 : (1 + r / R) ^ n * (volume K).toReal
      ≤ (volume (K + closedBall (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
    rw [← hvol (1 + r / R) (by positivity) K ((r / R) • (-d))]
    exact ENNReal.toReal_mono hfin (measure_mono hlow)
  constructor <;> linarith
end OMAAux_S_mo_504633

theorem OMA.solution : type_of% @OMA.S_mo_504633.main := by exact @OMAAux_S_mo_504633.main_aux
