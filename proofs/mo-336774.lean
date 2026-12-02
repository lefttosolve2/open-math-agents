import OMAStatements.S_mo_336774

open Set Metric
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_336774.main := by
  intro E _ _ U hopen h0 hconv hbdd
  have habs : Absorbent ℝ U := absorbent_nhds_zero (hopen.mem_nhds h0)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨R₀, hRU⟩ := hbdd.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hUR : U ⊆ closedBall (0 : E) R :=
    hRU.trans (closedBall_subset_closedBall (le_max_left R₀ 1))
  have hsubadd : ∀ x y : E, gauge U (x + y) ≤ gauge U x + gauge U y :=
    gauge_add_le hconv habs
  have hhom : ∀ (t : ℝ) (x : E), 0 ≤ t → gauge U (t • x) = t * gauge U x :=
    fun t x ht => gauge_smul_of_nonneg ht x
  -- Upper bound: gauge U x ≤ (2 / r) * ‖x‖ using closedBall 0 (r/2) ⊆ ball 0 r ⊆ U
  have hle : ∀ x : E, gauge U x ≤ (2 / r) * ‖x‖ := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [gauge_zero]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hcpos : 0 < (2 / r) * ‖x‖ := by positivity
      apply gauge_le_of_mem hcpos.le
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcpos.ne']
      apply hrU
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
      have : ((2 / r) * ‖x‖)⁻¹ * ‖x‖ = r / 2 := by
        field_simp [hr.ne', hxpos.ne']
      rw [this]
      linarith
  -- Lower bound: ‖x‖ / R ≤ gauge U x using U ⊆ closedBall 0 R
  have hge' : ∀ x : E, ‖x‖ / R ≤ gauge U x := by
    intro x
    rw [gauge]
    apply le_csInf
    · refine ⟨(2 / r) * ‖x‖ + 1, by positivity, ?_⟩
      have hcpos : 0 < (2 / r) * ‖x‖ + 1 := by positivity
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcpos.ne']
      apply hrU
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
      rw [inv_mul_lt_iff₀ hcpos]
      have : (2 / r) * ‖x‖ * r = 2 * ‖x‖ := by field_simp [hr.ne']
      have hnn : 0 ≤ ‖x‖ := norm_nonneg x
      nlinarith
    · rintro t ⟨ht, hxt⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne'] at hxt
      have hball := hUR hxt
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)] at hball
      rw [div_le_iff₀ hRpos]
      have h1 : t⁻¹ * ‖x‖ * t ≤ R * t := mul_le_mul_of_nonneg_right hball ht.le
      have h2 : t⁻¹ * ‖x‖ * t = ‖x‖ := by field_simp [ht.ne']
      linarith
  refine ⟨?_, ?_, hhom, hsubadd, ?_⟩
  · -- Continuity via Lipschitz bound |gauge U x - gauge U y| ≤ (2/r) * ‖x - y‖
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε * (r / 2), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : gauge U y ≤ gauge U x + gauge U (y - x) := by
      have := hsubadd x (y - x); rwa [add_sub_cancel] at this
    have h2 : gauge U x ≤ gauge U y + gauge U (x - y) := by
      have := hsubadd y (x - y); rwa [add_sub_cancel] at this
    have hxy1 : gauge U (y - x) ≤ (2 / r) * ‖y - x‖ := hle (y - x)
    have hxy2 : gauge U (x - y) ≤ (2 / r) * ‖x - y‖ := hle (x - y)
    have hdist : ‖y - x‖ < ε * (r / 2) := by simpa [dist_eq_norm] using hy
    have hdist' : ‖x - y‖ < ε * (r / 2) := by rwa [norm_sub_rev]
    have hmul1 : (2 / r) * ‖y - x‖ < ε := by
      have := mul_lt_mul_of_pos_left hdist (by positivity : (0 : ℝ) < 2 / r)
      have heq : (2 / r) * (ε * (r / 2)) = ε := by field_simp [hr.ne']
      linarith
    have hmul2 : (2 / r) * ‖x - y‖ < ε := by
      have := mul_lt_mul_of_pos_left hdist' (by positivity : (0 : ℝ) < 2 / r)
      have heq : (2 / r) * (ε * (r / 2)) = ε := by field_simp [hr.ne']
      linarith
    constructor <;> linarith
  · intro x
    refine ⟨gauge_nonneg x, ?_⟩
    constructor
    · intro hgx
      have h1 := hge' x
      rw [hgx, div_le_iff₀ hRpos, zero_mul] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg x))
    · rintro rfl; exact gauge_zero
  · ext x
    simp only [Set.mem_setOf_eq]
    constructor
    · intro hlt
      -- gauge U x < 1 → ∃ t ∈ (0, 1) with x ∈ t • U
      have hne : {t : ℝ | 0 < t ∧ x ∈ t • U}.Nonempty := by
        refine ⟨(2 / r) * ‖x‖ + 1, by positivity, ?_⟩
        have hcpos : 0 < (2 / r) * ‖x‖ + 1 := by positivity
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ hcpos.ne']
        apply hrU
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcpos)]
        rw [inv_mul_lt_iff₀ hcpos]
        have : (2 / r) * ‖x‖ * r = 2 * ‖x‖ := by field_simp [hr.ne']
        have hnn : 0 ≤ ‖x‖ := norm_nonneg x
        nlinarith
      obtain ⟨t, ⟨htpos, hxt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun s hs => hs.1.le⟩ hne).mp hlt
      obtain ⟨u, hu, htu⟩ := hxt
      have hmem : (1 - t) • (0 : E) + t • u ∈ U :=
        hconv h0 hu (by linarith) htpos.le (by ring)
      simpa [htu] using hmem
    · intro hxU
      -- Since U is open and x ∈ U, ∃ c > 1 with c • x ∈ U, so gauge U x ≤ c⁻¹ < 1
      have hcont_smul : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
      have hpre : IsOpen ((fun t : ℝ => t • x) ⁻¹' U) := hopen.preimage hcont_smul
      have h1mem : (1 : ℝ) ∈ (fun t : ℝ => t • x) ⁻¹' U := by simpa using hxU
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hpre 1 h1mem
      let c : ℝ := 1 + δ / 2
      have hc1 : 1 < c := by dsimp [c]; linarith
      have hcpos : 0 < c := by linarith
      have hcx : c • x ∈ U := hδU (by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp [c]
        rw [show 1 + δ / 2 - 1 = δ / 2 by ring, abs_of_pos (by linarith)]
        linarith)
      have hle_inv : gauge U x ≤ c⁻¹ := by
        apply gauge_le_of_mem (inv_nonneg.mpr hcpos.le)
        rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hcpos.ne'), inv_inv]
        exact hcx
      have hinv_lt : c⁻¹ < 1 := (inv_lt_one_iff₀.mpr (Or.inr hc1))
      exact lt_of_le_of_lt hle_inv hinv_lt
