import OMAStatements.S_mo_369959

open scoped Topology

section LatticeHelpers

lemma lattice_basis_data {g : ℕ} {Γ : AddSubgroup (Fin g → ℂ)}
    (hΓ : OMA.S_mo_369959.IsLattice g Γ) :
    ∃ (v : Fin (2 * g) → (Fin g → ℂ)) (eC : (Fin g → ℂ) ≃L[ℝ] (Fin (2 * g) → ℝ)),
      (∀ i j : Fin (2 * g), eC (v j) i = if i = j then 1 else 0) ∧
      (∀ x : Fin g → ℂ, x ∈ Γ ↔ ∀ i : Fin (2 * g), ∃ n : ℤ, eC x i = (n : ℝ)) ∧
      (∀ n : Fin (2 * g) → ℤ, (∑ i : Fin (2 * g), (n i : ℤ) • v i) ∈ Γ) := by
  rcases hΓ with ⟨v, hv, hcl⟩
  have hfr : Module.finrank ℝ (Fin g → ℂ) = 2 * g := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have hsp : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv, Fintype.card_fin, hfr])
  let b : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ) := Module.Basis.mk hv (by rw [hsp])
  let eC : (Fin g → ℂ) ≃L[ℝ] (Fin (2 * g) → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hev : ∀ i j : Fin (2 * g), eC (v j) i = if i = j then 1 else 0 := by
    intro i j
    have hbv : b j = v j := Module.Basis.mk_apply _ _ j
    change b.equivFun (v j) i = _
    rw [← hbv, b.equivFun_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hsum_mem : ∀ n : Fin (2 * g) → ℤ, (∑ i : Fin (2 * g), (n i : ℤ) • v i) ∈ Γ := by
    intro n
    rw [hcl]
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  refine ⟨v, eC, hev, ?_, hsum_mem⟩
  intro x
  constructor
  · intro hx
    rw [hcl] at hx
    refine AddSubgroup.closure_induction (p := fun y _ => ∀ i, ∃ n : ℤ, eC y i = (n : ℝ))
      ?_ ?_ ?_ ?_ hx
    · rintro y ⟨j, rfl⟩ i
      rw [hev i j]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · intro i; exact ⟨0, by simp⟩
    · intro y z _ _ hy hz i
      rcases hy i with ⟨ny, hny⟩
      rcases hz i with ⟨nz, hnz⟩
      exact ⟨ny + nz, by simp [map_add, hny, hnz]⟩
    · intro y _ hy i
      rcases hy i with ⟨ny, hny⟩
      exact ⟨-ny, by simp [map_neg, hny]⟩
  · intro hx
    choose n hn using hx
    let y : Fin g → ℂ := ∑ j : Fin (2 * g), (n j : ℝ) • v j
    have hy_eq : eC y = eC x := by
      ext i
      simp only [y, map_sum, eC.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hev]
      simp [hn i]
    rw [← eC.injective hy_eq]
    have hy_z : y = ∑ j : Fin (2 * g), (n j : ℤ) • v j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℝ (n j) (v j)]
    rw [hy_z]
    exact hsum_mem n

lemma isClosed_int_range : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro r hr
  have hfl : (Int.floor r : ℝ) < r :=
    lt_of_le_of_ne (Int.floor_le r) (fun h => hr ⟨Int.floor r, h⟩)
  have hce : r < (Int.floor r : ℝ) + 1 := Int.lt_floor_add_one r
  refine mem_nhds_iff.mpr ⟨Set.Ioo (Int.floor r : ℝ) ((Int.floor r : ℝ) + 1), ?_, isOpen_Ioo, hfl, hce⟩
  rintro x ⟨hx1, hx2⟩ ⟨n, rfl⟩
  have h1 : Int.floor r < n := by exact_mod_cast hx1
  have h2 : n < Int.floor r + 1 := by exact_mod_cast hx2
  omega

lemma isClosed_lattice {g : ℕ} {Γ : AddSubgroup (Fin g → ℂ)}
    (hΓ : OMA.S_mo_369959.IsLattice g Γ) : IsClosed (Γ : Set (Fin g → ℂ)) := by
  rcases lattice_basis_data hΓ with ⟨_, eC, _, hmem, _⟩
  have heq : (Γ : Set (Fin g → ℂ)) =
      ⋂ i : Fin (2 * g), (fun x => eC x i) ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext x
    simp [Set.mem_iInter, hmem, eq_comm]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_int_range.preimage ?_
  exact (continuous_apply i).comp eC.continuous

lemma preconnected_int_const {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsPreconnected S) {φ : E → ℝ} (hφ : ContinuousOn φ S)
    (hint : ∀ x ∈ S, ∃ n : ℤ, φ x = (n : ℝ)) :
    ∀ x ∈ S, ∀ y ∈ S, φ x = φ y := by
  intro x hx y hy
  rcases hint y hy with ⟨n, hn⟩
  have himg : IsPreconnected (φ '' S) := hS.image φ hφ
  let U : Set ℝ := Set.Ioo ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2)
  let V : Set ℝ := Set.Iio ((n : ℝ) - 1 / 2) ∪ Set.Ioi ((n : ℝ) + 1 / 2)
  have hsub : φ '' S ⊆ U ∪ V := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hint z hz with ⟨m, hm⟩
    rw [hm]
    rcases lt_trichotomy m n with hlt | heq | hgt
    · right; left
      have : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show m ≤ n - 1 by omega)
      change (m : ℝ) < (n : ℝ) - 1 / 2
      linarith
    · left
      rw [heq]
      change (n : ℝ) - 1 / 2 < (n : ℝ) ∧ (n : ℝ) < (n : ℝ) + 1 / 2
      constructor <;> linarith
    · right; right
      have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      change (n : ℝ) + 1 / 2 < (m : ℝ)
      linarith
  have hUV : U ∩ V = ∅ := by
    ext r
    simp only [U, V, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro ⟨h1, h2⟩ h3
    rcases h3 with h3 | h3 <;> linarith
  have hneU : (φ '' S ∩ U).Nonempty := by
    refine ⟨φ y, Set.mem_image_of_mem _ hy, ?_⟩
    rw [hn]
    change (n : ℝ) - 1 / 2 < (n : ℝ) ∧ (n : ℝ) < (n : ℝ) + 1 / 2
    constructor <;> linarith
  have hsubU : φ '' S ⊆ U := by
    have hdisj := himg.subset_or_subset isOpen_Ioo (isOpen_Iio.union isOpen_Ioi)
      (Set.disjoint_iff_inter_eq_empty.mpr hUV) hsub
    rcases hdisj with h1 | h2
    · exact h1
    · exfalso
      rcases hneU with ⟨r, hr1, hr2⟩
      have hrV := h2 hr1
      have : r ∈ U ∩ V := ⟨hr2, hrV⟩
      rw [hUV] at this
      exact this
  have hxU : φ x ∈ U := hsubU (Set.mem_image_of_mem _ hx)
  rcases hint x hx with ⟨m, hm⟩
  rw [hm] at hxU
  have hm_eq : m = n := by
    by_contra hne
    rcases lt_trichotomy m n with hlt | hlt | hgt
    · have : (m : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast (show m ≤ n - 1 by omega)
      linarith [hxU.1]
    · exact hne hlt
    · have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show n + 1 ≤ m by omega)
      linarith [hxU.2]
  rw [hm, hn, hm_eq]

lemma lattice_const_on_preconnected {g : ℕ} {Γ : AddSubgroup (Fin g → ℂ)}
    (hΓ : OMA.S_mo_369959.IsLattice g Γ) {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsPreconnected S) {h : E → (Fin g → ℂ)} (hh : ContinuousOn h S)
    (hmem : ∀ x ∈ S, h x ∈ Γ) :
    ∀ x ∈ S, ∀ y ∈ S, h x = h y := by
  rcases lattice_basis_data hΓ with ⟨_, eC, _, hΓmem, _⟩
  intro x hx y hy
  apply eC.injective
  ext i
  refine preconnected_int_const hS ((continuous_apply i).comp_continuousOn (eC.continuous.comp_continuousOn hh)) ?_ x hx y hy
  intro z hz
  exact (hΓmem (h z)).mp (hmem z hz) i

lemma lattice_compact_fundamental {g : ℕ} {Γ : AddSubgroup (Fin g → ℂ)}
    (hΓ : OMA.S_mo_369959.IsLattice g Γ) :
    ∃ K : Set (Fin g → ℂ), IsCompact K ∧ ∀ x : Fin g → ℂ, ∃ y ∈ K, ∃ γ ∈ Γ, x = y + γ := by
  rcases lattice_basis_data hΓ with ⟨v, eC, hev, _, hsum_mem⟩
  let Q : Set (Fin (2 * g) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  refine ⟨eC ⁻¹' Q, eC.toHomeomorph.isCompact_preimage.mpr hQ, ?_⟩
  intro x
  let n : Fin (2 * g) → ℤ := fun i => Int.floor (eC x i)
  let γ : Fin g → ℂ := ∑ i : Fin (2 * g), (n i : ℤ) • v i
  refine ⟨x - γ, ?_, γ, hsum_mem n, (sub_add_cancel x γ).symm⟩
  intro i _
  have hγ_r : γ = ∑ i : Fin (2 * g), (n i : ℝ) • v i := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (Int.cast_smul_eq_zsmul ℝ (n j) (v j)).symm
  have heγ : eC γ i = (n i : ℝ) := by
    rw [hγ_r]
    simp only [map_sum, eC.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hev]
    simp
  rw [map_sub, Pi.sub_apply, heγ]
  exact ⟨sub_nonneg.mpr (Int.floor_le (eC x i)), by linarith [Int.lt_floor_add_one (eC x i)]⟩

end LatticeHelpers

section HolomorphicTorus

lemma local_fderiv_bound {g : ℕ} {U : Set (Fin g → ℂ)} (hU : IsOpen U)
    {F : (Fin g → ℂ) → (Fin g → ℂ)} (hF : DifferentiableOn ℂ F U) {z₀ : Fin g → ℂ} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ C : ℝ, ∀ z ∈ Metric.ball z₀ r, ‖fderiv ℂ F z‖ ≤ C := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  have hcb_sub : Metric.closedBall z₀ (δ / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hδ_sub
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ (δ / 2)).exists_bound_of_continuousOn
    (hF.continuousOn.mono hcb_sub)
  let M' : ℝ := max M 0
  have hM' : ∀ w ∈ Metric.closedBall z₀ (δ / 2), ‖F w‖ ≤ M' := fun w hw =>
    (hM w hw).trans (le_max_left M 0)
  have hr_pos : 0 < δ / 4 := by linarith
  refine ⟨δ / 4, hr_pos, M' / (δ / 4), ?_⟩
  intro z hz
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (le_max_right M 0) hr_pos.le) fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  · let v₀ : Fin g → ℂ := ((‖v‖ : ℂ)⁻¹) • v
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hv_norm]
    have hv_eq : (‖v‖ : ℂ) • v₀ = v := by
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_norm), one_smul]
    have hscale : ‖(fderiv ℂ F z) v‖ = ‖v‖ * ‖(fderiv ℂ F z) v₀‖ := by
      conv_lhs => rw [← hv_eq, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
    rw [hscale, mul_comm (M' / (δ / 4)) ‖v‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
    let W : Set ℂ := {s : ℂ | z + s • v₀ ∈ Metric.ball z₀ (δ / 2)}
    have hW : IsOpen W :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hcbW : Metric.closedBall (0 : ℂ) (δ / 4) ⊆ W := by
      intro s hs
      rw [Metric.mem_closedBall, dist_zero_right] at hs
      change z + s • v₀ ∈ Metric.ball z₀ (δ / 2)
      rw [Metric.mem_ball, dist_eq_norm,
        show z + s • v₀ - z₀ = (z - z₀) + s • v₀ by abel]
      have h1 : ‖z - z₀‖ < δ / 4 := by simpa [dist_eq_norm] using hz
      have h2 : ‖s • v₀‖ ≤ δ / 4 := by
        rw [norm_smul, hv₀_norm, mul_one]
        exact hs
      calc ‖(z - z₀) + s • v₀‖ ≤ ‖z - z₀‖ + ‖s • v₀‖ := norm_add_le _ _
        _ < δ / 4 + δ / 4 := add_lt_add_of_lt_of_le h1 h2
        _ = δ / 2 := by ring
    let φ : ℂ → (Fin g → ℂ) := fun s => F (z + s • v₀)
    have hφ_diff : DifferentiableOn ℂ φ W := by
      intro s hs
      have hsU : z + s • v₀ ∈ U := hδ_sub (Metric.ball_subset_ball (by linarith) hs)
      have hFs := (hF.differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z + τ • v₀) v₀ s := by
        simpa using ((hasDerivAt_id s).smul_const v₀).const_add z
      exact (hFs.comp_hasDerivAt s hlin).differentiableAt.differentiableWithinAt
    have h0U : z ∈ U := hδ_sub (Metric.ball_subset_ball (by linarith) hz)
    have hder0 : (fderiv ℂ F z) v₀ = deriv φ 0 := by
      have hFz : HasFDerivAt F (fderiv ℂ F z) (z + (0 : ℂ) • v₀) := by
        simpa using (hF.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z + τ • v₀) v₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v₀).const_add z
      exact (hFz.comp_hasDerivAt 0 hlin).deriv.symm
    have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      hW hcbW hφ_diff (Metric.mem_ball_self hr_pos)
    rw [hder0, ← hcauchy]
    have hcirc := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := δ / 4)
      (C := ((δ / 4) ^ 2)⁻¹ * M') hr_pos.le (f := fun s => ((s - 0) ^ 2)⁻¹ • φ s) fun s hs => by
        have hs_norm : ‖s‖ = δ / 4 := by simpa [Metric.mem_sphere, dist_zero_right] using hs
        rw [norm_smul, norm_inv, norm_pow, sub_zero, hs_norm]
        exact mul_le_mul_of_nonneg_left
          (hM' _ (Metric.ball_subset_closedBall (hcbW (Metric.sphere_subset_closedBall hs))))
          (by positivity)
    have hnorm_pi : ‖(2 * ↑Real.pi * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_smul, hnorm_pi]
    calc (2 * Real.pi)⁻¹ * ‖∮ (s : ℂ) in C(0, δ / 4), ((s - 0) ^ 2)⁻¹ • φ s‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (δ / 4) * (((δ / 4) ^ 2)⁻¹ * M')) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
      _ = M' / (δ / 4) := by field_simp [Real.pi_pos.ne', hr_pos.ne']

lemma compact_fderiv_bound {g : ℕ} {U : Set (Fin g → ℂ)} (hU : IsOpen U)
    {F : (Fin g → ℂ) → (Fin g → ℂ)} (hF : DifferentiableOn ℂ F U)
    {K : Set (Fin g → ℂ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z ∈ K, ‖fderiv ℂ F z‖ ≤ L := by
  have hloc : ∀ z : Fin g → ℂ, ∃ r > 0, ∃ C : ℝ, z ∈ K → ∀ w ∈ Metric.ball z r, ‖fderiv ℂ F w‖ ≤ C := by
    intro z
    by_cases hz : z ∈ K
    · obtain ⟨r, hr, C, hC⟩ := local_fderiv_bound hU hF (hKU hz)
      exact ⟨r, hr, C, fun _ => hC⟩
    · exact ⟨1, zero_lt_one, 0, fun h => (hz h).elim⟩
  choose r hr C hC using hloc
  have hcov : K ⊆ ⋃ z ∈ K, Metric.ball z (r z) := fun z hz =>
    Set.mem_biUnion hz (Metric.mem_ball_self (hr z))
  rcases hK.elim_finite_subcover_image (fun z _ => Metric.isOpen_ball) hcov with
    ⟨t, htK, ht_fin, htcov⟩
  refine ⟨∑ z ∈ ht_fin.toFinset, max (C z) 0,
    Finset.sum_nonneg fun z _ => le_max_right _ _, fun w hw => ?_⟩
  rcases Set.mem_iUnion₂.mp (htcov hw) with ⟨z, hzt, hwz⟩
  have hCz : ‖fderiv ℂ F w‖ ≤ max (C z) 0 :=
    (hC z (htK hzt) w hwz).trans (le_max_left _ _)
  exact hCz.trans (Finset.single_le_sum (fun u _ => le_max_right (C u) 0)
    (ht_fin.mem_toFinset.mpr hzt))

lemma differentiable_slice_fderiv {g : ℕ} {U : Set (Fin g → ℂ)} (hU : IsOpen U)
    {F : (Fin g → ℂ) → (Fin g → ℂ)} (hF : DifferentiableOn ℂ F U)
    {z₀ : Fin g → ℂ} (hz₀ : z₀ ∈ U) (x₀ v : Fin g → ℂ) :
    DifferentiableAt ℂ (fun t : ℂ => (fderiv ℂ F (z₀ + t • x₀)) v) 0 := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let R : ℝ := δ / (4 * (‖x₀‖ + ‖v‖ + 1))
  have hR_pos : 0 < R := by positivity
  have hts_mem : ∀ t ∈ Metric.closedBall (0 : ℂ) R, ∀ s ∈ Metric.closedBall (0 : ℂ) R,
      z₀ + t • x₀ + s • v ∈ Metric.ball z₀ δ := by
    intro t ht s hs
    rw [Metric.mem_closedBall, dist_zero_right] at ht hs
    rw [Metric.mem_ball, dist_eq_norm, show z₀ + t • x₀ + s • v - z₀ = t • x₀ + s • v by abel]
    have h1 : ‖t • x₀ + s • v‖ ≤ R * (‖x₀‖ + ‖v‖) := by
      calc ‖t • x₀ + s • v‖ ≤ ‖t • x₀‖ + ‖s • v‖ := norm_add_le _ _
        _ = ‖t‖ * ‖x₀‖ + ‖s‖ * ‖v‖ := by rw [norm_smul, norm_smul]
        _ ≤ R * ‖x₀‖ + R * ‖v‖ :=
          add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
        _ = R * (‖x₀‖ + ‖v‖) := by ring
    have h2 : R * (‖x₀‖ + ‖v‖) < δ := by
      have hden : (0 : ℝ) < ‖x₀‖ + ‖v‖ + 1 := by positivity
      calc R * (‖x₀‖ + ‖v‖) < R * (‖x₀‖ + ‖v‖ + 1) :=
            mul_lt_mul_of_pos_left (by linarith) hR_pos
        _ = δ / 4 := by dsimp [R]; field_simp [hden.ne']
        _ < δ := by linarith
    exact lt_of_le_of_lt h1 h2
  let K₀ : Set (Fin g → ℂ) :=
    (fun p : ℂ × ℂ => z₀ + p.1 • x₀ + p.2 • v) ''
      (Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) R)
  have hK₀_comp : IsCompact K₀ :=
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R)).image
      ((continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const))
  have hK₀_sub : K₀ ⊆ U := by
    rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact hδ_sub (hts_mem t ht s hs)
  obtain ⟨L₀, hL₀_nonneg, hL₀⟩ := compact_fderiv_bound hU hF hK₀_comp hK₀_sub
  have hF_lip : ∀ s ∈ Metric.closedBall (0 : ℂ) R, ∀ t₁ ∈ Metric.ball (0 : ℂ) R,
      ∀ t₂ ∈ Metric.ball (0 : ℂ) R,
      ‖F (z₀ + t₂ • x₀ + s • v) - F (z₀ + t₁ • x₀ + s • v)‖ ≤ (L₀ * ‖x₀‖) * ‖t₂ - t₁‖ := by
    intro s hs t₁ ht₁ t₂ ht₂
    refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := fun w : ℂ => F (z₀ + w • x₀ + s • v)) ?_ ?_ (convex_ball (0 : ℂ) R) ht₁ ht₂
    · intro w hw
      have hwU : z₀ + w • x₀ + s • v ∈ U :=
        hδ_sub (hts_mem w (Metric.ball_subset_closedBall hw) s hs)
      have hFw := (hF.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z₀ + τ • x₀ + s • v) x₀ w := by
        simpa using (((hasDerivAt_id w).smul_const x₀).const_add z₀).add_const (s • v)
      exact (hFw.comp_hasDerivAt w hlin).differentiableAt
    · intro w hw
      have hwU : z₀ + w • x₀ + s • v ∈ U :=
        hδ_sub (hts_mem w (Metric.ball_subset_closedBall hw) s hs)
      have hFw := (hF.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z₀ + τ • x₀ + s • v) x₀ w := by
        simpa using (((hasDerivAt_id w).smul_const x₀).const_add z₀).add_const (s • v)
      have hder_w : deriv (fun τ : ℂ => F (z₀ + τ • x₀ + s • v)) w =
          (fderiv ℂ F (z₀ + w • x₀ + s • v)) x₀ :=
        (hFw.comp_hasDerivAt w hlin).deriv
      rw [hder_w]
      have hwK : z₀ + w • x₀ + s • v ∈ K₀ :=
        ⟨(w, s), ⟨Metric.ball_subset_closedBall hw, hs⟩, rfl⟩
      exact ((fderiv ℂ F (z₀ + w • x₀ + s • v)).le_opNorm x₀).trans
        (mul_le_mul_of_nonneg_right (hL₀ _ hwK) (norm_nonneg _))
  let gfun : ℂ → ℝ → (Fin g → ℂ) := fun t θ =>
    deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0) ^ 2)⁻¹ • F (z₀ + t • x₀ + circleMap 0 R θ • v)
  let F' : ℝ → (Fin g → ℂ) := fun θ =>
    deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0) ^ 2)⁻¹ •
      ((fderiv ℂ F (z₀ + circleMap 0 R θ • v)) x₀)
  have hrep : ∀ t ∈ Metric.ball (0 : ℂ) R,
      (fderiv ℂ F (z₀ + t • x₀)) v =
        (2 * ↑Real.pi * Complex.I)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi), gfun t θ := by
    intro t ht
    let W : Set ℂ := {s : ℂ | z₀ + t • x₀ + s • v ∈ Metric.ball z₀ δ}
    have hW : IsOpen W :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hcbW : Metric.closedBall (0 : ℂ) R ⊆ W := fun s hs =>
      hts_mem t (Metric.ball_subset_closedBall ht) s hs
    let φ : ℂ → (Fin g → ℂ) := fun s => F (z₀ + t • x₀ + s • v)
    have hφ_diff : DifferentiableOn ℂ φ W := by
      intro s hs
      have hsU : z₀ + t • x₀ + s • v ∈ U := hδ_sub hs
      have hFs := (hF.differentiableAt (hU.mem_nhds hsU)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z₀ + t • x₀ + τ • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add (z₀ + t • x₀)
      exact (hFs.comp_hasDerivAt s hlin).differentiableAt.differentiableWithinAt
    have htU : z₀ + t • x₀ ∈ U := by
      have hm := hts_mem t (Metric.ball_subset_closedBall ht) 0 (Metric.mem_closedBall_self hR_pos.le)
      rw [zero_smul, add_zero] at hm
      exact hδ_sub hm
    have hder0 : (fderiv ℂ F (z₀ + t • x₀)) v = deriv φ 0 := by
      have hFt : HasFDerivAt F (fderiv ℂ F (z₀ + t • x₀)) (z₀ + t • x₀ + (0 : ℂ) • v) := by
        simpa using (hF.differentiableAt (hU.mem_nhds htU)).hasFDerivAt
      have hlin : HasDerivAt (fun τ : ℂ => z₀ + t • x₀ + τ • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (z₀ + t • x₀)
      exact (hFt.comp_hasDerivAt 0 hlin).deriv.symm
    have hcauchy := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      hW hcbW hφ_diff (Metric.mem_ball_self hR_pos)
    rw [hder0, ← hcauchy]
    rfl
  have hcm_norm : ∀ θ : ℝ, ‖circleMap 0 R θ‖ = R := fun θ => by
    simp [circleMap, Real.norm_of_nonneg hR_pos.le, Complex.norm_exp_ofReal_mul_I]
  have hdcm_norm : ∀ θ : ℝ, ‖deriv (circleMap 0 R) θ‖ = R := fun θ => by
    rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, hcm_norm θ]
  have hcm_cb : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.closedBall (0 : ℂ) R := fun θ => by
    rw [Metric.mem_closedBall, dist_zero_right, hcm_norm θ]
  have hpt : ∀ θ : ℝ, HasDerivAt (fun t : ℂ => gfun t θ) (F' θ) 0 := by
    intro θ
    have hUθ : z₀ + circleMap 0 R θ • v ∈ U := by
      have hm := hts_mem 0 (Metric.mem_closedBall_self hR_pos.le) (circleMap 0 R θ) (hcm_cb θ)
      rw [zero_smul, add_zero] at hm
      exact hδ_sub hm
    have hFθ : HasFDerivAt F (fderiv ℂ F (z₀ + circleMap 0 R θ • v))
        (z₀ + (0 : ℂ) • x₀ + circleMap 0 R θ • v) := by
      simpa using (hF.differentiableAt (hU.mem_nhds hUθ)).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℂ => z₀ + t • x₀ + circleMap 0 R θ • v) x₀ 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).smul_const x₀).const_add z₀).add_const
        (circleMap 0 R θ • v)
    have hcomp : HasDerivAt (fun t : ℂ => F (z₀ + t • x₀ + circleMap 0 R θ • v))
        ((fderiv ℂ F (z₀ + circleMap 0 R θ • v)) x₀) 0 :=
      hFθ.comp_hasDerivAt 0 hlin
    exact (hcomp.const_smul ((circleMap 0 R θ - 0) ^ 2)⁻¹).const_smul (deriv (circleMap 0 R) θ)
  have h_aesm_g : ∀ t ∈ Metric.ball (0 : ℂ) R, Continuous (gfun t) := by
    intro t ht
    have hF_cont : Continuous (fun θ : ℝ => F (z₀ + t • x₀ + circleMap 0 R θ • v)) := by
      refine hF.continuousOn.comp_continuous ?_ fun θ => ?_
      · exact (continuous_const.add ((continuous_circleMap 0 R).smul continuous_const))
      · exact hδ_sub (hts_mem t (Metric.ball_subset_closedBall ht) (circleMap 0 R θ) (hcm_cb θ))
    have hd_cont : Continuous (fun θ : ℝ => deriv (circleMap 0 R) θ) := by
      have : (fun θ : ℝ => deriv (circleMap 0 R) θ) = fun θ => circleMap 0 R θ * Complex.I := by
        ext θ; rw [deriv_circleMap]
      rw [this]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hinv_cont : Continuous (fun θ : ℝ => ((circleMap 0 R θ - 0) ^ 2)⁻¹) := by
      refine Continuous.inv₀ (((continuous_circleMap 0 R).sub continuous_const).pow 2) fun θ => ?_
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, pow_eq_zero_iff]
      intro h0
      have := hcm_norm θ
      rw [h0, norm_zero] at this
      linarith
    exact hd_cont.smul (hinv_cont.smul hF_cont)
  have h_aesm_F' : MeasureTheory.AEStronglyMeasurable F'
      (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    let N₀ : ℕ := Nat.ceil (2 / R) + 1
    let tseq : ℕ → ℂ := fun n => ((↑(n + N₀ + 1 : ℕ) : ℂ)⁻¹)
    have htseq_mem : ∀ n : ℕ, tseq n ∈ Metric.ball (0 : ℂ) R := by
      intro n
      rw [Metric.mem_ball, dist_zero_right]
      have hN : (2 / R : ℝ) ≤ (N₀ : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      have hpos_r : (0 : ℝ) < (n + N₀ + 1 : ℕ) := by positivity
      have hge : (2 / R : ℝ) < (n + N₀ + 1 : ℕ) := by
        have h1 : (N₀ : ℝ) < (n + N₀ + 1 : ℕ) := by
          exact_mod_cast (show N₀ < n + N₀ + 1 by omega)
        linarith
      rw [norm_inv, Complex.norm_natCast]
      calc ((n + N₀ + 1 : ℕ) : ℝ)⁻¹ < (2 / R)⁻¹ :=
            inv_strictAnti₀ (by positivity) hge
        _ = R / 2 := by field_simp [hR_pos.ne']
        _ < R := by linarith
    let k : ℕ → ℝ → (Fin g → ℂ) := fun n θ =>
      (↑(n + N₀ + 1 : ℕ) : ℂ) • (gfun (tseq n) θ - gfun 0 θ)
    have hk_meas : ∀ n : ℕ, MeasureTheory.AEStronglyMeasurable (k n)
        (MeasureTheory.volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun n =>
      (Continuous.const_smul ((h_aesm_g (tseq n) (htseq_mem n)).sub
        (h_aesm_g 0 (Metric.mem_ball_self hR_pos))) (↑(n + N₀ + 1 : ℕ) : ℂ)).aestronglyMeasurable
    have htseq_tend : Filter.Tendsto tseq Filter.atTop (𝓝[≠] (0 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hreal : Filter.Tendsto (fun n : ℕ => ((↑(n + N₀ + 1 : ℕ) : ℝ)⁻¹))
            Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat (N₀ + 1)))
        exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr
          (fun n => by simp [tseq])
      · exact Filter.Eventually.of_forall fun n =>
          inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    have h_tend : ∀ θ : ℝ, Filter.Tendsto (fun n : ℕ => k n θ) Filter.atTop (𝓝 (F' θ)) := by
      intro θ
      have h0 := (hpt θ).tendsto_slope_zero.comp htseq_tend
      refine h0.congr (fun n => ?_)
      simp [k, tseq]
    exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hk_meas (Filter.Eventually.of_forall h_tend)
  let L : ℝ := R⁻¹ * (L₀ * ‖x₀‖)
  have hL_nonneg : 0 ≤ L := by positivity
  have hint_d := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    (s := Metric.ball (0 : ℂ) R) (bound := fun _ => L) (F := gfun) (F' := F') (x₀ := (0 : ℂ))
    (Metric.ball_mem_nhds 0 hR_pos)
    (Filter.Eventually.mono (Metric.ball_mem_nhds 0 hR_pos) fun t ht =>
      (h_aesm_g t ht).aestronglyMeasurable)
    ((h_aesm_g 0 (Metric.mem_ball_self hR_pos)).intervalIntegrable _ _)
    h_aesm_F'
    (Filter.Eventually.of_forall fun θ _ => lipschitzOnWith_iff_norm_sub_le.mpr fun t₁ ht₁ t₂ ht₂ => by
      have hreal : (Real.nnabs L : ℝ) = L := by
        rw [Real.coe_nnabs, abs_of_nonneg hL_nonneg]
      rw [hreal]
      have hdiff : gfun t₁ θ - gfun t₂ θ =
          deriv (circleMap 0 R) θ • ((circleMap 0 R θ - 0) ^ 2)⁻¹ •
            (F (z₀ + t₁ • x₀ + circleMap 0 R θ • v) - F (z₀ + t₂ • x₀ + circleMap 0 R θ • v)) := by
        simp [gfun, smul_sub]
      rw [hdiff, norm_smul, norm_smul, hdcm_norm θ, norm_inv, norm_pow, sub_zero, hcm_norm θ,
        ← mul_assoc]
      have hlip := hF_lip (circleMap 0 R θ) (hcm_cb θ) t₂ ht₂ t₁ ht₁
      calc R * (R ^ 2)⁻¹ * ‖F (z₀ + t₁ • x₀ + circleMap 0 R θ • v) - F (z₀ + t₂ • x₀ + circleMap 0 R θ • v)‖
          ≤ R * (R ^ 2)⁻¹ * ((L₀ * ‖x₀‖) * ‖t₁ - t₂‖) :=
            mul_le_mul_of_nonneg_left hlip (by positivity)
        _ = L * ‖t₁ - t₂‖ := by dsimp [L]; field_simp [hR_pos.ne'])
    (continuous_const.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun θ _ => hpt θ)).2.const_smul (2 * ↑Real.pi * Complex.I)⁻¹
  exact (hint_d.congr_of_eventuallyEq
    (Filter.Eventually.mono (Metric.ball_mem_nhds 0 hR_pos) fun t ht => hrep t ht)).differentiableAt

lemma local_lift_fderiv_unique {g : ℕ} {Γ Γ' : AddSubgroup (Fin g → ℂ)}
    (hΓ' : OMA.S_mo_369959.IsLattice g Γ')
    {f : ((Fin g → ℂ) ⧸ Γ) → ((Fin g → ℂ) ⧸ Γ')}
    {U₁ U₂ : Set (Fin g → ℂ)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) {x : Fin g → ℂ}
    (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) {F₁ F₂ : (Fin g → ℂ) → (Fin g → ℂ)}
    (hF₁ : DifferentiableOn ℂ F₁ U₁) (hF₂ : DifferentiableOn ℂ F₂ U₂)
    (hL₁ : ∀ z ∈ U₁, (QuotientAddGroup.mk (F₁ z) : (Fin g → ℂ) ⧸ Γ') = f (QuotientAddGroup.mk z))
    (hL₂ : ∀ z ∈ U₂, (QuotientAddGroup.mk (F₂ z) : (Fin g → ℂ) ⧸ Γ') = f (QuotientAddGroup.mk z)) :
    fderiv ℂ F₁ x = fderiv ℂ F₂ x := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hU₁.inter hU₂) x ⟨hx₁, hx₂⟩
  have hmem : ∀ z ∈ Metric.ball x r, F₁ z - F₂ z ∈ Γ' := by
    intro z hz
    have hzu := hr_sub hz
    have hq : (QuotientAddGroup.mk (F₁ z) : (Fin g → ℂ) ⧸ Γ') = QuotientAddGroup.mk (F₂ z) := by
      rw [hL₁ z hzu.1, hL₂ z hzu.2]
    rw [QuotientAddGroup.eq] at hq
    simpa [sub_eq_neg_add] using Γ'.neg_mem hq
  have hdiff : ContinuousOn (fun z => F₁ z - F₂ z) (Metric.ball x r) :=
    (hF₁.mono (hr_sub.trans Set.inter_subset_left)).continuousOn.sub
      (hF₂.mono (hr_sub.trans Set.inter_subset_right)).continuousOn
  have hconst := lattice_const_on_preconnected hΓ' (convex_ball x r).isPreconnected hdiff hmem
  have hev : F₁ =ᶠ[nhds x] fun z => F₂ z + (F₁ x - F₂ x) := by
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with z hz
    have hzx := hconst z hz x (Metric.mem_ball_self hr_pos)
    linear_combination hzx
  have hfd₁ : HasFDerivAt F₁ (fderiv ℂ F₁ x) x :=
    (hF₁.differentiableAt (hU₁.mem_nhds hx₁)).hasFDerivAt
  have hfd₂ : HasFDerivAt (fun z => F₂ z + (F₁ x - F₂ x)) (fderiv ℂ F₂ x) x :=
    ((hF₂.differentiableAt (hU₂.mem_nhds hx₂)).hasFDerivAt).add_const (F₁ x - F₂ x)
  exact (hfd₁.congr_of_eventuallyEq hev.symm).unique hfd₂

lemma holomorphic_torus_map_affine {g : ℕ} {Γ Γ' : AddSubgroup (Fin g → ℂ)}
    (hΓ : OMA.S_mo_369959.IsLattice g Γ) (hΓ' : OMA.S_mo_369959.IsLattice g Γ')
    {f : ((Fin g → ℂ) ⧸ Γ) → ((Fin g → ℂ) ⧸ Γ')}
    (hf : OMA.S_mo_369959.IsHolomorphicTorusMap Γ Γ' f) :
    ∃ (A : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) (b : Fin g → ℂ),
      ∀ x : Fin g → ℂ,
        f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x + b) := by
  let G : (Fin g → ℂ) → ((Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) := fun x =>
    let U := Classical.choose (hf.2 x)
    let hU := Classical.choose_spec (hf.2 x)
    let F := Classical.choose hU.2.2
    fderiv ℂ F x
  have hG_eq : ∀ {U : Set (Fin g → ℂ)}, IsOpen U → ∀ {F : (Fin g → ℂ) → (Fin g → ℂ)},
      DifferentiableOn ℂ F U →
      (∀ z ∈ U, (QuotientAddGroup.mk (F z) : (Fin g → ℂ) ⧸ Γ') = f (QuotientAddGroup.mk z)) →
      ∀ z ∈ U, G z = fderiv ℂ F z := by
    intro U hU F hF hL z hz
    dsimp [G]
    have hz_spec := Classical.choose_spec (hf.2 z)
    have hF_spec := Classical.choose_spec hz_spec.2.2
    exact local_lift_fderiv_unique hΓ' hz_spec.1 hU hz_spec.2.1 hz hF_spec.1 hF hF_spec.2 hL
  have hG_slice_diff : ∀ x₀ v : Fin g → ℂ, Differentiable ℂ (fun t : ℂ => G (t • x₀) v) := by
    intro x₀ v t₀
    rcases hf.2 (t₀ • x₀) with ⟨U, hU, ht₀U, F, hF, hL⟩
    have h0 := differentiable_slice_fderiv hU hF ht₀U x₀ v
    have hshift : DifferentiableAt ℂ (fun τ : ℂ => (fderiv ℂ F (t₀ • x₀ + (τ - t₀) • x₀)) v) t₀ := by
      let ψ : ℂ → (Fin g → ℂ) := fun t => (fderiv ℂ F (t₀ • x₀ + t • x₀)) v
      have hψ : DifferentiableAt ℂ ψ (t₀ - t₀) := by rw [sub_self]; exact h0
      have hsub : DifferentiableAt ℂ (fun τ : ℂ => τ - t₀) t₀ :=
        differentiableAt_id.sub (differentiableAt_const t₀)
      exact (DifferentiableAt.comp (g := ψ) (f := fun τ : ℂ => τ - t₀) t₀ hψ hsub :
        DifferentiableAt ℂ (fun τ => ψ (τ - t₀)) t₀)
    have hev : (fun t : ℂ => G (t • x₀) v) =ᶠ[nhds t₀]
        fun τ : ℂ => (fderiv ℂ F (t₀ • x₀ + (τ - t₀) • x₀)) v := by
      have hcont : ContinuousAt (fun τ : ℂ => τ • x₀) t₀ := continuousAt_id.smul continuousAt_const
      filter_upwards [hcont.tendsto.eventually (hU.mem_nhds ht₀U)] with τ hτ
      have hτ_eq : t₀ • x₀ + (τ - t₀) • x₀ = τ • x₀ := by rw [← add_smul, add_sub_cancel]
      rw [hτ_eq, hG_eq hU hF hL (τ • x₀) hτ]
    exact hshift.congr_of_eventuallyEq hev
  have hG_per : ∀ x : Fin g → ℂ, ∀ γ ∈ Γ, G (x + γ) = G x := by
    intro x γ hγ
    rcases hf.2 (x + γ) with ⟨U, hU, hxgU, F, hF, hL⟩
    let V : Set (Fin g → ℂ) := (fun z => z + γ) ⁻¹' U
    have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
    have hxV : x ∈ V := hxgU
    let F' : (Fin g → ℂ) → (Fin g → ℂ) := fun z => F (z + γ)
    have hF' : DifferentiableOn ℂ F' V :=
      hF.comp (differentiableOn_id.add (differentiableOn_const γ)) fun z hz => hz
    have hL' : ∀ z ∈ V, (QuotientAddGroup.mk (F' z) : (Fin g → ℂ) ⧸ Γ') = f (QuotientAddGroup.mk z) := by
      intro z hz
      have hq : (QuotientAddGroup.mk (z + γ) : (Fin g → ℂ) ⧸ Γ) = QuotientAddGroup.mk z := by
        rw [QuotientAddGroup.eq]
        simpa [add_comm] using Γ.neg_mem hγ
      rw [← hq]
      exact hL (z + γ) hz
    rw [hG_eq hV hF' hL' x hxV, hG_eq hU hF hL (x + γ) hxgU]
    have hF_fd : HasFDerivAt F (fderiv ℂ F (x + γ)) (x + γ) :=
      (hF.differentiableAt (hU.mem_nhds hxgU)).hasFDerivAt
    have htr : HasFDerivAt (fun z => z + γ) (ContinuousLinearMap.id ℂ (Fin g → ℂ)) x :=
      (hasFDerivAt_id x).add_const γ
    have hcomp : fderiv ℂ F' x = fderiv ℂ F (x + γ) := by
      rw [show F' = F ∘ fun z => z + γ from rfl, (hF_fd.comp x htr).fderiv,
        ContinuousLinearMap.comp_id]
    exact hcomp.symm
  obtain ⟨K, hK_comp, hK_cov⟩ := lattice_compact_fundamental hΓ
  have hK_bd : ∃ C : ℝ, ∀ y ∈ K, ‖G y‖ ≤ C := by
    have hloc : ∀ y : Fin g → ℂ, ∃ r > 0, ∃ C : ℝ, y ∈ K → ∀ w ∈ Metric.ball y r, ‖G w‖ ≤ C := by
      intro y
      rcases hf.2 y with ⟨U, hU, hyU, F, hF, hL⟩
      obtain ⟨r, hr, C, hC⟩ := local_fderiv_bound hU hF hyU
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU y hyU
      refine ⟨min r δ, lt_min hr hδ_pos, C, fun _ w hw => ?_⟩
      have hwU : w ∈ U := hδ_sub (Metric.ball_subset_ball (min_le_right _ _) hw)
      rw [hG_eq hU hF hL w hwU]
      exact hC w (Metric.ball_subset_ball (min_le_left _ _) hw)
    choose r hr C hC using hloc
    have hcov : K ⊆ ⋃ y ∈ K, Metric.ball y (r y) := fun y hy =>
      Set.mem_biUnion hy (Metric.mem_ball_self (hr y))
    rcases hK_comp.elim_finite_subcover_image (fun y _ => Metric.isOpen_ball) hcov with
      ⟨t, htK, ht_fin, htcov⟩
    refine ⟨∑ y ∈ ht_fin.toFinset, max (C y) 0, fun w hw => ?_⟩
    rcases Set.mem_iUnion₂.mp (htcov hw) with ⟨y, hyt, hwy⟩
    have hCy : ‖G w‖ ≤ max (C y) 0 := (hC y (htK hyt) w hwy).trans (le_max_left _ _)
    exact hCy.trans (Finset.single_le_sum (fun u _ => le_max_right (C u) 0)
      (ht_fin.mem_toFinset.mpr hyt))
  rcases hK_bd with ⟨C, hC⟩
  have hG_bd : ∀ x : Fin g → ℂ, ‖G x‖ ≤ C := by
    intro x
    rcases hK_cov x with ⟨y, hy, γ, hγ, rfl⟩
    rw [hG_per y γ hγ]
    exact hC y hy
  let A : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := G 0
  have hG_const : ∀ x : Fin g → ℂ, G x = A := by
    intro x
    ext1 v
    let φ : ℂ → (Fin g → ℂ) := fun t => G (t • x) v
    have hφ_diff : Differentiable ℂ φ := hG_slice_diff x v
    have hφ_bd : Bornology.IsBounded (Set.range φ) :=
      Metric.isBounded_iff.mpr ⟨C * ‖v‖ + C * ‖v‖, by
        rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
        have hb₁ : ‖G (t₁ • x) v‖ ≤ C * ‖v‖ :=
          ((G (t₁ • x)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hG_bd _) (norm_nonneg _))
        have hb₂ : ‖G (t₂ • x) v‖ ≤ C * ‖v‖ :=
          ((G (t₂ • x)).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hG_bd _) (norm_nonneg _))
        exact (dist_le_norm_add_norm _ _).trans (add_le_add hb₁ hb₂)⟩
    have h := hφ_diff.apply_eq_apply_of_bounded hφ_bd (1 : ℂ) (0 : ℂ)
    simpa [φ, A] using h
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (f (QuotientAddGroup.mk 0))
  refine ⟨A, b, ?_⟩
  let S : Set (Fin g → ℂ) :=
    {x : Fin g → ℂ | f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (A x + b)}
  have h0S : (0 : Fin g → ℂ) ∈ S := by
    change f (QuotientAddGroup.mk 0) = QuotientAddGroup.mk (A 0 + b)
    simp [hb]
  have hΓ'_closed : IsClosed (Γ' : Set (Fin g → ℂ)) := isClosed_lattice hΓ'
  have : T2Space ((Fin g → ℂ) ⧸ Γ') := @QuotientAddGroup.instT2Space _ _ _ _ Γ' hΓ'_closed
  have hS_closed : IsClosed S := by
    have hc1 : Continuous (fun x : Fin g → ℂ => f (QuotientAddGroup.mk x)) :=
      hf.1.comp QuotientAddGroup.continuous_mk
    have hc2 : Continuous (fun x : Fin g → ℂ => (QuotientAddGroup.mk (A x + b) : (Fin g → ℂ) ⧸ Γ')) :=
      QuotientAddGroup.continuous_mk.comp (A.continuous.add continuous_const)
    exact isClosed_eq hc1 hc2
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hf.2 x with ⟨U, hU, hxU, F, hF, hL⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hxU
    refine mem_nhds_iff.mpr ⟨Metric.ball x r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
    intro z hz
    have hdiff_sub : DifferentiableOn ℝ (fun w => F w - A w) (Metric.ball x r) := by
      intro w hw
      have hwU := hr_sub hw
      have hFw := (hF.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt.restrictScalars ℝ
      have hAw := (A.hasFDerivAt (x := w)).restrictScalars ℝ
      exact (hFw.sub hAw).differentiableAt.differentiableWithinAt
    have hfd_zero : ∀ w ∈ Metric.ball x r, fderivWithin ℝ (fun w => F w - A w) (Metric.ball x r) w = 0 := by
      intro w hw
      have hwU := hr_sub hw
      have hFw := (hF.differentiableAt (hU.mem_nhds hwU)).hasFDerivAt
      have hAw := A.hasFDerivAt (x := w)
      have hsub_c : HasFDerivAt (fun w => F w - A w) (0 : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ)) w :=
        (hFw.sub hAw).congr_fderiv (by
          rw [← hG_eq hU hF hL w hwU, hG_const w, sub_self])
      have hsub : HasFDerivAt (fun w => F w - A w) (0 : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) w :=
        hsub_c.restrictScalars ℝ
      exact hsub.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hw)
    have hconst_sub : (F z - A z) = (F x - A x) :=
      (convex_ball x r).is_const_of_fderivWithin_eq_zero hdiff_sub hfd_zero
        (Metric.mem_ball_self hr_pos) hz |>.symm
    change f (QuotientAddGroup.mk z) = QuotientAddGroup.mk (A z + b)
    rw [← hL z (hr_sub hz)]
    have hFx_eq : (QuotientAddGroup.mk (F x) : (Fin g → ℂ) ⧸ Γ') = QuotientAddGroup.mk (A x + b) := by
      rw [hL x hxU]
      exact hx
    rw [QuotientAddGroup.eq] at hFx_eq ⊢
    have hdiff_eq : -(F z) + (A z + b) = -(F x) + (A x + b) := by
      have : F z - A z = F x - A x := hconst_sub
      abel_nf at this ⊢
      linear_combination -this
    rw [hdiff_eq]
    exact hFx_eq
  have hS_univ : S = Set.univ :=
    isClopen_iff.mp ⟨hS_closed, hS_open⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩)
  intro x
  have hxS : x ∈ S := by rw [hS_univ]; trivial
  exact hxS

end HolomorphicTorus

theorem OMA.solution : type_of% @OMA.S_mo_369959.main := by
  intro g _ Γ Γ' hΓ hΓ'
  constructor
  · rintro ⟨e, he, he_inv⟩
    obtain ⟨A, b, hAb⟩ := holomorphic_torus_map_affine hΓ hΓ' he
    obtain ⟨B, d, hBd⟩ := holomorphic_torus_map_affine hΓ' hΓ he_inv
    have hcomp_mem : ∀ x : Fin g → ℂ, B (A x + b) + d - x ∈ Γ := by
      intro x
      have hq : (QuotientAddGroup.mk (B (A x + b) + d) : (Fin g → ℂ) ⧸ Γ) = QuotientAddGroup.mk x := by
        rw [← hBd (A x + b), ← hAb x]
        exact e.left_inv (QuotientAddGroup.mk x)
      rw [QuotientAddGroup.eq] at hq
      simpa [sub_eq_neg_add] using Γ.neg_mem hq
    have hcomp_cont : Continuous (fun x : Fin g → ℂ => B (A x + b) + d - x) :=
      ((B.continuous.comp (A.continuous.add continuous_const)).add continuous_const).sub continuous_id
    have hcomp_const := lattice_const_on_preconnected hΓ isPreconnected_univ
      hcomp_cont.continuousOn (fun x _ => hcomp_mem x)
    have hBA : ∀ x : Fin g → ℂ, B (A x) = x := by
      intro x
      have hx := hcomp_const x (Set.mem_univ x) 0 (Set.mem_univ 0)
      simp only [map_add, map_zero, zero_add, sub_zero] at hx
      exact eq_of_sub_eq_zero (by linear_combination hx)
    have hcomp_mem' : ∀ y : Fin g → ℂ, A (B y + d) + b - y ∈ Γ' := by
      intro y
      have hq : (QuotientAddGroup.mk (A (B y + d) + b) : (Fin g → ℂ) ⧸ Γ') = QuotientAddGroup.mk y := by
        rw [← hAb (B y + d), ← hBd y]
        exact e.right_inv (QuotientAddGroup.mk y)
      rw [QuotientAddGroup.eq] at hq
      simpa [sub_eq_neg_add] using Γ'.neg_mem hq
    have hcomp_cont' : Continuous (fun y : Fin g → ℂ => A (B y + d) + b - y) :=
      ((A.continuous.comp (B.continuous.add continuous_const)).add continuous_const).sub continuous_id
    have hcomp_const' := lattice_const_on_preconnected hΓ' isPreconnected_univ
      hcomp_cont'.continuousOn (fun y _ => hcomp_mem' y)
    have hAB : ∀ y : Fin g → ℂ, A (B y) = y := by
      intro y
      have hy := hcomp_const' y (Set.mem_univ y) 0 (Set.mem_univ 0)
      simp only [map_add, map_zero, zero_add, sub_zero] at hy
      exact eq_of_sub_eq_zero (by linear_combination hy)
    let Aeq : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ) :=
      { toLinearMap := A.toLinearMap
        invFun := B
        left_inv := hBA
        right_inv := hAB }
    refine ⟨Aeq, ?_⟩
    ext y
    simp only [AddSubgroup.mem_map]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      have hq : (QuotientAddGroup.mk (A γ + b) : (Fin g → ℂ) ⧸ Γ') = QuotientAddGroup.mk b := by
        rw [← hAb γ]
        have hq0 : (QuotientAddGroup.mk γ : (Fin g → ℂ) ⧸ Γ) = QuotientAddGroup.mk 0 := by
          rw [QuotientAddGroup.eq]
          simpa using Γ.neg_mem hγ
        rw [hq0, hAb 0, map_zero, zero_add]
      rw [QuotientAddGroup.eq] at hq
      have hmem' : A γ ∈ Γ' := by
        have := Γ'.neg_mem hq
        simpa [add_comm, add_assoc] using this
      exact hmem'
    · intro hy
      have hq : (QuotientAddGroup.mk (B y + d) : (Fin g → ℂ) ⧸ Γ) = QuotientAddGroup.mk d := by
        rw [← hBd y]
        have hq0 : (QuotientAddGroup.mk y : (Fin g → ℂ) ⧸ Γ') = QuotientAddGroup.mk 0 := by
          rw [QuotientAddGroup.eq]
          simpa using Γ'.neg_mem hy
        rw [hq0, hBd 0, map_zero, zero_add]
      rw [QuotientAddGroup.eq] at hq
      have hBy : B y ∈ Γ := by
        have := Γ.neg_mem hq
        simpa [add_comm, add_assoc] using this
      exact ⟨B y, hBy, hAB y⟩
  · rintro ⟨A, hmap⟩
    let AC : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := A.toLinearMap.toContinuousLinearMap
    let BC : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := A.symm.toLinearMap.toContinuousLinearMap
    let toF : ((Fin g → ℂ) ⧸ Γ) → ((Fin g → ℂ) ⧸ Γ') :=
      QuotientAddGroup.lift Γ ((QuotientAddGroup.mk' Γ').comp A.toAddMonoidHom) (by
        intro γ hγ
        change (QuotientAddGroup.mk (A γ) : (Fin g → ℂ) ⧸ Γ') = 0
        rw [QuotientAddGroup.eq_zero_iff]
        rw [← hmap]
        exact AddSubgroup.mem_map_of_mem _ hγ)
    let invF : ((Fin g → ℂ) ⧸ Γ') → ((Fin g → ℂ) ⧸ Γ) :=
      QuotientAddGroup.lift Γ' ((QuotientAddGroup.mk' Γ).comp A.symm.toAddMonoidHom) (by
        intro γ' hγ'
        change (QuotientAddGroup.mk (A.symm γ') : (Fin g → ℂ) ⧸ Γ) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        rw [← hmap] at hγ'
        rcases hγ' with ⟨γ, hγ, rfl⟩
        simpa using hγ)
    let e : ((Fin g → ℂ) ⧸ Γ) ≃ ((Fin g → ℂ) ⧸ Γ') :=
      { toFun := toF
        invFun := invF
        left_inv := fun q => QuotientAddGroup.induction_on q fun x =>
          congrArg (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ Γ) (A.left_inv x)
        right_inv := fun q => QuotientAddGroup.induction_on q fun y =>
          congrArg (QuotientAddGroup.mk : (Fin g → ℂ) → (Fin g → ℂ) ⧸ Γ') (A.right_inv y) }
    refine ⟨e, ?_, ?_⟩
    · constructor
      · exact continuous_coinduced_dom.mpr (QuotientAddGroup.continuous_mk.comp AC.continuous)
      · intro x
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, A, AC.differentiable.differentiableOn, ?_⟩
        intro z _
        simp [e, toF]
    · constructor
      · exact continuous_coinduced_dom.mpr (QuotientAddGroup.continuous_mk.comp BC.continuous)
      · intro y
        refine ⟨Set.univ, isOpen_univ, Set.mem_univ y, A.symm, BC.differentiable.differentiableOn, ?_⟩
        intro z _
        simp [e, invF]
