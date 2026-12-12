import OMAReductions.R_mo_203629_R1

-- Reduction mo-203629.R1.H1.R1 of step mo-203629.R1.H1
-- Credit: @para1lel

namespace OMA.R_mo_203629_R1_H1_R1

open MeasureTheory Set OMA.S_mo_203629
open scoped ENNReal InnerProductSpace

/-- The ordered weak gradients on an interval are signed, energy-normalized sine modes.
The index zero gives the zero gradient of the constant eigenfunction. -/
def H1 : Prop :=
  ∀ (e : Space 1 ≃ₗᵢ[ℝ] ℝ) (a b : ℝ), a < b →
    ∀ (basis : NeumannBasis (e ⁻¹' Ioo a b)),
      let sine (j : ℕ) (t : ℝ) :=
        Real.sqrt (2 / (b - a)) * Real.sin ((j : ℝ) * Real.pi * (t - a) / (b - a))
      ∃ sign : ℕ → ℝ, (∀ j, sign j ^ 2 = 1) ∧
        ∀ j, ∀ᵐ x ∂volume.restrict (e ⁻¹' Ioo a b),
          e (basis.gradient j x) = sign j * Real.sqrt (basis.eigenvalue j) * sine j (e x)

/-- The weak L² Carleson–Hunt estimate on finite sine polynomials, with the normalized
sine system on each interval. See Carleson and Hunt, Acta Math. 116 (1966) and
Proc. Conf. Orthogonal Expansions and Their Continuous Analogues (1968). -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), a < b → ∀ (ε : ℝ), 0 < ε →
    ∀ (u : ℕ → ℝ) (N : ℕ),
      let sine (i : ℕ) (t : ℝ) :=
        Real.sqrt (2 / (b - a)) * Real.sin ((i : ℝ) * Real.pi * (t - a) / (b - a))
      (volume.restrict (Ioo a b))
        {t | ∃ j : ℕ, j ≤ N ∧ ε ≤ |∑ i ∈ Finset.range j, u i * sine i t|} ≤
      ENNReal.ofReal (C * (∑ i ∈ Finset.range N, u i ^ 2) / ε ^ 2)

theorem interval_image (e : Space 1 ≃ₗᵢ[ℝ] ℝ) (Ω : Set (Space 1)) (hΩ : IsOpen Ω)
    (hc : IsConnected Ω) (hb : Bornology.IsBounded Ω) :
    ∃ a b : ℝ, a < b ∧ Ω = e ⁻¹' Ioo a b := by
  let S := e '' Ω
  have hS : IsOpen S := e.toHomeomorph.isOpenMap _ hΩ
  have hSc : IsConnected S := hc.image _ e.continuous.continuousOn
  have hSb : Bornology.IsBounded S := e.isometry.lipschitz.isBounded_image hb
  obtain ⟨hl, hu⟩ := isBounded_iff_bddBelow_bddAbove.mp hSb
  have hEq : S = Ioo (sInf S) (sSup S) := by
    apply Subset.antisymm _ (hSc.Ioo_csInf_csSup_subset hl hu)
    have hsub := interior_maximal (subset_Icc_csInf_csSup hl hu) hS
    simpa only [interior_Icc] using hsub
  obtain ⟨y, hy⟩ := hSc.nonempty
  rw [hEq] at hy
  refine ⟨sInf S, sSup S, hy.1.trans hy.2, ?_⟩
  rw [← hEq, Set.preimage_image_eq _ e.injective]

-- These self-pairing identities use the modal energy argument in the parent reduction.
theorem eigenvalue_nonneg {Ω : Set (Space 1)} (basis : NeumannBasis Ω) (j : ℕ) :
    0 ≤ basis.eigenvalue j := by
  have hval : (∫ x in Ω, basis.value j x * basis.value j x) = 1 := by
    have horth := orthonormal_iff_ite.mp basis.orthonormal j j
    simp only [if_true, L2.inner_def] at horth
    rw [← horth]
    apply integral_congr_ae
    filter_upwards [(basis.weakGradient j).1.coeFn_toLp] with x hx
    simp [hx, pow_two]
  have hmode := basis.equation j _ _ (basis.weakGradient j)
  rw [hval, mul_one] at hmode
  rw [← hmode]
  exact integral_nonneg fun x => real_inner_self_nonneg

theorem range_filter_ge (M j : ℕ) :
    (Finset.range j).filter (fun i => M ≤ i) = Finset.Ico M j := by
  ext i
  simp [and_comm]

theorem main : H1 → H2 → OMA.R_mo_203629_R1.H1 := by
  intro hmode hmax d hd
  subst d
  intro Ω hopen hconnected hbounded basis ε hε δ hδ
  let e : Space 1 ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  obtain ⟨a, b, hab, rfl⟩ := interval_image e Ω hopen hconnected hbounded
  obtain ⟨sign, hsign, hshape⟩ := hmode e a b hab basis
  obtain ⟨C, hC, hbound⟩ := hmax
  by_cases htop : δ = ⊤
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ => htop ▸ le_top⟩
  have hδr : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' htop
  refine ⟨δ.toReal * ε ^ 2 / C, by positivity, ?_⟩
  intro c M N hMN F henergy
  let μ := volume.restrict (e ⁻¹' Ioo a b)
  let sine (i : ℕ) (t : ℝ) :=
    Real.sqrt (2 / (b - a)) * Real.sin ((i : ℝ) * Real.pi * (t - a) / (b - a))
  let u (i : ℕ) := if M ≤ i then c i * (sign i * Real.sqrt (basis.eigenvalue i)) else 0
  have hcoeff : (∑ i ∈ Finset.range N, u i ^ 2) =
      ∑ i ∈ Finset.Ico M N, basis.eigenvalue i * c i ^ 2 := by
    rw [← range_filter_ge M N, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : M ≤ i
    · simp only [u, if_pos hi, mul_pow, hsign i, one_mul,
        Real.sq_sqrt (eigenvalue_nonneg basis i)]
      exact mul_comm _ _
    · simp [u, hi]
  let A : Set ℝ := {t | ∃ j : ℕ, j ≤ N ∧
    ε ≤ |∑ i ∈ Finset.range j, u i * sine i t|}
  have htransfer : MeasurePreserving e μ (volume.restrict (Ioo a b)) :=
    e.measurePreserving.restrict_preimage isOpen_Ioo.measurableSet
  have hmeasure : μ (e ⁻¹' A) = (volume.restrict (Ioo a b)) A :=
    htransfer.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding A
  have hrepresent : ∀ i, ∀ᵐ x ∂μ,
      (c i • (basis.weakGradient i).2.1.toLp (basis.gradient i)) x = c i • basis.gradient i x := by
    intro i
    filter_upwards [Lp.coeFn_smul (c i) ((basis.weakGradient i).2.1.toLp (basis.gradient i)),
      (basis.weakGradient i).2.1.coeFn_toLp] with x hx hy
    simpa only [Pi.smul_apply, hy] using hx
  have hsum : ∀ k, ∀ᵐ x ∂μ,
      F k x = ∑ i ∈ Finset.range k, c i • basis.gradient i x := by
    intro k
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range k)
      (fun i => c i • (basis.weakGradient i).2.1.toLp (basis.gradient i)),
      ae_all_iff.mpr hrepresent] with x hx hy
    exact hx.trans (Finset.sum_congr rfl fun i _ => hy i)
  have hblocks : ∀ᵐ x ∂μ, ∀ j : ℕ, M ≤ j →
      dist (F j x) (F M x) = |∑ i ∈ Finset.range j, u i * sine i (e x)| := by
    filter_upwards [ae_all_iff.mpr hsum, ae_all_iff.mpr hshape] with x hx hy j hj
    rw [← e.isometry.dist_eq, Real.dist_eq, ← map_sub, hx j, hx M,
      ← Finset.sum_Ico_eq_sub _ hj, map_sum, ← range_filter_ge M j, Finset.sum_filter]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : M ≤ i
    · simp only [u, sine, if_pos hi, map_smul, smul_eq_mul, hy i, mul_assoc]
    · simp [u, hi]
  let B : Set (Space 1) := {x | ∃ j : ℕ, M ≤ j ∧ j ≤ N ∧ ε ≤ dist (F j x) (F M x)}
  have hsub : ∀ᵐ x ∂μ, x ∈ B → x ∈ e ⁻¹' A := by
    filter_upwards [hblocks] with x hx
    rintro ⟨j, hj, hjN, he⟩
    exact ⟨j, hjN, (hx j hj) ▸ he⟩
  change μ B ≤ δ
  calc
    μ B ≤ μ (e ⁻¹' A) := measure_mono_ae hsub
    _ = (volume.restrict (Ioo a b)) A := hmeasure
    _ ≤ ENNReal.ofReal (C * (∑ i ∈ Finset.range N, u i ^ 2) / ε ^ 2) :=
      hbound a b hab ε hε u N
    _ ≤ δ := by
      rw [← ENNReal.ofReal_toReal htop, hcoeff]
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
      exact (mul_comm _ _).le.trans (le_of_lt ((lt_div_iff₀ hC).mp henergy))

end OMA.R_mo_203629_R1_H1_R1
