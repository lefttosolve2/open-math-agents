import OMAStatements.S_mo_389412
import Mathlib

open Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389412.main) := by
  intro main
  let M : Matrix (Fin 6) (Fin 6) ℝ := Matrix.of fun i j => if j = i + 1 then 1 else 0
  have hM : ∀ y : Fin 6 → ℝ, M *ᵥ y = fun i => y (i + 1) := by
    intro y
    funext i
    simp [M, Matrix.mulVec, dotProduct]
  have hO : M ∈ Matrix.orthogonalGroup (Fin 6) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp [M, Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply, ite_mul]
    exact if_congr eq_comm rfl rfl
  let g : Matrix.orthogonalGroup (Fin 6) ℝ := ⟨M, hO⟩
  have hpow : ∀ n : ℕ, ∃ k : Fin 6, ∀ y : Fin 6 → ℝ, (M ^ n) *ᵥ y = fun i => y (i + k) := by
    intro n
    induction n with
    | zero => exact ⟨0, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, fun y => ?_⟩
      rw [pow_succ, ← Matrix.mulVec_mulVec, hk, hM]
      funext i
      simp only [add_assoc]
  have h6 : M ^ 6 = 1 := by
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.toLin'_apply, Matrix.one_mulVec]
    simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec, hM]
    funext i
    fin_cases i <;> rfl
  have hg : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, Subtype.ext h6⟩
  have hfin : Finite (Subgroup.zpowers g) := hg.finite_zpowers.to_subtype
  let x : Fin 6 → ℝ := ![1, 1, 0, 0, 0, 0]
  have hmem : ∀ n : ℕ, M ^ n *ᵥ x ∈ OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x := by
    intro n
    show ∃ T ∈ Subgroup.zpowers g, Matrix.mulVec (T : Matrix (Fin 6) (Fin 6) ℝ) x = M ^ n *ᵥ x
    exact ⟨g ^ n, pow_mem (Subgroup.mem_zpowers g) n, rfl⟩
  have hsub : ∀ y ∈ OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x,
      ∃ k : Fin 6, y = fun i => x (i + k) := by
    rintro y ⟨T, hT, rfl⟩
    obtain ⟨n, rfl⟩ := hg.mem_powers_iff_mem_zpowers.mpr hT
    obtain ⟨k, hk⟩ := hpow n
    exact ⟨k, hk x⟩
  have hw : M ^ 2 *ᵥ x = ![0, 0, 0, 0, 1, 1] := by
    simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec, hM]
    funext i
    fin_cases i <;> rfl
  have hu : M ^ 1 *ᵥ x = ![1, 0, 0, 0, 0, 1] := by
    simp only [pow_succ, pow_zero, one_mul, hM]
    funext i
    fin_cases i <;> rfl
  have hv : x ∈ OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x := by
    simpa using hmem 0
  have hne : x ≠ M ^ 2 *ᵥ x := by
    rw [hw]
    intro e
    have h : (1 : ℝ) = 0 := congrFun e 0
    norm_num at h
  let L : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 4
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 2
    - (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 3
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) 5
  have hL : ∀ y, L y = y 4 - y 2 - 2 * y 3 - y 5 := fun y => rfl
  have hLv : L x = 0 := by
    rw [hL]
    show (0 : ℝ) - 0 - 2 * 0 - 0 = 0
    norm_num
  have hLw : L (M ^ 2 *ᵥ x) = 0 := by
    rw [hw, hL]
    show (1 : ℝ) - 0 - 2 * 0 - 1 = 0
    norm_num
  have hS : convexHull ℝ (OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x) ⊆
      {z | L z ≤ 0 ∧ (L z = 0 → z ∈ segment ℝ x (M ^ 2 *ᵥ x))} := by
    apply convexHull_min
    · intro y hy
      obtain ⟨k, rfl⟩ := hsub y hy
      by_cases h0 : k = 0
      · have e : (fun i => x (i + k)) = x := by simp [h0]
        rw [e]
        exact ⟨hLv.le, fun _ => left_mem_segment _ _ _⟩
      by_cases h2 : k = 2
      · have e : (fun i => x (i + k)) = M ^ 2 *ᵥ x := by
          subst h2
          rw [hw]
          funext i
          fin_cases i <;> rfl
        rw [e]
        exact ⟨hLw.le, fun _ => right_mem_segment _ _ _⟩
      have hlt : L (fun i => x (i + k)) < 0 := by
        rw [hL]
        fin_cases k
        · exact absurd rfl h0
        · show (0 : ℝ) - 0 - 2 * 0 - 1 < 0
          norm_num
        · exact absurd rfl h2
        · show (1 : ℝ) - 0 - 2 * 1 - 0 < 0
          norm_num
        · show (0 : ℝ) - 1 - 2 * 1 - 0 < 0
          norm_num
        · show (0 : ℝ) - 1 - 2 * 0 - 0 < 0
          norm_num
      exact ⟨hlt.le, fun e => absurd e hlt.ne⟩
    · rw [convex_iff_forall_pos]
      rintro y ⟨hy, hy'⟩ z ⟨hz, hz'⟩ a b ha hb hab
      have e : L (a • y + b • z) = a * L y + b * L z := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h1 := mul_nonpos_of_nonneg_of_nonpos ha.le hy
      have h2 := mul_nonpos_of_nonneg_of_nonpos hb.le hz
      refine ⟨by rw [e]; linarith, fun h3 => ?_⟩
      rw [e] at h3
      have hy0 : L y = 0 :=
        (mul_eq_zero.mp (by linarith : a * L y = 0)).resolve_left ha.ne'
      have hz0 : L z = 0 :=
        (mul_eq_zero.mp (by linarith : b * L z = 0)).resolve_left hb.ne'
      exact convex_segment _ _ (hy' hy0) (hz' hz0) ha.le hb.le hab
  have hex : IsExposed ℝ (convexHull ℝ (OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x))
      (segment ℝ x (M ^ 2 *ᵥ x)) := by
    intro _
    refine ⟨L, Set.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)⟩
    · have hz1 := (convex_convexHull ℝ
        (OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x)).segment_subset
        (subset_convexHull _ _ hv) (subset_convexHull _ _ (hmem 2)) hz
      have hz0 : L z = 0 := by
        obtain ⟨a, b, _, _, _, rfl⟩ := hz
        rw [map_add, map_smul, map_smul, hLv, hLw, smul_zero, smul_zero, add_zero]
      refine ⟨hz1, fun y hy => ?_⟩
      rw [hz0]
      exact (hS hy).1
    · obtain ⟨hz1, hz2⟩ := hz
      have h3 := hz2 x (subset_convexHull _ _ hv)
      rw [hLv] at h3
      exact (hS hz1).2 (le_antisymm (hS hz1).1 h3)
  have key := (main 6 (Subgroup.zpowers g) hfin x x (M ^ 2 *ᵥ x) hv (hmem 2) hne).mp hex
  have hmax : M ^ 1 *ᵥ x ∈ {u | u ∈ OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x ∧
      ∀ y ∈ OMA.S_mo_389412.orb 6 (Subgroup.zpowers g) x,
        (x + M ^ 2 *ᵥ x) ⬝ᵥ y ≤ (x + M ^ 2 *ᵥ x) ⬝ᵥ u} := by
    refine ⟨hmem 1, fun y hy => ?_⟩
    obtain ⟨k, rfl⟩ := hsub y hy
    rw [hw, hu]
    have hx0 : ∀ i, 0 ≤ x i := by
      intro i
      fin_cases i <;> first | exact zero_le_one | exact le_rfl
    have h1 : ∀ i, (x + ![0, 0, 0, 0, 1, 1] : Fin 6 → ℝ) i ≤ 1 := by
      intro i
      fin_cases i <;> first
        | exact (add_zero (1 : ℝ)).le
        | exact (zero_add (1 : ℝ)).le
        | exact (add_zero (0 : ℝ)).le.trans zero_le_one
    have h2 : ∑ i, x i = 2 := by
      rw [Fin.sum_univ_six]
      show (1 : ℝ) + 1 + 0 + 0 + 0 + 0 = 2
      norm_num
    have h4 : (x + ![0, 0, 0, 0, 1, 1]) ⬝ᵥ ![1, 0, 0, 0, 0, 1] = 2 := by
      simp only [dotProduct, Fin.sum_univ_six]
      show ((1 : ℝ) + 0) * 1 + (1 + 0) * 0 + (0 + 0) * 0 + (0 + 0) * 0 + (0 + 1) * 0
        + (0 + 1) * 1 = 2
      norm_num
    have h5 : ∑ i, (x + ![0, 0, 0, 0, 1, 1] : Fin 6 → ℝ) i * x (i + k) ≤ ∑ i, x (i + k) :=
      Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hx0 _) (h1 i)
    refine le_of_le_of_eq ?_ h4.symm
    exact h5.trans (le_of_eq ((Equiv.sum_comp (Equiv.addRight k) x).trans h2))
  rw [key] at hmax
  rcases hmax with e | e
  · rw [hu] at e
    have h : (0 : ℝ) = 1 := congrFun e 1
    norm_num at h
  · rw [Set.mem_singleton_iff, hu, hw] at e
    have h : (1 : ℝ) = 0 := congrFun e 0
    norm_num at h
