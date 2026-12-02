import OMAStatements.S_mo_486994

namespace OMA.S_mo_486994_proof

open OMA.S_mo_486994

private lemma norm_eq_abs_zero (x : ESpace 1) : ‖x‖ = |x 0| := by
  have h : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg x) (abs_nonneg (x 0))).mp h

private lemma ext_one {x y : ESpace 1} (h : x 0 = y 0) : x = y := by
  ext i
  have hi : i = 0 := Fin.eq_zero i
  rw [hi, h]

lemma john_one (K : Set (ESpace 1)) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (c : ESpace 1) (T : ESpace 1 ≃L[ℝ] ESpace 1),
      (∀ x : ESpace 1, ‖x‖ ≤ 1 → c + T x ∈ K) ∧
      (∀ y ∈ K, ‖T.symm (y - c)‖ ≤ ((1 : ℕ) : ℝ)) := by
  obtain ⟨z₀, hz₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff] at hz₀
  obtain ⟨r, hrpos, hrK⟩ := hz₀
  have hK_ne : K.Nonempty := ⟨z₀, hrK (Metric.mem_closedBall_self hrpos.le)⟩
  let f : ESpace 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  obtain ⟨xa, hxa, hxa_min⟩ := hcomp.exists_isMinOn hK_ne f.continuous.continuousOn
  obtain ⟨xb, hxb, hxb_max⟩ := hcomp.exists_isMaxOn hK_ne f.continuous.continuousOn
  let e0 : ESpace 1 := EuclideanSpace.single (0 : Fin 1) 1
  have he0_zero : e0 0 = 1 := by simp [e0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [norm_eq_abs_zero, he0_zero, abs_one]
  let v₁ : ESpace 1 := z₀ - r • e0
  let v₂ : ESpace 1 := z₀ + r • e0
  have hv₁ : v₁ ∈ K := by
    apply hrK
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : v₁ - z₀ = -(r • e0) := by
      dsimp [v₁]
      abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, he0_norm, mul_one]
  have hv₂ : v₂ ∈ K := by
    apply hrK
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : v₂ - z₀ = r • e0 := by
      dsimp [v₂]
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos, he0_norm, mul_one]
  set a : ℝ := xa 0
  set b : ℝ := xb 0
  have hab_lt : a < b := by
    have h1 : a ≤ v₁ 0 := hxa_min hv₁
    have h2 : v₂ 0 ≤ b := hxb_max hv₂
    have hv₁0 : v₁ 0 = z₀ 0 - r := by
      simp [v₁, he0_zero]
    have hv₂0 : v₂ 0 = z₀ 0 + r := by
      simp [v₂, he0_zero]
    linarith
  set r0 : ℝ := (b - a) / 2
  have hr0 : 0 < r0 := by
    dsimp [r0]
    linarith
  let c : ESpace 1 := (1 / 2 : ℝ) • xa + (1 / 2 : ℝ) • xb
  have hc0 : c 0 = (a + b) / 2 := by
    simp only [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    dsimp [a, b]
    ring
  let T : ESpace 1 ≃L[ℝ] ESpace 1 :=
    { toFun := fun x => r0 • x
      invFun := fun x => r0⁻¹ • x
      map_add' := fun x y => smul_add r0 x y
      map_smul' := fun s x => smul_comm r0 s x
      left_inv := fun x => inv_smul_smul₀ hr0.ne' x
      right_inv := fun x => smul_inv_smul₀ hr0.ne' x
      continuous_toFun := continuous_id.const_smul r0
      continuous_invFun := continuous_id.const_smul r0⁻¹ }
  refine ⟨c, T, ?_, ?_⟩
  · intro x hx
    rw [norm_eq_abs_zero, abs_le] at hx
    set s : ℝ := (1 - x 0) / 2
    set t : ℝ := (1 + x 0) / 2
    have hs : 0 ≤ s := by
      dsimp [s]
      linarith
    have ht : 0 ≤ t := by
      dsimp [t]
      linarith
    have hst : s + t = 1 := by
      dsimp [s, t]
      ring
    have heq : c + T x = s • xa + t • xb := by
      apply ext_one
      change (c + r0 • x) 0 = (s • xa + t • xb) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0]
      dsimp [s, t, r0, a, b]
      ring
    rw [heq]
    exact hconv hxa hxb hs ht hst
  · intro y hy
    rw [Nat.cast_one]
    have hya : a ≤ y 0 := hxa_min hy
    have hyb : y 0 ≤ b := hxb_max hy
    rw [norm_eq_abs_zero]
    change |(r0⁻¹ • (y - c)) 0| ≤ 1
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hc0]
    rw [abs_mul, abs_inv, abs_of_pos hr0]
    have habs : |y 0 - (a + b) / 2| ≤ r0 := by
      rw [abs_le]
      constructor <;> dsimp [r0] <;> linarith
    calc
      r0⁻¹ * |y 0 - (a + b) / 2| ≤ r0⁻¹ * r0 :=
        mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hr0.le)
      _ = 1 := inv_mul_cancel₀ hr0.ne'

private noncomputable def stretch {n : ℕ} (e : ESpace n) (a b : ℝ) :
    ESpace n →L[ℝ] ESpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => b • z + (a - b) • (inner ℝ e z • e)
      map_add' := fun x y => by
        rw [inner_add_right, add_smul, smul_add, smul_add]
        abel
      map_smul' := fun s x => by
        simp only [RingHom.id_apply, inner_smul_right, smul_add]
        rw [smul_comm b s x, mul_smul, smul_comm (a - b) s] }

private lemma stretch_apply {n : ℕ} (e : ESpace n) (a b : ℝ) (z : ESpace n) :
    stretch e a b z = b • z + (a - b) • (inner ℝ e z • e) :=
  rfl

private lemma det_stretch {n : ℕ} (hn : 1 ≤ n) {e : ESpace n} (he : ‖e‖ = 1) (a b : ℝ) :
    (stretch e a b).det = a * b ^ (n - 1) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let v : Fin n → ESpace n := fun _ => e
  let s : Set (Fin n) := {i0}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    refine ⟨fun _ => he, fun i j hij => ?_⟩
    exfalso
    apply hij
    apply Subtype.ext
    have hi : i.1 = i0 := i.2
    have hj : j.1 = i0 := j.2
    exact hi.trans hj.symm
  have hcard : Module.finrank ℝ (ESpace n) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  have hB0 : B i0 = e := hB i0 (Set.mem_singleton i0)
  let d : Fin n → ℝ := fun j => if j = i0 then a else b
  have hmat :
      LinearMap.toMatrix B.toBasis B.toBasis (stretch e a b : ESpace n →ₗ[ℝ] ESpace n) =
        Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, B.coe_toBasis_repr_apply, B.coe_toBasis, B.repr_apply_apply]
    change inner ℝ (B i) (stretch e a b (B j)) = Matrix.diagonal d i j
    rw [stretch_apply, Matrix.diagonal_apply]
    by_cases hj : j = i0
    · subst hj
      rw [hB0, real_inner_self_eq_norm_sq, he]
      have hvec : b • e + (a - b) • (((1 : ℝ) ^ 2) • e) = a • e := by
        rw [one_pow, one_smul, ← add_smul]
        congr 1
        ring
      rw [hvec, ← hB0, inner_smul_right, B.inner_eq_ite]
      by_cases hij : i = i0 <;> simp [hij, d]
    · have horth : inner ℝ e (B j) = 0 := by
        rw [← hB0]
        exact B.inner_eq_zero (Ne.symm hj)
      rw [horth, zero_smul, smul_zero, add_zero, inner_smul_right, B.inner_eq_ite]
      by_cases hij : i = j
      · subst hij
        simp [hj, d]
      · simp [hij]
  have hprod : ∏ j : Fin n, d j = a * b ^ (n - 1) := by
    have huniv : (Finset.univ : Finset (Fin n)) = insert i0 (Finset.univ.erase i0) :=
      (Finset.insert_erase (Finset.mem_univ i0)).symm
    rw [huniv, Finset.prod_insert (Finset.notMem_erase i0 Finset.univ)]
    have hdi0 : d i0 = a := by simp [d]
    have hrest : ∏ j ∈ Finset.univ.erase i0, d j = ∏ _j ∈ Finset.univ.erase i0, b := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i0 := Finset.ne_of_mem_erase hj
      simp [d, hne]
    rw [hdi0, hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  change LinearMap.det (stretch e a b : ESpace n →ₗ[ℝ] ESpace n) = a * b ^ (n - 1)
  rw [← LinearMap.det_toMatrix B.toBasis, hmat, Matrix.det_diagonal, hprod]

private lemma norm_sq_add_of_inner_zero {n : ℕ} {e v : ESpace n} (he : ‖e‖ = 1)
    (hv : inner ℝ e v = 0) (u : ℝ) :
    ‖u • e + v‖ ^ 2 = u ^ 2 + ‖v‖ ^ 2 := by
  have h1 : inner ℝ (u • e) v = 0 := by
    rw [real_inner_smul_left, hv, mul_zero]
  rw [norm_add_sq_real, h1, mul_zero, add_zero, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

private lemma norm_le_one_of_sq_le_one {n : ℕ} {z : ESpace n} (h : ‖z‖ ^ 2 ≤ 1) : ‖z‖ ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have h1 : (1 : ℝ) < ‖z‖ * 1 := by linarith
  have h2 : ‖z‖ * 1 < ‖z‖ * ‖z‖ := mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)
  rw [← sq] at h2
  linarith

private lemma norm_le_of_max_unitBall {n : ℕ} (hn : 2 ≤ n) (K' : Set (ESpace n))
    (hconv : Convex ℝ K')
    (hball : ∀ z : ESpace n, ‖z‖ ≤ 1 → z ∈ K')
    (hmax : ∀ (c : ESpace n) (L : ESpace n →L[ℝ] ESpace n),
      (∀ z : ESpace n, ‖z‖ ≤ 1 → c + L z ∈ K') → |L.det| ≤ 1)
    {p : ESpace n} (hp : p ∈ K') :
    ‖p‖ ≤ (n : ℝ) := by
  by_contra hgt
  push_neg at hgt
  set d : ℝ := ‖p‖ with hd_def
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd_gt_n : (n : ℝ) < d := hgt
  have hd_gt_two : (2 : ℝ) < d := lt_of_le_of_lt hn_real hd_gt_n
  have hd_pos : 0 < d := by linarith
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hd1_pos : (0 : ℝ) < d - 1 := by linarith
  have hd2_pos : (0 : ℝ) < d ^ 2 - 1 := by
    have h1 : (2 : ℝ) * 2 < d * 2 := mul_lt_mul_of_pos_right hd_gt_two zero_lt_two
    have h2 : d * 2 < d * d := mul_lt_mul_of_pos_left hd_gt_two hd_pos
    rw [← sq] at h2
    linarith
  let e : ESpace n := d⁻¹ • p
  have he : ‖e‖ = 1 := by
    change ‖d⁻¹ • p‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), ← hd_def]
    exact inv_mul_cancel₀ hd_ne
  have hp_eq : p = d • e := by
    change p = d • (d⁻¹ • p)
    rw [smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  have hinv_d1_mul : (1 / (d - 1)) * (d - 1) = 1 := div_mul_cancel₀ 1 hd1_pos.ne'
  have hinv_n1_mul : (1 / ((n : ℝ) - 1)) * ((n : ℝ) - 1) = 1 := div_mul_cancel₀ 1 hn1_pos.ne'
  have hinv_d1_pos : 0 < 1 / (d - 1) := div_pos zero_lt_one hd1_pos
  have h_inv_lt : 1 / (d - 1) < 1 / ((n : ℝ) - 1) :=
    one_div_lt_one_div_of_lt hn1_pos (by linarith)
  set lam : ℝ := (1 / (d - 1) + 1 / ((n : ℝ) - 1)) / 2
  have hlam_gt : 1 / (d - 1) < lam := by
    dsimp [lam]
    linarith
  have hlam_lt : lam < 1 / ((n : ℝ) - 1) := by
    dsimp [lam]
    linarith
  have hlam_pos : 0 < lam := lt_trans hinv_d1_pos hlam_gt
  have h1lam_pos : 0 < 1 + lam := by linarith
  set δ₃ : ℝ := 1 - ((n : ℝ) - 1) * lam
  have hδ₃ : 0 < δ₃ := by
    have h := mul_lt_mul_of_pos_right hlam_lt hn1_pos
    rw [hinv_n1_mul, mul_comm] at h
    dsimp [δ₃]
    linarith
  have hlam_d : 1 + lam < lam * d := by
    have h := mul_lt_mul_of_pos_right hlam_gt hd1_pos
    rw [hinv_d1_mul, mul_sub, mul_one] at h
    linarith
  have hinv_d_mul : (1 / d) * d = 1 := div_mul_cancel₀ 1 hd_ne
  have hlam_frac_mul : (lam / (1 + lam)) * (1 + lam) = lam := div_mul_cancel₀ lam h1lam_pos.ne'
  have h_frac_lt : 1 / d < lam / (1 + lam) := by
    have hA : (1 / d) * (d * (1 + lam)) = 1 + lam := by
      calc
        (1 / d) * (d * (1 + lam)) = ((1 / d) * d) * (1 + lam) := by ring
        _ = 1 + lam := by rw [hinv_d_mul, one_mul]
    have hB : (lam / (1 + lam)) * (d * (1 + lam)) = lam * d := by
      calc
        (lam / (1 + lam)) * (d * (1 + lam)) = ((lam / (1 + lam)) * (1 + lam)) * d := by ring
        _ = lam * d := by rw [hlam_frac_mul, mul_comm]
    have hprod_pos : 0 < d * (1 + lam) := mul_pos hd_pos h1lam_pos
    have hlt : (1 / d) * (d * (1 + lam)) < (lam / (1 + lam)) * (d * (1 + lam)) := by linarith
    exact lt_of_mul_lt_mul_right hlt hprod_pos.le
  set x₀ : ℝ := (1 / d + lam / (1 + lam)) / 2
  have hx₀_gt : 1 / d < x₀ := by
    dsimp [x₀]
    linarith
  have hx₀_lt : x₀ < lam / (1 + lam) := by
    dsimp [x₀]
    linarith
  have hx₀_pos : 0 < x₀ := lt_trans (div_pos zero_lt_one hd_pos) hx₀_gt
  set δ₁ : ℝ := lam - (1 + lam) * x₀
  have hδ₁ : 0 < δ₁ := by
    have h := mul_lt_mul_of_pos_right hx₀_lt h1lam_pos
    rw [hlam_frac_mul, mul_comm] at h
    dsimp [δ₁]
    linarith
  set δ₂ : ℝ := d * x₀ - 1
  have hδ₂ : 0 < δ₂ := by
    have h := mul_lt_mul_of_pos_right hx₀_gt hd_pos
    rw [hinv_d_mul, mul_comm] at h
    dsimp [δ₂]
    linarith
  have h1lam2_pos : 0 < 1 + lam ^ 2 := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg lam)
  have h2nlam_pos : 0 < 2 * ((n : ℝ) - 1) * lam :=
    mul_pos (mul_pos zero_lt_two hn1_pos) hlam_pos
  set t : ℝ :=
    min (min (1 / (2 * lam)) (δ₃ / (2 * ((n : ℝ) - 1) * lam)))
      (min (min (δ₁ / (1 + lam ^ 2)) ((d - 1) / 4)) (δ₂ ^ 2 / (4 * d)))
  have ht_pos : 0 < t := by
    dsimp [t]
    refine lt_min (lt_min ?_ ?_) (lt_min (lt_min ?_ ?_) ?_)
    · exact div_pos zero_lt_one (by linarith)
    · exact div_pos hδ₃ h2nlam_pos
    · exact div_pos hδ₁ h1lam2_pos
    · linarith
    · exact div_pos (sq_pos_of_pos hδ₂) (by linarith)
  have ht1 : t ≤ 1 / (2 * lam) := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht2 : t ≤ δ₃ / (2 * ((n : ℝ) - 1) * lam) := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht3 : t ≤ δ₁ / (1 + lam ^ 2) :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht4 : t ≤ (d - 1) / 4 :=
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht5 : t ≤ δ₂ ^ 2 / (4 * d) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hlam_t_le : lam * t ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_right ht1 (show 0 ≤ 2 * lam by linarith)
    rw [div_mul_cancel₀ 1 (by linarith)] at h
    have heq : t * (2 * lam) = 2 * (lam * t) := by ring
    rw [heq] at h
    linarith
  have hlam_t_pos : 0 < 1 - lam * t := by linarith
  have hlam_t_lt_one : 1 - lam * t < 1 := by
    have := mul_pos hlam_pos ht_pos
    linarith
  have ht_det : ((n : ℝ) - 1) * lam * t ≤ δ₃ / 2 := by
    have h := mul_le_mul_of_nonneg_right ht2 h2nlam_pos.le
    rw [div_mul_cancel₀ δ₃ h2nlam_pos.ne'] at h
    have heq : t * (2 * ((n : ℝ) - 1) * lam) = 2 * (((n : ℝ) - 1) * lam * t) := by ring
    rw [heq] at h
    linarith
  have ht_sub1 : t * (1 + lam ^ 2) ≤ δ₁ := by
    have h := mul_le_mul_of_nonneg_right ht3 h1lam2_pos.le
    rw [div_mul_cancel₀ δ₁ h1lam2_pos.ne'] at h
    exact h
  have ht_sub2_q : 4 * d * t ≤ δ₂ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right ht5 (show 0 ≤ 4 * d by linarith)
    rw [div_mul_cancel₀ (δ₂ ^ 2) (by linarith)] at h
    have heq : t * (4 * d) = 4 * d * t := by ring
    rw [heq] at h
    exact h
  let c_t : ESpace n := t • e
  let L_t : ESpace n →L[ℝ] ESpace n := stretch e (1 + t) (1 - lam * t)
  have hbern : 1 - ((n : ℝ) - 1) * lam * t ≤ (1 - lam * t) ^ (n - 1) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(lam * t) by linarith) (n - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    have h1 : (1 : ℝ) + -(lam * t) = 1 - lam * t := by ring
    have h2 : (1 : ℝ) + ((n : ℝ) - 1) * -(lam * t) = 1 - ((n : ℝ) - 1) * lam * t := by ring
    rw [h1, h2] at h
    exact h
  have hdet_gt : 1 < L_t.det := by
    have hdet_eq : L_t.det = (1 + t) * (1 - lam * t) ^ (n - 1) :=
      det_stretch (by omega) he (1 + t) (1 - lam * t)
    have hge : (1 + t) * (1 - ((n : ℝ) - 1) * lam * t) ≤ L_t.det := by
      rw [hdet_eq]
      exact mul_le_mul_of_nonneg_left hbern (by linarith)
    have hprod_pos : 0 < t * (δ₃ - ((n : ℝ) - 1) * lam * t) :=
      mul_pos ht_pos (by linarith)
    have hid : (1 + t) * (1 - ((n : ℝ) - 1) * lam * t) - 1 =
        t * (δ₃ - ((n : ℝ) - 1) * lam * t) := by
      dsimp [δ₃]
      ring
    linarith
  have hcontain : ∀ z : ESpace n, ‖z‖ ≤ 1 → c_t + L_t z ∈ K' := by
    intro z hz
    set x : ℝ := inner ℝ e z with hx_def
    let z_perp : ESpace n := z - x • e
    have hx_abs : |x| ≤ 1 := by
      calc
        |x| = |inner ℝ e z| := rfl
        _ ≤ ‖e‖ * ‖z‖ := abs_real_inner_le_norm e z
        _ = ‖z‖ := by rw [he, one_mul]
        _ ≤ 1 := hz
    have hx_ge : -1 ≤ x := (abs_le.mp hx_abs).1
    have hx_le : x ≤ 1 := (abs_le.mp hx_abs).2
    have hz_perp_orth : inner ℝ e z_perp = 0 := by
      change inner ℝ e (z - x • e) = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, ← hx_def]
      ring
    have hz_decomp : z = x • e + z_perp := by
      dsimp [z_perp]
      abel
    have hz_perp_sq : ‖z_perp‖ ^ 2 ≤ 1 - x ^ 2 := by
      have hnorm_z : ‖z‖ ^ 2 = x ^ 2 + ‖z_perp‖ ^ 2 := by
        conv_lhs => rw [hz_decomp]
        exact norm_sq_add_of_inner_zero he hz_perp_orth x
      have hz_sq : ‖z‖ ^ 2 ≤ 1 := by
        calc
          ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := sq ‖z‖
          _ ≤ 1 * 1 := mul_le_mul hz hz (norm_nonneg z) zero_le_one
          _ = 1 := one_mul 1
      linarith
    set u : ℝ := x + t * (1 + x)
    let v : ESpace n := (1 - lam * t) • z_perp
    have hv_orth : inner ℝ e v = 0 := by
      change inner ℝ e ((1 - lam * t) • z_perp) = 0
      rw [inner_smul_right, hz_perp_orth, mul_zero]
    have himg : c_t + L_t z = u • e + v := by
      rw [show c_t = t • e from rfl,
        show L_t z = (1 - lam * t) • z + ((1 + t) - (1 - lam * t)) • (inner ℝ e z • e) from
          stretch_apply e (1 + t) (1 - lam * t) z,
        ← hx_def]
      conv_lhs => rw [hz_decomp]
      dsimp only [u, v]
      module
    have hv_norm_sq : ‖v‖ ^ 2 = (1 - lam * t) ^ 2 * ‖z_perp‖ ^ 2 := by
      change ‖(1 - lam * t) • z_perp‖ ^ 2 = _
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [himg]
    by_cases hx : x ≤ x₀
    · apply hball
      apply norm_le_one_of_sq_le_one
      rw [norm_sq_add_of_inner_zero he hv_orth u, hv_norm_sq]
      have hle1 : u ^ 2 + (1 - lam * t) ^ 2 * ‖z_perp‖ ^ 2 ≤
          u ^ 2 + (1 - lam * t) ^ 2 * (1 - x ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_perp_sq (sq_nonneg _))
      have hfac : u ^ 2 + (1 - lam * t) ^ 2 * (1 - x ^ 2) - 1 =
          t * (1 + x) * (2 * ((1 + lam) * x - lam) + t * ((1 + x) + lam ^ 2 * (1 - x))) := by
        dsimp [u]
        ring
      have hbrack : 2 * ((1 + lam) * x - lam) + t * ((1 + x) + lam ^ 2 * (1 - x)) ≤ 0 := by
        have ha : (1 + lam) * x - lam ≤ -δ₁ := by
          have := mul_le_mul_of_nonneg_left hx h1lam_pos.le
          dsimp [δ₁]
          linarith
        have hb : (1 + x) + lam ^ 2 * (1 - x) ≤ 2 * (1 + lam ^ 2) := by
          have hb1 : lam ^ 2 * (1 - x) ≤ 2 * lam ^ 2 := by
            calc
              lam ^ 2 * (1 - x) ≤ lam ^ 2 * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg lam)
              _ = 2 * lam ^ 2 := by ring
          have hb2 : 2 * (1 + lam ^ 2) = 2 + 2 * lam ^ 2 := by ring
          linarith
        have htb : t * ((1 + x) + lam ^ 2 * (1 - x)) ≤ 2 * (t * (1 + lam ^ 2)) := by
          calc
            t * ((1 + x) + lam ^ 2 * (1 - x)) ≤ t * (2 * (1 + lam ^ 2)) :=
              mul_le_mul_of_nonneg_left hb ht_pos.le
            _ = 2 * (t * (1 + lam ^ 2)) := by ring
        linarith
      have hprod_le : t * (1 + x) *
          (2 * ((1 + lam) * x - lam) + t * ((1 + x) + lam ^ 2 * (1 - x))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht_pos.le (by linarith)) hbrack
      linarith
    · push_neg at hx
      have hu_ge_x : x ≤ u := by
        have := mul_nonneg ht_pos.le (show 0 ≤ 1 + x by linarith)
        dsimp [u]
        linarith
      have hdu_gt : 1 < d * u := by
        have hdx : 1 < d * x := by
          have := mul_lt_mul_of_pos_left hx hd_pos
          dsimp [δ₂] at hδ₂
          linarith
        have hdu_ge : d * x ≤ d * u := mul_le_mul_of_nonneg_left hu_ge_x hd_pos.le
        linarith
      have hu_le : u ≤ x + 2 * t := by
        have h1 : t * (1 + x) ≤ 2 * t := by
          calc
            t * (1 + x) ≤ t * 2 := mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
            _ = 2 * t := by ring
        dsimp [u]
        linarith
      have hu_lt_d : u < d := by linarith
      have hdu_pos : 0 < d - u := by linarith
      have hdx2t_pos : 0 < d - x - 2 * t := by linarith
      have hdu_lt_d2 : d * u - 1 < d ^ 2 - 1 := by
        have := mul_lt_mul_of_pos_left hu_lt_d hd_pos
        rw [← sq] at this
        linarith
      set θ : ℝ := (d * u - 1) / (d ^ 2 - 1)
      have hθ_pos : 0 < θ := div_pos (by linarith) hd2_pos
      have hθ_lt_one : θ < 1 := (div_lt_one hd2_pos).mpr hdu_lt_d2
      have h1θ_pos : 0 < 1 - θ := by linarith
      have h1θ_ne : 1 - θ ≠ 0 := h1θ_pos.ne'
      have hθ_mul : θ * (d ^ 2 - 1) = d * u - 1 := div_mul_cancel₀ _ hd2_pos.ne'
      have h1θ_mul : (1 - θ) * (d ^ 2 - 1) = d * (d - u) := by
        calc
          (1 - θ) * (d ^ 2 - 1) = (d ^ 2 - 1) - θ * (d ^ 2 - 1) := by ring
          _ = (d ^ 2 - 1) - (d * u - 1) := by rw [hθ_mul]
          _ = d * (d - u) := by ring
      let q : ESpace n := (1 / d) • e + (1 - θ)⁻¹ • v
      have hcombo : u • e + v = θ • p + (1 - θ) • q := by
        have huc : θ * d + (1 - θ) * (1 / d) = u := by
          have hprod_ne : d * (d ^ 2 - 1) ≠ 0 := mul_ne_zero hd_ne hd2_pos.ne'
          apply mul_right_cancel₀ hprod_ne
          calc
            (θ * d + (1 - θ) * (1 / d)) * (d * (d ^ 2 - 1))
                = (θ * (d ^ 2 - 1)) * d ^ 2 + (1 - θ) * ((1 / d) * d) * (d ^ 2 - 1) := by ring
            _ = (d * u - 1) * d ^ 2 + (1 - θ) * 1 * (d ^ 2 - 1) := by rw [hθ_mul, hinv_d_mul]
            _ = (d * u - 1) * d ^ 2 + (d ^ 2 - 1) - (θ * (d ^ 2 - 1)) := by ring
            _ = (d * u - 1) * d ^ 2 + (d ^ 2 - 1) - (d * u - 1) := by rw [hθ_mul]
            _ = u * (d * (d ^ 2 - 1)) := by ring
        rw [hp_eq]
        dsimp only [q]
        simp only [smul_add, smul_smul, mul_inv_cancel₀ h1θ_ne, one_smul]
        rw [← add_assoc, ← add_smul, huc]
      have hq_mem : q ∈ K' := by
        apply hball
        apply norm_le_one_of_sq_le_one
        have hvq_orth : inner ℝ e ((1 - θ)⁻¹ • v) = 0 := by
          rw [inner_smul_right, hv_orth, mul_zero]
        dsimp [q]
        rw [norm_sq_add_of_inner_zero he hvq_orth (1 / d), norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, hv_norm_sq]
        set W : ℝ := (1 - lam * t) ^ 2 * ‖z_perp‖ ^ 2
        have hv_le : W ≤ 1 - x ^ 2 := by
          have hsq_le : (1 - lam * t) ^ 2 ≤ 1 := by
            calc
              (1 - lam * t) ^ 2 = (1 - lam * t) * (1 - lam * t) := sq _
              _ ≤ (1 - lam * t) * 1 := mul_le_mul_of_nonneg_left hlam_t_lt_one.le hlam_t_pos.le
              _ ≤ 1 := by linarith
          calc
            W ≤ 1 * ‖z_perp‖ ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
            _ = ‖z_perp‖ ^ 2 := one_mul _
            _ ≤ 1 - x ^ 2 := hz_perp_sq
        have hdu_sq : (d ^ 2 - 1) * (1 - x ^ 2) ≤ (d - u) ^ 2 := by
          have hle_du : d - x - 2 * t ≤ d - u := by linarith
          have h1 : (d - x - 2 * t) ^ 2 ≤ (d - u) ^ 2 := by
            simp only [sq]
            exact mul_le_mul hle_du hle_du hdx2t_pos.le hdu_pos.le
          have h2 : (d - x - 2 * t) ^ 2 - (d ^ 2 - 1) * (1 - x ^ 2) =
              (d * x - 1) ^ 2 - 4 * t * (d - x) + 4 * t ^ 2 := by ring
          have h3 : δ₂ ≤ d * x - 1 := by
            have := mul_le_mul_of_nonneg_left hx.le hd_pos.le
            dsimp [δ₂]
            linarith
          have h4 : δ₂ ^ 2 ≤ (d * x - 1) ^ 2 := by
            simp only [sq]
            exact mul_le_mul h3 h3 hδ₂.le (by linarith)
          have h5 : 4 * t * (d - x) ≤ 4 * d * t := by
            have hx_pos : 0 < x := lt_trans hx₀_pos hx
            calc
              4 * t * (d - x) ≤ 4 * t * d :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              _ = 4 * d * t := by ring
          have h4t2 : 0 ≤ 4 * t ^ 2 := mul_nonneg (by norm_num) (sq_nonneg t)
          linarith
        have hkey : (d ^ 2 - 1) * W ≤ (d - u) ^ 2 :=
          le_trans (mul_le_mul_of_nonneg_left hv_le hd2_pos.le) hdu_sq
        have hinv_1θ : (1 - θ)⁻¹ * (1 - θ) = 1 := inv_mul_cancel₀ h1θ_ne
        have hlhs_eq : ((1 / d) ^ 2 + ((1 - θ)⁻¹) ^ 2 * W) * (d ^ 2 * (1 - θ) ^ 2) =
            (1 - θ) ^ 2 + d ^ 2 * W := by
          calc
            ((1 / d) ^ 2 + ((1 - θ)⁻¹) ^ 2 * W) * (d ^ 2 * (1 - θ) ^ 2)
                = ((1 / d) * d) ^ 2 * (1 - θ) ^ 2 +
                    ((1 - θ)⁻¹ * (1 - θ)) ^ 2 * (d ^ 2 * W) := by ring
            _ = 1 ^ 2 * (1 - θ) ^ 2 + 1 ^ 2 * (d ^ 2 * W) := by rw [hinv_d_mul, hinv_1θ]
            _ = (1 - θ) ^ 2 + d ^ 2 * W := by ring
        have hrhs_le : ((1 - θ) ^ 2 + d ^ 2 * W) * (d ^ 2 - 1) ≤
            (d ^ 2 * (1 - θ) ^ 2) * (d ^ 2 - 1) := by
          have hsq : ((1 - θ) * (d ^ 2 - 1)) ^ 2 = d ^ 2 * (d - u) ^ 2 := by
            rw [h1θ_mul]
            ring
          have hdiff : (d ^ 2 * (1 - θ) ^ 2) * (d ^ 2 - 1) -
              ((1 - θ) ^ 2 + d ^ 2 * W) * (d ^ 2 - 1) =
              ((1 - θ) * (d ^ 2 - 1)) ^ 2 - d ^ 2 * ((d ^ 2 - 1) * W) := by ring
          have hge0 : d ^ 2 * ((d ^ 2 - 1) * W) ≤ d ^ 2 * (d - u) ^ 2 :=
            mul_le_mul_of_nonneg_left hkey (sq_nonneg d)
          linarith
        have hle2 : (1 - θ) ^ 2 + d ^ 2 * W ≤ d ^ 2 * (1 - θ) ^ 2 :=
          le_of_mul_le_mul_right hrhs_le hd2_pos
        have hle3 : ((1 / d) ^ 2 + ((1 - θ)⁻¹) ^ 2 * W) * (d ^ 2 * (1 - θ) ^ 2) ≤
            1 * (d ^ 2 * (1 - θ) ^ 2) := by
          rw [hlhs_eq, one_mul]
          exact hle2
        exact le_of_mul_le_mul_right hle3 (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos h1θ_pos))
      rw [hcombo]
      exact hconv hp hq_mem hθ_pos.le h1θ_pos.le (by ring)
  have hle_one : |L_t.det| ≤ 1 := hmax c_t L_t hcontain
  have habs_gt : 1 < |L_t.det| := lt_of_lt_of_le hdet_gt (le_abs_self L_t.det)
  linarith

lemma john_ge_two {n : ℕ} (hn : 2 ≤ n) (K : Set (ESpace n)) (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ (c : ESpace n) (T : ESpace n ≃L[ℝ] ESpace n),
      (∀ x : ESpace n, ‖x‖ ≤ 1 → c + T x ∈ K) ∧
      (∀ y ∈ K, ‖T.symm (y - c)‖ ≤ (n : ℝ)) := by
  let S : Set (ESpace n × (ESpace n →L[ℝ] ESpace n)) :=
    { p | ∀ x : ESpace n, ‖x‖ ≤ 1 → p.1 + p.2 x ∈ K }
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ x : ESpace n, ⋂ (_ : ‖x‖ ≤ 1),
        (fun p : ESpace n × (ESpace n →L[ℝ] ESpace n) => p.1 + p.2 x) ⁻¹' K := by
      ext p
      simp [S]
    rw [hS_eq]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact hcomp.isClosed.preimage
      (continuous_fst.add ((ContinuousLinearMap.apply ℝ (ESpace n) x).continuous.comp continuous_snd))
  obtain ⟨R, hRpos, hKR⟩ := hcomp.isBounded.subset_closedBall_lt 0 (0 : ESpace n)
  have hS_sub : S ⊆ Metric.closedBall (0 : ESpace n) R ×ˢ
      Metric.closedBall (0 : ESpace n →L[ℝ] ESpace n) (2 * R) := by
    rintro ⟨c, L⟩ hmem
    have hcR : ‖c‖ ≤ R := by
      have h0 : c + L 0 ∈ K := hmem 0 (by simp)
      rw [map_zero, add_zero] at h0
      exact mem_closedBall_zero_iff.mp (hKR h0)
    refine ⟨mem_closedBall_zero_iff.mpr hcR, mem_closedBall_zero_iff.mpr ?_⟩
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun x hx => ?_
    have hxR : ‖c + L x‖ ≤ R := mem_closedBall_zero_iff.mp (hKR (hmem x hx.le))
    have hLx : L x = (c + L x) - c := by abel
    rw [hLx]
    exact (norm_sub_le (c + L x) c).trans (by linarith)
  have hS_comp : IsCompact S :=
    ((isCompact_closedBall (0 : ESpace n) R).prod
      (isCompact_closedBall (0 : ESpace n →L[ℝ] ESpace n) (2 * R))).of_isClosed_subset
      hS_closed hS_sub
  obtain ⟨c₀, hc₀⟩ := hint
  rw [mem_interior_iff_mem_nhds, Metric.nhds_basis_closedBall.mem_iff] at hc₀
  obtain ⟨r, hrpos, hrK⟩ := hc₀
  let L₀ : ESpace n →L[ℝ] ESpace n := r • ContinuousLinearMap.id ℝ (ESpace n)
  have h0S : (c₀, L₀) ∈ S := by
    intro x hx
    apply hrK
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : c₀ + L₀ x - c₀ = r • x := by
      change c₀ + r • x - c₀ = r • x
      abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    calc
      r * ‖x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx hrpos.le
      _ = r := mul_one r
  have hL₀_det : L₀.det = r ^ n := by
    change LinearMap.det (r • (LinearMap.id : ESpace n →ₗ[ℝ] ESpace n)) = r ^ n
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
  have hL₀_pos : 0 < |L₀.det| := by
    rw [hL₀_det, abs_of_pos (pow_pos hrpos n)]
    exact pow_pos hrpos n
  have hφ_cont : Continuous (fun p : ESpace n × (ESpace n →L[ℝ] ESpace n) => |p.2.det|) :=
    continuous_abs.comp (ContinuousLinearMap.continuous_det.comp continuous_snd)
  obtain ⟨⟨cstar, Lstar⟩, hstarS, hstarMax⟩ :=
    hS_comp.exists_isMaxOn ⟨(c₀, L₀), h0S⟩ hφ_cont.continuousOn
  have hstar_pos : 0 < |Lstar.det| := lt_of_lt_of_le hL₀_pos (hstarMax h0S)
  have hstar_ne : Lstar.det ≠ 0 := by
    intro h
    rw [h, abs_zero] at hstar_pos
    exact lt_irrefl 0 hstar_pos
  let Tstar : ESpace n ≃L[ℝ] ESpace n := Lstar.toContinuousLinearEquivOfDetNeZero hstar_ne
  let K' : Set (ESpace n) := { y | cstar + Tstar y ∈ K }
  have hconv' : Convex ℝ K' := by
    intro x hx y hy a b ha hb hab
    change cstar + Tstar (a • x + b • y) ∈ K
    have heq : cstar + Tstar (a • x + b • y) =
        a • (cstar + Tstar x) + b • (cstar + Tstar y) := by
      rw [map_add, map_smul, map_smul, smul_add, smul_add]
      have hc : cstar = a • cstar + b • cstar := by
        rw [← add_smul, hab, one_smul]
      conv_lhs => rw [hc]
      abel
    rw [heq]
    exact hconv hx hy ha hb hab
  have hball' : ∀ z : ESpace n, ‖z‖ ≤ 1 → z ∈ K' := by
    intro z hz
    exact hstarS z hz
  have hmax' : ∀ (c : ESpace n) (L : ESpace n →L[ℝ] ESpace n),
      (∀ z : ESpace n, ‖z‖ ≤ 1 → c + L z ∈ K') → |L.det| ≤ 1 := by
    intro c L hL
    have hcomp_mem : (cstar + Tstar c, Lstar.comp L) ∈ S := by
      intro z hz
      have hcz : cstar + Tstar (c + L z) ∈ K := hL z hz
      have heq : (cstar + Tstar c) + (Lstar.comp L) z = cstar + Tstar (c + L z) := by
        rw [map_add, ContinuousLinearMap.comp_apply]
        change (cstar + Lstar c) + Lstar (L z) = cstar + (Lstar c + Lstar (L z))
        abel
      rw [heq]
      exact hcz
    have hle : |(Lstar.comp L).det| ≤ |Lstar.det| := hstarMax hcomp_mem
    have hdet_mul : (Lstar.comp L).det = Lstar.det * L.det :=
      LinearMap.det_comp (Lstar : ESpace n →ₗ[ℝ] ESpace n) (L : ESpace n →ₗ[ℝ] ESpace n)
    rw [hdet_mul, abs_mul] at hle
    have hle' : |Lstar.det| * |L.det| ≤ |Lstar.det| * 1 := by
      rw [mul_one]
      exact hle
    exact le_of_mul_le_mul_left hle' hstar_pos
  refine ⟨cstar, Tstar, ?_, ?_⟩
  · intro x hx
    exact hstarS x hx
  · intro y hy
    have hp : Tstar.symm (y - cstar) ∈ K' := by
      change cstar + Tstar (Tstar.symm (y - cstar)) ∈ K
      rw [ContinuousLinearEquiv.apply_symm_apply]
      have hadd : cstar + (y - cstar) = y := by abel
      rw [hadd]
      exact hy
    exact norm_le_of_max_unitBall hn K' hconv' hball' hmax' hp

end OMA.S_mo_486994_proof

theorem OMA.solution : type_of% @OMA.S_mo_486994.main := by
  intro n hn K hconv hcomp hint
  by_cases h1 : n = 1
  · subst h1
    exact OMA.S_mo_486994_proof.john_one K hconv hcomp hint
  · exact OMA.S_mo_486994_proof.john_ge_two (by omega) K hconv hcomp hint
