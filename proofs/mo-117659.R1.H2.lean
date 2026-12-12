import OMAReductions.R_mo_117659_R1

namespace OMA.P_mo_117659_R1_H2

open OMA.S_mo_117659

noncomputable section

private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-! ### Part 1: Basic Mobius group helpers, Householder reflections, and splitting E (n + 1) -/

private lemma norm_eq_one_of_mem_sph {n : ℕ} {x : E (n + 1)} (hx : x ∈ Sph n) : ‖x‖ = 1 := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

private lemma mem_sph_of_norm_eq_one {n : ℕ} {x : E (n + 1)} (hx : ‖x‖ = 1) : x ∈ Sph n := by
  simpa [Sph, Metric.mem_sphere, dist_zero_right] using hx

private lemma isMobius_id (n : ℕ) : IsMobius n (id : Sph n → Sph n) := by
  change (1 : Function.End (Sph n)) ∈ Submonoid.closure (MobiusGen n)
  exact Submonoid.one_mem _

private lemma isMobius_comp {n : ℕ} {f g : Sph n → Sph n}
    (hf : IsMobius n f) (hg : IsMobius n g) : IsMobius n (f ∘ g) := by
  let fE : Function.End (Sph n) := f
  let gE : Function.End (Sph n) := g
  have h : fE * gE ∈ Submonoid.closure (MobiusGen n) := mul_mem hf hg
  exact h

private def restrictLinIso {n : ℕ} (A : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) : Sph n → Sph n :=
  fun x => ⟨A x.1, mem_sph_of_norm_eq_one ((A.norm_map x.1).trans (norm_eq_one_of_mem_sph x.2))⟩

private lemma isMobius_restrictLinIso {n : ℕ} (A : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) :
    IsMobius n (restrictLinIso A) :=
  Submonoid.subset_closure (Or.inl ⟨A, fun _ => rfl⟩)

private lemma ne_of_mem_sph_of_one_lt_norm {n : ℕ} {x c : E (n + 1)}
    (hx : x ∈ Sph n) (hc : 1 < ‖c‖) : x ≠ c := by
  rintro rfl
  linarith [norm_eq_one_of_mem_sph hx]

private lemma inversion_mem_sph {n : ℕ} {x c : E (n + 1)}
    (hx : x ∈ Sph n) (hc : 1 < ‖c‖) :
    c + ((‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2) • (x - c) ∈ Sph n := by
  have hx1 : ‖x‖ = 1 := norm_eq_one_of_mem_sph hx
  have hxc : x - c ≠ 0 := sub_ne_zero.mpr (ne_of_mem_sph_of_one_lt_norm hx hc)
  have hd_pos : 0 < ‖x - c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxc)
  have hinner : 2 * inner ℝ c (x - c) = 1 - ‖c‖ ^ 2 - ‖x - c‖ ^ 2 := by
    have hsum : ‖c + (x - c)‖ ^ 2 = 1 := by rw [add_sub_cancel, hx1, one_pow]
    rw [norm_add_sq_real] at hsum
    linarith
  let t : ℝ := (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2
  have hsq : ‖c + t • (x - c)‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hstep : ‖c‖ ^ 2 + 2 * (t * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 =
        ‖c‖ ^ 2 + t * (2 * inner ℝ c (x - c)) + t ^ 2 * ‖x - c‖ ^ 2 := by ring
    rw [hstep, hinner]
    dsimp [t]
    field_simp [hd_pos.ne']
    ring
  have hnorm_eq : ‖c + t • (x - c)‖ = 1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact h1
    · linarith [norm_nonneg (c + t • (x - c))]
  exact mem_sph_of_norm_eq_one hnorm_eq

private def sphInversion {n : ℕ} (c : E (n + 1)) (hc : 1 < ‖c‖) : Sph n → Sph n :=
  fun x => ⟨c + ((‖c‖ ^ 2 - 1) / ‖x.1 - c‖ ^ 2) • (x.1 - c), inversion_mem_sph x.2 hc⟩

private lemma isMobius_sphInversion {n : ℕ} (c : E (n + 1)) (hc : 1 < ‖c‖) :
    IsMobius n (sphInversion c hc) :=
  Submonoid.subset_closure (Or.inr ⟨c, hc, fun _ => rfl⟩)

private lemma isRoundSphere_linearIsometry_image {n d : ℕ}
    (A : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1)) {C : Set (E (n + 1))} (hC : IsRoundSphere n d C) :
    IsRoundSphere n d (A '' C) := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  let φ : E (n + 1) →ᵃ[ℝ] E (n + 1) := A.toLinearEquiv.toAffineEquiv.toAffineMap
  refine ⟨P.map φ, ?_, ?_, hnt.image A.injective⟩
  · rw [AffineSubspace.map_direction]
    have hlin : φ.linear = A.toLinearEquiv.toLinearMap := rfl
    rw [hlin, A.toLinearEquiv.finrank_map_eq P.direction, hdim]
  · have hcoe : ((P.map φ : AffineSubspace ℝ (E (n + 1))) : Set (E (n + 1))) =
        A '' (P : Set (E (n + 1))) := AffineSubspace.coe_map φ P
    have hsph : A '' Sph n = Sph n := by
      ext y
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_sph_of_norm_eq_one ((A.norm_map x).trans (norm_eq_one_of_mem_sph hx))
      · intro hy
        refine ⟨A.symm y, ?_, A.apply_symm_apply y⟩
        exact mem_sph_of_norm_eq_one ((A.symm.norm_map y).trans (norm_eq_one_of_mem_sph hy))
    rw [Set.image_inter A.injective, hcoe, hsph]

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `w`. -/
private noncomputable def householderReflection {m : ℕ} (w : E m) (hw : w ≠ 0) :
    E m ≃ₗᵢ[ℝ] E m := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
  let f : E m →ₗ[ℝ] E m :=
    { toFun := fun x => x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w
      map_add' := fun x y => by
        rw [inner_add_right]
        have h : (2 * (inner ℝ w x + inner ℝ w y)) / ‖w‖ ^ 2 =
            (2 * inner ℝ w x) / ‖w‖ ^ 2 + (2 * inner ℝ w y) / ‖w‖ ^ 2 := by ring
        rw [h, add_smul]
        abel
      map_smul' := fun r x => by
        rw [inner_smul_right, RingHom.id_apply]
        have h : (2 * (r * inner ℝ w x)) / ‖w‖ ^ 2 = r * ((2 * inner ℝ w x) / ‖w‖ ^ 2) := by ring
        rw [h, mul_smul, smul_sub] }
  have hinv : ∀ x, f (f x) = x := fun x => by
    change (x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w) -
      ((2 * inner ℝ w (x - ((2 * inner ℝ w x) / ‖w‖ ^ 2) • w)) / ‖w‖ ^ 2) • w = x
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have hc : (2 * (inner ℝ w x - (2 * inner ℝ w x) / ‖w‖ ^ 2 * ‖w‖ ^ 2)) / ‖w‖ ^ 2 =
        -((2 * inner ℝ w x) / ‖w‖ ^ 2) := by
      field_simp [hw2]
      ring
    rw [hc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x => by
    let t : ℝ := (2 * inner ℝ w x) / ‖w‖ ^ 2
    have hsq : ‖x - t • w‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm w x,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have ht : t * ‖w‖ ^ 2 = 2 * inner ℝ w x := by
        dsimp [t]; exact div_mul_cancel₀ _ hw2
      calc ‖x‖ ^ 2 - 2 * (t * inner ℝ w x) + t ^ 2 * ‖w‖ ^ 2
          = ‖x‖ ^ 2 + t * (t * ‖w‖ ^ 2 - 2 * inner ℝ w x) := by ring
        _ = ‖x‖ ^ 2 := by rw [ht, sub_self, mul_zero, add_zero]
    have hsq' : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := hsq
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  exact
    { toLinearEquiv :=
        { toLinearMap := f
          invFun := f
          left_inv := hinv
          right_inv := hinv }
      norm_map' := hnorm }

private lemma exists_linIso_map_unit {m : ℕ} {u v : E m} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ A : E m ≃ₗᵢ[ℝ] E m, A u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (E m), huv⟩
  · have hw : u - v ≠ 0 := sub_ne_zero.mpr huv
    refine ⟨householderReflection (u - v) hw, ?_⟩
    change u - ((2 * inner ℝ (u - v) u) / ‖u - v‖ ^ 2) • (u - v) = v
    have hinner : 2 * inner ℝ (u - v) u = ‖u - v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v u,
        hu, hv]
      ring
    have hw2 : ‖u - v‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hw)).ne'
    rw [hinner, div_self hw2, one_smul, sub_sub_cancel]

/-! ### Part 2: Coordinate splitting, North Pole, and Stereographic Projection -/

private def projHead {n : ℕ} (x : E (n + 1)) : E n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => x i.castSucc)

private def projLast {n : ℕ} (x : E (n + 1)) : ℝ :=
  x (Fin.last n)

private def joinVec {n : ℕ} (y : E n) (t : ℝ) : E (n + 1) :=
  (WithLp.equiv 2 (Fin (n + 1) → ℝ)).symm (Fin.snoc (α := fun _ => ℝ) (fun i => y i) t)

private lemma projHead_apply {n : ℕ} (x : E (n + 1)) (i : Fin n) :
    projHead x i = x i.castSucc := rfl

private lemma projLast_apply {n : ℕ} (x : E (n + 1)) :
    projLast x = x (Fin.last n) := rfl

@[local simp]
private lemma projHead_joinVec {n : ℕ} (y : E n) (t : ℝ) :
    projHead (joinVec y t) = y := by
  ext i
  change Fin.snoc (α := fun _ => ℝ) (fun j => y j) t i.castSucc = y i
  simp [Fin.snoc_castSucc]

@[local simp]
private lemma projLast_joinVec {n : ℕ} (y : E n) (t : ℝ) :
    projLast (joinVec y t) = t := by
  change Fin.snoc (α := fun _ => ℝ) (fun j => y j) t (Fin.last n) = t
  simp [Fin.snoc_last]

private lemma joinVec_proj {n : ℕ} (x : E (n + 1)) :
    joinVec (projHead x) (projLast x) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact projLast_joinVec (projHead x) (projLast x)
  · intro j
    exact congr_fun (congr_arg WithLp.ofLp (projHead_joinVec (projHead x) (projLast x))) j

private lemma joinVec_inj {n : ℕ} {y₁ y₂ : E n} {t₁ t₂ : ℝ}
    (h : joinVec y₁ t₁ = joinVec y₂ t₂) : y₁ = y₂ ∧ t₁ = t₂ := by
  constructor
  · have := congr_arg projHead h; simpa using this
  · have := congr_arg projLast h; simpa using this

private lemma joinVec_add {n : ℕ} (y₁ y₂ : E n) (t₁ t₂ : ℝ) :
    joinVec y₁ t₁ + joinVec y₂ t₂ = joinVec (y₁ + y₂) (t₁ + t₂) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change projLast (joinVec y₁ t₁) + projLast (joinVec y₂ t₂) = projLast (joinVec (y₁ + y₂) (t₁ + t₂))
    simp
  · intro j
    change projHead (joinVec y₁ t₁) j + projHead (joinVec y₂ t₂) j =
      projHead (joinVec (y₁ + y₂) (t₁ + t₂)) j
    simp

private lemma joinVec_sub {n : ℕ} (y₁ y₂ : E n) (t₁ t₂ : ℝ) :
    joinVec y₁ t₁ - joinVec y₂ t₂ = joinVec (y₁ - y₂) (t₁ - t₂) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change projLast (joinVec y₁ t₁) - projLast (joinVec y₂ t₂) = projLast (joinVec (y₁ - y₂) (t₁ - t₂))
    simp
  · intro j
    change projHead (joinVec y₁ t₁) j - projHead (joinVec y₂ t₂) j =
      projHead (joinVec (y₁ - y₂) (t₁ - t₂)) j
    simp

private lemma joinVec_smul {n : ℕ} (r : ℝ) (y : E n) (t : ℝ) :
    r • joinVec y t = joinVec (r • y) (r * t) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change r * projLast (joinVec y t) = projLast (joinVec (r • y) (r * t))
    simp
  · intro j
    change r * projHead (joinVec y t) j = projHead (joinVec (r • y) (r * t)) j
    simp

private lemma joinVec_zero {n : ℕ} : joinVec (0 : E n) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change projLast (joinVec (0 : E n) 0) = 0; simp
  · intro j; change projHead (joinVec (0 : E n) 0) j = 0; simp

private lemma inner_joinVec {n : ℕ} (y₁ y₂ : E n) (t₁ t₂ : ℝ) :
    inner ℝ (joinVec y₁ t₁) (joinVec y₂ t₂) = inner ℝ y₁ y₂ + t₁ * t₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    change projHead (joinVec y₂ t₂) i * projHead (joinVec y₁ t₁) i = y₂ i * y₁ i
    simp
  · change projLast (joinVec y₂ t₂) * projLast (joinVec y₁ t₁) = t₁ * t₂
    simp [mul_comm]

private lemma norm_sq_joinVec {n : ℕ} (y : E n) (t : ℝ) :
    ‖joinVec y t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_joinVec, real_inner_self_eq_norm_sq]
  ring

private lemma norm_sq_eq_head_add_last {n : ℕ} (x : E (n + 1)) :
    ‖x‖ ^ 2 = ‖projHead x‖ ^ 2 + (projLast x) ^ 2 := by
  conv_lhs => rw [← joinVec_proj x]
  exact norm_sq_joinVec (projHead x) (projLast x)

private def northPoleVec (n : ℕ) : E (n + 1) := joinVec 0 1

private lemma northPoleVec_mem_sph (n : ℕ) : northPoleVec n ∈ Sph n := by
  apply mem_sph_of_norm_eq_one
  have hsq : ‖northPoleVec n‖ ^ 2 = 1 := by
    rw [northPoleVec, norm_sq_joinVec, norm_zero]
    norm_num
  nlinarith [norm_nonneg (northPoleVec n)]

private def northPole (n : ℕ) : Sph n := ⟨northPoleVec n, northPoleVec_mem_sph n⟩

private lemma projLast_lt_one_of_ne_northPole {n : ℕ} {x : E (n + 1)}
    (hx : x ∈ Sph n) (hne : x ≠ northPoleVec n) : projLast x < 1 := by
  have hx1 : ‖projHead x‖ ^ 2 + (projLast x) ^ 2 = 1 := by
    rw [← norm_sq_eq_head_add_last, norm_eq_one_of_mem_sph hx, one_pow]
  have hle : projLast x ≤ 1 := by nlinarith [sq_nonneg ‖projHead x‖]
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    have hhead : ‖projHead x‖ = 0 := by nlinarith [norm_nonneg (projHead x)]
    have hhead0 : projHead x = 0 := norm_eq_zero.mp hhead
    apply hne
    rw [← joinVec_proj x, hhead0, heq]
    rfl

private def stereo {n : ℕ} (x : E (n + 1)) : E n :=
  (1 / (1 - projLast x)) • projHead x

private def invStereo {n : ℕ} (y : E n) : E (n + 1) :=
  joinVec ((2 / (‖y‖ ^ 2 + 1)) • y) ((‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1))

private lemma invStereo_mem_sph {n : ℕ} (y : E n) : invStereo y ∈ Sph n := by
  apply mem_sph_of_norm_eq_one
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hsq : ‖invStereo y‖ ^ 2 = 1 := by
    rw [invStereo, norm_sq_joinVec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hd.ne']
    ring
  nlinarith [norm_nonneg (invStereo y)]

private def invStereoSph {n : ℕ} (y : E n) : Sph n := ⟨invStereo y, invStereo_mem_sph y⟩

private lemma invStereo_ne_northPole {n : ℕ} (y : E n) :
    invStereo y ≠ northPoleVec n := by
  intro h
  have hlast := congr_arg projLast h
  simp only [invStereo, northPoleVec, projLast_joinVec] at hlast
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [div_eq_iff hd.ne'] at hlast
  linarith

private lemma invStereoSph_ne_northPole {n : ℕ} (y : E n) :
    invStereoSph y ≠ northPole n := fun h =>
  invStereo_ne_northPole y (congr_arg Subtype.val h)

private lemma stereo_invStereo {n : ℕ} (y : E n) : stereo (invStereo y) = y := by
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  simp only [stereo, invStereo, projHead_joinVec, projLast_joinVec, smul_smul]
  have hc : 1 / (1 - (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1)) * (2 / (‖y‖ ^ 2 + 1)) = 1 := by
    field_simp [hd.ne']
    ring
  rw [hc, one_smul]

private lemma invStereo_stereo {n : ℕ} {x : E (n + 1)}
    (hx : x ∈ Sph n) (hne : x ≠ northPoleVec n) : invStereo (stereo x) = x := by
  have hlt : projLast x < 1 := projLast_lt_one_of_ne_northPole hx hne
  have hpos : 0 < 1 - projLast x := sub_pos.mpr hlt
  have hx1 : ‖projHead x‖ ^ 2 + (projLast x) ^ 2 = 1 := by
    rw [← norm_sq_eq_head_add_last, norm_eq_one_of_mem_sph hx, one_pow]
  have hnorm_sq : ‖stereo x‖ ^ 2 = (1 + projLast x) / (1 - projLast x) := by
    rw [stereo, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hhead : ‖projHead x‖ ^ 2 = (1 - projLast x) * (1 + projLast x) := by linarith
    rw [hhead]
    field_simp [hpos.ne']
  have hdenom : ‖stereo x‖ ^ 2 + 1 = 2 / (1 - projLast x) := by
    rw [hnorm_sq]
    field_simp [hpos.ne']
    ring
  conv_rhs => rw [← joinVec_proj x]
  simp only [invStereo]
  congr 1
  · rw [hdenom, stereo, smul_smul]
    have hc : 2 / (2 / (1 - projLast x)) * (1 / (1 - projLast x)) = 1 := by
      field_simp [hpos.ne']
    rw [hc, one_smul]
  · rw [hnorm_sq]
    field_simp [hpos.ne']
    ring

private lemma invStereo_sub_northPole {n : ℕ} (y : E n) :
    invStereo y - northPoleVec n = (2 / (‖y‖ ^ 2 + 1)) • joinVec y (-1) := by
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [invStereo, northPoleVec, joinVec_sub, joinVec_smul, sub_zero]
  congr 1
  field_simp [hd.ne']
  ring

/-! ### Part 2b: Affine lines and Euclidean circles under stereographic projection -/

private def IsAffineLine {n : ℕ} (L : Set (E n)) : Prop :=
  ∃ (p v : E n), v ≠ 0 ∧ L = {y | ∃ t : ℝ, y = p + t • v}

private def IsEuclidCircle {n : ℕ} (K : Set (E n)) : Prop :=
  ∃ (c u v : E n) (r : ℝ), 0 < r ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
    K = {y | ∃ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 ∧ y = c + a • u + b • v}

private lemma isRoundSphere_of_isAffineLine {n : ℕ} {L : Set (E n)} (hL : IsAffineLine L) :
    IsRoundSphere n 2 (invStereo '' L ∪ {northPoleVec n}) := by
  rcases hL with ⟨p, v, hv, rfl⟩
  let w₁ : E (n + 1) := joinVec p (-1)
  let w₂ : E (n + 1) := joinVec v 0
  let W : Submodule ℝ (E (n + 1)) := Submodule.span ℝ ({w₁, w₂} : Set (E (n + 1)))
  let P : AffineSubspace ℝ (E (n + 1)) := AffineSubspace.mk' (northPoleVec n) W
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    have hli : LinearIndependent ℝ ![w₁, w₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0 : g 0 • w₁ + g 1 • w₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      have hlast := congr_arg projLast h0
      have hg0 : g 0 = 0 := by
        change g 0 * projLast w₁ + g 1 * projLast w₂ = 0 at hlast
        simp [w₁, w₂] at hlast
        exact hlast
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at h0
        have hhead := congr_arg projHead h0
        change g 1 • projHead w₂ = 0 at hhead
        simp [w₂] at hhead
        exact hhead.resolve_right hv
      intro i
      fin_cases i <;> assumption
    have hspan : W = Submodule.span ℝ (Set.range ![w₁, w₂]) := by
      dsimp only [W]
      congr 1
      ext z
      simp [or_comm]
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · ext x
    dsimp only [P]
    simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff, Set.mem_inter_iff,
      SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · rintro (⟨y, ⟨t, rfl⟩, rfl⟩ | rfl)
      · refine ⟨?_, invStereo_mem_sph _⟩
        rw [invStereo_sub_northPole]
        apply W.smul_mem
        have hcomb : joinVec (p + t • v) (-1) = w₁ + t • w₂ := by
          simp [w₁, w₂, joinVec_add, joinVec_smul]
        rw [hcomb]
        exact W.add_mem (Submodule.subset_span (by simp))
          (W.smul_mem t (Submodule.subset_span (by simp)))
      · exact ⟨by rw [sub_self]; exact W.zero_mem, northPoleVec_mem_sph n⟩
    · rintro ⟨hxW, hxS⟩
      by_cases hxN : x = northPoleVec n
      · exact Or.inr hxN
      · left
        rw [Submodule.mem_span_pair] at hxW
        rcases hxW with ⟨α, β, hαβ⟩
        have hlt : projLast x < 1 := projLast_lt_one_of_ne_northPole hxS hxN
        have hlast := congr_arg projLast hαβ
        have hα : α = 1 - projLast x := by
          change α * projLast w₁ + β * projLast w₂ = projLast x - projLast (northPoleVec n) at hlast
          simp [w₁, w₂, northPoleVec] at hlast
          linarith
        have hα_pos : 0 < α := by linarith
        refine ⟨p + (β / α) • v, ⟨β / α, rfl⟩, ?_⟩
        rw [← invStereo_stereo hxS hxN]
        congr 1
        have hhead := congr_arg projHead hαβ
        have hhead' : α • p + β • v = projHead x := by
          change α • projHead w₁ + β • projHead w₂ = projHead x - projHead (northPoleVec n) at hhead
          simpa [w₁, w₂, northPoleVec] using hhead
        rw [stereo, ← hα, ← hhead', smul_add, smul_smul, smul_smul]
        have h1 : 1 / α * α = 1 := by field_simp [hα_pos.ne']
        have h2 : 1 / α * β = β / α := by ring
        rw [h1, one_smul, h2]
  · exact ⟨invStereo p, Or.inl ⟨p, ⟨0, by simp⟩, rfl⟩,
      northPoleVec n, Or.inr rfl, invStereo_ne_northPole p⟩

private lemma isAffineLine_of_isRoundSphere_mem_northPole {n : ℕ}
    {C : Set (E (n + 1))} (hC : IsRoundSphere n 2 C) (hN : northPoleVec n ∈ C) :
    IsAffineLine {y : E n | invStereo y ∈ C} := by
  rcases hC with ⟨P, hdim, rfl, hnt⟩
  have hNP : northPoleVec n ∈ P := hN.1
  rcases hnt.exists_ne (northPoleVec n) with ⟨x₀, hx₀, hx₀N⟩
  have hx₀P : x₀ ∈ P := hx₀.1
  have hx₀S : x₀ ∈ Sph n := hx₀.2
  have hlt : projLast x₀ < 1 := projLast_lt_one_of_ne_northPole hx₀S hx₀N
  have hpos : 0 < 1 - projLast x₀ := sub_pos.mpr hlt
  let p : E n := stereo x₀
  have hw₁_mem : joinVec p (-1) ∈ P.direction := by
    have hsub : x₀ - northPoleVec n ∈ P.direction := AffineSubspace.vsub_mem_direction hx₀P hNP
    have heq : joinVec p (-1) = (1 / (1 - projLast x₀)) • (x₀ - northPoleVec n) := by
      have h1 : x₀ = invStereo p := (invStereo_stereo hx₀S hx₀N).symm
      rw [h1, invStereo_sub_northPole, smul_smul]
      have hlast : 1 - projLast (invStereo p) = 2 / (‖p‖ ^ 2 + 1) := by
        simp only [invStereo, projLast_joinVec]
        have hd : 0 < ‖p‖ ^ 2 + 1 := by positivity
        field_simp [hd.ne']
        ring
      rw [← h1] at hlast
      have hc : 1 / (1 - projLast (invStereo p)) * (2 / (‖p‖ ^ 2 + 1)) = 1 := by
        rw [← h1, hlast]
        field_simp [hpos.ne']
      rw [hc, one_smul]
    rw [heq]
    exact P.direction.smul_mem _ hsub
  let φ : P.direction →ₗ[ℝ] ℝ :=
    { toFun := fun d => projLast d.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ_surj : Function.Surjective φ := by
    intro r
    refine ⟨⟨(-r) • joinVec p (-1), P.direction.smul_mem _ hw₁_mem⟩, ?_⟩
    change projLast ((-r) • joinVec p (-1)) = r
    rw [joinVec_smul, projLast_joinVec]
    ring
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    rw [hrange, finrank_top, Module.finrank_self, hdim] at hrn
    omega
  have hker_ne : LinearMap.ker φ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_dim
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨w₂, hw₂_ker, hw₂_ne⟩
  have hw₂_last : projLast w₂.1 = 0 := hw₂_ker
  let v : E n := projHead w₂.1
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw₂_ne
    apply Subtype.ext
    change w₂.1 = 0
    have hhead0 : projHead w₂.1 = 0 := hv0
    rw [← joinVec_proj w₂.1, hhead0, hw₂_last, joinVec_zero]
  have hw₂_eq : w₂.1 = joinVec v 0 := by
    rw [← joinVec_proj w₂.1, hw₂_last]
  refine ⟨p, v, hv_ne, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, SetLike.mem_coe]
  change (invStereo y ∈ P ∧ invStereo y ∈ Sph n) ↔ ∃ t : ℝ, y = p + t • v
  constructor
  · rintro ⟨hyP, _⟩
    have hy_dir : joinVec y (-1) ∈ P.direction := by
      have hsub : invStereo y - northPoleVec n ∈ P.direction :=
        AffineSubspace.vsub_mem_direction hyP hNP
      rw [invStereo_sub_northPole] at hsub
      have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
      have hsmul := P.direction.smul_mem ((‖y‖ ^ 2 + 1) / 2) hsub
      rw [smul_smul] at hsmul
      have hc : (‖y‖ ^ 2 + 1) / 2 * (2 / (‖y‖ ^ 2 + 1)) = 1 := by field_simp [hd.ne']
      rwa [hc, one_smul] at hsmul
    let diff : P.direction := ⟨joinVec y (-1) - joinVec p (-1), P.direction.sub_mem hy_dir hw₁_mem⟩
    have hdiff_ker : diff ∈ LinearMap.ker φ := by
      change projLast (joinVec y (-1) - joinVec p (-1)) = 0
      rw [joinVec_sub, projLast_joinVec, sub_self]
    have hspan_ker : Submodule.span ℝ ({w₂} : Set P.direction) = LinearMap.ker φ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_singleton_le_iff_mem]; exact hw₂_ker
      · rw [finrank_span_singleton hw₂_ne, hker_dim]
    rw [← hspan_ker, Submodule.mem_span_singleton] at hdiff_ker
    rcases hdiff_ker with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hval := congr_arg Subtype.val ht
    change t • w₂.1 = joinVec y (-1) - joinVec p (-1) at hval
    rw [hw₂_eq, joinVec_smul, joinVec_sub] at hval
    have hhead := (joinVec_inj hval).1
    exact eq_add_of_sub_eq' hhead.symm
  · rintro ⟨t, rfl⟩
    refine ⟨?_, invStereo_mem_sph _⟩
    have hmem : joinVec (p + t • v) (-1) ∈ P.direction := by
      have heq : joinVec (p + t • v) (-1) = joinVec p (-1) + t • w₂.1 := by
        rw [hw₂_eq, joinVec_smul, joinVec_add, mul_zero, add_zero]
      rw [heq]
      exact P.direction.add_mem hw₁_mem (P.direction.smul_mem t w₂.2)
    have hsub : invStereo (p + t • v) - northPoleVec n ∈ P.direction := by
      rw [invStereo_sub_northPole]
      exact P.direction.smul_mem _ hmem
    have hadd := AffineSubspace.vadd_mem_of_mem_direction hsub hNP
    simpa [vadd_eq_add, sub_add_cancel] using hadd

private lemma isRoundSphere_of_isEuclidCircle {n : ℕ} {K : Set (E n)} (hK : IsEuclidCircle K) :
    IsRoundSphere n 2 (invStereo '' K) := by
  rcases hK with ⟨c, u, v, r, hr, hu, hv, huv, rfl⟩
  let eqA (d : E (n + 1)) : Prop :=
    ∀ w : E n, inner ℝ w u = 0 → inner ℝ w v = 0 →
      inner ℝ (projHead d) w + inner ℝ c w * projLast d = 0
  let eqB (d : E (n + 1)) : Prop :=
    2 * inner ℝ (projHead d) c + (‖c‖ ^ 2 - r ^ 2 - 1) * projLast d = 0
  have hhead_add : ∀ x y : E (n + 1), projHead (x + y) = projHead x + projHead y := fun _ _ => rfl
  have hhead_smul : ∀ (a : ℝ) (x : E (n + 1)), projHead (a • x) = a • projHead x := fun _ _ => rfl
  have hhead_sub : ∀ x y : E (n + 1), projHead (x - y) = projHead x - projHead y := fun _ _ => rfl
  let W : Submodule ℝ (E (n + 1)) :=
    { carrier := {d | eqA d ∧ eqB d}
      zero_mem' := by
        refine ⟨fun w _ _ => ?_, ?_⟩
        · change inner ℝ (0 : E n) w + inner ℝ c w * 0 = 0; simp
        · change 2 * inner ℝ (0 : E n) c + (‖c‖ ^ 2 - r ^ 2 - 1) * 0 = 0; simp
      add_mem' := by
        rintro x y ⟨hxA, hxB⟩ ⟨hyA, hyB⟩
        refine ⟨fun w hwu hwv => ?_, ?_⟩
        · have hx := hxA w hwu hwv
          have hy := hyA w hwu hwv
          change inner ℝ (projHead x + projHead y) w + inner ℝ c w * (projLast x + projLast y) = 0
          rw [inner_add_left]; linarith
        · change 2 * inner ℝ (projHead x + projHead y) c +
            (‖c‖ ^ 2 - r ^ 2 - 1) * (projLast x + projLast y) = 0
          rw [inner_add_left]; linarith
      smul_mem' := by
        rintro a x ⟨hxA, hxB⟩
        refine ⟨fun w hwu hwv => ?_, ?_⟩
        · have hx := hxA w hwu hwv
          change inner ℝ (a • projHead x) w + inner ℝ c w * (a * projLast x) = 0
          rw [inner_smul_left]; simp only [conj_trivial]
          calc a * inner ℝ (projHead x) w + inner ℝ c w * (a * projLast x)
              = a * (inner ℝ (projHead x) w + inner ℝ c w * projLast x) := by ring
            _ = 0 := by rw [hx, mul_zero]
        · change 2 * inner ℝ (a • projHead x) c +
            (‖c‖ ^ 2 - r ^ 2 - 1) * (a * projLast x) = 0
          rw [inner_smul_left]; simp only [conj_trivial]
          have hxB' : 2 * inner ℝ (projHead x) c + (‖c‖ ^ 2 - r ^ 2 - 1) * projLast x = 0 := hxB
          calc 2 * (a * inner ℝ (projHead x) c) + (‖c‖ ^ 2 - r ^ 2 - 1) * (a * projLast x)
              = a * (2 * inner ℝ (projHead x) c + (‖c‖ ^ 2 - r ^ 2 - 1) * projLast x) := by ring
            _ = 0 := by rw [hxB', mul_zero] }
  have hmem_inv : ∀ y : E n, (∃ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 ∧ y = c + a • u + b • v) →
      (∀ w : E n, inner ℝ w u = 0 → inner ℝ w v = 0 →
        inner ℝ (projHead (invStereo y)) w + inner ℝ c w * projLast (invStereo y) = inner ℝ c w) ∧
      2 * inner ℝ (projHead (invStereo y)) c +
        (‖c‖ ^ 2 - r ^ 2 - 1) * projLast (invStereo y) = ‖c‖ ^ 2 - r ^ 2 + 1 := by
    rintro y ⟨a, b, hab, rfl⟩
    have hd : 0 < ‖c + a • u + b • v‖ ^ 2 + 1 := by positivity
    constructor
    · intro w hwu hwv
      have huw : inner ℝ u w = 0 := by rw [real_inner_comm]; exact hwu
      have hvw : inner ℝ v w = 0 := by rw [real_inner_comm]; exact hwv
      simp only [invStereo, projHead_joinVec, projLast_joinVec, inner_smul_left, conj_trivial,
        inner_add_left, huw, hvw, mul_zero, add_zero]
      field_simp [hd.ne']
      ring
    · have hnorm_sub : ‖(c + a • u + b • v) - c‖ ^ 2 = r ^ 2 := by
        have h1 : c + a • u + b • v - c = a • u + b • v := by abel
        rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hu, hv, inner_smul_left, inner_smul_right, huv]
        simp only [conj_trivial]
        linarith
      have hnorm_y : ‖c + a • u + b • v‖ ^ 2 - 2 * inner ℝ (c + a • u + b • v) c + ‖c‖ ^ 2 = r ^ 2 := by
        rw [← norm_sub_sq_real]; exact hnorm_sub
      simp only [invStereo, projHead_joinVec, projLast_joinVec, inner_smul_left, conj_trivial]
      field_simp [hd.ne']
      nlinarith
  let x₀ : E (n + 1) := invStereo (c + r • u)
  have hx₀_eq := hmem_inv (c + r • u) ⟨r, 0, by ring, by simp⟩
  let P : AffineSubspace ℝ (E (n + 1)) := AffineSubspace.mk' x₀ W
  have hΨ_lin : ∀ d : W, ∀ w : E n, inner ℝ w u = 0 → inner ℝ w v = 0 →
      inner ℝ (projHead d.1 + projLast d.1 • c) w = 0 := fun d w hwu hwv => by
    rw [inner_add_left, inner_smul_left, conj_trivial, mul_comm (projLast d.1)]
    exact d.2.1 w hwu hwv
  let Ψ : W →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun d =>
        (inner ℝ (projHead d.1 + projLast d.1 • c) u,
         inner ℝ (projHead d.1 + projLast d.1 • c) v)
      map_add' := fun x y => by
        ext
        · change inner ℝ (projHead (x.1 + y.1) + projLast (x.1 + y.1) • c) u =
            inner ℝ (projHead x.1 + projLast x.1 • c) u +
            inner ℝ (projHead y.1 + projLast y.1 • c) u
          have h : projHead (x.1 + y.1) + projLast (x.1 + y.1) • c =
              (projHead x.1 + projLast x.1 • c) + (projHead y.1 + projLast y.1 • c) := by
            change (projHead x.1 + projHead y.1) + (projLast x.1 + projLast y.1) • c = _
            rw [add_smul]; abel
          rw [h, inner_add_left]
        · change inner ℝ (projHead (x.1 + y.1) + projLast (x.1 + y.1) • c) v =
            inner ℝ (projHead x.1 + projLast x.1 • c) v +
            inner ℝ (projHead y.1 + projLast y.1 • c) v
          have h : projHead (x.1 + y.1) + projLast (x.1 + y.1) • c =
              (projHead x.1 + projLast x.1 • c) + (projHead y.1 + projLast y.1 • c) := by
            change (projHead x.1 + projHead y.1) + (projLast x.1 + projLast y.1) • c = _
            rw [add_smul]; abel
          rw [h, inner_add_left]
      map_smul' := fun a x => by
        ext
        · change inner ℝ (projHead (a • x.1) + projLast (a • x.1) • c) u =
            a * inner ℝ (projHead x.1 + projLast x.1 • c) u
          have h : projHead (a • x.1) + projLast (a • x.1) • c =
              a • (projHead x.1 + projLast x.1 • c) := by
            change a • projHead x.1 + (a * projLast x.1) • c = _
            rw [smul_add, mul_smul]
          rw [h, inner_smul_left]; simp only [conj_trivial]
        · change inner ℝ (projHead (a • x.1) + projLast (a • x.1) • c) v =
            a * inner ℝ (projHead x.1 + projLast x.1 • c) v
          have h : projHead (a • x.1) + projLast (a • x.1) • c =
              a • (projHead x.1 + projLast x.1 • c) := by
            change a • projHead x.1 + (a * projLast x.1) • c = _
            rw [smul_add, mul_smul]
          rw [h, inner_smul_left]; simp only [conj_trivial] }
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have hdu : inner ℝ (projHead d.1 + projLast d.1 • c) u = 0 := congr_arg Prod.fst hd
    have hdv : inner ℝ (projHead d.1 + projLast d.1 • c) v = 0 := congr_arg Prod.snd hd
    let z : E n := projHead d.1 + projLast d.1 • c
    have hz_zero : z = 0 := by
      have hzu : inner ℝ z u = 0 := hdu
      have hzv : inner ℝ z v = 0 := hdv
      have hzz : inner ℝ z z = 0 := hΨ_lin d z hzu hzv
      exact inner_self_eq_zero.mp hzz
    have hhead_d : projHead d.1 = -(projLast d.1) • c := by
      have : projHead d.1 + projLast d.1 • c = 0 := hz_zero
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left this
    have hB : 2 * inner ℝ (projHead d.1) c + (‖c‖ ^ 2 - r ^ 2 - 1) * projLast d.1 = 0 := d.2.2
    rw [hhead_d, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq] at hB
    have hpos_coef : 0 < ‖c‖ ^ 2 + r ^ 2 + 1 := by positivity
    have hlast_d : projLast d.1 = 0 := by nlinarith
    have hhead_d0 : projHead d.1 = 0 := by rw [hhead_d, hlast_d, neg_zero, zero_smul]
    apply Subtype.ext
    change d.1 = 0
    rw [← joinVec_proj d.1, hhead_d0, hlast_d, joinVec_zero]
  have hmem_W_of_inv : ∀ y : E n, (∃ a b : ℝ, a ^ 2 + b ^ 2 = r ^ 2 ∧ y = c + a • u + b • v) →
      invStereo y - x₀ ∈ W := fun y hy => by
    have hy_eq := hmem_inv y hy
    refine ⟨fun w hwu hwv => ?_, ?_⟩
    · change inner ℝ (projHead (invStereo y) - projHead x₀) w +
        inner ℝ c w * (projLast (invStereo y) - projLast x₀) = 0
      rw [inner_sub_left]
      linarith [hy_eq.1 w hwu hwv, hx₀_eq.1 w hwu hwv]
    · change 2 * inner ℝ (projHead (invStereo y) - projHead x₀) c +
        (‖c‖ ^ 2 - r ^ 2 - 1) * (projLast (invStereo y) - projLast x₀) = 0
      rw [inner_sub_left]
      linarith [hy_eq.2, hx₀_eq.2]
  let d₁ : W := ⟨invStereo (c - r • u) - x₀, hmem_W_of_inv (c - r • u)
    ⟨-r, 0, by ring, by simp [sub_eq_add_neg]⟩⟩
  let d₂ : W := ⟨invStereo (c + r • v) - x₀, hmem_W_of_inv (c + r • v)
    ⟨0, r, by ring, by simp⟩⟩
  have hΨ_eval : ∀ (y : E n) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = r ^ 2) (hy : y = c + a • u + b • v),
      Ψ ⟨invStereo y - x₀, hmem_W_of_inv y ⟨a, b, hab, hy⟩⟩ =
        ((1 - projLast (invStereo y)) * a - (1 - projLast x₀) * r,
         (1 - projLast (invStereo y)) * b) := fun y a b hab hy => by
    have h1 : ∀ (z : E n), projHead (invStereo z) + projLast (invStereo z) • c =
        (1 - projLast (invStereo z)) • (z - c) + c := fun z => by
      have hd : 0 < ‖z‖ ^ 2 + 1 := by positivity
      simp only [invStereo, projHead_joinVec, projLast_joinVec]
      have hc1 : 1 - (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) = 2 / (‖z‖ ^ 2 + 1) := by
        field_simp [hd.ne']; ring
      rw [hc1, smul_sub]
      have hc2 : (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) = 1 - 2 / (‖z‖ ^ 2 + 1) := by
        field_simp [hd.ne']; ring
      rw [hc2, sub_smul, one_smul]
      abel
    have hdiff : projHead (invStereo y - x₀) + projLast (invStereo y - x₀) • c =
        (1 - projLast (invStereo y)) • (a • u + b • v) - (1 - projLast x₀) • (r • u) := by
      have hsub : projHead (invStereo y - x₀) + projLast (invStereo y - x₀) • c =
          (projHead (invStereo y) + projLast (invStereo y) • c) -
          (projHead x₀ + projLast x₀ • c) := by
        change (projHead (invStereo y) - projHead x₀) +
          (projLast (invStereo y) - projLast x₀) • c = _
        rw [sub_smul]; abel
      rw [hsub, h1 y, h1 (c + r • u), hy]
      have hya : c + a • u + b • v - c = a • u + b • v := by abel
      have hxa : c + r • u - c = r • u := by abel
      rw [hya, hxa]; abel
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
    ext
    · change inner ℝ (projHead (invStereo y - x₀) + projLast (invStereo y - x₀) • c) u = _
      rw [hdiff, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, huu, hvu]
      simp only [conj_trivial]; ring
    · change inner ℝ (projHead (invStereo y - x₀) + projLast (invStereo y - x₀) • c) v = _
      rw [hdiff, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left, huv, hvv]
      simp only [conj_trivial]; ring
  have hΨ_surj : Function.Surjective Ψ := by
    let s₀ := 1 - projLast x₀
    let s₁ := 1 - projLast (invStereo (c - r • u))
    let s₂ := 1 - projLast (invStereo (c + r • v))
    have hs₀ : 0 < s₀ := sub_pos.mpr (projLast_lt_one_of_ne_northPole (invStereo_mem_sph _) (invStereo_ne_northPole _))
    have hs₁ : 0 < s₁ := sub_pos.mpr (projLast_lt_one_of_ne_northPole (invStereo_mem_sph _) (invStereo_ne_northPole _))
    have hs₂ : 0 < s₂ := sub_pos.mpr (projLast_lt_one_of_ne_northPole (invStereo_mem_sph _) (invStereo_ne_northPole _))
    have hd₁ : Ψ d₁ = (-(s₁ + s₀) * r, 0) := by
      have h := hΨ_eval (c - r • u) (-r) 0 (by ring) (by simp [sub_eq_add_neg])
      rw [show d₁ = ⟨invStereo (c - r • u) - x₀, _⟩ from rfl, h]
      ext <;> dsimp [s₀, s₁] <;> ring
    have hd₂ : Ψ d₂ = (-s₀ * r, s₂ * r) := by
      have h := hΨ_eval (c + r • v) 0 r (by ring) (by simp)
      rw [show d₂ = ⟨invStereo (c + r • v) - x₀, _⟩ from rfl, h]
      ext
      · dsimp [s₀]; ring
      · dsimp [s₂]
    intro ⟨p₁, p₂⟩
    let β : ℝ := p₂ / (s₂ * r)
    let α : ℝ := (p₁ + β * (s₀ * r)) / (-(s₁ + s₀) * r)
    refine ⟨α • d₁ + β • d₂, ?_⟩
    rw [map_add, map_smul, map_smul, hd₁, hd₂]
    have hc1 : -(s₁ + s₀) * r ≠ 0 := by nlinarith
    have hc2 : s₂ * r ≠ 0 := by positivity
    ext
    · change α * (-(s₁ + s₀) * r) + β * (-s₀ * r) = p₁
      dsimp [α, β]
      field_simp [hc1, hc2]
      ring
    · change α * 0 + β * (s₂ * r) = p₂
      dsimp [β]
      field_simp [hc2]
      ring
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    have heq := (LinearEquiv.ofBijective Ψ ⟨hΨ_inj, hΨ_surj⟩).finrank_eq
    rw [heq, Module.finrank_prod, Module.finrank_self]
  · ext x
    dsimp only [P]
    simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hmem_W_of_inv y hy, invStereo_mem_sph y⟩
    · rintro ⟨hxW, hxS⟩
      have hxA : ∀ w : E n, inner ℝ w u = 0 → inner ℝ w v = 0 →
          inner ℝ (projHead x) w + inner ℝ c w * projLast x = inner ℝ c w := fun w hwu hwv => by
        have h1 := hxW.1 w hwu hwv
        change inner ℝ (projHead x - projHead x₀) w +
          inner ℝ c w * (projLast x - projLast x₀) = 0 at h1
        rw [inner_sub_left] at h1
        linarith [hx₀_eq.1 w hwu hwv]
      have hxB : 2 * inner ℝ (projHead x) c + (‖c‖ ^ 2 - r ^ 2 - 1) * projLast x =
          ‖c‖ ^ 2 - r ^ 2 + 1 := by
        have h2 := hxW.2
        change 2 * inner ℝ (projHead x - projHead x₀) c +
          (‖c‖ ^ 2 - r ^ 2 - 1) * (projLast x - projLast x₀) = 0 at h2
        rw [inner_sub_left] at h2
        linarith [hx₀_eq.2]
      have hxN : x ≠ northPoleVec n := by
        intro hN
        rw [hN] at hxB
        simp only [northPoleVec, projHead_joinVec, projLast_joinVec, inner_zero_left] at hxB
        linarith
      let y : E n := stereo x
      have hy_inv : invStereo y = x := invStereo_stereo hxS hxN
      have hlt : projLast x < 1 := projLast_lt_one_of_ne_northPole hxS hxN
      have hpos : 0 < 1 - projLast x := sub_pos.mpr hlt
      have hhead_y : projHead x = (1 - projLast x) • y := by
        rw [show y = (1 / (1 - projLast x)) • projHead x from rfl, smul_smul]
        have hc : (1 - projLast x) * (1 / (1 - projLast x)) = 1 := by field_simp [hpos.ne']
        rw [hc, one_smul]
      let a : ℝ := inner ℝ (y - c) u
      let b : ℝ := inner ℝ (y - c) v
      have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
      have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
      let w : E n := (y - c) - a • u - b • v
      have hwu : inner ℝ w u = 0 := by
        simp only [w, inner_sub_left, inner_smul_left, conj_trivial, huu, hvu, a]
        ring
      have hwv : inner ℝ w v = 0 := by
        simp only [w, inner_sub_left, inner_smul_left, conj_trivial, huv, hvv, b]
        ring
      have hyw : inner ℝ (y - c) w = 0 := by
        have hAw := hxA w hwu hwv
        rw [hhead_y, inner_smul_left, conj_trivial] at hAw
        rw [inner_sub_left]
        nlinarith
      have hww : inner ℝ w w = 0 := by
        have h1 : inner ℝ w w = inner ℝ (y - c) w - a * inner ℝ u w - b * inner ℝ v w := by
          simp only [w, inner_sub_left, inner_smul_left, conj_trivial]
        rw [h1, hyw, real_inner_comm w u, hwu, real_inner_comm w v, hwv]
        ring
      have hw0 : w = 0 := inner_self_eq_zero.mp hww
      have hy_eq : y = c + a • u + b • v := by
        have : (y - c) - a • u - b • v = 0 := hw0
        calc y = c + a • u + b • v + ((y - c) - a • u - b • v) := by abel
          _ = c + a • u + b • v := by rw [this, add_zero]
      have hnorm_y : (1 - projLast x) * ‖y‖ ^ 2 = 1 + projLast x := by
        have hx1 : ‖projHead x‖ ^ 2 + (projLast x) ^ 2 = 1 := by
          rw [← norm_sq_eq_head_add_last, norm_eq_one_of_mem_sph hxS, one_pow]
        rw [hhead_y, norm_smul, Real.norm_of_nonneg hpos.le, mul_pow] at hx1
        have h1 : (1 - projLast x) * ((1 - projLast x) * ‖y‖ ^ 2 - (1 + projLast x)) = 0 := by
          nlinarith
        rcases mul_eq_zero.mp h1 with h0 | h0
        · linarith
        · linarith
      have hnorm_sub : ‖y - c‖ ^ 2 = r ^ 2 := by
        rw [norm_sub_sq_real]
        rw [hhead_y, inner_smul_left, conj_trivial] at hxB
        have hmul : (1 - projLast x) * (‖y‖ ^ 2 - 2 * inner ℝ y c + ‖c‖ ^ 2 - r ^ 2) = 0 := by
          have h2 : (1 - projLast x) * ‖y‖ ^ 2 = 1 + projLast x := hnorm_y
          linear_combination h2 - hxB
        rcases mul_eq_zero.mp hmul with h0 | h0
        · linarith
        · linarith
      have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
        have h1 : y - c = a • u + b • v := by rw [hy_eq]; abel
        rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hu, hv, inner_smul_left, inner_smul_right, huv] at hnorm_sub
        simp only [conj_trivial] at hnorm_sub
        linarith
      exact ⟨y, ⟨a, b, hab, hy_eq⟩, hy_inv⟩
  · refine ⟨invStereo (c + r • u), ⟨c + r • u, ⟨r, 0, by ring, by simp⟩, rfl⟩,
      invStereo (c - r • u), ⟨c - r • u, ⟨-r, 0, by ring, by simp [sub_eq_add_neg]⟩, rfl⟩, ?_⟩
    intro heq
    have h1 := congr_arg stereo heq
    rw [stereo_invStereo, stereo_invStereo] at h1
    have h2 : (2 * r) • u = 0 := by
      have hsub : (c + r • u) - (c - r • u) = 0 := sub_eq_zero.mpr h1
      have hcalc : (c + r • u) - (c - r • u) = (2 * r) • u := by
        rw [two_mul, add_smul]
        abel
      rw [← hcalc]
      exact hsub
    rcases smul_eq_zero.mp h2 with hr0 | hu0
    · linarith
    · rw [hu0, norm_zero] at hu; norm_num at hu

private lemma exists_sphere_eq_of_isRoundSphere_not_mem_northPole {n : ℕ}
    {C : Set (E (n + 1))} (hC : IsRoundSphere n 2 C) (hN : northPoleVec n ∉ C) :
    ∃ (c₀ : E n) (R : ℝ), ∀ y : E n, invStereo y ∈ C → ‖y - c₀‖ ^ 2 = R := by
  rcases hC with ⟨P, _, rfl, hnt⟩
  have hNP : northPoleVec n ∉ P := fun h => hN ⟨h, northPoleVec_mem_sph n⟩
  rcases hnt.nonempty with ⟨x₀, hx₀P, _⟩
  have hnot_dir : northPoleVec n - x₀ ∉ P.direction := fun h => by
    have h1 := AffineSubspace.vadd_mem_of_mem_direction h hx₀P
    exact hNP (by simpa [vadd_eq_add, sub_add_cancel] using h1)
  have hex_w : ∃ w ∈ P.directionᗮ, inner ℝ w (northPoleVec n - x₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmem : northPoleVec n - x₀ ∈ (P.directionᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      exact hall
    rw [Submodule.orthogonal_orthogonal] at hmem
    exact hnot_dir hmem
  rcases hex_w with ⟨w, hw_orth, hw_ne⟩
  let a : E n := projHead w
  let β : ℝ := projLast w
  let α : ℝ := inner ℝ w x₀
  have hw_eq : w = joinVec a β := (joinVec_proj w).symm
  have hαβ : α - β ≠ 0 := by
    intro h0
    apply hw_ne
    rw [inner_sub_right]
    have hN_in : inner ℝ w (northPoleVec n) = β := by
      rw [hw_eq, northPoleVec, inner_joinVec, inner_zero_right, zero_add, mul_one]
    rw [hN_in]
    linarith
  let c₀ : E n := (1 / (α - β)) • a
  let d₀ : ℝ := (α + β) / (α - β)
  refine ⟨c₀, ‖c₀‖ ^ 2 - d₀, ?_⟩
  intro y hy
  have hyP : invStereo y ∈ P := hy.1
  have hdir : invStereo y - x₀ ∈ P.direction := AffineSubspace.vsub_mem_direction hyP hx₀P
  have horth : inner ℝ w (invStereo y - x₀) = 0 :=
    Submodule.inner_left_of_mem_orthogonal hdir hw_orth
  have hinner : inner ℝ w (invStereo y) = α := by
    rw [inner_sub_right] at horth
    linarith
  have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hcalc : inner ℝ w (invStereo y) =
      (2 * inner ℝ a y + β * (‖y‖ ^ 2 - 1)) / (‖y‖ ^ 2 + 1) := by
    rw [hw_eq, invStereo, inner_joinVec, inner_smul_right]
    field_simp [hd.ne']
  rw [hcalc] at hinner
  have heq : (α - β) * ‖y‖ ^ 2 - 2 * inner ℝ a y + (α + β) = 0 := by
    have h1 := (div_eq_iff hd.ne').mp hinner
    linarith
  rw [norm_sub_sq_real]
  have hinner_c : inner ℝ y c₀ = (1 / (α - β)) * inner ℝ a y := by
    rw [real_inner_comm, inner_smul_left, conj_trivial]
  rw [hinner_c]
  dsimp [d₀]
  field_simp [hαβ]
  nlinarith

/-! ### Part 3: Bijections of E n preserving lines and mapping circles into spheres are similarities -/

private def affLine {n : ℕ} (p q : E n) : Set (E n) :=
  {x | ∃ t : ℝ, x = p + t • (q - p)}

private def affPlane {n : ℕ} (o p q : E n) : Set (E n) :=
  {x | ∃ s t : ℝ, x = o + s • (p - o) + t • (q - o)}

private lemma left_mem_affLine {n : ℕ} (p q : E n) : p ∈ affLine p q :=
  ⟨0, by simp⟩

private lemma right_mem_affLine {n : ℕ} (p q : E n) : q ∈ affLine p q :=
  ⟨1, by simp⟩

private lemma isAffineLine_affLine {n : ℕ} {p q : E n} (hpq : p ≠ q) :
    IsAffineLine (affLine p q) :=
  ⟨p, q - p, sub_ne_zero.mpr hpq.symm, rfl⟩

private lemma eq_affLine_of_mem {n : ℕ} {L : Set (E n)} (hL : IsAffineLine L)
    {p q : E n} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : L = affLine p q := by
  rcases hL with ⟨p₀, v, hv, rfl⟩
  rcases hp with ⟨tp, rfl⟩
  rcases hq with ⟨tq, rfl⟩
  have ht : tq - tp ≠ 0 := by
    intro h0
    apply hpq
    have : tp = tq := by linarith
    rw [this]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(t - tp) / (tq - tp), ?_⟩
    have hdiff : (p₀ + tq • v) - (p₀ + tp • v) = (tq - tp) • v := by
      rw [sub_smul]; abel
    rw [hdiff, smul_smul, div_mul_cancel₀ _ ht, sub_smul]
    abel
  · rintro ⟨s, rfl⟩
    refine ⟨tp + s * (tq - tp), ?_⟩
    have hdiff : (p₀ + tq • v) - (p₀ + tp • v) = (tq - tp) • v := by
      rw [sub_smul]; abel
    rw [hdiff, smul_smul, add_smul]
    abel

private lemma image_affLine {n : ℕ} {h : E n → E n}
    (hinj : Function.Injective h)
    (hlines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (h '' L))
    {p q : E n} (hpq : p ≠ q) :
    h '' affLine p q = affLine (h p) (h q) := by
  have hL : IsAffineLine (h '' affLine p q) := hlines _ (isAffineLine_affLine hpq)
  exact eq_affLine_of_mem hL ⟨p, left_mem_affLine p q, rfl⟩
    ⟨q, right_mem_affLine p q, rfl⟩ (hinj.ne hpq)

private lemma mem_affPlane_iff {n : ℕ} {o p q : E n} (_hpo : p ≠ o) (hq : q ∉ affLine o p)
    (x : E n) :
    x ∈ affPlane o p q ↔
      x ∈ affLine o p ∨ x ∈ affLine o q ∨
        ∃ a ∈ affLine o p, ∃ b ∈ affLine o q, a ≠ b ∧ x ∈ affLine a b := by
  constructor
  · rintro ⟨s, t, rfl⟩
    by_cases ht : t = 0
    · left; exact ⟨s, by simp [ht]⟩
    · by_cases hs : s = 0
      · right; left; exact ⟨t, by simp [hs]⟩
      · right; right
        let a : E n := o + (2 * s) • (p - o)
        let b : E n := o + (2 * t) • (q - o)
        refine ⟨a, ⟨2 * s, rfl⟩, b, ⟨2 * t, rfl⟩, ?_, (1 / 2 : ℝ), ?_⟩
        · intro hab
          apply hq
          have hsub : (2 * t) • (q - o) = (2 * s) • (p - o) := by
            have : o + (2 * t) • (q - o) = o + (2 * s) • (p - o) := hab.symm
            exact add_left_cancel this
          refine ⟨s / t, ?_⟩
          have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
          have hqsub : q - o = (s / t) • (p - o) := by
            have h1 := congr_arg (fun z : E n => (1 / (2 * t)) • z) hsub
            simp only [smul_smul] at h1
            have hc1 : 1 / (2 * t) * (2 * t) = 1 := by field_simp [ht]
            have hc2 : 1 / (2 * t) * (2 * s) = s / t := by field_simp [ht]
            rwa [hc1, one_smul, hc2] at h1
          calc q = o + (q - o) := by abel
            _ = o + (s / t) • (p - o) := by rw [hqsub]
        · dsimp only [a, b]
          module
  · rintro (⟨s, rfl⟩ | ⟨t, rfl⟩ | ⟨a, ⟨s₁, rfl⟩, b, ⟨t₁, rfl⟩, _, r, rfl⟩)
    · exact ⟨s, 0, by simp⟩
    · exact ⟨0, t, by simp⟩
    · refine ⟨(1 - r) * s₁, r * t₁, ?_⟩
      module

private lemma image_affPlane {n : ℕ} {h : E n → E n}
    (hbij : Function.Bijective h)
    (hlines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (h '' L))
    {o p q : E n} (hpo : p ≠ o) (hq : q ∉ affLine o p) :
    h '' affPlane o p q = affPlane (h o) (h p) (h q) := by
  have hpo' : h p ≠ h o := hbij.1.ne hpo
  have hq' : h q ∉ affLine (h o) (h p) := by
    rw [← image_affLine hbij.1 hlines hpo.symm]
    rintro ⟨z, hz, hzq⟩
    exact hq (hbij.1 hzq ▸ hz)
  ext y
  rcases hbij.2 y with ⟨x, rfl⟩
  rw [hbij.1.mem_set_image, mem_affPlane_iff hpo hq, mem_affPlane_iff hpo' hq']
  have hop := image_affLine hbij.1 hlines hpo.symm
  have hqo : q ≠ o := fun h0 => hq (h0 ▸ left_mem_affLine o p)
  have hoq := image_affLine hbij.1 hlines hqo.symm
  constructor
  · rintro (h1 | h2 | ⟨a, ha, b, hb, hab, hx⟩)
    · left; rw [← hop]; exact ⟨x, h1, rfl⟩
    · right; left; rw [← hoq]; exact ⟨x, h2, rfl⟩
    · right; right
      refine ⟨h a, hop ▸ ⟨a, ha, rfl⟩, h b, hoq ▸ ⟨b, hb, rfl⟩, hbij.1.ne hab, ?_⟩
      rw [← image_affLine hbij.1 hlines hab]
      exact ⟨x, hx, rfl⟩
  · rintro (h1 | h2 | ⟨a', ha', b', hb', hab', hx⟩)
    · left; rw [← hop, hbij.1.mem_set_image] at h1; exact h1
    · right; left; rw [← hoq, hbij.1.mem_set_image] at h2; exact h2
    · right; right
      rw [← hop] at ha'; rcases ha' with ⟨a, ha, rfl⟩
      rw [← hoq] at hb'; rcases hb' with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h0 => hab' (congr_arg h h0)
      rw [← image_affLine hbij.1 hlines hab, hbij.1.mem_set_image] at hx
      exact ⟨a, ha, b, hb, hab, hx⟩

private lemma map_add_of_not_mem_affLine {n : ℕ} {h : E n → E n}
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hlines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (h '' L))
    {x y : E n} (hx : x ≠ 0) (hy : y ∉ affLine 0 x) :
    h (x + y) = h x + h y := by
  have hxy_mem : x + y ∈ affPlane 0 x y := ⟨1, 1, by simp⟩
  have hxy_im : h (x + y) ∈ affPlane 0 (h x) (h y) := by
    rw [← h0, ← image_affPlane hbij hlines hx hy]
    exact ⟨x + y, hxy_mem, rfl⟩
  rcases hxy_im with ⟨s, t, hst⟩
  simp only [zero_add, sub_zero] at hst
  have hy0 : y ≠ 0 := fun h' => hy (h' ▸ left_mem_affLine 0 x)
  have hy_ne_xy : y ≠ x + y := fun h' => hx (by
    have : x = 0 := by
      have h1 : (x + y) - y = 0 := by rw [← h', sub_self]
      simpa using h1
    exact this)
  have hx_ne_xy : x ≠ x + y := fun h' => hy0 (by
    have : y = 0 := by
      have h1 : (x + y) - x = 0 := by rw [← h', sub_self]
      simpa using h1
    exact this)
  have hdisj1 : Disjoint (affLine 0 x) (affLine y (x + y)) := by
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, hz⟩
    apply hy
    refine ⟨a - b, ?_⟩
    simp only [zero_add, sub_zero, add_sub_cancel_right] at hz ⊢
    calc y = a • x - b • x := eq_sub_of_add_eq hz.symm
      _ = (a - b) • x := (sub_smul a b x).symm
  have hdisj2 : Disjoint (affLine 0 y) (affLine x (x + y)) := by
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, hz⟩
    apply hy
    have hdiff : x + y - x = y := by abel
    rw [hdiff] at hz
    simp only [zero_add, sub_zero] at hz
    have h1 : (a - b) • y = x := by
      rw [sub_smul]
      exact sub_eq_of_eq_add hz
    have hab : a - b ≠ 0 := by
      intro hab0
      rw [hab0, zero_smul] at h1
      exact hx h1.symm
    refine ⟨1 / (a - b), ?_⟩
    simp only [zero_add, sub_zero]
    rw [← h1, smul_smul, one_div_mul_cancel hab, one_smul]
  have hdisj1' : Disjoint (affLine 0 (h x)) (affLine (h y) (h (x + y))) := by
    rw [← h0, ← image_affLine hbij.1 hlines hx.symm, ← image_affLine hbij.1 hlines hy_ne_xy]
    exact Set.disjoint_image_of_injective hbij.1 hdisj1
  have hdisj2' : Disjoint (affLine 0 (h y)) (affLine (h x) (h (x + y))) := by
    rw [← h0, ← image_affLine hbij.1 hlines hy0.symm, ← image_affLine hbij.1 hlines hx_ne_xy]
    exact Set.disjoint_image_of_injective hbij.1 hdisj2
  have ht : t = 1 := by
    by_contra ht1
    have htm : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
    let r : ℝ := -1 / (t - 1)
    have hmem1 : (r * s) • h x ∈ affLine 0 (h x) := ⟨r * s, by simp⟩
    have hmem2 : (r * s) • h x ∈ affLine (h y) (h (x + y)) := by
      refine ⟨r, ?_⟩
      rw [hst]
      have hdiff : s • h x + t • h y - h y = s • h x + (t - 1) • h y := by
        rw [sub_smul, one_smul]; abel
      rw [hdiff, smul_add, smul_smul, smul_smul]
      have hr : r * (t - 1) = -1 := by dsimp [r]; field_simp [htm]
      rw [hr, neg_one_smul]
      abel
    exact Set.disjoint_left.mp hdisj1' hmem1 hmem2
  have hs : s = 1 := by
    by_contra hs1
    have hsm : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    let r : ℝ := -1 / (s - 1)
    have hmem1 : (r * t) • h y ∈ affLine 0 (h y) := ⟨r * t, by simp⟩
    have hmem2 : (r * t) • h y ∈ affLine (h x) (h (x + y)) := by
      refine ⟨r, ?_⟩
      rw [hst]
      have hdiff : s • h x + t • h y - h x = (s - 1) • h x + t • h y := by
        rw [sub_smul, one_smul]; abel
      rw [hdiff, smul_add, smul_smul, smul_smul]
      have hr : r * (s - 1) = -1 := by dsimp [r]; field_simp [hsm]
      rw [hr, neg_one_smul]
      abel
    exact Set.disjoint_left.mp hdisj2' hmem1 hmem2
  rw [hst, hs, ht, one_smul, one_smul]

private lemma exists_not_mem_affLine {n : ℕ} (hn : 1 < n) (x : E n) :
    ∃ z : E n, z ∉ affLine 0 x := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let e0 : E n := EuclideanSpace.single i0 1
  let e1 : E n := EuclideanSpace.single i1 1
  by_cases h0 : e0 ∉ affLine 0 x
  · exact ⟨e0, h0⟩
  · push Not at h0
    refine ⟨e1, ?_⟩
    rintro ⟨t1, ht1⟩
    rcases h0 with ⟨t0, ht0⟩
    simp only [zero_add, sub_zero] at ht0 ht1
    have h00 : (e0 : E n) i0 = 1 := by simp [e0]
    have h01 : (e0 : E n) i1 = 0 := by simp [e0, i0, i1]
    have h10 : (e1 : E n) i0 = 0 := by simp [e1, i0, i1]
    have h11 : (e1 : E n) i1 = 1 := by simp [e1]
    have hxt0 : t0 * x i0 = 1 := by
      have := congr_fun (congr_arg WithLp.ofLp ht0) i0
      simpa [h00] using this.symm
    have hxt01 : t0 * x i1 = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp ht0) i1
      simpa [h01] using this.symm
    have hxt11 : t1 * x i1 = 1 := by
      have := congr_fun (congr_arg WithLp.ofLp ht1) i1
      simpa [h11] using this.symm
    have ht0_ne : t0 ≠ 0 := by intro h; rw [h, zero_mul] at hxt0; norm_num at hxt0
    have hxi1 : x i1 = 0 := (mul_eq_zero.mp hxt01).resolve_left ht0_ne
    rw [hxi1, mul_zero] at hxt11
    norm_num at hxt11

private lemma exists_unit_orth {n : ℕ} (hn : 1 < n) {e : E n} (he : ‖e‖ = 1) :
    ∃ e' : E n, ‖e'‖ = 1 ∧ inner ℝ e e' = 0 := by
  rcases exists_not_mem_affLine hn e with ⟨z, hz⟩
  let w : E n := z - inner ℝ e z • e
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hz
    refine ⟨inner ℝ e z, ?_⟩
    simp only [zero_add, sub_zero]
    exact sub_eq_zero.mp hw0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  refine ⟨(1 / ‖w‖) • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hw_pos.ne']
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring

private lemma map_add_all {n : ℕ} (hn : 1 < n) {h : E n → E n}
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hlines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (h '' L))
    (x y : E n) : h (x + y) = h x + h y := by
  by_cases hx : x = 0
  · simp [hx, h0]
  by_cases hy : y = 0
  · simp [hy, h0]
  by_cases hyL : y ∉ affLine 0 x
  · exact map_add_of_not_mem_affLine hbij h0 hlines hx hyL
  push Not at hyL
  rcases hyL with ⟨c, hc⟩
  simp only [zero_add, sub_zero] at hc
  rcases exists_not_mem_affLine hn x with ⟨z, hz⟩
  have hzy : z ∉ affLine 0 y := by
    rintro ⟨t, ht⟩
    simp only [zero_add, sub_zero] at ht
    apply hz
    refine ⟨t * c, ?_⟩
    simp only [zero_add, sub_zero]
    rw [ht, hc, smul_smul]
  have hyz_not_x : y + z ∉ affLine 0 x := by
    rintro ⟨t, ht⟩
    simp only [zero_add, sub_zero] at ht
    apply hz
    refine ⟨t - c, ?_⟩
    simp only [zero_add, sub_zero]
    rw [sub_smul, ← ht, ← hc]
    abel
  have h1 : h (x + (y + z)) = h x + h (y + z) :=
    map_add_of_not_mem_affLine hbij h0 hlines hx hyz_not_x
  have h2 : h (y + z) = h y + h z :=
    map_add_of_not_mem_affLine hbij h0 hlines hy hzy
  by_cases hxy : x + y = 0
  · have h3 : x + (y + z) = z := by rw [← add_assoc, hxy, zero_add]
    rw [h3, h2] at h1
    rw [hxy, h0]
    have h4 : h x + h y + h z = 0 + h z := by rw [zero_add, add_assoc, ← h1]
    exact (add_right_cancel h4).symm
  · have hz_xy : z ∉ affLine 0 (x + y) := by
      rintro ⟨t, ht⟩
      simp only [zero_add, sub_zero] at ht
      apply hz
      refine ⟨t * (1 + c), ?_⟩
      simp only [zero_add, sub_zero]
      rw [ht, hc]
      module
    have h3 : h ((x + y) + z) = h (x + y) + h z :=
      map_add_of_not_mem_affLine hbij h0 hlines hxy hz_xy
    rw [add_assoc, h1, h2, ← add_assoc] at h3
    exact add_right_cancel h3.symm

private lemma additive_bounded_eq_id {φ : ℝ → ℝ}
    (hadd : ∀ a b, φ (a + b) = φ a + φ b) (h1 : φ 1 = 1)
    {C : ℝ} (hbdd : ∀ t : ℝ, |t| ≤ 1 → |φ t| ≤ C) :
    ∀ t : ℝ, φ t = t := by
  have h0 : φ 0 = 0 := by
    have := hadd 0 0; rw [add_zero] at this; linarith
  have hneg : ∀ a, φ (-a) = -φ a := fun a => by
    have := hadd a (-a); rw [add_neg_cancel, h0] at this; linarith
  have hnat : ∀ (k : ℕ) (a : ℝ), φ ((k : ℝ) * a) = (k : ℝ) * φ a := fun k a => by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hadd, ih]
      ring
  have hint : ∀ m : ℤ, φ (m : ℝ) = (m : ℝ) := fun m => by
    cases m with
    | ofNat k =>
      have := hnat k 1
      simpa [h1] using this
    | negSucc k =>
      have hsub : ((Int.negSucc k : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hsub, hneg]
      have := hnat (k + 1) 1
      simpa [h1] using congr_arg Neg.neg this
  intro t
  by_contra hne
  have hpos : 0 < |φ t - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hC : 0 ≤ C := le_trans (abs_nonneg (φ 0)) (hbdd 0 (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + 1) / |φ t - t|)
  have hN_pos : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let m : ℤ := ⌊(N : ℝ) * t⌋
  have hm_le : (m : ℝ) ≤ (N : ℝ) * t := Int.floor_le _
  have hm_lt : (N : ℝ) * t < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_bdd : |(N : ℝ) * t - (m : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hφ_diff : |φ ((N : ℝ) * t - (m : ℝ))| ≤ C := hbdd _ hdiff_bdd
  have hφ_eq : φ ((N : ℝ) * t - (m : ℝ)) = (N : ℝ) * φ t - (m : ℝ) := by
    rw [sub_eq_add_neg, hadd, hneg, hnat, hint]
    ring
  rw [hφ_eq] at hφ_diff
  have htri : (N : ℝ) * |φ t - t| ≤ C + 1 := by
    calc (N : ℝ) * |φ t - t| = |(N : ℝ) * (φ t - t)| := by
          rw [abs_mul, abs_of_pos hN_pos]
      _ = |((N : ℝ) * φ t - (m : ℝ)) - ((N : ℝ) * t - (m : ℝ))| := by ring_nf
      _ ≤ |(N : ℝ) * φ t - (m : ℝ)| + |(N : ℝ) * t - (m : ℝ)| := abs_sub _ _
      _ ≤ C + 1 := add_le_add hφ_diff hdiff_bdd
  have hlt : C + 1 < (N : ℝ) * |φ t - t| := by
    exact (div_lt_iff₀ hpos).mp hN
  linarith

private lemma exists_similarity_of_bijective_lines_circles {n : ℕ} (hn : 1 < n)
    {g : E n → E n} (hbij : Function.Bijective g)
    (hlines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (g '' L))
    (hcircles : ∀ K : Set (E n), IsEuclidCircle K →
      ∃ (c₀ : E n) (R : ℝ), ∀ y ∈ g '' K, ‖y - c₀‖ ^ 2 = R) :
    ∃ (a : ℝ) (U : E n ≃ₗᵢ[ℝ] E n) (b : E n), 0 < a ∧ ∀ y : E n, g y = a • U y + b := by
  let b : E n := g 0
  let h : E n → E n := fun y => g y - b
  have hh0 : h 0 = 0 := sub_self b
  have hh_bij : Function.Bijective h := by
    refine ⟨fun x y hxy => hbij.1 (sub_left_inj.mp hxy), fun y => ?_⟩
    rcases hbij.2 (y + b) with ⟨x, hx⟩
    exact ⟨x, by dsimp [h]; rw [hx, add_sub_cancel_right]⟩
  have hh_lines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (h '' L) := by
    intro L hL
    rcases hlines L hL with ⟨p, v, hv, hpv⟩
    refine ⟨p - b, v, hv, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hgx : g x ∈ g '' L := ⟨x, hx, rfl⟩
      rw [hpv] at hgx
      rcases hgx with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      dsimp [h]; rw [ht]; abel
    · rintro ⟨t, rfl⟩
      have hmem : p + t • v ∈ g '' L := by rw [hpv]; exact ⟨t, rfl⟩
      rcases hmem with ⟨x, hx, hgx⟩
      refine ⟨x, hx, ?_⟩
      dsimp [h]; rw [hgx]; abel
  have hh_add : ∀ x y, h (x + y) = h x + h y := map_add_all hn hh_bij hh0 hh_lines
  have hh_smul_unit : ∀ (e : E n), ‖e‖ = 1 → ∀ t : ℝ, h (t • e) = t • h e := by
    intro e he
    have he0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; norm_num at he
    have hhe0 : h e ≠ 0 := by
      intro h0; exact he0 (hh_bij.1 (h0.trans hh0.symm))
    have hcol : ∀ t : ℝ, ∃ r : ℝ, h (t • e) = r • h e := fun t => by
      have hmem : h (t • e) ∈ affLine 0 (h e) := by
        rw [← hh0, ← image_affLine hh_bij.1 hh_lines he0.symm]
        exact ⟨t • e, ⟨t, by simp⟩, rfl⟩
      rcases hmem with ⟨r, hr⟩
      exact ⟨r, by simpa using hr⟩
    choose φ hφ using hcol
    have hφ_add : ∀ s t, φ (s + t) = φ s + φ t := fun s t => by
      have h1 : φ (s + t) • h e = (φ s + φ t) • h e := by
        rw [← hφ, add_smul, hh_add, hφ, hφ, add_smul]
      have h2 : (φ (s + t) - (φ s + φ t)) • h e = 0 := by
        rw [sub_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hhe0)
    have hφ_one : φ 1 = 1 := by
      have h1 := hφ 1
      rw [one_smul] at h1
      have h2 : (φ 1 - 1) • h e = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hhe0)
    rcases exists_unit_orth hn he with ⟨e', he', hee'⟩
    let K : Set (E n) := {y | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ^ 2 ∧ y = 0 + a • e + b • e'}
    have hK : IsEuclidCircle K := ⟨0, e, e', 1, one_pos, he, he', hee', rfl⟩
    rcases hcircles K hK with ⟨c₀, R, hR⟩
    let M : ℝ := Real.sqrt (max R 0) + ‖c₀ - b‖
    have hbdd_K : ∀ p ∈ K, ‖h p‖ ≤ M := fun p hp => by
      have hgp : ‖g p - c₀‖ ^ 2 = R := hR (g p) ⟨p, hp, rfl⟩
      have hnorm : ‖g p - c₀‖ ≤ Real.sqrt (max R 0) := by
        have h1 : ‖g p - c₀‖ ^ 2 ≤ max R 0 := by rw [hgp]; exact le_max_left R 0
        exact Real.le_sqrt_of_sq_le h1
      have htri : ‖h p‖ ≤ ‖g p - c₀‖ + ‖c₀ - b‖ := by
        have : h p = (g p - c₀) + (c₀ - b) := by dsimp [h]; abel
        rw [this]
        exact norm_add_le _ _
      linarith
    have hφ_bdd : ∀ t : ℝ, |t| ≤ 1 → |φ t| ≤ M / ‖h e‖ := fun t ht => by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      let s : ℝ := Real.sqrt (1 - t ^ 2)
      have hs2 : t ^ 2 + s ^ 2 = 1 ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; ring
      let p₁ : E n := 0 + t • e + s • e'
      let p₂ : E n := 0 + t • e + (-s) • e'
      have hp₁ : p₁ ∈ K := ⟨t, s, hs2, rfl⟩
      have hp₂ : p₂ ∈ K := ⟨t, -s, by rw [neg_sq]; exact hs2, rfl⟩
      have hsum : p₁ + p₂ = t • e + t • e := by
        dsimp [p₁, p₂]; rw [neg_smul]; abel
      have hnorm2 : 2 * ‖h (t • e)‖ ≤ 2 * M := by
        have h1 : ‖h (t • e) + h (t • e)‖ = 2 * ‖h (t • e)‖ := by
          rw [← two_smul ℝ, norm_smul, Real.norm_of_nonneg (by norm_num)]
        rw [← h1, ← hh_add, ← hsum, hh_add]
        have hle := le_trans (norm_add_le (h p₁) (h p₂)) (add_le_add (hbdd_K p₁ hp₁) (hbdd_K p₂ hp₂))
        linarith
      have hnorm : ‖h (t • e)‖ ≤ M := by linarith
      rw [hφ t, norm_smul, Real.norm_eq_abs] at hnorm
      exact (le_div_iff₀ (norm_pos_iff.mpr hhe0)).mpr hnorm
    intro t
    rw [hφ t, additive_bounded_eq_id hφ_add hφ_one hφ_bdd t]
  have hh_smul : ∀ (t : ℝ) (x : E n), h (t • x) = t • h x := fun t x => by
    by_cases hx : x = 0
    · simp [hx, hh0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let e : E n := (1 / ‖x‖) • x
      have he : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hnx.ne']
      have hx_eq : x = ‖x‖ • e := by
        dsimp [e]; rw [smul_smul, mul_one_div_cancel hnx.ne', one_smul]
      conv_lhs => rw [hx_eq, smul_smul]
      rw [hh_smul_unit e he (t * ‖x‖), mul_smul]
      conv_rhs => rw [hx_eq, hh_smul_unit e he ‖x‖]
  have hh_neg : ∀ x, h (-x) = -h x := fun x => by
    rw [← neg_one_smul ℝ x, hh_smul, neg_one_smul]
  have horth_norm : ∀ (u v : E n), ‖u‖ = 1 → ‖v‖ = 1 → inner ℝ u v = 0 →
      ‖h u‖ = ‖h v‖ ∧ inner ℝ (h u) (h v) = 0 := fun u v hu hv huv => by
    let K : Set (E n) := {y | ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ^ 2 ∧ y = 0 + a • u + b • v}
    have hK : IsEuclidCircle K := ⟨0, u, v, 1, one_pos, hu, hv, huv, rfl⟩
    rcases hcircles K hK with ⟨c₀, R, hR⟩
    have hconst : ∀ p ∈ K, ‖h p‖ ^ 2 = R - ‖b - c₀‖ ^ 2 := fun p hp => by
      have hmp : -p ∈ K := by
        rcases hp with ⟨a, d, had, rfl⟩
        refine ⟨-a, -d, by linarith [neg_sq a, neg_sq d], ?_⟩
        simp [neg_smul]; abel
      have h1 : ‖(b - c₀) + h p‖ ^ 2 = R := by
        have : (b - c₀) + h p = g p - c₀ := by dsimp [h]; abel
        rw [this]; exact hR (g p) ⟨p, hp, rfl⟩
      have h2 : ‖(b - c₀) - h p‖ ^ 2 = R := by
        have : (b - c₀) - h p = g (-p) - c₀ := by
          have hnp := hh_neg p; dsimp [h] at hnp ⊢
          calc (b - c₀) - (g p - b) = (b - c₀) + (-(g p - b)) := by abel
            _ = (b - c₀) + (g (-p) - b) := by rw [← hnp]
            _ = g (-p) - c₀ := by abel
        rw [this]; exact hR (g (-p)) ⟨-p, hmp, rfl⟩
      rw [norm_add_sq_real] at h1
      rw [norm_sub_sq_real] at h2
      linarith
    have huK : u ∈ K := ⟨1, 0, by ring, by simp⟩
    have hvK : v ∈ K := ⟨0, 1, by ring, by simp⟩
    have hsq_eq : ‖h u‖ ^ 2 = ‖h v‖ ^ 2 := by rw [hconst u huK, hconst v hvK]
    have hnorm_eq : ‖h u‖ = ‖h v‖ := by nlinarith [norm_nonneg (h u), norm_nonneg (h v)]
    let s : ℝ := 1 / Real.sqrt 2
    have hs2 : s ^ 2 + s ^ 2 = 1 ^ 2 := by
      dsimp [s]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have huvK : s • u + s • v ∈ K := ⟨s, s, hs2, by simp⟩
    have hsum_sq : ‖h (s • u + s • v)‖ ^ 2 = ‖h u‖ ^ 2 := by
      rw [hconst _ huvK, hconst u huK]
    rw [hh_add, hh_smul, hh_smul, ← smul_add, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, norm_add_sq_real, ← hsq_eq] at hsum_sq
    have hs2_val : s ^ 2 = 1 / 2 := by
      dsimp [s]
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hs2_val] at hsum_sq
    exact ⟨hnorm_eq, by linarith⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let e : Fin n → E n := fun i => EuclideanSpace.single i 1
  have he_norm : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have he_orth : ∀ i j, i ≠ j → inner ℝ (e i) (e j) = 0 := fun i j hij => by
    simp [e, EuclideanSpace.inner_single_left, hij]
  let a : ℝ := ‖h (e i0)‖
  have ha_pos : 0 < a := by
    apply norm_pos_iff.mpr
    intro h0
    have he0 : e i0 = 0 := hh_bij.1 (h0.trans hh0.symm)
    have := he_norm i0
    rw [he0, norm_zero] at this
    norm_num at this
  have hhe_norm : ∀ i, ‖h (e i)‖ = a := fun i => by
    by_cases hi : i = i0
    · rw [hi]
    · exact (horth_norm (e i) (e i0) (he_norm i) (he_norm i0) (he_orth i i0 hi)).1
  have hhe_orth : ∀ i j, i ≠ j → inner ℝ (h (e i)) (h (e j)) = 0 := fun i j hij =>
    (horth_norm (e i) (e j) (he_norm i) (he_norm j) (he_orth i j hij)).2
  let hLin : E n →ₗ[ℝ] E n :=
    { toFun := h
      map_add' := hh_add
      map_smul' := hh_smul }
  have hh_norm : ∀ x : E n, ‖h x‖ = a * ‖x‖ := fun x => by
    have hx_sum : x = ∑ i : Fin n, x i • e i := by
      ext j
      simp [e, Pi.single_apply]
    have hhx : h x = ∑ i : Fin n, x i • h (e i) := by
      conv_lhs => rw [hx_sum]
      change hLin (∑ i : Fin n, x i • e i) = ∑ i : Fin n, x i • hLin (e i)
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact hLin.map_smul (x i) (e i)
    have hsq : ‖h x‖ ^ 2 = (a * ‖x‖) ^ 2 := by
      rw [hhx, ← real_inner_self_eq_norm_sq, sum_inner]
      have hterm : ∀ i : Fin n, inner ℝ (x i • h (e i)) (∑ j : Fin n, x j • h (e j)) =
          a ^ 2 * (x i) ^ 2 := fun i => by
        rw [inner_sum]
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
            hhe_norm i]
          ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right, conj_trivial, hhe_orth i j hji.symm]
          ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [hterm, ← Finset.mul_sum]
      rw [mul_pow]
      congr 1
      rw [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg (h x), mul_nonneg ha_pos.le (norm_nonneg x)]
  let Ulin : E n →ₗ[ℝ] E n := a⁻¹ • hLin
  have hU_norm : ∀ x, ‖Ulin x‖ = ‖x‖ := fun x => by
    change ‖a⁻¹ • h x‖ = ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), hh_norm]
    field_simp [ha_pos.ne']
  have hU_bij : Function.Bijective Ulin := by
    constructor
    · intro x y hxy
      have h1 : h x = h y := by
        have := congr_arg (fun z : E n => a • z) hxy
        change a • (a⁻¹ • h x) = a • (a⁻¹ • h y) at this
        rwa [smul_smul, smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul, one_smul] at this
      exact hh_bij.1 h1
    · intro y
      rcases hh_bij.2 (a • y) with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change a⁻¹ • h x = y
      rw [hx, smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
  let U : E n ≃ₗᵢ[ℝ] E n :=
    { toLinearEquiv := LinearEquiv.ofBijective Ulin hU_bij
      norm_map' := hU_norm }
  refine ⟨a, U, b, ha_pos, fun y => ?_⟩
  have hUy : a • U y = h y := by
    change a • (a⁻¹ • h y) = h y
    rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
  rw [hUy]
  dsimp [h]
  abel

/-! ### Part 4: Lifting Euclidean similarities to the Mobius group of Sph n -/

private def liftLinIso {n : ℕ} (U : E n ≃ₗᵢ[ℝ] E n) : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  { toLinearEquiv :=
      { toFun := fun x => joinVec (U (projHead x)) (projLast x)
        invFun := fun x => joinVec (U.symm (projHead x)) (projLast x)
        left_inv := fun x => by
          simp only [projHead_joinVec, projLast_joinVec, U.symm_apply_apply, joinVec_proj]
        right_inv := fun x => by
          simp only [projHead_joinVec, projLast_joinVec, U.apply_symm_apply, joinVec_proj]
        map_add' := fun x y => by
          change joinVec (U (projHead x + projHead y)) (projLast x + projLast y) = _
          rw [map_add, joinVec_add]
        map_smul' := fun r x => by
          change joinVec (U (r • projHead x)) (r * projLast x) = _
          rw [map_smul, joinVec_smul, RingHom.id_apply] }
    norm_map' := fun x => by
      change ‖joinVec (U (projHead x)) (projLast x)‖ = ‖x‖
      have hsq : ‖joinVec (U (projHead x)) (projLast x)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_joinVec, U.norm_map, ← norm_sq_eq_head_add_last]
      nlinarith [norm_nonneg (joinVec (U (projHead x)) (projLast x)), norm_nonneg x] }

private lemma exists_mobius_linIso {n : ℕ} (U : E n ≃ₗᵢ[ℝ] E n) :
    ∃ φ : Sph n → Sph n, IsMobius n φ ∧ φ (northPole n) = northPole n ∧
      ∀ y : E n, φ (invStereoSph y) = invStereoSph (U y) := by
  refine ⟨restrictLinIso (liftLinIso U), isMobius_restrictLinIso _, ?_, ?_⟩
  · apply Subtype.ext
    change joinVec (U (projHead (northPoleVec n))) (projLast (northPoleVec n)) = northPoleVec n
    simp [northPoleVec]
  · intro y
    apply Subtype.ext
    change joinVec (U (projHead (invStereo y))) (projLast (invStereo y)) = invStereo (U y)
    simp only [invStereo, projHead_joinVec, projLast_joinVec, map_smul, U.norm_map]

private def refEq {n : ℕ} : E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  { toLinearEquiv :=
      { toFun := fun x => joinVec (projHead x) (-projLast x)
        invFun := fun x => joinVec (projHead x) (-projLast x)
        left_inv := fun x => by simp [joinVec_proj]
        right_inv := fun x => by simp [joinVec_proj]
        map_add' := fun x y => by
          change joinVec (projHead x + projHead y) (-(projLast x + projLast y)) = _
          rw [neg_add, joinVec_add]
        map_smul' := fun r x => by
          change joinVec (r • projHead x) (-(r * projLast x)) = _
          rw [show -(r * projLast x) = r * (-projLast x) by ring, joinVec_smul, RingHom.id_apply] }
    norm_map' := fun x => by
      change ‖joinVec (projHead x) (-projLast x)‖ = ‖x‖
      have hsq : ‖joinVec (projHead x) (-projLast x)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_joinVec, neg_sq, ← norm_sq_eq_head_add_last]
      nlinarith [norm_nonneg (joinVec (projHead x) (-projLast x)), norm_nonneg x] }

private lemma exists_mobius_dilation {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ φ : Sph n → Sph n, IsMobius n φ ∧ φ (northPole n) = northPole n ∧
      ∀ y : E n, φ (invStereoSph y) = invStereoSph (a • y) := by
  by_cases ha1 : a = 1
  · subst ha1
    exact ⟨id, isMobius_id n, rfl, fun y => by simp⟩
  have ham : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  let t : ℝ := (a + 1) / (a - 1)
  have ht2 : t ^ 2 - 1 = 4 * a / (a - 1) ^ 2 := by
    dsimp [t]; field_simp [ham]; ring
  have ht2_gt : 1 < t ^ 2 := by
    have hpos : 0 < 4 * a / (a - 1) ^ 2 := by positivity
    linarith
  let c : E (n + 1) := joinVec 0 t
  have hc_norm_sq : ‖c‖ ^ 2 = t ^ 2 := by
    simp [c, norm_sq_joinVec]
  have hc : 1 < ‖c‖ := by
    nlinarith [norm_nonneg c]
  have ht_add : t + 1 = 2 * a / (a - 1) := by dsimp [t]; field_simp [ham]; ring
  have ht_sub : t - 1 = 2 / (a - 1) := by dsimp [t]; field_simp [ham]; ring
  have ht_add_ne : t + 1 ≠ 0 := by rw [ht_add]; exact div_ne_zero (by positivity) ham
  refine ⟨sphInversion c hc ∘ restrictLinIso refEq,
    isMobius_comp (isMobius_sphInversion c hc) (isMobius_restrictLinIso refEq), ?_, ?_⟩
  · apply Subtype.ext
    change c + ((‖c‖ ^ 2 - 1) / ‖refEq (northPoleVec n) - c‖ ^ 2) •
      (refEq (northPoleVec n) - c) = northPoleVec n
    have href : refEq (northPoleVec n) = joinVec 0 (-1) := by
      change joinVec (projHead (northPoleVec n)) (-projLast (northPoleVec n)) = _
      simp [northPoleVec]
    rw [href]
    have hsub : joinVec (0 : E n) (-1) - c = joinVec 0 (-1 - t) := by
      simp [c, joinVec_sub]
    have hnsq : ‖joinVec (0 : E n) (-1) - c‖ ^ 2 = (t + 1) ^ 2 := by
      rw [hsub, norm_sq_joinVec, norm_zero]; ring
    rw [hnsq, hsub, hc_norm_sq, joinVec_smul, smul_zero, show c = joinVec 0 t from rfl,
      joinVec_add, zero_add]
    congr 1
    field_simp [ht_add_ne]
    ring
  · intro y
    apply Subtype.ext
    change c + ((‖c‖ ^ 2 - 1) / ‖refEq (invStereo y) - c‖ ^ 2) •
      (refEq (invStereo y) - c) = invStereo (a • y)
    let x : E (n + 1) := refEq (invStereo y)
    have hx_eq : x = joinVec ((2 / (‖y‖ ^ 2 + 1)) • y) ((1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1)) := by
      change joinVec (projHead (invStereo y)) (-projLast (invStereo y)) = _
      simp only [invStereo, projHead_joinVec, projLast_joinVec]
      congr 1; ring
    have hd : 0 < ‖y‖ ^ 2 + 1 := by positivity
    have hda : 0 < a ^ 2 * ‖y‖ ^ 2 + 1 := by positivity
    have hxc_sub : x - c = joinVec ((2 / (‖y‖ ^ 2 + 1)) • y)
        ((1 - ‖y‖ ^ 2) / (‖y‖ ^ 2 + 1) - t) := by
      rw [hx_eq, show c = joinVec 0 t from rfl, joinVec_sub, sub_zero]
    have hx_norm_sq : ‖x‖ ^ 2 = 1 := by
      have : ‖x‖ = 1 := (refEq.norm_map _).trans (norm_eq_one_of_mem_sph (invStereo_mem_sph y))
      rw [this, one_pow]
    have hxc_norm_sq : ‖x - c‖ ^ 2 =
        ((t + 1) ^ 2 * ‖y‖ ^ 2 + (t - 1) ^ 2) / (‖y‖ ^ 2 + 1) := by
      rw [norm_sub_sq_real, hx_norm_sq, hc_norm_sq, hx_eq, show c = joinVec 0 t from rfl,
        inner_joinVec, inner_zero_right, zero_add]
      field_simp [hd.ne']
      ring
    have hD_eq : (t + 1) ^ 2 * ‖y‖ ^ 2 + (t - 1) ^ 2 =
        (4 / (a - 1) ^ 2) * (a ^ 2 * ‖y‖ ^ 2 + 1) := by
      rw [ht_add, ht_sub]
      field_simp [ham]
      ring
    have hD_pos : 0 < (t + 1) ^ 2 * ‖y‖ ^ 2 + (t - 1) ^ 2 := by
      rw [hD_eq]; positivity
    have hcoef : (‖c‖ ^ 2 - 1) / ‖x - c‖ ^ 2 =
        a * (‖y‖ ^ 2 + 1) / (a ^ 2 * ‖y‖ ^ 2 + 1) := by
      rw [hc_norm_sq, ht2, hxc_norm_sq, hD_eq]
      field_simp [ham, hd.ne', hda.ne']
    rw [hcoef, hxc_sub, joinVec_smul, show c = joinVec 0 t from rfl, joinVec_add, zero_add]
    have hnorm_ay : ‖a • y‖ ^ 2 = a ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg ha.le, mul_pow]
    simp only [invStereo, hnorm_ay, smul_smul]
    congr 1
    · congr 1
      field_simp [hd.ne', hda.ne']
    · dsimp [t]
      field_simp [ham, hd.ne', hda.ne']
      ring

private lemma exists_mobius_translation {n : ℕ} (b : E n) :
    ∃ φ : Sph n → Sph n, IsMobius n φ ∧ φ (northPole n) = northPole n ∧
      ∀ y : E n, φ (invStereoSph y) = invStereoSph (y + b) := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨id, isMobius_id n, rfl, fun y => by simp⟩
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  let d : ℝ := ‖b‖ / 2
  have hd_pos : 0 < d := by positivity
  let v : E n := (1 / ‖b‖) • b
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hb_pos.ne']
  have hv_ne : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv_norm; norm_num at hv_norm
  have hb_eq : b = (2 * d) • v := by
    dsimp [d, v]
    rw [smul_smul]
    have hc : 2 * (‖b‖ / 2) * (1 / ‖b‖) = 1 := by field_simp [hb_pos.ne']
    rw [hc, one_smul]
  let R₀ : E n ≃ₗᵢ[ℝ] E n := householderReflection v hv_ne
  have hR₀ : ∀ y : E n, R₀ y = y - (2 * inner ℝ v y) • v := fun y => by
    change y - ((2 * inner ℝ v y) / ‖v‖ ^ 2) • v = _
    rw [hv_norm, one_pow, div_one]
  let c : E (n + 1) := joinVec ((1 / d) • v) 1
  have hc_norm_sq : ‖c‖ ^ 2 = 1 / d ^ 2 + 1 := by
    rw [norm_sq_joinVec, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hv_norm]
    ring
  have hc : 1 < ‖c‖ := by
    have hpos : 0 < 1 / d ^ 2 := by positivity
    nlinarith [norm_nonneg c]
  refine ⟨sphInversion c hc ∘ restrictLinIso (liftLinIso R₀),
    isMobius_comp (isMobius_sphInversion c hc) (isMobius_restrictLinIso (liftLinIso R₀)), ?_, ?_⟩
  · apply Subtype.ext
    have hN1 : (restrictLinIso (liftLinIso R₀) (northPole n)).1 = northPoleVec n := by
      change joinVec (R₀ (projHead (northPoleVec n))) (projLast (northPoleVec n)) = northPoleVec n
      simp [northPoleVec]
    change c + ((‖c‖ ^ 2 - 1) / ‖(restrictLinIso (liftLinIso R₀) (northPole n)).1 - c‖ ^ 2) •
      ((restrictLinIso (liftLinIso R₀) (northPole n)).1 - c) = northPoleVec n
    rw [hN1]
    have hsub : northPoleVec n - c = joinVec (-(1 / d) • v) 0 := by
      rw [northPoleVec, show c = joinVec ((1 / d) • v) 1 from rfl, joinVec_sub, zero_sub,
        sub_self, neg_smul]
    have hnsq : ‖northPoleVec n - c‖ ^ 2 = 1 / d ^ 2 := by
      rw [hsub, norm_sq_joinVec, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (by positivity), mul_pow, hv_norm]
      ring
    have hcoef : (‖c‖ ^ 2 - 1) / ‖northPoleVec n - c‖ ^ 2 = 1 := by
      rw [hc_norm_sq, hnsq]
      have hne : (1 / d ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hcoef, one_smul, add_sub_cancel]
  · intro y
    apply Subtype.ext
    have h1 : (restrictLinIso (liftLinIso R₀) (invStereoSph y)).1 = invStereo (R₀ y) := by
      change joinVec (R₀ (projHead (invStereo y))) (projLast (invStereo y)) = invStereo (R₀ y)
      simp only [invStereo, projHead_joinVec, projLast_joinVec, map_smul, R₀.norm_map]
    change c + ((‖c‖ ^ 2 - 1) / ‖(restrictLinIso (liftLinIso R₀) (invStereoSph y)).1 - c‖ ^ 2) •
      ((restrictLinIso (liftLinIso R₀) (invStereoSph y)).1 - c) = invStereo (y + b)
    rw [h1]
    let z : E n := R₀ y
    have hz_norm : ‖z‖ ^ 2 = ‖y‖ ^ 2 := by
      have : ‖z‖ = ‖y‖ := R₀.norm_map y
      rw [this]
    have hz_inner : inner ℝ v z = -inner ℝ v y := by
      dsimp [z]; rw [hR₀, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]
      ring
    have hyb_norm : ‖y + b‖ ^ 2 = ‖y‖ ^ 2 + 4 * d * inner ℝ v y + 4 * d ^ 2 := by
      rw [hb_eq, norm_add_sq_real, inner_smul_right, real_inner_comm v y,
        norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hv_norm]
      ring
    have hdz : 0 < ‖z‖ ^ 2 + 1 := by positivity
    have hdyb : 0 < ‖y + b‖ ^ 2 + 1 := by positivity
    have hzc_norm_sq : ‖invStereo z - c‖ ^ 2 =
        (‖y + b‖ ^ 2 + 1) / (d ^ 2 * (‖z‖ ^ 2 + 1)) := by
      have hinv_norm : ‖invStereo z‖ ^ 2 = 1 := by
        rw [norm_eq_one_of_mem_sph (invStereo_mem_sph z), one_pow]
      rw [norm_sub_sq_real, hinv_norm, hc_norm_sq, invStereo,
        show c = joinVec ((1 / d) • v) 1 from rfl, inner_joinVec, inner_smul_left,
        inner_smul_right, conj_trivial, real_inner_comm v z, hz_inner]
      rw [hyb_norm, ← hz_norm]
      field_simp [hd_pos.ne', hdz.ne']
      ring
    have hcoef : (‖c‖ ^ 2 - 1) / ‖invStereo z - c‖ ^ 2 =
        (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) := by
      rw [hc_norm_sq, hzc_norm_sq]
      field_simp [hd_pos.ne', hdz.ne', hdyb.ne']
      ring
    rw [hcoef]
    have hzc_sub : invStereo z - c =
        joinVec ((2 / (‖z‖ ^ 2 + 1)) • z - (1 / d) • v) (-2 / (‖z‖ ^ 2 + 1)) := by
      rw [invStereo, show c = joinVec ((1 / d) • v) 1 from rfl, joinVec_sub]
      congr 1
      field_simp [hdz.ne']
      ring
    rw [hzc_sub, joinVec_smul, show c = joinVec ((1 / d) • v) 1 from rfl, joinVec_add, invStereo]
    congr 1
    · have hc1 : (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (2 / (‖z‖ ^ 2 + 1)) =
          2 / (‖y + b‖ ^ 2 + 1) := by field_simp [hdz.ne', hdyb.ne']
      have hc2 : (1 / d) - (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (1 / d) -
          2 / (‖y + b‖ ^ 2 + 1) * (2 * inner ℝ v y) =
          2 / (‖y + b‖ ^ 2 + 1) * (2 * d) := by
        field_simp [hd_pos.ne', hdyb.ne']
        rw [hyb_norm, hz_norm]
        ring
      have h4 : (2 / (‖y + b‖ ^ 2 + 1) * (2 * d)) • v = (2 / (‖y + b‖ ^ 2 + 1)) • b := by
        rw [mul_smul, ← hb_eq]
      calc (1 / d) • v + ((‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1)) •
              ((2 / (‖z‖ ^ 2 + 1)) • z - (1 / d) • v)
          = ((‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (2 / (‖z‖ ^ 2 + 1))) • z +
              ((1 / d) - (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (1 / d)) • v := by module
        _ = (2 / (‖y + b‖ ^ 2 + 1)) • (y - (2 * inner ℝ v y) • v) +
              ((1 / d) - (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (1 / d)) • v := by
            rw [hc1, show z = y - (2 * inner ℝ v y) • v from hR₀ y]
        _ = (2 / (‖y + b‖ ^ 2 + 1)) • y +
              ((1 / d) - (‖z‖ ^ 2 + 1) / (‖y + b‖ ^ 2 + 1) * (1 / d) -
                2 / (‖y + b‖ ^ 2 + 1) * (2 * inner ℝ v y)) • v := by module
        _ = (2 / (‖y + b‖ ^ 2 + 1)) • y + (2 / (‖y + b‖ ^ 2 + 1) * (2 * d)) • v := by rw [hc2]
        _ = (2 / (‖y + b‖ ^ 2 + 1)) • y + (2 / (‖y + b‖ ^ 2 + 1)) • b := by rw [h4]
        _ = (2 / (‖y + b‖ ^ 2 + 1)) • (y + b) := (smul_add _ _ _).symm
    · field_simp [hdz.ne', hdyb.ne']
      ring

/-! ### Part 5: Main Theorem (Jeffers' Theorem / H2) -/

theorem main : OMA.R_mo_117659_R1.H2 := by
  intro n hn f hbij honto
  have hfn_norm : ‖(f (northPole n)).1‖ = 1 := norm_eq_one_of_mem_sph (f (northPole n)).2
  have hN_norm : ‖northPoleVec n‖ = 1 := norm_eq_one_of_mem_sph (northPoleVec_mem_sph n)
  rcases exists_linIso_map_unit hfn_norm hN_norm with ⟨A, hA⟩
  let f₁ : Sph n → Sph n := restrictLinIso A ∘ f
  have hf₁_N : f₁ (northPole n) = northPole n := by
    apply Subtype.ext
    exact hA
  have hA_bij : Function.Bijective (restrictLinIso A) := by
    refine ⟨fun x y hxy => Subtype.ext (A.injective (congr_arg Subtype.val hxy)), fun y => ?_⟩
    refine ⟨⟨A.symm y.1, mem_sph_of_norm_eq_one
      ((A.symm.norm_map y.1).trans (norm_eq_one_of_mem_sph y.2))⟩, ?_⟩
    apply Subtype.ext
    exact A.apply_symm_apply y.1
  have hf₁_bij : Function.Bijective f₁ := hA_bij.comp hbij
  have hf₁_onto : ∀ C : Set (E (n + 1)), IsRoundSphere n 2 C →
      IsRoundSphere n 2 {y : E (n + 1) | ∃ x : Sph n, x.1 ∈ C ∧ (f₁ x).1 = y} := by
    intro C hC
    have h1 := isRoundSphere_linearIsometry_image A (honto C hC)
    have hset : A '' {y : E (n + 1) | ∃ x : Sph n, x.1 ∈ C ∧ (f x).1 = y} =
        {y : E (n + 1) | ∃ x : Sph n, x.1 ∈ C ∧ (f₁ x).1 = y} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨x, hxC, rfl⟩, rfl⟩
        exact ⟨x, hxC, rfl⟩
      · rintro ⟨x, hxC, rfl⟩
        exact ⟨(f x).1, ⟨x, hxC, rfl⟩, rfl⟩
    rwa [← hset]
  let g : E n → E n := fun y => stereo (f₁ (invStereoSph y)).1
  have hf₁_invStereo : ∀ y : E n, f₁ (invStereoSph y) = invStereoSph (g y) := fun y => by
    apply Subtype.ext
    have hne : (f₁ (invStereoSph y)).1 ≠ northPoleVec n := by
      intro heq
      have hsub : f₁ (invStereoSph y) = f₁ (northPole n) := by
        rw [hf₁_N]; exact Subtype.ext heq
      exact invStereoSph_ne_northPole y (hf₁_bij.1 hsub)
    exact (invStereo_stereo (f₁ (invStereoSph y)).2 hne).symm
  have hg_bij : Function.Bijective g := by
    constructor
    · intro y₁ y₂ hy
      have h1 : f₁ (invStereoSph y₁) = f₁ (invStereoSph y₂) := by
        rw [hf₁_invStereo y₁, hf₁_invStereo y₂, hy]
      have h2 := congr_arg (fun z : Sph n => stereo z.1) (hf₁_bij.1 h1)
      simpa [invStereoSph, stereo_invStereo] using h2
    · intro y
      rcases hf₁_bij.2 (invStereoSph y) with ⟨x, hx⟩
      have hxN : x ≠ northPole n := by
        intro h0
        rw [h0, hf₁_N] at hx
        exact invStereoSph_ne_northPole y hx.symm
      refine ⟨stereo x.1, ?_⟩
      have hx_eq : invStereoSph (stereo x.1) = x := by
        apply Subtype.ext
        exact invStereo_stereo x.2 (fun h => hxN (Subtype.ext h))
      dsimp [g]
      rw [hx_eq, hx]
      exact stereo_invStereo y
  have hg_lines : ∀ L : Set (E n), IsAffineLine L → IsAffineLine (g '' L) := by
    intro L hL
    let C : Set (E (n + 1)) := invStereo '' L ∪ {northPoleVec n}
    have hC : IsRoundSphere n 2 C := isRoundSphere_of_isAffineLine hL
    let C' : Set (E (n + 1)) := {y : E (n + 1) | ∃ x : Sph n, x.1 ∈ C ∧ (f₁ x).1 = y}
    have hC' : IsRoundSphere n 2 C' := hf₁_onto C hC
    have hNC' : northPoleVec n ∈ C' :=
      ⟨northPole n, Or.inr rfl, congr_arg Subtype.val hf₁_N⟩
    have hL' : IsAffineLine {y : E n | invStereo y ∈ C'} :=
      isAffineLine_of_isRoundSphere_mem_northPole hC' hNC'
    have hset : g '' L = {y : E n | invStereo y ∈ C'} := by
      ext y
      constructor
      · rintro ⟨z, hzL, rfl⟩
        refine ⟨invStereoSph z, Or.inl ⟨z, hzL, rfl⟩, ?_⟩
        exact congr_arg Subtype.val (hf₁_invStereo z)
      · rintro ⟨x, hxC, hfx⟩
        rcases hxC with ⟨z, hzL, hxz⟩ | hxN
        · have hx_eq : x = invStereoSph z := Subtype.ext hxz.symm
          rw [hx_eq, hf₁_invStereo z] at hfx
          have hgy : g z = y := by
            have := congr_arg stereo hfx
            simpa [invStereoSph, stereo_invStereo] using this
          exact ⟨z, hzL, hgy⟩
        · exfalso
          have hx_eq : x = northPole n := Subtype.ext hxN
          rw [hx_eq, hf₁_N] at hfx
          exact invStereo_ne_northPole y hfx.symm
    rwa [hset]
  have hg_circles : ∀ K : Set (E n), IsEuclidCircle K →
      ∃ (c₀ : E n) (R : ℝ), ∀ y ∈ g '' K, ‖y - c₀‖ ^ 2 = R := by
    intro K hK
    let C : Set (E (n + 1)) := invStereo '' K
    have hC : IsRoundSphere n 2 C := isRoundSphere_of_isEuclidCircle hK
    let C' : Set (E (n + 1)) := {y : E (n + 1) | ∃ x : Sph n, x.1 ∈ C ∧ (f₁ x).1 = y}
    have hC' : IsRoundSphere n 2 C' := hf₁_onto C hC
    have hNC' : northPoleVec n ∉ C' := by
      rintro ⟨x, ⟨z, _, hxz⟩, hfx⟩
      have hx_eq : x = northPole n := hf₁_bij.1 ((Subtype.ext hfx).trans hf₁_N.symm)
      rw [hx_eq] at hxz
      exact invStereo_ne_northPole z hxz
    rcases exists_sphere_eq_of_isRoundSphere_not_mem_northPole hC' hNC' with ⟨c₀, R, hR⟩
    refine ⟨c₀, R, ?_⟩
    rintro y ⟨z, hzK, rfl⟩
    apply hR
    refine ⟨invStereoSph z, ⟨z, hzK, rfl⟩, ?_⟩
    exact congr_arg Subtype.val (hf₁_invStereo z)
  rcases exists_similarity_of_bijective_lines_circles hn hg_bij hg_lines hg_circles with
    ⟨a, U, b, ha, hg_eq⟩
  rcases exists_mobius_linIso U with ⟨φU, hφU_mob, hφU_N, hφU_st⟩
  rcases exists_mobius_dilation ha with ⟨φa, hφa_mob, hφa_N, hφa_st⟩
  rcases exists_mobius_translation b with ⟨φb, hφb_mob, hφb_N, hφb_st⟩
  have hf₁_eq : f₁ = φb ∘ φa ∘ φU := by
    funext x
    by_cases hxN : x = northPole n
    · subst hxN
      simp only [Function.comp_apply, hf₁_N, hφU_N, hφa_N, hφb_N]
    · let y : E n := stereo x.1
      have hx_eq : x = invStereoSph y := by
        apply Subtype.ext
        exact (invStereo_stereo x.2 (fun h => hxN (Subtype.ext h))).symm
      rw [hx_eq, hf₁_invStereo y, hg_eq y]
      simp only [Function.comp_apply, hφU_st, hφa_st, hφb_st]
  have hf₁_mob : IsMobius n f₁ := by
    rw [hf₁_eq]
    exact isMobius_comp hφb_mob (isMobius_comp hφa_mob hφU_mob)
  have hf_eq : f = restrictLinIso A.symm ∘ f₁ := by
    funext x
    apply Subtype.ext
    change (f x).1 = A.symm (A (f x).1)
    exact (A.symm_apply_apply (f x).1).symm
  rw [hf_eq]
  exact isMobius_comp (isMobius_restrictLinIso A.symm) hf₁_mob

end

end OMA.P_mo_117659_R1_H2

theorem OMA.solution : OMA.R_mo_117659_R1.H2 :=
  OMA.P_mo_117659_R1_H2.main
