import OMAStatements.S_mo_159415

private lemma lin_indep_zeta4 {L : Type} [Field L] [CharZero L] (i : L) (hi : i ^ 2 = -1)
    (a b : ℚ) (h : (a : L) + (b : L) * i = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hbL : (b : L) ≠ 0 := Rat.cast_ne_zero.mpr hb
    have hi_eq : i = ((-a / b : ℚ) : L) := by
      push_cast
      field_simp [hbL]
      linear_combination h
    have hsq : ((-1 : ℚ) : L) = (((-a / b) ^ 2 : ℚ) : L) := by
      calc ((-1 : ℚ) : L) = -1 := by norm_num
        _ = i ^ 2 := hi.symm
        _ = (((-a / b) ^ 2 : ℚ) : L) := by rw [hi_eq]; push_cast; ring
    have hq : (-1 : ℚ) = (-a / b) ^ 2 := Rat.cast_injective hsq
    have hnonneg : (0 : ℚ) ≤ (-a / b) ^ 2 := sq_nonneg _
    linarith

private lemma lin_indep_zeta4_int {L : Type} [Field L] [CharZero L] (i : L) (hi : i ^ 2 = -1)
    (a b c d : ℤ) (h : (a : L) + (b : L) * i = (c : L) + (d : L) * i) :
    a = c ∧ b = d := by
  have h0 : (((a - c : ℤ) : ℚ) : L) + (((b - d : ℤ) : ℚ) : L) * i = 0 := by
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := lin_indep_zeta4 i hi (a - c : ℤ) (b - d : ℤ) h0
  rw [Int.cast_eq_zero, sub_eq_zero] at h1 h2
  exact ⟨h1, h2⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159415.main) := by
  intro hmain
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  let i : CyclotomicField 4 ℚ := IsCyclotomicExtension.zeta 4 ℚ (CyclotomicField 4 ℚ)
  have hzeta : IsPrimitiveRoot i 4 := IsCyclotomicExtension.zeta_spec 4 ℚ (CyclotomicField 4 ℚ)
  have hi4 : i ^ 4 = 1 := hzeta.pow_eq_one
  have hi2_ne : i ^ 2 ≠ 1 := hzeta.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hi : i ^ 2 = -1 := by
    have hmul : (i ^ 2 - 1) * (i ^ 2 + 1) = 0 := by
      calc (i ^ 2 - 1) * (i ^ 2 + 1) = i ^ 4 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hi4
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact False.elim (hi2_ne (sub_eq_zero.mp h0))
    · exact eq_neg_of_add_eq_zero_left h0
  let R : Subring (CyclotomicField 4 ℚ) :=
    { carrier := {x | ∃ a b : ℤ, x = (a : CyclotomicField 4 ℚ) + 2 * (b : CyclotomicField 4 ℚ) * i}
      mul_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ - 4 * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
        linear_combination (4 * (b₁ : CyclotomicField 4 ℚ) * (b₂ : CyclotomicField 4 ℚ)) * hi
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        simp only [Int.cast_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro x ⟨a, b, rfl⟩
        refine ⟨-a, -b, ?_⟩
        simp only [Int.cast_neg]
        ring }
  let u : R := ⟨2, 2, 0, by norm_num⟩
  let v : R := ⟨2 * i, 0, 1, by simp⟩
  let w : R := u + v
  let I : Ideal R := Ideal.span {u}
  let J : Ideal R := Ideal.span {v}
  let K : Ideal R := Ideal.span {w}
  have hw_lhs : w ∈ (I ⊔ J) ⊓ K := by
    refine ⟨?_, Ideal.subset_span (Set.mem_singleton w)⟩
    exact Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton u)))
      (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton v)))
  have hEq := hmain (CyclotomicField 4 ℚ) R I J K
  rw [hEq] at hw_lhs
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hw_lhs
  have hx_div4 : ∃ kx bx : ℤ, (x : CyclotomicField 4 ℚ) = ((4 * kx : ℤ) : CyclotomicField 4 ℚ) + (bx : CyclotomicField 4 ℚ) * i := by
    rcases Ideal.mem_span_singleton.mp hx.1 with ⟨r, hr⟩
    rcases Ideal.mem_span_singleton.mp hx.2 with ⟨s, hs⟩
    obtain ⟨r₁, r₂, hr_eq⟩ := r.2
    obtain ⟨s₁, s₂, hs_eq⟩ := s.2
    have hx1 : (x : CyclotomicField 4 ℚ) = ((2 * r₁ : ℤ) : CyclotomicField 4 ℚ) + ((4 * r₂ : ℤ) : CyclotomicField 4 ℚ) * i := by
      have hxu : (x : CyclotomicField 4 ℚ) = (u : CyclotomicField 4 ℚ) * (r : CyclotomicField 4 ℚ) :=
        congrArg Subtype.val hr
      rw [hxu, hr_eq]
      change 2 * ((r₁ : CyclotomicField 4 ℚ) + 2 * (r₂ : CyclotomicField 4 ℚ) * i) = _
      simp only [Int.cast_mul, Int.cast_ofNat]
      ring
    have hx2 : (x : CyclotomicField 4 ℚ) =
        ((2 * s₁ - 4 * s₂ : ℤ) : CyclotomicField 4 ℚ) + ((2 * s₁ + 4 * s₂ : ℤ) : CyclotomicField 4 ℚ) * i := by
      have hxw : (x : CyclotomicField 4 ℚ) = (w : CyclotomicField 4 ℚ) * (s : CyclotomicField 4 ℚ) :=
        congrArg Subtype.val hs
      rw [hxw, hs_eq]
      have hw_val : (w : CyclotomicField 4 ℚ) = 2 + 2 * i := rfl
      rw [hw_val]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      linear_combination (4 * (s₂ : CyclotomicField 4 ℚ)) * hi
    obtain ⟨_, him⟩ := lin_indep_zeta4_int i hi _ _ _ _ (hx1.symm.trans hx2)
    have hs1_even : 2 ∣ s₁ := ⟨r₂ - s₂, by omega⟩
    obtain ⟨t, rfl⟩ := hs1_even
    refine ⟨t - s₂, 2 * (2 * t) + 4 * s₂, ?_⟩
    rw [hx2]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have hy_div4 : ∃ ky by_ : ℤ, (y : CyclotomicField 4 ℚ) = ((4 * ky : ℤ) : CyclotomicField 4 ℚ) + (by_ : CyclotomicField 4 ℚ) * i := by
    rcases Ideal.mem_span_singleton.mp hy.1 with ⟨r, hr⟩
    rcases Ideal.mem_span_singleton.mp hy.2 with ⟨s, hs⟩
    obtain ⟨r₁, r₂, hr_eq⟩ := r.2
    obtain ⟨s₁, s₂, hs_eq⟩ := s.2
    have hy1 : (y : CyclotomicField 4 ℚ) =
        ((-4 * r₂ : ℤ) : CyclotomicField 4 ℚ) + ((2 * r₁ : ℤ) : CyclotomicField 4 ℚ) * i := by
      have hyv : (y : CyclotomicField 4 ℚ) = (v : CyclotomicField 4 ℚ) * (r : CyclotomicField 4 ℚ) :=
        congrArg Subtype.val hr
      rw [hyv, hr_eq]
      change (2 * i) * ((r₁ : CyclotomicField 4 ℚ) + 2 * (r₂ : CyclotomicField 4 ℚ) * i) = _
      simp only [Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
      linear_combination (4 * (r₂ : CyclotomicField 4 ℚ)) * hi
    have hy2 : (y : CyclotomicField 4 ℚ) =
        ((2 * s₁ - 4 * s₂ : ℤ) : CyclotomicField 4 ℚ) + ((2 * s₁ + 4 * s₂ : ℤ) : CyclotomicField 4 ℚ) * i := by
      have hyw : (y : CyclotomicField 4 ℚ) = (w : CyclotomicField 4 ℚ) * (s : CyclotomicField 4 ℚ) :=
        congrArg Subtype.val hs
      rw [hyw, hs_eq]
      have hw_val : (w : CyclotomicField 4 ℚ) = 2 + 2 * i := rfl
      rw [hw_val]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      linear_combination (4 * (s₂ : CyclotomicField 4 ℚ)) * hi
    obtain ⟨hre, _⟩ := lin_indep_zeta4_int i hi _ _ _ _ (hy1.symm.trans hy2)
    have hs1_even : 2 ∣ s₁ := ⟨s₂ - r₂, by omega⟩
    obtain ⟨t, rfl⟩ := hs1_even
    refine ⟨t - s₂, 2 * (2 * t) + 4 * s₂, ?_⟩
    rw [hy2]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  obtain ⟨kx, bx, hx_eq⟩ := hx_div4
  obtain ⟨ky, by_, hy_eq⟩ := hy_div4
  have hw_eq : ((2 : ℤ) : CyclotomicField 4 ℚ) + ((2 : ℤ) : CyclotomicField 4 ℚ) * i =
      ((4 * (kx + ky) : ℤ) : CyclotomicField 4 ℚ) + ((bx + by_ : ℤ) : CyclotomicField 4 ℚ) * i := by
    have hxy_val : (x : CyclotomicField 4 ℚ) + (y : CyclotomicField 4 ℚ) = (w : CyclotomicField 4 ℚ) :=
      congrArg Subtype.val hxy
    have hw_val : (w : CyclotomicField 4 ℚ) = ((2 : ℤ) : CyclotomicField 4 ℚ) + ((2 : ℤ) : CyclotomicField 4 ℚ) * i := by
      simp only [Int.cast_ofNat]
      rfl
    rw [← hw_val, ← hxy_val, hx_eq, hy_eq]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  obtain ⟨h2, _⟩ := lin_indep_zeta4_int i hi _ _ _ _ hw_eq
  omega
