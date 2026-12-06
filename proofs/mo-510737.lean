import OMAStatements.S_mo_510737

open OMA.S_mo_510737

private lemma transform_eq {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (r : ZMod n) :
    transform u r = ∑ j : ZMod n, ZMod.stdAddChar (j * r) * u j := by
  simp only [transform, ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul]

private lemma twisted_transform {n : ℕ} [NeZero n]
    (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    transform (twisted c X Y a) l =
      ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l := by
  simp only [transform_eq, twisted]
  trans ∑ b, ∑ i, ∑ j,
      ZMod.stdAddChar (b * l) * (ZMod.stdAddChar (j * (c * a)) * X i j * Y (a - i) (b - j))
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (-j)) _ _ fun b => ?_
  simp only [Equiv.coe_addRight, sub_eq_add_neg]
  have hchar : ZMod.stdAddChar (b * l) * ZMod.stdAddChar (j * (c * a)) =
      ZMod.stdAddChar (j * (c * a + l)) * ZMod.stdAddChar ((b + -j) * l) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc ZMod.stdAddChar (b * l) * (ZMod.stdAddChar (j * (c * a)) * X i j * Y (a + -i) (b + -j))
      = (ZMod.stdAddChar (b * l) * ZMod.stdAddChar (j * (c * a))) * (X i j * Y (a + -i) (b + -j)) := by
        ring
    _ = (ZMod.stdAddChar (j * (c * a + l)) * ZMod.stdAddChar ((b + -j) * l)) *
          (X i j * Y (a + -i) (b + -j)) := by rw [hchar]
    _ = ZMod.stdAddChar (j * (c * a + l)) * X i j *
          (ZMod.stdAddChar ((b + -j) * l) * Y (a + -i) (b + -j)) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω hω
    have h1 : ZMod.stdAddChar (1 : ZMod n) = Complex.exp (2 * Real.pi * Complex.I / n) := by
      have hcoe := ZMod.stdAddChar_coe (N := n) (1 : ℤ)
      simpa using hcoe
    have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod n)) n := by
      rw [h1]
      exact Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hω
    refine ⟨(k : ZMod n), fun a j => ?_⟩
    have hmul : j * ((k : ZMod n) * a) = (k * (j.val * a.val)) • (1 : ZMod n) := by
      rw [nsmul_eq_mul, mul_one]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    rw [hmul, AddChar.map_nsmul_eq_pow, pow_mul, hk]
  · intro c a l X Y
    exact twisted_transform c a l X Y
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun M a => ZMod.dft.symm (fun k => M (-k) (-k - a)), ?_, ?_⟩
    · intro X
      ext a b
      have h : (fun k : ZMod n => leftTransform X (-k) (-k - a)) = ZMod.dft (X a) := by
        ext k
        simp only [leftTransform, transform, sub_sub_cancel, neg_neg]
      simp only [h, LinearEquiv.symm_apply_apply]
    · intro M
      ext r s
      simp only [leftTransform, transform]
      have h := congrFun (ZMod.dft.apply_symm_apply (fun k => M (-k) (-k - (r - s)))) (-r)
      simp only [neg_neg, sub_sub_cancel] at h
      exact h
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun M a => ZMod.dft.symm (fun k => M (a - k) (-k)), ?_, ?_⟩
    · intro X
      ext a b
      have h : (fun k : ZMod n => rightTransform X (a - k) (-k)) = ZMod.dft (X a) := by
        ext k
        simp only [rightTransform, transform, sub_neg_eq_add, sub_add_cancel, neg_neg]
      simp only [h, LinearEquiv.symm_apply_apply]
    · intro M
      ext r s
      simp only [rightTransform, transform]
      have h := congrFun (ZMod.dft.apply_symm_apply (fun k => M (r - s - k) (-k))) (-s)
      simp only [sub_neg_eq_add, sub_add_cancel, neg_neg] at h
      exact h
  · intro X Y
    ext r s
    simp only [rightTransform, Matrix.mul_apply, leftTransform]
    rw [twisted_transform 1 (r - s) s X Y]
    refine Fintype.sum_equiv (Equiv.subLeft r) _ _ fun i => ?_
    simp only [Equiv.subLeft_apply, one_mul, sub_add_cancel, sub_sub_cancel, sub_right_comm]
