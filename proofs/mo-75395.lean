import OMAStatements.S_mo_75395

namespace OMA.X_mo_75395

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Submodule ℤ E} (b : Module.Basis (Fin n) ℤ L)

private abbrev Short (L : Submodule ℤ E) :=
  {x : L // x ≠ 0 ∧ ∀ y : L, y ≠ 0 → ‖(x : E)‖ ≤ ‖(y : E)‖}

private noncomputable def parity (x : L) : Fin n → ZMod 2 := fun i => (b.equivFun x i : ZMod 2)

private theorem exists_half (x y : L) (h : parity b x = parity b y) :
    ∃ z : L, (2 : ℤ) • z = x-y := by
  have hd (i : Fin n) : (2 : ℤ) ∣ b.equivFun x i - b.equivFun y i := by
    have he : (b.equivFun x i : ZMod 2) = (b.equivFun y i : ZMod 2) := congrFun h i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_sub, he, sub_self]
  choose v hv using hd
  refine ⟨b.equivFun.symm v, b.equivFun.injective ?_⟩
  rw [map_smul, b.equivFun.apply_symm_apply, map_sub]
  ext i
  exact (hv i).symm

private theorem norm_double (z : L) : ‖(((2 : ℤ) • z : L) : E)‖ = 2*‖(z : E)‖ := by
  change ‖(2 : ℤ) • (z : E)‖ = _
  rw [norm_zsmul ℝ]
  norm_num

private theorem positive (x : Short L) : 0 < ‖(x.val : E)‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact x.property.1 (Subtype.ext h)

private theorem nonzero_parity (x : Short L) : parity b x.val ≠ 0 := by
  intro h
  have h0 : parity b (0 : L) = 0 := by funext i; simp [parity]
  obtain ⟨z, hz⟩ := exists_half b x.val 0 (h.trans h0.symm)
  rw [sub_zero] at hz
  have hz0 : z ≠ 0 := fun he => x.property.1 (by simpa [he] using hz.symm)
  have hnorm := norm_double z
  rw [hz] at hnorm
  have hle := x.property.2 z hz0
  linarith [positive x]

private theorem sign_of_parity (x y : Short L) (h : parity b x.val = parity b y.val) :
    x.val = y.val ∨ x.val = -y.val := by
  by_contra! hne
  obtain ⟨z, hz⟩ := exists_half b x.val y.val h
  have hw : (2 : ℤ) • (z+y.val) = x.val+y.val := by
    rw [smul_add, hz, two_zsmul]
    abel
  have hz0 : z ≠ 0 := fun he => hne.1 (sub_eq_zero.mp (by simpa [he] using hz.symm))
  have hw0 : z + y.val ≠ 0 := fun he => hne.2 (eq_neg_of_add_eq_zero_left (by simpa [he] using hw.symm))
  have hminus := norm_double z
  have hplus := norm_double (z+y.val)
  rw [hz] at hminus
  rw [hw] at hplus
  change ‖(x.val : E) - (y.val : E)‖ = 2*‖(z : E)‖ at hminus
  change ‖(x.val : E) + (y.val : E)‖ = 2*‖((z+y.val : L) : E)‖ at hplus
  have hp := parallelogram_law_with_norm ℝ (x.val : E) (y.val : E)
  rw [hminus, hplus] at hp
  have hxy := le_antisymm (x.property.2 y.val y.property.1) (y.property.2 x.val x.property.1)
  rw [← hxy] at hp
  have hzle := x.property.2 z hz0
  have hwle := x.property.2 (z+y.val) hw0
  nlinarith [sq_nonneg ‖(x.val : E)‖, mul_nonneg (sub_nonneg.mpr hzle) (norm_nonneg (z : E)),
    mul_nonneg (sub_nonneg.mpr hwle) (norm_nonneg ((z+y.val : L) : E)),
    mul_nonneg (sub_nonneg.mpr hzle) (norm_nonneg (x.val : E)),
    mul_nonneg (sub_nonneg.mpr hwle) (norm_nonneg (x.val : E)),
    sq_pos_of_pos (positive x)]

private theorem count_short (b : Module.Basis (Fin n) ℤ L) : Finite (Short L) ∧ Nat.card (Short L) ≤ 2*(2^n-1) := by
  classical
  let P := {p : Fin n → ZMod 2 // p ≠ 0}
  let p (x : Short L) : P := ⟨parity b x.val, nonzero_parity b x⟩
  let rep (q : P) : Option (Short L) :=
    if h : ∃ x, p x = q then some h.choose else none
  have rep_spec (x : Short L) : ∃ z : Short L, rep (p x) = some z ∧ p z = p x := by
    unfold rep
    have h : ∃ z, p z = p x := ⟨x,rfl⟩
    rw [dif_pos h]
    exact ⟨h.choose, rfl, h.choose_spec⟩
  let f (x : Short L) : Bool × P := (decide (rep (p x) = some x), p x)
  have hf : Function.Injective f := by
    intro x y h
    have he : p x = p y := congrArg Prod.snd h
    have hh : decide (rep (p x) = some x) = decide (rep (p y) = some y) :=
      congrArg Prod.fst h
    obtain ⟨z, hz, hp⟩ := rep_spec x
    rw [← he, hz] at hh
    have hx := sign_of_parity b x z (congrArg Subtype.val hp.symm)
    have hy := sign_of_parity b y z (congrArg Subtype.val (he.symm.trans hp.symm))
    apply Subtype.ext
    rcases hx with hx | hx
    · have hxz : x = z := Subtype.ext hx
      subst x
      exact congrArg Subtype.val (show z = y by simpa using hh)
    · rcases hy with hy | hy
      · have hyz : y = z := Subtype.ext hy
        subst y
        have hzx : z = x := by simpa using hh
        exact congrArg Subtype.val hzx.symm
      · exact hx.trans hy.symm
  refine ⟨Finite.of_injective f hf, ?_⟩
  refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  change 2 * Fintype.card {p : Fin n → ZMod 2 // ¬ p = 0} = _
  rw [Fintype.card_subtype_compl (fun p : Fin n → ZMod 2 => p = 0)]
  simp

end OMA.X_mo_75395

open OMA.X_mo_75395 in
theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  intro n E _ _ L b
  exact count_short b
