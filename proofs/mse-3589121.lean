import OMAStatements.S_mse_3589121

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace MSE3589121

open DihedralGroup

private def modTwo (m : ℕ) : ZMod (2 * m) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)

private lemma modTwo_val (m : ℕ) [NeZero (2 * m)] (i : ZMod (2 * m)) :
    (modTwo m i).val = i.val % 2 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val i]
  rw [map_natCast, ZMod.val_natCast]

private def toClassRep (m : ℕ) (hm : 0 < m) :
    DihedralGroup (2 * m) → Fin (m + 1) ⊕ ZMod 2
  | r i => Sum.inl ⟨min i.val (2 * m - i.val), by omega⟩
  | sr i => Sum.inr (modTwo m i)

private lemma min_neg_eq (m : ℕ) (hm : 0 < m) (i : ZMod (2 * m)) :
    min (-i).val (2 * m - (-i).val) = min i.val (2 * m - i.val) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hi : i = 0
  · subst hi; simp
  · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi ((ZMod.val_eq_zero i).mp h))
    have hlt : i.val < 2 * m := i.val_lt
    have hneg : (-i).val = 2 * m - i.val := by
      rw [ZMod.neg_val]
      simp [hi]
    rw [hneg]
    omega

private lemma modTwo_two_mul (m : ℕ) (j : ZMod (2 * m)) : modTwo m (2 * j) = 0 := by
  rw [map_mul, map_ofNat]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul]

private lemma toClassRep_conj (m : ℕ) (hm : 0 < m) (g x : DihedralGroup (2 * m)) :
    toClassRep m hm (g * x * g⁻¹) = toClassRep m hm x := by
  cases g with
  | r j =>
    cases x with
    | r i =>
      simp [toClassRep]
    | sr i =>
      have hmul : r j * sr i * (r j)⁻¹ = sr (i - 2 * j) := by
        simp [sub_eq_add_neg, two_mul]
        abel_nf
      rw [hmul]
      simp only [toClassRep, map_sub, modTwo_two_mul, sub_zero]
  | sr j =>
    cases x with
    | r i =>
      have hmul : sr j * r i * (sr j)⁻¹ = r (-i) := by
        simp
      rw [hmul]
      simp only [toClassRep, Sum.inl.injEq, Fin.mk.injEq]
      exact min_neg_eq m hm i
    | sr i =>
      have hmul : sr j * sr i * (sr j)⁻¹ = sr (2 * j - i) := by
        simp [sub_eq_add_neg, two_mul]
        abel_nf
      rw [hmul]
      simp only [toClassRep, Sum.inr.injEq, map_sub, modTwo_two_mul, zero_sub]
      exact CharTwo.neg_eq _

private lemma toClassRep_isConj (m : ℕ) (hm : 0 < m) {x y : DihedralGroup (2 * m)}
    (h : IsConj x y) : toClassRep m hm x = toClassRep m hm y := by
  rcases isConj_iff.mp h with ⟨g, rfl⟩
  exact (toClassRep_conj m hm g x).symm

private def fromClassRep (m : ℕ) :
    Fin (m + 1) ⊕ ZMod 2 → ConjClasses (DihedralGroup (2 * m))
  | Sum.inl k => ConjClasses.mk (r (k.val : ZMod (2 * m)))
  | Sum.inr b => ConjClasses.mk (sr (b.val : ZMod (2 * m)))

private def conjClassesEquiv (m : ℕ) (hm : 0 < m) :
    ConjClasses (DihedralGroup (2 * m)) ≃ Fin (m + 1) ⊕ ZMod 2 where
  toFun := Quotient.lift (toClassRep m hm) (fun _ _ h => toClassRep_isConj m hm h)
  invFun := fromClassRep m
  left_inv c := by
    have : NeZero (2 * m) := ⟨by omega⟩
    refine Quotient.inductionOn c fun x => ?_
    change fromClassRep m (toClassRep m hm x) = ConjClasses.mk x
    cases x with
    | r i =>
      simp only [toClassRep, fromClassRep]
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      have hlt : i.val < 2 * m := i.val_lt
      by_cases hle : i.val ≤ m
      · have hmin : min i.val (2 * m - i.val) = i.val := by omega
        rw [hmin, ZMod.natCast_zmod_val]
      · have hmin : min i.val (2 * m - i.val) = 2 * m - i.val := by omega
        rw [hmin]
        have hcast : ((2 * m - i.val : ℕ) : ZMod (2 * m)) = -i := by
          apply eq_neg_of_add_eq_zero_left
          nth_rw 2 [← ZMod.natCast_zmod_val i]
          rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
        rw [hcast, isConj_iff]
        refine ⟨sr 0, ?_⟩
        simp
    | sr i =>
      simp only [toClassRep, fromClassRep]
      rw [ConjClasses.mk_eq_mk_iff_isConj, modTwo_val, isConj_iff]
      refine ⟨r (-((i.val / 2 : ℕ) : ZMod (2 * m))), ?_⟩
      simp only [r_mul_sr, inv_r, neg_neg, sr_mul_r]
      congr 1
      have hdiv : i.val % 2 + 2 * (i.val / 2) = i.val := by omega
      have hcast : ((i.val % 2 : ℕ) : ZMod (2 * m)) +
          2 * ((i.val / 2 : ℕ) : ZMod (2 * m)) = i := by
        norm_cast
        rw [hdiv, ZMod.natCast_zmod_val]
      linear_combination hcast
  right_inv x := by
    have : NeZero (2 * m) := ⟨by omega⟩
    cases x with
    | inl k =>
      change toClassRep m hm (r (k.val : ZMod (2 * m))) = Sum.inl k
      simp only [toClassRep, Sum.inl.injEq]
      ext
      dsimp only
      have hk : k.val < 2 * m := by omega
      have hval : ((k.val : ZMod (2 * m))).val = k.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
      rw [hval]
      omega
    | inr b =>
      change toClassRep m hm (sr (b.val : ZMod (2 * m))) = Sum.inr b
      simp only [toClassRep, Sum.inr.injEq, modTwo]
      rw [map_natCast, ZMod.natCast_zmod_val]

private lemma card_conjClasses_dihedral_even (m : ℕ) (hm : 0 < m) :
    Nat.card (ConjClasses (DihedralGroup (2 * m))) = m + 3 := by
  rw [Nat.card_congr (conjClassesEquiv m hm), Nat.card_sum, Nat.card_fin, Nat.card_zmod]

end MSE3589121

theorem OMA.solution : type_of% @OMA.S_mse_3589121.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact MSE3589121.card_conjClasses_dihedral_even 2 (by omega)
  · exact MSE3589121.card_conjClasses_dihedral_even 4 (by omega)
  · exact MSE3589121.card_conjClasses_dihedral_even 8 (by omega)
  · exact MSE3589121.card_conjClasses_dihedral_even 16 (by omega)
  · exact MSE3589121.card_conjClasses_dihedral_even 32 (by omega)
