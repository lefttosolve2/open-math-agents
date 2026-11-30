import OMAStatements.S_mo_156682

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise commutatorElement

namespace OMA.S_mo_156682

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private abbrev F := ZMod 17
private abbrev SL5 := SL(5, F)
private abbrev PSL5 := PSL(5, F)

private lemma single_mul' (i j k l : Fin 5) (a b : F) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  by_cases h : j = k
  · subst k
    simp
  · rw [if_neg h]
    exact
      (Matrix.single_mul_single_of_ne (c := a) i j k h b)

private lemma transvection_triple {i j : Fin 5} (h : i ≠ j) (a : F) (ha : a ≠ 0) :
    (↑(transvection h a * transvection h.symm (-a⁻¹) * transvection h a) :
      Matrix (Fin 5) (Fin 5) F) =
      1 + Matrix.single i i (-1) + Matrix.single j j (-1) +
        Matrix.single i j a + Matrix.single j i (-a⁻¹) := by
  simp only [coe_mul, transvection_coe]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul', if_true, if_neg h,
    if_neg h.symm, add_zero, zero_add, mul_neg, neg_mul, mul_inv_cancel₀ ha, inv_mul_cancel₀ ha,
    neg_one_mul, ← Matrix.single_neg]
  abel

private lemma diag2n_decomposition {i j : Fin 5} (h : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n h a ha = (transvection h a * transvection h.symm (-a⁻¹) * transvection h a) *
      (transvection h (-1) * transvection h.symm 1 * transvection h (-1)) := by
  have hneg : (-1 : F) ≠ 0 := by decide
  have he := transvection_triple h (-1) hneg
  simp only [inv_neg, inv_one, neg_neg] at he
  apply Subtype.ext
  rw [diag2n_coe, coe_mul, transvection_triple h a ha, he]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul', if_true, if_neg h,
    if_neg h.symm, add_zero, zero_add, mul_neg, neg_mul, neg_neg, one_mul, mul_one]
  apply Matrix.ext
  intro k l
  by_cases hk : k = i <;> by_cases hl : l = i <;>
    by_cases hk' : k = j <;> by_cases hl' : l = j <;>
    first | (subst_vars; contradiction) | simp [diagonal_apply, one_apply, Matrix.single, Pi.single_apply,
      hk, hl, hk', hl', h, h.symm, Matrix.add_apply, eq_comm] <;> split_ifs <;> first | (exfalso; omega) | ring

private lemma transvection_induction (P : SL5 → Prop)
    (ht : ∀ i j (h : i ≠ j) (a : F), P (transvection h a))
    (hm : ∀ x y, P x → P y → P (x * y)) (x : SL5) : P x := by
  refine diagonal_transvection_induction' P x (fun i j hij a ha => ?_) ht hm
  rw [diag2n_decomposition hij a ha]
  exact hm _ _ (hm _ _ (hm _ _ (ht _ _ hij _) (ht _ _ hij.symm _)) (ht _ _ hij _))
    (hm _ _ (hm _ _ (ht _ _ hij _) (ht _ _ hij.symm _)) (ht _ _ hij _))

private lemma elementary_commutator {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k)
    (hkj : k ≠ j) (a : F) :
    ⁅transvection hik a, transvection hkj 1⁆ = transvection hij a := by
  rw [commutatorElement_def]
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  simp only [coe_mul, transvection_coe]
  simp only [add_mul, mul_add, one_mul, mul_one, single_mul', if_true, if_neg hij,
    if_neg hij.symm, if_neg hik, if_neg hik.symm, if_neg hkj, if_neg hkj.symm,
    add_zero, zero_add]
  abel

private lemma SL5_perfect : Group.IsPerfect SL5 := by
  constructor
  apply le_antisymm le_top
  intro x _
  apply transvection_induction (· ∈ commutator SL5) _ (fun _ _ => mul_mem) x
  intro i j hij a
  have hk : ∃ k : Fin 5, i ≠ k ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;>
      first | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ |
        exact ⟨2, by decide, by decide⟩
  obtain ⟨k, hik, hkj⟩ := hk
  rw [← elementary_commutator hij hik hkj a]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

private lemma line_stabilizers_generate :
    (⨆ p : ℙ F (Fin 5 → F), lineStab p.submodule) = (⊤ : Subgroup SL5) := by
  apply le_antisymm le_top
  intro x _
  apply transvection_induction _ _ (fun _ _ => mul_mem) x
  intro i j hij a
  have hp : (Pi.single i (1 : F) : Fin 5 → F) ≠ 0 :=
    Pi.single_ne_zero_iff.mpr one_ne_zero
  let p : ℙ F (Fin 5 → F) := Projectivization.mk F (Pi.single i (1 : F)) hp
  apply (le_iSup (fun p : ℙ F (Fin 5 → F) => lineStab p.submodule) p)
  change transvection hij a ∈ lineStab p.submodule
  rw [show p.submodule = Submodule.span F {Pi.single i (1 : F)} from
    Projectivization.submodule_mk _ _]
  exact SL2Gen.transvection_mem_lineStab hij a

private noncomputable def iwasawa : MulAction.IwasawaStructure PSL5 (ℙ F (Fin 5 → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, lineStab_smul, PSL.iwasawaT_map_conj]
  is_generator := by
    change (⨆ p : ℙ F (Fin 5 → F), Subgroup.map (QuotientGroup.mk' _) (lineStab p.submodule)) = ⊤
    rw [← Subgroup.map_iSup, line_stabilizers_generate]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

private lemma PSL5_simple : IsSimpleGroup PSL5 := by
  let : Group.IsPerfect SL5 := SL5_perfect
  exact MulAction.IwasawaStructure.isSimpleGroup
    (Group.IsPerfect.commutator_eq_top (G := PSL5)) iwasawa inferInstance

private lemma SL5_center : Subgroup.center SL5 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  have ha' : a ^ 5 = 1 := by simpa using ha
  have h₀ : a ≠ 0 := by
    intro he
    simp [he] at ha'
  have h₁ : a ^ 16 = 1 := ZMod.pow_card_sub_one_eq_one h₀
  have h₂ : a ^ 16 = a := by
    rw [show (16 : ℕ) = 5 * 3 + 1 by decide, pow_add, pow_mul, ha', one_pow, pow_one, one_mul]
  have he : a = 1 := h₂.symm.trans h₁
  rw [he, map_one] at hxa
  exact Subgroup.mem_bot.mpr (Subtype.ext hxa.symm)

private lemma SL5_simple : IsSimpleGroup SL5 := by
  have h := PSL5_simple
  change IsSimpleGroup (SL5 ⧸ Subgroup.center SL5) at h
  let e := QuotientGroup.quotientMulEquivOfEq SL5_center
  exact (e.trans (QuotientGroup.quotientBot (G := SL5))).isSimpleGroup_congr.mp h

private def entries : Fin 5 → F := ![1, 2, 4, 4, 8]
private def x : SL5 :=
  ⟨diagonal entries, by
    rw [det_diagonal]
    simp only [Fin.prod_univ_succ, entries, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero]
    decide⟩

private lemma x_pow (k : ℕ) : (↑(x ^ k) : Matrix (Fin 5) (Fin 5) F) =
    diagonal (fun i => entries i ^ k) := by
  rw [← coeMonoidHom_apply, map_pow, coeMonoidHom_apply]
  exact diagonal_pow entries k

private lemma x_order : orderOf x = 8 := by
  have h₈ : x ^ 8 = 1 := by
    apply Subtype.ext
    rw [x_pow, coe_one, ← diagonal_one]
    congr
    funext i
    fin_cases i <;> decide
  have h₄ : x ^ 4 ≠ 1 := by
    intro h
    have h' := congrArg (fun g : SL5 => g.1 1 1) h
    have he : entries 1 ^ 4 = (1 : F) := by
      simpa only [x_pow, coe_one, diagonal_apply_eq, Matrix.one_apply_eq] using h'
    exact (by decide : entries 1 ^ 4 ≠ (1 : F)) he
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 2) h₄ h₈

private def conjugatorMatrix : Matrix (Fin 5) (Fin 5) F :=
  !![-1, 0, 0, 0, 0; 0, 0, 0, 0, 1; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 1, 0, 0, 0]

private def conjugator : SL5 := ⟨conjugatorMatrix, by
  have h : conjugatorMatrix.det = 1 := by
    simp [conjugatorMatrix, Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.sum_univ_succ]
    decide
  exact h⟩

private lemma x_square_conj : IsConj (x ^ 2) ((x ^ 2)⁻¹) := by
  have h₈ : x ^ 8 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [x_order])
  have h₂ : (x ^ 2)⁻¹ = x ^ 6 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]
    exact h₈
  rw [h₂, isConj_iff]
  refine ⟨conjugator, ?_⟩
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  simp only [coe_mul, x_pow]
  change conjugatorMatrix * diagonal (fun i => entries i ^ 2) =
    diagonal (fun i => entries i ^ 6) * conjugatorMatrix
  apply Matrix.ext
  intro i j
  simp only [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;> decide

private lemma trace_conj {a b : SL5} (h : IsConj a b) : Matrix.trace a.1 = Matrix.trace b.1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp only [coe_mul, ← Matrix.trace_mul_comm c⁻¹.1, ← mul_assoc]
  rw [← coe_mul, inv_mul_cancel, coe_one, one_mul]

private lemma trace_x_pow (k : ℕ) :
    Matrix.trace (x ^ k).1 = (1 : F) ^ k + 2 ^ k + 4 ^ k + 4 ^ k + 8 ^ k := by
  rw [x_pow, trace_diagonal]
  simp only [Fin.sum_univ_succ, entries, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero]
  ring

private lemma x_not_conj (k : ℕ) (hk : k = 3 ∨ k = 5 ∨ k = 7) : ¬ IsConj x (x ^ k) := by
  intro h
  -- Expose the two diagonal traces without reducing the group operations by computation.
  have htr' : (1 : F) ^ 1 + 2 ^ 1 + 4 ^ 1 + 4 ^ 1 + 8 ^ 1 =
      (1 : F) ^ k + 2 ^ k + 4 ^ k + 4 ^ k + 8 ^ k :=
    (trace_x_pow 1).symm.trans ((trace_conj h).trans (trace_x_pow k))
  rcases hk with rfl | rfl | rfl
  all_goals exact (by decide : ¬ _) htr'

end OMA.S_mo_156682

open OMA.S_mo_156682 in
theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  exact ⟨SL5, inferInstance, inferInstance, SL5_simple, x, x_order, x_square_conj,
    x_not_conj 3 (Or.inl rfl), x_not_conj 5 (Or.inr (Or.inl rfl)),
    x_not_conj 7 (Or.inr (Or.inr rfl))⟩
