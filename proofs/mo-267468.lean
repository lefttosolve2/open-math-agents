import OMAStatements.S_mo_267468

namespace OMA.S_mo_267468.Proof

open scoped BigOperators

abbrev R : Type := Matrix (Fin 2) (Fin 2) ℤ

def S : Subring R where
  carrier := { M : R | M 0 0 = M 1 1 ∧ M 1 0 = - M 0 1 }
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
      ring
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · simp [ha.1, hb.1]
    · simp [ha.2, hb.2]; ring
  zero_mem' := by simp
  neg_mem' {a} ha := by
    refine ⟨?_, ?_⟩
    · simp [ha.1]
    · simp [ha.2]

private lemma isNoetherianRing_of_isNoetherian_int (A : Type*) [Ring A]
    [IsNoetherian ℤ A] : IsNoetherianRing A := by
  exact isNoetherian_of_tower ℤ inferInstance

private lemma isNoetherian_R : IsNoetherian ℤ R := by
  let e : R ≃ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) :=
    { toFun := fun M p => M p.1 p.2
      invFun := fun f => Matrix.of (fun i j => f (i, j))
      left_inv := fun M => by ext i j; rfl
      right_inv := fun f => by ext ⟨i, j⟩; rfl
      map_add' := fun M N => rfl
      map_smul' := fun c M => rfl }
  exact isNoetherian_of_linearEquiv e.symm

private lemma isNoetherian_Rop : IsNoetherian ℤ Rᵐᵒᵖ := by
  let e : Rᵐᵒᵖ ≃ₗ[ℤ] R :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := isNoetherian_R
  exact isNoetherian_of_linearEquiv e.symm

private lemma isNoetherian_S : IsNoetherian ℤ S := by
  let e : S ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun s => ![s.1 0 0, s.1 1 0]
      invFun := fun f => ⟨Matrix.of ![![f 0, -f 1], ![f 1, f 0]], by simp [S]⟩
      left_inv := fun s => by
        ext i j
        have hs := s.2
        change s.1 0 0 = s.1 1 1 ∧ s.1 1 0 = -s.1 0 1 at hs
        fin_cases i <;> fin_cases j <;> simp <;> omega
      right_inv := fun f => by ext i; fin_cases i <;> simp
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by
        ext i
        have h : (c • a : S).1 = c • a.1 := rfl
        fin_cases i <;> exact congr_fun (congr_fun h _) 0 }
  exact isNoetherian_of_linearEquiv e.symm

private lemma isNoetherian_Sop : IsNoetherian ℤ (↥S)ᵐᵒᵖ := by
  let e : (↥S)ᵐᵒᵖ ≃ₗ[ℤ] S :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := isNoetherian_S
  exact isNoetherian_of_linearEquiv e.symm

private def e00 : R := Matrix.of ![![1, 0], ![0, 0]]
private def e01 : R := Matrix.of ![![0, 1], ![0, 0]]
private def e10 : R := Matrix.of ![![0, 0], ![1, 0]]
private def e11 : R := Matrix.of ![![0, 0], ![0, 1]]

private lemma freeLeft_S : FreeLeft S := by
  refine ⟨2, ![1, e00], fun r => ?_⟩
  let c0 : S := ⟨Matrix.of ![![r 1 1, r 0 1], ![- r 0 1, r 1 1]], by simp [S]⟩
  let c1 : S := ⟨Matrix.of ![![r 0 0 - r 1 1, -(r 1 0 + r 0 1)], ![r 1 0 + r 0 1, r 0 0 - r 1 1]], by simp [S]⟩
  refine ⟨![c0, c1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, c0, c1, e00]
  · intro d hd
    have h00 := congr_arg (fun M => M 0 0) hd
    have h01 := congr_arg (fun M => M 0 1) hd
    have h10 := congr_arg (fun M => M 1 0) hd
    have h11 := congr_arg (fun M => M 1 1) hd
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, e00, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val',
      mul_one, mul_zero, add_zero] at h00 h01 h10 h11
    have hd0 := (d 0).2
    have hd1 := (d 1).2
    change (d 0).1 0 0 = (d 0).1 1 1 ∧ (d 0).1 1 0 = -(d 0).1 0 1 at hd0
    change (d 1).1 0 0 = (d 1).1 1 1 ∧ (d 1).1 1 0 = -(d 1).1 0 1 at hd1
    ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [c0, c1] <;> linarith

private lemma freeRight_S : FreeRight S := by
  refine ⟨2, ![1, e00], fun r => ?_⟩
  let c0 : S := ⟨Matrix.of ![![r 1 1, - r 1 0], ![r 1 0, r 1 1]], by simp [S]⟩
  let c1 : S := ⟨Matrix.of ![![r 0 0 - r 1 1, r 0 1 + r 1 0], ![-(r 0 1 + r 1 0), r 0 0 - r 1 1]], by simp [S]⟩
  refine ⟨![c0, c1], ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, c0, c1, e00]
  · intro d hd
    have h00 := congr_arg (fun M => M 0 0) hd
    have h01 := congr_arg (fun M => M 0 1) hd
    have h10 := congr_arg (fun M => M 1 0) hd
    have h11 := congr_arg (fun M => M 1 1) hd
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.mul_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, e00, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Fin.reduceEq, ↓reduceIte] at h00 h01 h10 h11
    have hd0 := (d 0).2
    have hd1 := (d 1).2
    change (d 0).1 0 0 = (d 0).1 1 1 ∧ (d 0).1 1 0 = -(d 0).1 0 1 at hd0
    change (d 1).1 0 0 = (d 1).1 1 1 ∧ (d 1).1 1 0 = -(d 1).1 0 1 at hd1
    ext k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [c0, c1] <;> linarith

private def F : ℕ → AddSubgroup R
  | 0 => AddSubgroup.zmultiples (1 : R)
  | _ + 1 => ⊤

private lemma isAlmostCommFiltration_F : IsAlmostCommFiltration F := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    cases j with
    | zero =>
      have : i = 0 := Nat.le_zero.mp hij
      subst this
      exact le_rfl
    | succ k => exact le_top
  · exact AddSubgroup.mem_zmultiples 1
  · intro i j a b ha hb
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [F, AddSubgroup.mem_zmultiples_iff] at ha hb ⊢
        rcases ha with ⟨m, rfl⟩
        rcases hb with ⟨n, rfl⟩
        refine ⟨m * n, ?_⟩
        simp [zsmul_one, ← Int.cast_mul]
      | succ j => simp [F]
    | succ i =>
      rw [Nat.succ_add]
      exact trivial
  · intro r
    exact ⟨1, trivial⟩
  · intro i j a b ha hb
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [F, AddSubgroup.mem_zmultiples_iff] at ha hb
        rcases ha with ⟨m, rfl⟩
        rcases hb with ⟨n, rfl⟩
        simp only [zsmul_one, ← Int.cast_mul, mul_comm m n, sub_self, ↓reduceIte, zero_mem]
      | succ j =>
        simp only [F, AddSubgroup.mem_zmultiples_iff] at ha
        rcases ha with ⟨m, rfl⟩
        simp only [zsmul_one, Int.cast_comm m b, sub_self, AddSubgroup.zero_mem]
    | succ i =>
      cases j with
      | zero =>
        simp only [F, AddSubgroup.mem_zmultiples_iff] at hb
        rcases hb with ⟨n, rfl⟩
        simp only [zsmul_one, ← Int.cast_comm n a, sub_self]
        split_ifs <;> exact zero_mem _
      | succ j =>
        have hne : i + 1 + (j + 1) ≠ 0 := by omega
        have heq : i + 1 + (j + 1) - 1 = i + j + 1 := by omega
        simp [heq, F]

private def phi : S →+* ZMod 5 where
  toFun s := ((s.1 0 0 - 2 * s.1 1 0 : ℤ) : ZMod 5)
  map_one' := by simp
  map_zero' := by simp
  map_mul' a b := by
    have ha := a.2
    have hb := b.2
    simp only [Subring.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
    push_cast
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination -((a.1 0 1 : ZMod 5) * (b.1 0 1 : ZMod 5)) * h5
  map_add' a b := by
    simp only [Subring.coe_add, Matrix.add_apply]
    push_cast
    ring

private def qIdeal : TwoSidedIdeal S :=
  TwoSidedIdeal.ker phi

private lemma isPrimeTS_bot_S : IsPrimeTS (⊥ : TwoSidedIdeal S) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : S) ∈ (⊥ : TwoSidedIdeal S) := h ▸ trivial
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  · intro a b hab
    have h := hab 1
    rw [mul_one, TwoSidedIdeal.mem_bot] at h
    by_cases ha : a = 0
    · exact Or.inl (by simp [ha])
    · right
      rw [TwoSidedIdeal.mem_bot]
      have ha_ne : a.1 0 0 ≠ 0 ∨ a.1 0 1 ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply ha
        ext i j
        have ha2 := a.2
        change a.1 0 0 = a.1 1 1 ∧ a.1 1 0 = -a.1 0 1 at ha2
        fin_cases i <;> fin_cases j <;> simp <;> omega
      have h00 := congr_arg (fun x : S => x.1 0 0) h
      have h10 := congr_arg (fun x : S => x.1 1 0) h
      simp only [Subring.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply,
        Matrix.mul_apply, Fin.sum_univ_two, a.2.1, a.2.2, b.2.1, b.2.2] at h00 h10
      have ha_eq : a.1 0 0 = a.1 1 1 := a.2.1
      have hb_eq : b.1 0 0 = b.1 1 1 := b.2.1
      have hsq1 : (a.1 1 1 ^ 2 + a.1 0 1 ^ 2) * (b.1 1 1 ^ 2 + b.1 0 1 ^ 2) = 0 := by
        nlinarith [h00, h10]
      have hsq : (a.1 0 0 ^ 2 + a.1 0 1 ^ 2) * (b.1 0 0 ^ 2 + b.1 0 1 ^ 2) = 0 := by
        rwa [ha_eq, hb_eq]
      have ha_pos : 0 < a.1 0 0 ^ 2 + a.1 0 1 ^ 2 := by
        rcases ha_ne with h1 | h1 <;> positivity
      have hb_zero : b.1 0 0 ^ 2 + b.1 0 1 ^ 2 = 0 := by
        rcases mul_eq_zero.mp hsq with h' | h'
        · omega
        · exact h'
      have hb00 : b.1 0 0 = 0 := by nlinarith [sq_nonneg (b.1 0 0), sq_nonneg (b.1 0 1)]
      have hb01 : b.1 0 1 = 0 := by nlinarith [sq_nonneg (b.1 0 0), sq_nonneg (b.1 0 1)]
      ext i j
      have hb2 := b.2
      change b.1 0 0 = b.1 1 1 ∧ b.1 1 0 = -b.1 0 1 at hb2
      fin_cases i <;> fin_cases j <;> simp <;> omega

private lemma isPrimeTS_qIdeal : IsPrimeTS qIdeal := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : S) ∈ qIdeal := h ▸ trivial
    have h1' : phi 1 = 0 := h1
    simp only [map_one] at h1'
    exact absurd h1' one_ne_zero
  · intro a b hab
    have h := hab 1
    rw [mul_one] at h
    have hp : phi a * phi b = 0 := by
      rw [← map_mul]
      exact h
    exact mul_eq_zero.mp hp

private lemma isPrimeTS_bot_R : IsPrimeTS (⊥ : TwoSidedIdeal R) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 : (1 : R) ∈ (⊥ : TwoSidedIdeal R) := h ▸ trivial
    rw [TwoSidedIdeal.mem_bot] at h1
    exact one_ne_zero h1
  · intro a b hab
    by_contra hcon
    rw [not_or] at hcon
    rcases hcon with ⟨ha, hb⟩
    rw [TwoSidedIdeal.mem_bot] at ha hb
    have ha' : ∃ i k, a i k ≠ 0 := by
      by_contra h0
      push Not at h0
      exact ha (Matrix.ext fun i k => h0 i k)
    have hb' : ∃ l j, b l j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hb (Matrix.ext fun l j => h0 l j)
    rcases ha' with ⟨i, k, hik⟩
    rcases hb' with ⟨l, j, hlj⟩
    have hr := hab (Matrix.single k l 1)
    rw [TwoSidedIdeal.mem_bot] at hr
    have hij := congr_arg (fun M : R => M i j) hr
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply] at hij
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      (simp [Fin.sum_univ_two] at hij; dsimp at hik hlj;
       rcases hij with h_eq | h_eq <;> [exact hik h_eq; exact hlj h_eq])

private lemma not_goingUp_S : ¬ GoingUp S := by
  intro hgu
  obtain ⟨Q, hQp, _, hQlo⟩ := hgu ⊥ qIdeal isPrimeTS_bot_S isPrimeTS_qIdeal bot_le ⊥
    isPrimeTS_bot_R (fun s => by simp [TwoSidedIdeal.mem_bot])
  let m : S := ⟨Matrix.of ![![2, -1], ![1, 2]], by simp [S]⟩
  have hm_q : m ∈ qIdeal := by
    change phi m = 0
    simp [phi, m]
  have hm_Q : (m : R) ∈ Q := (hQlo m).mpr hm_q
  have h1_eq : -(e00 * (m : R) * e10) + e11 * (m : R) * e01 = (1 : R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e00, e10, e11, e01, m, Matrix.mul_apply, Fin.sum_univ_two]
  have h1_Q : (1 : R) ∈ Q := by
    rw [← h1_eq]
    exact Q.add_mem (Q.neg_mem (Q.mul_mem_right _ _ (Q.mul_mem_left _ _ hm_Q)))
      (Q.mul_mem_right _ _ (Q.mul_mem_left _ _ hm_Q))
  have htop : Q = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := Q.mul_mem_left x 1 h1_Q
    rwa [mul_one] at hx
  exact hQp.1 htop

end OMA.S_mo_267468.Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267468.main) := by
  intro hmain
  have hR := @OMA.S_mo_267468.Proof.isNoetherianRing_of_isNoetherian_int
    OMA.S_mo_267468.Proof.R _ OMA.S_mo_267468.Proof.isNoetherian_R
  have hRop := @OMA.S_mo_267468.Proof.isNoetherianRing_of_isNoetherian_int
    (OMA.S_mo_267468.Proof.R)ᵐᵒᵖ _ OMA.S_mo_267468.Proof.isNoetherian_Rop
  have hS := @OMA.S_mo_267468.Proof.isNoetherianRing_of_isNoetherian_int
    OMA.S_mo_267468.Proof.S _ OMA.S_mo_267468.Proof.isNoetherian_S
  have hSop := @OMA.S_mo_267468.Proof.isNoetherianRing_of_isNoetherian_int
    (↥OMA.S_mo_267468.Proof.S)ᵐᵒᵖ _ OMA.S_mo_267468.Proof.isNoetherian_Sop
  exact OMA.S_mo_267468.Proof.not_goingUp_S
    (hmain OMA.S_mo_267468.Proof.R OMA.S_mo_267468.Proof.S
      hR hRop hS hSop
      OMA.S_mo_267468.Proof.freeLeft_S OMA.S_mo_267468.Proof.freeRight_S
      ⟨OMA.S_mo_267468.Proof.F, OMA.S_mo_267468.Proof.isAlmostCommFiltration_F⟩)
