import OMAStatements.S_mo_368414

namespace OMA.P_mo_368414

open OMA.S_mo_368414
open LaurentPolynomial

/-! ### Section 1: Laurent Polynomial Identities -/

private lemma T_one_mul_neg_one : (T 1 : LaurentPolynomial ℤ) * T (-1) = 1 := by
  rw [← T_add]; norm_num

private lemma T_neg_one_mul_one : (T (-1) : LaurentPolynomial ℤ) * T 1 = 1 := by
  rw [← T_add]; norm_num

private lemma T_one_mul_one : (T 1 : LaurentPolynomial ℤ) * T 1 = T 2 := by
  rw [← T_add]; norm_num

private lemma T_neg_one_mul_neg_one : (T (-1) : LaurentPolynomial ℤ) * T (-1) = T (-2) := by
  rw [← T_add]; norm_num

private lemma loopVal_r2 : (T 2 : LaurentPolynomial ℤ) + T (-2) + loopVal = 0 := by
  unfold loopVal; ring

private lemma loopVal_r1_pos : (T 1 : LaurentPolynomial ℤ) * loopVal + T (-1) = -(T 3) := by
  unfold loopVal
  have h1 : (T 1 : LaurentPolynomial ℤ) * T 2 = T 3 := by rw [← T_add]; norm_num
  have h2 : (T 1 : LaurentPolynomial ℤ) * T (-2) = T (-1) := by rw [← T_add]; norm_num
  calc
    T 1 * (-(T 2) - T (-2)) + T (-1) = -(T 1 * T 2) - (T 1 * T (-2)) + T (-1) := by ring
    _ = -(T 3) - T (-1) + T (-1) := by rw [h1, h2]
    _ = -(T 3) := by ring

private lemma loopVal_r1_neg : (T (-1) : LaurentPolynomial ℤ) * loopVal + T 1 = -(T (-3)) := by
  unfold loopVal
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T 2 = T 1 := by rw [← T_add]; norm_num
  have h2 : (T (-1) : LaurentPolynomial ℤ) * T (-2) = T (-3) := by rw [← T_add]; norm_num
  calc
    T (-1) * (-(T 2) - T (-2)) + T 1 = -(T (-1) * T 2) - (T (-1) * T (-2)) + T 1 := by ring
    _ = -(T 1) - T (-3) + T 1 := by rw [h1, h2]
    _ = -(T (-3)) := by ring

private lemma loopVal_r3_pos :
    (T 1 : LaurentPolynomial ℤ) * T 1 * T (-1) +
    T 1 * T 1 * T (-1) +
    T (-1) * T 1 * T (-1) * loopVal +
    T (-1) * T (-1) * T (-1) = T 1 * T 1 * T (-1) := by
  have h1 : (T 1 : LaurentPolynomial ℤ) * T 1 * T (-1) = T 1 := by
    rw [mul_assoc, T_one_mul_neg_one, mul_one]
  have h2 : (T (-1) : LaurentPolynomial ℤ) * T 1 * T (-1) = T (-1) := by
    rw [T_neg_one_mul_one, one_mul]
  have h3 : (T (-1) : LaurentPolynomial ℤ) * T (-1) * T (-1) = T (-3) := by
    rw [← T_add, ← T_add]; norm_num
  rw [h1, h2, h3]
  have h4 := loopVal_r1_neg
  calc
    (T 1 : LaurentPolynomial ℤ) + T 1 + T (-1) * loopVal + T (-3)
        = T 1 + (T (-1) * loopVal + T 1) + T (-3) := by ring
    _ = T 1 + -(T (-3)) + T (-3) := by rw [h4]
    _ = T 1 := by ring

private lemma loopVal_r3_neg :
    (T (-1) : LaurentPolynomial ℤ) * T (-1) * T 1 +
    T (-1) * T (-1) * T 1 +
    T 1 * T (-1) * T 1 * loopVal +
    T 1 * T 1 * T 1 = T (-1) * T (-1) * T 1 := by
  have h1 : (T (-1) : LaurentPolynomial ℤ) * T (-1) * T 1 = T (-1) := by
    rw [mul_assoc, T_neg_one_mul_one, mul_one]
  have h2 : (T 1 : LaurentPolynomial ℤ) * T (-1) * T 1 = T 1 := by
    rw [T_one_mul_neg_one, one_mul]
  have h3 : (T 1 : LaurentPolynomial ℤ) * T 1 * T 1 = T 3 := by
    rw [← T_add, ← T_add]; norm_num
  rw [h1, h2, h3]
  have h4 := loopVal_r1_pos
  calc
    (T (-1) : LaurentPolynomial ℤ) + T (-1) + T 1 * loopVal + T 3
        = T (-1) + (T 1 * loopVal + T (-1)) + T 3 := by ring
    _ = T (-1) + -(T 3) + T 3 := by rw [h4]
    _ = T (-1) := by ring

private lemma negOnePow_add_one (k : ℤ) : negOnePow (k + 1) = -negOnePow k := by
  unfold negOnePow
  have h : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases hk : k % 2 = 0
  · have h1 : (k + 1) % 2 ≠ 0 := by omega
    simp [hk, h1]
  · have h1 : (k + 1) % 2 = 0 := h.mpr hk
    simp [hk, h1]

private lemma negOnePow_sub_one (k : ℤ) : negOnePow (k - 1) = -negOnePow k := by
  have h := negOnePow_add_one (k - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

/-! ### Section 2: General Quotient Component Cardinality Lemmas -/

private lemma eqvGen_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop}
    (f : α → β) (hf : ∀ x y, r x y → Relation.EqvGen r' (f x) (f y))
    {x y : α} (h : Relation.EqvGen r x y) :
    Relation.EqvGen r' (f x) (f y) := by
  induction h with
  | rel a b hab => exact hf a b hab
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma card_quot_of_retract {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {r' : β → β → Prop}
    (i : α → β) (p : β → α)
    (hpi : ∀ a, Relation.EqvGen r (p (i a)) a)
    (hip : ∀ b, Relation.EqvGen r' (i (p b)) b)
    (h_fwd : ∀ a₁ a₂, r a₁ a₂ → Relation.EqvGen r' (i a₁) (i a₂))
    (h_bwd : ∀ b₁ b₂, r' b₁ b₂ → Relation.EqvGen r (p b₁) (p b₂)) :
    letI := Classical.decRel (Relation.EqvGen r)
    letI := Classical.decRel (Relation.EqvGen r')
    Fintype.card (Quotient (Relation.EqvGen.setoid r)) =
      Fintype.card (Quotient (Relation.EqvGen.setoid r')) := by
  classical
  let s₁ := Relation.EqvGen.setoid r
  let s₂ := Relation.EqvGen.setoid r'
  refine Fintype.card_congr
    { toFun := Quotient.lift (fun a => Quotient.mk s₂ (i a)) (fun a₁ a₂ h =>
        Quotient.sound (eqvGen_map i h_fwd h))
      invFun := Quotient.lift (fun b => Quotient.mk s₁ (p b)) (fun b₁ b₂ h =>
        Quotient.sound (eqvGen_map p h_bwd h))
      left_inv := fun q => Quotient.inductionOn q (fun a => by
        show Quotient.mk s₁ (p (i a)) = Quotient.mk s₁ a
        exact Quotient.sound (hpi a))
      right_inv := fun q => Quotient.inductionOn q (fun b => by
        show Quotient.mk s₂ (i (p b)) = Quotient.mk s₂ b
        exact Quotient.sound (hip b)) }

private lemma eqvGen_iso_iff {β : Type*} {r' : β → β → Prop}
    (iso : β → Prop) (h_iso_closed : ∀ b₁ b₂, r' b₁ b₂ → (iso b₁ ↔ iso b₂))
    {b₁ b₂ : β} (h : Relation.EqvGen r' b₁ b₂) : iso b₁ ↔ iso b₂ := by
  induction h with
  | rel a b hab => exact h_iso_closed a b hab
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma eqvGen_map_noniso {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop}
    (iso : β → Prop) (h_iso_closed : ∀ b₁ b₂, r' b₁ b₂ → (iso b₁ ↔ iso b₂))
    (p : β → α) (h_bwd : ∀ b₁ b₂, ¬iso b₁ → ¬iso b₂ → r' b₁ b₂ → Relation.EqvGen r (p b₁) (p b₂))
    {b₁ b₂ : β} (h : Relation.EqvGen r' b₁ b₂) (hb₁ : ¬iso b₁) :
    Relation.EqvGen r (p b₁) (p b₂) := by
  induction h with
  | rel a b hab =>
    exact h_bwd a b hb₁ (fun hb => hb₁ ((h_iso_closed a b hab).mpr hb)) hab
  | refl _ => exact Relation.EqvGen.refl _
  | symm a _ hab ih =>
    have ha : ¬iso a := fun hia => hb₁ ((eqvGen_iso_iff iso h_iso_closed hab).mp hia)
    exact Relation.EqvGen.symm _ _ (ih ha)
  | trans _ b _ hab _ ih1 ih2 =>
    have hb : ¬iso b := fun hib => hb₁ ((eqvGen_iso_iff iso h_iso_closed hab).mpr hib)
    exact Relation.EqvGen.trans _ _ _ (ih1 hb₁) (ih2 hb)

private lemma card_quot_add_isolated {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {r' : β → β → Prop}
    (iso : β → Prop) (b₀ : β) (hb₀ : iso b₀)
    (h_iso_conn : ∀ b, iso b → Relation.EqvGen r' b b₀)
    (h_iso_closed : ∀ b₁ b₂, r' b₁ b₂ → (iso b₁ ↔ iso b₂))
    (i : α → β) (p : β → α)
    (hi_not_iso : ∀ a, ¬iso (i a))
    (hpi : ∀ a, p (i a) = a)
    (hip : ∀ b, ¬iso b → Relation.EqvGen r' (i (p b)) b)
    (h_fwd : ∀ a₁ a₂, r a₁ a₂ → Relation.EqvGen r' (i a₁) (i a₂))
    (h_bwd : ∀ b₁ b₂, ¬iso b₁ → ¬iso b₂ → r' b₁ b₂ → Relation.EqvGen r (p b₁) (p b₂)) :
    letI := Classical.decRel (Relation.EqvGen r)
    letI := Classical.decRel (Relation.EqvGen r')
    Fintype.card (Quotient (Relation.EqvGen.setoid r')) =
      Fintype.card (Quotient (Relation.EqvGen.setoid r)) + 1 := by
  classical
  let s₁ := Relation.EqvGen.setoid r
  let s₂ := Relation.EqvGen.setoid r'
  let toF : Quotient s₂ → Option (Quotient s₁) :=
    Quotient.lift (fun b => if iso b then none else some (Quotient.mk s₁ (p b)))
      (fun b₁ b₂ h => by
        have hiff := eqvGen_iso_iff iso h_iso_closed h
        by_cases h1 : iso b₁
        · have h2 : iso b₂ := hiff.mp h1
          simp [h1, h2]
        · have h2 : ¬iso b₂ := fun h2 => h1 (hiff.mpr h2)
          simp only [h1, h2, ↓reduceIte, Option.some.injEq]
          exact Quotient.sound (eqvGen_map_noniso iso h_iso_closed p h_bwd h h1))
  let invF : Option (Quotient s₁) → Quotient s₂ := fun o =>
    match o with
    | none => Quotient.mk s₂ b₀
    | some q => Quotient.lift (fun a => Quotient.mk s₂ (i a))
        (fun a₁ a₂ h => Quotient.sound (eqvGen_map i h_fwd h)) q
  have hcard : Fintype.card (Quotient s₂) = Fintype.card (Option (Quotient s₁)) :=
    Fintype.card_congr
      { toFun := toF
        invFun := invF
        left_inv := fun q => Quotient.inductionOn q (fun b => by
          change invF (if iso b then none else some (Quotient.mk s₁ (p b))) = Quotient.mk s₂ b
          by_cases hb : iso b
          · simp only [hb, ↓reduceIte, invF]
            exact Quotient.sound (Relation.EqvGen.symm _ _ (h_iso_conn b hb))
          · simp only [hb, ↓reduceIte, invF]
            exact Quotient.sound (hip b hb))
        right_inv := fun o => by
          cases o with
          | none =>
            change (if iso b₀ then none else some (Quotient.mk s₁ (p b₀))) = none
            simp [hb₀]
          | some q =>
            exact Quotient.inductionOn q (fun a => by
              change (if iso (i a) then none else some (Quotient.mk s₁ (p (i a)))) =
                some (Quotient.mk s₁ a)
              simp [hi_not_iso a, hpi a]) }
  rw [hcard, Fintype.card_option]

/-! ### Section 3: State Splitting & Outside-Window Helpers -/

private noncomputable def stateGenWeight (g : ℕ × Bool) (b : Bool) : LaurentPolynomial ℤ :=
  if b then
    if g.2 then T (-1) else T 1
  else
    if g.2 then T 1 else T (-1)

private lemma stateWeight_eq_prod (w : List (ℕ × Bool)) (s : Fin w.length → Bool) :
    stateWeight w s = ∏ k : Fin w.length, stateGenWeight (w.get k) (s k) := rfl

private lemma stateAdj_step_false {n : ℕ} {w : List (ℕ × Bool)} {s : Fin w.length → Bool}
    (k : Fin w.length) (hs : s k = false) (j : Fin n) :
    StateAdj n w s (k.castSucc, j) (k.succ, j) := by
  by_cases h1 : j.val = (w.get k).1
  · exact StateAdj.vertLeft k j hs h1
  · by_cases h2 : j.val = (w.get k).1 + 1
    · exact StateAdj.vertRight k j hs h2
    · exact StateAdj.pass k j h1 h2

private def joinState (u mid v : List (ℕ × Bool))
    (se : Fin (u ++ v).length → Bool) (sl : Fin mid.length → Bool) :
    Fin (u ++ mid ++ v).length → Bool := fun k =>
  if h1 : k.val < u.length then
    se ⟨k.val, by simp; omega⟩
  else if h2 : k.val < u.length + mid.length then
    sl ⟨k.val - u.length, by omega⟩
  else
    se ⟨k.val - mid.length, by
      have hk := k.isLt
      simp only [List.length_append] at hk ⊢
      omega⟩

private lemma joinState_lt (u mid v : List (ℕ × Bool))
    (se : Fin (u ++ v).length → Bool) (sl : Fin mid.length → Bool)
    (k : Fin (u ++ mid ++ v).length) (h1 : k.val < u.length) :
    joinState u mid v se sl k = se ⟨k.val, by simp; omega⟩ := by
  unfold joinState; simp [h1]

private lemma joinState_mid (u mid v : List (ℕ × Bool))
    (se : Fin (u ++ v).length → Bool) (sl : Fin mid.length → Bool)
    (k : Fin (u ++ mid ++ v).length) (h1 : u.length ≤ k.val)
    (h2 : k.val < u.length + mid.length) :
    joinState u mid v se sl k = sl ⟨k.val - u.length, by omega⟩ := by
  unfold joinState
  have h1' : ¬ k.val < u.length := by omega
  simp [h1', h2]

private lemma joinState_ge (u mid v : List (ℕ × Bool))
    (se : Fin (u ++ v).length → Bool) (sl : Fin mid.length → Bool)
    (k : Fin (u ++ mid ++ v).length) (h2 : u.length + mid.length ≤ k.val) :
    joinState u mid v se sl k = se ⟨k.val - mid.length, by
      have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩ := by
  unfold joinState
  have h1' : ¬ k.val < u.length := by omega
  have h2' : ¬ k.val < u.length + mid.length := by omega
  simp [h1', h2']

private def splitStateEquiv (u mid v : List (ℕ × Bool)) :
    (Fin (u ++ mid ++ v).length → Bool) ≃
      ((Fin (u ++ v).length → Bool) × (Fin mid.length → Bool)) where
  toFun s :=
    (fun k =>
      if h : k.val < u.length then
        s ⟨k.val, by simp; omega⟩
      else
        s ⟨k.val + mid.length, by
          have hk := k.isLt
          simp only [List.length_append] at hk ⊢
          omega⟩,
     fun r => s ⟨u.length + r.val, by simp; omega⟩)
  invFun p := joinState u mid v p.1 p.2
  left_inv s := by
    funext k
    dsimp only
    by_cases h1 : k.val < u.length
    · rw [joinState_lt _ _ _ _ _ k h1]; simp [h1]
    · by_cases h2 : k.val < u.length + mid.length
      · rw [joinState_mid _ _ _ _ _ k (by omega) h2]
        congr 1; apply Fin.ext; dsimp; omega
      · rw [joinState_ge _ _ _ _ _ k (by omega)]
        have h3 : ¬ (k.val - mid.length < u.length) := by omega
        simp only [h3, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨se, sl⟩
    ext k
    · by_cases h : k.val < u.length
      · simp only [h, ↓reduceDIte]
        rw [joinState_lt _ _ _ _ _ _ h]
      · simp only [h, ↓reduceDIte]
        rw [joinState_ge _ _ _ _ _ _ (by dsimp; omega)]
        congr 1; apply Fin.ext; dsimp; omega
    · dsimp only
      rw [joinState_mid _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
      congr 1; apply Fin.ext; dsimp; omega

private lemma list_get_append_mid_left (u mid v : List (ℕ × Bool))
    (k : Fin (u ++ mid ++ v).length) (hk : k.val < u.length) :
    (u ++ mid ++ v).get k = (u ++ v).get ⟨k.val, by simp; omega⟩ := by
  simp only [List.get_eq_getElem, List.append_assoc]
  rw [List.getElem_append_left hk, List.getElem_append_left hk]

private lemma list_get_append_mid_center (u mid v : List (ℕ × Bool))
    (k : Fin (u ++ mid ++ v).length) (h1 : u.length ≤ k.val)
    (h2 : k.val < u.length + mid.length) :
    (u ++ mid ++ v).get k = mid.get ⟨k.val - u.length, by omega⟩ := by
  simp only [List.get_eq_getElem, List.append_assoc]
  rw [List.getElem_append_right h1, List.getElem_append_left (by omega : k.val - u.length < mid.length)]

private lemma list_get_append_mid_right (u mid v : List (ℕ × Bool))
    (k : Fin (u ++ mid ++ v).length) (h2 : u.length + mid.length ≤ k.val) :
    (u ++ mid ++ v).get k = (u ++ v).get ⟨k.val - mid.length, by
      have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩ := by
  simp only [List.get_eq_getElem, List.append_assoc]
  rw [List.getElem_append_right (by omega : u.length ≤ k.val)]
  rw [List.getElem_append_right (by omega : mid.length ≤ k.val - u.length)]
  rw [List.getElem_append_right (by omega : u.length ≤ k.val - mid.length)]
  congr 1; omega

private lemma stateWeight_joinState (u mid v : List (ℕ × Bool))
    (se : Fin (u ++ v).length → Bool) (sl : Fin mid.length → Bool) :
    stateWeight (u ++ mid ++ v) (joinState u mid v se sl) =
      stateWeight (u ++ v) se * stateWeight mid sl := by
  rw [stateWeight_eq_prod, stateWeight_eq_prod, stateWeight_eq_prod]
  let e : Fin (u ++ mid ++ v).length ≃ Fin (u ++ v).length ⊕ Fin mid.length :=
    { toFun := fun k =>
        if h1 : k.val < u.length then
          Sum.inl ⟨k.val, by simp; omega⟩
        else if h2 : k.val < u.length + mid.length then
          Sum.inr ⟨k.val - u.length, by omega⟩
        else
          Sum.inl ⟨k.val - mid.length, by
            have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩
      invFun := fun x =>
        match x with
        | Sum.inl k =>
          if h : k.val < u.length then
            ⟨k.val, by simp; omega⟩
          else
            ⟨k.val + mid.length, by
              have hk := k.isLt; simp only [List.length_append] at hk ⊢; omega⟩
        | Sum.inr r => ⟨u.length + r.val, by simp; omega⟩
      left_inv := fun k => by
        apply Fin.ext
        by_cases h1 : k.val < u.length
        · simp [h1]
        · by_cases h2 : k.val < u.length + mid.length
          · simp [h1, h2]; omega
          · have h3 : ¬ (k.val - mid.length < u.length) := by omega
            simp [h1, h2, h3]; omega
      right_inv := fun x => by
        cases x with
        | inl k =>
          by_cases h : k.val < u.length
          · simp [h]
          · have h1 : ¬ (k.val + mid.length < u.length) := by omega
            have h2 : ¬ (k.val + mid.length < u.length + mid.length) := by omega
            simp only [h, ↓reduceDIte, h1, h2, Sum.inl.injEq]
            apply Fin.ext; dsimp; omega
        | inr r =>
          have h1 : ¬ (u.length + r.val < u.length) := by omega
          have h2 : u.length + r.val < u.length + mid.length := by omega
          simp only [h1, ↓reduceDIte, h2, Sum.inr.injEq]
          apply Fin.ext; dsimp; omega }
  have hprod : ∏ k : Fin (u ++ mid ++ v).length,
        stateGenWeight ((u ++ mid ++ v).get k) (joinState u mid v se sl k) =
      ∏ x : Fin (u ++ v).length ⊕ Fin mid.length,
        match x with
        | Sum.inl k => stateGenWeight ((u ++ v).get k) (se k)
        | Sum.inr r => stateGenWeight (mid.get r) (sl r) := by
    refine Fintype.prod_equiv e _ _ fun k => ?_
    by_cases h1 : k.val < u.length
    · simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte]
      rw [list_get_append_mid_left u mid v k h1, joinState_lt u mid v se sl k h1]
    · by_cases h2 : k.val < u.length + mid.length
      · simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
        rw [list_get_append_mid_center u mid v k (by omega) h2,
          joinState_mid u mid v se sl k (by omega) h2]
      · simp only [e, Equiv.coe_fn_mk, h1, ↓reduceDIte, h2]
        rw [list_get_append_mid_right u mid v k (by omega),
          joinState_ge u mid v se sl k (by omega)]
  rw [hprod, Fintype.prod_sum_type]

private lemma kauffmanBracket_split (n : ℕ) (u mid v : List (ℕ × Bool)) :
    kauffmanBracket n (u ++ mid ++ v) =
      ∑ se : Fin (u ++ v).length → Bool,
        stateWeight (u ++ v) se *
          ∑ sl : Fin mid.length → Bool,
            stateWeight mid sl * loopVal ^ numLoops n (u ++ mid ++ v) (joinState u mid v se sl) := by
  unfold kauffmanBracket
  have hsum :
      ∑ s : Fin (u ++ mid ++ v).length → Bool,
        stateWeight (u ++ mid ++ v) s * loopVal ^ numLoops n (u ++ mid ++ v) s =
      ∑ p : (Fin (u ++ v).length → Bool) × (Fin mid.length → Bool),
        stateWeight (u ++ mid ++ v) (joinState u mid v p.1 p.2) *
          loopVal ^ numLoops n (u ++ mid ++ v) (joinState u mid v p.1 p.2) := by
    refine Fintype.sum_equiv (splitStateEquiv u mid v) _ _ fun s => ?_
    have h := (splitStateEquiv u mid v).left_inv s
    exact congrArg
      (fun x => stateWeight (u ++ mid ++ v) x * loopVal ^ numLoops n (u ++ mid ++ v) x) h.symm
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun se _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun sl _ => ?_
  rw [stateWeight_joinState, mul_assoc]

/-- `numLoops` depends only on the crossing strand positions `(w.get k).1`, not on the signs. -/
private lemma numLoops_congr_idx {n : ℕ} {w₁ w₂ : List (ℕ × Bool)} (hlen : w₁.length = w₂.length)
    (hidx : ∀ k : Fin w₁.length, (w₁.get k).1 = (w₂.get (k.cast hlen)).1)
    (s₁ : Fin w₁.length → Bool) (s₂ : Fin w₂.length → Bool)
    (hs : ∀ k : Fin w₁.length, s₁ k = s₂ (k.cast hlen)) :
    numLoops n w₁ s₁ = numLoops n w₂ s₂ := by
  unfold numLoops
  let e : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n :=
    fun x => (x.1.cast (by omega), x.2)
  let eInv : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n :=
    fun x => (x.1.cast (by omega), x.2)
  refine card_quot_of_retract e eInv
    (fun x => by rcases x with ⟨t, j⟩; exact Relation.EqvGen.refl _)
    (fun x => by rcases x with ⟨t, j⟩; exact Relation.EqvGen.refl _)
    (fun a₁ a₂ h => ?_)
    (fun b₁ b₂ h => ?_)
  · cases h with
    | pass k j h1 h2 =>
      exact Relation.EqvGen.rel _ _ (StateAdj.pass (k.cast hlen) j
        (by rw [← hidx k]; exact h1) (by rw [← hidx k]; exact h2))
    | vertLeft k j hsk hj =>
      exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft (k.cast hlen) j
        (by rw [← hs k]; exact hsk) (by rw [← hidx k]; exact hj))
    | vertRight k j hsk hj =>
      exact Relation.EqvGen.rel _ _ (StateAdj.vertRight (k.cast hlen) j
        (by rw [← hs k]; exact hsk) (by rw [← hidx k]; exact hj))
    | cup k j₁ j₂ hsk h1 h2 =>
      exact Relation.EqvGen.rel _ _ (StateAdj.cup (k.cast hlen) j₁ j₂
        (by rw [← hs k]; exact hsk) (by rw [← hidx k]; exact h1) (by rw [← hidx k]; exact h2))
    | cap k j₁ j₂ hsk h1 h2 =>
      exact Relation.EqvGen.rel _ _ (StateAdj.cap (k.cast hlen) j₁ j₂
        (by rw [← hs k]; exact hsk) (by rw [← hidx k]; exact h1) (by rw [← hidx k]; exact h2))
    | close j =>
      have h0 : (⟨0, Nat.zero_lt_succ w₁.length⟩ : Fin (w₁.length + 1)).cast (by omega) =
          ⟨0, Nat.zero_lt_succ w₂.length⟩ := by apply Fin.ext; rfl
      have hL : (⟨w₁.length, Nat.lt_succ_self w₁.length⟩ : Fin (w₁.length + 1)).cast (by omega) =
          ⟨w₂.length, Nat.lt_succ_self w₂.length⟩ := by apply Fin.ext; dsimp; omega
      dsimp only [e]; rw [h0, hL]
      exact Relation.EqvGen.rel _ _ (StateAdj.close j)
  · cases h with
    | pass k j h1 h2 =>
      let k' : Fin w₁.length := k.cast hlen.symm
      have hk : k'.cast hlen = k := by apply Fin.ext; rfl
      exact Relation.EqvGen.rel _ _ (StateAdj.pass k' j
        (by rw [hidx k', hk]; exact h1) (by rw [hidx k', hk]; exact h2))
    | vertLeft k j hsk hj =>
      let k' : Fin w₁.length := k.cast hlen.symm
      have hk : k'.cast hlen = k := by apply Fin.ext; rfl
      exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j
        (by rw [hs k', hk]; exact hsk) (by rw [hidx k', hk]; exact hj))
    | vertRight k j hsk hj =>
      let k' : Fin w₁.length := k.cast hlen.symm
      have hk : k'.cast hlen = k := by apply Fin.ext; rfl
      exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j
        (by rw [hs k', hk]; exact hsk) (by rw [hidx k', hk]; exact hj))
    | cup k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w₁.length := k.cast hlen.symm
      have hk : k'.cast hlen = k := by apply Fin.ext; rfl
      exact Relation.EqvGen.rel _ _ (StateAdj.cup k' j₁ j₂
        (by rw [hs k', hk]; exact hsk) (by rw [hidx k', hk]; exact h1) (by rw [hidx k', hk]; exact h2))
    | cap k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w₁.length := k.cast hlen.symm
      have hk : k'.cast hlen = k := by apply Fin.ext; rfl
      exact Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂
        (by rw [hs k', hk]; exact hsk) (by rw [hidx k', hk]; exact h1) (by rw [hidx k', hk]; exact h2))
    | close j =>
      have h0 : (⟨0, Nat.zero_lt_succ w₂.length⟩ : Fin (w₂.length + 1)).cast (by omega) =
          ⟨0, Nat.zero_lt_succ w₁.length⟩ := by apply Fin.ext; rfl
      have hL : (⟨w₂.length, Nat.lt_succ_self w₂.length⟩ : Fin (w₂.length + 1)).cast (by omega) =
          ⟨w₁.length, Nat.lt_succ_self w₁.length⟩ := by apply Fin.ext; dsimp; omega
      dsimp only [eInv]; rw [h0, hL]
      exact Relation.EqvGen.rel _ _ (StateAdj.close j)

/-- Non-closure adjacency step indexed explicitly by its crossing index `k : Fin w.length`. -/
private inductive StepAdj (n : ℕ) (w : List (ℕ × Bool)) (s : Fin w.length → Bool)
    (k : Fin w.length) :
    (Fin (w.length + 1) × Fin n) → (Fin (w.length + 1) × Fin n) → Prop
  | pass (j : Fin n) (h1 : j.val ≠ (w.get k).1) (h2 : j.val ≠ (w.get k).1 + 1) :
      StepAdj n w s k (k.castSucc, j) (k.succ, j)
  | vertLeft (j : Fin n) (hs : s k = false) (hj : j.val = (w.get k).1) :
      StepAdj n w s k (k.castSucc, j) (k.succ, j)
  | vertRight (j : Fin n) (hs : s k = false) (hj : j.val = (w.get k).1 + 1) :
      StepAdj n w s k (k.castSucc, j) (k.succ, j)
  | cup (j₁ j₂ : Fin n) (hs : s k = true)
      (h1 : j₁.val = (w.get k).1) (h2 : j₂.val = (w.get k).1 + 1) :
      StepAdj n w s k (k.castSucc, j₁) (k.castSucc, j₂)
  | cap (j₁ j₂ : Fin n) (hs : s k = true)
      (h1 : j₁.val = (w.get k).1) (h2 : j₂.val = (w.get k).1 + 1) :
      StepAdj n w s k (k.succ, j₁) (k.succ, j₂)

private lemma stepAdj_window_lt {n : ℕ} {u m₁ m₂ v : List (ℕ × Bool)}
    {se : Fin (u ++ v).length → Bool} {sl₁ : Fin m₁.length → Bool} {sl₂ : Fin m₂.length → Bool}
    {f : Fin ((u ++ m₁ ++ v).length + 1) × Fin n → Fin ((u ++ m₂ ++ v).length + 1) × Fin n}
    (hf : ∀ (t : Fin ((u ++ m₁ ++ v).length + 1)) (j : Fin n) (ht : t.val ≤ u.length),
      f (t, j) = (⟨t.val, by simp only [List.length_append]; omega⟩, j))
    (k : Fin (u ++ m₁ ++ v).length) (hk : k.val < u.length)
    {a b : Fin ((u ++ m₁ ++ v).length + 1) × Fin n}
    (h : StepAdj n (u ++ m₁ ++ v) (joinState u m₁ v se sl₁) k a b) :
    Relation.EqvGen (StateAdj n (u ++ m₂ ++ v) (joinState u m₂ v se sl₂)) (f a) (f b) := by
  let k' : Fin (u ++ m₂ ++ v).length := ⟨k.val, by simp only [List.length_append]; omega⟩
  have hget : (u ++ m₂ ++ v).get k' = (u ++ m₁ ++ v).get k := by
    rw [list_get_append_mid_left u m₂ v k' hk, list_get_append_mid_left u m₁ v k hk]
  have hsk_eq : joinState u m₂ v se sl₂ k' = joinState u m₁ v se sl₁ k := by
    rw [joinState_lt u m₂ v se sl₂ k' hk, joinState_lt u m₁ v se sl₁ k hk]
  cases h with
  | pass j h1 h2 =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega)]
    exact Relation.EqvGen.rel _ _ (StateAdj.pass k' j (by rw [hget]; exact h1) (by rw [hget]; exact h2))
  | vertLeft j hsk hj =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega)]
    exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j (by rw [hsk_eq]; exact hsk) (by rw [hget]; exact hj))
  | vertRight j hsk hj =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega)]
    exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j (by rw [hsk_eq]; exact hsk) (by rw [hget]; exact hj))
  | cup j₁ j₂ hsk h1 h2 =>
    rw [hf _ j₁ (by simp only [Fin.val_castSucc]; omega), hf _ j₂ (by simp only [Fin.val_castSucc]; omega)]
    exact Relation.EqvGen.rel _ _ (StateAdj.cup k' j₁ j₂ (by rw [hsk_eq]; exact hsk)
      (by rw [hget]; exact h1) (by rw [hget]; exact h2))
  | cap j₁ j₂ hsk h1 h2 =>
    rw [hf _ j₁ (by simp only [Fin.val_succ]; omega), hf _ j₂ (by simp only [Fin.val_succ]; omega)]
    exact Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂ (by rw [hsk_eq]; exact hsk)
      (by rw [hget]; exact h1) (by rw [hget]; exact h2))

private lemma stepAdj_window_ge {n : ℕ} {u m₁ m₂ v : List (ℕ × Bool)}
    {se : Fin (u ++ v).length → Bool} {sl₁ : Fin m₁.length → Bool} {sl₂ : Fin m₂.length → Bool}
    {f : Fin ((u ++ m₁ ++ v).length + 1) × Fin n → Fin ((u ++ m₂ ++ v).length + 1) × Fin n}
    (hf : ∀ (t : Fin ((u ++ m₁ ++ v).length + 1)) (j : Fin n) (ht : u.length + m₁.length ≤ t.val),
      f (t, j) = (⟨t.val - m₁.length + m₂.length, by
        have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j))
    (k : Fin (u ++ m₁ ++ v).length) (hk : u.length + m₁.length ≤ k.val)
    {a b : Fin ((u ++ m₁ ++ v).length + 1) × Fin n}
    (h : StepAdj n (u ++ m₁ ++ v) (joinState u m₁ v se sl₁) k a b) :
    Relation.EqvGen (StateAdj n (u ++ m₂ ++ v) (joinState u m₂ v se sl₂)) (f a) (f b) := by
  let k' : Fin (u ++ m₂ ++ v).length := ⟨k.val - m₁.length + m₂.length, by
    have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
  have hk' : u.length + m₂.length ≤ k'.val := by dsimp [k']; omega
  have hget : (u ++ m₂ ++ v).get k' = (u ++ m₁ ++ v).get k := by
    rw [list_get_append_mid_right u m₂ v k' hk', list_get_append_mid_right u m₁ v k hk]
    congr 1; apply Fin.ext; dsimp [k']; omega
  have hsk_eq : joinState u m₂ v se sl₂ k' = joinState u m₁ v se sl₁ k := by
    rw [joinState_ge u m₂ v se sl₂ k' hk', joinState_ge u m₁ v se sl₁ k hk]
    congr 1; apply Fin.ext; dsimp [k']; omega
  have hcast1 : (⟨k.castSucc.val - m₁.length + m₂.length, by
      have := k.isLt; simp only [List.length_append, Fin.val_castSucc] at this ⊢; omega⟩ :
      Fin ((u ++ m₂ ++ v).length + 1)) = k'.castSucc := by apply Fin.ext; simp [k']
  have hcast2 : (⟨k.succ.val - m₁.length + m₂.length, by
      have := k.isLt; simp only [List.length_append, Fin.val_succ] at this ⊢; omega⟩ :
      Fin ((u ++ m₂ ++ v).length + 1)) = k'.succ := by apply Fin.ext; simp [k']; omega
  cases h with
  | pass j h1 h2 =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega),
      hcast1, hcast2]
    exact Relation.EqvGen.rel _ _ (StateAdj.pass k' j (by rw [hget]; exact h1) (by rw [hget]; exact h2))
  | vertLeft j hsk hj =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega),
      hcast1, hcast2]
    exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j (by rw [hsk_eq]; exact hsk) (by rw [hget]; exact hj))
  | vertRight j hsk hj =>
    rw [hf _ j (by simp only [Fin.val_castSucc]; omega), hf _ j (by simp only [Fin.val_succ]; omega),
      hcast1, hcast2]
    exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j (by rw [hsk_eq]; exact hsk) (by rw [hget]; exact hj))
  | cup j₁ j₂ hsk h1 h2 =>
    rw [hf _ j₁ (by simp only [Fin.val_castSucc]; omega), hf _ j₂ (by simp only [Fin.val_castSucc]; omega),
      hcast1]
    exact Relation.EqvGen.rel _ _ (StateAdj.cup k' j₁ j₂ (by rw [hsk_eq]; exact hsk)
      (by rw [hget]; exact h1) (by rw [hget]; exact h2))
  | cap j₁ j₂ hsk h1 h2 =>
    rw [hf _ j₁ (by simp only [Fin.val_succ]; omega), hf _ j₂ (by simp only [Fin.val_succ]; omega),
      hcast2]
    exact Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂ (by rw [hsk_eq]; exact hsk)
      (by rw [hget]; exact h1) (by rw [hget]; exact h2))

/-! ### Section 4: Four Atomic `numLoops` Lemmas & Part 1 (Kauffman/Jones Isotopy Invariance) -/

/-- Atomic Lemma 1: Removing a single `false` (vertical) step at any position preserves `numLoops`. -/
private lemma numLoops_insert_false (n : ℕ) (u v : List (ℕ × Bool)) (g : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [g] ++ v) (joinState u [g] v se (fun _ => false)) =
      numLoops n (u ++ v) se := by
  have hse : numLoops n (u ++ v) se =
      numLoops n (u ++ [] ++ v) (joinState u [] v se (fun k => False.elim (Fin.elim0 k))) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_nil]; rfl
    · by_cases hk : k.val < u.length
      · rw [joinState_lt u [] v se _ _ hk]; rfl
      · rw [joinState_ge u [] v se _ _ (by simp only [Fin.val_cast, List.length_nil, add_zero]; omega)]
        congr 1
  rw [hse]
  unfold numLoops
  symm
  let sl0 : Fin ([] : List (ℕ × Bool)).length → Bool := fun k => False.elim (Fin.elim0 k)
  let sl1 : Fin ([g] : List (ℕ × Bool)).length → Bool := fun _ => false
  let emb : Fin ((u ++ [] ++ v).length + 1) × Fin n → Fin ((u ++ [g] ++ v).length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      (if t.val ≤ u.length then
        ⟨t.val, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩
      else
        ⟨t.val + 1, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩, j)
  let ret : Fin ((u ++ [g] ++ v).length + 1) × Fin n → Fin ((u ++ [] ++ v).length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      (if h : t.val ≤ u.length then
        ⟨t.val, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩
      else
        ⟨t.val - 1, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩, j)
  have hstep : ∀ j : Fin n,
      StateAdj n (u ++ [g] ++ v) (joinState u [g] v se sl1)
        (⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩, j)
        (⟨u.length + 1, by simp only [List.length_append, List.length_singleton]; omega⟩, j) := by
    intro j
    let k0 : Fin (u ++ [g] ++ v).length := ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩
    have hs0 : joinState u [g] v se sl1 k0 = false := by
      rw [joinState_mid u [g] v se sl1 k0 (by dsimp [k0]; omega) (by dsimp [k0]; simp)]
    exact stateAdj_step_false k0 hs0 j
  have hemb_lo : ∀ (t : Fin ((u ++ [] ++ v).length + 1)) (j : Fin n) (ht : t.val ≤ u.length),
      emb (t, j) = (⟨t.val, by simp only [List.length_append]; omega⟩, j) := by
    intro t j ht; simp [emb, ht]
  have hret_lo : ∀ (t : Fin ((u ++ [g] ++ v).length + 1)) (j : Fin n) (ht : t.val ≤ u.length),
      ret (t, j) = (⟨t.val, by simp only [List.length_append]; omega⟩, j) := by
    intro t j ht; simp [ret, ht]
  have hret_hi : ∀ (t : Fin ((u ++ [g] ++ v).length + 1)) (j : Fin n) (ht : u.length + [g].length ≤ t.val),
      ret (t, j) = (⟨t.val - [g].length + ([] : List (ℕ × Bool)).length, by
        have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j) := by
    intro t j ht
    have hnot : ¬ t.val ≤ u.length := by simp only [List.length_singleton] at ht; omega
    simp only [ret, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp
  refine card_quot_of_retract emb ret ?_ ?_ ?_ ?_
  · rintro ⟨t, j⟩
    dsimp only [emb, ret]
    by_cases h : t.val ≤ u.length
    · simp only [h, ↓reduceIte, ↓reduceDIte]; exact Relation.EqvGen.refl _
    · have h' : ¬ t.val + 1 ≤ u.length := by omega
      simp only [h, ↓reduceIte, h', ↓reduceDIte]
      have heq : (⟨t.val + 1 - 1, by
        have := t.isLt; simp only [List.length_append, List.length_nil] at this ⊢; omega⟩ :
        Fin ((u ++ [] ++ v).length + 1)) = t := by apply Fin.ext; simp
      rw [heq]; exact Relation.EqvGen.refl _
  · rintro ⟨t, j⟩
    dsimp only [emb, ret]
    by_cases h1 : t.val ≤ u.length
    · simp only [h1, ↓reduceDIte, ↓reduceIte]; exact Relation.EqvGen.refl _
    · by_cases h2 : t.val = u.length + 1
      · have h3 : t.val - 1 ≤ u.length := by omega
        simp only [h1, ↓reduceDIte, h3, ↓reduceIte]
        have heq1 : (⟨t.val - 1, by
          have := t.isLt; simp only [List.length_append, List.length_singleton] at this ⊢; omega⟩ :
          Fin ((u ++ [g] ++ v).length + 1)) =
          ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩ := by
          apply Fin.ext; dsimp; omega
        have heq2 : t = ⟨u.length + 1, by simp only [List.length_append, List.length_singleton]; omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [heq1, heq2]
        exact Relation.EqvGen.rel _ _ (hstep j)
      · have h3 : ¬ t.val - 1 ≤ u.length := by omega
        simp only [h1, ↓reduceDIte, h3, ↓reduceIte]
        have heq : (⟨t.val - 1 + 1, by
          have := t.isLt; simp only [List.length_append, List.length_singleton] at this ⊢; omega⟩ :
          Fin ((u ++ [g] ++ v).length + 1)) = t := by apply Fin.ext; dsimp; omega
        rw [heq]; exact Relation.EqvGen.refl _
  · intro a₁ a₂ h
    have hemb_adj : ∀ (t : Fin ((u ++ [] ++ v).length + 1)) (j : Fin n) (_ : u.length ≤ t.val),
        Relation.EqvGen (StateAdj n (u ++ [g] ++ v) (joinState u [g] v se sl1)) (emb (t, j))
          (⟨t.val + 1, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩, j) := by
      intro t j ht
      by_cases heq : t.val = u.length
      · have hle : t.val ≤ u.length := by omega
        simp only [emb, hle, ↓reduceIte]
        have h1 : (⟨t.val, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩ :
            Fin ((u ++ [g] ++ v).length + 1)) =
            ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩ := by
          apply Fin.ext; dsimp; omega
        have h2 : (⟨t.val + 1, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩ :
            Fin ((u ++ [g] ++ v).length + 1)) =
            ⟨u.length + 1, by simp only [List.length_append, List.length_singleton]; omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [h1, h2]; exact Relation.EqvGen.rel _ _ (hstep j)
      · have hnot : ¬ t.val ≤ u.length := by omega
        simp only [emb, hnot, ↓reduceIte]
        exact Relation.EqvGen.refl _
    let embShift : Fin ((u ++ [] ++ v).length + 1) × Fin n → Fin ((u ++ [g] ++ v).length + 1) × Fin n :=
      fun ⟨t, j⟩ => (⟨t.val + 1, by have := t.isLt; simp only [List.length_append, List.length_nil, List.length_singleton] at this ⊢; omega⟩, j)
    have hembShift_hi : ∀ (t : Fin ((u ++ [] ++ v).length + 1)) (j : Fin n)
        (_ : u.length + ([] : List (ℕ × Bool)).length ≤ t.val),
        embShift (t, j) = (⟨t.val - ([] : List (ℕ × Bool)).length + [g].length, by
          have ht := t.isLt; simp only [List.length_append] at ht ⊢; omega⟩, j) := by
      intro t j _; simp [embShift]
    cases h with
    | close j =>
      have h0 : emb (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [emb]
      rw [h0]
      have hL : u.length ≤ (⟨(u ++ [] ++ v).length, Nat.lt_succ_self _⟩ : Fin _).val := by simp
      have h2 := hemb_adj ⟨(u ++ [] ++ v).length, Nat.lt_succ_self _⟩ j hL
      have h3 : (⟨(u ++ [] ++ v).length + 1, by simp only [List.length_append, List.length_nil, List.length_singleton]; omega⟩ :
          Fin ((u ++ [g] ++ v).length + 1)) = ⟨(u ++ [g] ++ v).length, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [h3] at h2
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (StateAdj.close j))
        (Relation.EqvGen.symm _ _ h2)
    | pass k j h1 h2 =>
      by_cases hk : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := sl0) hemb_lo k hk (.pass j h1 h2)
      · exact Relation.EqvGen.trans _ _ _ (hemb_adj k.castSucc j (by simp only [Fin.val_castSucc]; omega))
          (Relation.EqvGen.trans _ _ _
            (stepAdj_window_ge (sl₁ := sl0) hembShift_hi k (by simp only [List.length_nil, add_zero]; omega) (.pass j h1 h2))
            (Relation.EqvGen.symm _ _ (hemb_adj k.succ j (by simp only [Fin.val_succ]; omega))))
    | vertLeft k j hsk hj =>
      by_cases hk : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk (.vertLeft j hsk hj)
      · exact Relation.EqvGen.trans _ _ _ (hemb_adj k.castSucc j (by simp only [Fin.val_castSucc]; omega))
          (Relation.EqvGen.trans _ _ _
            (stepAdj_window_ge hembShift_hi k (by simp only [List.length_nil, add_zero]; omega) (.vertLeft j hsk hj))
            (Relation.EqvGen.symm _ _ (hemb_adj k.succ j (by simp only [Fin.val_succ]; omega))))
    | vertRight k j hsk hj =>
      by_cases hk : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk (.vertRight j hsk hj)
      · exact Relation.EqvGen.trans _ _ _ (hemb_adj k.castSucc j (by simp only [Fin.val_castSucc]; omega))
          (Relation.EqvGen.trans _ _ _
            (stepAdj_window_ge hembShift_hi k (by simp only [List.length_nil, add_zero]; omega) (.vertRight j hsk hj))
            (Relation.EqvGen.symm _ _ (hemb_adj k.succ j (by simp only [Fin.val_succ]; omega))))
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk (.cup j₁ j₂ hsk h1 h2)
      · exact Relation.EqvGen.trans _ _ _ (hemb_adj k.castSucc j₁ (by simp only [Fin.val_castSucc]; omega))
          (Relation.EqvGen.trans _ _ _
            (stepAdj_window_ge hembShift_hi k (by simp only [List.length_nil, add_zero]; omega) (.cup j₁ j₂ hsk h1 h2))
            (Relation.EqvGen.symm _ _ (hemb_adj k.castSucc j₂ (by simp only [Fin.val_castSucc]; omega))))
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk (.cap j₁ j₂ hsk h1 h2)
      · exact Relation.EqvGen.trans _ _ _ (hemb_adj k.succ j₁ (by simp only [Fin.val_succ]; omega))
          (Relation.EqvGen.trans _ _ _
            (stepAdj_window_ge hembShift_hi k (by simp only [List.length_nil, add_zero]; omega) (.cap j₁ j₂ hsk h1 h2))
            (Relation.EqvGen.symm _ _ (hemb_adj k.succ j₂ (by simp only [Fin.val_succ]; omega))))
  · intro b₁ b₂ h
    cases h with
    | close j =>
      have h0 : ret (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [ret]
      have hL : ret (⟨(u ++ [g] ++ v).length, Nat.lt_succ_self _⟩, j) =
          (⟨(u ++ [] ++ v).length, Nat.lt_succ_self _⟩, j) := by
        have hnot : ¬ (u ++ [g] ++ v).length ≤ u.length := by
          simp only [List.length_append, List.length_singleton]; omega
        simp only [ret, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp only [List.length_append, List.length_nil, List.length_singleton]; omega
      rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
    | pass k j h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := fun _ => true) hret_lo k hk1 (.pass j h1 h2)
      · by_cases hk2 : k.val = u.length
        · have hle : k.castSucc.val ≤ u.length := by simp only [Fin.val_castSucc]; omega
          have hgt : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
          dsimp only [ret]; simp only [hle, hgt, ↓reduceDIte]
          have heq : (⟨k.castSucc.val, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_castSucc] at this ⊢; omega⟩ :
              Fin ((u ++ [] ++ v).length + 1)) =
              ⟨k.succ.val - 1, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_succ] at this ⊢; omega⟩ := by
            apply Fin.ext; simp [hk2]
          rw [heq]; exact Relation.EqvGen.refl _
        · exact stepAdj_window_ge (sl₁ := sl1) hret_hi k (by simp only [List.length_singleton]; omega) (.pass j h1 h2)
    | vertLeft k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertLeft j hsk hj)
      · by_cases hk2 : k.val = u.length
        · have hle : k.castSucc.val ≤ u.length := by simp only [Fin.val_castSucc]; omega
          have hgt : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
          dsimp only [ret]; simp only [hle, hgt, ↓reduceDIte]
          have heq : (⟨k.castSucc.val, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_castSucc] at this ⊢; omega⟩ :
              Fin ((u ++ [] ++ v).length + 1)) =
              ⟨k.succ.val - 1, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_succ] at this ⊢; omega⟩ := by
            apply Fin.ext; simp [hk2]
          rw [heq]; exact Relation.EqvGen.refl _
        · exact stepAdj_window_ge hret_hi k (by simp only [List.length_singleton]; omega) (.vertLeft j hsk hj)
    | vertRight k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertRight j hsk hj)
      · by_cases hk2 : k.val = u.length
        · have hle : k.castSucc.val ≤ u.length := by simp only [Fin.val_castSucc]; omega
          have hgt : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
          dsimp only [ret]; simp only [hle, hgt, ↓reduceDIte]
          have heq : (⟨k.castSucc.val, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_castSucc] at this ⊢; omega⟩ :
              Fin ((u ++ [] ++ v).length + 1)) =
              ⟨k.succ.val - 1, by have := k.isLt; simp only [List.length_append, List.length_nil, List.length_singleton, Fin.val_succ] at this ⊢; omega⟩ := by
            apply Fin.ext; simp [hk2]
          rw [heq]; exact Relation.EqvGen.refl _
        · exact stepAdj_window_ge hret_hi k (by simp only [List.length_singleton]; omega) (.vertRight j hsk hj)
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cup j₁ j₂ hsk h1 h2)
      · have hk2 : k.val ≠ u.length := by
          intro hkeq
          have hmid := joinState_mid u [g] v se sl1 k (by omega) (by simp only [List.length_singleton]; omega)
          rw [hmid] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_singleton]; omega) (.cup j₁ j₂ hsk h1 h2)
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cap j₁ j₂ hsk h1 h2)
      · have hk2 : k.val ≠ u.length := by
          intro hkeq
          have hmid := joinState_mid u [g] v se sl1 k (by omega) (by simp only [List.length_singleton]; omega)
          rw [hmid] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_singleton]; omega) (.cap j₁ j₂ hsk h1 h2)

/-- Dropping a `false` step at the first of two consecutive crossings. -/
private lemma numLoops_drop_two_left (n : ℕ) (u v : List (ℕ × Bool)) (g₁ g₂ : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) (b : Bool) :
    numLoops n (u ++ [g₁, g₂] ++ v)
      (joinState u [g₁, g₂] v se (fun k => if k.val = 0 then false else b)) =
    numLoops n (u ++ [g₂] ++ v) (joinState u [g₂] v se (fun _ => b)) := by
  let se' : Fin (u ++ g₂ :: v).length → Bool := fun k =>
    if h1 : k.val < u.length then se ⟨k.val, by simp; omega⟩
    else if h2 : k.val = u.length then b
    else se ⟨k.val - 1, by have := k.isLt; simp only [List.length_append, List.length_cons] at this ⊢; omega⟩
  have h1 : numLoops n (u ++ [g₁, g₂] ++ v)
      (joinState u [g₁, g₂] v se (fun k => if k.val = 0 then false else b)) =
      numLoops n (u ++ [g₁] ++ (g₂ :: v)) (joinState u [g₁] (g₂ :: v) se' (fun _ => false)) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
    · by_cases hlt : k.val < u.length
      · rw [joinState_lt _ _ _ _ _ _ hlt, joinState_lt _ _ _ _ _ _ (by simp [hlt])]
        simp [se', hlt]
      · by_cases heq : k.val = u.length
        · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
            joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
          simp [heq]
        · by_cases heq1 : k.val = u.length + 1
          · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
              joinState_ge _ _ _ _ _ _ (by simp; omega)]
            have hne0 : k.val - u.length ≠ 0 := by omega
            have hnotlt : ¬ (k.val - 1 < u.length) := by omega
            have heq' : k.val - 1 = u.length := by omega
            simp [se', hne0, heq']
          · rw [joinState_ge _ _ _ _ _ _ (by simp; omega),
              joinState_ge _ _ _ _ _ _ (by simp; omega)]
            have hnotlt : ¬ (k.val - 1 < u.length) := by omega
            have hne' : k.val - 1 ≠ u.length := by omega
            simp only [se', Fin.val_cast, List.length_singleton, hnotlt, ↓reduceDIte, hne']
            congr 1
  rw [h1, numLoops_insert_false]
  refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
  · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · by_cases hlt : k.val < u.length
    · rw [joinState_lt _ _ _ _ _ _ (by simp [hlt])]
      simp [se', hlt]
    · by_cases heq : k.val = u.length
      · rw [joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
        simp [se', heq]
      · rw [joinState_ge _ _ _ _ _ _ (by simp; omega)]
        simp only [se', hlt, ↓reduceDIte, heq]
        rfl

/-- Dropping a `false` step at the second of two consecutive crossings. -/
private lemma numLoops_drop_two_right (n : ℕ) (u v : List (ℕ × Bool)) (g₁ g₂ : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) (b : Bool) :
    numLoops n (u ++ [g₁, g₂] ++ v)
      (joinState u [g₁, g₂] v se (fun k => if k.val = 0 then b else false)) =
    numLoops n (u ++ [g₁] ++ v) (joinState u [g₁] v se (fun _ => b)) := by
  let se' : Fin ((u ++ [g₁]) ++ v).length → Bool := joinState u [g₁] v se (fun _ => b)
  have h1 : numLoops n (u ++ [g₁, g₂] ++ v)
      (joinState u [g₁, g₂] v se (fun k => if k.val = 0 then b else false)) =
      numLoops n ((u ++ [g₁]) ++ [g₂] ++ v) (joinState (u ++ [g₁]) [g₂] v se' (fun _ => false)) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
    · by_cases hlt : k.val < u.length
      · rw [joinState_lt _ _ _ _ _ _ hlt, joinState_lt _ _ _ _ _ _ (by simp; omega)]
        show se ⟨k.val, _⟩ = joinState u [g₁] v se (fun _ => b) ⟨k.val, _⟩
        rw [joinState_lt _ _ _ _ _ _ (by dsimp; omega)]
      · by_cases heq : k.val = u.length
        · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
            joinState_lt _ _ _ _ _ _ (by simp; omega)]
          show (if k.val - u.length = 0 then b else false) = joinState u [g₁] v se (fun _ => b) ⟨k.val, _⟩
          rw [joinState_mid _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
          simp [heq]
        · by_cases heq1 : k.val = u.length + 1
          · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
              joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
            have hne0 : k.val - u.length ≠ 0 := by omega
            simp [hne0]
          · rw [joinState_ge _ _ _ _ _ _ (by simp; omega),
              joinState_ge _ _ _ _ _ _ (by simp; omega)]
            show se ⟨k.val - 2, _⟩ = joinState u [g₁] v se (fun _ => b) ⟨k.val - 1, _⟩
            rw [joinState_ge _ _ _ _ _ _ (by dsimp; omega)]
            congr 1
  rw [h1, numLoops_insert_false]

/-- Atomic Lemma 2: Two consecutive `true` (cup-cap) steps at the same index `i` add exactly one
isolated loop compared to a single `true` step at `i`. -/
private lemma numLoops_dup_cupcap (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (hi : i + 1 < n)
    (se : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(i, true), (i, true)] ++ v) (joinState u [(i, true), (i, true)] v se (fun _ => true)) =
      numLoops n (u ++ [(i, true)] ++ v) (joinState u [(i, true)] v se (fun _ => true)) + 1 := by
  unfold numLoops
  let iso : Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1) × Fin n → Prop :=
    fun ⟨t, j⟩ => t.val = u.length + 1 ∧ (j.val = i ∨ j.val = i + 1)
  let b₀ : Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1) × Fin n :=
    (⟨u.length + 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, ⟨i, by omega⟩)
  let emb : Fin ((u ++ [(i, true)] ++ v).length + 1) × Fin n →
      Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      (if t.val ≤ u.length then
        ⟨t.val, by have := t.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩
      else
        ⟨t.val + 1, by have := t.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, j)
  let ret : Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1) × Fin n →
      Fin ((u ++ [(i, true)] ++ v).length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      (if h : t.val ≤ u.length then
        ⟨t.val, by have := t.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩
      else if h2 : t.val = u.length + 1 then
        ⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
      else
        ⟨t.val - 1, by have := t.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, j)
  have hget2_at : ∀ (k : Fin (u ++ [(i, true), (i, true)] ++ v).length),
      (k.val = u.length ∨ k.val = u.length + 1) →
      ((u ++ [(i, true), (i, true)] ++ v).get k).1 = i := by
    intro k hk
    rw [list_get_append_mid_center u [(i, true), (i, true)] v k (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega)]
    rcases hk with hk | hk
    · have : k.val - u.length = 0 := by omega
      simp [this]
    · have : k.val - u.length = 1 := by omega
      simp [this]
  have hs2_at : ∀ (k : Fin (u ++ [(i, true), (i, true)] ++ v).length),
      (k.val = u.length ∨ k.val = u.length + 1) →
      joinState u [(i, true), (i, true)] v se (fun _ => true) k = true := by
    intro k hk
    rw [joinState_mid u [(i, true), (i, true)] v se _ k (by omega)
      (by simp only [List.length_cons, List.length_nil]; omega)]
  have hget1_at : ∀ (k : Fin (u ++ [(i, true)] ++ v).length),
      k.val = u.length → ((u ++ [(i, true)] ++ v).get k).1 = i := by
    intro k hk
    rw [list_get_append_mid_center u [(i, true)] v k (by omega) (by simp only [List.length_singleton]; omega)]
    have : k.val - u.length = 0 := by omega
    simp [this]
  have hs1_at : ∀ (k : Fin (u ++ [(i, true)] ++ v).length),
      k.val = u.length → joinState u [(i, true)] v se (fun _ => true) k = true := by
    intro k hk
    rw [joinState_mid u [(i, true)] v se _ k (by omega) (by simp only [List.length_singleton]; omega)]
  have hemb_lo : ∀ (t : Fin ((u ++ [(i, true)] ++ v).length + 1)) (j : Fin n) (ht : t.val ≤ u.length),
      emb (t, j) = (⟨t.val, by simp only [List.length_append]; omega⟩, j) := by
    intro t j ht; simp [emb, ht]
  have hemb_hi : ∀ (t : Fin ((u ++ [(i, true)] ++ v).length + 1)) (j : Fin n)
      (ht : u.length + [(i, true)].length ≤ t.val),
      emb (t, j) = (⟨t.val - [(i, true)].length + [(i, true), (i, true)].length, by
        have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j) := by
    intro t j ht
    have hnot : ¬ t.val ≤ u.length := by simp only [List.length_singleton] at ht; omega
    simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp only [List.length_cons, List.length_nil]; omega
  have hret_lo : ∀ (t : Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1)) (j : Fin n) (ht : t.val ≤ u.length),
      ret (t, j) = (⟨t.val, by simp only [List.length_append]; omega⟩, j) := by
    intro t j ht; simp [ret, ht]
  have hret_hi : ∀ (t : Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1)) (j : Fin n)
      (ht : u.length + [(i, true), (i, true)].length ≤ t.val),
      ret (t, j) = (⟨t.val - [(i, true), (i, true)].length + [(i, true)].length, by
        have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j) := by
    intro t j ht
    have hnot1 : ¬ t.val ≤ u.length := by simp only [List.length_cons, List.length_nil] at ht; omega
    have hnot2 : t.val ≠ u.length + 1 := by simp only [List.length_cons, List.length_nil] at ht; omega
    simp only [ret, hnot1, hnot2, ↓reduceDIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp only [List.length_cons, List.length_nil]; omega
  refine card_quot_add_isolated iso b₀ ⟨rfl, Or.inl rfl⟩ ?_ ?_ emb ret ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, j⟩ ⟨ht, hj | hj⟩
    · have : (t, j) = b₀ := Prod.ext (Fin.ext ht) (Fin.ext hj)
      rw [this]; exact Relation.EqvGen.refl _
    · let k0 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
        ⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
      have ht' : t = k0.succ := by apply Fin.ext; simp [k0, ht]
      rw [ht']
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
        (StateAdj.cap k0 ⟨i, by omega⟩ j (hs2_at k0 (Or.inl rfl))
          (by rw [hget2_at k0 (Or.inl rfl)]) (by rw [hget2_at k0 (Or.inl rfl)]; exact hj)))
  · intro b₁ b₂ h
    cases h with
    | pass k j h1 h2 =>
      by_cases hk : k.val = u.length ∨ k.val = u.length + 1
      · rw [hget2_at k hk] at h1 h2
        simp only [iso, Fin.val_castSucc, Fin.val_succ]; omega
      · simp only [iso, Fin.val_castSucc, Fin.val_succ]; omega
    | vertLeft k j hsk _ =>
      have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
        rw [hs2_at k hk] at hsk; exact Bool.noConfusion hsk
      simp only [iso, Fin.val_castSucc, Fin.val_succ]; omega
    | vertRight k j hsk _ =>
      have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
        rw [hs2_at k hk] at hsk; exact Bool.noConfusion hsk
      simp only [iso, Fin.val_castSucc, Fin.val_succ]; omega
    | cup k j₁ j₂ _ h1 h2 =>
      by_cases hk : k.val = u.length + 1
      · rw [hget2_at k (Or.inr hk)] at h1 h2
        simp only [iso, Fin.val_castSucc, hk, h1, h2]; tauto
      · simp only [iso, Fin.val_castSucc]; omega
    | cap k j₁ j₂ _ h1 h2 =>
      by_cases hk : k.val = u.length
      · rw [hget2_at k (Or.inl hk)] at h1 h2
        simp only [iso, Fin.val_succ, hk, h1, h2]; tauto
      · simp only [iso, Fin.val_succ]; omega
    | close j =>
      simp only [iso]
      have h1 : 0 ≠ u.length + 1 := by omega
      have h2 : (u ++ [(i, true), (i, true)] ++ v).length ≠ u.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      tauto
  · rintro ⟨t, j⟩
    dsimp only [emb, iso]
    by_cases h : t.val ≤ u.length
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  · rintro ⟨t, j⟩
    dsimp only [emb, ret]
    by_cases h : t.val ≤ u.length
    · simp [h]
    · have h1 : ¬ t.val + 1 ≤ u.length := by omega
      have h2 : t.val + 1 ≠ u.length + 1 := by omega
      simp only [h, ↓reduceIte, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true]
      apply Fin.ext; simp
  · rintro ⟨t, j⟩ hni
    dsimp only [emb, ret]
    by_cases h1 : t.val ≤ u.length
    · simp only [h1, ↓reduceDIte, ↓reduceIte]; exact Relation.EqvGen.refl _
    · by_cases h2 : t.val = u.length + 1
      · have hret : ret (t, j) = (⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩, j) := by
          simp [ret, h2]
        have hemb : emb (ret (t, j)) = (⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, j) := by
          rw [hret]; simp [emb]
        change Relation.EqvGen _ (emb (ret (t, j))) (t, j)
        rw [hemb]
        have hj : j.val ≠ i ∧ j.val ≠ i + 1 := by
          simp only [iso, h2, true_and, not_or] at hni; exact hni
        let k0 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
          ⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
        have ht' : t = k0.succ := by apply Fin.ext; simp [k0, h2]
        rw [ht']
        exact Relation.EqvGen.rel _ _ (StateAdj.pass k0 j
          (by rw [hget2_at k0 (Or.inl rfl)]; exact hj.1)
          (by rw [hget2_at k0 (Or.inl rfl)]; exact hj.2))
      · have h3 : ¬ t.val - 1 ≤ u.length := by omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        have heq : (⟨t.val - 1 + 1, by have := t.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩ :
            Fin ((u ++ [(i, true), (i, true)] ++ v).length + 1)) = t := by apply Fin.ext; dsimp; omega
        rw [heq]; exact Relation.EqvGen.refl _
  · intro a₁ a₂ h
    cases h with
    | close j =>
      have h0 : emb (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [emb]
      have hL : emb (⟨(u ++ [(i, true)] ++ v).length, Nat.lt_succ_self _⟩, j) =
          (⟨(u ++ [(i, true), (i, true)] ++ v).length, Nat.lt_succ_self _⟩, j) := by
        have hnot : ¬ (u ++ [(i, true)] ++ v).length ≤ u.length := by
          simp only [List.length_append, List.length_singleton]; omega
        simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
    | pass k j h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := fun _ => true) hemb_lo k hk1 (.pass j h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1_at k hk2] at h1 h2
          let k0 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
            ⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          let k1 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
            ⟨u.length + 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          have he1 : emb (k.castSucc, j) = (k0.castSucc, j) := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k0]
          have he2 : emb (k.succ, j) = (k1.succ, j) := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k1, hk2]
          rw [he1, he2]
          exact Relation.EqvGen.trans _ (k0.succ, j) _
            (Relation.EqvGen.rel _ _ (StateAdj.pass k0 j
              (by rw [hget2_at k0 (Or.inl rfl)]; exact h1) (by rw [hget2_at k0 (Or.inl rfl)]; exact h2)))
            (Relation.EqvGen.rel _ _ (StateAdj.pass k1 j
              (by rw [hget2_at k1 (Or.inr rfl)]; exact h1) (by rw [hget2_at k1 (Or.inr rfl)]; exact h2)))
        · exact stepAdj_window_ge (sl₁ := fun _ => true) hemb_hi k (by simp only [List.length_singleton]; omega) (.pass j h1 h2)
    | vertLeft k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.vertLeft j hsk hj)
      · have hk2 : k.val ≠ u.length := fun hk => by
          rw [hs1_at k hk] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.vertLeft j hsk hj)
    | vertRight k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.vertRight j hsk hj)
      · have hk2 : k.val ≠ u.length := fun hk => by
          rw [hs1_at k hk] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.vertRight j hsk hj)
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.cup j₁ j₂ hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1_at k hk2] at h1 h2
          let k0 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
            ⟨u.length, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          have he1 : emb (k.castSucc, j₁) = (k0.castSucc, j₁) := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k0]
          have he2 : emb (k.castSucc, j₂) = (k0.castSucc, j₂) := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k0]
          rw [he1, he2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cup k0 j₁ j₂ (hs2_at k0 (Or.inl rfl))
            (by rw [hget2_at k0 (Or.inl rfl)]; exact h1) (by rw [hget2_at k0 (Or.inl rfl)]; exact h2))
        · exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.cup j₁ j₂ hsk h1 h2)
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.cap j₁ j₂ hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1_at k hk2] at h1 h2
          let k1 : Fin (u ++ [(i, true), (i, true)] ++ v).length :=
            ⟨u.length + 1, by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
          have he1 : emb (k.succ, j₁) = (k1.succ, j₁) := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k1, hk2]
          have he2 : emb (k.succ, j₂) = (k1.succ, j₂) := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k1, hk2]
          rw [he1, he2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cap k1 j₁ j₂ (hs2_at k1 (Or.inr rfl))
            (by rw [hget2_at k1 (Or.inr rfl)]; exact h1) (by rw [hget2_at k1 (Or.inr rfl)]; exact h2))
        · exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.cap j₁ j₂ hsk h1 h2)
  · intro b₁ b₂ hni1 _ h
    cases h with
    | close j =>
      have h0 : ret (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [ret]
      have hL : ret (⟨(u ++ [(i, true), (i, true)] ++ v).length, Nat.lt_succ_self _⟩, j) =
          (⟨(u ++ [(i, true)] ++ v).length, Nat.lt_succ_self _⟩, j) := by
        have hnot1 : ¬ (u ++ [(i, true), (i, true)] ++ v).length ≤ u.length := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        have hnot2 : (u ++ [(i, true), (i, true)] ++ v).length ≠ u.length + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
        simp only [ret, hnot1, hnot2, ↓reduceDIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
    | pass k j h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := fun _ => true) hret_lo k hk1 (.pass j h1 h2)
      · by_cases hk2 : k.val = u.length
        · have hr1 : ret (k.castSucc, j) = (⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩, j) := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte]
          have hr2 : ret (k.succ, j) = (⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩, j) := by
            have heq1 : k.succ.val = u.length + 1 := by simp [hk2]
            simp only [ret, heq1, Nat.not_succ_le_self, ↓reduceDIte]
          rw [hr1, hr2]; exact Relation.EqvGen.refl _
        · by_cases hk3 : k.val = u.length + 1
          · rw [hget2_at k (Or.inr hk3)] at h1 h2
            let k10 : Fin (u ++ [(i, true)] ++ v).length :=
              ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩
            have hr1 : ret (k.castSucc, j) = (k10.castSucc, j) := by
              simp only [ret, Fin.val_castSucc, hk3, Nat.not_succ_le_self, ↓reduceDIte, Prod.mk.injEq, and_true]
              apply Fin.ext; simp [k10]
            have hr2 : ret (k.succ, j) = (k10.succ, j) := by
              have hnot1 : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
              have hnot2 : k.succ.val ≠ u.length + 1 := by simp only [Fin.val_succ]; omega
              simp only [ret, hnot1, hnot2, ↓reduceDIte, Prod.mk.injEq, and_true]
              apply Fin.ext; simp [k10, hk3]
            rw [hr1, hr2]
            exact Relation.EqvGen.rel _ _ (StateAdj.pass k10 j
              (by rw [hget1_at k10 rfl]; exact h1) (by rw [hget1_at k10 rfl]; exact h2))
          · exact stepAdj_window_ge (sl₁ := fun _ => true) hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.pass j h1 h2)
    | vertLeft k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertLeft j hsk hj)
      · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
          rw [hs2_at k hk] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertLeft j hsk hj)
    | vertRight k j hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertRight j hsk hj)
      · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
          rw [hs2_at k hk] at hsk; exact Bool.noConfusion hsk
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertRight j hsk hj)
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cup j₁ j₂ hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget2_at k (Or.inl hk2)] at h1 h2
          let k10 : Fin (u ++ [(i, true)] ++ v).length :=
            ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩
          have hr1 : ret (k.castSucc, j₁) = (k10.castSucc, j₁) := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k10]
          have hr2 : ret (k.castSucc, j₂) = (k10.castSucc, j₂) := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k10]
          rw [hr1, hr2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cup k10 j₁ j₂ (hs1_at k10 rfl)
            (by rw [hget1_at k10 rfl]; exact h1) (by rw [hget1_at k10 rfl]; exact h2))
        · by_cases hk3 : k.val = u.length + 1
          · exfalso
            rw [hget2_at k (Or.inr hk3)] at h1
            exact hni1 ⟨by simp [hk3], Or.inl h1⟩
          · exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cup j₁ j₂ hsk h1 h2)
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cap j₁ j₂ hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · exfalso
          rw [hget2_at k (Or.inl hk2)] at h1
          exact hni1 ⟨by simp [hk2], Or.inl h1⟩
        · by_cases hk3 : k.val = u.length + 1
          · rw [hget2_at k (Or.inr hk3)] at h1 h2
            let k10 : Fin (u ++ [(i, true)] ++ v).length :=
              ⟨u.length, by simp only [List.length_append, List.length_singleton]; omega⟩
            have hr1 : ret (k.succ, j₁) = (k10.succ, j₁) := by
              have hnot1 : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
              have hnot2 : k.succ.val ≠ u.length + 1 := by simp only [Fin.val_succ]; omega
              simp only [ret, hnot1, hnot2, ↓reduceDIte, Prod.mk.injEq, and_true]
              apply Fin.ext; simp [k10, hk3]
            have hr2 : ret (k.succ, j₂) = (k10.succ, j₂) := by
              have hnot1 : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
              have hnot2 : k.succ.val ≠ u.length + 1 := by simp only [Fin.val_succ]; omega
              simp only [ret, hnot1, hnot2, ↓reduceDIte, Prod.mk.injEq, and_true]
              apply Fin.ext; simp [k10, hk3]
            rw [hr1, hr2]
            exact Relation.EqvGen.rel _ _ (StateAdj.cap k10 j₁ j₂ (hs1_at k10 rfl)
              (by rw [hget1_at k10 rfl]; exact h1) (by rw [hget1_at k10 rfl]; exact h2))
          · exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cap j₁ j₂ hsk h1 h2)

/-- Helper: replacing crossing signs in the middle window does not change `numLoops`. -/
private lemma numLoops_replace_mid_signs (n : ℕ) (u v : List (ℕ × Bool))
    (m₁ m₂ : List (ℕ × Bool)) (hlen : m₁.length = m₂.length)
    (hidx : ∀ r : Fin m₁.length, (m₁.get r).1 = (m₂.get (r.cast hlen)).1)
    (se : Fin (u ++ v).length → Bool)
    (sl₁ : Fin m₁.length → Bool) (sl₂ : Fin m₂.length → Bool)
    (hsl : ∀ r : Fin m₁.length, sl₁ r = sl₂ (r.cast hlen)) :
    numLoops n (u ++ m₁ ++ v) (joinState u m₁ v se sl₁) =
      numLoops n (u ++ m₂ ++ v) (joinState u m₂ v se sl₂) := by
  refine numLoops_congr_idx (by simp [hlen]) (fun k => ?_) _ _ (fun k => ?_)
  · by_cases h1 : k.val < u.length
    · rw [list_get_append_mid_left u m₁ v k h1, list_get_append_mid_left u m₂ v _ (by simp [h1])]
      rfl
    · by_cases h2 : k.val < u.length + m₁.length
      · rw [list_get_append_mid_center u m₁ v k (by omega) h2,
          list_get_append_mid_center u m₂ v _ (by simp; omega) (by simp; omega)]
        exact hidx ⟨k.val - u.length, by omega⟩
      · rw [list_get_append_mid_right u m₁ v k (by omega),
          list_get_append_mid_right u m₂ v _ (by simp; omega)]
        congr 2; apply Fin.ext; simp [hlen]
  · by_cases h1 : k.val < u.length
    · rw [joinState_lt u m₁ v se sl₁ k h1, joinState_lt u m₂ v se sl₂ _ (by simp [h1])]
      rfl
    · by_cases h2 : k.val < u.length + m₁.length
      · rw [joinState_mid u m₁ v se sl₁ k (by omega) h2,
          joinState_mid u m₂ v se sl₂ _ (by simp; omega) (by simp; omega)]
        exact hsl ⟨k.val - u.length, by omega⟩
      · rw [joinState_ge u m₁ v se sl₁ k (by omega),
          joinState_ge u m₂ v se sl₂ _ (by simp; omega)]
        congr 1; apply Fin.ext; simp [hlen]

/-- Part 1a: Reidemeister II invariance of `kauffmanBracket`. -/
private lemma kauffman_r2 (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool)
    (hvalid : ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v)) :
    kauffmanBracket n (u ++ (i, pos) :: (i, !pos) :: v) = kauffmanBracket n (u ++ v) := by
  have hi : i + 1 < n := hvalid (i, pos) (by simp)
  have hmid : u ++ (i, pos) :: (i, !pos) :: v = u ++ [(i, pos), (i, !pos)] ++ v := by simp
  rw [hmid, kauffmanBracket_split]
  unfold kauffmanBracket
  refine Finset.sum_congr rfl fun se _ => ?_
  let e2 : (Fin ([(i, pos), (i, !pos)] : List (ℕ × Bool)).length → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
      invFun := fun p k => if k.val = 0 then p.1 else p.2
      left_inv := fun f => by funext k; fin_cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b⟩; rfl }
  have hsum2 :
      ∑ sl : Fin ([(i, pos), (i, !pos)] : List (ℕ × Bool)).length → Bool,
        stateWeight [(i, pos), (i, !pos)] sl *
          loopVal ^ numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
            (joinState u [(i, pos), (i, !pos)] v se sl) =
      ∑ p : Bool × Bool,
        stateWeight [(i, pos), (i, !pos)] (e2.symm p) *
          loopVal ^ numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
            (joinState u [(i, pos), (i, !pos)] v se (e2.symm p)) := by
    refine Fintype.sum_equiv e2 _ _ fun sl => ?_
    have h := e2.left_inv sl
    exact congrArg (fun x => stateWeight _ x * loopVal ^ numLoops _ _ (joinState _ _ _ _ x)) h.symm
  rw [hsum2, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hwt : ∀ a b : Bool,
      stateWeight [(i, pos), (i, !pos)] (e2.symm (a, b)) =
        stateGenWeight (i, pos) a * stateGenWeight (i, !pos) b := by
    intro a b
    rw [stateWeight_eq_prod]
    change ∏ k : Fin 2, stateGenWeight ([(i, pos), (i, !pos)].get k) (e2.symm (a, b) k) = _
    rw [Fin.prod_univ_two]; rfl
  rw [hwt false false, hwt false true, hwt true false, hwt true true]
  have h00 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (e2.symm (false, false))) = numLoops n (u ++ v) se := by
    calc
      numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
          (joinState u [(i, pos), (i, !pos)] v se (e2.symm (false, false)))
          = numLoops n (u ++ [(i, !pos)] ++ v) (joinState u [(i, !pos)] v se (fun _ => false)) :=
        numLoops_drop_two_left n u v (i, pos) (i, !pos) se false
      _ = numLoops n (u ++ v) se := numLoops_insert_false n u v (i, !pos) se
  let c := numLoops n (u ++ [(i, true)] ++ v) (joinState u [(i, true)] v se (fun _ => true))
  have h01 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (e2.symm (false, true))) = c := by
    calc
      numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
          (joinState u [(i, pos), (i, !pos)] v se (e2.symm (false, true)))
          = numLoops n (u ++ [(i, !pos)] ++ v) (joinState u [(i, !pos)] v se (fun _ => true)) :=
        numLoops_drop_two_left n u v (i, pos) (i, !pos) se true
      _ = c := numLoops_replace_mid_signs n u v [(i, !pos)] [(i, true)] rfl
        (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have h10 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (e2.symm (true, false))) = c := by
    calc
      numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
          (joinState u [(i, pos), (i, !pos)] v se (e2.symm (true, false)))
          = numLoops n (u ++ [(i, pos)] ++ v) (joinState u [(i, pos)] v se (fun _ => true)) :=
        numLoops_drop_two_right n u v (i, pos) (i, !pos) se true
      _ = c := numLoops_replace_mid_signs n u v [(i, pos)] [(i, true)] rfl
        (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have h11 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (e2.symm (true, true))) = c + 1 := by
    calc
      numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
          (joinState u [(i, pos), (i, !pos)] v se (e2.symm (true, true)))
          = numLoops n (u ++ [(i, true), (i, true)] ++ v)
              (joinState u [(i, true), (i, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, pos), (i, !pos)] [(i, true), (i, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = c + 1 := numLoops_dup_cupcap n u v i hi se
  rw [h00, h01, h10, h11, pow_succ]
  cases pos
  · simp only [stateGenWeight, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [T_neg_one_mul_one, T_one_mul_neg_one, T_neg_one_mul_neg_one, T_one_mul_one]
    have hcalc : (1 : LaurentPolynomial ℤ) * (loopVal ^ c * loopVal) + T 2 * loopVal ^ c +
        (T (-2) * loopVal ^ c + 1 * loopVal ^ numLoops n (u ++ v) se) =
        loopVal ^ numLoops n (u ++ v) se + (T 2 + T (-2) + loopVal) * loopVal ^ c := by ring
    rw [hcalc, loopVal_r2, zero_mul, add_zero]
  · simp only [stateGenWeight, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [T_one_mul_neg_one, T_neg_one_mul_one, T_one_mul_one, T_neg_one_mul_neg_one]
    have hcalc : (1 : LaurentPolynomial ℤ) * (loopVal ^ c * loopVal) + T (-2) * loopVal ^ c +
        (T 2 * loopVal ^ c + 1 * loopVal ^ numLoops n (u ++ v) se) =
        loopVal ^ numLoops n (u ++ v) se + (T 2 + T (-2) + loopVal) * loopVal ^ c := by ring
    rw [hcalc, loopVal_r2, zero_mul, add_zero]


-- ============================================================================
-- Section 4b: Far Commutativity, Reidemeister III, Markov I, and Markov II
-- ============================================================================

/-- Directed homomorphism for commuting two far cup-cap steps `i` and `j` (`i + 2 ≤ j ∨ j + 2 ≤ i`). -/
private lemma far_cupcap_hom (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ)
    (hfar : i + 2 ≤ j ∨ j + 2 ≤ i)
    (se : Fin (u ++ v).length → Bool) :
    let w₁ := u ++ [(i, true), (j, true)] ++ v
    let w₂ := u ++ [(j, true), (i, true)] ++ v
    let s₁ := joinState u [(i, true), (j, true)] v se (fun _ => true)
    let s₂ := joinState u [(j, true), (i, true)] v se (fun _ => true)
    let f : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n :=
      fun ⟨t, s⟩ =>
        (if t.val = u.length + 1 then
          if s.val = i ∨ s.val = i + 1 then
            ⟨u.length + 2, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
          else
            ⟨u.length, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
        else
          ⟨t.val, by have := t.isLt; simp only [w₁, w₂, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
    (∀ a b, StateAdj n w₁ s₁ a b → Relation.EqvGen (StateAdj n w₂ s₂) (f a) (f b)) := by
  intro w₁ w₂ s₁ s₂ f
  have hget1_0 : ∀ k : Fin w₁.length, k.val = u.length → (w₁.get k).1 = i := by
    intro k hk
    rw [list_get_append_mid_center u [(i, true), (j, true)] v k (by omega) (by simp; omega)]
    simp [hk]
  have hget1_1 : ∀ k : Fin w₁.length, k.val = u.length + 1 → (w₁.get k).1 = j := by
    intro k hk
    rw [list_get_append_mid_center u [(i, true), (j, true)] v k (by omega) (by simp; omega)]
    have : k.val - u.length = 1 := by omega
    simp [this]
  have hget2_0 : ∀ k : Fin w₂.length, k.val = u.length → (w₂.get k).1 = j := by
    intro k hk
    rw [list_get_append_mid_center u [(j, true), (i, true)] v k (by omega) (by simp; omega)]
    simp [hk]
  have hget2_1 : ∀ k : Fin w₂.length, k.val = u.length + 1 → (w₂.get k).1 = i := by
    intro k hk
    rw [list_get_append_mid_center u [(j, true), (i, true)] v k (by omega) (by simp; omega)]
    have : k.val - u.length = 1 := by omega
    simp [this]
  have hs1_at : ∀ k : Fin w₁.length, k.val = u.length ∨ k.val = u.length + 1 → s₁ k = true := by
    intro k hk
    exact joinState_mid u [(i, true), (j, true)] v se (fun _ => true) k (by omega) (by simp; omega)
  have hs2_at : ∀ k : Fin w₂.length, k.val = u.length ∨ k.val = u.length + 1 → s₂ k = true := by
    intro k hk
    exact joinState_mid u [(j, true), (i, true)] v se (fun _ => true) k (by omega) (by simp; omega)
  have hf_lo : ∀ (t : Fin (w₁.length + 1)) (s : Fin n) (ht : t.val ≤ u.length),
      f (t, s) = (⟨t.val, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
    intro t s ht
    have hne : t.val ≠ u.length + 1 := by omega
    simp [f, hne]
  have hf_hi : ∀ (t : Fin (w₁.length + 1)) (s : Fin n)
      (ht : u.length + ([(i, true), (j, true)] : List (ℕ × Bool)).length ≤ t.val),
      f (t, s) = (⟨t.val - ([(i, true), (j, true)] : List (ℕ × Bool)).length +
        ([(j, true), (i, true)] : List (ℕ × Bool)).length, by
          have := t.isLt; simp only [w₁, w₂, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s) := by
    intro t s ht
    have hne : t.val ≠ u.length + 1 := by simp only [List.length_cons, List.length_nil] at ht; omega
    simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp only [List.length_cons, List.length_nil] at ht ⊢; omega
  let k20 : Fin w₂.length := ⟨u.length, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
  let k21 : Fin w₂.length := ⟨u.length + 1, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
  intro a b h
  cases h with
  | close s =>
    have h0 : f (⟨0, Nat.zero_lt_succ _⟩, s) = (⟨0, Nat.zero_lt_succ _⟩, s) := by simp [f]
    have hL : f (⟨w₁.length, Nat.lt_succ_self _⟩, s) = (⟨w₂.length, Nat.lt_succ_self _⟩, s) := by
      have hne : w₁.length ≠ u.length + 1 := by
        simp only [w₁, List.length_append, List.length_cons, List.length_nil]; omega
      simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]
      apply Fin.ext; simp only [w₁, w₂, List.length_append, List.length_cons, List.length_nil]
    rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close s)
  | pass k s h1 h2 =>
    by_cases hk1 : k.val < u.length
    · exact stepAdj_window_lt (sl₁ := fun _ => true) hf_lo k hk1 (.pass s h1 h2)
    · by_cases hk2 : k.val = u.length
      · rw [hget1_0 k hk2] at h1 h2
        have hnoti : ¬ (s.val = i ∨ s.val = i + 1) := by omega
        have hf1 : f (k.castSucc, s) = (⟨u.length, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          have hne : k.castSucc.val ≠ u.length + 1 := by simp [hk2]
          simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [hk2]
        have hf2 : f (k.succ, s) = (⟨u.length, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          have heq : k.succ.val = u.length + 1 := by simp [hk2]
          simp only [f, heq, ↓reduceIte, hnoti]
        rw [hf1, hf2]; exact Relation.EqvGen.refl _
      · by_cases hk3 : k.val = u.length + 1
        · rw [hget1_1 k hk3] at h1 h2
          by_cases hsi : s.val = i ∨ s.val = i + 1
          · have hf1 : f (k.castSucc, s) = (⟨u.length + 2, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
              have heq : k.castSucc.val = u.length + 1 := by simp [hk3]
              simp only [f, heq, ↓reduceIte, hsi]
            have hf2 : f (k.succ, s) = (⟨u.length + 2, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
              have hne : k.succ.val ≠ u.length + 1 := by simp [hk3]
              simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [hk3]
            rw [hf1, hf2]; exact Relation.EqvGen.refl _
          · have hf1 : f (k.castSucc, s) = (k20.castSucc, s) := by
              have heq : k.castSucc.val = u.length + 1 := by simp [hk3]
              simp only [f, heq, ↓reduceIte, hsi, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k20]
            have hf2 : f (k.succ, s) = (k21.succ, s) := by
              have hne : k.succ.val ≠ u.length + 1 := by simp [hk3]
              simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k21, hk3]
            rw [hf1, hf2]
            have hnoti1 : s.val ≠ i := fun h => hsi (Or.inl h)
            have hnoti2 : s.val ≠ i + 1 := fun h => hsi (Or.inr h)
            exact Relation.EqvGen.trans _ (k20.succ, s) _
              (Relation.EqvGen.rel _ _ (StateAdj.pass k20 s
                (by rw [hget2_0 k20 rfl]; exact h1) (by rw [hget2_0 k20 rfl]; exact h2)))
              (Relation.EqvGen.rel _ _ (StateAdj.pass k21 s
                (by rw [hget2_1 k21 rfl]; exact hnoti1) (by rw [hget2_1 k21 rfl]; exact hnoti2)))
        · exact stepAdj_window_ge (sl₁ := fun _ => true) hf_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.pass s h1 h2)
  | vertLeft k s hsk hj =>
    by_cases hk1 : k.val < u.length
    · exact stepAdj_window_lt hf_lo k hk1 (.vertLeft s hsk hj)
    · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
        rw [hs1_at k hk] at hsk; exact Bool.noConfusion hsk
      exact stepAdj_window_ge hf_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertLeft s hsk hj)
  | vertRight k s hsk hj =>
    by_cases hk1 : k.val < u.length
    · exact stepAdj_window_lt hf_lo k hk1 (.vertRight s hsk hj)
    · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1) := fun hk => by
        rw [hs1_at k hk] at hsk; exact Bool.noConfusion hsk
      exact stepAdj_window_ge hf_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertRight s hsk hj)
  | cup k s₁' s₂' hsk h1 h2 =>
    by_cases hk1 : k.val < u.length
    · exact stepAdj_window_lt hf_lo k hk1 (.cup s₁' s₂' hsk h1 h2)
    · by_cases hk2 : k.val = u.length
      · rw [hget1_0 k hk2] at h1 h2
        have hf1 : f (k.castSucc, s₁') = (k20.castSucc, s₁') := by
          have hne : k.castSucc.val ≠ u.length + 1 := by simp [hk2]
          simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k20, hk2]
        have hf2 : f (k.castSucc, s₂') = (k20.castSucc, s₂') := by
          have hne : k.castSucc.val ≠ u.length + 1 := by simp [hk2]
          simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k20, hk2]
        rw [hf1, hf2]
        have hj1 : s₁'.val ≠ j ∧ s₁'.val ≠ j + 1 := by omega
        have hj2 : s₂'.val ≠ j ∧ s₂'.val ≠ j + 1 := by omega
        exact Relation.EqvGen.trans _ (k20.succ, s₁') _
          (Relation.EqvGen.rel _ _ (StateAdj.pass k20 s₁'
            (by rw [hget2_0 k20 rfl]; exact hj1.1) (by rw [hget2_0 k20 rfl]; exact hj1.2)))
          (Relation.EqvGen.trans _ (k20.succ, s₂') _
            (Relation.EqvGen.rel _ _ (StateAdj.cup k21 s₁' s₂' (hs2_at k21 (Or.inr rfl))
              (by rw [hget2_1 k21 rfl]; exact h1) (by rw [hget2_1 k21 rfl]; exact h2)))
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.pass k20 s₂'
              (by rw [hget2_0 k20 rfl]; exact hj2.1) (by rw [hget2_0 k20 rfl]; exact hj2.2)))))
      · by_cases hk3 : k.val = u.length + 1
        · rw [hget1_1 k hk3] at h1 h2
          have hnot1 : ¬ (s₁'.val = i ∨ s₁'.val = i + 1) := by omega
          have hnot2 : ¬ (s₂'.val = i ∨ s₂'.val = i + 1) := by omega
          have hf1 : f (k.castSucc, s₁') = (k20.castSucc, s₁') := by
            have heq : k.castSucc.val = u.length + 1 := by simp [hk3]
            simp only [f, heq, ↓reduceIte, hnot1, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k20]
          have hf2 : f (k.castSucc, s₂') = (k20.castSucc, s₂') := by
            have heq : k.castSucc.val = u.length + 1 := by simp [hk3]
            simp only [f, heq, ↓reduceIte, hnot2, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k20]
          rw [hf1, hf2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cup k20 s₁' s₂' (hs2_at k20 (Or.inl rfl))
            (by rw [hget2_0 k20 rfl]; exact h1) (by rw [hget2_0 k20 rfl]; exact h2))
        · exact stepAdj_window_ge hf_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cup s₁' s₂' hsk h1 h2)
  | cap k s₁' s₂' hsk h1 h2 =>
    by_cases hk1 : k.val < u.length
    · exact stepAdj_window_lt hf_lo k hk1 (.cap s₁' s₂' hsk h1 h2)
    · by_cases hk2 : k.val = u.length
      · rw [hget1_0 k hk2] at h1 h2
        have hsi1 : s₁'.val = i ∨ s₁'.val = i + 1 := Or.inl h1
        have hsi2 : s₂'.val = i ∨ s₂'.val = i + 1 := Or.inr h2
        have hf1 : f (k.succ, s₁') = (k21.succ, s₁') := by
          have heq : k.succ.val = u.length + 1 := by simp [hk2]
          simp only [f, heq, ↓reduceIte, hsi1, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k21]
        have hf2 : f (k.succ, s₂') = (k21.succ, s₂') := by
          have heq : k.succ.val = u.length + 1 := by simp [hk2]
          simp only [f, heq, ↓reduceIte, hsi2, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k21]
        rw [hf1, hf2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cap k21 s₁' s₂' (hs2_at k21 (Or.inr rfl))
          (by rw [hget2_1 k21 rfl]; exact h1) (by rw [hget2_1 k21 rfl]; exact h2))
      · by_cases hk3 : k.val = u.length + 1
        · rw [hget1_1 k hk3] at h1 h2
          have hf1 : f (k.succ, s₁') = (k21.succ, s₁') := by
            have hne : k.succ.val ≠ u.length + 1 := by simp [hk3]
            simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k21, hk3]
          have hf2 : f (k.succ, s₂') = (k21.succ, s₂') := by
            have hne : k.succ.val ≠ u.length + 1 := by simp [hk3]
            simp only [f, hne, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k21, hk3]
          rw [hf1, hf2]
          have hi1 : s₁'.val ≠ i ∧ s₁'.val ≠ i + 1 := by omega
          have hi2 : s₂'.val ≠ i ∧ s₂'.val ≠ i + 1 := by omega
          exact Relation.EqvGen.trans _ (k21.castSucc, s₁') _
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.pass k21 s₁'
              (by rw [hget2_1 k21 rfl]; exact hi1.1) (by rw [hget2_1 k21 rfl]; exact hi1.2))))
            (Relation.EqvGen.trans _ (k21.castSucc, s₂') _
              (Relation.EqvGen.rel _ _ (StateAdj.cap k20 s₁' s₂' (hs2_at k20 (Or.inl rfl))
                (by rw [hget2_0 k20 rfl]; exact h1) (by rw [hget2_0 k20 rfl]; exact h2)))
              (Relation.EqvGen.rel _ _ (StateAdj.pass k21 s₂'
                (by rw [hget2_1 k21 rfl]; exact hi2.1) (by rw [hget2_1 k21 rfl]; exact hi2.2))))
        · exact stepAdj_window_ge hf_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cap s₁' s₂' hsk h1 h2)

/-- Atomic Lemma 3: Commuting two far cup-cap steps preserves `numLoops`. -/
private lemma numLoops_far_cupcap (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ)
    (hfar : i + 2 ≤ j) (se : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(i, true), (j, true)] ++ v)
      (joinState u [(i, true), (j, true)] v se (fun _ => true)) =
    numLoops n (u ++ [(j, true), (i, true)] ++ v)
      (joinState u [(j, true), (i, true)] v se (fun _ => true)) := by
  unfold numLoops
  let w₁ := u ++ [(i, true), (j, true)] ++ v
  let w₂ := u ++ [(j, true), (i, true)] ++ v
  let s₁ := joinState u [(i, true), (j, true)] v se (fun _ => true)
  let s₂ := joinState u [(j, true), (i, true)] v se (fun _ => true)
  let f₁₂ : Fin (w₁.length + 1) × Fin n → Fin (w₂.length + 1) × Fin n :=
    fun ⟨t, s⟩ =>
      (if t.val = u.length + 1 then
        if s.val = i ∨ s.val = i + 1 then
          ⟨u.length + 2, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
        else
          ⟨u.length, by simp only [w₂, List.length_append, List.length_cons, List.length_nil]; omega⟩
      else
        ⟨t.val, by have := t.isLt; simp only [w₁, w₂, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
  let f₂₁ : Fin (w₂.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n :=
    fun ⟨t, s⟩ =>
      (if t.val = u.length + 1 then
        if s.val = j ∨ s.val = j + 1 then
          ⟨u.length + 2, by simp only [w₁, List.length_append, List.length_cons, List.length_nil]; omega⟩
        else
          ⟨u.length, by simp only [w₁, List.length_append, List.length_cons, List.length_nil]; omega⟩
      else
        ⟨t.val, by have := t.isLt; simp only [w₁, w₂, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
  have hinv : ∀ (a b : ℕ) (hab : a + 2 ≤ b ∨ b + 2 ≤ a)
      (t : Fin ((u ++ [(a, true), (b, true)] ++ v).length + 1)) (s : Fin n),
      let wa := u ++ [(a, true), (b, true)] ++ v
      let wb := u ++ [(b, true), (a, true)] ++ v
      let sa := joinState u [(a, true), (b, true)] v se (fun _ => true)
      let fa : Fin (wa.length + 1) × Fin n → Fin (wb.length + 1) × Fin n :=
        fun ⟨t, s⟩ =>
          (if t.val = u.length + 1 then
            if s.val = a ∨ s.val = a + 1 then
              ⟨u.length + 2, by simp only [wb, List.length_append, List.length_cons, List.length_nil]; omega⟩
            else
              ⟨u.length, by simp only [wb, List.length_append, List.length_cons, List.length_nil]; omega⟩
          else
            ⟨t.val, by have := t.isLt; simp only [wa, wb, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
      let fb : Fin (wb.length + 1) × Fin n → Fin (wa.length + 1) × Fin n :=
        fun ⟨t, s⟩ =>
          (if t.val = u.length + 1 then
            if s.val = b ∨ s.val = b + 1 then
              ⟨u.length + 2, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩
            else
              ⟨u.length, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩
          else
            ⟨t.val, by have := t.isLt; simp only [wa, wb, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
      Relation.EqvGen (StateAdj n wa sa) (fb (fa (t, s))) (t, s) := by
    intro a b hab t s wa wb sa fa fb
    by_cases ht : t.val = u.length + 1
    · by_cases hsa : s.val = a ∨ s.val = a + 1
      · have hfa : fa (t, s) = (⟨u.length + 2, by simp only [wb, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          simp [fa, ht, hsa]
        have hfb : fb (fa (t, s)) = (⟨u.length + 2, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          rw [hfa]; simp [fb]
        rw [hfb]
        let k1 : Fin wa.length := ⟨u.length + 1, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩
        have hget : (wa.get k1).1 = b := by
          rw [list_get_append_mid_center u [(a, true), (b, true)] v k1 (by dsimp [k1]; omega) (by dsimp [k1]; simp)]
          have : k1.val - u.length = 1 := by simp [k1]
          simp [this]
        have ht1 : t = k1.castSucc := by apply Fin.ext; simp [k1, ht]
        have ht2 : (⟨u.length + 2, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩ : Fin (wa.length + 1)) = k1.succ := by
          apply Fin.ext; simp [k1]
        rw [ht1, ht2]
        exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.pass k1 s
          (by rw [hget]; omega) (by rw [hget]; omega)))
      · have hfa : fa (t, s) = (⟨u.length, by simp only [wb, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          simp [fa, ht, hsa]
        have hfb : fb (fa (t, s)) = (⟨u.length, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
          rw [hfa]; simp [fb]
        rw [hfb]
        let k0 : Fin wa.length := ⟨u.length, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩
        have hget : (wa.get k0).1 = a := by
          rw [list_get_append_mid_center u [(a, true), (b, true)] v k0 (by dsimp [k0]; omega) (by dsimp [k0]; simp)]
          simp [k0]
        have ht1 : t = k0.succ := by apply Fin.ext; simp [k0, ht]
        have ht0 : (⟨u.length, by simp only [wa, List.length_append, List.length_cons, List.length_nil]; omega⟩ : Fin (wa.length + 1)) = k0.castSucc := by
          apply Fin.ext; simp [k0]
        rw [ht1, ht0]
        exact Relation.EqvGen.rel _ _ (StateAdj.pass k0 s
          (by rw [hget]; omega) (by rw [hget]; omega))
    · have hfb : fb (fa (t, s)) = (t, s) := by
        simp only [fa, fb, ht, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; rfl
      rw [hfb]; exact Relation.EqvGen.refl _
  exact card_quot_of_retract f₁₂ f₂₁
    (fun ⟨t, s⟩ => hinv i j (Or.inl hfar) t s)
    (fun ⟨t, s⟩ => hinv j i (Or.inr hfar) t s)
    (far_cupcap_hom n u v i j (Or.inl hfar) se)
    (far_cupcap_hom n u v j i (Or.inr hfar) se)

/-- Fast 4-term expansion of a sum over `Fin 2 → Bool`. -/
private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (g₁ g₂ : ℕ × Bool)
    (f : (Fin ([g₁, g₂] : List (ℕ × Bool)).length → Bool) → α) :
    ∑ sl : Fin ([g₁, g₂] : List (ℕ × Bool)).length → Bool, f sl =
      (f (fun k => if k.val = 0 then true else true) +
       f (fun k => if k.val = 0 then true else false)) +
      (f (fun k => if k.val = 0 then false else true) +
       f (fun k => if k.val = 0 then false else false)) := by
  let e : (Fin ([g₁, g₂] : List (ℕ × Bool)).length → Bool) ≃ Bool × Bool :=
    { toFun := fun s => (s ⟨0, by simp⟩, s ⟨1, by simp⟩)
      invFun := fun p k => if k.val = 0 then p.1 else p.2
      left_inv := fun s => by funext k; fin_cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b⟩; rfl }
  rw [Fintype.sum_equiv e _ (fun p => f (e.symm p)) (fun s => congrArg f (e.left_inv s).symm)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

/-- Part 1b: Far commutativity of `kauffmanBracket`. -/
private lemma kauffman_far_comm (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool)
    (hfar : i + 2 ≤ j) :
    kauffmanBracket n (u ++ (i, p₁) :: (j, p₂) :: v) =
      kauffmanBracket n (u ++ (j, p₂) :: (i, p₁) :: v) := by
  have hmid1 : u ++ (i, p₁) :: (j, p₂) :: v = u ++ [(i, p₁), (j, p₂)] ++ v := by simp
  have hmid2 : u ++ (j, p₂) :: (i, p₁) :: v = u ++ [(j, p₂), (i, p₁)] ++ v := by simp
  rw [hmid1, hmid2, kauffmanBracket_split, kauffmanBracket_split]
  refine Finset.sum_congr rfl fun se _ => ?_
  refine congrArg (stateWeight (u ++ v) se * ·) ?_
  rw [sum_fin2_bool (i, p₁) (j, p₂), sum_fin2_bool (j, p₂) (i, p₁)]
  have hwt : ∀ (g₁ g₂ : ℕ × Bool) (a b : Bool),
      stateWeight [g₁, g₂] (fun k => if k.val = 0 then a else b) =
        stateGenWeight g₁ a * stateGenWeight g₂ b := by
    intro g₁ g₂ a b; rw [stateWeight_eq_prod]
    change ∏ k : Fin 2, stateGenWeight ([g₁, g₂].get k) (if k.val = 0 then a else b) = _
    rw [Fin.prod_univ_two]; rfl
  simp only [hwt]
  have h00_1 : numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v)
      (joinState u [(i, p₁), (j, p₂)] v se (fun k => if k.val = 0 then false else false)) =
      numLoops n (u ++ v) se := by
    rw [numLoops_drop_two_left n u v (i, p₁) (j, p₂) se false, numLoops_insert_false]
  have h00_2 : numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v)
      (joinState u [(j, p₂), (i, p₁)] v se (fun k => if k.val = 0 then false else false)) =
      numLoops n (u ++ v) se := by
    rw [numLoops_drop_two_left n u v (j, p₂) (i, p₁) se false, numLoops_insert_false]
  have h01_1 : numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v)
      (joinState u [(i, p₁), (j, p₂)] v se (fun k => if k.val = 0 then false else true)) =
      numLoops n (u ++ [(j, p₂)] ++ v) (joinState u [(j, p₂)] v se (fun _ => true)) :=
    numLoops_drop_two_left n u v (i, p₁) (j, p₂) se true
  have h10_2 : numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v)
      (joinState u [(j, p₂), (i, p₁)] v se (fun k => if k.val = 0 then true else false)) =
      numLoops n (u ++ [(j, p₂)] ++ v) (joinState u [(j, p₂)] v se (fun _ => true)) :=
    numLoops_drop_two_right n u v (j, p₂) (i, p₁) se true
  have h10_1 : numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v)
      (joinState u [(i, p₁), (j, p₂)] v se (fun k => if k.val = 0 then true else false)) =
      numLoops n (u ++ [(i, p₁)] ++ v) (joinState u [(i, p₁)] v se (fun _ => true)) :=
    numLoops_drop_two_right n u v (i, p₁) (j, p₂) se true
  have h01_2 : numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v)
      (joinState u [(j, p₂), (i, p₁)] v se (fun k => if k.val = 0 then false else true)) =
      numLoops n (u ++ [(i, p₁)] ++ v) (joinState u [(i, p₁)] v se (fun _ => true)) :=
    numLoops_drop_two_left n u v (j, p₂) (i, p₁) se true
  have h11 : numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v)
      (joinState u [(i, p₁), (j, p₂)] v se (fun k => if k.val = 0 then true else true)) =
      numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v)
        (joinState u [(j, p₂), (i, p₁)] v se (fun k => if k.val = 0 then true else true)) := by
    calc
      numLoops n (u ++ [(i, p₁), (j, p₂)] ++ v)
          (joinState u [(i, p₁), (j, p₂)] v se (fun k => if k.val = 0 then true else true))
          = numLoops n (u ++ [(i, true), (j, true)] ++ v)
              (joinState u [(i, true), (j, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, p₁), (j, p₂)] [(i, true), (j, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = numLoops n (u ++ [(j, true), (i, true)] ++ v)
            (joinState u [(j, true), (i, true)] v se (fun _ => true)) :=
        numLoops_far_cupcap n u v i j hfar se
      _ = numLoops n (u ++ [(j, p₂), (i, p₁)] ++ v)
            (joinState u [(j, p₂), (i, p₁)] v se (fun k => if k.val = 0 then true else true)) :=
        numLoops_replace_mid_signs n u v [(j, true), (i, true)] [(j, p₂), (i, p₁)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
  have halg : ∀ (a1 a0 b1 b0 l00 l01 l10 l11 : LaurentPolynomial ℤ),
      (a1 * b1 * l11 + a1 * b0 * l10) + (a0 * b1 * l01 + a0 * b0 * l00) =
      (b1 * a1 * l11 + b1 * a0 * l01) + (b0 * a1 * l10 + b0 * a0 * l00) := by
    intros; ring
  rw [h00_1, h00_2, h01_1, h10_2, h10_1, h01_2, h11]
  exact halg _ _ _ _ _ _ _ _

/-- Atomic Lemma 4 (Temperley–Lieb `e_a e_b e_a = e_a`): for adjacent indices `a, b` (`b = a + 1` or
`a = b + 1`), three consecutive cup-cap steps `[a, b, a]` have the same `numLoops` as `[a]`. -/
private lemma numLoops_triple_cupcap (n : ℕ) (u v : List (ℕ × Bool)) (a b : ℕ)
    (hadj : b = a + 1 ∨ a = b + 1) (ha : a + 1 < n) (hb : b + 1 < n)
    (se : Fin (u ++ v).length → Bool) :
    numLoops n (u ++ [(a, true), (b, true), (a, true)] ++ v)
      (joinState u [(a, true), (b, true), (a, true)] v se (fun _ => true)) =
    numLoops n (u ++ [(a, true)] ++ v)
      (joinState u [(a, true)] v se (fun _ => true)) := by
  unfold numLoops
  symm
  let w₁ := u ++ [(a, true)] ++ v
  let w₃ := u ++ [(a, true), (b, true), (a, true)] ++ v
  let s₁ := joinState u [(a, true)] v se (fun _ => true)
  let s₃ := joinState u [(a, true), (b, true), (a, true)] v se (fun _ => true)
  let r : Fin n := if h : b = a + 1 then ⟨a + 2, by omega⟩ else ⟨b, by omega⟩
  let p : Fin n := if h : b = a + 1 then ⟨a + 1, by omega⟩ else ⟨a, by omega⟩
  let q : Fin n := if h : b = a + 1 then ⟨a, by omega⟩ else ⟨a + 1, by omega⟩
  have hr_notin_a : r.val ≠ a ∧ r.val ≠ a + 1 := by
    rcases hadj with h | h
    · simp only [r, h, ↓reduceDIte]; omega
    · have hne : b ≠ a + 1 := by omega
      simp only [r, hne, ↓reduceDIte]; omega
  have hq_notin_b : q.val ≠ b ∧ q.val ≠ b + 1 := by
    rcases hadj with h | h
    · simp only [q, h, ↓reduceDIte]; omega
    · have hne : b ≠ a + 1 := by omega
      simp only [q, hne, ↓reduceDIte]; omega
  have ha_pair : (q.val = a ∧ p.val = a + 1) ∨ (p.val = a ∧ q.val = a + 1) := by
    rcases hadj with h | h
    · left; simp [p, q, h]
    · right; have hne : b ≠ a + 1 := by omega
      simp [p, q, hne]
  have hb_pair : (p.val = b ∧ r.val = b + 1) ∨ (r.val = b ∧ p.val = b + 1) := by
    rcases hadj with h | h
    · left; simp [p, r, h]
    · right; have hne : b ≠ a + 1 := by omega
      simp only [p, r, hne, ↓reduceDIte]
      exact ⟨trivial, h⟩
  have hr_eq_b : ∀ s : Fin n, (s.val = b ∨ s.val = b + 1) → s.val ≠ a → s.val ≠ a + 1 → s = r := by
    intro s hs h1 h2; apply Fin.ext
    rcases hadj with h | h
    · simp only [r, h, ↓reduceDIte]; omega
    · have hne : b ≠ a + 1 := by omega
      simp only [r, hne, ↓reduceDIte]; omega
  let emb : Fin (w₁.length + 1) × Fin n → Fin (w₃.length + 1) × Fin n :=
    fun ⟨t, s⟩ =>
      (if t.val ≤ u.length then
        ⟨t.val, by have := t.isLt; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩
      else
        ⟨t.val + 2, by have := t.isLt; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
  let ret : Fin (w₃.length + 1) × Fin n → Fin (w₁.length + 1) × Fin n :=
    fun ⟨t, s⟩ =>
      if h1 : t.val ≤ u.length then
        (⟨t.val, by simp only [w₁, List.length_append, List.length_singleton]; omega⟩, s)
      else if h2 : t.val = u.length + 1 ∨ t.val = u.length + 2 then
        (⟨u.length, by simp only [w₁, List.length_append, List.length_singleton]; omega⟩,
          if s.val = a ∨ s.val = a + 1 then r else s)
      else
        (⟨t.val - 2, by have := t.isLt; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s)
  have hget1 : ∀ k : Fin w₁.length, k.val = u.length → (w₁.get k).1 = a := by
    intro k hk; rw [list_get_append_mid_center u [(a, true)] v k (by omega) (by simp; omega)]; simp
  have hs1_at : ∀ k : Fin w₁.length, k.val = u.length → s₁ k = true := by
    intro k hk; exact joinState_mid u [(a, true)] v se (fun _ => true) k (by omega) (by simp; omega)
  have hget3_0 : ∀ k : Fin w₃.length, k.val = u.length → (w₃.get k).1 = a := by
    intro k hk; rw [list_get_append_mid_center u [(a, true), (b, true), (a, true)] v k (by omega) (by simp; omega)]; simp [hk]
  have hget3_1 : ∀ k : Fin w₃.length, k.val = u.length + 1 → (w₃.get k).1 = b := by
    intro k hk; rw [list_get_append_mid_center u [(a, true), (b, true), (a, true)] v k (by omega) (by simp; omega)]
    have : k.val - u.length = 1 := by omega
    simp [this]
  have hget3_2 : ∀ k : Fin w₃.length, k.val = u.length + 2 → (w₃.get k).1 = a := by
    intro k hk; rw [list_get_append_mid_center u [(a, true), (b, true), (a, true)] v k (by omega) (by simp; omega)]
    have : k.val - u.length = 2 := by omega
    simp [this]
  have hs3_at : ∀ k : Fin w₃.length,
      k.val = u.length ∨ k.val = u.length + 1 ∨ k.val = u.length + 2 → s₃ k = true := by
    intro k hk
    exact joinState_mid u [(a, true), (b, true), (a, true)] v se (fun _ => true) k (by omega) (by simp; omega)
  let k0 : Fin w₃.length := ⟨u.length, by simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega⟩
  let k1 : Fin w₃.length := ⟨u.length + 1, by simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega⟩
  let k2 : Fin w₃.length := ⟨u.length + 2, by simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega⟩
  have hr_01 : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k0.succ, r) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k0 r (by rw [hget3_0 k0 rfl]; exact hr_notin_a.1)
      (by rw [hget3_0 k0 rfl]; exact hr_notin_a.2))
  have h1_pr : Relation.EqvGen (StateAdj n w₃ s₃) (k0.succ, r) (k0.succ, p) := by
    rcases hb_pair with ⟨hp, hr⟩ | ⟨hr, hp⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.cup k1 p r (hs3_at k1 (Or.inr (Or.inl rfl)))
        (by rw [hget3_1 k1 rfl]; exact hp) (by rw [hget3_1 k1 rfl]; exact hr)))
    · exact Relation.EqvGen.rel _ _ (StateAdj.cup k1 r p (hs3_at k1 (Or.inr (Or.inl rfl)))
        (by rw [hget3_1 k1 rfl]; exact hr) (by rw [hget3_1 k1 rfl]; exact hp))
  have h1_pq : Relation.EqvGen (StateAdj n w₃ s₃) (k0.succ, p) (k0.succ, q) := by
    rcases ha_pair with ⟨hq, hp⟩ | ⟨hp, hq⟩
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.cap k0 q p (hs3_at k0 (Or.inl rfl))
        (by rw [hget3_0 k0 rfl]; exact hq) (by rw [hget3_0 k0 rfl]; exact hp)))
    · exact Relation.EqvGen.rel _ _ (StateAdj.cap k0 p q (hs3_at k0 (Or.inl rfl))
        (by rw [hget3_0 k0 rfl]; exact hp) (by rw [hget3_0 k0 rfl]; exact hq))
  have hq_12 : Relation.EqvGen (StateAdj n w₃ s₃) (k0.succ, q) (k1.succ, q) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k1 q (by rw [hget3_1 k1 rfl]; exact hq_notin_b.1)
      (by rw [hget3_1 k1 rfl]; exact hq_notin_b.2))
  have h2_qp : Relation.EqvGen (StateAdj n w₃ s₃) (k1.succ, q) (k1.succ, p) := by
    rcases ha_pair with ⟨hq, hp⟩ | ⟨hp, hq⟩
    · exact Relation.EqvGen.rel _ _ (StateAdj.cup k2 q p (hs3_at k2 (Or.inr (Or.inr rfl)))
        (by rw [hget3_2 k2 rfl]; exact hq) (by rw [hget3_2 k2 rfl]; exact hp))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.cup k2 p q (hs3_at k2 (Or.inr (Or.inr rfl)))
        (by rw [hget3_2 k2 rfl]; exact hp) (by rw [hget3_2 k2 rfl]; exact hq)))
  have h2_pr : Relation.EqvGen (StateAdj n w₃ s₃) (k1.succ, p) (k1.succ, r) := by
    rcases hb_pair with ⟨hp, hr⟩ | ⟨hr, hp⟩
    · exact Relation.EqvGen.rel _ _ (StateAdj.cap k1 p r (hs3_at k1 (Or.inr (Or.inl rfl)))
        (by rw [hget3_1 k1 rfl]; exact hp) (by rw [hget3_1 k1 rfl]; exact hr))
    · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.cap k1 r p (hs3_at k1 (Or.inr (Or.inl rfl)))
        (by rw [hget3_1 k1 rfl]; exact hr) (by rw [hget3_1 k1 rfl]; exact hp)))
  have hr_23 : Relation.EqvGen (StateAdj n w₃ s₃) (k1.succ, r) (k2.succ, r) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k2 r (by rw [hget3_2 k2 rfl]; exact hr_notin_a.1)
      (by rw [hget3_2 k2 rfl]; exact hr_notin_a.2))
  have h1_p : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k0.succ, p) :=
    Relation.EqvGen.trans _ _ _ hr_01 h1_pr
  have h1_q : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k0.succ, q) :=
    Relation.EqvGen.trans _ _ _ h1_p h1_pq
  have h2_q : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k1.succ, q) :=
    Relation.EqvGen.trans _ _ _ h1_q hq_12
  have h2_p : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k1.succ, p) :=
    Relation.EqvGen.trans _ _ _ h2_q h2_qp
  have h2_r : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k1.succ, r) :=
    Relation.EqvGen.trans _ _ _ h2_p h2_pr
  have h3_r : Relation.EqvGen (StateAdj n w₃ s₃) (k0.castSucc, r) (k2.succ, r) :=
    Relation.EqvGen.trans _ _ _ h2_r hr_23
  have hemb_lo : ∀ (t : Fin (w₁.length + 1)) (s : Fin n) (ht : t.val ≤ u.length),
      emb (t, s) = (⟨t.val, by simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega⟩, s) := by
    intro t s ht; simp [emb, ht]
  have hemb_hi : ∀ (t : Fin (w₁.length + 1)) (s : Fin n) (ht : u.length + ([(a, true)] : List (ℕ × Bool)).length ≤ t.val),
      emb (t, s) = (⟨t.val - ([(a, true)] : List (ℕ × Bool)).length +
        ([(a, true), (b, true), (a, true)] : List (ℕ × Bool)).length, by
          have := t.isLt; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s) := by
    intro t s ht
    have hnot : ¬ t.val ≤ u.length := by simp only [List.length_singleton] at ht; omega
    simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp only [List.length_cons, List.length_nil] at ht ⊢; omega
  have hret_lo : ∀ (t : Fin (w₃.length + 1)) (s : Fin n) (ht : t.val ≤ u.length),
      ret (t, s) = (⟨t.val, by simp only [w₁, List.length_append, List.length_singleton]; omega⟩, s) := by
    intro t s ht; simp [ret, ht]
  have hret_hi : ∀ (t : Fin (w₃.length + 1)) (s : Fin n)
      (ht : u.length + ([(a, true), (b, true), (a, true)] : List (ℕ × Bool)).length ≤ t.val),
      ret (t, s) = (⟨t.val - ([(a, true), (b, true), (a, true)] : List (ℕ × Bool)).length +
        ([(a, true)] : List (ℕ × Bool)).length, by
          have := t.isLt; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩, s) := by
    intro t s ht
    have h1 : ¬ t.val ≤ u.length := by simp only [List.length_cons, List.length_nil] at ht; omega
    have h2 : ¬ (t.val = u.length + 1 ∨ t.val = u.length + 2) := by simp only [List.length_cons, List.length_nil] at ht; omega
    simp only [ret, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true]
    apply Fin.ext; simp only [List.length_cons, List.length_nil] at ht ⊢; omega
  refine card_quot_of_retract emb ret ?_ ?_ ?_ ?_
  · rintro ⟨t, s⟩
    by_cases ht : t.val ≤ u.length
    · have : ret (emb (t, s)) = (t, s) := by simp [emb, ret, ht]
      rw [this]; exact Relation.EqvGen.refl _
    · have h1 : ¬ t.val + 2 ≤ u.length := by omega
      have h2 : ¬ (t.val + 2 = u.length + 1 ∨ t.val + 2 = u.length + 2) := by omega
      have : ret (emb (t, s)) = (t, s) := by
        simp only [emb, ret, ht, ↓reduceIte, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp
      rw [this]; exact Relation.EqvGen.refl _
  · rintro ⟨t, s⟩
    by_cases h1 : t.val ≤ u.length
    · have : emb (ret (t, s)) = (t, s) := by simp [emb, ret, h1]
      rw [this]; exact Relation.EqvGen.refl _
    · by_cases h2 : t.val = u.length + 1 ∨ t.val = u.length + 2
      · have hemb : emb (ret (t, s)) = (k0.castSucc, if s.val = a ∨ s.val = a + 1 then r else s) := by
          simp only [ret, h1, h2, ↓reduceDIte, emb, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]
          apply Fin.ext; simp [k0]
        rw [hemb]
        by_cases hsa : s.val = a ∨ s.val = a + 1
        · simp only [hsa, ↓reduceIte]
          have hspq : s = q ∨ s = p := by
            rcases ha_pair with ⟨hq, hp⟩ | ⟨hp, hq⟩
            · rcases hsa with h | h
              · left; exact Fin.ext (by omega)
              · right; exact Fin.ext (by omega)
            · rcases hsa with h | h
              · right; exact Fin.ext (by omega)
              · left; exact Fin.ext (by omega)
          rcases h2 with ht1 | ht2
          · have ht' : t = k0.succ := by apply Fin.ext; simp [k0, ht1]
            rw [ht']; rcases hspq with rfl | rfl; exact h1_q; exact h1_p
          · have ht' : t = k1.succ := by apply Fin.ext; simp [k1, ht2]
            rw [ht']; rcases hspq with rfl | rfl; exact h2_q; exact h2_p
        · simp only [hsa, ↓reduceIte]
          by_cases hsb : s.val = b ∨ s.val = b + 1
          · have hsr : s = r := hr_eq_b s hsb (fun h => hsa (Or.inl h)) (fun h => hsa (Or.inr h))
            rw [hsr]
            rcases h2 with ht1 | ht2
            · have ht' : t = k0.succ := by apply Fin.ext; simp [k0, ht1]
              rw [ht']; exact hr_01
            · have ht' : t = k1.succ := by apply Fin.ext; simp [k1, ht2]
              rw [ht']; exact h2_r
          · have ha1 : s.val ≠ a := fun h => hsa (Or.inl h)
            have ha2 : s.val ≠ a + 1 := fun h => hsa (Or.inr h)
            have hb1 : s.val ≠ b := fun h => hsb (Or.inl h)
            have hb2 : s.val ≠ b + 1 := fun h => hsb (Or.inr h)
            rcases h2 with ht1 | ht2
            · have ht' : t = k0.succ := by apply Fin.ext; simp [k0, ht1]
              rw [ht']
              exact Relation.EqvGen.rel _ _ (StateAdj.pass k0 s
                (by rw [hget3_0 k0 rfl]; exact ha1) (by rw [hget3_0 k0 rfl]; exact ha2))
            · have ht' : t = k1.succ := by apply Fin.ext; simp [k1, ht2]
              rw [ht']
              exact Relation.EqvGen.trans _ (k0.succ, s) _
                (Relation.EqvGen.rel _ _ (StateAdj.pass k0 s
                  (by rw [hget3_0 k0 rfl]; exact ha1) (by rw [hget3_0 k0 rfl]; exact ha2)))
                (Relation.EqvGen.rel _ _ (StateAdj.pass k1 s
                  (by rw [hget3_1 k1 rfl]; exact hb1) (by rw [hget3_1 k1 rfl]; exact hb2)))
      · have h3 : ¬ t.val - 2 ≤ u.length := by omega
        have : emb (ret (t, s)) = (t, s) := by
          simp only [ret, h1, h2, ↓reduceDIte, emb, h3, ↓reduceIte, Prod.mk.injEq, and_true]
          apply Fin.ext; dsimp; omega
        rw [this]; exact Relation.EqvGen.refl _
  · intro x y h
    cases h with
    | close s =>
      have h0 : emb (⟨0, Nat.zero_lt_succ _⟩, s) = (⟨0, Nat.zero_lt_succ _⟩, s) := by simp [emb]
      have hL : emb (⟨w₁.length, Nat.lt_succ_self _⟩, s) = (⟨w₃.length, Nat.lt_succ_self _⟩, s) := by
        have hnot : ¬ w₁.length ≤ u.length := by simp only [w₁, List.length_append, List.length_singleton]; omega
        simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil]; omega
      rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close s)
    | pass k s h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := fun _ => true) hemb_lo k hk1 (.pass s h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1 k hk2] at h1 h2
          have he1 : emb (k.castSucc, s) = (k0.castSucc, s) := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k0]
          have he2 : emb (k.succ, s) = (k2.succ, s) := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]
            apply Fin.ext; simp [k2, hk2]
          rw [he1, he2]
          by_cases hsb : s.val = b ∨ s.val = b + 1
          · have hsr : s = r := hr_eq_b s hsb h1 h2
            rw [hsr]; exact h3_r
          · have hb1 : s.val ≠ b := fun h => hsb (Or.inl h)
            have hb2 : s.val ≠ b + 1 := fun h => hsb (Or.inr h)
            exact Relation.EqvGen.trans _ (k0.succ, s) _
              (Relation.EqvGen.rel _ _ (StateAdj.pass k0 s
                (by rw [hget3_0 k0 rfl]; exact h1) (by rw [hget3_0 k0 rfl]; exact h2)))
              (Relation.EqvGen.trans _ (k1.succ, s) _
                (Relation.EqvGen.rel _ _ (StateAdj.pass k1 s
                  (by rw [hget3_1 k1 rfl]; exact hb1) (by rw [hget3_1 k1 rfl]; exact hb2)))
                (Relation.EqvGen.rel _ _ (StateAdj.pass k2 s
                  (by rw [hget3_2 k2 rfl]; exact h1) (by rw [hget3_2 k2 rfl]; exact h2))))
        · exact stepAdj_window_ge (sl₁ := fun _ => true) hemb_hi k (by simp only [List.length_singleton]; omega) (.pass s h1 h2)
    | vertLeft k s hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.vertLeft s hsk hj)
      · have hk2 : k.val ≠ u.length := fun hk => Bool.noConfusion ((hs1_at k hk).symm.trans hsk)
        exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.vertLeft s hsk hj)
    | vertRight k s hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.vertRight s hsk hj)
      · have hk2 : k.val ≠ u.length := fun hk => Bool.noConfusion ((hs1_at k hk).symm.trans hsk)
        exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.vertRight s hsk hj)
    | cup k s₁' s₂' hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.cup s₁' s₂' hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1 k hk2] at h1 h2
          have he1 : emb (k.castSucc, s₁') = (k0.castSucc, s₁') := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k0]
          have he2 : emb (k.castSucc, s₂') = (k0.castSucc, s₂') := by
            simp only [emb, Fin.val_castSucc, hk2, le_refl, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k0]
          rw [he1, he2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cup k0 s₁' s₂' (hs3_at k0 (Or.inl rfl))
            (by rw [hget3_0 k0 rfl]; exact h1) (by rw [hget3_0 k0 rfl]; exact h2))
        · exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.cup s₁' s₂' hsk h1 h2)
    | cap k s₁' s₂' hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hemb_lo k hk1 (.cap s₁' s₂' hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget1 k hk2] at h1 h2
          have he1 : emb (k.succ, s₁') = (k2.succ, s₁') := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k2, hk2]
          have he2 : emb (k.succ, s₂') = (k2.succ, s₂') := by
            have hnot : ¬ k.succ.val ≤ u.length := by simp only [Fin.val_succ]; omega
            simp only [emb, hnot, ↓reduceIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k2, hk2]
          rw [he1, he2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cap k2 s₁' s₂' (hs3_at k2 (Or.inr (Or.inr rfl)))
            (by rw [hget3_2 k2 rfl]; exact h1) (by rw [hget3_2 k2 rfl]; exact h2))
        · exact stepAdj_window_ge hemb_hi k (by simp only [List.length_singleton]; omega) (.cap s₁' s₂' hsk h1 h2)
  · let k10 : Fin w₁.length := ⟨u.length, by simp only [w₁, List.length_append, List.length_singleton]; omega⟩
    have hret_mid : ∀ (t : Fin (w₃.length + 1)) (s : Fin n),
        (t.val = u.length + 1 ∨ t.val = u.length + 2) →
        ret (t, s) = (k10.castSucc, if s.val = a ∨ s.val = a + 1 then r else s) := by
      intro t s ht
      have hnot : ¬ t.val ≤ u.length := by omega
      simp only [ret, hnot, ht, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10]
    intro x y h
    cases h with
    | close s =>
      have h0 : ret (⟨0, Nat.zero_lt_succ _⟩, s) = (⟨0, Nat.zero_lt_succ _⟩, s) := by simp [ret]
      have hL : ret (⟨w₃.length, Nat.lt_succ_self _⟩, s) = (⟨w₁.length, Nat.lt_succ_self _⟩, s) := by
        have h1 : ¬ w₃.length ≤ u.length := by simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega
        have h2 : ¬ (w₃.length = u.length + 1 ∨ w₃.length = u.length + 2) := by
          simp only [w₃, List.length_append, List.length_cons, List.length_nil]; omega
        simp only [ret, h1, h2, ↓reduceDIte, Prod.mk.injEq, and_true]
        apply Fin.ext; simp only [w₁, w₃, List.length_append, List.length_cons, List.length_nil]; omega
      rw [h0, hL]; exact Relation.EqvGen.rel _ _ (StateAdj.close s)
    | pass k s h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt (sl₁ := fun _ => true) hret_lo k hk1 (.pass s h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget3_0 k hk2] at h1 h2
          have hnot : ¬ (s.val = a ∨ s.val = a + 1) := by omega
          have hr1 : ret (k.castSucc, s) = (k10.castSucc, s) := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10]
          have hr2 : ret (k.succ, s) = (k10.castSucc, s) := by
            rw [hret_mid k.succ s (Or.inl (by simp [hk2]))]; simp [hnot]
          rw [hr1, hr2]; exact Relation.EqvGen.refl _
        · by_cases hk3 : k.val = u.length + 1
          · rw [hret_mid k.castSucc s (Or.inl (by simp [hk3])),
                hret_mid k.succ s (Or.inr (by simp [hk3]))]
            exact Relation.EqvGen.refl _
          · by_cases hk4 : k.val = u.length + 2
            · rw [hget3_2 k hk4] at h1 h2
              have hnot : ¬ (s.val = a ∨ s.val = a + 1) := by omega
              have hr1 : ret (k.castSucc, s) = (k10.castSucc, s) := by
                rw [hret_mid k.castSucc s (Or.inr (by simp [hk4]))]; simp [hnot]
              have hr2 : ret (k.succ, s) = (k10.succ, s) := by
                have hle : ¬ k.succ.val ≤ u.length := by simp [hk4]
                have hmid : ¬ (k.succ.val = u.length + 1 ∨ k.succ.val = u.length + 2) := by simp [hk4]
                simp only [ret, hle, hmid, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10, hk4]
              rw [hr1, hr2]
              exact Relation.EqvGen.rel _ _ (StateAdj.pass k10 s
                (by rw [hget1 k10 rfl]; exact h1) (by rw [hget1 k10 rfl]; exact h2))
            · exact stepAdj_window_ge (sl₁ := fun _ => true) hret_hi k
                (by simp only [List.length_cons, List.length_nil]; omega) (.pass s h1 h2)
    | vertLeft k s hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertLeft s hsk hj)
      · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1 ∨ k.val = u.length + 2) := fun hk =>
          Bool.noConfusion ((hs3_at k hk).symm.trans hsk)
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertLeft s hsk hj)
    | vertRight k s hsk hj =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.vertRight s hsk hj)
      · have hne : ¬ (k.val = u.length ∨ k.val = u.length + 1 ∨ k.val = u.length + 2) := fun hk =>
          Bool.noConfusion ((hs3_at k hk).symm.trans hsk)
        exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.vertRight s hsk hj)
    | cup k s₁' s₂' hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cup s₁' s₂' hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget3_0 k hk2] at h1 h2
          have hr1 : ret (k.castSucc, s₁') = (k10.castSucc, s₁') := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10]
          have hr2 : ret (k.castSucc, s₂') = (k10.castSucc, s₂') := by
            simp only [ret, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10]
          rw [hr1, hr2]
          exact Relation.EqvGen.rel _ _ (StateAdj.cup k10 s₁' s₂' (hs1_at k10 rfl)
            (by rw [hget1 k10 rfl]; exact h1) (by rw [hget1 k10 rfl]; exact h2))
        · by_cases hk3 : k.val = u.length + 1
          · rw [hget3_1 k hk3] at h1 h2
            rw [hret_mid k.castSucc s₁' (Or.inl (by simp [hk3])),
                hret_mid k.castSucc s₂' (Or.inl (by simp [hk3]))]
            have heq1 : (if s₁'.val = a ∨ s₁'.val = a + 1 then r else s₁') = r := by
              split_ifs with h
              · rfl
              · exact hr_eq_b s₁' (Or.inl h1) (fun ha' => h (Or.inl ha')) (fun ha' => h (Or.inr ha'))
            have heq2 : (if s₂'.val = a ∨ s₂'.val = a + 1 then r else s₂') = r := by
              split_ifs with h
              · rfl
              · exact hr_eq_b s₂' (Or.inr h2) (fun ha' => h (Or.inl ha')) (fun ha' => h (Or.inr ha'))
            rw [heq1, heq2]; exact Relation.EqvGen.refl _
          · by_cases hk4 : k.val = u.length + 2
            · rw [hget3_2 k hk4] at h1 h2
              rw [hret_mid k.castSucc s₁' (Or.inr (by simp [hk4])),
                  hret_mid k.castSucc s₂' (Or.inr (by simp [hk4]))]
              simp [h1, h2]; exact Relation.EqvGen.refl _
            · exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cup s₁' s₂' hsk h1 h2)
    | cap k s₁' s₂' hsk h1 h2 =>
      by_cases hk1 : k.val < u.length
      · exact stepAdj_window_lt hret_lo k hk1 (.cap s₁' s₂' hsk h1 h2)
      · by_cases hk2 : k.val = u.length
        · rw [hget3_0 k hk2] at h1 h2
          rw [hret_mid k.succ s₁' (Or.inl (by simp [hk2])),
              hret_mid k.succ s₂' (Or.inl (by simp [hk2]))]
          simp [h1, h2]; exact Relation.EqvGen.refl _
        · by_cases hk3 : k.val = u.length + 1
          · rw [hget3_1 k hk3] at h1 h2
            rw [hret_mid k.succ s₁' (Or.inr (by simp [hk3])),
                hret_mid k.succ s₂' (Or.inr (by simp [hk3]))]
            have heq1 : (if s₁'.val = a ∨ s₁'.val = a + 1 then r else s₁') = r := by
              split_ifs with h
              · rfl
              · exact hr_eq_b s₁' (Or.inl h1) (fun ha' => h (Or.inl ha')) (fun ha' => h (Or.inr ha'))
            have heq2 : (if s₂'.val = a ∨ s₂'.val = a + 1 then r else s₂') = r := by
              split_ifs with h
              · rfl
              · exact hr_eq_b s₂' (Or.inr h2) (fun ha' => h (Or.inl ha')) (fun ha' => h (Or.inr ha'))
            rw [heq1, heq2]; exact Relation.EqvGen.refl _
          · by_cases hk4 : k.val = u.length + 2
            · rw [hget3_2 k hk4] at h1 h2
              have hle : ¬ k.succ.val ≤ u.length := by simp [hk4]
              have hmid : ¬ (k.succ.val = u.length + 1 ∨ k.succ.val = u.length + 2) := by simp [hk4]
              have hr1 : ret (k.succ, s₁') = (k10.succ, s₁') := by
                simp only [ret, hle, hmid, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10, hk4]
              have hr2 : ret (k.succ, s₂') = (k10.succ, s₂') := by
                simp only [ret, hle, hmid, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k10, hk4]
              rw [hr1, hr2]
              exact Relation.EqvGen.rel _ _ (StateAdj.cap k10 s₁' s₂' (hs1_at k10 rfl)
                (by rw [hget1 k10 rfl]; exact h1) (by rw [hget1 k10 rfl]; exact h2))
            · exact stepAdj_window_ge hret_hi k (by simp only [List.length_cons, List.length_nil]; omega) (.cap s₁' s₂' hsk h1 h2)
/-- Helper: dropping a `false` step at position 0 of a 3-crossing window. -/
private lemma numLoops_drop_three_0 (n : ℕ) (u v : List (ℕ × Bool)) (g₁ g₂ g₃ : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) (b₂ b₃ : Bool) :
    numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then false else if k.val = 1 then b₂ else b₃)) =
    numLoops n (u ++ [g₂, g₃] ++ v)
      (joinState u [g₂, g₃] v se (fun k => if k.val = 0 then b₂ else b₃)) := by
  let se' : Fin (u ++ g₂ :: g₃ :: v).length → Bool := fun k =>
    if h1 : k.val < u.length then se ⟨k.val, by simp; omega⟩
    else if h2 : k.val = u.length then b₂
    else if h3 : k.val = u.length + 1 then b₃
    else se ⟨k.val - 2, by have := k.isLt; simp only [List.length_append, List.length_cons] at this ⊢; omega⟩
  have h1 : numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then false else if k.val = 1 then b₂ else b₃)) =
      numLoops n (u ++ [g₁] ++ (g₂ :: g₃ :: v)) (joinState u [g₁] (g₂ :: g₃ :: v) se' (fun _ => false)) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
    · by_cases hlt : k.val < u.length
      · rw [joinState_lt _ _ _ _ _ _ hlt, joinState_lt _ _ _ _ _ _ (by simp [hlt])]; simp [se', hlt]
      · by_cases h0 : k.val = u.length
        · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
              joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]; simp [h0]
        · by_cases h1' : k.val = u.length + 1
          · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                joinState_ge _ _ _ _ _ _ (by simp; omega)]
            have ha : k.val - u.length ≠ 0 := by omega
            have hb : k.val - u.length = 1 := by omega
            have hc : k.val - 1 = u.length := by omega
            simp [se', hb, hc]
          · by_cases h2' : k.val = u.length + 2
            · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                  joinState_ge _ _ _ _ _ _ (by simp; omega)]
              have ha : k.val - u.length ≠ 0 := by omega
              have hb : k.val - u.length ≠ 1 := by omega
              have hd : k.val - 1 ≠ u.length := by omega
              have he : k.val - 1 = u.length + 1 := by omega
              simp [se', ha, hb, he]
            · rw [joinState_ge _ _ _ _ _ _ (by simp; omega),
                  joinState_ge _ _ _ _ _ _ (by simp; omega)]
              have hc : ¬ k.val - 1 < u.length := by omega
              have hd : k.val - 1 ≠ u.length := by omega
              have he : k.val - 1 ≠ u.length + 1 := by omega
              simp only [se', Fin.val_cast, List.length_singleton, hc, hd, he, ↓reduceDIte]
              congr 1
  rw [h1, numLoops_insert_false]
  refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
  · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · by_cases hlt : k.val < u.length
    · rw [joinState_lt _ _ _ _ _ _ (by simp [hlt])]; simp [se', hlt]
    · by_cases h0 : k.val = u.length
      · rw [joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]; simp [se', h0]
      · by_cases h1' : k.val = u.length + 1
        · rw [joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
          have ha : k.val - u.length ≠ 0 := by omega
          simp [se', h1']
        · rw [joinState_ge _ _ _ _ _ _ (by simp; omega)]
          simp only [se', hlt, h0, h1', ↓reduceDIte]; rfl

/-- Helper: dropping a `false` step at position 1 of a 3-crossing window. -/
private lemma numLoops_drop_three_1 (n : ℕ) (u v : List (ℕ × Bool)) (g₁ g₂ g₃ : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) (b₁ b₃ : Bool) :
    numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then b₁ else if k.val = 1 then false else b₃)) =
    numLoops n (u ++ [g₁, g₃] ++ v)
      (joinState u [g₁, g₃] v se (fun k => if k.val = 0 then b₁ else b₃)) := by
  let se' : Fin ((u ++ [g₁]) ++ g₃ :: v).length → Bool := fun k =>
    if h1 : k.val < u.length then se ⟨k.val, by simp; omega⟩
    else if h2 : k.val = u.length then b₁
    else if h3 : k.val = u.length + 1 then b₃
    else se ⟨k.val - 2, by have := k.isLt; simp only [List.length_append, List.length_cons, List.length_nil] at this ⊢; omega⟩
  have h1 : numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then b₁ else if k.val = 1 then false else b₃)) =
      numLoops n ((u ++ [g₁]) ++ [g₂] ++ (g₃ :: v)) (joinState (u ++ [g₁]) [g₂] (g₃ :: v) se' (fun _ => false)) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
    · by_cases hlt : k.val < u.length
      · rw [joinState_lt _ _ _ _ _ _ hlt, joinState_lt _ _ _ _ _ _ (by simp; omega)]; simp [se', hlt]
      · by_cases h0 : k.val = u.length
        · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
              joinState_lt _ _ _ _ _ _ (by simp; omega)]; simp [se', h0]
        · by_cases h1' : k.val = u.length + 1
          · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
            have ha : k.val - u.length ≠ 0 := by omega
            have hb : k.val - u.length = 1 := by omega
            simp [hb]
          · by_cases h2' : k.val = u.length + 2
            · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                  joinState_ge _ _ _ _ _ _ (by simp; omega)]
              have ha : k.val - u.length ≠ 0 := by omega
              have hb : k.val - u.length ≠ 1 := by omega
              have hd : k.val - 1 ≠ u.length := by omega
              have he : k.val - 1 = u.length + 1 := by omega
              simp [se', ha, hb, he]
            · rw [joinState_ge _ _ _ _ _ _ (by simp; omega),
                  joinState_ge _ _ _ _ _ _ (by simp; omega)]
              have hc : ¬ k.val - 1 < u.length := by omega
              have hd : k.val - 1 ≠ u.length := by omega
              have he : k.val - 1 ≠ u.length + 1 := by omega
              simp only [se', Fin.val_cast, List.length_singleton, hc, hd, he, ↓reduceDIte]
              congr 1
  rw [h1, numLoops_insert_false]
  refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
  · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
  · by_cases hlt : k.val < u.length
    · rw [joinState_lt _ _ _ _ _ _ (by simp [hlt])]; simp [se', hlt]
    · by_cases h0 : k.val = u.length
      · rw [joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]; simp [se', h0]
      · by_cases h1' : k.val = u.length + 1
        · rw [joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
          have ha : k.val - u.length ≠ 0 := by omega
          simp [se', h1']
        · rw [joinState_ge _ _ _ _ _ _ (by simp; omega)]
          simp only [se', hlt, h0, h1', ↓reduceDIte]; rfl

/-- Helper: dropping a `false` step at position 2 of a 3-crossing window. -/
private lemma numLoops_drop_three_2 (n : ℕ) (u v : List (ℕ × Bool)) (g₁ g₂ g₃ : ℕ × Bool)
    (se : Fin (u ++ v).length → Bool) (b₁ b₂ : Bool) :
    numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then b₁ else if k.val = 1 then b₂ else false)) =
    numLoops n (u ++ [g₁, g₂] ++ v)
      (joinState u [g₁, g₂] v se (fun k => if k.val = 0 then b₁ else b₂)) := by
  let se' : Fin ((u ++ [g₁, g₂]) ++ v).length → Bool :=
    joinState u [g₁, g₂] v se (fun k => if k.val = 0 then b₁ else b₂)
  have h1 : numLoops n (u ++ [g₁, g₂, g₃] ++ v)
      (joinState u [g₁, g₂, g₃] v se (fun k => if k.val = 0 then b₁ else if k.val = 1 then b₂ else false)) =
      numLoops n ((u ++ [g₁, g₂]) ++ [g₃] ++ v) (joinState (u ++ [g₁, g₂]) [g₃] v se' (fun _ => false)) := by
    refine numLoops_congr_idx (by simp) (fun k => ?_) _ _ (fun k => ?_)
    · simp only [List.get_eq_getElem, List.append_assoc, List.cons_append, List.nil_append]; rfl
    · by_cases hlt : k.val < u.length
      · rw [joinState_lt _ _ _ _ _ _ hlt, joinState_lt _ _ _ _ _ _ (by simp; omega)]
        show se ⟨k.val, _⟩ = joinState u [g₁, g₂] v se _ ⟨k.val, _⟩
        rw [joinState_lt _ _ _ _ _ _ (by dsimp; omega)]
      · by_cases h0 : k.val = u.length
        · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
              joinState_lt _ _ _ _ _ _ (by simp; omega)]
          show (if k.val - u.length = 0 then b₁ else _) = joinState u [g₁, g₂] v se _ ⟨k.val, _⟩
          rw [joinState_mid _ _ _ _ _ _ (by dsimp; omega) (by simp only [List.length_cons, List.length_nil]; omega)]
          simp [h0]
        · by_cases h1' : k.val = u.length + 1
          · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                joinState_lt _ _ _ _ _ _ (by simp; omega)]
            show (if k.val - u.length = 0 then b₁ else _) = joinState u [g₁, g₂] v se _ ⟨k.val, _⟩
            rw [joinState_mid _ _ _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
            have ha : k.val - u.length ≠ 0 := by omega
            have hb : k.val - u.length = 1 := by omega
            simp [hb]
          · by_cases h2' : k.val = u.length + 2
            · rw [joinState_mid _ _ _ _ _ _ (by omega) (by simp; omega),
                  joinState_mid _ _ _ _ _ _ (by simp; omega) (by simp; omega)]
              have ha : k.val - u.length ≠ 0 := by omega
              have hb : k.val - u.length ≠ 1 := by omega
              simp [ha, hb]
            · rw [joinState_ge _ _ _ _ _ _ (by simp; omega),
                  joinState_ge _ _ _ _ _ _ (by simp; omega)]
              show se ⟨k.val - 3, _⟩ = joinState u [g₁, g₂] v se _ ⟨k.val - 1, _⟩
              rw [joinState_ge _ _ _ _ _ _ (by dsimp; omega)]
              congr 1
  rw [h1, numLoops_insert_false]

/-- Fast 8-term expansion of a sum over `Fin 3 → Bool`. -/
private lemma sum_fin3_bool {α : Type*} [AddCommMonoid α] (g₁ g₂ g₃ : ℕ × Bool)
    (f : (Fin ([g₁, g₂, g₃] : List (ℕ × Bool)).length → Bool) → α) :
    ∑ sl : Fin ([g₁, g₂, g₃] : List (ℕ × Bool)).length → Bool, f sl =
      ((f (fun k => if k.val = 0 then true else if k.val = 1 then true else true) +
        f (fun k => if k.val = 0 then true else if k.val = 1 then true else false)) +
       (f (fun k => if k.val = 0 then true else if k.val = 1 then false else true) +
        f (fun k => if k.val = 0 then true else if k.val = 1 then false else false))) +
      ((f (fun k => if k.val = 0 then false else if k.val = 1 then true else true) +
        f (fun k => if k.val = 0 then false else if k.val = 1 then true else false)) +
       (f (fun k => if k.val = 0 then false else if k.val = 1 then false else true) +
        f (fun k => if k.val = 0 then false else if k.val = 1 then false else false))) := by
  let e : (Fin ([g₁, g₂, g₃] : List (ℕ × Bool)).length → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun s => (s ⟨0, by simp⟩, s ⟨1, by simp⟩, s ⟨2, by simp⟩)
      invFun := fun p k => if k.val = 0 then p.1 else if k.val = 1 then p.2.1 else p.2.2
      left_inv := fun s => by funext k; fin_cases k <;> rfl
      right_inv := fun p => by rcases p with ⟨a, b, c⟩; rfl }
  rw [Fintype.sum_equiv e _ (fun p => f (e.symm p)) (fun s => congrArg f (e.left_inv s).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- Part 1c: Reidemeister III invariance of `kauffmanBracket`. -/
private lemma kauffman_r3 (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool)
    (hi : i + 2 < n) :
    kauffmanBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) =
      kauffmanBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) := by
  have hmid1 : u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v =
      u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v := by simp
  have hmid2 : u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v =
      u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v := by simp
  rw [hmid1, hmid2, kauffmanBracket_split, kauffmanBracket_split]
  refine Finset.sum_congr rfl fun se _ => ?_
  refine congrArg (stateWeight (u ++ v) se * ·) ?_
  rw [sum_fin3_bool (i, pos) (i + 1, pos) (i, pos),
      sum_fin3_bool (i + 1, pos) (i, pos) (i + 1, pos)]
  have hwt : ∀ (g₁ g₂ g₃ : ℕ × Bool) (a b c : Bool),
      stateWeight [g₁, g₂, g₃] (fun k => if k.val = 0 then a else if k.val = 1 then b else c) =
        stateGenWeight g₁ a * stateGenWeight g₂ b * stateGenWeight g₃ c := by
    intro g₁ g₂ g₃ a b c; rw [stateWeight_eq_prod]
    change ∏ k : Fin 3, stateGenWeight ([g₁, g₂, g₃].get k)
        (if k.val = 0 then a else if k.val = 1 then b else c) = _
    rw [Fin.prod_univ_three]; rfl
  simp only [hwt]
  let c0 := numLoops n (u ++ v) se
  let ci := numLoops n (u ++ [(i, true)] ++ v) (joinState u [(i, true)] v se (fun _ => true))
  let cj := numLoops n (u ++ [(i + 1, true)] ++ v) (joinState u [(i + 1, true)] v se (fun _ => true))
  let cij := numLoops n (u ++ [(i, true), (i + 1, true)] ++ v)
    (joinState u [(i, true), (i + 1, true)] v se (fun _ => true))
  let cji := numLoops n (u ++ [(i + 1, true), (i, true)] ++ v)
    (joinState u [(i + 1, true), (i, true)] v se (fun _ => true))
  have hL000 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then false else false)) = c0 := by
    rw [numLoops_drop_three_0, numLoops_drop_two_left, numLoops_insert_false]
  have hL001 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then false else true)) = ci := by
    rw [numLoops_drop_three_0, numLoops_drop_two_left]
    exact numLoops_replace_mid_signs n u v [(i, pos)] [(i, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hL100 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then false else false)) = ci := by
    rw [numLoops_drop_three_2, numLoops_drop_two_right]
    exact numLoops_replace_mid_signs n u v [(i, pos)] [(i, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hL101 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then false else true)) = ci + 1 := by
    rw [numLoops_drop_three_1]
    calc
      numLoops n (u ++ [(i, pos), (i, pos)] ++ v)
          (joinState u [(i, pos), (i, pos)] v se (fun k => if k.val = 0 then true else true))
          = numLoops n (u ++ [(i, true), (i, true)] ++ v)
              (joinState u [(i, true), (i, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, pos), (i, pos)] [(i, true), (i, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = ci + 1 := numLoops_dup_cupcap n u v i (by omega) se
  have hL111 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then true else true)) = ci := by
    calc
      numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
          (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
            (fun k => if k.val = 0 then true else if k.val = 1 then true else true))
          = numLoops n (u ++ [(i, true), (i + 1, true), (i, true)] ++ v)
              (joinState u [(i, true), (i + 1, true), (i, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, pos), (i + 1, pos), (i, pos)] [(i, true), (i + 1, true), (i, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = ci := numLoops_triple_cupcap n u v i (i + 1) (Or.inl rfl) (by omega) hi se
  have hL010 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then true else false)) = cj := by
    rw [numLoops_drop_three_0, numLoops_drop_two_right]
    exact numLoops_replace_mid_signs n u v [(i + 1, pos)] [(i + 1, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hL011 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then true else true)) = cji := by
    rw [numLoops_drop_three_0]
    exact numLoops_replace_mid_signs n u v [(i + 1, pos), (i, pos)] [(i + 1, true), (i, true)] rfl
      (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
  have hL110 : numLoops n (u ++ [(i, pos), (i + 1, pos), (i, pos)] ++ v)
      (joinState u [(i, pos), (i + 1, pos), (i, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then true else false)) = cij := by
    rw [numLoops_drop_three_2]
    exact numLoops_replace_mid_signs n u v [(i, pos), (i + 1, pos)] [(i, true), (i + 1, true)] rfl
      (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
  have hR000 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then false else false)) = c0 := by
    rw [numLoops_drop_three_0, numLoops_drop_two_left, numLoops_insert_false]
  have hR010 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then true else false)) = ci := by
    rw [numLoops_drop_three_0, numLoops_drop_two_right]
    exact numLoops_replace_mid_signs n u v [(i, pos)] [(i, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hR001 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then false else true)) = cj := by
    rw [numLoops_drop_three_0, numLoops_drop_two_left]
    exact numLoops_replace_mid_signs n u v [(i + 1, pos)] [(i + 1, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hR100 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then false else false)) = cj := by
    rw [numLoops_drop_three_2, numLoops_drop_two_right]
    exact numLoops_replace_mid_signs n u v [(i + 1, pos)] [(i + 1, true)] rfl (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have hR101 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then false else true)) = cj + 1 := by
    rw [numLoops_drop_three_1]
    calc
      numLoops n (u ++ [(i + 1, pos), (i + 1, pos)] ++ v)
          (joinState u [(i + 1, pos), (i + 1, pos)] v se (fun k => if k.val = 0 then true else true))
          = numLoops n (u ++ [(i + 1, true), (i + 1, true)] ++ v)
              (joinState u [(i + 1, true), (i + 1, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i + 1, pos), (i + 1, pos)] [(i + 1, true), (i + 1, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = cj + 1 := numLoops_dup_cupcap n u v (i + 1) hi se
  have hR111 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then true else true)) = cj := by
    calc
      numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
          (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
            (fun k => if k.val = 0 then true else if k.val = 1 then true else true))
          = numLoops n (u ++ [(i + 1, true), (i, true), (i + 1, true)] ++ v)
              (joinState u [(i + 1, true), (i, true), (i + 1, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i + 1, pos), (i, pos), (i + 1, pos)] [(i + 1, true), (i, true), (i + 1, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = cj := numLoops_triple_cupcap n u v (i + 1) i (Or.inr rfl) hi (by omega) se
  have hR011 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then false else if k.val = 1 then true else true)) = cij := by
    rw [numLoops_drop_three_0]
    exact numLoops_replace_mid_signs n u v [(i, pos), (i + 1, pos)] [(i, true), (i + 1, true)] rfl
      (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
  have hR110 : numLoops n (u ++ [(i + 1, pos), (i, pos), (i + 1, pos)] ++ v)
      (joinState u [(i + 1, pos), (i, pos), (i + 1, pos)] v se
        (fun k => if k.val = 0 then true else if k.val = 1 then true else false)) = cji := by
    rw [numLoops_drop_three_2]
    exact numLoops_replace_mid_signs n u v [(i + 1, pos), (i, pos)] [(i + 1, true), (i, true)] rfl
      (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
  have halg : ∀ (x0 x1 x2 x3 x4 : LaurentPolynomial ℤ),
      ((stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) true * x1 +
        stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) false * x3) +
       (stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) true * (x1 * loopVal) +
        stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) false * x1)) +
      ((stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) true * x4 +
        stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) false * x2) +
       (stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) true * x1 +
        stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) false * x0)) =
      ((stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) true * x2 +
        stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) false * x4) +
       (stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) true * (x2 * loopVal) +
        stateGenWeight (i + 1, pos) true * stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) false * x2)) +
      ((stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) true * x3 +
        stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) true * stateGenWeight (i + 1, pos) false * x1) +
       (stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) true * x2 +
        stateGenWeight (i + 1, pos) false * stateGenWeight (i, pos) false * stateGenWeight (i + 1, pos) false * x0)) := by
    intro x0 x1 x2 x3 x4
    have hmul : ∀ a b : ℤ, (T a : LaurentPolynomial ℤ) * T b = T (a + b) := fun a b => by
      rw [← LaurentPolynomial.T_add]
    cases pos
    · simp only [stateGenWeight, Bool.false_eq_true, ↓reduceIte, hmul]
      norm_num
      calc
        _ = (x2 * T 3 + x4 * T 1 + (x2 * loopVal * T 1 + x2 * T (-1)) +
              (x3 * T 1 + x1 * T (-1) + (x2 * T (-1) + x0 * T (-3)))) +
            (T (-1) + T 3 + T 1 * loopVal) * (x1 - x2) := by ring
        _ = _ := by
          have h0 : (T (-1) + T 3 + T 1 * loopVal : LaurentPolynomial ℤ) = 0 := by
            unfold loopVal
            have h1 : (T 1 : LaurentPolynomial ℤ) * T 2 = T 3 := by rw [← LaurentPolynomial.T_add]; norm_num
            have h2 : (T 1 : LaurentPolynomial ℤ) * T (-2) = T (-1) := by rw [← LaurentPolynomial.T_add]; norm_num
            calc
              T (-1) + T 3 + T 1 * (-T 2 - T (-2)) = T (-1) + T 3 - T 1 * T 2 - T 1 * T (-2) := by ring
              _ = T (-1) + T 3 - T 3 - T (-1) := by rw [h1, h2]
              _ = 0 := by ring
          rw [h0, zero_mul, add_zero]
    · simp only [stateGenWeight, ↓reduceIte, Bool.false_eq_true, hmul]
      norm_num
      calc
        _ = (x2 * T (-3) + x4 * T (-1) + (x2 * loopVal * T (-1) + x2 * T 1) +
              (x3 * T (-1) + x1 * T 1 + (x2 * T 1 + x0 * T 3))) +
            (T 1 + T (-3) + T (-1) * loopVal) * (x1 - x2) := by ring
        _ = _ := by
          have h0 : (T 1 + T (-3) + T (-1) * loopVal : LaurentPolynomial ℤ) = 0 := by
            unfold loopVal
            have h1 : (T (-1) : LaurentPolynomial ℤ) * T 2 = T 1 := by rw [← LaurentPolynomial.T_add]; norm_num
            have h2 : (T (-1) : LaurentPolynomial ℤ) * T (-2) = T (-3) := by rw [← LaurentPolynomial.T_add]; norm_num
            calc
              T 1 + T (-3) + T (-1) * (-T 2 - T (-2)) = T 1 + T (-3) - T (-1) * T 2 - T (-1) * T (-2) := by ring
              _ = T 1 + T (-3) - T 1 - T (-3) := by rw [h1, h2]
              _ = 0 := by ring
          rw [h0, zero_mul, add_zero]
  rw [hL000, hL001, hL100, hL101, hL111, hL010, hL011, hL110,
      hR000, hR010, hR001, hR100, hR101, hR111, hR011, hR110, pow_succ, pow_succ]
  exact halg _ _ _ _ _

/-- Directed homomorphism for Markov I cyclic rotation `u ++ v → v ++ u`. -/
private lemma markov1_hom (n : ℕ) (u v : List (ℕ × Bool))
    (hu : 0 < u.length) (hv : 0 < v.length)
    (s₁ : Fin (u ++ v).length → Bool) (s₂ : Fin (v ++ u).length → Bool)
    (hs_lo : ∀ k : Fin (u ++ v).length, (hk : k.val < u.length) →
      s₁ k = s₂ ⟨k.val + v.length, by simp only [List.length_append]; omega⟩)
    (hs_hi : ∀ k : Fin (u ++ v).length, (hk : u.length ≤ k.val) →
      s₁ k = s₂ ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩) :
    let f : Fin ((u ++ v).length + 1) × Fin n → Fin ((v ++ u).length + 1) × Fin n :=
      fun ⟨t, j⟩ =>
        (if h : t.val < u.length then
          ⟨t.val + v.length, by simp only [List.length_append]; omega⟩
        else
          ⟨t.val - u.length, by have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j)
    ∀ a b, StateAdj n (u ++ v) s₁ a b → Relation.EqvGen (StateAdj n (v ++ u) s₂) (f a) (f b) := by
  intro f a b h
  have hget_lo : ∀ (k : Fin (u ++ v).length) (hk : k.val < u.length),
      (u ++ v).get k = (v ++ u).get ⟨k.val + v.length, by simp only [List.length_append]; omega⟩ := by
    intro k hk
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_left hk, List.getElem_append_right (by omega)]
    congr 1; omega
  have hget_hi : ∀ (k : Fin (u ++ v).length) (hk : u.length ≤ k.val),
      (u ++ v).get k = (v ++ u).get ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩ := by
    intro k hk
    simp only [List.get_eq_getElem]
    rw [List.getElem_append_right hk, List.getElem_append_left (by have := k.isLt; simp only [List.length_append] at this; omega)]
  cases h with
  | close j =>
    have h0 : f (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨v.length, by simp only [List.length_append]; omega⟩, j) := by
      simp [f, hu]
    have hL : f (⟨(u ++ v).length, Nat.lt_succ_self _⟩, j) = (⟨v.length, by simp only [List.length_append]; omega⟩, j) := by
      have hnot : ¬ (u ++ v).length < u.length := by simp only [List.length_append]; omega
      simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]
      apply Fin.ext; simp only [List.length_append]; omega
    rw [h0, hL]; exact Relation.EqvGen.refl _
  | pass k j h1 h2 =>
    by_cases hk : k.val < u.length
    · let k' : Fin (v ++ u).length := ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
      have hget := hget_lo k hk
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      by_cases hk1 : k.val + 1 < u.length
      · have hf2 : f (k.succ, j) = (k'.succ, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.rel _ _ (StateAdj.pass k' j (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))
      · have heq : k.val + 1 = u.length := by omega
        have hf2 : f (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
        have hks : k'.succ = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; simp only [Fin.val_succ, k', List.length_append]; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.trans _ (k'.succ, j) _
          (Relation.EqvGen.rel _ _ (StateAdj.pass k' j (by rw [← hget]; exact h1) (by rw [← hget]; exact h2)))
          (by rw [hks]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close j)))
    · let k' : Fin (v ++ u).length := ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
      have hget := hget_hi k (by omega)
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      have hf2 : f (k.succ, j) = (k'.succ, j) := by
        have hnot : ¬ k.succ.val < u.length := by simp only [Fin.val_succ]; omega
        simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp only [Fin.val_succ, k']; omega
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.pass k' j (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))
  | vertLeft k j hsk hj =>
    by_cases hk : k.val < u.length
    · let k' : Fin (v ++ u).length := ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
      have hget := hget_lo k hk
      have hs' : s₂ k' = false := by rw [← hs_lo k hk, hsk]
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      by_cases hk1 : k.val + 1 < u.length
      · have hf2 : f (k.succ, j) = (k'.succ, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j hs' (by rw [← hget]; exact hj))
      · have heq : k.val + 1 = u.length := by omega
        have hf2 : f (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
        have hks : k'.succ = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; simp only [Fin.val_succ, k', List.length_append]; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.trans _ (k'.succ, j) _
          (Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j hs' (by rw [← hget]; exact hj)))
          (by rw [hks]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close j)))
    · let k' : Fin (v ++ u).length := ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
      have hget := hget_hi k (by omega)
      have hs' : s₂ k' = false := by rw [← hs_hi k (by omega), hsk]
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      have hf2 : f (k.succ, j) = (k'.succ, j) := by
        have hnot : ¬ k.succ.val < u.length := by simp only [Fin.val_succ]; omega
        simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp only [Fin.val_succ, k']; omega
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' j hs' (by rw [← hget]; exact hj))
  | vertRight k j hsk hj =>
    by_cases hk : k.val < u.length
    · let k' : Fin (v ++ u).length := ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
      have hget := hget_lo k hk
      have hs' : s₂ k' = false := by rw [← hs_lo k hk, hsk]
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      by_cases hk1 : k.val + 1 < u.length
      · have hf2 : f (k.succ, j) = (k'.succ, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j hs' (by rw [← hget]; exact hj))
      · have heq : k.val + 1 = u.length := by omega
        have hf2 : f (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
        have hks : k'.succ = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; simp only [Fin.val_succ, k', List.length_append]; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.trans _ (k'.succ, j) _
          (Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j hs' (by rw [← hget]; exact hj)))
          (by rw [hks]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close j)))
    · let k' : Fin (v ++ u).length := ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
      have hget := hget_hi k (by omega)
      have hs' : s₂ k' = false := by rw [← hs_hi k (by omega), hsk]
      have hf1 : f (k.castSucc, j) = (k'.castSucc, j) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      have hf2 : f (k.succ, j) = (k'.succ, j) := by
        have hnot : ¬ k.succ.val < u.length := by simp only [Fin.val_succ]; omega
        simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp only [Fin.val_succ, k']; omega
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' j hs' (by rw [← hget]; exact hj))
  | cup k j₁ j₂ hsk h1 h2 =>
    by_cases hk : k.val < u.length
    · let k' : Fin (v ++ u).length := ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
      have hget := hget_lo k hk
      have hs' : s₂ k' = true := by rw [← hs_lo k hk, hsk]
      have hf1 : f (k.castSucc, j₁) = (k'.castSucc, j₁) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      have hf2 : f (k.castSucc, j₂) = (k'.castSucc, j₂) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.cup k' j₁ j₂ hs' (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))
    · let k' : Fin (v ++ u).length := ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
      have hget := hget_hi k (by omega)
      have hs' : s₂ k' = true := by rw [← hs_hi k (by omega), hsk]
      have hf1 : f (k.castSucc, j₁) = (k'.castSucc, j₁) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      have hf2 : f (k.castSucc, j₂) = (k'.castSucc, j₂) := by
        simp only [f, Fin.val_castSucc, hk, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.cup k' j₁ j₂ hs' (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))
  | cap k j₁ j₂ hsk h1 h2 =>
    by_cases hk : k.val < u.length
    · let k' : Fin (v ++ u).length := ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
      have hget := hget_lo k hk
      have hs' : s₂ k' = true := by rw [← hs_lo k hk, hsk]
      by_cases hk1 : k.val + 1 < u.length
      · have hf1 : f (k.succ, j₁) = (k'.succ, j₁) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']; omega
        have hf2 : f (k.succ, j₂) = (k'.succ, j₂) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp [k']; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂ hs' (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))
      · have heq : k.val + 1 = u.length := by omega
        have hf1 : f (k.succ, j₁) = (⟨0, Nat.zero_lt_succ _⟩, j₁) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
        have hf2 : f (k.succ, j₂) = (⟨0, Nat.zero_lt_succ _⟩, j₂) := by
          simp only [f, Fin.val_succ, hk1, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
        have hks : k'.succ = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; simp only [Fin.val_succ, k', List.length_append]; omega
        rw [hf1, hf2]
        exact Relation.EqvGen.trans _ (k'.succ, j₁) _
          (by rw [hks]; exact Relation.EqvGen.rel _ _ (StateAdj.close j₁))
          (Relation.EqvGen.trans _ (k'.succ, j₂) _
            (Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂ hs' (by rw [← hget]; exact h1) (by rw [← hget]; exact h2)))
            (by rw [hks]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close j₂))))
    · let k' : Fin (v ++ u).length := ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
      have hget := hget_hi k (by omega)
      have hs' : s₂ k' = true := by rw [← hs_hi k (by omega), hsk]
      have hnot : ¬ k.succ.val < u.length := by simp only [Fin.val_succ]; omega
      have hf1 : f (k.succ, j₁) = (k'.succ, j₁) := by
        simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp only [Fin.val_succ, k']; omega
      have hf2 : f (k.succ, j₂) = (k'.succ, j₂) := by
        simp only [f, hnot, ↓reduceDIte, Prod.mk.injEq, and_true]; apply Fin.ext; simp only [Fin.val_succ, k']; omega
      rw [hf1, hf2]
      exact Relation.EqvGen.rel _ _ (StateAdj.cap k' j₁ j₂ hs' (by rw [← hget]; exact h1) (by rw [← hget]; exact h2))

/-- Part 1d: Markov I cyclic invariance of `kauffmanBracket`. -/
private lemma kauffman_markov1 (n : ℕ) (u v : List (ℕ × Bool)) :
    kauffmanBracket n (u ++ v) = kauffmanBracket n (v ++ u) := by
  by_cases hu : u.length = 0
  · rw [List.length_eq_zero_iff.mp hu]; simp
  · by_cases hv : v.length = 0
    · rw [List.length_eq_zero_iff.mp hv]; simp
    · have hu' : 0 < u.length := Nat.pos_of_ne_zero hu
      have hv' : 0 < v.length := Nat.pos_of_ne_zero hv
      let eIdx : Fin (u ++ v).length ≃ Fin (v ++ u).length :=
        { toFun := fun k =>
            if h : k.val < u.length then
              ⟨k.val + v.length, by simp only [List.length_append]; omega⟩
            else
              ⟨k.val - u.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
          invFun := fun k =>
            if h : k.val < v.length then
              ⟨k.val + u.length, by simp only [List.length_append]; omega⟩
            else
              ⟨k.val - v.length, by have := k.isLt; simp only [List.length_append] at this ⊢; omega⟩
          left_inv := fun k => by
            apply Fin.ext
            by_cases hk : k.val < u.length
            · have hnot : ¬ k.val + v.length < v.length := by omega
              simp [hk, hnot]
            · have hlt : k.val - u.length < v.length := by have := k.isLt; simp only [List.length_append] at this; omega
              simp [hk, hlt]; omega
          right_inv := fun k => by
            apply Fin.ext
            by_cases hk : k.val < v.length
            · have hnot : ¬ k.val + u.length < u.length := by omega
              simp [hk, hnot]
            · have hlt : k.val - v.length < u.length := by have := k.isLt; simp only [List.length_append] at this; omega
              simp [hk, hlt]; omega }
      let eState : (Fin (u ++ v).length → Bool) ≃ (Fin (v ++ u).length → Bool) :=
        { toFun := fun s k => s (eIdx.symm k)
          invFun := fun s k => s (eIdx k)
          left_inv := fun s => by funext k; simp
          right_inv := fun s => by funext k; simp }
      unfold kauffmanBracket
      refine Fintype.sum_equiv eState _ _ fun s => ?_
      congr 1
      · rw [stateWeight_eq_prod, stateWeight_eq_prod]
        refine Fintype.prod_equiv eIdx _ _ fun k => ?_
        have hget : (u ++ v).get k = (v ++ u).get (eIdx k) := by
          simp only [List.get_eq_getElem, eIdx, Equiv.coe_fn_mk]
          by_cases hk : k.val < u.length
          · simp only [hk, ↓reduceDIte]
            rw [List.getElem_append_left hk, List.getElem_append_right (by omega)]
            congr 1; omega
          · simp only [hk, ↓reduceDIte]
            rw [List.getElem_append_right (by omega),
                List.getElem_append_left (by have := k.isLt; simp only [List.length_append] at this; omega)]
        have hs : eState s (eIdx k) = s k := by simp [eState]
        rw [hget, hs]
      · congr 1
        unfold numLoops
        let f : Fin ((u ++ v).length + 1) × Fin n → Fin ((v ++ u).length + 1) × Fin n :=
          fun ⟨t, j⟩ =>
            (if h : t.val < u.length then
              ⟨t.val + v.length, by simp only [List.length_append]; omega⟩
            else
              ⟨t.val - u.length, by have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j)
        let g : Fin ((v ++ u).length + 1) × Fin n → Fin ((u ++ v).length + 1) × Fin n :=
          fun ⟨t, j⟩ =>
            (if h : t.val < v.length then
              ⟨t.val + u.length, by simp only [List.length_append]; omega⟩
            else
              ⟨t.val - v.length, by have := t.isLt; simp only [List.length_append] at this ⊢; omega⟩, j)
        have hgf : ∀ x : Fin ((u ++ v).length + 1) × Fin n,
            Relation.EqvGen (StateAdj n (u ++ v) s) (g (f x)) x := by
          rintro ⟨t, j⟩
          by_cases h1 : t.val < u.length
          · have hnot : ¬ t.val + v.length < v.length := by omega
            have heq : g (f (t, j)) = (t, j) := by
              simp only [f, g, h1, ↓reduceDIte, hnot, Prod.mk.injEq, and_true]; apply Fin.ext; simp
            rw [heq]; exact Relation.EqvGen.refl _
          · by_cases h2 : t.val < (u ++ v).length
            · have hlt : t.val - u.length < v.length := by simp only [List.length_append] at h2; omega
              have heq : g (f (t, j)) = (t, j) := by
                simp only [f, g, h1, ↓reduceDIte, hlt, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
              rw [heq]; exact Relation.EqvGen.refl _
            · have htL : t = ⟨(u ++ v).length, Nat.lt_succ_self _⟩ := by
                apply Fin.ext; dsimp; have := t.isLt; omega
              have hnot : ¬ t.val - u.length < v.length := by simp only [List.length_append] at h2; omega
              have heq : g (f (t, j)) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
                simp only [f, g, h1, ↓reduceDIte, hnot, Prod.mk.injEq, and_true]
                apply Fin.ext; dsimp; rw [htL]; simp only [List.length_append]; omega
              rw [heq, htL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
        have hfg : ∀ y : Fin ((v ++ u).length + 1) × Fin n,
            Relation.EqvGen (StateAdj n (v ++ u) (eState s)) (f (g y)) y := by
          rintro ⟨t, j⟩
          by_cases h1 : t.val < v.length
          · have hnot : ¬ t.val + u.length < u.length := by omega
            have heq : f (g (t, j)) = (t, j) := by
              simp only [f, g, h1, ↓reduceDIte, hnot, Prod.mk.injEq, and_true]; apply Fin.ext; simp
            rw [heq]; exact Relation.EqvGen.refl _
          · by_cases h2 : t.val < (v ++ u).length
            · have hlt : t.val - v.length < u.length := by simp only [List.length_append] at h2; omega
              have heq : f (g (t, j)) = (t, j) := by
                simp only [f, g, h1, ↓reduceDIte, hlt, Prod.mk.injEq, and_true]; apply Fin.ext; dsimp; omega
              rw [heq]; exact Relation.EqvGen.refl _
            · have htL : t = ⟨(v ++ u).length, Nat.lt_succ_self _⟩ := by
                apply Fin.ext; dsimp; have := t.isLt; omega
              have hnot : ¬ t.val - v.length < u.length := by simp only [List.length_append] at h2; omega
              have heq : f (g (t, j)) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
                simp only [f, g, h1, ↓reduceDIte, hnot, Prod.mk.injEq, and_true]
                apply Fin.ext; dsimp; rw [htL]; simp only [List.length_append]; omega
              rw [heq, htL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
        refine card_quot_of_retract f g hgf hfg ?_ ?_
        · exact markov1_hom n u v hu' hv' s (eState s)
            (fun k hk => by
              change s k = s (eIdx.symm ⟨k.val + v.length, _⟩)
              congr 1; apply Fin.ext
              have hnot : ¬ k.val + v.length < v.length := by omega
              simp [eIdx, hnot])
            (fun k hk => by
              change s k = s (eIdx.symm ⟨k.val - u.length, _⟩)
              congr 1; apply Fin.ext
              have hlt : k.val - u.length < v.length := by have := k.isLt; simp only [List.length_append] at this; omega
              simp [eIdx, hlt]; omega)
        · exact markov1_hom n v u hv' hu' (eState s) s
            (fun k hk => by
              change s (eIdx.symm k) = s ⟨k.val + u.length, _⟩
              congr 1; apply Fin.ext; simp [eIdx, hk])
            (fun k hk => by
              change s (eIdx.symm k) = s ⟨k.val - v.length, _⟩
              congr 1; apply Fin.ext
              have hnot : ¬ k.val < v.length := by omega
              simp [eIdx, hnot])

/-- Helper for Markov II (`b = false`): adding a vertical stabilization crossing adds 1 isolated loop. -/
private lemma numLoops_markov2_false (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hvalid : ValidBraid n w) (s : Fin w.length → Bool) :
    numLoops (n + 1) (w ++ [(n - 1, pos)])
      (fun k => if h : k.val < w.length then s ⟨k.val, h⟩ else false) =
    numLoops n w s + 1 := by
  unfold numLoops
  let w' := w ++ [(n - 1, pos)]
  let s' : Fin w'.length → Bool := fun k => if h : k.val < w.length then s ⟨k.val, h⟩ else false
  let iso : Fin (w'.length + 1) × Fin (n + 1) → Prop := fun ⟨_, j⟩ => j.val = n
  let b₀ : Fin (w'.length + 1) × Fin (n + 1) := (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩)
  let emb : Fin (w.length + 1) × Fin n → Fin (w'.length + 1) × Fin (n + 1) :=
    fun ⟨t, j⟩ => (⟨t.val, by have := t.isLt; simp only [w', List.length_append, List.length_singleton]; omega⟩,
      ⟨j.val, by omega⟩)
  let ret : Fin (w'.length + 1) × Fin (n + 1) → Fin (w.length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      (if h : t.val ≤ w.length then ⟨t.val, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ _⟩,
       if hj : j.val < n then ⟨j.val, hj⟩ else ⟨0, by omega⟩)
  have hget_lt : ∀ (k : Fin w'.length) (hk : k.val < w.length),
      w'.get k = w.get ⟨k.val, hk⟩ := by
    intro k hk; simp only [w', List.get_eq_getElem]; exact List.getElem_append_left hk
  have hget_last : ∀ (k : Fin w'.length), k.val = w.length → (w'.get k).1 = n - 1 := by
    intro k hk; simp only [w', List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]; simp [hk]
  have hvalid_k : ∀ (k : Fin (w ++ [(n - 1, pos)]).length), k.val < w.length → ((w ++ [(n - 1, pos)]).get k).1 + 1 < n := by
    intro k hk; change (w'.get k).1 + 1 < n; rw [hget_lt k hk]; exact hvalid _ (List.get_mem w ⟨k.val, hk⟩)
  have hchain_n : ∀ (m : ℕ) (hm : m ≤ w'.length),
      Relation.EqvGen (StateAdj (n + 1) w' s') b₀ (⟨m, Nat.lt_succ_of_le hm⟩, ⟨n, Nat.lt_succ_self n⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ m ih =>
      intro hm
      have hm' : m < w'.length := by omega
      refine Relation.EqvGen.trans _ (⟨m, by omega⟩, ⟨n, Nat.lt_succ_self n⟩) _ (ih (by omega)) ?_
      let km : Fin w'.length := ⟨m, hm'⟩
      by_cases hmw : m < w.length
      · have hv := hvalid_k km hmw
        exact Relation.EqvGen.rel _ _ (StateAdj.pass km ⟨n, Nat.lt_succ_self n⟩ (by change n ≠ ((w ++ [(n - 1, pos)]).get km).1; omega) (by change n ≠ ((w ++ [(n - 1, pos)]).get km).1 + 1; omega))
      · have hmeq : m = w.length := by simp only [w', List.length_append, List.length_singleton] at hm; omega
        have hs_last : s' km = false := by simp [s', km, hmeq]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertRight km ⟨n, Nat.lt_succ_self n⟩ hs_last
          (by rw [hget_last km hmeq]; dsimp; omega))
  refine card_quot_add_isolated iso b₀ rfl ?_ ?_ emb ret ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, j⟩ hj
    have hj' : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hj
    rw [hj']; exact Relation.EqvGen.symm _ _ (hchain_n t.val (Nat.le_of_lt_succ t.isLt))
  · intro x y h
    cases h with
    | pass k j _ _ => rfl
    | vertLeft k j _ _ => rfl
    | vertRight k j _ _ => rfl
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        simp only [iso]; constructor <;> (intro h; omega)
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        simp only [iso]; constructor <;> (intro h; omega)
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk
    | close j => rfl
  · rintro ⟨t, j⟩; simp only [iso]; exact Nat.ne_of_lt j.isLt
  · rintro ⟨t, j⟩
    have ht : t.val ≤ w.length := Nat.le_of_lt_succ t.isLt
    have hj : j.val < n := j.isLt
    simp [emb, ret, ht, hj]
  · rintro ⟨t, j⟩ hni
    have hj : j.val < n := by have := j.isLt; simp only [iso] at hni; omega
    by_cases ht : t.val ≤ w.length
    · have : emb (ret (t, j)) = (t, j) := by simp [emb, ret, ht, hj]
      rw [this]; exact Relation.EqvGen.refl _
    · have htL : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
        apply Fin.ext; have := t.isLt; simp only [w', List.length_append, List.length_singleton] at this ⊢; omega
      have : emb (ret (t, j)) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [emb, ret, ht, hj]
      rw [this, htL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
  · intro x y h
    cases h with
    | close j =>
      let kl : Fin w'.length := ⟨w.length, by simp [w']⟩
      have h0 : emb (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, by omega⟩) := rfl
      have hL : emb (⟨w.length, Nat.lt_succ_self _⟩, j) = (kl.castSucc, ⟨j.val, by omega⟩) := rfl
      have hkl : kl.succ = ⟨w'.length, Nat.lt_succ_self _⟩ := by apply Fin.ext; simp [kl, w']
      rw [h0, hL]
      refine Relation.EqvGen.trans _ (kl.succ, ⟨j.val, by omega⟩) _
        (by rw [hkl]; exact Relation.EqvGen.rel _ _ (StateAdj.close ⟨j.val, by omega⟩)) ?_
      apply Relation.EqvGen.symm
      by_cases hjn : j.val = n - 1
      · exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft kl ⟨j.val, by omega⟩ (by simp [kl])
          (by rw [hget_last kl rfl]; exact hjn))
      · exact Relation.EqvGen.rel _ _ (StateAdj.pass kl ⟨j.val, by omega⟩
          (by rw [hget_last kl rfl]; dsimp; omega) (by rw [hget_last kl rfl]; dsimp; omega))
    | pass k j h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.pass k' ⟨j.val, by omega⟩
        (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
    | vertLeft k j hsk hj =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' ⟨j.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact hj))
    | vertRight k j hsk hj =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' ⟨j.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact hj))
    | cup k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.cup k' ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
    | cap k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.cap k' ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
  · intro x y hni1 _ h
    cases h with
    | close j =>
      have hj : j.val < n := by have := j.isLt; simp only [iso] at hni1; omega
      have h0 : ret (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by simp [ret, hj]
      have hL : ret (⟨w'.length, Nat.lt_succ_self _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by
        have hnot : ¬ w'.length ≤ w.length := by simp [w']
        simp [ret, hnot, hj]
      rw [h0, hL]; exact Relation.EqvGen.refl _
    | pass k j h1 h2 =>
      have hj : j.val < n := by have := j.isLt; simp only [iso] at hni1; omega
      by_cases hk : k.val < w.length
      · have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, Nat.le_of_lt hk, hj]
        have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hk, hj]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.pass ⟨k.val, hk⟩ ⟨j.val, hj⟩
          (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        have hr1 : ret (k.castSucc, j) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨j.val, hj⟩) := by
          simp [ret, hkeq, hj]
        have hr2 : ret (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by
          simp [ret, hkeq, hj]
        rw [hr1, hr2]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close ⟨j.val, hj⟩))
    | vertLeft k j hsk h1 =>
      have hj : j.val < n := by have := j.isLt; simp only [iso] at hni1; omega
      by_cases hk : k.val < w.length
      · have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, Nat.le_of_lt hk, hj]
        have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hk, hj]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft ⟨k.val, hk⟩ ⟨j.val, hj⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        have hr1 : ret (k.castSucc, j) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨j.val, hj⟩) := by
          simp [ret, hkeq, hj]
        have hr2 : ret (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by
          simp [ret, hkeq, hj]
        rw [hr1, hr2]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close ⟨j.val, hj⟩))
    | vertRight k j hsk h1 =>
      have hj : j.val < n := by have := j.isLt; simp only [iso] at hni1; omega
      by_cases hk : k.val < w.length
      · have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, Nat.le_of_lt hk, hj]
        have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hk, hj]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertRight ⟨k.val, hk⟩ ⟨j.val, hj⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        rw [hget_last k hkeq] at h1; omega
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj1 : j₁.val < n := by omega
        have hj2 : j₂.val < n := by omega
        have hr1 : ret (k.castSucc, j₁) = (⟨k.val, by omega⟩, ⟨j₁.val, hj1⟩) := by simp [ret, Nat.le_of_lt hk, hj1]
        have hr2 : ret (k.castSucc, j₂) = (⟨k.val, by omega⟩, ⟨j₂.val, hj2⟩) := by simp [ret, Nat.le_of_lt hk, hj2]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cup ⟨k.val, hk⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj1 : j₁.val < n := by omega
        have hj2 : j₂.val < n := by omega
        have hr1 : ret (k.succ, j₁) = (⟨k.val + 1, by omega⟩, ⟨j₁.val, hj1⟩) := by simp [ret, hk, hj1]
        have hr2 : ret (k.succ, j₂) = (⟨k.val + 1, by omega⟩, ⟨j₂.val, hj2⟩) := by simp [ret, hk, hj2]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cap ⟨k.val, hk⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk

/-- Helper for Markov II (`b = true`): adding a cup-cap stabilization crossing preserves `numLoops`. -/
private lemma numLoops_markov2_true (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hvalid : ValidBraid n w) (s : Fin w.length → Bool) :
    numLoops (n + 1) (w ++ [(n - 1, pos)])
      (fun k => if h : k.val < w.length then s ⟨k.val, h⟩ else true) =
    numLoops n w s := by
  unfold numLoops
  symm
  let w' := w ++ [(n - 1, pos)]
  let s' : Fin w'.length → Bool := fun k => if h : k.val < w.length then s ⟨k.val, h⟩ else true
  let emb : Fin (w.length + 1) × Fin n → Fin (w'.length + 1) × Fin (n + 1) :=
    fun ⟨t, j⟩ => (⟨t.val, by have := t.isLt; simp only [w', List.length_append, List.length_singleton]; omega⟩,
      ⟨j.val, by omega⟩)
  let ret : Fin (w'.length + 1) × Fin (n + 1) → Fin (w.length + 1) × Fin n :=
    fun ⟨t, j⟩ =>
      if hj : j.val < n then
        (if h : t.val ≤ w.length then ⟨t.val, Nat.lt_succ_of_le h⟩ else ⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩)
      else
        (⟨w.length, Nat.lt_succ_self _⟩, ⟨n - 1, by omega⟩)
  have hget_lt : ∀ (k : Fin w'.length) (hk : k.val < w.length),
      w'.get k = w.get ⟨k.val, hk⟩ := by
    intro k hk; simp only [w', List.get_eq_getElem]; exact List.getElem_append_left hk
  have hget_last : ∀ (k : Fin w'.length), k.val = w.length → (w'.get k).1 = n - 1 := by
    intro k hk; simp only [w', List.get_eq_getElem]
    rw [List.getElem_append_right (by omega)]; simp [hk]
  have hvalid_k : ∀ (k : Fin (w ++ [(n - 1, pos)]).length), k.val < w.length → ((w ++ [(n - 1, pos)]).get k).1 + 1 < n := by
    intro k hk; change (w'.get k).1 + 1 < n; rw [hget_lt k hk]; exact hvalid _ (List.get_mem w ⟨k.val, hk⟩)
  let kl : Fin w'.length := ⟨w.length, by simp [w']⟩
  have hkl_succ : kl.succ = ⟨w'.length, Nat.lt_succ_self _⟩ := by apply Fin.ext; simp [kl, w']
  have hchain_n : ∀ (m : ℕ) (hm : m ≤ w.length),
      Relation.EqvGen (StateAdj (n + 1) w' s')
        (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩)
        (⟨m, by simp only [w', List.length_append, List.length_singleton]; omega⟩, ⟨n, Nat.lt_succ_self n⟩) := by
    intro m
    induction m with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ m ih =>
      intro hm
      refine Relation.EqvGen.trans _
        (⟨m, by simp only [w', List.length_append, List.length_singleton]; omega⟩, ⟨n, Nat.lt_succ_self n⟩) _
        (ih (by omega)) ?_
      let km : Fin w'.length := ⟨m, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      have hv := hvalid_k km (by dsimp [km]; omega)
      exact Relation.EqvGen.rel _ _ (StateAdj.pass km ⟨n, Nat.lt_succ_self n⟩ (by change n ≠ ((w ++ [(n - 1, pos)]).get km).1; omega) (by change n ≠ ((w ++ [(n - 1, pos)]).get km).1 + 1; omega))
  have hcup_last : Relation.EqvGen (StateAdj (n + 1) w' s')
      (kl.castSucc, ⟨n - 1, by omega⟩) (kl.castSucc, ⟨n, Nat.lt_succ_self n⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cup kl ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
      (by simp [s', kl]) (by rw [hget_last kl rfl]) (by rw [hget_last kl rfl]; dsimp; omega))
  have hcap_last : Relation.EqvGen (StateAdj (n + 1) w' s')
      (kl.succ, ⟨n - 1, by omega⟩) (kl.succ, ⟨n, Nat.lt_succ_self n⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cap kl ⟨n - 1, by omega⟩ ⟨n, Nat.lt_succ_self n⟩
      (by simp [s', kl]) (by rw [hget_last kl rfl]) (by rw [hget_last kl rfl]; dsimp; omega))
  refine card_quot_of_retract emb ret ?_ ?_ ?_ ?_
  · rintro ⟨t, j⟩
    have ht : t.val ≤ w.length := Nat.le_of_lt_succ t.isLt
    have hj : j.val < n := j.isLt
    have : ret (emb (t, j)) = (t, j) := by simp [emb, ret, ht, hj]
    rw [this]; exact Relation.EqvGen.refl _
  · rintro ⟨t, j⟩
    by_cases hj : j.val < n
    · by_cases ht : t.val ≤ w.length
      · have : emb (ret (t, j)) = (t, j) := by simp [emb, ret, hj, ht]
        rw [this]; exact Relation.EqvGen.refl _
      · have htL : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; have := t.isLt; simp only [w', List.length_append, List.length_singleton] at this ⊢; omega
        have : emb (ret (t, j)) = (⟨0, Nat.zero_lt_succ _⟩, j) := by simp [emb, ret, hj, ht]
        rw [this, htL]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
    · have hj' : j = ⟨n, Nat.lt_succ_self n⟩ := by apply Fin.ext; dsimp; have := j.isLt; omega
      have h1 : emb (ret (t, j)) = (kl.castSucc, ⟨n - 1, by omega⟩) := by simp [emb, ret, hj, kl]
      have h2 : (t, j) = (t, ⟨n, Nat.lt_succ_self n⟩) := Prod.ext rfl hj'
      rw [h1, h2]
      by_cases ht : t.val ≤ w.length
      · exact Relation.EqvGen.trans _ (kl.castSucc, ⟨n, Nat.lt_succ_self n⟩) _ hcup_last
          (Relation.EqvGen.trans _ (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩) _
            (Relation.EqvGen.symm _ _ (hchain_n w.length le_rfl))
            (hchain_n t.val ht))
      · have htL : t = ⟨w'.length, Nat.lt_succ_self _⟩ := by
          apply Fin.ext; have := t.isLt; simp only [w', List.length_append, List.length_singleton] at this ⊢; omega
        rw [htL]
        exact Relation.EqvGen.trans _ (kl.castSucc, ⟨n, Nat.lt_succ_self n⟩) _ hcup_last
          (Relation.EqvGen.trans _ (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩) _
            (Relation.EqvGen.symm _ _ (hchain_n w.length le_rfl))
            (Relation.EqvGen.rel _ _ (StateAdj.close ⟨n, Nat.lt_succ_self n⟩)))
  · intro x y h
    cases h with
    | close j =>
      have h0 : emb (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, by omega⟩) := rfl
      have hL : emb (⟨w.length, Nat.lt_succ_self _⟩, j) = (kl.castSucc, ⟨j.val, by omega⟩) := rfl
      rw [h0, hL]
      by_cases hjn : j.val = n - 1
      · have hj' : (⟨j.val, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := Fin.ext hjn
        rw [hj']
        exact Relation.EqvGen.trans _ (kl.succ, ⟨n - 1, by omega⟩) _
          (by rw [hkl_succ]; exact Relation.EqvGen.rel _ _ (StateAdj.close ⟨n - 1, by omega⟩))
          (Relation.EqvGen.trans _ (kl.succ, ⟨n, Nat.lt_succ_self n⟩) _ hcap_last
            (Relation.EqvGen.trans _ (⟨0, Nat.zero_lt_succ _⟩, ⟨n, Nat.lt_succ_self n⟩) _
              (by rw [hkl_succ]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close ⟨n, Nat.lt_succ_self n⟩)))
              (Relation.EqvGen.trans _ (kl.castSucc, ⟨n, Nat.lt_succ_self n⟩) _
                (hchain_n w.length le_rfl) (Relation.EqvGen.symm _ _ hcup_last))))
      · exact Relation.EqvGen.trans _ (kl.succ, ⟨j.val, by omega⟩) _
          (by rw [hkl_succ]; exact Relation.EqvGen.rel _ _ (StateAdj.close ⟨j.val, by omega⟩))
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.pass kl ⟨j.val, by omega⟩
            (by rw [hget_last kl rfl]; dsimp; omega) (by rw [hget_last kl rfl]; dsimp; omega))))
    | pass k j h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.pass k' ⟨j.val, by omega⟩
        (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
    | vertLeft k j hsk hj =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft k' ⟨j.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact hj))
    | vertRight k j hsk hj =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.vertRight k' ⟨j.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact hj))
    | cup k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.cup k' ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
    | cap k j₁ j₂ hsk h1 h2 =>
      let k' : Fin w'.length := ⟨k.val, by simp only [w', List.length_append, List.length_singleton]; omega⟩
      exact Relation.EqvGen.rel _ _ (StateAdj.cap k' ⟨j₁.val, by omega⟩ ⟨j₂.val, by omega⟩
        (by simp [k', k.isLt, hsk]) (by rw [hget_lt k' k.isLt]; exact h1) (by rw [hget_lt k' k.isLt]; exact h2))
  · intro x y h
    cases h with
    | close j =>
      by_cases hj : j.val < n
      · have h0 : ret (⟨0, Nat.zero_lt_succ _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by simp [ret, hj]
        have hL : ret (⟨w'.length, Nat.lt_succ_self _⟩, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by
          have hnot : ¬ w'.length ≤ w.length := by simp [w']
          simp [ret, hj, hnot]
        rw [h0, hL]; exact Relation.EqvGen.refl _
      · simp [ret, hj]; exact Relation.EqvGen.refl _
    | pass k j h1 h2 =>
      by_cases hj : j.val < n
      · by_cases hk : k.val < w.length
        · have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
            simp [ret, hj, Nat.le_of_lt hk]
          have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
            simp [ret, hj, hk]
          rw [hr1, hr2]
          exact Relation.EqvGen.rel _ _ (StateAdj.pass ⟨k.val, hk⟩ ⟨j.val, hj⟩
            (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
        · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          have hr1 : ret (k.castSucc, j) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨j.val, hj⟩) := by simp [ret, hj, hkeq]
          have hr2 : ret (k.succ, j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨j.val, hj⟩) := by
            simp [ret, hj, hkeq]
          rw [hr1, hr2]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (StateAdj.close ⟨j.val, hj⟩))
      · simp [ret, hj]; exact Relation.EqvGen.refl _
    | vertLeft k j hsk h1 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj : j.val < n := by omega
        have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hj, Nat.le_of_lt hk]
        have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hj, hk]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertLeft ⟨k.val, hk⟩ ⟨j.val, hj⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk
    | vertRight k j hsk h1 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj : j.val < n := by omega
        have hr1 : ret (k.castSucc, j) = (⟨k.val, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hj, Nat.le_of_lt hk]
        have hr2 : ret (k.succ, j) = (⟨k.val + 1, by omega⟩, ⟨j.val, hj⟩) := by
          simp [ret, hj, hk]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.vertRight ⟨k.val, hk⟩ ⟨j.val, hj⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        simp [hkeq] at hsk
    | cup k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj1 : j₁.val < n := by omega
        have hj2 : j₂.val < n := by omega
        have hr1 : ret (k.castSucc, j₁) = (⟨k.val, by omega⟩, ⟨j₁.val, hj1⟩) := by simp [ret, hj1, Nat.le_of_lt hk]
        have hr2 : ret (k.castSucc, j₂) = (⟨k.val, by omega⟩, ⟨j₂.val, hj2⟩) := by simp [ret, hj2, Nat.le_of_lt hk]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cup ⟨k.val, hk⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        rw [hget_last k hkeq] at h1 h2
        have hj1 : j₁.val < n := by omega
        have hj2 : ¬ j₂.val < n := by omega
        have hr1 : ret (k.castSucc, j₁) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨n - 1, by omega⟩) := by
          have hn0 : 0 < n := by omega
          simp [ret, hkeq, h1, hn0]
        have hr2 : ret (k.castSucc, j₂) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨n - 1, by omega⟩) := by
          simp [ret, hj2]
        rw [hr1, hr2]; exact Relation.EqvGen.refl _
    | cap k j₁ j₂ hsk h1 h2 =>
      by_cases hk : k.val < w.length
      · have hv := hvalid_k k hk
        have hj1 : j₁.val < n := by omega
        have hj2 : j₂.val < n := by omega
        have hr1 : ret (k.succ, j₁) = (⟨k.val + 1, by omega⟩, ⟨j₁.val, hj1⟩) := by simp [ret, hj1, hk]
        have hr2 : ret (k.succ, j₂) = (⟨k.val + 1, by omega⟩, ⟨j₂.val, hj2⟩) := by simp [ret, hj2, hk]
        rw [hr1, hr2]
        exact Relation.EqvGen.rel _ _ (StateAdj.cap ⟨k.val, hk⟩ ⟨j₁.val, hj1⟩ ⟨j₂.val, hj2⟩
          (by simpa [s', hk] using hsk) (by rw [← hget_lt k hk]; exact h1) (by rw [← hget_lt k hk]; exact h2))
      · have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
        rw [hget_last k hkeq] at h1 h2
        have hj1 : j₁.val < n := by omega
        have hj2 : ¬ j₂.val < n := by omega
        have hnot : ¬ k.succ.val ≤ w.length := by simp only [Fin.val_succ]; omega
        have hr1 : ret (k.succ, j₁) = (⟨0, Nat.zero_lt_succ _⟩, ⟨n - 1, by omega⟩) := by
          have hn0 : 0 < n := by omega
          simp [ret, hkeq, h1, hn0]
        have hr2 : ret (k.succ, j₂) = (⟨w.length, Nat.lt_succ_self _⟩, ⟨n - 1, by omega⟩) := by
          simp [ret, hj2]
        rw [hr1, hr2]; exact Relation.EqvGen.rel _ _ (StateAdj.close ⟨n - 1, by omega⟩)
/-- Part 1e: Markov II stabilization of `kauffmanBracket` and full invariance of `jonesBracket`. -/
private lemma kauffman_markov2 (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hvalid : ValidBraid n w) :
    kauffmanBracket (n + 1) (w ++ [(n - 1, pos)]) =
      (if pos then -(T 3) else -(T (-3))) * kauffmanBracket n w := by
  let e : (Fin (w ++ [(n - 1, pos)]).length → Bool) ≃ (Fin w.length → Bool) × Bool :=
    { toFun := fun s =>
        (fun k => s ⟨k.val, by simp only [List.length_append, List.length_singleton]; omega⟩,
         s ⟨w.length, by simp only [List.length_append, List.length_singleton]; omega⟩)
      invFun := fun p k => if h : k.val < w.length then p.1 ⟨k.val, h⟩ else p.2
      left_inv := fun s => by
        funext k
        by_cases hk : k.val < w.length
        · simp [hk]
        · have heq : k = ⟨w.length, by simp only [List.length_append, List.length_singleton]; omega⟩ := by
            apply Fin.ext; dsimp; have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
          simp [heq]
      right_inv := fun p => by
        rcases p with ⟨s, b⟩
        ext k
        · simp [k.isLt]
        · simp }
  unfold kauffmanBracket
  have hsum :
      ∑ s : Fin (w ++ [(n - 1, pos)]).length → Bool,
        stateWeight (w ++ [(n - 1, pos)]) s *
          loopVal ^ numLoops (n + 1) (w ++ [(n - 1, pos)]) s =
      ∑ p : (Fin w.length → Bool) × Bool,
        stateWeight (w ++ [(n - 1, pos)]) (e.symm p) *
          loopVal ^ numLoops (n + 1) (w ++ [(n - 1, pos)]) (e.symm p) := by
    refine Fintype.sum_equiv e _ _ fun s => ?_
    exact congrArg (fun x => stateWeight _ x * loopVal ^ numLoops _ _ x) (e.left_inv s).symm
  rw [hsum, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  have hwt : ∀ b : Bool,
      stateWeight (w ++ [(n - 1, pos)]) (e.symm (s, b)) =
        stateWeight w s * stateGenWeight (n - 1, pos) b := by
    intro b
    rw [stateWeight_eq_prod, stateWeight_eq_prod]
    let eFin : Fin (w ++ [(n - 1, pos)]).length ≃ Fin w.length ⊕ Fin 1 :=
      { toFun := fun k => if h : k.val < w.length then Sum.inl ⟨k.val, h⟩ else Sum.inr ⟨0, by omega⟩
        invFun := fun x => match x with
          | Sum.inl k => ⟨k.val, by simp only [List.length_append, List.length_singleton]; omega⟩
          | Sum.inr _ => ⟨w.length, by simp only [List.length_append, List.length_singleton]; omega⟩
        left_inv := fun k => by
          apply Fin.ext
          by_cases hk : k.val < w.length
          · simp [hk]
          · have := k.isLt; simp only [List.length_append, List.length_singleton] at this; simp [hk]; omega
        right_inv := fun x => by
          rcases x with k | r
          · simp [k.isLt]
          · fin_cases r; simp }
    rw [Fintype.prod_equiv eFin
          (fun k => stateGenWeight ((w ++ [(n - 1, pos)]).get k) (e.symm (s, b) k))
          (fun x => match x with
            | Sum.inl k => stateGenWeight (w.get k) (s k)
            | Sum.inr _ => stateGenWeight (n - 1, pos) b)
          (fun k => by
            by_cases hk : k.val < w.length
            · simp only [eFin, Equiv.coe_fn_mk, hk, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
              have hget : (w ++ [(n - 1, pos)]).get k = w.get ⟨k.val, hk⟩ := by
                simp only [List.get_eq_getElem]; exact List.getElem_append_left hk
              rw [hget]
            · simp only [eFin, Equiv.coe_fn_mk, hk, ↓reduceDIte, e, Equiv.coe_fn_symm_mk]
              have hkeq : k.val = w.length := by have := k.isLt; simp only [List.length_append, List.length_singleton] at this; omega
              have hget : (w ++ [(n - 1, pos)]).get k = (n - 1, pos) := by
                simp only [List.get_eq_getElem]; rw [List.getElem_append_right (by omega)]; simp [hkeq]
              rw [hget])]
    rw [Fintype.prod_sum_type, Fin.prod_univ_one]
  rw [hwt true, hwt false]
  have ht : numLoops (n + 1) (w ++ [(n - 1, pos)]) (e.symm (s, true)) = numLoops n w s :=
    numLoops_markov2_true n w pos hn hvalid s
  have hf : numLoops (n + 1) (w ++ [(n - 1, pos)]) (e.symm (s, false)) = numLoops n w s + 1 :=
    numLoops_markov2_false n w pos hn hvalid s
  rw [ht, hf, pow_succ]
  cases pos
  · simp only [stateGenWeight, Bool.false_eq_true, ↓reduceIte]
    have hcalc : stateWeight w s * T 1 * loopVal ^ numLoops n w s +
        stateWeight w s * T (-1) * (loopVal ^ numLoops n w s * loopVal) =
        (T (-1) * loopVal + T 1) * (stateWeight w s * loopVal ^ numLoops n w s) := by ring
    rw [hcalc, loopVal_r1_neg]
  · simp only [stateGenWeight, ↓reduceIte, Bool.false_eq_true]
    have hcalc : stateWeight w s * T (-1) * loopVal ^ numLoops n w s +
        stateWeight w s * T 1 * (loopVal ^ numLoops n w s * loopVal) =
        (T 1 * loopVal + T (-1)) * (stateWeight w s * loopVal ^ numLoops n w s) := by ring
    rw [hcalc, loopVal_r1_pos]

private lemma jones_markov2 (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool)
    (hn : 1 ≤ n) (hvalid : ValidBraid n w) :
    jonesBracket (n + 1) (w ++ [(n - 1, pos)]) = jonesBracket n w := by
  unfold jonesBracket
  rw [kauffman_markov2 n w pos hn hvalid]
  have hw : braidWrithe (w ++ [(n - 1, pos)]) = braidWrithe w + (if pos then 1 else -1) := by
    simp [braidWrithe]
  rw [hw]
  cases pos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsub : braidWrithe w + (-1 : ℤ) = braidWrithe w - 1 := by ring
    rw [hsub, negOnePow_sub_one]
    have hexp : -3 * (braidWrithe w - 1) = -3 * braidWrithe w + 3 := by ring
    rw [hexp, LaurentPolynomial.T_add]
    have hmul : (T 3 : LaurentPolynomial ℤ) * T (-3) = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    calc
      -negOnePow (braidWrithe w) * (T (-3 * braidWrithe w) * T 3) * (-T (-3) * kauffmanBracket n w)
          = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) * (T 3 * T (-3)) * kauffmanBracket n w := by ring
      _ = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) * kauffmanBracket n w := by rw [hmul, mul_one]
  · simp only [↓reduceIte]
    rw [negOnePow_add_one]
    have hexp : -3 * (braidWrithe w + 1) = -3 * braidWrithe w + (-3) := by ring
    rw [hexp, LaurentPolynomial.T_add]
    have hmul : (T (-3) : LaurentPolynomial ℤ) * T 3 = 1 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    calc
      -negOnePow (braidWrithe w) * (T (-3 * braidWrithe w) * T (-3)) * (-T 3 * kauffmanBracket n w)
          = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) * (T (-3) * T 3) * kauffmanBracket n w := by ring
      _ = negOnePow (braidWrithe w) * T (-3 * braidWrithe w) * kauffmanBracket n w := by rw [hmul, mul_one]

/-! ### Section 5: Local Braid Equivalence and Parts 2–3 (Colored Invariance) -/

/-- Part 1a without requiring `ValidBraid` on the surrounding prefix/suffix `u, v`. -/
private lemma kauffman_r2_of_lt (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool)
    (hi : i + 1 < n) :
    kauffmanBracket n (u ++ (i, pos) :: (i, !pos) :: v) = kauffmanBracket n (u ++ v) := by
  have hmid : u ++ (i, pos) :: (i, !pos) :: v = u ++ [(i, pos), (i, !pos)] ++ v := by simp
  rw [hmid, kauffmanBracket_split]
  unfold kauffmanBracket
  refine Finset.sum_congr rfl fun se _ => ?_
  refine congrArg (stateWeight (u ++ v) se * ·) ?_
  rw [sum_fin2_bool (i, pos) (i, !pos)]
  have hwt : ∀ a b : Bool,
      stateWeight [(i, pos), (i, !pos)] (fun k => if k.val = 0 then a else b) =
        stateGenWeight (i, pos) a * stateGenWeight (i, !pos) b := by
    intro a b; rw [stateWeight_eq_prod]
    change ∏ k : Fin 2, stateGenWeight ([(i, pos), (i, !pos)].get k) (if k.val = 0 then a else b) = _
    rw [Fin.prod_univ_two]; rfl
  simp only [hwt]
  have h00 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (fun k => if k.val = 0 then false else false)) =
      numLoops n (u ++ v) se := by
    rw [numLoops_drop_two_left n u v (i, pos) (i, !pos) se false, numLoops_insert_false]
  let c := numLoops n (u ++ [(i, true)] ++ v) (joinState u [(i, true)] v se (fun _ => true))
  have h01 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (fun k => if k.val = 0 then false else true)) = c := by
    rw [numLoops_drop_two_left n u v (i, pos) (i, !pos) se true]
    exact numLoops_replace_mid_signs n u v [(i, !pos)] [(i, true)] rfl
      (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have h10 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (fun k => if k.val = 0 then true else false)) = c := by
    rw [numLoops_drop_two_right n u v (i, pos) (i, !pos) se true]
    exact numLoops_replace_mid_signs n u v [(i, pos)] [(i, true)] rfl
      (fun r => by fin_cases r; rfl) se _ _ (fun _ => rfl)
  have h11 : numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
      (joinState u [(i, pos), (i, !pos)] v se (fun k => if k.val = 0 then true else true)) = c + 1 := by
    calc
      numLoops n (u ++ [(i, pos), (i, !pos)] ++ v)
          (joinState u [(i, pos), (i, !pos)] v se (fun k => if k.val = 0 then true else true))
          = numLoops n (u ++ [(i, true), (i, true)] ++ v)
              (joinState u [(i, true), (i, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, pos), (i, !pos)] [(i, true), (i, true)] rfl
          (fun r => by fin_cases r <;> rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = c + 1 := numLoops_dup_cupcap n u v i hi se
  rw [h00, h01, h10, h11, pow_succ]
  have halg : ∀ x0 xc : LaurentPolynomial ℤ,
      (stateGenWeight (i, pos) true * stateGenWeight (i, !pos) true * (xc * loopVal) +
       stateGenWeight (i, pos) true * stateGenWeight (i, !pos) false * xc) +
      (stateGenWeight (i, pos) false * stateGenWeight (i, !pos) true * xc +
       stateGenWeight (i, pos) false * stateGenWeight (i, !pos) false * x0) = x0 := by
    intro x0 xc
    cases pos
    · simp only [stateGenWeight, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [T_neg_one_mul_one, T_one_mul_neg_one, T_neg_one_mul_neg_one, T_one_mul_one]
      calc
        _ = x0 + (T 2 + T (-2) + loopVal) * xc := by ring
        _ = x0 := by rw [loopVal_r2, zero_mul, add_zero]
    · simp only [stateGenWeight, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [T_one_mul_neg_one, T_neg_one_mul_one, T_one_mul_one, T_neg_one_mul_neg_one]
      calc
        _ = x0 + (T 2 + T (-2) + loopVal) * xc := by ring
        _ = x0 := by rw [loopVal_r2, zero_mul, add_zero]
  exact halg _ _

/-- Equivalence relation on braid words generated by local braid relations (R2, far comm, R3)
on `N` strands. -/
private inductive LocalBraidEquiv (N : ℕ) : List (ℕ × Bool) → List (ℕ × Bool) → Prop
  | refl (w) : LocalBraidEquiv N w w
  | symm {w₁ w₂} : LocalBraidEquiv N w₁ w₂ → LocalBraidEquiv N w₂ w₁
  | trans {w₁ w₂ w₃} : LocalBraidEquiv N w₁ w₂ → LocalBraidEquiv N w₂ w₃ → LocalBraidEquiv N w₁ w₃
  | congr_left (u) {w₁ w₂} : LocalBraidEquiv N w₁ w₂ → LocalBraidEquiv N (u ++ w₁) (u ++ w₂)
  | congr_right {w₁ w₂} (v) : LocalBraidEquiv N w₁ w₂ → LocalBraidEquiv N (w₁ ++ v) (w₂ ++ v)
  | r2 (i : ℕ) (pos : Bool) (hi : i + 1 < N) :
      LocalBraidEquiv N [(i, pos), (i, !pos)] []
  | far (i j : ℕ) (p₁ p₂ : Bool) (hfar : i + 2 ≤ j) :
      LocalBraidEquiv N [(i, p₁), (j, p₂)] [(j, p₂), (i, p₁)]
  | r3 (i : ℕ) (pos : Bool) (hi : i + 2 < N) :
      LocalBraidEquiv N [(i, pos), (i + 1, pos), (i, pos)] [(i + 1, pos), (i, pos), (i + 1, pos)]

private lemma LocalBraidEquiv.append_congr {N : ℕ} {u₁ u₂ v₁ v₂ : List (ℕ × Bool)}
    (hu : LocalBraidEquiv N u₁ u₂) (hv : LocalBraidEquiv N v₁ v₂) :
    LocalBraidEquiv N (u₁ ++ v₁) (u₂ ++ v₂) :=
  .trans (.congr_right v₁ hu) (.congr_left u₂ hv)

private lemma LocalBraidEquiv.kauffmanBracket_eq {N : ℕ} {w₁ w₂ : List (ℕ × Bool)}
    (h : LocalBraidEquiv N w₁ w₂) :
    ∀ u v : List (ℕ × Bool), kauffmanBracket N (u ++ w₁ ++ v) = kauffmanBracket N (u ++ w₂ ++ v) := by
  induction h with
  | refl _ => intro _ _; rfl
  | symm _ ih => intro u v; exact (ih u v).symm
  | trans _ _ ih₁ ih₂ => intro u v; exact (ih₁ u v).trans (ih₂ u v)
  | congr_left p _ ih =>
    intro u v
    simpa [List.append_assoc] using ih (u ++ p) v
  | congr_right q _ ih =>
    intro u v
    simpa [List.append_assoc] using ih u (q ++ v)
  | r2 i pos hi =>
    intro u v
    simpa [List.append_assoc] using kauffman_r2_of_lt N u v i pos hi
  | far i j p₁ p₂ hfar =>
    intro u v
    simpa [List.append_assoc] using kauffman_far_comm N u v i j p₁ p₂ hfar
  | r3 i pos hi =>
    intro u v
    simpa [List.append_assoc] using kauffman_r3 N u v i pos hi

private lemma LocalBraidEquiv.kauffmanBracket_eq_top {N : ℕ} {w₁ w₂ : List (ℕ × Bool)}
    (h : LocalBraidEquiv N w₁ w₂) :
    kauffmanBracket N w₁ = kauffmanBracket N w₂ := by
  simpa using h.kauffmanBracket_eq [] []

/-- Formal inverse of a braid word. -/
private def invWord (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.reverse.map (fun g => (g.1, !g.2))

private lemma invWord_nil : invWord [] = [] := rfl

private lemma invWord_append (u v : List (ℕ × Bool)) :
    invWord (u ++ v) = invWord v ++ invWord u := by
  simp [invWord]

private lemma invWord_invWord (w : List (ℕ × Bool)) : invWord (invWord w) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    simp only [invWord, List.reverse_cons, List.map_append,
      List.reverse_append, List.map_cons, Bool.not_not] at ih ⊢
    exact congrArg (g :: ·) ih

private lemma validBraid_invWord {N : ℕ} {w : List (ℕ × Bool)} (hw : ValidBraid N w) :
    ValidBraid N (invWord w) := by
  intro g hg
  simp only [invWord, List.mem_map, List.mem_reverse] at hg
  rcases hg with ⟨g', hg', rfl⟩
  exact hw g' hg'

private lemma localBraidEquiv_invWord_cancel {N : ℕ} (w : List (ℕ × Bool)) (hw : ValidBraid N w) :
    LocalBraidEquiv N (w ++ invWord w) [] := by
  induction w with
  | nil => exact .refl []
  | cons g rest ih =>
    have hg : g.1 + 1 < N := hw g (by simp)
    have hrest : ValidBraid N rest := fun x hx => hw x (by simp [hx])
    have hstep : (g :: rest) ++ invWord (g :: rest) =
        [g] ++ (rest ++ invWord rest) ++ [(g.1, !g.2)] := by
      simp [invWord, List.append_assoc]
    rw [hstep]
    refine .trans (.congr_right [(g.1, !g.2)] (.congr_left [g] (ih hrest))) ?_
    simpa using LocalBraidEquiv.r2 g.1 g.2 hg

private lemma localBraidEquiv_invWord_cancel_left {N : ℕ} (w : List (ℕ × Bool))
    (hw : ValidBraid N w) :
    LocalBraidEquiv N (invWord w ++ w) [] := by
  have h := localBraidEquiv_invWord_cancel (invWord w) (validBraid_invWord hw)
  rwa [invWord_invWord] at h

private lemma localBraidEquiv_invWord_congr {N : ℕ} {w₁ w₂ : List (ℕ × Bool)}
    (h : LocalBraidEquiv N w₁ w₂) :
    LocalBraidEquiv N (invWord w₁) (invWord w₂) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr_left u _ ih =>
    rw [invWord_append, invWord_append]
    exact .congr_right (invWord u) ih
  | congr_right v _ ih =>
    rw [invWord_append, invWord_append]
    exact .congr_left (invWord v) ih
  | r2 i pos hi =>
    have h1 : invWord [(i, pos), (i, !pos)] = [(i, pos), (i, !pos)] := by simp [invWord]
    rw [h1, invWord_nil]
    exact .r2 i pos hi
  | far i j p₁ p₂ hfar =>
    have h1 : invWord [(i, p₁), (j, p₂)] = [(j, !p₂), (i, !p₁)] := by simp [invWord]
    have h2 : invWord [(j, p₂), (i, p₁)] = [(i, !p₁), (j, !p₂)] := by simp [invWord]
    rw [h1, h2]
    exact .symm (.far i j (!p₁) (!p₂) hfar)
  | r3 i pos hi =>
    have h1 : invWord [(i, pos), (i + 1, pos), (i, pos)] = [(i, !pos), (i + 1, !pos), (i, !pos)] := by
      simp [invWord]
    have h2 : invWord [(i + 1, pos), (i, pos), (i + 1, pos)] =
        [(i + 1, !pos), (i, !pos), (i + 1, !pos)] := by
      simp [invWord]
    rw [h1, h2]
    exact .r3 i (!pos) hi

/-- Far commutativity for two words whose generator indices are pairwise at distance `≥ 2`. -/
private lemma localBraidEquiv_far_words {N : ℕ} (u v : List (ℕ × Bool))
    (hsep : ∀ g₁ ∈ u, ∀ g₂ ∈ v, g₁.1 + 2 ≤ g₂.1 ∨ g₂.1 + 2 ≤ g₁.1) :
    LocalBraidEquiv N (u ++ v) (v ++ u) := by
  induction u with
  | nil => simpa using LocalBraidEquiv.refl v
  | cons a u ih =>
    have hu_sep : ∀ g₁ ∈ u, ∀ g₂ ∈ v, g₁.1 + 2 ≤ g₂.1 ∨ g₂.1 + 2 ≤ g₁.1 :=
      fun g₁ hg₁ g₂ hg₂ => hsep g₁ (by simp [hg₁]) g₂ hg₂
    have ha_sep : ∀ g₂ ∈ v, a.1 + 2 ≤ g₂.1 ∨ g₂.1 + 2 ≤ a.1 :=
      fun g₂ hg₂ => hsep a (by simp) g₂ hg₂
    have ha_comm : LocalBraidEquiv N (a :: v) (v ++ [a]) := by
      clear ih hu_sep hsep u
      induction v with
      | nil => exact .refl [a]
      | cons b v ihv =>
        have hab : LocalBraidEquiv N [a, b] [b, a] := by
          rcases ha_sep b (by simp) with h | h
          · exact .far a.1 b.1 a.2 b.2 h
          · exact .symm (.far b.1 a.1 b.2 a.2 h)
        have hstep1 : LocalBraidEquiv N (a :: b :: v) (b :: a :: v) := by
          simpa using LocalBraidEquiv.congr_right v hab
        have hstep2 : LocalBraidEquiv N (b :: a :: v) (b :: (v ++ [a])) := by
          simpa using LocalBraidEquiv.congr_left [b] (ihv (fun g₂ hg₂ => ha_sep g₂ (by simp [hg₂])))
        exact .trans hstep1 hstep2
    have h1 : LocalBraidEquiv N ((a :: u) ++ v) ([a] ++ (v ++ u)) := by
      simpa using LocalBraidEquiv.congr_left [a] (ih hu_sep)
    have h2 : LocalBraidEquiv N ([a] ++ (v ++ u)) (v ++ (a :: u)) := by
      simpa [List.append_assoc] using LocalBraidEquiv.congr_right u ha_comm
    exact .trans h1 h2

/-! #### Basic properties of `stepPerm`, `braidColors`, `cableOffset`, `cableBlock`, `cableBraid` -/

private lemma stepPerm_involutive (n i : ℕ) (j : Fin n) :
    stepPerm n i (stepPerm n i j) = j := by
  apply Fin.ext
  simp only [stepPerm]
  split_ifs <;> simp_all <;> omega

private lemma stepPerm_at_i {n i : ℕ} (hi : i + 1 < n) :
    stepPerm n i ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
  simp [stepPerm, hi]

private lemma stepPerm_at_succ {n i : ℕ} (hi : i + 1 < n) :
    stepPerm n i ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
  have hi' : i < n := by omega
  simp [stepPerm, hi']

private lemma stepPerm_other {n i : ℕ} (j : Fin n) (h1 : j.val ≠ i) (h2 : j.val ≠ i + 1) :
    stepPerm n i j = j := by
  simp [stepPerm, h1, h2]

private lemma stepPerm_far_comm (n i j : ℕ) (hfar : i + 2 ≤ j) (x : Fin n) :
    stepPerm n i (stepPerm n j x) = stepPerm n j (stepPerm n i x) := by
  by_cases hx1 : x.val = i
  · by_cases hi : i + 1 < n
    · have hxj1 : x.val ≠ j := by omega
      have hxj2 : x.val ≠ j + 1 := by omega
      rw [stepPerm_other x hxj1 hxj2]
      have hx_eq : x = ⟨i, by omega⟩ := Fin.ext hx1
      rw [hx_eq, stepPerm_at_i hi, stepPerm_other ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
    · have h1 : stepPerm n i x = x := by simp [stepPerm, hx1, hi]
      have h2 : stepPerm n j x = x := stepPerm_other x (by omega) (by omega)
      rw [h2, h1, h2]
  · by_cases hx2 : x.val = i + 1
    · have hi : i + 1 < n := by omega
      have hxj1 : x.val ≠ j := by omega
      have hxj2 : x.val ≠ j + 1 := by omega
      rw [stepPerm_other x hxj1 hxj2]
      have hx_eq : x = ⟨i + 1, hi⟩ := Fin.ext hx2
      rw [hx_eq, stepPerm_at_succ hi, stepPerm_other ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
    · by_cases hxj1 : x.val = j
      · by_cases hj : j + 1 < n
        · rw [stepPerm_other x hx1 hx2]
          have hx_eq : x = ⟨j, by omega⟩ := Fin.ext hxj1
          rw [hx_eq, stepPerm_at_i hj, stepPerm_other ⟨j + 1, hj⟩ (by dsimp; omega) (by dsimp; omega)]
        · have h1 : stepPerm n j x = x := by simp [stepPerm, hxj1, hj]
          have h2 : stepPerm n i x = x := stepPerm_other x hx1 hx2
          rw [h2, h1, h2]
      · by_cases hxj2 : x.val = j + 1
        · have hj : j + 1 < n := by omega
          rw [stepPerm_other x hx1 hx2]
          have hx_eq : x = ⟨j + 1, hj⟩ := Fin.ext hxj2
          rw [hx_eq, stepPerm_at_succ hj, stepPerm_other ⟨j, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        · rw [stepPerm_other x hxj1 hxj2, stepPerm_other x hx1 hx2, stepPerm_other x hxj1 hxj2]

private lemma stepPerm_r3 (n i : ℕ) (hi : i + 2 < n) (x : Fin n) :
    stepPerm n i (stepPerm n (i + 1) (stepPerm n i x)) =
      stepPerm n (i + 1) (stepPerm n i (stepPerm n (i + 1) x)) := by
  have hi1 : i + 1 < n := by omega
  by_cases hx0 : x.val = i
  · have hxeq : x = ⟨i, by omega⟩ := Fin.ext hx0
    rw [hxeq, stepPerm_at_i hi1, stepPerm_at_i hi, stepPerm_other ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
        stepPerm_other ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega), stepPerm_at_i hi1, stepPerm_at_i hi]
  · by_cases hx1 : x.val = i + 1
    · have hxeq : x = ⟨i + 1, hi1⟩ := Fin.ext hx1
      rw [hxeq, stepPerm_at_succ hi1, stepPerm_other ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_i hi1, stepPerm_at_i hi, stepPerm_other ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega),
          stepPerm_at_succ hi]
    · by_cases hx2 : x.val = i + 2
      · have hxeq : x = ⟨i + 2, hi⟩ := Fin.ext hx2
        rw [hxeq, stepPerm_other ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega), stepPerm_at_succ hi,
            stepPerm_at_succ hi1, stepPerm_other ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      · rw [stepPerm_other x hx0 hx1, stepPerm_other x hx1 hx2, stepPerm_other x hx0 hx1,
            stepPerm_other x hx1 hx2]

private lemma sum_comp_stepPerm (n i : ℕ) (c : Fin n → ℕ) :
    ∑ j : Fin n, c (stepPerm n i j) = ∑ j : Fin n, c j := by
  let e : Fin n ≃ Fin n :=
    { toFun := stepPerm n i
      invFun := stepPerm n i
      left_inv := stepPerm_involutive n i
      right_inv := stepPerm_involutive n i }
  exact Fintype.sum_equiv e (fun j => c (e j)) c (fun _ => rfl)

private lemma braidColors_append (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ) :
    braidColors n (u ++ v) c = braidColors n v (braidColors n u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons g rest ih => exact ih (fun j => c (stepPerm n g.1 j))

private lemma sum_braidColors (n : ℕ) (w : List (ℕ × Bool)) (c : Fin n → ℕ) :
    ∑ j : Fin n, braidColors n w c j = ∑ j : Fin n, c j := by
  induction w generalizing c with
  | nil => rfl
  | cons g rest ih =>
    simpa [braidColors, sum_comp_stepPerm] using ih (fun j => c (stepPerm n g.1 j))

private lemma cableBraid_append (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ) :
    cableBraid n (u ++ v) c = cableBraid n u c ++ cableBraid n v (braidColors n u c) := by
  induction u generalizing c with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    simp only [List.cons_append, cableBraid, braidColors, List.append_assoc]
    exact congrArg _ (ih (fun j => c (stepPerm n i j)))

private lemma cableOffset_le_sum (n : ℕ) (c : Fin n → ℕ) (i : ℕ) :
    cableOffset n c i ≤ ∑ j : Fin n, c j := by
  unfold cableOffset
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

private lemma cableOffset_succ (n : ℕ) (c : Fin n → ℕ) (i : ℕ) (hi : i < n) :
    cableOffset n c (i + 1) = cableOffset n c i + c ⟨i, hi⟩ := by
  unfold cableOffset
  have hsum : ∀ j : Fin n,
      (if j.val < i + 1 then c j else 0) =
      (if j.val < i then c j else 0) + (if j = ⟨i, hi⟩ then c j else 0) := by
    intro j
    by_cases h1 : j.val < i
    · have h2 : j.val < i + 1 := by omega
      have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; dsimp at h1; omega
      simp [h1, h2, hne]
    · by_cases h2 : j.val = i
      · have heq : j = ⟨i, hi⟩ := Fin.ext h2
        simp [heq]
      · have hnot : ¬ j.val < i + 1 := by omega
        have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; dsimp at h2; omega
        simp [h1, hnot, hne]
  simp_rw [hsum, Finset.sum_add_distrib]
  simp

private lemma cableOffset_stepPerm_eq (n i k : ℕ) (c : Fin n → ℕ) (hi : i + 1 < n)
    (hk : k ≠ i + 1) :
    cableOffset n (fun j => c (stepPerm n i j)) k = cableOffset n c k := by
  unfold cableOffset
  let e : Fin n ≃ Fin n :=
    { toFun := stepPerm n i
      invFun := stepPerm n i
      left_inv := stepPerm_involutive n i
      right_inv := stepPerm_involutive n i }
  have hiff : ∀ j : Fin n, (e j).val < k ↔ j.val < k := fun j => by
    change (stepPerm n i j).val < k ↔ j.val < k
    by_cases hj1 : j.val = i
    · have heq : j = ⟨i, by omega⟩ := Fin.ext hj1
      rw [heq, stepPerm_at_i hi]; dsimp; omega
    · by_cases hj2 : j.val = i + 1
      · have heq : j = ⟨i + 1, hi⟩ := Fin.ext hj2
        rw [heq, stepPerm_at_succ hi]; dsimp; omega
      · rw [stepPerm_other j hj1 hj2]
  have hrew : (∑ j : Fin n, if j.val < k then c (stepPerm n i j) else 0) =
      ∑ j : Fin n, if (e j).val < k then c (e j) else 0 :=
    Finset.sum_congr rfl fun j _ => by simp only [hiff j]; rfl
  rw [hrew]
  exact Fintype.sum_equiv e
    (fun j => if (e j).val < k then c (e j) else 0)
    (fun j => if j.val < k then c j else 0)
    (fun _ => rfl)

private lemma cableOffset_add_two_le_sum (n : ℕ) (c : Fin n → ℕ) (i : ℕ) (hi : i + 1 < n) :
    cableOffset n c i + c ⟨i, by omega⟩ + c ⟨i + 1, hi⟩ ≤ ∑ j : Fin n, c j := by
  rw [← cableOffset_succ n c i (by omega), ← cableOffset_succ n c (i + 1) hi]
  exact cableOffset_le_sum n c (i + 2)

private lemma cableOffset_add_three_le_sum (n : ℕ) (c : Fin n → ℕ) (i : ℕ) (hi : i + 2 < n) :
    cableOffset n c i + c ⟨i, by omega⟩ + c ⟨i + 1, by omega⟩ + c ⟨i + 2, hi⟩ ≤
      ∑ j : Fin n, c j := by
  rw [← cableOffset_succ n c i (by omega), ← cableOffset_succ n c (i + 1) (by omega),
      ← cableOffset_succ n c (i + 2) hi]
  exact cableOffset_le_sum n c (i + 3)

private lemma cableOffset_add_two_le_of_far (n : ℕ) (c : Fin n → ℕ) (i j : ℕ)
    (hfar : i + 2 ≤ j) (hj : j < n) :
    cableOffset n c i + c ⟨i, by omega⟩ + c ⟨i + 1, by omega⟩ ≤ cableOffset n c j := by
  rw [← cableOffset_succ n c i (by omega), ← cableOffset_succ n c (i + 1) (by omega)]
  unfold cableOffset
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs <;> omega

/-! #### Part 2: Agreement with ordinary Kauffman bracket when all colors are 1 -/

private lemma cableOffset_ones (n i : ℕ) (hi : i ≤ n) :
    cableOffset n (fun _ => 1) i = i := by
  induction i with
  | zero => simp [cableOffset]
  | succ i ih =>
    rw [cableOffset_succ n (fun _ => 1) i (by omega), ih (by omega)]

private lemma cableBlock_one_one (p : ℕ) (pos : Bool) :
    cableBlock p 1 1 pos = [(p, pos)] := by
  cases pos <;> simp [cableBlock, cableBlockPos]

private lemma cableBraid_ones (n : ℕ) (w : List (ℕ × Bool)) (hvalid : ValidBraid n w) :
    cableBraid n w (fun _ => 1) = w := by
  induction w with
  | nil => rfl
  | cons g rest ih =>
    rcases g with ⟨i, pos⟩
    have hi : i + 1 < n := hvalid (i, pos) (by simp)
    have hrest : ValidBraid n rest := fun x hx => hvalid x (by simp [hx])
    have hi0 : i < n := by omega
    simp only [cableBraid, hi0, hi, ↓reduceDIte, cableOffset_ones n i (by omega),
      cableBlock_one_one, List.singleton_append]
    exact congrArg ((i, pos) :: ·) (ih hrest)

/-- Part 2: When all strands have color 1, `coloredBracket` equals `kauffmanBracket`. -/
private lemma coloredBracket_ones (n : ℕ) (w : List (ℕ × Bool)) (hvalid : ValidBraid n w) :
    coloredBracket n w (fun _ => 1) = kauffmanBracket n w := by
  unfold coloredBracket
  rw [cableBraid_ones n w hvalid]
  simp

/-! #### Cabling row/block structure and Part 3 (Colored Braid & Markov I Invariance) -/

/-- A single row of `b` positive crossings starting at strand `p`: `σ_p σ_{p+1} ⋯ σ_{p+b-1}`. -/
private def cableRow (p b : ℕ) : List (ℕ × Bool) :=
  (List.range b).map (fun col => (p + col, true))

private lemma cableRow_zero (p : ℕ) : cableRow p 0 = [] := rfl

private lemma cableRow_succ_right (p b : ℕ) :
    cableRow p (b + 1) = cableRow p b ++ [(p + b, true)] := by
  simp [cableRow, List.range_succ]

private lemma cableRow_succ_left (p b : ℕ) :
    cableRow p (b + 1) = (p, true) :: cableRow (p + 1) b := by
  simp only [cableRow, List.range_succ_eq_map, List.map_cons, List.map_map, add_zero]
  congr 1
  refine List.map_congr_left fun col _ => ?_
  simp only [Function.comp_apply, Prod.mk.injEq, and_true]
  omega

private lemma cableBlockPos_zero_left (p b : ℕ) : cableBlockPos p 0 b = [] := rfl

private lemma cableBlockPos_succ_left (p a b : ℕ) :
    cableBlockPos p (a + 1) b = cableRow (p + a) b ++ cableBlockPos p a b := by
  simp [cableBlockPos, cableRow, List.range_succ]

private lemma cableRow_mem {p b : ℕ} {g : ℕ × Bool} (hg : g ∈ cableRow p b) :
    p ≤ g.1 ∧ g.1 + 1 ≤ p + b ∧ g.2 = true := by
  simp only [cableRow, List.mem_map, List.mem_range] at hg
  rcases hg with ⟨col, hcol, rfl⟩
  exact ⟨by omega, by omega, rfl⟩

private lemma cableBlockPos_mem {p a b : ℕ} {g : ℕ × Bool} (hg : g ∈ cableBlockPos p a b) :
    p ≤ g.1 ∧ g.1 + 2 ≤ p + a + b ∧ g.2 = true := by
  simp only [cableBlockPos, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at hg
  rcases hg with ⟨r, hr, col, hcol, rfl⟩
  exact ⟨by omega, by omega, rfl⟩

private lemma cableBlock_mem {p a b : ℕ} {pos : Bool} {g : ℕ × Bool}
    (hg : g ∈ cableBlock p a b pos) :
    p ≤ g.1 ∧ g.1 + 2 ≤ p + a + b := by
  cases pos
  · simp only [cableBlock, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at hg
    rcases hg with ⟨g', hg', rfl⟩
    have h := cableBlockPos_mem hg'
    exact ⟨h.1, by omega⟩
  · simp only [cableBlock, ↓reduceIte] at hg
    have h := cableBlockPos_mem hg
    exact ⟨h.1, h.2.1⟩

private lemma cableBlock_false_eq_invWord (p a b : ℕ) :
    cableBlock p a b false = invWord (cableBlockPos p b a) := by
  simp only [cableBlock, Bool.false_eq_true, ↓reduceIte, invWord]
  refine List.map_congr_left fun g hg => ?_
  rw [List.mem_reverse] at hg
  have h := cableBlockPos_mem hg
  simp [h.2.2]

private lemma validBraid_cableBlock {N p a b : ℕ} {pos : Bool} (hle : p + a + b ≤ N) :
    ValidBraid N (cableBlock p a b pos) := by
  intro g hg
  have h := cableBlock_mem hg
  omega

/-- Part 3a (block level): `cableBlock p a b pos ++ cableBlock p b a (!pos)` cancels under
`LocalBraidEquiv`. -/
private lemma localBraidEquiv_cableBlock_r2 {N p a b : ℕ} (pos : Bool) (hle : p + a + b ≤ N) :
    LocalBraidEquiv N (cableBlock p a b pos ++ cableBlock p b a (!pos)) [] := by
  cases pos
  · simp only [Bool.not_false, cableBlock_false_eq_invWord]
    have hvalid : ValidBraid N (cableBlockPos p b a) := by
      simpa [cableBlock] using validBraid_cableBlock (N := N) (p := p) (a := b) (b := a) (pos := true) (by omega)
    exact localBraidEquiv_invWord_cancel_left (cableBlockPos p b a) hvalid
  · simp only [Bool.not_true, cableBlock_false_eq_invWord]
    have hvalid : ValidBraid N (cableBlockPos p a b) := by
      simpa [cableBlock] using validBraid_cableBlock (N := N) (p := p) (a := a) (b := b) (pos := true) hle
    exact localBraidEquiv_invWord_cancel (cableBlockPos p a b) hvalid

/-- Part 3a: Colored Reidemeister II invariance. -/
private lemma colored_r2 (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ)
    (hvalid : ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v)) :
    coloredBracket n (u ++ (i, pos) :: (i, !pos) :: v) c = coloredBracket n (u ++ v) c := by
  have hi : i + 1 < n := hvalid (i, pos) (by simp)
  have hi0 : i < n := by omega
  unfold coloredBracket
  rw [cableBraid_append, cableBraid_append]
  set c' := braidColors n u c
  have hc_sum : ∑ j : Fin n, c' j = ∑ j : Fin n, c j := sum_braidColors n u c
  have hcolors_back : braidColors n [(i, pos), (i, !pos)] c' = c' := by
    funext j; simp [braidColors, stepPerm_involutive]
  have hc_step_i : c' (stepPerm n i ⟨i, hi0⟩) = c' ⟨i + 1, hi⟩ := by
    rw [stepPerm_at_i hi]
  have hc_step_succ : c' (stepPerm n i ⟨i + 1, hi⟩) = c' ⟨i, hi0⟩ := by
    rw [stepPerm_at_succ hi]
  have hoff_eq : cableOffset n (fun j => c' (stepPerm n i j)) i = cableOffset n c' i :=
    cableOffset_stepPerm_eq n i i c' hi (by omega)
  have hmid : cableBraid n ((i, pos) :: (i, !pos) :: v) c' =
      (cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) pos ++
       cableBlock (cableOffset n c' i) (c' ⟨i + 1, hi⟩) (c' ⟨i, hi0⟩) (!pos)) ++
      cableBraid n v c' := by
    have hback : (fun j => c' (stepPerm n i (stepPerm n i j))) = c' := by
      funext j; rw [stepPerm_involutive]
    simp only [cableBraid, hi0, hi, ↓reduceDIte, hoff_eq, hc_step_i, hc_step_succ, hback,
      List.append_assoc]
  rw [hmid]
  have hle : cableOffset n c' i + c' ⟨i, hi0⟩ + c' ⟨i + 1, hi⟩ ≤ ∑ j : Fin n, c j := by
    rw [← hc_sum]; exact cableOffset_add_two_le_sum n c' i hi
  have heq : LocalBraidEquiv (∑ j : Fin n, c j)
      (cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) pos ++
       cableBlock (cableOffset n c' i) (c' ⟨i + 1, hi⟩) (c' ⟨i, hi0⟩) (!pos)) [] :=
    localBraidEquiv_cableBlock_r2 pos hle
  simpa [List.append_assoc] using heq.kauffmanBracket_eq (cableBraid n u c) (cableBraid n v c')

/-- Part 3b: Colored far commutativity. -/
private lemma colored_far_comm (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool)
    (c : Fin n → ℕ) (hfar : i + 2 ≤ j)
    (hvalid : ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v)) :
    coloredBracket n (u ++ (i, p₁) :: (j, p₂) :: v) c =
      coloredBracket n (u ++ (j, p₂) :: (i, p₁) :: v) c := by
  have hi : i + 1 < n := hvalid (i, p₁) (by simp)
  have hj : j + 1 < n := hvalid (j, p₂) (by simp)
  have hi0 : i < n := by omega
  have hj0 : j < n := by omega
  unfold coloredBracket
  rw [cableBraid_append, cableBraid_append]
  set c' := braidColors n u c
  have hoff_i : cableOffset n (fun x => c' (stepPerm n j x)) i = cableOffset n c' i :=
    cableOffset_stepPerm_eq n j i c' hj (by omega)
  have hoff_j : cableOffset n (fun x => c' (stepPerm n i x)) j = cableOffset n c' j :=
    cableOffset_stepPerm_eq n i j c' hi (by omega)
  have hci0 : c' (stepPerm n j ⟨i, hi0⟩) = c' ⟨i, hi0⟩ := by
    rw [stepPerm_other ⟨i, hi0⟩ (by dsimp; omega) (by dsimp; omega)]
  have hci1 : c' (stepPerm n j ⟨i + 1, hi⟩) = c' ⟨i + 1, hi⟩ := by
    rw [stepPerm_other ⟨i + 1, hi⟩ (by dsimp; omega) (by dsimp; omega)]
  have hcj0 : c' (stepPerm n i ⟨j, hj0⟩) = c' ⟨j, hj0⟩ := by
    rw [stepPerm_other ⟨j, hj0⟩ (by dsimp; omega) (by dsimp; omega)]
  have hcj1 : c' (stepPerm n i ⟨j + 1, hj⟩) = c' ⟨j + 1, hj⟩ := by
    rw [stepPerm_other ⟨j + 1, hj⟩ (by dsimp; omega) (by dsimp; omega)]
  have hcomm_c : (fun x => c' (stepPerm n i (stepPerm n j x))) =
      (fun x => c' (stepPerm n j (stepPerm n i x))) := by
    funext x; rw [stepPerm_far_comm n i j hfar x]
  have hmid1 : cableBraid n ((i, p₁) :: (j, p₂) :: v) c' =
      (cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) p₁ ++
       cableBlock (cableOffset n c' j) (c' ⟨j, hj0⟩) (c' ⟨j + 1, hj⟩) p₂) ++
      cableBraid n v (fun x => c' (stepPerm n i (stepPerm n j x))) := by
    simp only [cableBraid, hi0, hi, hj0, hj, ↓reduceDIte, hoff_j, hcj0, hcj1, List.append_assoc]
  have hmid2 : cableBraid n ((j, p₂) :: (i, p₁) :: v) c' =
      (cableBlock (cableOffset n c' j) (c' ⟨j, hj0⟩) (c' ⟨j + 1, hj⟩) p₂ ++
       cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) p₁) ++
      cableBraid n v (fun x => c' (stepPerm n i (stepPerm n j x))) := by
    simp only [cableBraid, hi0, hi, hj0, hj, ↓reduceDIte, hoff_i, hci0, hci1, ← hcomm_c,
      List.append_assoc]
  rw [hmid1, hmid2]
  have hle : cableOffset n c' i + c' ⟨i, hi0⟩ + c' ⟨i + 1, hi⟩ ≤ cableOffset n c' j :=
    cableOffset_add_two_le_of_far n c' i j hfar hj0
  have heq : LocalBraidEquiv (∑ x : Fin n, c x)
      (cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) p₁ ++
       cableBlock (cableOffset n c' j) (c' ⟨j, hj0⟩) (c' ⟨j + 1, hj⟩) p₂)
      (cableBlock (cableOffset n c' j) (c' ⟨j, hj0⟩) (c' ⟨j + 1, hj⟩) p₂ ++
       cableBlock (cableOffset n c' i) (c' ⟨i, hi0⟩) (c' ⟨i + 1, hi⟩) p₁) := by
    refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inl ?_
    have h1 := cableBlock_mem hg₁
    have h2 := cableBlock_mem hg₂
    omega
  simpa [List.append_assoc] using
    heq.kauffmanBracket_eq (cableBraid n u c)
      (cableBraid n v (fun x => c' (stepPerm n i (stepPerm n j x))))

/-- Step 1 of colored R3: pulling one generator `σ_p` past two adjacent rows of length `c`. -/
private lemma localBraidEquiv_r3_row1 {N : ℕ} :
    ∀ (c p : ℕ), p + 2 + c ≤ N →
      LocalBraidEquiv N
        ([(p, true)] ++ cableRow (p + 1) c ++ cableRow p c)
        (cableRow (p + 1) c ++ cableRow p c ++ [(p + c, true)])
  | 0, p, _ => by simp [cableRow_zero]; exact .refl _
  | c + 1, p, hle => by
    rw [cableRow_succ_left (p + 1) c, cableRow_succ_left p c]
    have hfar1 : LocalBraidEquiv N (cableRow (p + 1 + 1) c ++ [(p, true)])
        ([(p, true)] ++ cableRow (p + 1 + 1) c) := by
      refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inr ?_
      have h1 := cableRow_mem hg₁
      simp only [List.mem_singleton] at hg₂; subst hg₂; omega
    have hstep1 : LocalBraidEquiv N
        ([(p, true)] ++ ((p + 1, true) :: cableRow (p + 1 + 1) c) ++ ((p, true) :: cableRow (p + 1) c))
        ([(p, true), (p + 1, true), (p, true)] ++ cableRow (p + 1 + 1) c ++ cableRow (p + 1) c) := by
      have := LocalBraidEquiv.congr_left [(p, true), (p + 1, true)]
        (LocalBraidEquiv.congr_right (cableRow (p + 1) c) hfar1)
      simpa [List.append_assoc] using this
    have hstep2 : LocalBraidEquiv N
        ([(p, true), (p + 1, true), (p, true)] ++ cableRow (p + 1 + 1) c ++ cableRow (p + 1) c)
        ([(p + 1, true), (p, true), (p + 1, true)] ++ cableRow (p + 1 + 1) c ++ cableRow (p + 1) c) := by
      simpa [List.append_assoc] using
        LocalBraidEquiv.congr_right (cableRow (p + 1 + 1) c ++ cableRow (p + 1) c)
          (LocalBraidEquiv.r3 (N := N) p true (by omega))
    have hih := localBraidEquiv_r3_row1 (N := N) c (p + 1) (by omega)
    have hstep3 : LocalBraidEquiv N
        ([(p + 1, true), (p, true), (p + 1, true)] ++ cableRow (p + 1 + 1) c ++ cableRow (p + 1) c)
        ([(p + 1, true), (p, true)] ++ (cableRow (p + 1 + 1) c ++ cableRow (p + 1) c ++ [(p + 1 + c, true)])) := by
      simpa [List.append_assoc] using LocalBraidEquiv.congr_left [(p + 1, true), (p, true)] hih
    have hstep4 : LocalBraidEquiv N
        ([(p + 1, true), (p, true)] ++ (cableRow (p + 1 + 1) c ++ cableRow (p + 1) c ++ [(p + 1 + c, true)]))
        (((p + 1, true) :: cableRow (p + 1 + 1) c) ++ ((p, true) :: cableRow (p + 1) c) ++ [(p + (c + 1), true)]) := by
      have hidx : p + 1 + c = p + (c + 1) := by omega
      rw [hidx]
      have := LocalBraidEquiv.congr_left [(p + 1, true)]
        (LocalBraidEquiv.congr_right (cableRow (p + 1) c ++ [(p + (c + 1), true)]) (.symm hfar1))
      simpa [List.append_assoc] using this
    exact .trans hstep1 (.trans hstep2 (.trans hstep3 hstep4))

/-- Step 2 of colored R3: pulling a single strand (`a = 1`) past blocks of widths `b` and `c`. -/
private lemma localBraidEquiv_r3_one {N : ℕ} :
    ∀ (b c p : ℕ), p + 1 + b + c ≤ N →
      LocalBraidEquiv N
        (cableRow p b ++ cableRow (p + b) c ++ cableBlockPos p b c)
        (cableBlockPos (p + 1) b c ++ cableRow p c ++ cableRow (p + c) b)
  | 0, c, p, _ => by simp [cableRow_zero, cableBlockPos_zero_left]; exact .refl _
  | b + 1, c, p, hle => by
    rw [cableRow_succ_right p b, cableBlockPos_succ_left p b c,
        cableBlockPos_succ_left (p + 1) b c, cableRow_succ_right (p + c) b]
    have hrow1 : LocalBraidEquiv N
        ([(p + b, true)] ++ cableRow (p + b + 1) c ++ cableRow (p + b) c)
        (cableRow (p + b + 1) c ++ cableRow (p + b) c ++ [(p + b + c, true)]) :=
      localBraidEquiv_r3_row1 c (p + b) (by omega)
    have hstep1 : LocalBraidEquiv N
        (cableRow p b ++ [(p + b, true)] ++ cableRow (p + (b + 1)) c ++
          (cableRow (p + b) c ++ cableBlockPos p b c))
        (cableRow p b ++ cableRow (p + b + 1) c ++ cableRow (p + b) c ++
          [(p + b + c, true)] ++ cableBlockPos p b c) := by
      have hidx : p + (b + 1) = p + b + 1 := by omega
      rw [hidx]
      have := LocalBraidEquiv.congr_left (cableRow p b)
        (LocalBraidEquiv.congr_right (cableBlockPos p b c) hrow1)
      simpa [List.append_assoc] using this
    have hfar_l : LocalBraidEquiv N (cableRow p b ++ cableRow (p + b + 1) c)
        (cableRow (p + b + 1) c ++ cableRow p b) := by
      refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inl ?_
      have h1 := cableRow_mem hg₁; have h2 := cableRow_mem hg₂; omega
    have hfar_r : LocalBraidEquiv N ([(p + b + c, true)] ++ cableBlockPos p b c)
        (cableBlockPos p b c ++ [(p + b + c, true)]) := by
      refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inr ?_
      simp only [List.mem_singleton] at hg₁; subst hg₁
      have h2 := cableBlockPos_mem hg₂; omega
    have hstep2 : LocalBraidEquiv N
        (cableRow p b ++ cableRow (p + b + 1) c ++ cableRow (p + b) c ++
          [(p + b + c, true)] ++ cableBlockPos p b c)
        (cableRow (p + b + 1) c ++ (cableRow p b ++ cableRow (p + b) c ++ cableBlockPos p b c) ++
          [(p + b + c, true)]) := by
      have ha := LocalBraidEquiv.congr_right (cableRow (p + b) c ++ [(p + b + c, true)] ++ cableBlockPos p b c) hfar_l
      have hb := LocalBraidEquiv.congr_left (cableRow (p + b + 1) c ++ cableRow p b ++ cableRow (p + b) c) hfar_r
      exact .trans (by simpa [List.append_assoc] using ha) (by simpa [List.append_assoc] using hb)
    have hih := localBraidEquiv_r3_one (N := N) b c p (by omega)
    have hstep3 : LocalBraidEquiv N
        (cableRow (p + b + 1) c ++ (cableRow p b ++ cableRow (p + b) c ++ cableBlockPos p b c) ++
          [(p + b + c, true)])
        (cableRow (p + 1 + b) c ++ cableBlockPos (p + 1) b c ++ cableRow p c ++
          (cableRow (p + c) b ++ [(p + c + b, true)])) := by
      have h1 : p + b + 1 = p + 1 + b := by omega
      have h2 : p + b + c = p + c + b := by omega
      rw [h1, h2]
      have := LocalBraidEquiv.congr_left (cableRow (p + 1 + b) c)
        (LocalBraidEquiv.congr_right [(p + c + b, true)] hih)
      simpa [List.append_assoc] using this
    exact .trans hstep1 (.trans hstep2 hstep3)

/-- Step 3 of colored R3 (positive case): full Yang–Baxter equation for `cableBlockPos`. -/
private lemma localBraidEquiv_r3_pos {N : ℕ} :
    ∀ (a b c p : ℕ), p + a + b + c ≤ N →
      LocalBraidEquiv N
        (cableBlockPos p a b ++ cableBlockPos (p + b) a c ++ cableBlockPos p b c)
        (cableBlockPos (p + a) b c ++ cableBlockPos p a c ++ cableBlockPos (p + c) a b)
  | 0, b, c, p, _ => by simp [cableBlockPos_zero_left]; exact .refl _
  | a + 1, b, c, p, hle => by
    rw [cableBlockPos_succ_left p a b, cableBlockPos_succ_left (p + b) a c,
        cableBlockPos_succ_left p a c, cableBlockPos_succ_left (p + c) a b]
    have hfar1 : LocalBraidEquiv N (cableBlockPos p a b ++ cableRow (p + b + a) c)
        (cableRow (p + b + a) c ++ cableBlockPos p a b) := by
      refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inl ?_
      have h1 := cableBlockPos_mem hg₁; have h2 := cableRow_mem hg₂; omega
    have hstep1 : LocalBraidEquiv N
        ((cableRow (p + a) b ++ cableBlockPos p a b) ++
          (cableRow (p + b + a) c ++ cableBlockPos (p + b) a c) ++ cableBlockPos p b c)
        (cableRow (p + a) b ++ cableRow (p + a + b) c ++
          (cableBlockPos p a b ++ cableBlockPos (p + b) a c ++ cableBlockPos p b c)) := by
      have hidx : p + b + a = p + a + b := by omega
      rw [hidx]
      have := LocalBraidEquiv.congr_left (cableRow (p + a) b)
        (LocalBraidEquiv.congr_right (cableBlockPos (p + b) a c ++ cableBlockPos p b c)
          (by simpa [hidx] using hfar1))
      simpa [List.append_assoc] using this
    have hih := localBraidEquiv_r3_pos (N := N) a b c p (by omega)
    have hstep2 : LocalBraidEquiv N
        (cableRow (p + a) b ++ cableRow (p + a + b) c ++
          (cableBlockPos p a b ++ cableBlockPos (p + b) a c ++ cableBlockPos p b c))
        ((cableRow (p + a) b ++ cableRow (p + a + b) c ++ cableBlockPos (p + a) b c) ++
          cableBlockPos p a c ++ cableBlockPos (p + c) a b) := by
      have := LocalBraidEquiv.congr_left (cableRow (p + a) b ++ cableRow (p + a + b) c) hih
      simpa [List.append_assoc] using this
    have hone := localBraidEquiv_r3_one (N := N) b c (p + a) (by omega)
    have hstep3 : LocalBraidEquiv N
        ((cableRow (p + a) b ++ cableRow (p + a + b) c ++ cableBlockPos (p + a) b c) ++
          cableBlockPos p a c ++ cableBlockPos (p + c) a b)
        (cableBlockPos (p + a + 1) b c ++ cableRow (p + a) c ++
          (cableRow (p + a + c) b ++ cableBlockPos p a c) ++ cableBlockPos (p + c) a b) := by
      have := LocalBraidEquiv.congr_right (cableBlockPos p a c ++ cableBlockPos (p + c) a b) hone
      simpa [List.append_assoc] using this
    have hfar2 : LocalBraidEquiv N (cableRow (p + a + c) b ++ cableBlockPos p a c)
        (cableBlockPos p a c ++ cableRow (p + a + c) b) := by
      refine localBraidEquiv_far_words _ _ fun g₁ hg₁ g₂ hg₂ => Or.inr ?_
      have h1 := cableRow_mem hg₁; have h2 := cableBlockPos_mem hg₂; omega
    have hstep4 : LocalBraidEquiv N
        (cableBlockPos (p + a + 1) b c ++ cableRow (p + a) c ++
          (cableRow (p + a + c) b ++ cableBlockPos p a c) ++ cableBlockPos (p + c) a b)
        (cableBlockPos (p + (a + 1)) b c ++ (cableRow (p + a) c ++ cableBlockPos p a c) ++
          (cableRow (p + c + a) b ++ cableBlockPos (p + c) a b)) := by
      have h1 : p + a + 1 = p + (a + 1) := by omega
      have h2 : p + a + c = p + c + a := by omega
      rw [h1, h2]
      have := LocalBraidEquiv.congr_left (cableBlockPos (p + (a + 1)) b c ++ cableRow (p + a) c)
        (LocalBraidEquiv.congr_right (cableBlockPos (p + c) a b) (by simpa [h2] using hfar2))
      simpa [List.append_assoc] using this
    exact .trans hstep1 (.trans hstep2 (.trans hstep3 hstep4))

/-- Block-level colored R3 for both signs `pos : Bool`. -/
private lemma localBraidEquiv_cableBlock_r3 {N : ℕ} (p a b c : ℕ) (pos : Bool)
    (hle : p + a + b + c ≤ N) :
    LocalBraidEquiv N
      (cableBlock p a b pos ++ cableBlock (p + b) a c pos ++ cableBlock p b c pos)
      (cableBlock (p + a) b c pos ++ cableBlock p a c pos ++ cableBlock (p + c) a b pos) := by
  cases pos
  · simp only [cableBlock_false_eq_invWord]
    have hpos := localBraidEquiv_r3_pos (N := N) c b a p (by omega)
    have hinv := localBraidEquiv_invWord_congr hpos
    simpa [invWord_append, List.append_assoc] using hinv
  · exact localBraidEquiv_r3_pos a b c p hle

/-- Part 3c: Colored Reidemeister III invariance. -/
private lemma colored_r3 (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ)
    (hi : i + 2 < n) :
    coloredBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) c =
      coloredBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c := by
  have hi1 : i + 1 < n := by omega
  have hi0 : i < n := by omega
  unfold coloredBracket
  rw [cableBraid_append, cableBraid_append]
  set c' := braidColors n u c
  have hc_sum : ∑ j : Fin n, c' j = ∑ j : Fin n, c j := sum_braidColors n u c
  set a := c' ⟨i, hi0⟩
  set b := c' ⟨i + 1, hi1⟩
  set d := c' ⟨i + 2, hi⟩
  set p := cableOffset n c' i
  -- After step 1 on LHS: c1 = c' ∘ s_i
  let c1 : Fin n → ℕ := fun x => c' (stepPerm n i x)
  -- After step 2 on LHS: c2 = c1 ∘ s_{i+1}
  let c2 : Fin n → ℕ := fun x => c1 (stepPerm n (i + 1) x)
  -- After step 3 on LHS: c3 = c2 ∘ s_i
  let c3 : Fin n → ℕ := fun x => c2 (stepPerm n i x)
  -- After step 1 on RHS: d1 = c' ∘ s_{i+1}
  let d1 : Fin n → ℕ := fun x => c' (stepPerm n (i + 1) x)
  -- After step 2 on RHS: d2 = d1 ∘ s_i
  let d2 : Fin n → ℕ := fun x => d1 (stepPerm n i x)
  -- After step 3 on RHS: d3 = d2 ∘ s_{i+1}
  let d3 : Fin n → ℕ := fun x => d2 (stepPerm n (i + 1) x)
  have hc3_eq_d3 : c3 = d3 := by
    funext x; simp only [c3, c2, c1, d3, d2, d1, stepPerm_r3 n i hi x]
  -- Offsets and values on LHS
  have hc1_i : c1 ⟨i, hi0⟩ = b := by simp [c1, stepPerm_at_i hi1, b]
  have hc1_i1 : c1 ⟨i + 1, hi1⟩ = a := by simp [c1, stepPerm_at_succ hi1, a]
  have hc1_i2 : c1 ⟨i + 2, hi⟩ = d := by
    simp [c1, stepPerm_other (i := i) ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega), d]
  have hoff_c1_i1 : cableOffset n c1 (i + 1) = p + b := by
    rw [cableOffset_succ n c1 i hi0, cableOffset_stepPerm_eq n i i c' hi1 (by omega), hc1_i]
  have hc2_i : c2 ⟨i, hi0⟩ = b := by
    simp [c2, stepPerm_other (i := i + 1) ⟨i, hi0⟩ (by dsimp; omega) (by dsimp; omega), hc1_i]
  have hc2_i1 : c2 ⟨i + 1, hi1⟩ = d := by simp [c2, stepPerm_at_i hi, hc1_i2]
  have hoff_c2_i : cableOffset n c2 i = p := by
    rw [cableOffset_stepPerm_eq n (i + 1) i c1 hi (by omega),
        cableOffset_stepPerm_eq n i i c' hi1 (by omega)]
  -- Offsets and values on RHS
  have hoff_c'_i1 : cableOffset n c' (i + 1) = p + a := cableOffset_succ n c' i hi0
  have hd1_i : d1 ⟨i, hi0⟩ = a := by
    simp [d1, stepPerm_other (i := i + 1) ⟨i, hi0⟩ (by dsimp; omega) (by dsimp; omega), a]
  have hd1_i1 : d1 ⟨i + 1, hi1⟩ = d := by simp [d1, stepPerm_at_i hi, d]
  have hd1_i2 : d1 ⟨i + 2, hi⟩ = b := by simp [d1, stepPerm_at_succ hi, b]
  have hoff_d1_i : cableOffset n d1 i = p :=
    cableOffset_stepPerm_eq n (i + 1) i c' hi (by omega)
  have hd2_i : d2 ⟨i, hi0⟩ = d := by simp [d2, stepPerm_at_i hi1, hd1_i1]
  have hd2_i1 : d2 ⟨i + 1, hi1⟩ = a := by simp [d2, stepPerm_at_succ hi1, hd1_i]
  have hd2_i2 : d2 ⟨i + 2, hi⟩ = b := by
    simp [d2, stepPerm_other (i := i) ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega), hd1_i2]
  have hoff_d2_i1 : cableOffset n d2 (i + 1) = p + d := by
    rw [cableOffset_succ n d2 i hi0, cableOffset_stepPerm_eq n i i d1 hi1 (by omega),
        hoff_d1_i, hd2_i]
  have hmid1 : cableBraid n ((i, pos) :: (i + 1, pos) :: (i, pos) :: v) c' =
      (cableBlock p a b pos ++ cableBlock (p + b) a d pos ++ cableBlock p b d pos) ++
      cableBraid n v c3 := by
    simp only [cableBraid, hi0, hi1, hi, ↓reduceDIte]
    change cableBlock p a b pos ++ (cableBlock (cableOffset n c1 (i + 1)) (c1 ⟨i + 1, hi1⟩) (c1 ⟨i + 2, hi⟩) pos ++
      (cableBlock (cableOffset n c2 i) (c2 ⟨i, hi0⟩) (c2 ⟨i + 1, hi1⟩) pos ++ cableBraid n v c3)) = _
    rw [hoff_c1_i1, hc1_i1, hc1_i2, hoff_c2_i, hc2_i, hc2_i1]
    simp [List.append_assoc]
  have hmid2 : cableBraid n ((i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c' =
      (cableBlock (p + a) b d pos ++ cableBlock p a d pos ++ cableBlock (p + d) a b pos) ++
      cableBraid n v c3 := by
    simp only [cableBraid, hi0, hi1, hi, ↓reduceDIte]
    change cableBlock (cableOffset n c' (i + 1)) b d pos ++
      (cableBlock (cableOffset n d1 i) (d1 ⟨i, hi0⟩) (d1 ⟨i + 1, hi1⟩) pos ++
      (cableBlock (cableOffset n d2 (i + 1)) (d2 ⟨i + 1, hi1⟩) (d2 ⟨i + 2, hi⟩) pos ++ cableBraid n v d3)) = _
    rw [hoff_c'_i1, hoff_d1_i, hd1_i, hd1_i1, hoff_d2_i1, hd2_i1, hd2_i2, ← hc3_eq_d3]
    simp [List.append_assoc]
  rw [hmid1, hmid2]
  have hle : p + a + b + d ≤ ∑ j : Fin n, c j := by
    rw [← hc_sum]; exact cableOffset_add_three_le_sum n c' i hi
  have heq := localBraidEquiv_cableBlock_r3 (N := ∑ j : Fin n, c j) p a b d pos hle
  simpa [List.append_assoc] using heq.kauffmanBracket_eq (cableBraid n u c) (cableBraid n v c3)

/-- Part 3d: Colored Markov I cyclic invariance. -/
private lemma colored_markov1 (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ)
    (hcomp : IsComponentColoring n (u ++ v) c) :
    coloredBracket n (u ++ v) c = coloredBracket n (v ++ u) (braidColors n u c) := by
  unfold coloredBracket
  rw [sum_braidColors, cableBraid_append, cableBraid_append]
  have hback : braidColors n v (braidColors n u c) = c := by
    rw [← braidColors_append]; exact hcomp
  rw [hback]
  exact kauffman_markov1 (∑ j : Fin n, c j) (cableBraid n u c) (cableBraid n v (braidColors n u c))


/-! ### Section 6: Part 4 (`H ⊔ U₁` Separation) and `theorem main` -/

/-- The empty `n`-strand braid has `n` closed loops. -/
private lemma numLoops_nil (n : ℕ) (s : Fin ([] : List (ℕ × Bool)).length → Bool) :
    numLoops n [] s = n := by
  unfold numLoops
  let := Classical.decRel (Relation.EqvGen (StateAdj n [] s))
  let e : Quotient (Relation.EqvGen.setoid (StateAdj n [] s)) ≃ Fin n :=
    { toFun := Quotient.lift (fun x => x.2) (by
        intro x y h
        induction h with
        | rel a b hab =>
          cases hab with
          | pass k => exact Fin.elim0 k
          | vertLeft k => exact Fin.elim0 k
          | vertRight k => exact Fin.elim0 k
          | cup k => exact Fin.elim0 k
          | cap k => exact Fin.elim0 k
          | close j => rfl
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
      invFun := fun j => Quotient.mk _ (⟨0, Nat.zero_lt_succ 0⟩, j)
      left_inv := fun q => Quotient.inductionOn q fun ⟨t, j⟩ => by
        have ht : t = ⟨0, Nat.zero_lt_succ 0⟩ := by apply Fin.ext; dsimp; have := t.isLt; simp at this; omega
        rw [ht]; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- A single cup-cap crossing at index `i` (`i + 1 < n`) on `n` strands has `n - 1` closed loops. -/
private lemma numLoops_single_cupcap (n i : ℕ) (hi : i + 1 < n) :
    numLoops n [(i, true)] (fun _ => true) = n - 1 := by
  unfold numLoops
  let := Classical.decRel (Relation.EqvGen (StateAdj n [(i, true)] (fun _ => true)))
  let proj : Fin n → Fin (n - 1) := fun j =>
    if h : j.val ≤ i then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
  let lift : Fin (n - 1) → Fin ([(i, true)] : List (ℕ × Bool)).length.succ × Fin n := fun m =>
    (⟨0, Nat.zero_lt_succ _⟩, if h : m.val ≤ i then ⟨m.val, by omega⟩ else ⟨m.val + 1, by omega⟩)
  have hproj_i : proj ⟨i, by omega⟩ = ⟨i, by omega⟩ := by simp [proj]
  have hproj_i1 : proj ⟨i + 1, hi⟩ = ⟨i, by omega⟩ := by
    have hnot : ¬ (i + 1 ≤ i) := by omega
    simp [proj, hnot]
  let e : Quotient (Relation.EqvGen.setoid (StateAdj n [(i, true)] (fun _ => true))) ≃ Fin (n - 1) :=
    { toFun := Quotient.lift (fun x => proj x.2) (by
        intro x y h
        induction h with
        | rel a b hab =>
          cases hab with
          | pass _ _ _ _ => rfl
          | vertLeft _ _ hsk _ => exact Bool.noConfusion hsk
          | vertRight _ _ hsk _ => exact Bool.noConfusion hsk
          | cup k j₁ j₂ _ h1 h2 =>
            have hk : k = ⟨0, by simp⟩ := by apply Fin.ext; dsimp; have := k.isLt; simp at this; omega
            subst hk; simp only [List.get_eq_getElem, List.getElem_cons_zero] at h1 h2
            dsimp only
            have hi' : i < n := by omega
            have hj1 : j₁ = ⟨i, hi'⟩ := Fin.ext h1
            have hj2 : j₂ = ⟨i + 1, hi⟩ := Fin.ext h2
            rw [hj1, hj2, hproj_i, hproj_i1]
          | cap k j₁ j₂ _ h1 h2 =>
            have hk : k = ⟨0, by simp⟩ := by apply Fin.ext; dsimp; have := k.isLt; simp at this; omega
            subst hk; simp only [List.get_eq_getElem, List.getElem_cons_zero] at h1 h2
            dsimp only
            have hi' : i < n := by omega
            have hj1 : j₁ = ⟨i, hi'⟩ := Fin.ext h1
            have hj2 : j₂ = ⟨i + 1, hi⟩ := Fin.ext h2
            rw [hj1, hj2, hproj_i, hproj_i1]
          | close _ => rfl
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
      invFun := fun m => Quotient.mk _ (lift m)
      left_inv := fun q => Quotient.inductionOn q fun ⟨t, j⟩ => by
        apply Quotient.sound
        change Relation.EqvGen (StateAdj n [(i, true)] (fun _ => true)) (lift (proj j)) (t, j)
        have ht0 : Relation.EqvGen (StateAdj n [(i, true)] (fun _ => true))
            (⟨0, Nat.zero_lt_succ _⟩, j) (t, j) := by
          by_cases ht : t.val = 0
          · have hteq : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext ht
            rw [hteq]; exact Relation.EqvGen.refl _
          · have hteq : t = ⟨([(i, true)] : List (ℕ × Bool)).length, Nat.lt_succ_self _⟩ := by
              apply Fin.ext; have := t.isLt; simp at this ⊢; omega
            rw [hteq]; exact Relation.EqvGen.rel _ _ (StateAdj.close j)
        refine Relation.EqvGen.trans _ (⟨0, Nat.zero_lt_succ _⟩, j) _ ?_ ht0
        by_cases hj1 : j.val ≤ i
        · have heq : lift (proj j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
            simp only [lift, proj, hj1, ↓reduceDIte]
          rw [heq]; exact Relation.EqvGen.refl _
        · by_cases hj2 : j.val = i + 1
          · have hi' : i < n := by omega
            have heq : lift (proj j) = (⟨0, Nat.zero_lt_succ _⟩, ⟨i, hi'⟩) := by
              simp only [lift, proj, hj1, ↓reduceDIte, Prod.mk.injEq, true_and]
              have hle : j.val - 1 ≤ i := by omega
              simp only [hle, ↓reduceDIte]; apply Fin.ext; dsimp; omega
            rw [heq]
            have hjeq : j = ⟨i + 1, hi⟩ := Fin.ext hj2
            rw [hjeq]
            exact Relation.EqvGen.rel _ _ (StateAdj.cup ⟨0, by simp⟩ ⟨i, hi'⟩ ⟨i + 1, hi⟩ rfl rfl rfl)
          · have hnot : ¬ (j.val - 1 ≤ i) := by omega
            have heq : lift (proj j) = (⟨0, Nat.zero_lt_succ _⟩, j) := by
              simp only [lift, proj, hj1, ↓reduceDIte, hnot, Prod.mk.injEq, true_and]
              apply Fin.ext; dsimp; omega
            rw [heq]; exact Relation.EqvGen.refl _
      right_inv := fun m => by
        dsimp only [lift, proj]
        by_cases hm : m.val ≤ i
        · simp [hm]
        · have hnot : ¬ (m.val + 1 ≤ i) := by omega
          simp [hm, hnot] }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Two adjacent cup-cap crossings `[(0, true), (1, true)]` on 4 strands have 2 closed loops. -/
private lemma numLoops_adj_cupcap_4 :
    numLoops 4 [(0, true), (1, true)] (fun _ => true) = 2 := by
  unfold numLoops
  let w : List (ℕ × Bool) := [(0, true), (1, true)]
  let s : Fin w.length → Bool := fun _ => true
  let := Classical.decRel (Relation.EqvGen (StateAdj 4 w s))
  let proj : Fin 4 → Fin 2 := fun j => if j.val < 3 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  let lift : Fin 2 → Fin (w.length + 1) × Fin 4 := fun m =>
    (⟨0, Nat.zero_lt_succ _⟩, if m.val = 0 then ⟨0, by omega⟩ else ⟨3, by omega⟩)
  let k0 : Fin w.length := ⟨0, by decide⟩
  let k1 : Fin w.length := ⟨1, by decide⟩
  have h00_20 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨2, by decide⟩, ⟨0, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.close ⟨0, by decide⟩)
  have h10_20 : Relation.EqvGen (StateAdj 4 w s) (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨2, by decide⟩, ⟨0, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k1 ⟨0, by decide⟩ (by decide) (by decide))
  have h10_11 : Relation.EqvGen (StateAdj 4 w s) (⟨1, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨1, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cap k0 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl rfl)
  have h11_12 : Relation.EqvGen (StateAdj 4 w s) (⟨1, by decide⟩, ⟨1, by decide⟩) (⟨1, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cup k1 ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl rfl)
  have h02_12 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨2, by decide⟩) (⟨1, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k0 ⟨2, by decide⟩ (by decide) (by decide))
  have h02_22 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨2, by decide⟩) (⟨2, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.close ⟨2, by decide⟩)
  have h21_22 : Relation.EqvGen (StateAdj 4 w s) (⟨2, by decide⟩, ⟨1, by decide⟩) (⟨2, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cap k1 ⟨1, by decide⟩ ⟨2, by decide⟩ rfl rfl rfl)
  have h01_21 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨1, by decide⟩) (⟨2, by decide⟩, ⟨1, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.close ⟨1, by decide⟩)
  have h00_01 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨1, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.cup k0 ⟨0, by decide⟩ ⟨1, by decide⟩ rfl rfl rfl)
  have h03_13 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨3, by decide⟩) (⟨1, by decide⟩, ⟨3, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k0 ⟨3, by decide⟩ (by decide) (by decide))
  have h13_23 : Relation.EqvGen (StateAdj 4 w s) (⟨1, by decide⟩, ⟨3, by decide⟩) (⟨2, by decide⟩, ⟨3, by decide⟩) :=
    Relation.EqvGen.rel _ _ (StateAdj.pass k1 ⟨3, by decide⟩ (by decide) (by decide))
  have h00_10 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨0, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_20 (Relation.EqvGen.symm _ _ h10_20)
  have h00_11 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨1, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_10 h10_11
  have h00_12 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨1, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_11 h11_12
  have h00_02 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨0, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_12 (Relation.EqvGen.symm _ _ h02_12)
  have h00_22 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨2, by decide⟩, ⟨2, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_02 h02_22
  have h00_21 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨0, by decide⟩) (⟨2, by decide⟩, ⟨1, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h00_01 h01_21
  have h03_23 : Relation.EqvGen (StateAdj 4 w s) (⟨0, by decide⟩, ⟨3, by decide⟩) (⟨2, by decide⟩, ⟨3, by decide⟩) :=
    Relation.EqvGen.trans _ _ _ h03_13 h13_23
  let e : Quotient (Relation.EqvGen.setoid (StateAdj 4 w s)) ≃ Fin 2 :=
    { toFun := Quotient.lift (fun x => proj x.2) (by
        intro x y h
        induction h with
        | rel a b hab =>
          cases hab with
          | pass _ _ _ _ => rfl
          | vertLeft _ _ hsk _ => exact Bool.noConfusion hsk
          | vertRight _ _ hsk _ => exact Bool.noConfusion hsk
          | cup k j₁ j₂ _ h1 h2 =>
            fin_cases k <;> (simp [w] at h1 h2; simp [proj, h1, h2])
          | cap k j₁ j₂ _ h1 h2 =>
            fin_cases k <;> (simp [w] at h1 h2; simp [proj, h1, h2])
          | close _ => rfl
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
      invFun := fun m => Quotient.mk _ (lift m)
      left_inv := fun q => Quotient.inductionOn q fun ⟨t, j⟩ => by
        apply Quotient.sound
        fin_cases t <;> fin_cases j
        · exact Relation.EqvGen.refl _
        · exact h00_01
        · exact h00_02
        · exact Relation.EqvGen.refl _
        · exact h00_10
        · exact h00_11
        · exact h00_12
        · exact h03_13
        · exact h00_20
        · exact h00_21
        · exact h00_22
        · exact h03_23
      right_inv := fun m => by fin_cases m <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Skein expansion of two consecutive positive crossings at index `i`:
`⟨u ++ [(i, true), (i, true)] ++ v⟩ = T² ⟨u ++ v⟩ + (1 - T⁻⁴) ∑_se wt(se) d^{loops(cup-cap at i)}`. -/
private lemma kauffmanBracket_two_same (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (hi : i + 1 < n) :
    kauffmanBracket n (u ++ [(i, true), (i, true)] ++ v) =
      T 2 * kauffmanBracket n (u ++ v) +
      (1 - T (-4)) *
        ∑ se : Fin (u ++ v).length → Bool,
          stateWeight (u ++ v) se *
            loopVal ^ numLoops n (u ++ [(i, true)] ++ v)
              (joinState u [(i, true)] v se (fun _ => true)) := by
  rw [kauffmanBracket_split]
  unfold kauffmanBracket
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun se _ => ?_
  rw [sum_fin2_bool (i, true) (i, true)]
  have hwt : ∀ a b : Bool,
      stateWeight [(i, true), (i, true)] (fun k => if k.val = 0 then a else b) =
        stateGenWeight (i, true) a * stateGenWeight (i, true) b := by
    intro a b; rw [stateWeight_eq_prod]
    change ∏ k : Fin 2, stateGenWeight ([(i, true), (i, true)].get k) (if k.val = 0 then a else b) = _
    rw [Fin.prod_univ_two]; rfl
  simp only [hwt]
  have h00 : numLoops n (u ++ [(i, true), (i, true)] ++ v)
      (joinState u [(i, true), (i, true)] v se (fun k => if k.val = 0 then false else false)) =
      numLoops n (u ++ v) se := by
    rw [numLoops_drop_two_left n u v (i, true) (i, true) se false, numLoops_insert_false]
  let c := numLoops n (u ++ [(i, true)] ++ v) (joinState u [(i, true)] v se (fun _ => true))
  have h01 : numLoops n (u ++ [(i, true), (i, true)] ++ v)
      (joinState u [(i, true), (i, true)] v se (fun k => if k.val = 0 then false else true)) = c :=
    numLoops_drop_two_left n u v (i, true) (i, true) se true
  have h10 : numLoops n (u ++ [(i, true), (i, true)] ++ v)
      (joinState u [(i, true), (i, true)] v se (fun k => if k.val = 0 then true else false)) = c :=
    numLoops_drop_two_right n u v (i, true) (i, true) se true
  have h11 : numLoops n (u ++ [(i, true), (i, true)] ++ v)
      (joinState u [(i, true), (i, true)] v se (fun k => if k.val = 0 then true else true)) = c + 1 := by
    calc
      numLoops n (u ++ [(i, true), (i, true)] ++ v)
          (joinState u [(i, true), (i, true)] v se (fun k => if k.val = 0 then true else true))
          = numLoops n (u ++ [(i, true), (i, true)] ++ v)
              (joinState u [(i, true), (i, true)] v se (fun _ => true)) :=
        numLoops_replace_mid_signs n u v [(i, true), (i, true)] [(i, true), (i, true)] rfl
          (fun _ => rfl) se _ _ (fun r => by fin_cases r <;> rfl)
      _ = c + 1 := numLoops_dup_cupcap n u v i hi se
  rw [h00, h01, h10, h11, pow_succ]
  have halg : ∀ (wse x0 xc : LaurentPolynomial ℤ),
      wse * ((stateGenWeight (i, true) true * stateGenWeight (i, true) true * (xc * loopVal) +
              stateGenWeight (i, true) true * stateGenWeight (i, true) false * xc) +
             (stateGenWeight (i, true) false * stateGenWeight (i, true) true * xc +
              stateGenWeight (i, true) false * stateGenWeight (i, true) false * x0)) =
      T 2 * (wse * x0) + (1 - T (-4)) * (wse * xc) := by
    intro wse x0 xc
    simp only [stateGenWeight, ↓reduceIte, Bool.false_eq_true]
    rw [T_neg_one_mul_neg_one, T_neg_one_mul_one, T_one_mul_neg_one, T_one_mul_one]
    have hcoeff : T (-2) * loopVal + 1 + 1 = 1 - T (-4) := by
      unfold loopVal
      have h1 : (T (-2) : LaurentPolynomial ℤ) * T 2 = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have h2 : (T (-2) : LaurentPolynomial ℤ) * T (-2) = T (-4) := by
        rw [← LaurentPolynomial.T_add]; norm_num
      calc
        (T (-2) : LaurentPolynomial ℤ) * (-T 2 - T (-2)) + 1 + 1
            = -((T (-2) : LaurentPolynomial ℤ) * T 2) - (T (-2) : LaurentPolynomial ℤ) * T (-2) + 2 := by ring
        _ = (-1 : LaurentPolynomial ℤ) - T (-4) + 2 := by rw [h1, h2]
        _ = (1 : LaurentPolynomial ℤ) - T (-4) := by ring
    calc
      wse * ((T (-2) * (xc * loopVal) + 1 * xc) + (1 * xc + T 2 * x0))
          = T 2 * (wse * x0) + (T (-2) * loopVal + 1 + 1) * (wse * xc) := by ring
      _ = T 2 * (wse * x0) + (1 - T (-4)) * (wse * xc) := by rw [hcoeff]
  exact halg _ _ _

private lemma kauffmanBracket_4_two_same (i : ℕ) (hi : i + 1 < 4) :
    kauffmanBracket 4 [(i, true), (i, true)] = (-T 4 - T (-4)) * loopVal ^ 3 := by
  have h := kauffmanBracket_two_same 4 [] [] i hi
  simp only [List.nil_append, List.append_nil] at h
  rw [h]
  have hnil : kauffmanBracket 4 [] = loopVal ^ 4 := by
    unfold kauffmanBracket
    have huniv : (Finset.univ : Finset (Fin ([] : List (ℕ × Bool)).length → Bool)) =
        {fun k => Fin.elim0 k} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext k; exact Fin.elim0 k
    rw [huniv, Finset.sum_singleton, numLoops_nil]
    simp [stateWeight]
  have hcup :
      ∑ se : Fin ([] : List (ℕ × Bool)).length → Bool,
        stateWeight [] se *
          loopVal ^ numLoops 4 ([(i, true)] ++ []) (joinState [] [(i, true)] [] se (fun _ => true)) =
      loopVal ^ 3 := by
    have huniv : (Finset.univ : Finset (Fin ([] : List (ℕ × Bool)).length → Bool)) =
        {fun k => Fin.elim0 k} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext k; exact Fin.elim0 k
    rw [huniv, Finset.sum_singleton]
    have hnl : numLoops 4 ([(i, true)] ++ [])
        (joinState [] [(i, true)] [] (fun k => Fin.elim0 k) (fun _ => true)) = 3 := by
      change numLoops 4 [(i, true)]
        (joinState [] [(i, true)] [] (fun k => Fin.elim0 k) (fun _ => true)) = 3
      have heq : joinState [] [(i, true)] [] (fun k => Fin.elim0 k) (fun _ => true) =
          (fun _ => true) := by
        funext k; simp [joinState]
      rw [heq]
      exact numLoops_single_cupcap 4 i hi
    erw [hnl]; simp [stateWeight]
  rw [hnil, hcup]
  have hfactor : (T 2 : LaurentPolynomial ℤ) * loopVal + (1 - T (-4)) = -T 4 - T (-4) := by
    unfold loopVal
    have h1 : (T 2 : LaurentPolynomial ℤ) * T 2 = T 4 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    have h2 : (T 2 : LaurentPolynomial ℤ) * T (-2) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    calc
      (T 2 : LaurentPolynomial ℤ) * (-T 2 - T (-2)) + (1 - T (-4))
          = -((T 2 : LaurentPolynomial ℤ) * T 2) - (T 2 : LaurentPolynomial ℤ) * T (-2) + 1 - T (-4) := by ring
      _ = -(T 4 : LaurentPolynomial ℤ) - 1 + 1 - T (-4) := by rw [h1, h2]
      _ = -(T 4 : LaurentPolynomial ℤ) - T (-4) := by ring
  calc
    T 2 * loopVal ^ 4 + (1 - T (-4)) * loopVal ^ 3
        = (T 2 * loopVal + (1 - T (-4))) * loopVal ^ 3 := by ring
    _ = (-T 4 - T (-4)) * loopVal ^ 3 := by rw [hfactor]

private lemma kauffmanBracket_4_hopf_cabled :
    kauffmanBracket 4 [(0, true), (1, true), (1, true), (0, true)] =
      (-T 4 - T (-4)) ^ 2 * loopVal ^ 2 := by
  have hcyc : kauffmanBracket 4 [(0, true), (1, true), (1, true), (0, true)] =
      kauffmanBracket 4 [(0, true), (0, true), (1, true), (1, true)] := by
    simpa using kauffman_markov1 4 [(0, true), (1, true), (1, true)] [(0, true)]
  rw [hcyc]
  have h := kauffmanBracket_two_same 4 [] [(1, true), (1, true)] 0 (by decide)
  simp only [List.nil_append] at h
  change kauffmanBracket 4 ([(0, true), (0, true)] ++ [(1, true), (1, true)]) = _
  rw [h, kauffmanBracket_4_two_same 1 (by decide)]
  have hsum :
      ∑ se : Fin ([(1, true), (1, true)] : List (ℕ × Bool)).length → Bool,
        stateWeight [(1, true), (1, true)] se *
          loopVal ^ numLoops 4 ([(0, true)] ++ [(1, true), (1, true)])
            (joinState [] [(0, true)] [(1, true), (1, true)] se (fun _ => true)) =
      (-T 4 - T (-4)) * loopVal ^ 2 := by
    rw [sum_fin2_bool (1, true) (1, true)]
    have hwt : ∀ a b : Bool,
        stateWeight [(1, true), (1, true)] (fun k => if k.val = 0 then a else b) =
          stateGenWeight (1, true) a * stateGenWeight (1, true) b := by
      intro a b; rw [stateWeight_eq_prod]
      change ∏ k : Fin 2, stateGenWeight ([(1, true), (1, true)].get k) (if k.val = 0 then a else b) = _
      rw [Fin.prod_univ_two]; rfl
    simp only [hwt]
    have hnl_eq : ∀ (w₁ w₂ : List (ℕ × Bool)) (hw : w₁ = w₂)
        (s₁ : Fin w₁.length → Bool) (s₂ : Fin w₂.length → Bool),
        (∀ i (hi : i < w₁.length), s₁ ⟨i, hi⟩ = s₂ ⟨i, hw ▸ hi⟩) →
        numLoops 4 w₁ s₁ = numLoops 4 w₂ s₂ := by
      rintro _ _ rfl s₁ s₂ hs; congr 1; funext ⟨i, hi⟩; exact hs i hi
    have h00 : numLoops 4 ([(0, true)] ++ [(1, true), (1, true)])
        (joinState [] [(0, true)] [(1, true), (1, true)]
          (fun k => if k.val = 0 then false else false) (fun _ => true)) = 3 := by
      refine (hnl_eq ([(0, true)] ++ [(1, true), (1, true)]) ([(0, true)] ++ [(1, true), (1, true)] ++ []) (by simp)
            (joinState [] [(0, true)] [(1, true), (1, true)]
              (fun k => if k.val = 0 then false else false) (fun _ => true))
            (joinState [(0, true)] [(1, true), (1, true)] [] (fun _ => true)
              (fun k => if k.val = 0 then false else false))
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans ?_
      rw [numLoops_drop_two_left 4 [(0, true)] [] (1, true) (1, true) (fun _ => true) false,
          numLoops_insert_false 4 [(0, true)] [] (1, true) (fun _ => true)]
      refine (hnl_eq ([(0, true)] ++ []) [(0, true)] (by simp) (fun _ => true) (fun _ => true)
            (fun i hi => match i, hi with | 0, _ => rfl)).trans ?_
      exact numLoops_single_cupcap 4 0 (by decide)
    have h01 : numLoops 4 ([(0, true)] ++ [(1, true), (1, true)])
        (joinState [] [(0, true)] [(1, true), (1, true)]
          (fun k => if k.val = 0 then false else true) (fun _ => true)) = 2 := by
      refine (hnl_eq ([(0, true)] ++ [(1, true), (1, true)]) ([(0, true)] ++ [(1, true), (1, true)] ++ []) (by simp)
            (joinState [] [(0, true)] [(1, true), (1, true)]
              (fun k => if k.val = 0 then false else true) (fun _ => true))
            (joinState [(0, true)] [(1, true), (1, true)] [] (fun _ => true)
              (fun k => if k.val = 0 then false else true))
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans ?_
      rw [numLoops_drop_two_left 4 [(0, true)] [] (1, true) (1, true) (fun _ => true) true]
      refine (hnl_eq ([(0, true)] ++ [(1, true)] ++ []) [(0, true), (1, true)] (by simp)
            (joinState [(0, true)] [(1, true)] [] (fun _ => true) (fun _ => true)) (fun _ => true)
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl)).trans ?_
      exact numLoops_adj_cupcap_4
    have h10 : numLoops 4 ([(0, true)] ++ [(1, true), (1, true)])
        (joinState [] [(0, true)] [(1, true), (1, true)]
          (fun k => if k.val = 0 then true else false) (fun _ => true)) = 2 := by
      refine (hnl_eq ([(0, true)] ++ [(1, true), (1, true)]) ([(0, true)] ++ [(1, true), (1, true)] ++ []) (by simp)
            (joinState [] [(0, true)] [(1, true), (1, true)]
              (fun k => if k.val = 0 then true else false) (fun _ => true))
            (joinState [(0, true)] [(1, true), (1, true)] [] (fun _ => true)
              (fun k => if k.val = 0 then true else false))
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans ?_
      rw [numLoops_drop_two_right 4 [(0, true)] [] (1, true) (1, true) (fun _ => true) true]
      refine (hnl_eq ([(0, true)] ++ [(1, true)] ++ []) [(0, true), (1, true)] (by simp)
            (joinState [(0, true)] [(1, true)] [] (fun _ => true) (fun _ => true)) (fun _ => true)
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl)).trans ?_
      exact numLoops_adj_cupcap_4
    have h11 : numLoops 4 ([(0, true)] ++ [(1, true), (1, true)])
        (joinState [] [(0, true)] [(1, true), (1, true)]
          (fun k => if k.val = 0 then true else true) (fun _ => true)) = 3 := by
      refine (hnl_eq ([(0, true)] ++ [(1, true), (1, true)]) ([(0, true)] ++ [(1, true), (1, true)] ++ []) (by simp)
            (joinState [] [(0, true)] [(1, true), (1, true)]
              (fun k => if k.val = 0 then true else true) (fun _ => true))
            (joinState [(0, true)] [(1, true), (1, true)] [] (fun _ => true) (fun _ => true))
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl)).trans ?_
      rw [numLoops_dup_cupcap 4 [(0, true)] [] 1 (by decide) (fun _ => true)]
      refine congrArg (· + 1) ((hnl_eq ([(0, true)] ++ [(1, true)] ++ []) [(0, true), (1, true)] (by simp)
            (joinState [(0, true)] [(1, true)] [] (fun _ => true) (fun _ => true)) (fun _ => true)
            (fun i hi => match i, hi with | 0, _ => rfl | 1, _ => rfl)).trans numLoops_adj_cupcap_4)
    erw [h00, h01, h10, h11]
    simp only [stateGenWeight, ↓reduceIte, Bool.false_eq_true]
    rw [T_neg_one_mul_neg_one, T_neg_one_mul_one, T_one_mul_neg_one, T_one_mul_one]
    have hcoeff : (T (-2) + T 2) * loopVal + 1 + 1 = -T 4 - T (-4) := by
      unfold loopVal
      have h1 : (T 2 : LaurentPolynomial ℤ) * T 2 = T 4 := by
        rw [← LaurentPolynomial.T_add]; norm_num
      have h2 : (T 2 : LaurentPolynomial ℤ) * T (-2) = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have h3 : (T (-2) : LaurentPolynomial ℤ) * T 2 = 1 := by
        rw [← LaurentPolynomial.T_add]; simp
      have h4 : (T (-2) : LaurentPolynomial ℤ) * T (-2) = T (-4) := by
        rw [← LaurentPolynomial.T_add]; norm_num
      calc
        ((T (-2) : LaurentPolynomial ℤ) + T 2) * (-T 2 - T (-2)) + 1 + 1
            = -((T (-2) : LaurentPolynomial ℤ) * T 2) - (T (-2) : LaurentPolynomial ℤ) * T (-2) -
              (T 2 : LaurentPolynomial ℤ) * T 2 - (T 2 : LaurentPolynomial ℤ) * T (-2) + 2 := by ring
        _ = (-1 : LaurentPolynomial ℤ) - T (-4) - T 4 - 1 + 2 := by rw [h1, h2, h3, h4]
        _ = -(T 4 : LaurentPolynomial ℤ) - T (-4) := by ring
    calc
      (T (-2) * loopVal ^ 3 + 1 * loopVal ^ 2) + (1 * loopVal ^ 2 + T 2 * loopVal ^ 3)
          = ((T (-2) + T 2) * loopVal + 1 + 1) * loopVal ^ 2 := by ring
      _ = (-T 4 - T (-4)) * loopVal ^ 2 := by rw [hcoeff]
  rw [hsum]
  have hfactor : (T 2 : LaurentPolynomial ℤ) * loopVal + (1 - T (-4)) = -T 4 - T (-4) := by
    unfold loopVal
    have h1 : (T 2 : LaurentPolynomial ℤ) * T 2 = T 4 := by
      rw [← LaurentPolynomial.T_add]; norm_num
    have h2 : (T 2 : LaurentPolynomial ℤ) * T (-2) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    calc
      (T 2 : LaurentPolynomial ℤ) * (-T 2 - T (-2)) + (1 - T (-4))
          = -((T 2 : LaurentPolynomial ℤ) * T 2) - (T 2 : LaurentPolynomial ℤ) * T (-2) + 1 - T (-4) := by ring
      _ = -(T 4 : LaurentPolynomial ℤ) - 1 + 1 - T (-4) := by rw [h1, h2]
      _ = -(T 4 : LaurentPolynomial ℤ) - T (-4) := by ring
  calc
    T 2 * ((-T 4 - T (-4)) * loopVal ^ 3) + (1 - T (-4)) * ((-T 4 - T (-4)) * loopVal ^ 2)
        = (-T 4 - T (-4)) * (T 2 * loopVal + (1 - T (-4))) * loopVal ^ 2 := by ring
    _ = (-T 4 - T (-4)) ^ 2 * loopVal ^ 2 := by rw [hfactor]; ring

/-- The constant terms of the two colored brackets are `0` and `4`, so they differ. -/
private lemma hopf_colored_ne :
    (-T 4 - T (-4)) * loopVal ^ 3 ≠ (-T 4 - T (-4)) ^ 2 * loopVal ^ 2 := by
  intro heq
  have hcoeff := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 0) heq
  have hmul : ∀ a b : ℤ, (T a : LaurentPolynomial ℤ) * T b = T (a + b) := fun a b => by
    rw [← LaurentPolynomial.T_add]
  have h1 : ((-T 4 - T (-4)) * loopVal ^ 3 : LaurentPolynomial ℤ) =
      T 10 + 3 * T 6 + 4 * T 2 + 4 * T (-2) + 3 * T (-6) + T (-10) := by
    unfold loopVal
    have hexp : ((-T 4 - T (-4)) * (-T 2 - T (-2)) ^ 3 : LaurentPolynomial ℤ) =
        (T 4 * (T 2 * (T 2 * T 2))) + 3 * (T 4 * (T 2 * (T 2 * T (-2)))) +
        3 * (T 4 * (T 2 * (T (-2) * T (-2)))) + (T 4 * (T (-2) * (T (-2) * T (-2)))) +
        (T (-4) * (T 2 * (T 2 * T 2))) + 3 * (T (-4) * (T 2 * (T 2 * T (-2)))) +
        3 * (T (-4) * (T 2 * (T (-2) * T (-2)))) + (T (-4) * (T (-2) * (T (-2) * T (-2)))) := by
      ring
    rw [hexp]
    simp only [hmul]
    norm_num
    ring
  have h2 : ((-T 4 - T (-4)) ^ 2 * loopVal ^ 2 : LaurentPolynomial ℤ) =
      T 12 + 2 * T 8 + 3 * T 4 + 4 * T 0 + 3 * T (-4) + 2 * T (-8) + T (-12) := by
    unfold loopVal
    have hexp : ((-T 4 - T (-4)) ^ 2 * (-T 2 - T (-2)) ^ 2 : LaurentPolynomial ℤ) =
        (T 4 * (T 4 * (T 2 * T 2))) + 2 * (T 4 * (T 4 * (T 2 * T (-2)))) +
        (T 4 * (T 4 * (T (-2) * T (-2)))) + 2 * (T 4 * (T (-4) * (T 2 * T 2))) +
        4 * (T 4 * (T (-4) * (T 2 * T (-2)))) + 2 * (T 4 * (T (-4) * (T (-2) * T (-2)))) +
        (T (-4) * (T (-4) * (T 2 * T 2))) + 2 * (T (-4) * (T (-4) * (T 2 * T (-2)))) +
        (T (-4) * (T (-4) * (T (-2) * T (-2)))) := by
      ring
    rw [hexp]
    simp only [hmul]
    norm_num
    ring
  rw [h1, h2] at hcoeff
  have hadd : ∀ p q : LaurentPolynomial ℤ, (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := fun p q => by
    simp [AddMonoidAlgebra.coeff_add]
  have hT1 : ∀ (k : ℤ), (T k : LaurentPolynomial ℤ).coeff 0 = if k = 0 then 1 else 0 := fun k => by
    simp
  have hT2 : ∀ (k : ℤ), (2 * T k : LaurentPolynomial ℤ).coeff 0 = if k = 0 then 2 else 0 := fun k => by
    rw [two_mul, hadd, hT1]; split_ifs <;> omega
  have hT3 : ∀ (k : ℤ), (3 * T k : LaurentPolynomial ℤ).coeff 0 = if k = 0 then 3 else 0 := fun k => by
    have : (3 * T k : LaurentPolynomial ℤ) = T k + (T k + T k) := by ring
    rw [this, hadd, hadd, hT1]; split_ifs <;> omega
  have hT4 : ∀ (k : ℤ), (4 * T k : LaurentPolynomial ℤ).coeff 0 = if k = 0 then 4 else 0 := fun k => by
    have : (4 * T k : LaurentPolynomial ℤ) = (T k + T k) + (T k + T k) := by ring
    rw [this, hadd, hadd, hT1]; split_ifs <;> omega
  simp only [hadd, hT1, hT2, hT3, hT4] at hcoeff
  norm_num at hcoeff

/-- Main theorem for mo-368414: there exists a canonical colored Kauffman bracket invariant
`coloredBracket` on component-colored braids over `LaurentPolynomial ℤ` that extends the ordinary
isotopy-invariant Kauffman bracket, satisfies colored braid and colored Markov I invariance, and
strictly distinguishes differently colored copies of the same multi-component link with the same
multiset of colors. -/
theorem main :
    -- 1. Ordinary Kauffman bracket & Jones bracket isotopy invariance
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool),
      ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v) →
      kauffmanBracket n (u ++ (i, pos) :: (i, !pos) :: v) = kauffmanBracket n (u ++ v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool),
      i + 2 ≤ j →
      ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v) →
      kauffmanBracket n (u ++ (i, p₁) :: (j, p₂) :: v) =
        kauffmanBracket n (u ++ (j, p₂) :: (i, p₁) :: v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool),
      i + 2 < n →
      ValidBraid n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) →
      kauffmanBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) =
        kauffmanBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v)) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)),
      ValidBraid n (u ++ v) →
      kauffmanBracket n (u ++ v) = kauffmanBracket n (v ++ u)) ∧
    (∀ (n : ℕ) (w : List (ℕ × Bool)) (pos : Bool),
      1 ≤ n →
      ValidBraid n w →
      kauffmanBracket (n + 1) (w ++ [(n - 1, pos)]) =
        (if pos then -(LaurentPolynomial.T 3) else -(LaurentPolynomial.T (-3))) *
          kauffmanBracket n w ∧
      jonesBracket (n + 1) (w ++ [(n - 1, pos)]) = jonesBracket n w) ∧
    -- 2. Agreement with ordinary Kauffman bracket when all components have color 1
    (∀ (n : ℕ) (w : List (ℕ × Bool)),
      ValidBraid n w →
      coloredBracket n w (fun _ => 1) = kauffmanBracket n w) ∧
    -- 3. Colored braid invariance & colored Markov I cyclic invariance
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ),
      ValidBraid n (u ++ (i, pos) :: (i, !pos) :: v) →
      coloredBracket n (u ++ (i, pos) :: (i, !pos) :: v) c = coloredBracket n (u ++ v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i j : ℕ) (p₁ p₂ : Bool) (c : Fin n → ℕ),
      i + 2 ≤ j →
      ValidBraid n (u ++ (i, p₁) :: (j, p₂) :: v) →
      coloredBracket n (u ++ (i, p₁) :: (j, p₂) :: v) c =
        coloredBracket n (u ++ (j, p₂) :: (i, p₁) :: v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (i : ℕ) (pos : Bool) (c : Fin n → ℕ),
      i + 2 < n →
      ValidBraid n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) →
      coloredBracket n (u ++ (i, pos) :: (i + 1, pos) :: (i, pos) :: v) c =
        coloredBracket n (u ++ (i + 1, pos) :: (i, pos) :: (i + 1, pos) :: v) c) ∧
    (∀ (n : ℕ) (u v : List (ℕ × Bool)) (c : Fin n → ℕ),
      ValidBraid n (u ++ v) →
      IsComponentColoring n (u ++ v) c →
      coloredBracket n (u ++ v) c = coloredBracket n (v ++ u) (braidColors n u c)) ∧
    -- 4. Strict separation of differently colored copies of the same 3-component link H ⊔ U₁
    (let w : List (ℕ × Bool) := [(0, true), (0, true)]
     let c₁ : Fin 3 → ℕ := fun j => if j.val = 2 then 2 else 1
     let c₂ : Fin 3 → ℕ := fun j => if j.val = 1 then 2 else 1
     ValidBraid 3 w ∧
     IsComponentColoring 3 w c₁ ∧
     IsComponentColoring 3 w c₂ ∧
     (∃ σ : Equiv.Perm (Fin 3), ∀ j, c₂ j = c₁ (σ j)) ∧
     coloredBracket 3 w c₁ ≠ coloredBracket 3 w c₂) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n u v i pos hv => kauffman_r2 n u v i pos hv
  · exact fun n u v i j p₁ p₂ hfar _ => kauffman_far_comm n u v i j p₁ p₂ hfar
  · exact fun n u v i pos hi _ => kauffman_r3 n u v i pos hi
  · exact fun n u v _ => kauffman_markov1 n u v
  · exact fun n w pos hn hv => ⟨kauffman_markov2 n w pos hn hv, jones_markov2 n w pos hn hv⟩
  · exact fun n w hv => coloredBracket_ones n w hv
  · exact fun n u v i pos c hv => colored_r2 n u v i pos c hv
  · exact fun n u v i j p₁ p₂ c hfar hv => colored_far_comm n u v i j p₁ p₂ c hfar hv
  · exact fun n u v i pos c hi _ => colored_r3 n u v i pos c hi
  · exact fun n u v c _ hcomp => colored_markov1 n u v c hcomp
  · dsimp only
    let w : List (ℕ × Bool) := [(0, true), (0, true)]
    let c₁ : Fin 3 → ℕ := fun j => if j.val = 2 then 2 else 1
    let c₂ : Fin 3 → ℕ := fun j => if j.val = 1 then 2 else 1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro g hg; simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide
    · unfold IsComponentColoring
      funext j; fin_cases j <;> decide
    · unfold IsComponentColoring
      funext j; fin_cases j <;> decide
    · refine ⟨Equiv.swap ⟨1, by decide⟩ ⟨2, by decide⟩, fun j => ?_⟩
      fin_cases j <;> decide
    · unfold coloredBracket
      have hsum1 : ∑ j : Fin 3, c₁ j = 4 := by decide
      have hsum2 : ∑ j : Fin 3, c₂ j = 4 := by decide
      have hcb1 : cableBraid 3 w c₁ = [(0, true), (0, true)] := by decide
      have hcb2 : cableBraid 3 w c₂ = [(0, true), (1, true), (1, true), (0, true)] := by decide
      rw [hsum1, hsum2, hcb1, hcb2, kauffmanBracket_4_two_same 0 (by decide),
          kauffmanBracket_4_hopf_cabled]
      exact hopf_colored_ne

end OMA.P_mo_368414

theorem OMA.solution : type_of% @OMA.S_mo_368414.main := OMA.P_mo_368414.main
