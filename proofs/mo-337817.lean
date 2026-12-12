import OMAStatements.S_mo_337817

open OMA.S_mo_337817

/-!
# Proof of MO 337817: Automorphisms of Nodal Curves of Arithmetic Genus One Over Finite Fields

Purely constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`):
1. Elementary algebra for `FinField K` and constructive bijection `UnitOf F ≃ Fin (F.card - 1)`.
2. Complete classification of Möbius transformations preserving `{0, ∞}` on `P¹(K)`.
3. Intrinsic nodal gluing induction showing `NeronAut F m hm ≃ SemidirectAut F m` as groups.
4. Constructive cardinality bijection `SemidirectAut F m ≃ Fin (2 * m * (F.card - 1) ^ m)`
   and unboundedness for every finite field `K`.
5. Concrete witnesses `F₂`, `F₃`, and the non-split nodal cubic over `F₃` (`d = -1`, order `8`).
-/

namespace OMA.P_mo_337817

section FinFieldAlgebra

variable {K : Type} (F : FinField K)

private theorem ff_add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem ff_mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem ff_mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h := F.left_distrib a F.zero F.zero
  rw [F.zero_add] at h
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h.symm
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem ff_zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, ff_mul_zero]

private theorem ff_neg_zero : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [ff_add_zero] at h
  exact h

private theorem ff_sub_zero (a : K) : F.sub a F.zero = a := by
  unfold FinField.sub
  rw [ff_neg_zero, ff_add_zero]

private theorem ff_zero_sub (a : K) : F.sub F.zero a = F.neg a := by
  unfold FinField.sub
  exact F.zero_add (F.neg a)

private theorem ff_neg_eq_zero {a : K} (h : F.neg a = F.zero) : a = F.zero := by
  have h1 := F.add_left_neg a
  rw [h, F.zero_add] at h1
  exact h1

private theorem ff_inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

private theorem ff_mul_ne_zero {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro h
  have h1 := congrArg (fun x => F.mul x (F.inv b)) h
  rw [F.mul_assoc, F.mul_inv_cancel b hb, ff_mul_one, ff_zero_mul] at h1
  exact ha h1

private theorem ff_inv_ne_zero {a : K} (ha : a ≠ F.zero) : F.inv a ≠ F.zero := by
  intro h
  have h1 := F.mul_inv_cancel a ha
  rw [h, ff_mul_zero] at h1
  exact F.zero_ne_one h1

private theorem ff_div_ne_zero {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.div a b ≠ F.zero :=
  ff_mul_ne_zero F ha (ff_inv_ne_zero F hb)

private theorem ff_div_mul_cancel {a b : K} (hb : b ≠ F.zero) :
    F.mul (F.div a b) b = a := by
  unfold FinField.div
  rw [F.mul_assoc, ff_inv_mul_cancel F hb, ff_mul_one]

private theorem ff_eq_zero_of_div_eq_zero {a b : K} (hb : b ≠ F.zero)
    (h : F.div a b = F.zero) : a = F.zero := by
  have h1 := congrArg (fun x => F.mul x b) h
  rw [ff_div_mul_cancel F hb, ff_zero_mul] at h1
  exact h1

private theorem ff_div_one (a : K) : F.div a F.one = a := by
  have h1 : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm
  have hinv : F.inv F.one = F.one := by
    have := F.mul_inv_cancel F.one h1
    rw [F.one_mul] at this
    exact this
  unfold FinField.div
  rw [hinv, ff_mul_one]

private theorem ff_zero_div (b : K) : F.div F.zero b = F.zero := by
  unfold FinField.div
  exact ff_zero_mul F (F.inv b)

private theorem ff_mul_left_cancel {c a b : K} (hc : c ≠ F.zero)
    (h : F.mul c a = F.mul c b) : a = b := by
  have h1 := congrArg (F.mul (F.inv c)) h
  rw [← F.mul_assoc, ← F.mul_assoc, ff_inv_mul_cancel F hc, F.one_mul, F.one_mul] at h1
  exact h1

private theorem ff_inv_mul_rev {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.inv (F.mul a b) = F.mul (F.inv a) (F.inv b) := by
  apply ff_mul_left_cancel F (ff_mul_ne_zero F ha hb)
  rw [F.mul_inv_cancel _ (ff_mul_ne_zero F ha hb)]
  calc F.one
      = F.mul F.one F.one := (F.one_mul F.one).symm
    _ = F.mul (F.mul a (F.inv a)) (F.mul b (F.inv b)) := by
          rw [F.mul_inv_cancel a ha, F.mul_inv_cancel b hb]
    _ = F.mul (F.mul a b) (F.mul (F.inv a) (F.inv b)) := by
          rw [F.mul_assoc, ← F.mul_assoc (F.inv a) b, F.mul_comm (F.inv a) b,
            F.mul_assoc b (F.inv a), ← F.mul_assoc]

private theorem ff_inv_inv {a : K} (ha : a ≠ F.zero) : F.inv (F.inv a) = a := by
  apply ff_mul_left_cancel F (ff_inv_ne_zero F ha)
  rw [F.mul_inv_cancel _ (ff_inv_ne_zero F ha), ff_inv_mul_cancel F ha]

private theorem ff_div_mul_div {a₁ a₂ b₁ b₂ : K} (hb₁ : b₁ ≠ F.zero) (hb₂ : b₂ ≠ F.zero) :
    F.mul (F.div a₁ b₁) (F.div a₂ b₂) = F.div (F.mul a₁ a₂) (F.mul b₁ b₂) := by
  unfold FinField.div
  rw [ff_inv_mul_rev F hb₁ hb₂]
  rw [F.mul_assoc, ← F.mul_assoc (F.inv b₁) a₂, F.mul_comm (F.inv b₁) a₂,
    F.mul_assoc a₂ (F.inv b₁), ← F.mul_assoc]

private theorem ff_div_div_eq {a₁ a₂ b₁ b₂ : K}
    (hb₁ : b₁ ≠ F.zero) (ha₂ : a₂ ≠ F.zero) (hb₂ : b₂ ≠ F.zero) :
    F.div (F.div a₁ b₁) (F.div a₂ b₂) = F.div (F.mul a₁ b₂) (F.mul b₁ a₂) := by
  unfold FinField.div
  rw [ff_inv_mul_rev F ha₂ (ff_inv_ne_zero F hb₂), ff_inv_inv F hb₂,
    ff_inv_mul_rev F hb₁ ha₂]
  rw [F.mul_assoc, ← F.mul_assoc (F.inv b₁) (F.inv a₂),
    F.mul_comm (F.mul (F.inv b₁) (F.inv a₂)) b₂, ← F.mul_assoc a₁ b₂]

private theorem ff_div_mul_assoc (a b c : K) :
    F.mul (F.div a b) c = F.div (F.mul a c) b := by
  unfold FinField.div
  rw [F.mul_assoc, F.mul_comm (F.inv b) c, ← F.mul_assoc]

private theorem ff_div_div_right {a b c : K} (hb : b ≠ F.zero) (hc : c ≠ F.zero) :
    F.div (F.div a b) c = F.div a (F.mul b c) := by
  unfold FinField.div
  rw [F.mul_assoc, ff_inv_mul_rev F hb hc]

end FinFieldAlgebra

section ListBijection

private def listIndexOf {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else listIndexOf a xs + 1

private theorem listIndexOf_lt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → listIndexOf a l < l.length
  | [], h => by cases h
  | x :: xs, h => by
    simp only [listIndexOf, List.length_cons]
    rcases @Decidable.em _ (decEq a x) with hax | hax
    · simp only [hax, ↓reduceIte]
      exact Nat.zero_lt_succ _
    · simp only [hax, ↓reduceIte]
      have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      exact Nat.succ_lt_succ (listIndexOf_lt hmem)

private theorem getElem_listIndexOf {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α} (h : a ∈ l), l[listIndexOf a l]'(listIndexOf_lt h) = a
  | [], h => by cases h
  | x :: xs, h => by
    rcases @Decidable.em _ (decEq a x) with hax | hax
    · subst hax
      simp [listIndexOf]
    · have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hidx : listIndexOf a (x :: xs) = listIndexOf a xs + 1 := by
        simp [listIndexOf, hax]
      simp only [hidx, List.getElem_cons_succ]
      exact getElem_listIndexOf hmem

private theorem listIndexOf_getElem {α : Type} [DecidableEq α] :
    ∀ {l : List α}, l.Nodup → ∀ (i : Nat) (hi : i < l.length),
      listIndexOf l[i] l = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | x :: xs, hnd, 0, _ => by
    simp [listIndexOf]
  | x :: xs, hnd, i + 1, hi => by
    have hnd' := List.nodup_cons.mp hnd
    have hlt : i < xs.length := Nat.lt_of_succ_lt_succ hi
    have hne : xs[i] ≠ x := fun heq => hnd'.1 (heq ▸ List.getElem_mem hlt)
    simp only [List.getElem_cons_succ, listIndexOf, hne, ↓reduceIte]
    exact congrArg Nat.succ (listIndexOf_getElem hnd'.2 i hlt)

private theorem filter_ne_length {α : Type} [DecidableEq α] (a : α) :
    ∀ {l : List α}, l.Nodup → a ∈ l →
      (l.filter (fun x => decide (x ≠ a))).length + 1 = l.length
  | [], _, h => by cases h
  | x :: xs, hnd, h => by
    have hnd' := List.nodup_cons.mp hnd
    rcases @Decidable.em _ (decEq x a) with hax | hax
    · subst hax
      have hfilt : xs.filter (fun y => decide (y ≠ x)) = xs := by
        apply List.filter_eq_self.mpr
        intro y hy
        simp only [decide_eq_true_eq]
        intro heq
        exact hnd'.1 (heq ▸ hy)
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, hfilt, List.length_cons]
    · have hmem : a ∈ xs := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ hm => exact hm
      have hdec : decide (x ≠ a) = true := decide_eq_true hax
      rw [List.filter_cons, if_pos hdec, List.length_cons, List.length_cons]
      have ih := filter_ne_length a hnd'.2 hmem
      omega

private def unitsList {K : Type} (F : FinField K) : List K :=
  letI := F.decEq
  F.elems.filter (fun x => decide (x ≠ F.zero))

private theorem unitsList_length_succ {K : Type} (F : FinField K) :
    (unitsList F).length + 1 = F.card := by
  let _ := F.decEq
  exact filter_ne_length F.zero F.elems_nodup (F.elems_complete F.zero)

private theorem unitsList_length {K : Type} (F : FinField K) :
    (unitsList F).length = F.card - 1 := by
  have h := unitsList_length_succ F
  omega

private theorem unitsList_nodup {K : Type} (F : FinField K) :
    (unitsList F).Nodup := by
  let _ := F.decEq
  exact F.elems_nodup.filter _

private theorem mem_unitsList {K : Type} (F : FinField K) (x : K) :
    x ∈ unitsList F ↔ x ≠ F.zero := by
  let _ := F.decEq
  simp [unitsList, F.elems_complete x]

private theorem ff_card_ge_two {K : Type} (F : FinField K) : F.card ≥ 2 := by
  have h1 : F.one ∈ unitsList F := (mem_unitsList F F.one).mpr (fun h => F.zero_ne_one h.symm)
  have hpos : (unitsList F).length ≥ 1 := by
    cases h : unitsList F with
    | nil => rw [h] at h1; cases h1
    | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
  have hlen := unitsList_length_succ F
  omega

private def unitBijection {K : Type} (F : FinField K) :
    Bijection (UnitOf F) (Fin (F.card - 1)) :=
  letI := F.decEq
  { toFun := fun u =>
      ⟨listIndexOf u.1 (unitsList F), by
        rw [← unitsList_length F]
        exact listIndexOf_lt ((mem_unitsList F u.1).mpr u.2)⟩
    invFun := fun i =>
      let hi : i.val < (unitsList F).length := by rw [unitsList_length F]; exact i.isLt
      ⟨(unitsList F)[i.val]'hi, (mem_unitsList F _).mp (List.getElem_mem hi)⟩
    left_inv := fun u => by
      apply Subtype.ext
      exact getElem_listIndexOf ((mem_unitsList F u.1).mpr u.2)
    right_inv := fun i => by
      apply Fin.ext
      have hi : i.val < (unitsList F).length := by rw [unitsList_length F]; exact i.isLt
      exact listIndexOf_getElem (unitsList_nodup F) i.val hi }

end ListBijection

section MobiusClassification

variable {K : Type} {F : FinField K}

private theorem mobius_eval_zero (M : Mobius F) :
    M.eval (some F.zero) =
      letI := F.decEq
      if M.d = F.zero then none else some (F.div M.b M.d) := by
  let _ := F.decEq
  simp only [Mobius.eval, ff_mul_zero, F.zero_add]

private theorem mobius_eval_none (M : Mobius F) :
    M.eval none =
      letI := F.decEq
      if M.c = F.zero then none else some (F.div M.a M.c) := rfl

private theorem mobius_branch_inj (M : Mobius F) {b₁ b₂ : Bool}
    (h1 : M.eval (branchPt F false) = branchPt F b₁)
    (h2 : M.eval (branchPt F true) = branchPt F b₂) :
    b₂ = !b₁ := by
  let _ := F.decEq
  cases b₁ <;> cases b₂
  · simp only [branchPt, mobius_eval_zero, mobius_eval_none] at h1 h2
    rcases @Decidable.em _ (F.decEq M.d F.zero) with hd | hd
    · simp [hd] at h1
    · rcases @Decidable.em _ (F.decEq M.c F.zero) with hc | hc
      · simp [hc] at h2
      · simp only [hd, hc, ↓reduceIte, Option.some.injEq] at h1 h2
        have hb : M.b = F.zero := ff_eq_zero_of_div_eq_zero F hd h1
        have ha : M.a = F.zero := ff_eq_zero_of_div_eq_zero F hc h2
        have hdet := M.det_ne
        rw [ha, hb, ff_zero_mul, ff_zero_mul, ff_sub_zero] at hdet
        exact absurd rfl hdet
  · rfl
  · rfl
  · simp only [branchPt, mobius_eval_zero, mobius_eval_none] at h1 h2
    rcases @Decidable.em _ (F.decEq M.d F.zero) with hd | hd
    · rcases @Decidable.em _ (F.decEq M.c F.zero) with hc | hc
      · have hdet := M.det_ne
        rw [hd, hc, ff_mul_zero, ff_mul_zero, ff_sub_zero] at hdet
        exact absurd rfl hdet
      · simp [hc] at h2
    · simp [hd] at h1

private theorem mobius_case_false (M : Mobius F)
    (h0 : M.eval (some F.zero) = some F.zero)
    (hinf : M.eval none = none) :
    M.b = F.zero ∧ M.c = F.zero ∧ M.a ≠ F.zero ∧ M.d ≠ F.zero ∧
    ∀ p : P1 K, M.eval p = match p with
      | none => none
      | some x => some (F.mul (F.div M.a M.d) x) := by
  let _ := F.decEq
  rw [mobius_eval_zero] at h0
  rw [mobius_eval_none] at hinf
  have hc : M.c = F.zero := by
    rcases @Decidable.em _ (F.decEq M.c F.zero) with h | h
    · exact h
    · simp [h] at hinf
  have hd : M.d ≠ F.zero := by
    intro h; simp [h] at h0
  simp only [hd, ↓reduceIte, Option.some.injEq] at h0
  have hb : M.b = F.zero := ff_eq_zero_of_div_eq_zero F hd h0
  have ha : M.a ≠ F.zero := by
    intro h
    have hdet := M.det_ne
    rw [h, hb, ff_zero_mul, ff_zero_mul, ff_sub_zero] at hdet
    exact hdet rfl
  refine ⟨hb, hc, ha, hd, ?_⟩
  intro p
  cases p with
  | none =>
    simp [Mobius.eval, hc]
  | some x =>
    simp only [Mobius.eval, hb, hc, ff_zero_mul, F.zero_add, ff_add_zero, hd, ↓reduceIte]
    rw [ff_div_mul_assoc]

private theorem mobius_case_true (M : Mobius F)
    (h0 : M.eval (some F.zero) = none)
    (hinf : M.eval none = some F.zero) :
    M.a = F.zero ∧ M.d = F.zero ∧ M.b ≠ F.zero ∧ M.c ≠ F.zero ∧
    ∀ p : P1 K, M.eval p =
      letI := F.decEq
      match p with
      | none => some F.zero
      | some x => if x = F.zero then none else some (F.div (F.div M.b M.c) x) := by
  let _ := F.decEq
  rw [mobius_eval_zero] at h0
  rw [mobius_eval_none] at hinf
  have hd : M.d = F.zero := by
    rcases @Decidable.em _ (F.decEq M.d F.zero) with h | h
    · exact h
    · simp [h] at h0
  have hc : M.c ≠ F.zero := by
    intro h; simp [h] at hinf
  simp only [hc, ↓reduceIte, Option.some.injEq] at hinf
  have ha : M.a = F.zero := ff_eq_zero_of_div_eq_zero F hc hinf
  have hb : M.b ≠ F.zero := by
    intro h
    have hdet := M.det_ne
    rw [ha, h, ff_zero_mul, ff_zero_mul, ff_sub_zero] at hdet
    exact hdet rfl
  refine ⟨ha, hd, hb, hc, ?_⟩
  intro p
  cases p with
  | none =>
    simp [Mobius.eval, hc, ha, ff_zero_div]
  | some x =>
    simp only [Mobius.eval, ha, hd, ff_zero_mul, F.zero_add, ff_add_zero]
    rcases @Decidable.em _ (F.decEq x F.zero) with hx | hx
    · subst hx
      simp [ff_mul_zero]
    · have hcx : F.mul M.c x ≠ F.zero := ff_mul_ne_zero F hc hx
      simp only [hcx, hx, ↓reduceIte]
      rw [ff_div_div_right F hc hx]

private def diagMobius (F : FinField K) (u : UnitOf F) : Mobius F where
  a := u.1
  b := F.zero
  c := F.zero
  d := F.one
  det_ne := by
    rw [ff_mul_one, ff_mul_zero, ff_sub_zero]
    exact u.2

private def antiDiagMobius (F : FinField K) (u : UnitOf F) : Mobius F where
  a := F.zero
  b := u.1
  c := F.one
  d := F.zero
  det_ne := by
    rw [ff_mul_zero, ff_mul_one, ff_zero_sub]
    intro h
    exact u.2 (ff_neg_eq_zero F h)

private theorem diagMobius_eval (F : FinField K) (u : UnitOf F) (p : P1 K) :
    (diagMobius F u).eval p = match p with
      | none => none
      | some x => some (F.mul u.1 x) := by
  let _ := F.decEq
  have h1 : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm
  cases p with
  | none => simp [Mobius.eval, diagMobius]
  | some x =>
    simp only [Mobius.eval, diagMobius, ff_zero_mul, F.zero_add, ff_add_zero, h1, ↓reduceIte]
    rw [ff_div_one]

private theorem antiDiagMobius_eval (F : FinField K) (u : UnitOf F) (p : P1 K) :
    (antiDiagMobius F u).eval p =
      letI := F.decEq
      match p with
      | none => some F.zero
      | some x => if x = F.zero then none else some (F.div u.1 x) := by
  let _ := F.decEq
  have h1 : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm
  cases p with
  | none =>
    simp [Mobius.eval, antiDiagMobius, h1, ff_zero_div]
  | some x =>
    simp only [Mobius.eval, antiDiagMobius, ff_zero_mul, F.zero_add, ff_add_zero, F.one_mul]

private theorem mobius_eval_one_false (M : Mobius F)
    (h0 : M.eval (some F.zero) = some F.zero)
    (hinf : M.eval none = none) :
    M.eval (some F.one) = some (F.div M.a M.d) := by
  have ⟨_, _, _, _, hev⟩ := mobius_case_false M h0 hinf
  rw [hev (some F.one)]
  exact congrArg some (ff_mul_one F _)

private theorem mobius_eval_one_true (M : Mobius F)
    (h0 : M.eval (some F.zero) = none)
    (hinf : M.eval none = some F.zero) :
    M.eval (some F.one) = some (F.div M.b M.c) := by
  let _ := F.decEq
  have ⟨_, _, _, _, hev⟩ := mobius_case_true M h0 hinf
  have h1 : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm
  rw [hev (some F.one)]
  simp only [h1, ↓reduceIte]
  exact congrArg some (ff_div_one F _)

end MobiusClassification

section NodalGluing

private theorem add_one_mod_inj {m a b : Nat} (ha : a < m) (hb : b < m)
    (h : (a + 1) % m = (b + 1) % m) : a = b := by
  rcases @Decidable.em _ (Nat.decLt (a + 1) m) with ha1 | ha1
  · rcases @Decidable.em _ (Nat.decLt (b + 1) m) with hb1 | hb1
    · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h
      omega
    · have hb' : b + 1 = m := by omega
      rw [Nat.mod_eq_of_lt ha1, hb', Nat.mod_self] at h
      omega
  · have ha' : a + 1 = m := by omega
    rcases @Decidable.em _ (Nat.decLt (b + 1) m) with hb1 | hb1
    · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb1] at h
      omega
    · omega

private theorem dihedralAct_zero (m : Nat) (hm : m ≥ 1) (r : Fin m) (ε : Bool) :
    dihedralAct m hm r ε ⟨0, hm⟩ = r := by
  apply Fin.ext
  cases ε
  · simp [dihedralAct, Nat.mod_eq_of_lt r.isLt]
  · simp [dihedralAct, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private theorem dihedralAct_step_false {m : Nat} (hm : m ≥ 1) (r : Fin m) (i : Fin m) :
    (dihedralAct m hm r false ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩).val =
      ((dihedralAct m hm r false i).val + 1) % m := by
  simp only [dihedralAct, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.add_mod r.val ((i.val + 1) % m), Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod ((r.val + i.val) % m) 1, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private theorem dihedralAct_step_true {m : Nat} (hm : m ≥ 1) (r : Fin m) (i : Fin m) :
    ((dihedralAct m hm r true ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩).val + 1) % m =
      (dihedralAct m hm r true i).val := by
  simp only [dihedralAct, ↓reduceIte]
  rw [Nat.add_mod ((r.val + (m - (i.val + 1) % m)) % m) 1, Nat.mod_mod, ← Nat.add_mod]
  rcases @Decidable.em _ (Nat.decLt (i.val + 1) m) with hi | hi
  · rw [Nat.mod_eq_of_lt hi]
    have h1 : r.val + (m - (i.val + 1)) + 1 = r.val + (m - i.val) := by omega
    rw [h1]
  · have hi' : i.val + 1 = m := by omega
    rw [hi', Nat.mod_self, Nat.sub_zero]
    have h1 : r.val + m + 1 = (r.val + (m - i.val)) + m := by omega
    rw [h1, Nat.add_mod_right]

private theorem mod_lt_two_mul {m x : Nat} (hx : x < 2 * m) :
    x % m = if x < m then x else x - m := by
  rcases @Decidable.em _ (Nat.decLt x m) with h | h
  · rw [if_pos h, Nat.mod_eq_of_lt h]
  · rw [if_neg h]
    have hlt : x - m < m := by omega
    have hge : m ≤ x := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]

private theorem dihedralAct_comp {m : Nat} (hm : m ≥ 1)
    (r₁ r₂ : Fin m) (ε₁ ε₂ : Bool) (i : Fin m) :
    dihedralAct m hm r₁ ε₁ (dihedralAct m hm r₂ ε₂ i) =
      dihedralAct m hm (dihedralAct m hm r₁ ε₁ r₂) (xor ε₁ ε₂) i := by
  apply Fin.ext
  have hi := i.isLt
  have hr₂ := r₂.isLt
  cases ε₁ <;> cases ε₂ <;> simp only [dihedralAct, Bool.false_eq_true, ↓reduceIte,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · rw [Nat.add_mod r₁.val ((r₂.val + i.val) % m), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((r₁.val + r₂.val) % m) i.val, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · rw [Nat.add_mod r₁.val ((r₂.val + (m - i.val)) % m), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((r₁.val + r₂.val) % m) (m - i.val), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · rw [Nat.add_mod ((r₁.val + (m - r₂.val)) % m) (m - i.val), Nat.mod_mod, ← Nat.add_mod]
    have hmod : (r₂.val + i.val) % m =
        if r₂.val + i.val < m then r₂.val + i.val else r₂.val + i.val - m :=
      mod_lt_two_mul (by omega)
    rw [hmod]
    rcases @Decidable.em _ (Nat.decLt (r₂.val + i.val) m) with hlt | hlt
    · rw [if_pos hlt]
      have heq : r₁.val + (m - r₂.val) + (m - i.val) =
          (r₁.val + (m - (r₂.val + i.val))) + m := by omega
      rw [heq, Nat.add_mod_right]
    · rw [if_neg hlt]
      have heq : r₁.val + (m - (r₂.val + i.val - m)) =
          r₁.val + (m - r₂.val) + (m - i.val) := by omega
      rw [heq]
  · rw [Nat.add_mod ((r₁.val + (m - r₂.val)) % m) i.val, Nat.mod_mod, ← Nat.add_mod]
    have hmod : (r₂.val + (m - i.val)) % m =
        if r₂.val + (m - i.val) < m then r₂.val + (m - i.val) else r₂.val + (m - i.val) - m :=
      mod_lt_two_mul (by omega)
    rw [hmod]
    rcases @Decidable.em _ (Nat.decLt (r₂.val + (m - i.val)) m) with hlt | hlt
    · rw [if_pos hlt]
      have heq : r₁.val + (m - r₂.val) + i.val =
          (r₁.val + (m - (r₂.val + (m - i.val)))) + m := by omega
      rw [heq, Nat.add_mod_right]
    · rw [if_neg hlt]
      have heq : r₁.val + (m - (r₂.val + (m - i.val) - m)) =
          r₁.val + (m - r₂.val) + i.val := by omega
      rw [heq]

private theorem neron_branch_true {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) (i : Fin m) :
    g.branchMap i true = !(g.branchMap i false) :=
  mobius_branch_inj (g.φ i) (g.pres_branch i false) (g.pres_branch i true)

private theorem neron_step {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) (i : Fin m) :
    let j : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩
    g.branchMap j false = g.branchMap i false ∧
    (if g.branchMap i false
      then ((g.σ j).val + 1) % m = (g.σ i).val
      else (g.σ j).val = ((g.σ i).val + 1) % m) := by
  intro j
  have hsn : SameNode m (i, true) (j, false) := Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  have hsn' := (g.pres_node (i, true) (j, false)).mp hsn
  have hne : (g.σ i, g.branchMap i true) ≠ (g.σ j, g.branchMap j false) := by
    intro heq
    have hσeq : g.σ i = g.σ j := congrArg Prod.fst heq
    have hij : i = j := by
      have := congrArg g.σInv hσeq
      rw [g.σ_left, g.σ_left] at this
      exact this
    have hbeq : g.branchMap i true = g.branchMap j false := congrArg Prod.snd heq
    rw [← hij, neron_branch_true g i] at hbeq
    cases hb : g.branchMap i false <;> simp [hb] at hbeq
  rcases hsn' with heq | ⟨ht, hf, hval⟩ | ⟨ht, hf, hval⟩
  · exact absurd heq hne
  · rw [neron_branch_true g i] at ht
    have hbi : g.branchMap i false = false := by
      cases h : g.branchMap i false <;> simp [h] at ht ⊢
    rw [hbi]
    exact ⟨hf, hval⟩
  · rw [neron_branch_true g i] at ht
    have hbi : g.branchMap i false = true := by
      cases h : g.branchMap i false <;> simp [h] at ht ⊢
    rw [hbi]
    exact ⟨hf, hval.symm⟩

private theorem neron_rigid {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) :
    let r := g.σ ⟨0, hm⟩
    let ε := g.branchMap ⟨0, hm⟩ false
    ∀ i : Fin m,
      g.branchMap i false = ε ∧ g.σ i = dihedralAct m hm r ε i := by
  intro r ε
  suffices h : ∀ k (hk : k < m),
      g.branchMap ⟨k, hk⟩ false = ε ∧ g.σ ⟨k, hk⟩ = dihedralAct m hm r ε ⟨k, hk⟩ by
    intro i
    exact h i.val i.isLt
  intro k
  induction k with
  | zero =>
    intro hk
    exact ⟨rfl, (dihedralAct_zero m hm r ε).symm⟩
  | succ k ih =>
    intro hk
    have hk0 : k < m := Nat.lt_of_succ_lt hk
    obtain ⟨hb_prev, hσ_prev⟩ := ih hk0
    have hstep := neron_step g ⟨k, hk0⟩
    have hj : (⟨(k + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hk
    rw [hj] at hstep
    obtain ⟨hb_next, hσ_next⟩ := hstep
    rw [hb_prev] at hb_next hσ_next
    refine ⟨hb_next, ?_⟩
    apply Fin.ext
    cases hε : ε
    · rw [hε] at hσ_next hσ_prev
      simp only [Bool.false_eq_true, ↓reduceIte] at hσ_next
      rw [hσ_next, hσ_prev]
      have h1 := dihedralAct_step_false hm r ⟨k, hk0⟩
      rw [hj] at h1
      exact h1.symm
    · rw [hε] at hσ_next hσ_prev
      simp only [↓reduceIte] at hσ_next
      have h1 := dihedralAct_step_true hm r ⟨k, hk0⟩
      rw [hj] at h1
      rw [hσ_prev] at hσ_next
      exact add_one_mod_inj (g.σ ⟨k + 1, hk⟩).isLt
        (dihedralAct m hm r true ⟨k + 1, hk⟩).isLt (hσ_next.trans h1.symm)

private def rawExtractLam {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) (i : Fin m) : UnitOf F :=
  let M := g.φ i
  match hε : g.branchMap i false with
  | false =>
    ⟨F.div M.a M.d, by
      have h0 : M.eval (some F.zero) = some F.zero := by
        simpa [branchPt, hε] using g.pres_branch i false
      have hinf : M.eval none = none := by
        have ht := neron_branch_true g i
        rw [hε] at ht
        simpa [branchPt, ht] using g.pres_branch i true
      have ⟨_, _, ha, hd, _⟩ := mobius_case_false M h0 hinf
      exact ff_div_ne_zero F ha hd⟩
  | true =>
    ⟨F.div M.b M.c, by
      have h0 : M.eval (some F.zero) = none := by
        simpa [branchPt, hε] using g.pres_branch i false
      have hinf : M.eval none = some F.zero := by
        have ht := neron_branch_true g i
        rw [hε] at ht
        simpa [branchPt, ht] using g.pres_branch i true
      have ⟨_, _, hb, hc, _⟩ := mobius_case_true M h0 hinf
      exact ff_div_ne_zero F hb hc⟩

private theorem rawExtractLam_spec {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) (i : Fin m) :
    (g.φ i).eval (some F.one) = some (rawExtractLam g i).1 := by
  unfold rawExtractLam
  split
  · rename_i hε
    have h0 : (g.φ i).eval (some F.zero) = some F.zero := by
      simpa [branchPt, hε] using g.pres_branch i false
    have hinf : (g.φ i).eval none = none := by
      have ht := neron_branch_true g i
      rw [hε] at ht
      simpa [branchPt, ht] using g.pres_branch i true
    exact mobius_eval_one_false (g.φ i) h0 hinf
  · rename_i hε
    have h0 : (g.φ i).eval (some F.zero) = none := by
      simpa [branchPt, hε] using g.pres_branch i false
    have hinf : (g.φ i).eval none = some F.zero := by
      have ht := neron_branch_true g i
      rw [hε] at ht
      simpa [branchPt, ht] using g.pres_branch i true
    exact mobius_eval_one_true (g.φ i) h0 hinf

private def rawToSemidirect {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g : NeronAutRaw F m hm) : SemidirectAut F m where
  r := g.σ ⟨0, hm⟩
  ε := g.branchMap ⟨0, hm⟩ false
  lam := rawExtractLam g

private theorem rawToSemidirect_respects {K : Type} {F : FinField K} {m : Nat} {hm : m ≥ 1}
    (g₁ g₂ : NeronAutRaw F m hm) (heq : NeronAutEq g₁ g₂) :
    rawToSemidirect g₁ = rawToSemidirect g₂ := by
  have hr : g₁.σ ⟨0, hm⟩ = g₂.σ ⟨0, hm⟩ := heq.1 ⟨0, hm⟩
  have hε : g₁.branchMap ⟨0, hm⟩ false = g₂.branchMap ⟨0, hm⟩ false := by
    have h1 := g₁.pres_branch ⟨0, hm⟩ false
    have h2 := g₂.pres_branch ⟨0, hm⟩ false
    rw [heq.2 ⟨0, hm⟩ (branchPt F false)] at h1
    rw [h2] at h1
    cases hb1 : g₁.branchMap ⟨0, hm⟩ false <;> cases hb2 : g₂.branchMap ⟨0, hm⟩ false <;>
      simp [hb1, hb2, branchPt] at h1 ⊢
  have hlam : rawExtractLam g₁ = rawExtractLam g₂ := by
    funext i
    apply Subtype.ext
    have h1 := rawExtractLam_spec g₁ i
    have h2 := rawExtractLam_spec g₂ i
    rw [heq.2 i (some F.one)] at h1
    rw [h2] at h1
    exact Option.some.inj h1.symm
  cases h1 : rawToSemidirect g₁
  cases h2 : rawToSemidirect g₂
  simp only [rawToSemidirect, SemidirectAut.mk.injEq] at h1 h2
  obtain ⟨r1, e1, l1⟩ := h1
  obtain ⟨r2, e2, l2⟩ := h2
  congr
  · exact r1.symm.trans (hr.trans r2)
  · exact e1.symm.trans (hε.trans e2)
  · exact l1.symm.trans (hlam.trans l2)

private def semidirectToRaw {K : Type} {F : FinField K} {m : Nat} (hm : m ≥ 1)
    (s : SemidirectAut F m) : NeronAutRaw F m hm :=
  let rInv : Fin m :=
    if s.ε then s.r else ⟨(m - s.r.val) % m, Nat.mod_lt _ hm⟩
  { σ := dihedralAct m hm s.r s.ε
    σInv := dihedralAct m hm rInv s.ε
    σ_left := fun i => by
      rw [dihedralAct_comp]
      have hxor : xor s.ε s.ε = false := by cases s.ε <;> rfl
      rw [hxor]
      have hr0 : dihedralAct m hm rInv s.ε s.r = ⟨0, hm⟩ := by
        apply Fin.ext
        cases hε : s.ε
        · simp only [rInv, hε, Bool.false_eq_true, ↓reduceIte, dihedralAct]
          rw [Nat.add_mod ((m - s.r.val) % m) s.r.val, Nat.mod_mod, ← Nat.add_mod]
          have h1 : m - s.r.val + s.r.val = m := Nat.sub_add_cancel (Nat.le_of_lt s.r.isLt)
          rw [h1, Nat.mod_self]
        · simp only [rInv, hε, ↓reduceIte, dihedralAct]
          have h1 : s.r.val + (m - s.r.val) = m := Nat.add_sub_of_le (Nat.le_of_lt s.r.isLt)
          rw [h1, Nat.mod_self]
      rw [hr0]
      apply Fin.ext
      simp [dihedralAct, Nat.mod_eq_of_lt i.isLt]
    σ_right := fun i => by
      rw [dihedralAct_comp]
      have hxor : xor s.ε s.ε = false := by cases s.ε <;> rfl
      rw [hxor]
      have hr0 : dihedralAct m hm s.r s.ε rInv = ⟨0, hm⟩ := by
        apply Fin.ext
        cases hε : s.ε
        · simp only [rInv, hε, Bool.false_eq_true, ↓reduceIte, dihedralAct]
          rw [Nat.add_mod s.r.val ((m - s.r.val) % m), Nat.mod_mod, ← Nat.add_mod]
          have h1 : s.r.val + (m - s.r.val) = m := Nat.add_sub_of_le (Nat.le_of_lt s.r.isLt)
          rw [h1, Nat.mod_self]
        · simp only [rInv, hε, ↓reduceIte, dihedralAct]
          have h1 : s.r.val + (m - s.r.val) = m := Nat.add_sub_of_le (Nat.le_of_lt s.r.isLt)
          rw [h1, Nat.mod_self]
      rw [hr0]
      apply Fin.ext
      simp [dihedralAct, Nat.mod_eq_of_lt i.isLt]
    φ := fun i => if s.ε then antiDiagMobius F (s.lam i) else diagMobius F (s.lam i)
    branchMap := fun _ b => xor b s.ε
    pres_branch := fun i b => by
      cases hε : s.ε <;> cases b
      · simp [diagMobius_eval, branchPt, ff_mul_zero]
      · simp [diagMobius_eval, branchPt]
      · simp [antiDiagMobius_eval, branchPt]
      · simp [antiDiagMobius_eval, branchPt]
    pres_node := fun p₁ p₂ => by
      constructor
      · intro h
        rcases h with heq | ⟨h1, h2, hval⟩ | ⟨h1, h2, hval⟩
        · exact Or.inl (by rw [heq])
        · cases hε : s.ε
          · refine Or.inr (Or.inl ⟨by simp [h1], by simp [h2], ?_⟩)
            have hp2 : p₂.1 = ⟨(p₁.1.val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hval
            rw [hp2]
            exact dihedralAct_step_false hm s.r p₁.1
          · refine Or.inr (Or.inr ⟨by simp [h1], by simp [h2], ?_⟩)
            have hp2 : p₂.1 = ⟨(p₁.1.val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hval
            rw [hp2]
            exact (dihedralAct_step_true hm s.r p₁.1).symm
        · cases hε : s.ε
          · refine Or.inr (Or.inr ⟨by simp [h1], by simp [h2], ?_⟩)
            have hp1 : p₁.1 = ⟨(p₂.1.val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hval
            rw [hp1]
            exact dihedralAct_step_false hm s.r p₂.1
          · refine Or.inr (Or.inl ⟨by simp [h1], by simp [h2], ?_⟩)
            have hp1 : p₁.1 = ⟨(p₂.1.val + 1) % m, Nat.mod_lt _ hm⟩ := Fin.ext hval
            rw [hp1]
            exact (dihedralAct_step_true hm s.r p₂.1).symm
      · intro h
        have hinj : ∀ a b : Fin m, dihedralAct m hm s.r s.ε a = dihedralAct m hm s.r s.ε b → a = b := by
          intro a b hab
          have hcomp := congrArg (dihedralAct m hm rInv s.ε) hab
          rw [dihedralAct_comp, dihedralAct_comp] at hcomp
          have hxor : xor s.ε s.ε = false := by cases s.ε <;> rfl
          rw [hxor] at hcomp
          have hr0 : dihedralAct m hm rInv s.ε s.r = ⟨0, hm⟩ := by
            apply Fin.ext
            cases hε : s.ε
            · simp only [rInv, hε, Bool.false_eq_true, ↓reduceIte, dihedralAct]
              rw [Nat.add_mod ((m - s.r.val) % m) s.r.val, Nat.mod_mod, ← Nat.add_mod]
              rw [Nat.sub_add_cancel (Nat.le_of_lt s.r.isLt), Nat.mod_self]
            · simp only [rInv, hε, ↓reduceIte, dihedralAct]
              rw [Nat.add_sub_of_le (Nat.le_of_lt s.r.isLt), Nat.mod_self]
          rw [hr0] at hcomp
          apply Fin.ext
          have := congrArg Fin.val hcomp
          simp only [dihedralAct, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at this
          exact this
        rcases h with heq | ⟨h1, h2, hval⟩ | ⟨h1, h2, hval⟩
        · have hfst := hinj p₁.1 p₂.1 (congrArg Prod.fst heq)
          have hsnd : p₁.2 = p₂.2 := by
            have := congrArg Prod.snd heq
            cases hb1 : p₁.2 <;> cases hb2 : p₂.2 <;> cases hε : s.ε <;>
              simp [hb1, hb2, hε] at this ⊢
          exact Or.inl (Prod.ext hfst hsnd)
        · cases hε : s.ε
          · simp only [hε, Bool.xor_false] at h1 h2 hval
            refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
            have hstep := dihedralAct_step_false hm s.r p₁.1
            have heq : dihedralAct m hm s.r false p₂.1 =
                dihedralAct m hm s.r false ⟨(p₁.1.val + 1) % m, Nat.mod_lt _ hm⟩ :=
              Fin.ext (hval.trans hstep.symm)
            rw [← hε] at heq
            exact congrArg Fin.val (hinj _ _ heq)
          · simp only [hε, Bool.xor_true] at h1 h2 hval
            have hb1 : p₁.2 = false := by cases h : p₁.2 <;> simp [h] at h1 ⊢
            have hb2 : p₂.2 = true := by cases h : p₂.2 <;> simp [h] at h2 ⊢
            refine Or.inr (Or.inr ⟨hb1, hb2, ?_⟩)
            have hstep := dihedralAct_step_true hm s.r p₂.1
            have heq : dihedralAct m hm s.r true p₁.1 =
                dihedralAct m hm s.r true ⟨(p₂.1.val + 1) % m, Nat.mod_lt _ hm⟩ := by
              apply Fin.ext
              exact add_one_mod_inj (dihedralAct m hm s.r true p₁.1).isLt
                (dihedralAct m hm s.r true ⟨(p₂.1.val + 1) % m, Nat.mod_lt _ hm⟩).isLt
                (hval.symm.trans hstep.symm)
            rw [← hε] at heq
            exact congrArg Fin.val (hinj _ _ heq)
        · cases hε : s.ε
          · simp only [hε, Bool.xor_false] at h1 h2 hval
            refine Or.inr (Or.inr ⟨h1, h2, ?_⟩)
            have hstep := dihedralAct_step_false hm s.r p₂.1
            have heq : dihedralAct m hm s.r false p₁.1 =
                dihedralAct m hm s.r false ⟨(p₂.1.val + 1) % m, Nat.mod_lt _ hm⟩ :=
              Fin.ext (hval.trans hstep.symm)
            rw [← hε] at heq
            exact congrArg Fin.val (hinj _ _ heq)
          · simp only [hε, Bool.xor_true] at h1 h2 hval
            have hb1 : p₁.2 = true := by cases h : p₁.2 <;> simp [h] at h1 ⊢
            have hb2 : p₂.2 = false := by cases h : p₂.2 <;> simp [h] at h2 ⊢
            refine Or.inr (Or.inl ⟨hb1, hb2, ?_⟩)
            have hstep := dihedralAct_step_true hm s.r p₁.1
            have heq : dihedralAct m hm s.r true p₂.1 =
                dihedralAct m hm s.r true ⟨(p₁.1.val + 1) % m, Nat.mod_lt _ hm⟩ := by
              apply Fin.ext
              exact add_one_mod_inj (dihedralAct m hm s.r true p₂.1).isLt
                (dihedralAct m hm s.r true ⟨(p₁.1.val + 1) % m, Nat.mod_lt _ hm⟩).isLt
                (hval.symm.trans hstep.symm)
            rw [← hε] at heq
            exact congrArg Fin.val (hinj _ _ heq) }

private def neronBijection {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1) :
    Bijection (NeronAut F m hm) (SemidirectAut F m) where
  toFun := Quot.lift rawToSemidirect rawToSemidirect_respects
  invFun := fun s => Quot.mk _ (semidirectToRaw hm s)
  left_inv := fun q => by
    induction q using Quot.ind with
    | _ g =>
    apply Quot.sound
    constructor
    · intro i
      exact (neron_rigid g i).2.symm
    · intro i p
      have hrig := neron_rigid g i
      have hbi : g.branchMap i false = g.branchMap ⟨0, hm⟩ false := hrig.1
      change (if g.branchMap ⟨0, hm⟩ false
        then antiDiagMobius F (rawExtractLam g i)
        else diagMobius F (rawExtractLam g i)).eval p = (g.φ i).eval p
      cases hε : g.branchMap ⟨0, hm⟩ false
      · simp only [Bool.false_eq_true, ↓reduceIte, diagMobius_eval]
        have hbi' : g.branchMap i false = false := hbi.trans hε
        have h0 : (g.φ i).eval (some F.zero) = some F.zero := by
          simpa [branchPt, hbi'] using g.pres_branch i false
        have hinf : (g.φ i).eval none = none := by
          have ht := neron_branch_true g i
          rw [hbi'] at ht
          simpa [branchPt, ht] using g.pres_branch i true
        have ⟨_, _, _, _, hev⟩ := mobius_case_false (g.φ i) h0 hinf
        have hlam : (rawExtractLam g i).1 = F.div (g.φ i).a (g.φ i).d := by
          have h1 := rawExtractLam_spec g i
          rw [mobius_eval_one_false (g.φ i) h0 hinf] at h1
          exact Option.some.inj h1.symm
        rw [hlam, hev p]
      · simp only [↓reduceIte, antiDiagMobius_eval]
        have hbi' : g.branchMap i false = true := hbi.trans hε
        have h0 : (g.φ i).eval (some F.zero) = none := by
          simpa [branchPt, hbi'] using g.pres_branch i false
        have hinf : (g.φ i).eval none = some F.zero := by
          have ht := neron_branch_true g i
          rw [hbi'] at ht
          simpa [branchPt, ht] using g.pres_branch i true
        have ⟨_, _, _, _, hev⟩ := mobius_case_true (g.φ i) h0 hinf
        have hlam : (rawExtractLam g i).1 = F.div (g.φ i).b (g.φ i).c := by
          have h1 := rawExtractLam_spec g i
          rw [mobius_eval_one_true (g.φ i) h0 hinf] at h1
          exact Option.some.inj h1.symm
        rw [hlam, hev p]
  right_inv := fun s => by
    change rawToSemidirect (semidirectToRaw hm s) = s
    cases s with
    | mk r ε lam =>
      simp only [rawToSemidirect, semidirectToRaw, dihedralAct_zero, Bool.false_xor]
      congr
      funext i
      apply Subtype.ext
      have h1 := rawExtractLam_spec (semidirectToRaw hm ⟨r, ε, lam⟩) i
      simp only [semidirectToRaw] at h1
      cases ε
      · simp only [Bool.false_eq_true, ↓reduceIte, diagMobius_eval, ff_mul_one] at h1
        exact Option.some.inj h1.symm
      · have hne1 : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm
        simp only [↓reduceIte, antiDiagMobius_eval, hne1, ff_div_one] at h1
        exact Option.some.inj h1.symm

private theorem neronBijection_mul {K : Type} (F : FinField K) (m : Nat) (hm : m ≥ 1)
    (g₁ g₂ : NeronAutRaw F m hm)
    (hdet : ∀ i,
      F.sub
        (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).c))
               (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).d)))
        (F.mul (F.add (F.mul (g₁.φ (g₂.σ i)).a (g₂.φ i).b) (F.mul (g₁.φ (g₂.σ i)).b (g₂.φ i).d))
               (F.add (F.mul (g₁.φ (g₂.σ i)).c (g₂.φ i).a) (F.mul (g₁.φ (g₂.σ i)).d (g₂.φ i).c))) ≠ F.zero)
    (g₁₂ : NeronAutRaw F m hm)
    (hσ : ∀ i, g₁₂.σ i = g₁.σ (g₂.σ i))
    (hφ : ∀ i, g₁₂.φ i = Mobius.comp (g₁.φ (g₂.σ i)) (g₂.φ i) (hdet i)) :
    (neronBijection F m hm).toFun (Quot.mk _ g₁₂) =
      SemidirectAut.mul hm
        ((neronBijection F m hm).toFun (Quot.mk _ g₁))
        ((neronBijection F m hm).toFun (Quot.mk _ g₂)) := by
  let _ := F.decEq
  change rawToSemidirect g₁₂ = SemidirectAut.mul hm (rawToSemidirect g₁) (rawToSemidirect g₂)
  have hcomp_eval : ∀ i : Fin m,
      (g₁₂.φ i).eval (some F.zero) =
        branchPt F (xor (g₁.branchMap ⟨0, hm⟩ false) (g₂.branchMap ⟨0, hm⟩ false)) ∧
      (g₁₂.φ i).eval (some F.one) =
        some (if g₁.branchMap ⟨0, hm⟩ false
          then F.div (rawExtractLam g₁ (g₂.σ i)).1 (rawExtractLam g₂ i).1
          else F.mul (rawExtractLam g₁ (g₂.σ i)).1 (rawExtractLam g₂ i).1) := by
    intro i
    have h1 := neron_rigid g₁ (g₂.σ i)
    have h2 := neron_rigid g₂ i
    let M₁ := g₁.φ (g₂.σ i)
    let M₂ := g₂.φ i
    have hφi : g₁₂.φ i = Mobius.comp M₁ M₂ (hdet i) := hφ i
    cases hε1 : g₁.branchMap ⟨0, hm⟩ false <;> cases hε2 : g₂.branchMap ⟨0, hm⟩ false
    · have h1b : g₁.branchMap (g₂.σ i) false = false := h1.1.trans hε1
      have h2b : g₂.branchMap i false = false := h2.1.trans hε2
      have h10 : M₁.eval (some F.zero) = some F.zero := by
        simpa [M₁, branchPt, h1b] using g₁.pres_branch (g₂.σ i) false
      have h1inf : M₁.eval none = none := by
        have ht := neron_branch_true g₁ (g₂.σ i); rw [h1b] at ht
        simpa [M₁, branchPt, ht] using g₁.pres_branch (g₂.σ i) true
      have h20 : M₂.eval (some F.zero) = some F.zero := by
        simpa [M₂, branchPt, h2b] using g₂.pres_branch i false
      have h2inf : M₂.eval none = none := by
        have ht := neron_branch_true g₂ i; rw [h2b] at ht
        simpa [M₂, branchPt, ht] using g₂.pres_branch i true
      have ⟨hb1, hc1, _, hd1, _⟩ := mobius_case_false M₁ h10 h1inf
      have ⟨hb2, hc2, _, hd2, _⟩ := mobius_case_false M₂ h20 h2inf
      have hl1 : (rawExtractLam g₁ (g₂.σ i)).1 = F.div M₁.a M₁.d := by
        have hx := rawExtractLam_spec g₁ (g₂.σ i)
        rw [mobius_eval_one_false M₁ h10 h1inf] at hx
        exact Option.some.inj hx.symm
      have hl2 : (rawExtractLam g₂ i).1 = F.div M₂.a M₂.d := by
        have hx := rawExtractLam_spec g₂ i
        rw [mobius_eval_one_false M₂ h20 h2inf] at hx
        exact Option.some.inj hx.symm
      have hd12 : F.mul M₁.d M₂.d ≠ F.zero := ff_mul_ne_zero F hd1 hd2
      rw [hφi]
      constructor
      · simp [Mobius.eval, Mobius.comp, hb1, hc1, hb2, hc2, ff_mul_zero, ff_zero_mul,
          F.zero_add, ff_add_zero, hd12, ff_zero_div, branchPt]
      · simp only [Bool.false_eq_true, ↓reduceIte, hl1, hl2, Mobius.eval, Mobius.comp,
          hb1, hc1, hb2, hc2, ff_mul_zero, ff_zero_mul, F.zero_add, ff_add_zero,
          ff_mul_one, hd12]
        rw [ff_div_mul_div F hd1 hd2]
    · have h1b : g₁.branchMap (g₂.σ i) false = false := h1.1.trans hε1
      have h2b : g₂.branchMap i false = true := h2.1.trans hε2
      have h10 : M₁.eval (some F.zero) = some F.zero := by
        simpa [M₁, branchPt, h1b] using g₁.pres_branch (g₂.σ i) false
      have h1inf : M₁.eval none = none := by
        have ht := neron_branch_true g₁ (g₂.σ i); rw [h1b] at ht
        simpa [M₁, branchPt, ht] using g₁.pres_branch (g₂.σ i) true
      have h20 : M₂.eval (some F.zero) = none := by
        simpa [M₂, branchPt, h2b] using g₂.pres_branch i false
      have h2inf : M₂.eval none = some F.zero := by
        have ht := neron_branch_true g₂ i; rw [h2b] at ht
        simpa [M₂, branchPt, ht] using g₂.pres_branch i true
      have ⟨hb1, hc1, _, hd1, _⟩ := mobius_case_false M₁ h10 h1inf
      have ⟨ha2, hd2, _, hc2, _⟩ := mobius_case_true M₂ h20 h2inf
      have hl1 : (rawExtractLam g₁ (g₂.σ i)).1 = F.div M₁.a M₁.d := by
        have hx := rawExtractLam_spec g₁ (g₂.σ i)
        rw [mobius_eval_one_false M₁ h10 h1inf] at hx
        exact Option.some.inj hx.symm
      have hl2 : (rawExtractLam g₂ i).1 = F.div M₂.b M₂.c := by
        have hx := rawExtractLam_spec g₂ i
        rw [mobius_eval_one_true M₂ h20 h2inf] at hx
        exact Option.some.inj hx.symm
      have hdc : F.mul M₁.d M₂.c ≠ F.zero := ff_mul_ne_zero F hd1 hc2
      rw [hφi]
      constructor
      · simp [Mobius.eval, Mobius.comp, hb1, hc1, ha2, hd2, ff_mul_zero, ff_zero_mul,
          F.zero_add, ff_add_zero, branchPt]
      · simp only [Bool.false_eq_true, ↓reduceIte, hl1, hl2, Mobius.eval, Mobius.comp,
          hb1, hc1, ha2, hd2, ff_mul_zero, ff_zero_mul, F.zero_add, ff_add_zero,
          ff_mul_one, hdc]
        rw [ff_div_mul_div F hd1 hc2]
    · have h1b : g₁.branchMap (g₂.σ i) false = true := h1.1.trans hε1
      have h2b : g₂.branchMap i false = false := h2.1.trans hε2
      have h10 : M₁.eval (some F.zero) = none := by
        simpa [M₁, branchPt, h1b] using g₁.pres_branch (g₂.σ i) false
      have h1inf : M₁.eval none = some F.zero := by
        have ht := neron_branch_true g₁ (g₂.σ i); rw [h1b] at ht
        simpa [M₁, branchPt, ht] using g₁.pres_branch (g₂.σ i) true
      have h20 : M₂.eval (some F.zero) = some F.zero := by
        simpa [M₂, branchPt, h2b] using g₂.pres_branch i false
      have h2inf : M₂.eval none = none := by
        have ht := neron_branch_true g₂ i; rw [h2b] at ht
        simpa [M₂, branchPt, ht] using g₂.pres_branch i true
      have ⟨ha1, hd1, _, hc1, _⟩ := mobius_case_true M₁ h10 h1inf
      have ⟨hb2, hc2, ha2, hd2, _⟩ := mobius_case_false M₂ h20 h2inf
      have hl1 : (rawExtractLam g₁ (g₂.σ i)).1 = F.div M₁.b M₁.c := by
        have hx := rawExtractLam_spec g₁ (g₂.σ i)
        rw [mobius_eval_one_true M₁ h10 h1inf] at hx
        exact Option.some.inj hx.symm
      have hl2 : (rawExtractLam g₂ i).1 = F.div M₂.a M₂.d := by
        have hx := rawExtractLam_spec g₂ i
        rw [mobius_eval_one_false M₂ h20 h2inf] at hx
        exact Option.some.inj hx.symm
      have hca : F.mul M₁.c M₂.a ≠ F.zero := ff_mul_ne_zero F hc1 ha2
      rw [hφi]
      constructor
      · simp [Mobius.eval, Mobius.comp, ha1, hd1, hb2, hc2, ff_mul_zero, ff_zero_mul,
          F.zero_add, ff_add_zero, branchPt]
      · simp only [↓reduceIte, hl1, hl2, Mobius.eval, Mobius.comp,
          ha1, hd1, hb2, hc2, ff_mul_zero, ff_zero_mul, F.zero_add, ff_add_zero,
          ff_mul_one, hca]
        rw [ff_div_div_eq F hc1 ha2 hd2]
    · have h1b : g₁.branchMap (g₂.σ i) false = true := h1.1.trans hε1
      have h2b : g₂.branchMap i false = true := h2.1.trans hε2
      have h10 : M₁.eval (some F.zero) = none := by
        simpa [M₁, branchPt, h1b] using g₁.pres_branch (g₂.σ i) false
      have h1inf : M₁.eval none = some F.zero := by
        have ht := neron_branch_true g₁ (g₂.σ i); rw [h1b] at ht
        simpa [M₁, branchPt, ht] using g₁.pres_branch (g₂.σ i) true
      have h20 : M₂.eval (some F.zero) = none := by
        simpa [M₂, branchPt, h2b] using g₂.pres_branch i false
      have h2inf : M₂.eval none = some F.zero := by
        have ht := neron_branch_true g₂ i; rw [h2b] at ht
        simpa [M₂, branchPt, ht] using g₂.pres_branch i true
      have ⟨ha1, hd1, _, hc1, _⟩ := mobius_case_true M₁ h10 h1inf
      have ⟨ha2, hd2, hb2, hc2, _⟩ := mobius_case_true M₂ h20 h2inf
      have hl1 : (rawExtractLam g₁ (g₂.σ i)).1 = F.div M₁.b M₁.c := by
        have hx := rawExtractLam_spec g₁ (g₂.σ i)
        rw [mobius_eval_one_true M₁ h10 h1inf] at hx
        exact Option.some.inj hx.symm
      have hl2 : (rawExtractLam g₂ i).1 = F.div M₂.b M₂.c := by
        have hx := rawExtractLam_spec g₂ i
        rw [mobius_eval_one_true M₂ h20 h2inf] at hx
        exact Option.some.inj hx.symm
      have hcb : F.mul M₁.c M₂.b ≠ F.zero := ff_mul_ne_zero F hc1 hb2
      rw [hφi]
      constructor
      · simp [Mobius.eval, Mobius.comp, ha1, hd1, ha2, hd2, ff_mul_zero, ff_zero_mul,
          F.zero_add, ff_add_zero, hcb, ff_zero_div, branchPt]
      · simp only [↓reduceIte, hl1, hl2, Mobius.eval, Mobius.comp,
          ha1, hd1, ha2, hd2, ff_mul_zero, ff_zero_mul, F.zero_add, ff_add_zero,
          ff_mul_one, hcb]
        rw [ff_div_div_eq F hc1 hb2 hc2]
  have hr : g₁₂.σ ⟨0, hm⟩ =
      dihedralAct m hm (g₁.σ ⟨0, hm⟩) (g₁.branchMap ⟨0, hm⟩ false) (g₂.σ ⟨0, hm⟩) := by
    rw [hσ ⟨0, hm⟩]
    exact (neron_rigid g₁ (g₂.σ ⟨0, hm⟩)).2
  have hε : g₁₂.branchMap ⟨0, hm⟩ false =
      xor (g₁.branchMap ⟨0, hm⟩ false) (g₂.branchMap ⟨0, hm⟩ false) := by
    have h1 := (hcomp_eval ⟨0, hm⟩).1
    have h2 := g₁₂.pres_branch ⟨0, hm⟩ false
    simp only [branchPt] at h2
    rw [h2] at h1
    cases hb1 : g₁₂.branchMap ⟨0, hm⟩ false <;>
      cases hb2 : xor (g₁.branchMap ⟨0, hm⟩ false) (g₂.branchMap ⟨0, hm⟩ false) <;>
      simp [hb1, hb2, branchPt] at h1 ⊢
  have hlam : ∀ i : Fin m, (rawExtractLam g₁₂ i).1 =
      (if g₁.branchMap ⟨0, hm⟩ false
        then F.div (rawExtractLam g₁ (dihedralAct m hm (g₂.σ ⟨0, hm⟩) (g₂.branchMap ⟨0, hm⟩ false) i)).1
                   (rawExtractLam g₂ i).1
        else F.mul (rawExtractLam g₁ (dihedralAct m hm (g₂.σ ⟨0, hm⟩) (g₂.branchMap ⟨0, hm⟩ false) i)).1
                   (rawExtractLam g₂ i).1) := by
    intro i
    have h1 := (hcomp_eval i).2
    have h2 := rawExtractLam_spec g₁₂ i
    rw [h2] at h1
    have hσ2 := (neron_rigid g₂ i).2
    rw [hσ2] at h1
    exact Option.some.inj h1
  simp only [rawToSemidirect, SemidirectAut.mul]
  congr 1
  funext i
  apply Subtype.ext
  exact hlam i

end NodalGluing

section CardinalityBijections

private def bijComp {α β γ : Type} (e₁ : Bijection α β) (e₂ : Bijection β γ) :
    Bijection α γ where
  toFun := fun a => e₂.toFun (e₁.toFun a)
  invFun := fun c => e₁.invFun (e₂.invFun c)
  left_inv := fun a => by rw [e₂.left_inv, e₁.left_inv]
  right_inv := fun c => by rw [e₁.right_inv, e₂.right_inv]

private def bijProd {α₁ β₁ α₂ β₂ : Type}
    (e₁ : Bijection α₁ β₁) (e₂ : Bijection α₂ β₂) :
    Bijection (α₁ × α₂) (β₁ × β₂) where
  toFun := fun p => (e₁.toFun p.1, e₂.toFun p.2)
  invFun := fun q => (e₁.invFun q.1, e₂.invFun q.2)
  left_inv := fun p => Prod.ext (e₁.left_inv p.1) (e₂.left_inv p.2)
  right_inv := fun q => Prod.ext (e₁.right_inv q.1) (e₂.right_inv q.2)

private def bijCast {m n : Nat} (h : m = n) : Bijection (Fin m) (Fin n) where
  toFun := fun i => ⟨i.val, h ▸ i.isLt⟩
  invFun := fun j => ⟨j.val, h.symm ▸ j.isLt⟩
  left_inv := fun _ => Fin.ext rfl
  right_inv := fun _ => Fin.ext rfl

private def finProdBij (a b : Nat) : Bijection (Fin a × Fin b) (Fin (a * b)) where
  toFun := fun p =>
    ⟨p.1.val * b + p.2.val, by
      have h1 : p.1.val + 1 ≤ a := p.1.isLt
      have h2 : p.1.val * b + b ≤ a * b := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right b h1
      omega⟩
  invFun := fun k =>
    have hb : b > 0 := by
      cases b with
      | zero => exact absurd k.isLt (by simp)
      | succ _ => exact Nat.zero_lt_succ _
    have hlt : k.val < b * a := Nat.mul_comm a b ▸ k.isLt
    (⟨k.val / b, Nat.div_lt_of_lt_mul hlt⟩,
     ⟨k.val % b, Nat.mod_lt _ hb⟩)
  left_inv := fun p => by
    have hb : b > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext <;> apply Fin.ext
    · simp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · simp only
      rw [Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv := fun k => by
    apply Fin.ext
    simp only
    rw [Nat.mul_comm (k.val / b) b]
    exact Nat.div_add_mod k.val b

private def boolBij : Bijection Bool (Fin 2) where
  toFun := fun b => if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  invFun := fun i => i.val == 1
  left_inv := fun b => by cases b <;> rfl
  right_inv := fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private def finFunBij (k : Nat) : ∀ m : Nat, Bijection (Fin m → Fin k) (Fin (k ^ m))
  | 0 =>
    { toFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext (fun i => Fin.elim0 i)
      right_inv := fun i => by
        match i with
        | ⟨0, _⟩ => rfl }
  | m + 1 =>
    let splitBij : Bijection (Fin (m + 1) → Fin k) (Fin k × (Fin m → Fin k)) :=
      { toFun := fun f => (f ⟨0, Nat.zero_lt_succ m⟩, fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        invFun := fun p i =>
          match i with
          | ⟨0, _⟩ => p.1
          | ⟨j + 1, hj⟩ => p.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        left_inv := fun f => by
          funext i
          match i with
          | ⟨0, _⟩ => rfl
          | ⟨j + 1, _⟩ => rfl
        right_inv := fun _ => rfl }
    let idFin : Bijection (Fin k) (Fin k) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    bijComp splitBij
      (bijComp (bijProd idFin (finFunBij k m))
        (bijComp (finProdBij k (k ^ m))
          (bijCast (by rw [Nat.pow_succ, Nat.mul_comm]))))

private def funTargetBij {α β γ : Type} (e : Bijection β γ) :
    Bijection (α → β) (α → γ) where
  toFun := fun f a => e.toFun (f a)
  invFun := fun g a => e.invFun (g a)
  left_inv := fun f => funext (fun a => e.left_inv (f a))
  right_inv := fun g => funext (fun a => e.right_inv (g a))

private def semidirectCardBij {K : Type} (F : FinField K) (m : Nat) :
    Bijection (SemidirectAut F m) (Fin (2 * m * (F.card - 1) ^ m)) :=
  let toTuple : Bijection (SemidirectAut F m) ((Bool × Fin m) × (Fin m → UnitOf F)) :=
    { toFun := fun s => ((s.ε, s.r), s.lam)
      invFun := fun t => ⟨t.1.2, t.1.1, t.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let idFinM : Bijection (Fin m) (Fin m) :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let e1 : Bijection (Bool × Fin m) (Fin (2 * m)) :=
    bijComp (bijProd boolBij idFinM) (finProdBij 2 m)
  let e2 : Bijection (Fin m → UnitOf F) (Fin ((F.card - 1) ^ m)) :=
    bijComp (funTargetBij (unitBijection F)) (finFunBij (F.card - 1) m)
  bijComp toTuple (bijComp (bijProd e1 e2) (finProdBij (2 * m) ((F.card - 1) ^ m)))

private theorem pow_pos_of_pos {a : Nat} (ha : a ≥ 1) : ∀ n : Nat, a ^ n ≥ 1
  | 0 => Nat.le_refl 1
  | n + 1 => by
    rw [Nat.pow_succ]
    have ih := pow_pos_of_pos ha n
    calc 1 = 1 * 1 := rfl
      _ ≤ a ^ n * a := Nat.mul_le_mul ih ha

end CardinalityBijections

section ConcreteWitnesses

private def F2 : FinField (Fin 2) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  neg := fun a => a
  mul := fun a b => ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩]
  elems_nodup := by decide
  elems_complete := by decide

private def F3 : FinField (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.val) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  decEq := inferInstance
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  inv_zero := by decide
  mul_inv_cancel := by decide
  elems := [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  elems_nodup := by decide
  elems_complete := by decide

private def d3 : Fin 3 := ⟨2, by decide⟩

private def torusF3Bij : Bijection (NormOneTorus F3 d3) (Fin 4) where
  toFun := fun p =>
    match p.1 with
    | (⟨1, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
    | (⟨2, _⟩, ⟨0, _⟩) => ⟨1, by decide⟩
    | (⟨0, _⟩, ⟨1, _⟩) => ⟨2, by decide⟩
    | (⟨0, _⟩, ⟨2, _⟩) => ⟨3, by decide⟩
    | (⟨0, _⟩, ⟨0, _⟩) => ⟨0, by decide⟩
    | (⟨1, _⟩, ⟨1, _⟩) => ⟨0, by decide⟩
    | (⟨1, _⟩, ⟨2, _⟩) => ⟨0, by decide⟩
    | (⟨2, _⟩, ⟨1, _⟩) => ⟨0, by decide⟩
    | (⟨2, _⟩, ⟨2, _⟩) => ⟨0, by decide⟩
  invFun := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨(⟨1, by decide⟩, ⟨0, by decide⟩), by decide⟩
    | ⟨1, _⟩ => ⟨(⟨2, by decide⟩, ⟨0, by decide⟩), by decide⟩
    | ⟨2, _⟩ => ⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩
    | ⟨3, _⟩ => ⟨(⟨0, by decide⟩, ⟨2, by decide⟩), by decide⟩
  left_inv := fun p => by
    have hcases : ∀ a b : Fin 3,
        F3.sub (F3.mul a a) (F3.mul d3 (F3.mul b b)) = F3.one →
        (a = ⟨1, by decide⟩ ∧ b = ⟨0, by decide⟩) ∨
        (a = ⟨2, by decide⟩ ∧ b = ⟨0, by decide⟩) ∨
        (a = ⟨0, by decide⟩ ∧ b = ⟨1, by decide⟩) ∨
        (a = ⟨0, by decide⟩ ∧ b = ⟨2, by decide⟩) := by decide
    rcases p with ⟨⟨a, b⟩, hp⟩
    rcases hcases a b hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  right_inv := fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

private theorem nonSplitF3_closed_aux :
    ∀ (a₁ b₁ a₂ b₂ : Fin 3) (e₁ : Bool),
      F3.sub (F3.mul a₁ a₁) (F3.mul d3 (F3.mul b₁ b₁)) = F3.one →
      F3.sub (F3.mul a₂ a₂) (F3.mul d3 (F3.mul b₂ b₂)) = F3.one →
      let b₂' := if e₁ then F3.neg b₂ else b₂
      let a := F3.add (F3.mul a₁ a₂) (F3.mul d3 (F3.mul b₁ b₂'))
      let b := F3.add (F3.mul a₁ b₂') (F3.mul b₁ a₂)
      F3.sub (F3.mul a a) (F3.mul d3 (F3.mul b b)) = F3.one := by
  decide

private theorem nonSplitF3_closed (g₁ g₂ : NonSplitNodalAut F3 d3) :
    let a₁ := g₁.1.1.1; let b₁ := g₁.1.1.2
    let a₂ := g₂.1.1.1; let b₂ := if g₁.2 then F3.neg g₂.1.1.2 else g₂.1.1.2
    let a := F3.add (F3.mul a₁ a₂) (F3.mul d3 (F3.mul b₁ b₂))
    let b := F3.add (F3.mul a₁ b₂) (F3.mul b₁ a₂)
    F3.sub (F3.mul a a) (F3.mul d3 (F3.mul b b)) = F3.one :=
  nonSplitF3_closed_aux g₁.1.1.1 g₁.1.1.2 g₂.1.1.1 g₂.1.1.2 g₁.2 g₁.1.2 g₂.1.2

end ConcreteWitnesses

private theorem prove_main : type_of% @OMA.S_mo_337817.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K F m hm
    refine ⟨?_, ?_, ?_⟩
    · simp [neronArithmeticGenus]
    · exact ⟨neronBijection F m hm, fun g₁ g₂ hdet g₁₂ hσ hφ =>
        neronBijection_mul F m hm g₁ g₂ hdet g₁₂ hσ hφ⟩
    · exact ⟨bijComp (neronBijection F m hm) (semidirectCardBij F m)⟩
  · intro K F B
    refine ⟨B + 1, Nat.succ_le_succ (Nat.zero_le B), ?_,
      ⟨bijComp (neronBijection F (B + 1) (Nat.succ_le_succ (Nat.zero_le B)))
               (semidirectCardBij F (B + 1))⟩⟩
    have hq : F.card - 1 ≥ 1 := by
      have := ff_card_ge_two F
      omega
    have hpow : (F.card - 1) ^ (B + 1) ≥ 1 := pow_pos_of_pos hq (B + 1)
    have hmul : 2 * (B + 1) * (F.card - 1) ^ (B + 1) ≥ 2 * (B + 1) * 1 :=
      Nat.mul_le_mul_left (2 * (B + 1)) hpow
    omega
  · refine ⟨F2, F3, d3, rfl, rfl, by decide,
      ⟨bijComp (neronBijection F2 1 (by decide)) (semidirectCardBij F2 1)⟩,
      ⟨bijComp (neronBijection F2 3 (by decide)) (semidirectCardBij F2 3)⟩,
      ⟨bijComp (neronBijection F3 1 (by decide)) (semidirectCardBij F3 1)⟩,
      ⟨bijComp (neronBijection F3 2 (by decide)) (semidirectCardBij F3 2)⟩,
      ⟨bijComp (neronBijection F3 3 (by decide)) (semidirectCardBij F3 3)⟩,
      ⟨bijComp (bijProd torusF3Bij boolBij) (finProdBij 4 2)⟩,
      fun g₁ g₂ => ⟨nonSplitF3_closed g₁ g₂, trivial⟩,
      ?_⟩
    refine ⟨(⟨(⟨0, by decide⟩, ⟨1, by decide⟩), by decide⟩, false),
            (⟨(⟨1, by decide⟩, ⟨0, by decide⟩), by decide⟩, true),
            by decide, by decide, ?_⟩
    intro h
    have hval := congrArg (fun x => x.1.1.2.val) h
    exact absurd hval (by decide)

end OMA.P_mo_337817

/-- Solution to MO 337817. -/
theorem OMA.solution : type_of% @OMA.S_mo_337817.main :=
  OMA.P_mo_337817.prove_main
