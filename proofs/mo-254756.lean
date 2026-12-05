import OMAStatements.S_mo_254756

namespace OMA.MO254756

open Equiv Equiv.Perm Relation OMA.S_mo_254756

variable {α : Type*}

theorem eqvGen_lift {R S : α → α → Prop} (h : ∀ x y, R x y → EqvGen S x y) {a b : α}
    (hab : EqvGen R a b) : EqvGen S a b := by
  induction hab with
  | rel x y hxy => exact h x y hxy
  | refl x => exact EqvGen.refl x
  | symm x y _ ih => exact EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

theorem card_quot_le_of {R S : α → α → Prop} [Finite α]
    (h : ∀ x y, R x y → EqvGen S x y) : Nat.card (Quot S) ≤ Nat.card (Quot R) := by
  let f : Quot R → Quot S :=
    Quot.lift (Quot.mk S) (fun x y hxy => Quot.eqvGen_sound (h x y hxy))
  apply Nat.card_le_card_of_surjective f
  intro z
  induction z using Quot.ind with
  | mk x => exact ⟨Quot.mk R x, rfl⟩

theorem card_quot_eq_of {R S : α → α → Prop} [Finite α]
    (h1 : ∀ x y, R x y → EqvGen S x y) (h2 : ∀ x y, S x y → EqvGen R x y) :
    Nat.card (Quot S) = Nat.card (Quot R) :=
  le_antisymm (card_quot_le_of h1) (card_quot_le_of h2)

def addE (R : α → α → Prop) (a b : α) : α → α → Prop := fun x y => R x y ∨ (x = a ∧ y = b)

theorem card_addE_le (R : α → α → Prop) (a b : α) [Finite α] :
    Nat.card (Quot (addE R a b)) ≤ Nat.card (Quot R) :=
  card_quot_le_of (fun x y h => EqvGen.rel _ _ (Or.inl h))

theorem card_addE_eq (R : α → α → Prop) (a b : α) [Finite α] (h : EqvGen R a b) :
    Nat.card (Quot (addE R a b)) = Nat.card (Quot R) := by
  apply card_quot_eq_of
  · intro x y hxy; exact EqvGen.rel _ _ (Or.inl hxy)
  · intro x y hxy
    rcases hxy with hxy | ⟨rfl, rfl⟩
    · exact EqvGen.rel _ _ hxy
    · exact h

theorem card_le_addE_succ [Finite α] (R : α → α → Prop) (a b : α) :
    Nat.card (Quot R) ≤ Nat.card (Quot (addE R a b)) + 1 := by
  classical
  have key : ∀ x y, EqvGen (addE R a b) x y → EqvGen R x y ∨
      ((EqvGen R x a ∨ EqvGen R x b) ∧ (EqvGen R y a ∨ EqvGen R y b)) := by
    intro x y h
    induction h with
    | rel x y hxy =>
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact Or.inl (EqvGen.rel _ _ hxy)
      · exact Or.inr ⟨Or.inl (EqvGen.refl _), Or.inr (EqvGen.refl _)⟩
    | refl x => exact Or.inl (EqvGen.refl x)
    | symm x y _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (EqvGen.symm _ _ h)
      · exact Or.inr ⟨h2, h1⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨h1, h1'⟩ <;> rcases ih2 with h2 | ⟨h2, h2'⟩
      · exact Or.inl (EqvGen.trans _ _ _ h1 h2)
      · right; refine ⟨?_, h2'⟩
        rcases h2 with h2 | h2
        · exact Or.inl (EqvGen.trans _ _ _ h1 h2)
        · exact Or.inr (EqvGen.trans _ _ _ h1 h2)
      · right; refine ⟨h1, ?_⟩
        rcases h1' with h | h
        · exact Or.inl (EqvGen.trans _ _ _ (EqvGen.symm _ _ h2) h)
        · exact Or.inr (EqvGen.trans _ _ _ (EqvGen.symm _ _ h2) h)
      · exact Or.inr ⟨h1, h2'⟩
  let g : Quot R → Option (Quot (addE R a b)) := fun z =>
    if z = Quot.mk R b then none
    else some (Quot.lift (Quot.mk _) (fun x y hxy => Quot.sound (Or.inl hxy)) z)
  have hg : Function.Injective g := by
    intro z w hzw
    induction z using Quot.ind with | mk x => ?_
    induction w using Quot.ind with | mk y => ?_
    by_cases hx : Quot.mk R x = Quot.mk R b <;> by_cases hy : Quot.mk R y = Quot.mk R b
    · rw [hx, hy]
    · simp [g, hx, hy] at hzw
    · simp [g, hx, hy] at hzw
    · simp only [g, hx, hy, if_false, Option.some.injEq] at hzw
      have h2 : Quot.mk (addE R a b) x = Quot.mk (addE R a b) y := hzw
      rcases key x y (Quot.eqvGen_exact h2) with h | ⟨h1, h1'⟩
      · exact Quot.eqvGen_sound h
      · rcases h1 with h1 | h1
        · rcases h1' with h1' | h1'
          · exact Quot.eqvGen_sound (EqvGen.trans _ _ _ h1 (EqvGen.symm _ _ h1'))
          · exact absurd (Quot.eqvGen_sound h1') hy
        · exact absurd (Quot.eqvGen_sound h1) hx
  have := Nat.card_le_card_of_injective g hg
  rwa [Finite.card_option] at this

theorem card_addE_succ_le [Finite α] (R : α → α → Prop) (a b : α) (hab : ¬ EqvGen R a b) :
    Nat.card (Quot (addE R a b)) + 1 ≤ Nat.card (Quot R) := by
  classical
  let f : Quot R → Quot (addE R a b) :=
    Quot.lift (Quot.mk _) (fun x y hxy => Quot.sound (Or.inl hxy))
  have hf : Function.Surjective f := by
    intro z
    induction z using Quot.ind with
    | mk x => exact ⟨Quot.mk R x, rfl⟩
  have hfab : f (Quot.mk R a) = f (Quot.mk R b) := Quot.sound (Or.inr ⟨rfl, rfl⟩)
  let s := Function.surjInv hf
  have hs : ∀ y, f (s y) = y := Function.surjInv_eq hf
  let h : Option (Quot (addE R a b)) → Quot R := fun o =>
    match o with
    | none => Quot.mk R b
    | some y => if y = f (Quot.mk R a) then Quot.mk R a else s y
  have hfh : ∀ y, f (h (some y)) = y := by
    intro y
    simp only [h]
    split_ifs with hy
    · exact hy.symm
    · exact hs y
  have hne : ∀ y, h (some y) ≠ Quot.mk R b := by
    intro y hy
    simp only [h] at hy
    split_ifs at hy with hy'
    · exact hab (Quot.eqvGen_exact hy)
    · apply hy'
      rw [← hs y, hy, hfab]
  have hinj : Function.Injective h := by
    intro o o' hoo
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some y' => exact absurd hoo.symm (hne y')
    | some y =>
      cases o' with
      | none => exact absurd hoo (hne y)
      | some y' => rw [← hfh y, ← hfh y', hoo]
  have := Nat.card_le_card_of_injective h hinj
  rwa [Finite.card_option] at this


section cyc
variable [Fintype α] [DecidableEq α]

theorem eqvGen_iff_sameCycle (π : Perm α) (a b : α) :
    EqvGen (fun x y : α => y = π x) a b ↔ π.SameCycle a b := by
  constructor
  · intro h
    induction h with
    | rel x y hxy => subst hxy; exact ⟨1, by simp⟩
    | refl x => exact SameCycle.refl _ _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => exact EqvGen.refl _
    | succ n ih =>
      refine EqvGen.trans _ _ _ ih (EqvGen.rel _ _ ?_)
      rw [pow_succ', Perm.mul_apply]

theorem cycleCount_eq_card_quot (π : Perm α) :
    cycleCount π = Nat.card (Quot (fun x y : α => y = π x)) := by
  classical
  let G : α → (Function.fixedPoints π) ⊕ π.cycleFactorsFinset := fun x =>
    if h : π x = x then Sum.inl ⟨x, h⟩
    else Sum.inr ⟨π.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 h)⟩
  have hG : ∀ x y, y = π x → G x = G y := by
    intro x y hxy
    subst hxy
    by_cases h : π x = x
    · have h' : π (π x) = π x := by rw [h, h]
      simp only [G, h, dif_pos]
    · have h' : π (π x) ≠ π x := fun e => h (π.injective e)
      simp only [G, h, h', dif_neg, not_false_eq_true, Sum.inr.injEq, Subtype.mk.injEq]
      exact (SameCycle.cycleOf_eq ⟨1, by simp⟩)
  let F : Quot (fun x y : α => y = π x) → (Function.fixedPoints π) ⊕ π.cycleFactorsFinset :=
    Quot.lift G hG
  have hF : Function.Bijective F := by
    constructor
    · intro z w hzw
      induction z using Quot.ind with | mk x => ?_
      induction w using Quot.ind with | mk y => ?_
      change G x = G y at hzw
      apply Quot.eqvGen_sound
      rw [eqvGen_iff_sameCycle]
      by_cases hx : π x = x <;> by_cases hy : π y = y
      · simp only [G, hx, hy, dif_pos, Sum.inl.injEq] at hzw
        obtain rfl : x = y := congrArg Subtype.val hzw
        exact SameCycle.refl _ _
      · simp [G, hx, hy] at hzw
      · simp [G, hx, hy] at hzw
      · simp only [G, hx, hy, dif_neg, not_false_eq_true, Sum.inr.injEq,
          Subtype.mk.injEq] at hzw
        exact (sameCycle_iff_cycleOf_eq_of_mem_support (mem_support.2 hx)
          (mem_support.2 hy)).2 hzw
    · intro s
      rcases s with ⟨x, hx⟩ | ⟨c, hc⟩
      · refine ⟨Quot.mk _ x, ?_⟩
        change G x = _
        have hx' : π x = x := hx
        simp [G, hx']
      · have hcyc := (mem_cycleFactorsFinset_iff.1 hc).1
        obtain ⟨x, hxc⟩ := hcyc.nonempty_support
        have hxs : x ∈ π.support := mem_cycleFactorsFinset_support_le hc hxc
        have hcx : c = π.cycleOf x := (eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc x).2 hxc
        refine ⟨Quot.mk _ x, ?_⟩
        change G x = _
        have hx : π x ≠ x := mem_support.1 hxs
        simp only [G, hx, dif_neg, not_false_eq_true, Sum.inr.injEq, Subtype.mk.injEq]
        exact hcx.symm
  rw [Nat.card_eq_of_bijective F hF, Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  unfold cycleCount
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate, cycleType_def,
    Multiset.card_map, Fintype.card_coe, ← sum_cycleType]
  have := card_fixedPoints π
  rw [Finset.card_val]
  have e : Fintype.card (Function.fixedPoints π) = Fintype.card α - π.cycleType.sum := by
    rw [← card_fixedPoints π]
  omega

theorem cycleCount_le (π : Perm α) : cycleCount π ≤ Fintype.card α := by
  rw [cycleCount_eq_card_quot, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (Quot.mk _) Quot.mk_surjective

theorem sign_eq_cycleCount (π : Perm α) :
    ((sign π : ℤˣ) : ℤ) = (-1 : ℤ) ^ (Fintype.card α + cycleCount π) := by
  rw [sign_of_cycleType]
  have hc : cycleCount π = Multiset.card π.cycleType + (Fintype.card α - π.support.card) := by
    unfold cycleCount
    rw [parts_partition, Multiset.card_add, Multiset.card_replicate]
  have hs : π.support.card ≤ Fintype.card α := Finset.card_le_univ _
  have : Fintype.card α + cycleCount π =
      (π.cycleType.sum + Multiset.card π.cycleType) + 2 * (Fintype.card α - π.support.card) := by
    rw [sum_cycleType]; omega
  rw [this]
  push_cast
  rw [pow_add (-1 : ℤ) (_ + _), pow_mul]
  simp

theorem neg_one_pow_eq_neg (m n : ℕ) (h : (-1 : ℤ) ^ m = -(-1) ^ n) : (m + n) % 2 = 1 := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [Nat.even_iff] at hm; rw [Nat.odd_iff] at hn; omega
  · rw [Nat.odd_iff] at hm; rw [Nat.even_iff] at hn; omega
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h

theorem neg_one_pow_eq_pow (m n : ℕ) (h : (-1 : ℤ) ^ m = (-1) ^ n) : m % 2 = n % 2 := by
  rcases Nat.even_or_odd m with hm | hm <;> rcases Nat.even_or_odd n with hn | hn
  · rw [Nat.even_iff] at hm hn; omega
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [hm.neg_one_pow, hn.neg_one_pow] at h; norm_num at h
  · rw [Nat.odd_iff] at hm hn; omega

theorem parity_swap (π : Perm α) {a b : α} (hab : a ≠ b) :
    (cycleCount (π * swap a b) + cycleCount π) % 2 = 1 := by
  have h1 := sign_eq_cycleCount (π * swap a b)
  rw [Perm.sign_mul, sign_swap hab] at h1
  have h2 := sign_eq_cycleCount π
  have : (-1 : ℤ) ^ (Fintype.card α + cycleCount (π * swap a b)) =
      -(-1) ^ (Fintype.card α + cycleCount π) := by
    rw [← h1, ← h2]; push_cast; ring
  have := neg_one_pow_eq_neg _ _ this
  omega

theorem parity_mul (σ τ : Perm α) :
    (Fintype.card α + cycleCount σ + cycleCount τ + cycleCount (σ * τ)) % 2 = 0 := by
  have h1 := sign_eq_cycleCount (σ * τ)
  rw [Perm.sign_mul] at h1
  have h2 := sign_eq_cycleCount σ
  have h3 := sign_eq_cycleCount τ
  have : (-1 : ℤ) ^ (Fintype.card α + cycleCount (σ * τ)) =
      (-1) ^ ((Fintype.card α + cycleCount σ) + (Fintype.card α + cycleCount τ)) := by
    rw [← h1, pow_add, ← h2, ← h3]; push_cast; ring
  have := neg_one_pow_eq_pow _ _ this
  omega

theorem rel_swap_sub (σ ρ : Perm α) (a b : α) (h : ∀ x, σ x = ρ (swap a b x)) :
    ∀ x y, y = σ x → EqvGen (addE (fun x y => y = ρ x) a b) x y := by
  intro x y hxy
  subst hxy
  rw [h]
  by_cases hxa : x = a
  · subst hxa
    rw [swap_apply_left]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)) (EqvGen.rel _ _ (Or.inl rfl))
  by_cases hxb : x = b
  · subst hxb
    rw [swap_apply_right]
    exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)))
      (EqvGen.rel _ _ (Or.inl rfl))
  rw [swap_apply_of_ne_of_ne hxa hxb]
  exact EqvGen.rel _ _ (Or.inl rfl)

theorem cycleCount_swap (π : Perm α) {a b : α} (hab : a ≠ b) :
    (π.SameCycle a b → cycleCount (π * swap a b) = cycleCount π + 1) ∧
    (¬ π.SameCycle a b → cycleCount (π * swap a b) + 1 = cycleCount π) := by
  have hpar := parity_swap π hab
  rw [cycleCount_eq_card_quot, cycleCount_eq_card_quot] at hpar ⊢
  set R := fun x y : α => y = π x
  set R' := fun x y : α => y = (π * swap a b) x
  have hm : Nat.card (Quot (addE R' a b)) = Nat.card (Quot (addE R a b)) := by
    apply card_quot_eq_of
    · intro x y hxy
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact rel_swap_sub π (π * swap a b) a b (fun x => by simp) x y hxy
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    · intro x y hxy
      rcases hxy with hxy | ⟨rfl, rfl⟩
      · exact rel_swap_sub (π * swap a b) π a b (fun x => by simp) x y hxy
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
  have h1 := card_le_addE_succ R a b
  have h2 := card_le_addE_succ R' a b
  have h3 := card_addE_le R a b
  have h4 := card_addE_le R' a b
  constructor
  · intro hs
    have := card_addE_eq R a b ((eqvGen_iff_sameCycle π a b).2 hs)
    omega
  · intro hs
    have := card_addE_succ_le R a b (fun h => hs ((eqvGen_iff_sameCycle π a b).1 h))
    omega

end cyc

section genus
variable [Fintype α] [DecidableEq α]

theorem cycleCount_one : cycleCount (1 : Perm α) = Fintype.card α := by
  unfold cycleCount
  simp [parts_partition]

theorem genus_aux (σ : Perm α) : ∀ n, ∀ τ : Perm α, Fintype.card α - cycleCount τ = n →
    cycleCount σ + cycleCount τ + cycleCount (σ * τ) ≤
      Fintype.card α + 2 * Nat.card (Quot (fun x y : α => y = σ x ∨ y = τ x)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hn
  by_cases hτ : τ = 1
  · subst hτ
    rw [cycleCount_one, mul_one]
    have : Nat.card (Quot (fun x y : α => y = σ x ∨ y = (1 : Perm α) x)) =
        Nat.card (Quot (fun x y : α => y = σ x)) := by
      apply card_quot_eq_of
      · intro x y h; exact EqvGen.rel _ _ (Or.inl h)
      · intro x y h
        rcases h with h | h
        · exact EqvGen.rel _ _ h
        · simp only [Perm.one_apply] at h; subst h; exact EqvGen.refl _
    rw [this, ← cycleCount_eq_card_quot]
    omega
  · obtain ⟨a, ha⟩ : ∃ a, τ a ≠ a := by
      by_contra hc
      push Not at hc
      exact hτ (Equiv.ext hc)
    obtain ⟨b, hb⟩ : ∃ b, b = τ a := ⟨_, rfl⟩
    have hab : a ≠ b := fun h => ha (hb ▸ h).symm
    have hsc : τ.SameCycle a b := ⟨1, by simp [hb]⟩
    obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = τ * swap a b := ⟨_, rfl⟩
    have h1 := (cycleCount_swap τ hab).1 hsc
    rw [← hτ'] at h1
    have hle := cycleCount_le τ'
    have IH := ih (Fintype.card α - cycleCount τ') (by omega) τ' rfl
    have sub : ∀ (ρ ρ' : Perm α), (∀ x, ρ' x = ρ (swap a b x)) → ∀ x y,
        addE (fun x y : α => y = σ x ∨ y = ρ' x) a b x y →
        EqvGen (addE (fun x y : α => y = σ x ∨ y = ρ x) a b) x y := by
      intro ρ ρ' hρ x y hxy
      rcases hxy with (hxy | hxy) | ⟨rfl, rfl⟩
      · exact EqvGen.rel _ _ (Or.inl (Or.inl hxy))
      · have := rel_swap_sub ρ' ρ a b hρ x y hxy
        refine eqvGen_lift ?_ this
        intro u v huv
        rcases huv with huv | huv
        · exact EqvGen.rel _ _ (Or.inl (Or.inr huv))
        · exact EqvGen.rel _ _ (Or.inr huv)
      · exact EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    have hm : Nat.card (Quot (addE (fun x y : α => y = σ x ∨ y = τ' x) a b)) =
        Nat.card (Quot (addE (fun x y : α => y = σ x ∨ y = τ x) a b)) := by
      apply card_quot_eq_of
      · exact sub τ' τ (fun x => by simp [hτ'])
      · exact sub τ τ' (fun x => by simp [hτ'])
    have hT : Nat.card (Quot (addE (fun x y : α => y = σ x ∨ y = τ x) a b)) =
        Nat.card (Quot (fun x y : α => y = σ x ∨ y = τ x)) :=
      card_addE_eq _ a b (EqvGen.rel _ _ (Or.inr hb))
    have hT' := card_le_addE_succ (fun x y : α => y = σ x ∨ y = τ' x) a b
    have hmul : σ * τ' = σ * τ * swap a b := by rw [hτ', mul_assoc]
    by_cases hs : (σ * τ).SameCycle a b
    · have h2 := (cycleCount_swap (σ * τ) hab).1 hs
      rw [hmul] at IH
      omega
    · have h2 := (cycleCount_swap (σ * τ) hab).2 hs
      have hs' : (σ * τ').SameCycle a b := by
        by_contra hc
        have h3 := (cycleCount_swap (σ * τ') hab).2 hc
        have : σ * τ' * swap a b = σ * τ := by
          rw [hmul, mul_assoc, swap_mul_self, mul_one]
        rw [this] at h3
        rw [hmul] at h3
        omega
      have hE : EqvGen (fun x y : α => y = σ x ∨ y = τ' x) a b := by
        refine eqvGen_lift ?_ ((eqvGen_iff_sameCycle _ a b).2 hs')
        intro x y hxy
        exact EqvGen.trans _ (τ' x) _ (EqvGen.rel _ _ (Or.inr rfl))
          (EqvGen.rel _ _ (Or.inl hxy))
      have hT'' := card_addE_eq _ a b hE
      rw [hmul] at IH
      omega

theorem genus (σ τ : Perm α) :
    cycleCount σ + cycleCount τ + cycleCount (σ * τ) ≤
      Fintype.card α + 2 * Nat.card (Quot (fun x y : α => y = σ x ∨ y = τ x)) :=
  genus_aux σ _ τ rfl

end genus

section period
variable [Fintype α] [DecidableEq α]
open Function

theorem per_eq_card (π : Perm α) {x : α} (hxs : x ∈ π.support) :
    minimalPeriod π x = (π.cycleOf x).support.card := by
  have hc := isCycleOn_support_cycleOf π x
  have hx : x ∈ (π.cycleOf x).support := mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, hxs⟩
  apply Nat.dvd_antisymm
  · apply IsPeriodicPt.minimalPeriod_dvd
    show π^[_] x = x
    rw [← coe_pow]; exact hc.pow_card_apply hx
  · rw [← hc.pow_apply_eq hx, coe_pow]; exact iterate_minimalPeriod

theorem card_period (π : Perm α) (n : ℕ) (hn : 0 < n) :
    (Finset.univ.filter (fun x => minimalPeriod π x = n)).card =
      n * π.partition.parts.count n := by
  rw [parts_partition, Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : n = 1
  · subst h1
    have h0 : π.cycleType.count 1 = 0 :=
      Multiset.count_eq_zero.2 (fun h => by have := two_le_of_mem_cycleType h; omega)
    rw [h0]
    simp only [if_pos, zero_add, one_mul]
    have : (Finset.univ.filter (fun x => minimalPeriod π x = 1)) =
        Finset.univ.filter (fun x => π x = x) := by
      ext x; simp [minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt]
    rw [this, ← Fintype.card_subtype, ← sum_cycleType, ← card_fixedPoints]
    rfl
  · have hn2 : 2 ≤ n := by omega
    rw [if_neg (Ne.symm h1), add_zero, cycleType_def, Multiset.count_map]
    have ht : ∀ x ∈ Finset.univ.filter (fun x => minimalPeriod π x = n),
        π.cycleOf x ∈ π.cycleFactorsFinset.filter (fun c => n = c.support.card) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hxs : x ∈ π.support := by
        by_contra hc
        rw [Perm.mem_support, not_not] at hc
        rw [(minimalPeriod_eq_one_iff_isFixedPt).2 hc] at hx
        omega
      simp only [Finset.mem_filter]
      exact ⟨cycleOf_mem_cycleFactorsFinset_iff.2 hxs, by rw [← per_eq_card π hxs, hx]⟩
    rw [Finset.card_eq_sum_card_fiberwise ht]
    have hfib : ∀ c ∈ π.cycleFactorsFinset.filter (fun c => n = c.support.card),
        ((Finset.univ.filter (fun x => minimalPeriod π x = n)).filter
          (fun x => π.cycleOf x = c)).card = n := by
      intro c hc
      simp only [Finset.mem_filter] at hc
      have : (Finset.univ.filter (fun x => minimalPeriod π x = n)).filter
          (fun x => π.cycleOf x = c) = c.support := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hx, rfl⟩
          have hxs : x ∈ π.support := by
            by_contra hc'
            rw [Perm.mem_support, not_not] at hc'
            rw [(minimalPeriod_eq_one_iff_isFixedPt).2 hc'] at hx
            omega
          exact mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, hxs⟩
        · intro hx
          have hxs : x ∈ π.support := mem_cycleFactorsFinset_support_le hc.1 hx
          have hcx : c = π.cycleOf x := (eq_cycleOf_of_mem_cycleFactorsFinset_iff π c hc.1 x).2 hx
          refine ⟨?_, hcx.symm⟩
          rw [per_eq_card π hxs, ← hcx, hc.2]
      rw [this, hc.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl

theorem per_apply (π : Perm α) (x : α) : minimalPeriod π (π x) = minimalPeriod π x := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  unfold IsPeriodicPt IsFixedPt
  rw [← iterate_succ_apply, iterate_succ_apply']
  exact π.injective.eq_iff

theorem count_zero_parts (π : Perm α) : π.partition.parts.count 0 = 0 :=
  Multiset.count_eq_zero.2 (fun h => (lt_irrefl 0 (π.partition.parts_pos h)))

end period

section double
open Function
variable {p : ℕ} (rows : Fin 2 → Perm (Fin p))

theorem pi_apply0 (j : Fin p) : (rowPerm rows * swapColumns p) (0, j) = (1, rows 1 j) := by
  simp [rowPerm, swapColumns, columnPerm, Perm.mul_apply]

theorem pi_apply1 (j : Fin p) : (rowPerm rows * swapColumns p) (1, j) = (0, rows 0 j) := by
  simp [rowPerm, swapColumns, columnPerm, Perm.mul_apply]

theorem pi_iter_even (m : ℕ) (j : Fin p) :
    (⇑(rowPerm rows * swapColumns p))^[2 * m] (0, j) = (0, (⇑(rows 0 * rows 1))^[m] j) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 + 2 * m by ring, iterate_add_apply, ih]
    change (rowPerm rows * swapColumns p) ((rowPerm rows * swapColumns p) (0, _)) = _
    rw [pi_apply0, pi_apply1, iterate_succ_apply', Perm.mul_apply]

theorem pi_iter_odd (m : ℕ) (j : Fin p) :
    ((⇑(rowPerm rows * swapColumns p))^[2 * m + 1] (0, j)).1 = 1 := by
  rw [iterate_succ_apply', pi_iter_even, pi_apply0]

theorem per_pi0 (j : Fin p) :
    minimalPeriod (rowPerm rows * swapColumns p) (0, j) =
      2 * minimalPeriod (rows 0 * rows 1) j := by
  apply Nat.dvd_antisymm
  · rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    unfold IsPeriodicPt IsFixedPt
    rw [pi_iter_even, iterate_minimalPeriod]
  · have h := isPeriodicPt_minimalPeriod (rowPerm rows * swapColumns p) (0, j)
    obtain ⟨m, hm | hm⟩ :=
      Nat.even_or_odd' (minimalPeriod (rowPerm rows * swapColumns p) (0, j))
    · rw [hm] at h ⊢
      unfold IsPeriodicPt IsFixedPt at h
      rw [pi_iter_even] at h
      have h' : (⇑(rows 0 * rows 1))^[m] j = j := (Prod.mk.inj h).2
      exact mul_dvd_mul_left 2 (IsPeriodicPt.minimalPeriod_dvd h')
    · exfalso
      rw [hm] at h
      have := pi_iter_odd rows m j
      unfold IsPeriodicPt IsFixedPt at h
      rw [h] at this
      simp at this

theorem per_pi1 (j : Fin p) :
    minimalPeriod (rowPerm rows * swapColumns p) (1, rows 1 j) =
      2 * minimalPeriod (rows 0 * rows 1) j := by
  rw [← pi_apply0, per_apply, per_pi0]

theorem card_per_pi (n : ℕ) :
    (Finset.univ.filter (fun x => minimalPeriod (rowPerm rows * swapColumns p) x = n)).card =
      2 * (Finset.univ.filter (fun j => 2 * minimalPeriod (rows 0 * rows 1) j = n)).card := by
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [← Equiv.sum_comp (rows 1) (fun j =>
    if minimalPeriod (rowPerm rows * swapColumns p) (1, j) = n then 1 else 0)]
  simp only [per_pi0, per_pi1]
  ring

theorem part2 : (rowPerm rows * swapColumns p).partition.parts =
    (rows 0 * rows 1).partition.parts.map (fun len => 2 * len) := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [count_zero_parts, Multiset.count_eq_zero.2]
    intro h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 h
    have := (rows 0 * rows 1).partition.parts_pos ha
    omega
  · have h1 := card_period (rowPerm rows * swapColumns p) n hn
    rw [card_per_pi] at h1
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hm : 0 < m := by omega
      have h2 := card_period (rows 0 * rows 1) m hm
      have e : Finset.univ.filter (fun j => 2 * minimalPeriod (rows 0 * rows 1) j = 2 * m) =
          Finset.univ.filter (fun j => minimalPeriod (rows 0 * rows 1) j = m) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [e, h2] at h1
      rw [Multiset.count_map_eq_count' (fun len => 2 * len) _
        (fun a b h => by simpa using h)]
      have : 2 * m * Multiset.count (2 * m) (rowPerm rows * swapColumns p).partition.parts =
          2 * m * Multiset.count m (rows 0 * rows 1).partition.parts := by rw [← h1]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · have e : Finset.univ.filter (fun j => 2 * minimalPeriod (rows 0 * rows 1) j = 2 * m + 1) =
          ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [e, Finset.card_empty, mul_zero] at h1
      have hz : Multiset.count (2 * m + 1)
          ((rows 0 * rows 1).partition.parts.map (fun len => 2 * len)) = 0 := by
        apply Multiset.count_eq_zero.2
        intro h
        obtain ⟨a, _, h0⟩ := Multiset.mem_map.1 h
        omega
      rw [hz]
      rcases Nat.mul_eq_zero.1 h1.symm with h | h
      · omega
      · exact h

end double

theorem part3 : ∃ rows rows' : Fin 2 → Perm (Fin 3),
      (∀ i, (rows i).partition.parts = ({3} : Multiset ℕ) ∧
        (rows' i).partition.parts = ({3} : Multiset ℕ)) ∧
      (rowPerm rows * swapColumns 3).partition.parts = ({6} : Multiset ℕ) ∧
      (rowPerm rows' * swapColumns 3).partition.parts = Multiset.replicate 3 2 := by
  have hc : (finRotate 3).partition.parts = ({3} : Multiset ℕ) := by decide
  have hc' : (finRotate 3)⁻¹.partition.parts = ({3} : Multiset ℕ) := by decide
  have hcc : (finRotate 3 * finRotate 3).partition.parts = ({3} : Multiset ℕ) := by decide
  have h1 : (1 : Perm (Fin 3)).partition.parts = Multiset.replicate 3 1 := by decide
  refine ⟨fun _ => finRotate 3, fun i => if i = 0 then finRotate 3 else (finRotate 3)⁻¹,
    ?_, ?_, ?_⟩
  · intro i
    refine ⟨hc, ?_⟩
    show (if i = 0 then finRotate 3 else (finRotate 3)⁻¹).partition.parts = _
    split_ifs
    · exact hc
    · exact hc'
  · rw [part2, hcc]; rfl
  · rw [part2]
    show (finRotate 3 * (finRotate 3)⁻¹).partition.parts.map _ = _
    rw [mul_inv_cancel, h1, Multiset.map_replicate]

end OMA.MO254756

theorem OMA.solution : type_of% @OMA.S_mo_254756.main := by
  refine ⟨?_, fun p rows => OMA.MO254756.part2 rows, OMA.MO254756.part3⟩
  intro p q rows cols
  have h1 := OMA.MO254756.genus (OMA.S_mo_254756.rowPerm rows)
    (OMA.S_mo_254756.columnPerm cols)
  have h2 := OMA.MO254756.parity_mul (OMA.S_mo_254756.rowPerm rows)
    (OMA.S_mo_254756.columnPerm cols)
  have hN : Fintype.card (Fin q × Fin p) = p * q := by simp [mul_comm]
  rw [hN] at h1 h2
  have hT : OMA.S_mo_254756.orbitCount (OMA.S_mo_254756.rowPerm rows)
      (OMA.S_mo_254756.columnPerm cols) =
      Nat.card (Quot (fun x y : Fin q × Fin p => y = (OMA.S_mo_254756.rowPerm rows) x ∨
        y = (OMA.S_mo_254756.columnPerm cols) x)) := rfl
  rw [hT]
  refine ⟨(p * q + 2 * Nat.card (Quot (fun x y : Fin q × Fin p =>
      y = (OMA.S_mo_254756.rowPerm rows) x ∨ y = (OMA.S_mo_254756.columnPerm cols) x)) -
      (OMA.S_mo_254756.cycleCount (OMA.S_mo_254756.rowPerm rows) +
        OMA.S_mo_254756.cycleCount (OMA.S_mo_254756.columnPerm cols) +
        OMA.S_mo_254756.cycleCount (OMA.S_mo_254756.rowPerm rows *
          OMA.S_mo_254756.columnPerm cols))) / 2, ?_⟩
  omega
