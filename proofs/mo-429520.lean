import OMAStatements.S_mo_429520

open NumberField OMA.S_mo_429520

lemma mo429520_field : fieldS ℤ ℚ ∅ = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply sSup_le
  intro L hL
  change admissible ℤ ℚ ∅ L at hL
  have : FiniteDimensional ℚ L := hL.1
  have : NumberField L := by constructor <;> infer_instance
  have hr : Module.finrank ℚ L = 1 := by
    by_contra hn
    obtain ⟨p, hp, hnp⟩ := NumberField.exists_not_isUnramifiedIn
      (K := L) (𝒪 := integralClosure ℤ L) hn
    let P : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hP : P.IsPrime := (Ideal.span_singleton_prime (by exact hp'.ne_zero)).2 hp'
    have hne : P ≠ ⊥ := by
      simpa [P, Ideal.span_singleton_eq_bot] using hp'.ne_zero
    exact hnp (hL.2 (fun x => by simp) P hne hP (by simp))
  intro x hx
  obtain ⟨q, hq⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 (⟨x, hx⟩ : L)
  exact IntermediateField.mem_bot.mpr ⟨q, congrArg Subtype.val hq⟩

lemma mo429520_group : Subsingleton (GroupS ℤ ℚ ∅) := by
  unfold GroupS
  rw [mo429520_field]
  refine ⟨fun f g => ?_⟩
  apply AlgEquiv.ext
  intro x
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp x.property
  have hx : algebraMap ℚ (↥(⊥ : IntermediateField ℚ ℂ)) q = x := Subtype.ext hq
  rw [← hx]
  exact (f.commutes q).trans (g.commutes q).symm

section
variable {G A : Type*} [Group G] [TopologicalSpace G] [Subsingleton G]
  [AddCommGroup A] [TopologicalSpace A] (r : G →* Module.End ℤ A)

def mo429520_h1 : Unique (HOne r) := by
  have hz : ∀ f g : ZOne r, f = g := fun f g => Subtype.ext (funext fun x => by
    rw [Subsingleton.elim x 1, f.property.2.1, g.property.2.1])
  let z : ZOne r := ⟨fun _ => 0, continuous_const, rfl, by simp⟩
  refine ⟨⟨Quot.mk _ z⟩, ?_⟩
  intro x
  change x = Quot.mk _ z
  induction x using Quot.ind with
  | mk f => exact congrArg (Quot.mk _) (hz f z)

def mo429520_h2 : Unique (HTwo r) := by
  have hz : ∀ f g : ZTwo r, f = g := fun f g => Subtype.ext (funext fun x => by
    obtain ⟨a,b⟩ := x
    rw [Subsingleton.elim a 1, f.property.2.1, g.property.2.1])
  let z : ZTwo r := ⟨fun _ => 0, continuous_const, by simp, by simp, by simp⟩
  refine ⟨⟨Quot.mk _ z⟩, ?_⟩
  intro x
  change x = Quot.mk _ z
  induction x using Quot.ind with
  | mk f => exact congrArg (Quot.mk _) (hz f z)
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429520.main) := by
  classical
  intro h
  have : Subsingleton (GroupS ℤ ℚ ∅) := mo429520_group
  let r : GroupS ℤ ℚ ∅ →* Module.End ℤ (ZMod 2) := 1
  let e : InfinitePlace ℚ → (fieldS ℤ ℚ ∅ →+* ℂ) := fun _ => (fieldS ℤ ℚ ∅).subtype
  letI := mo429520_h1 r
  letI := mo429520_h2 r
  have hI : Nat.card (OMA.S_mo_429520.Inv r) = 2 := by
    let f : OMA.S_mo_429520.Inv r ≃ ZMod 2 :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun _ => rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, ZMod.card]
  have hLocal (v : InfinitePlace ℚ) : Nat.card (LocalInv r (e v)) = 2 := by
    let f : LocalInv r (e v) ≃ ZMod 2 :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, fun _ _ => rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr f, Nat.card_eq_fintype_card, ZMod.card]
  have hh := @h ℚ ℤ _ _ _ _ _ _ _ _ ∅ (by simp) (ZMod 2) _ _ _ _ r
    (fun _ => continuous_const) e (fun _ => Subsingleton.elim _ _)
    (by unfold OMA.S_mo_429520.Inv; infer_instance) inferInstance inferInstance
  have h1 : Nat.card (HOne r) = 1 := Nat.card_unique
  have h2 : Nat.card (HTwo r) = 1 := Nat.card_unique
  have hm : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hI, h1, h2, hm, Module.finrank_self] at hh
  simp only [hLocal, Finset.prod_const, Finset.card_univ, Fintype.card_unique] at hh
  norm_num at hh
