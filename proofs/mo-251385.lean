import OMAStatements.S_mo_251385

namespace OMA.S_mo_251385

variable {A B : Type*} [DistribLattice A] [Order.Coframe B]

lemma meetValue_monotone (f g : SupHom A B) : Monotone (meetValue f g) := by
  intro a b hab
  unfold meetValue
  refine le_iInf fun p => ?_
  let q : Decomposition a :=
    ⟨((a : WithBot A) ⊓ p.val.1, (a : WithBot A) ⊓ p.val.2), by
      change (a : WithBot A) ⊓ p.val.1 ⊔ (a : WithBot A) ⊓ p.val.2 = a
      rw [← inf_sup_left, p.property, inf_eq_left.mpr (WithBot.coe_le_coe.mpr hab)]⟩
  exact (iInf_le _ q).trans
    (sup_le_sup (OrderHomClass.monotone (extend f) inf_le_right)
      (OrderHomClass.monotone (extend g) inf_le_right))

def meetHom (f g : SupHom A B) : SupHom A B where
  toFun := meetValue f g
  map_sup' a b := by
    refine le_antisymm ?_
      (sup_le (meetValue_monotone f g le_sup_left) (meetValue_monotone f g le_sup_right))
    unfold meetValue
    rw [iInf_sup_iInf]
    refine le_iInf fun p => ?_
    let q : Decomposition (a ⊔ b) :=
      ⟨(p.1.val.1 ⊔ p.2.val.1, p.1.val.2 ⊔ p.2.val.2), by
        change (p.1.val.1 ⊔ p.2.val.1) ⊔ (p.1.val.2 ⊔ p.2.val.2) =
          ((a ⊔ b : A) : WithBot A)
        rw [sup_sup_sup_comm, p.1.property, p.2.property, WithBot.coe_sup]⟩
    refine (iInf_le _ q).trans ?_
    change extend f (p.1.val.1 ⊔ p.2.val.1) ⊔ extend g (p.1.val.2 ⊔ p.2.val.2) ≤ _
    rw [map_sup, map_sup, sup_sup_sup_comm]

lemma extend_le_extend {f g : SupHom A B} (h : f ≤ g) (a : WithBot A) :
    extend f a ≤ extend g a := by
  induction a using WithBot.recBotCoe with
  | bot => exact le_rfl
  | coe a => exact h a

lemma meetHom_isGreatest (f g : SupHom A B) :
    IsGreatest (Set.Iic f ∩ Set.Iic g) (meetHom f g) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a
    let p : Decomposition a := ⟨(a, ⊥), sup_bot_eq _⟩
    change (⨅ q : Decomposition a, extend f q.val.1 ⊔ extend g q.val.2) ≤ f a
    exact (iInf_le _ p).trans (sup_bot_eq (f a)).le
  · intro a
    let p : Decomposition a := ⟨(⊥, a), bot_sup_eq _⟩
    change (⨅ q : Decomposition a, extend f q.val.1 ⊔ extend g q.val.2) ≤ g a
    exact (iInf_le _ p).trans (bot_sup_eq (g a)).le
  · intro k hk
    have hf : k ≤ f := hk.1
    have hg : k ≤ g := hk.2
    intro a
    change k a ≤ ⨅ q : Decomposition a, extend f q.val.1 ⊔ extend g q.val.2
    refine le_iInf fun p => ?_
    calc
      k a = extend k (p.val.1 ⊔ p.val.2) := by rw [p.property]; rfl
      _ = extend k p.val.1 ⊔ extend k p.val.2 := map_sup _ _ _
      _ ≤ extend f p.val.1 ⊔ extend g p.val.2 :=
        sup_le_sup (extend_le_extend hf _) (extend_le_extend hg _)

lemma extend_sup_apply (f g : SupHom A B) (a : WithBot A) :
    extend (f ⊔ g) a = extend f a ⊔ extend g a := by
  induction a using WithBot.recBotCoe with
  | bot => exact (sup_idem _).symm
  | coe a => rfl

lemma sup_meetHom (f g h : SupHom A B) :
    h ⊔ meetHom f g = meetHom (h ⊔ f) (h ⊔ g) := by
  ext a
  change (h a ⊔ ⨅ p : Decomposition a, extend f p.val.1 ⊔ extend g p.val.2) =
    ⨅ p : Decomposition a, extend (h ⊔ f) p.val.1 ⊔ extend (h ⊔ g) p.val.2
  rw [sup_iInf_eq]
  congr 1
  funext p
  have hp : extend h p.val.1 ⊔ extend h p.val.2 = h a := by
    rw [← map_sup, p.property]
    rfl
  rw [extend_sup_apply, extend_sup_apply, sup_sup_sup_comm, hp]

end OMA.S_mo_251385

theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  exact ⟨S_mo_251385.meetHom, fun _ _ _ => rfl,
    S_mo_251385.meetHom_isGreatest, S_mo_251385.sup_meetHom⟩
