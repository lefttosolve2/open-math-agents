import OMAStatements.S_mo_509728

namespace OMA.P_mo_509728

open OMA.S_mo_509728

private theorem entails_sound {a b : Formula} (h : Entails a b)
    (H : HeytingAlg) (val : Nat → H.Carrier) :
    H.le (eval H val a) (eval H val b) := by
  induction h with
  | refl x => exact H.le_refl (eval H val x)
  | trans _ _ ih1 ih2 => exact H.le_trans ih1 ih2
  | bot_elim x => exact H.bot_le (eval H val x)
  | top_intro x => exact H.le_top (eval H val x)
  | and_elim_l x y => exact H.inf_le_left (eval H val x) (eval H val y)
  | and_elim_r x y => exact H.inf_le_right (eval H val x) (eval H val y)
  | and_intro _ _ ih1 ih2 => exact H.le_inf ih1 ih2
  | or_intro_l x y => exact H.le_sup_left (eval H val x) (eval H val y)
  | or_intro_r x y => exact H.le_sup_right (eval H val x) (eval H val y)
  | or_elim _ _ ih1 ih2 => exact H.sup_le ih1 ih2
  | imp_intro _ ih => exact H.le_himp_iff.mpr ih
  | imp_elim _ ih => exact H.le_himp_iff.mp ih

private theorem provable_sound {φ : Formula} (h : Provable φ) : ValidHeyting φ := by
  intro H val
  exact H.le_antisymm (H.le_top (eval H val φ)) (entails_sound h H val)

private def FormulaEquiv (a b : Formula) : Prop :=
  Entails a b ∧ Entails b a

private def formulaSetoid : Setoid Formula where
  r := FormulaEquiv
  iseqv :=
    { refl := fun a => ⟨Entails.refl a, Entails.refl a⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 => ⟨Entails.trans h1.1 h2.1, Entails.trans h2.2 h1.2⟩ }

private abbrev LindCarrier : Type := Quotient formulaSetoid

private def lindMk (a : Formula) : LindCarrier :=
  Quotient.mk formulaSetoid a

private theorem entails_and_congr {a a' b b' : Formula}
    (ha : FormulaEquiv a a') (hb : FormulaEquiv b b') :
    FormulaEquiv (Formula.and a b) (Formula.and a' b') :=
  ⟨Entails.and_intro
      (Entails.trans (Entails.and_elim_l a b) ha.1)
      (Entails.trans (Entails.and_elim_r a b) hb.1),
   Entails.and_intro
      (Entails.trans (Entails.and_elim_l a' b') ha.2)
      (Entails.trans (Entails.and_elim_r a' b') hb.2)⟩

private theorem entails_or_congr {a a' b b' : Formula}
    (ha : FormulaEquiv a a') (hb : FormulaEquiv b b') :
    FormulaEquiv (Formula.or a b) (Formula.or a' b') :=
  ⟨Entails.or_elim
      (Entails.trans ha.1 (Entails.or_intro_l a' b'))
      (Entails.trans hb.1 (Entails.or_intro_r a' b')),
   Entails.or_elim
      (Entails.trans ha.2 (Entails.or_intro_l a b))
      (Entails.trans hb.2 (Entails.or_intro_r a b))⟩

private theorem entails_imp_congr {a a' b b' : Formula}
    (ha : FormulaEquiv a a') (hb : FormulaEquiv b b') :
    FormulaEquiv (Formula.imp a b) (Formula.imp a' b') :=
  ⟨Entails.imp_intro
      (Entails.trans
        (Entails.and_intro
          (Entails.and_elim_l (Formula.imp a b) a')
          (Entails.trans (Entails.and_elim_r (Formula.imp a b) a') ha.2))
        (Entails.trans (Entails.imp_elim (Entails.refl (Formula.imp a b))) hb.1)),
   Entails.imp_intro
      (Entails.trans
        (Entails.and_intro
          (Entails.and_elim_l (Formula.imp a' b') a)
          (Entails.trans (Entails.and_elim_r (Formula.imp a' b') a) ha.1))
        (Entails.trans (Entails.imp_elim (Entails.refl (Formula.imp a' b'))) hb.2))⟩

private def lindLe : LindCarrier → LindCarrier → Prop :=
  Quotient.lift₂ Entails fun _ _ _ _ ha hb =>
    propext ⟨fun h => Entails.trans ha.2 (Entails.trans h hb.1),
      fun h => Entails.trans ha.1 (Entails.trans h hb.2)⟩

private def lindInf : LindCarrier → LindCarrier → LindCarrier :=
  Quotient.lift₂ (fun a b => lindMk (Formula.and a b)) fun _ _ _ _ ha hb =>
    Quotient.sound (entails_and_congr ha hb)

private def lindSup : LindCarrier → LindCarrier → LindCarrier :=
  Quotient.lift₂ (fun a b => lindMk (Formula.or a b)) fun _ _ _ _ ha hb =>
    Quotient.sound (entails_or_congr ha hb)

private def lindHimp : LindCarrier → LindCarrier → LindCarrier :=
  Quotient.lift₂ (fun a b => lindMk (Formula.imp a b)) fun _ _ _ _ ha hb =>
    Quotient.sound (entails_imp_congr ha hb)

private def lindenbaum : HeytingAlg where
  Carrier := LindCarrier
  le := lindLe
  bot := lindMk Formula.bot
  top := lindMk Formula.top
  inf := lindInf
  sup := lindSup
  himp := lindHimp
  le_refl := fun x => Quotient.inductionOn x fun a => Entails.refl a
  le_trans := fun {x y z} =>
    Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.trans h1 h2
  le_antisymm := fun {x y} =>
    Quotient.inductionOn₂ x y fun _ _ h1 h2 => Quotient.sound ⟨h1, h2⟩
  bot_le := fun x => Quotient.inductionOn x fun a => Entails.bot_elim a
  le_top := fun x => Quotient.inductionOn x fun a => Entails.top_intro a
  inf_le_left := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.and_elim_l a b
  inf_le_right := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.and_elim_r a b
  le_inf := fun {z x y} =>
    Quotient.inductionOn₃ z x y fun _ _ _ h1 h2 => Entails.and_intro h1 h2
  le_sup_left := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.or_intro_l a b
  le_sup_right := fun x y => Quotient.inductionOn₂ x y fun a b => Entails.or_intro_r a b
  sup_le := fun {x y z} =>
    Quotient.inductionOn₃ x y z fun _ _ _ h1 h2 => Entails.or_elim h1 h2
  le_himp_iff := fun {x y z} =>
    Quotient.inductionOn₃ x y z fun _ _ _ => ⟨Entails.imp_elim, Entails.imp_intro⟩

private theorem eval_lindenbaum (φ : Formula) :
    eval lindenbaum (fun n => lindMk (Formula.var n)) φ = lindMk φ := by
  induction φ with
  | var n => rfl
  | bot => rfl
  | top => rfl
  | and a b iha ihb =>
    change lindInf (eval lindenbaum (fun n => lindMk (Formula.var n)) a)
      (eval lindenbaum (fun n => lindMk (Formula.var n)) b) = lindMk (Formula.and a b)
    rw [iha, ihb]
    rfl
  | or a b iha ihb =>
    change lindSup (eval lindenbaum (fun n => lindMk (Formula.var n)) a)
      (eval lindenbaum (fun n => lindMk (Formula.var n)) b) = lindMk (Formula.or a b)
    rw [iha, ihb]
    rfl
  | imp a b iha ihb =>
    change lindHimp (eval lindenbaum (fun n => lindMk (Formula.var n)) a)
      (eval lindenbaum (fun n => lindMk (Formula.var n)) b) = lindMk (Formula.imp a b)
    rw [iha, ihb]
    rfl

private theorem valid_complete {φ : Formula} (h : ValidHeyting φ) : Provable φ := by
  have heq : eval lindenbaum (fun n => lindMk (Formula.var n)) φ = lindenbaum.top :=
    h lindenbaum (fun n => lindMk (Formula.var n))
  rw [eval_lindenbaum] at heq
  exact (Quotient.exact heq).2

private def threeChain : HeytingAlg where
  Carrier := Fin 3
  le := fun x y => x.val ≤ y.val
  bot := ⟨0, by decide⟩
  top := ⟨2, by decide⟩
  inf := fun x y => if x.val ≤ y.val then x else y
  sup := fun x y => if x.val ≤ y.val then y else x
  himp := fun x y => if x.val ≤ y.val then ⟨2, by decide⟩ else y
  le_refl := fun x => Nat.le_refl x.val
  le_trans := fun h1 h2 => Nat.le_trans h1 h2
  le_antisymm := fun h1 h2 => Fin.ext (Nat.le_antisymm h1 h2)
  bot_le := fun x => Nat.zero_le x.val
  le_top := fun x => Nat.le_of_lt_succ x.isLt
  inf_le_left := fun x y => by
    split
    · exact Nat.le_refl x.val
    · rename_i h
      omega
  inf_le_right := fun x y => by
    split
    · assumption
    · exact Nat.le_refl y.val
  le_inf := fun h1 h2 => by
    split
    · exact h1
    · exact h2
  le_sup_left := fun x y => by
    split
    · assumption
    · exact Nat.le_refl x.val
  le_sup_right := fun x y => by
    split
    · exact Nat.le_refl y.val
    · rename_i h
      omega
  sup_le := fun h1 h2 => by
    split
    · exact h2
    · exact h1
  le_himp_iff := fun {x y z} => by
    constructor
    · intro h
      split at h
      · rename_i hyz
        split
        · rename_i hxy
          exact Nat.le_trans hxy hyz
        · exact hyz
      · split
        · rename_i hxy
          exact h
        · rename_i hny
          omega
    · intro h
      split
      · exact Nat.le_of_lt_succ x.isLt
      · rename_i hnyz
        split at h
        · exact h
        · exact False.elim (hnyz h)

private theorem not_provable_lem :
    ¬ Provable (Formula.or (Formula.var 0) (Formula.imp (Formula.var 0) Formula.bot)) := by
  intro hprov
  have hval : (eval threeChain (fun _ => ⟨1, by decide⟩)
      (Formula.or (Formula.var 0) (Formula.imp (Formula.var 0) Formula.bot)) : Fin 3) =
      (threeChain.top : Fin 3) :=
    provable_sound hprov threeChain (fun _ => ⟨1, by decide⟩)
  have hne : (eval threeChain (fun _ => ⟨1, by decide⟩)
      (Formula.or (Formula.var 0) (Formula.imp (Formula.var 0) Formula.bot)) : Fin 3) ≠
      (threeChain.top : Fin 3) := by
    intro h
    have hv := congrArg Fin.val h
    simp [eval, threeChain] at hv
  exact hne hval

end OMA.P_mo_509728

theorem OMA.solution : type_of% @OMA.S_mo_509728.main :=
  ⟨fun _ => ⟨OMA.P_mo_509728.provable_sound, OMA.P_mo_509728.valid_complete⟩,
   OMA.P_mo_509728.not_provable_lem⟩
