import OMAStatements.S_mo_247177

namespace D8Zeta
open CategoryTheory CategoryTheory.ComposableArrows

noncomputable def stepEquiv (M : Type) [Monoid M] (n : ℕ) :
    ComposableArrows (SingleObj M) (n+1) ≃ M × ComposableArrows (SingleObj M) n where
  toFun F := (F.map' 0 1,F.δ₀)
  invFun p := p.2.precomp (X := SingleObj.star M) p.1
  left_inv F := by
    obtain ⟨F₀,X,f,rfl⟩ := ComposableArrows.precomp_surjective F
    cases X
    rfl
  right_inv p := by rcases p with ⟨f,F⟩;rfl

lemma chain_card (M : Type) [Monoid M] (n : ℕ) :
    Nat.card (ComposableArrows (SingleObj M) n)=Nat.card M^n := by
  induction n with
  | zero =>
    letI : Subsingleton (ComposableArrows (SingleObj M) 0) :=
      ⟨fun F G => ComposableArrows.ext₀ (Subsingleton.elim _ _)⟩
    letI : Nonempty (ComposableArrows (SingleObj M) 0) :=
      ⟨ComposableArrows.mk₀ (SingleObj.star M)⟩
    simpa only [pow_zero] using (Nat.card_unique (α := ComposableArrows (SingleObj M) 0))
  | succ n ih =>
    calc
      _ = Nat.card (M × ComposableArrows (SingleObj M) n) := Nat.card_congr (stepEquiv M n)
      _ = Nat.card M*Nat.card (ComposableArrows (SingleObj M) n) := Nat.card_prod _ _
      _ = _ := by rw [ih,pow_succ,mul_comm]

lemma no_equiv : ¬ Nonempty (SingleObj (Multiplicative (ZMod 2)) ≌ SingleObj (ZMod 2)) := by
  rintro ⟨e⟩
  let X := SingleObj.star (Multiplicative (ZMod 2))
  let z : e.functor.obj X ⟶ e.functor.obj X := (0 : ZMod 2)
  let f : X ⟶ X := e.functor.preimage z
  have hf : e.functor.map f=z := e.functor.map_preimage z
  haveI : IsIso z := by rw [← hf];infer_instance
  have hh := IsIso.hom_inv_id z
  have h01 : (0 : ZMod 2)=1 := by
    simpa only [SingleObj.comp_as_mul,SingleObj.id_as_one,z,mul_zero] using hh
  exact (show (0 : ZMod 2) ≠ 1 by decide +kernel) h01
end D8Zeta
namespace D8Zeta
open CategoryTheory OMA.S_mo_247177
lemma same_zeta : zeta (SingleObj (Multiplicative (ZMod 2)))=zeta (SingleObj (ZMod 2)) := by
  let e : Multiplicative (ZMod 2) ≃ ZMod 2 :=
    ⟨Multiplicative.toAdd,Multiplicative.ofAdd,(by intro x;rfl),(by intro x;rfl)⟩
  have hc (n : ℕ) : chainCount (SingleObj (Multiplicative (ZMod 2))) n=
      chainCount (SingleObj (ZMod 2)) n := by
    unfold chainCount
    rw [chain_card,chain_card,Nat.card_congr e]
  unfold zeta
  apply congrArg (fun p : PowerSeries ℚ => PowerSeries.subst p (PowerSeries.exp ℚ))
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mk,hc]

lemma whole : ¬ (∀ (C : Type) [SmallCategory C] [FinCategory C]
    (D : Type) [SmallCategory D] [FinCategory D],zeta C=zeta D → Nonempty (C ≌ D)) := by
  intro h
  exact no_equiv (h (SingleObj (Multiplicative (ZMod 2))) (SingleObj (ZMod 2)) same_zeta)
end D8Zeta
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := D8Zeta.whole
