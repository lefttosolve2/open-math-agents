import OMAStatements.S_mo_479885

open OMA.S_mo_479885

private def leftTranslation (G : Type*) [Group G] : G →* Equiv.Perm (G × Bool) where
  toFun g := (Equiv.mulLeft g).prodCongr (Equiv.refl Bool)
  map_one' := by ext ⟨x, b⟩ <;> simp
  map_mul' g h := by ext ⟨x, b⟩ <;> simp [mul_assoc]

private def flipAtOne (G : Type*) [Group G] [DecidableEq G] : Equiv.Perm (G × Bool) where
  toFun p := (p.1, if p.1 = 1 then !p.2 else p.2)
  invFun p := (p.1, if p.1 = 1 then !p.2 else p.2)
  left_inv := by rintro ⟨x, b⟩; by_cases h : x = 1 <;> simp [h]
  right_inv := by rintro ⟨x, b⟩; by_cases h : x = 1 <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_mo_479885.main := by
  classical
  intro X _ R
  let G := PresentedGroup (R : Set (FreeGroup X))
  let H := PresentedGroup (∅ : Set (FreeGroup Unit))
  let e : PresentedGroup (extendedRelators R) ≃* Monoid.Coprod G H := by
    exact PresentedGroup.coprodPresentations (R : Set (FreeGroup X)) (∅ : Set (FreeGroup Unit))
  constructor
  · intro h
    have hcomm (a b : Monoid.Coprod G H) : a * b = b * a := by
      simpa using congrArg e (h (e.symm a) (e.symm b))
    let other : H →* Equiv.Perm (G × Bool) :=
      PresentedGroup.toGroup (f := fun _ : Unit => flipAtOne G) (by simp)
    have hother : other (PresentedGroup.of ()) = flipAtOne G := by
      exact PresentedGroup.toGroup.of _
    let act := Monoid.Coprod.lift (leftTranslation G) other
    have trivial (g : G) : g = 1 := by
      by_contra hn
      have hprod := hcomm (Monoid.Coprod.inl g) (Monoid.Coprod.inr (PresentedGroup.of ()))
      have hright : act (Monoid.Coprod.inr (PresentedGroup.of ())) = flipAtOne G := by
        change Monoid.Coprod.lift (leftTranslation G) other
          (Monoid.Coprod.inr (PresentedGroup.of ())) = _
        rw [Monoid.Coprod.lift_apply_inr]
        exact hother
      have hleft : act (Monoid.Coprod.inl g) = leftTranslation G g :=
        Monoid.Coprod.lift_apply_inl _ _ _
      have he := congrArg act hprod
      rw [map_mul, map_mul, hleft, hright] at he
      have hb := congrArg (fun p : Equiv.Perm (G × Bool) => (p (1, false)).2) he
      simpa [leftTranslation, flipAtOne, hn] using hb
    exact ⟨fun a b => (trivial a).trans (trivial b).symm⟩
  · intro h a b
    have hretract : Function.Injective (Monoid.Coprod.snd : Monoid.Coprod G H →* H) := by
      have hleft : (Monoid.Coprod.inr : H →* Monoid.Coprod G H).comp Monoid.Coprod.snd =
          MonoidHom.id _ := by
        apply Monoid.Coprod.hom_ext
        · apply MonoidHom.ext
          intro g
          have hg : g = (1 : G) := h.elim _ _
          simp [hg]
        · apply MonoidHom.ext
          intro x
          simp
      exact (show Function.LeftInverse
        (Monoid.Coprod.inr : H →* Monoid.Coprod G H) Monoid.Coprod.snd from
          fun x => DFunLike.congr_fun hleft x).injective
    let mapToFree : H →* FreeGroup Unit :=
      PresentedGroup.toGroup (f := FreeGroup.of) (by simp)
    have hfree : Function.Injective mapToFree := by
      have hleft : (PresentedGroup.mk (∅ : Set (FreeGroup Unit))).comp mapToFree =
          MonoidHom.id _ := by
        apply PresentedGroup.ext
        intro u
        change (PresentedGroup.mk (∅ : Set (FreeGroup Unit))) (mapToFree (PresentedGroup.of u)) = _
        rw [show mapToFree (PresentedGroup.of u) = FreeGroup.of u from PresentedGroup.toGroup.of _]
        rfl
      exact (show Function.LeftInverse
        (PresentedGroup.mk (∅ : Set (FreeGroup Unit))) mapToFree from
          fun x => DFunLike.congr_fun hleft x).injective
    apply e.injective
    apply hretract
    apply hfree
    apply FreeGroup.mulEquivIntOfUnique.injective
    simp only [map_mul]
    exact mul_comm _ _
