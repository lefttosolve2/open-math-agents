import OMAStatements.S_mo_356603

universe u

private theorem end_eq {A : Type*} [TopologicalSpace A] [TotallyDisconnectedSpace A] {x y : A} (p : Path x y) : x = y :=
  (isPreconnected_range p.continuous).subsingleton ⟨0, p.source⟩ ⟨1, p.target⟩

private theorem counter : type_of% @OMA.S_mo_356603.main.{u} := by
  intro h
  let X := TopCat.of PUnit.{u+1}
  let Y := TopCat.of (ULift.{u} ℚ)
  let i : C(X,Y) := ContinuousMap.const _ (ULift.up 0)
  have hm : ∀ (Z : TopCat.{u}) (f g : C(Z,X)), (i.comp f).Homotopic (i.comp g) → f.Homotopic g := by
    intro Z f g _
    have : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
    subst g
    exact .refl f
  obtain ⟨W,e,r,⟨re⟩,_,⟨ei⟩⟩ := h X Y i hm
  let b : X ⊕ W → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have hb : Continuous b := continuous_const.sumElim continuous_const
  have hz : b (e (ULift.up 0)) = true := end_eq ((ei.evalAt PUnit.unit).map hb)
  have hr (q : ℚ) : (r (e (ULift.up q))).down = q :=
    end_eq ((re.evalAt (ULift.up q)).map continuous_uliftDown)
  have hop : IsOpen ((fun q : ℚ => b (e (ULift.up q))) ⁻¹' {true}) :=
    (isOpen_discrete _).preimage (hb.comp (e.continuous.comp continuous_uliftUp))
  apply not_isOpen_singleton (0 : ℚ)
  convert hop using 1
  ext q
  change q = 0 ↔ b (e (ULift.up q)) = true
  constructor
  · rintro rfl; exact hz
  · intro hq
    have left (s : X ⊕ W) (hs : b s = true) : s = Sum.inl PUnit.unit := by
      cases s with
      | inl x => congr 1
      | inr w => cases hs
    have heq := (left _ hq).trans (left _ hz).symm
    rw [← hr q, heq, hr 0]

theorem OMA.solution : type_of% @OMA.S_mo_356603.main := by
  exact counter
