import OMAStatements.S_mo_194609

namespace OMA.Mo194609

open CategoryTheory TopologicalSpace Topology

universe u

/-- The indiscrete spaces. -/
def Ind : ObjectProperty TopCat.{u} := fun b => b.str = ⊤

/-- The Sierpinski space, lifted to universe `u`. -/
def S : TopCat.{u} := TopCat.of (ULift.{u} Prop)

/-- The same set with the discrete topology. -/
def D : TopCat.{u} := @TopCat.of (ULift.{u} Prop) ⊥

lemma reflective : OMA.S_mo_194609.ConcretelyReflective (forget TopCat.{u}) Ind := by
  intro b
  let a : TopCat.{u} := @TopCat.of b ⊤
  let r : b ⟶ a := @TopCat.ofHom b b b.str ⊤ (@ContinuousMap.mk b b b.str ⊤ id continuous_top)
  refine ⟨a, r, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩
  · intro a' ha' f
    have hc : Continuous[⊤, a'.str] (fun x : b => f x) := continuous_le_rng ha'.ge continuous_top
    refine ⟨@TopCat.ofHom b a' ⊤ a'.str (@ContinuousMap.mk b a' ⊤ a'.str (fun x => f x) hc), ?_, ?_⟩
    · ext x
      rfl
    · intro f'' hf''
      ext x
      exact ConcreteCategory.congr_hom hf'' x
  · rw [eqToHom_refl]
    rfl

lemma not_dense : ¬ OMA.S_mo_194609.FinallyDense (forget TopCat.{u}) Ind := by
  intro hFD
  obtain ⟨ι, a, f, hP, hfin⟩ := hFD S
  let g : (forget TopCat.{u}).obj S ⟶ (forget TopCat.{u}).obj D := TypeCat.ofHom (fun x => x)
  have hsink : ∀ i, ∃ h : a i ⟶ D, (forget TopCat.{u}).map h = (forget TopCat.{u}).map (f i) ≫ g := by
    intro i
    have key : ∀ s : Set (a i), IsOpen s → s = ∅ ∨ s = Set.univ := by
      intro s hs
      have hPi : (a i).str = ⊤ := hP i
      rw [hPi] at hs
      exact (TopologicalSpace.isOpen_top_iff s).mp hs
    have hT : IsOpen[S.str] (ULift.down ⁻¹' ({True} : Set Prop)) :=
      continuous_uliftDown.isOpen_preimage _ isOpen_singleton_true
    have hpre := (f i).hom.continuous.isOpen_preimage _ hT
    have hconst : ∀ x y : a i, f i x = f i y := by
      intro x y
      apply ULift.ext
      rcases key _ hpre with h0 | h1
      · have hx : ¬ ((f i x).down = True) := by
          intro hx
          have hm : x ∈ ⇑(f i) ⁻¹' (ULift.down ⁻¹' ({True} : Set Prop)) := hx
          rw [h0] at hm
          exact hm
        have hy : ¬ ((f i y).down = True) := by
          intro hy
          have hm : y ∈ ⇑(f i) ⁻¹' (ULift.down ⁻¹' ({True} : Set Prop)) := hy
          rw [h0] at hm
          exact hm
        exact propext ⟨fun q => absurd (eq_true q) hx, fun q => absurd (eq_true q) hy⟩
      · have hx : (f i x).down = True := by
          have hm : x ∈ ⇑(f i) ⁻¹' (ULift.down ⁻¹' ({True} : Set Prop)) := by
            rw [h1]; trivial
          exact hm
        have hy : (f i y).down = True := by
          have hm : y ∈ ⇑(f i) ⁻¹' (ULift.down ⁻¹' ({True} : Set Prop)) := by
            rw [h1]; trivial
          exact hm
        exact hx.trans hy.symm
    have hcont : Continuous[(a i).str, ⊥] (fun x => f i x) := by
      rw [continuous_def]
      intro s _
      by_cases hs : ∃ x, f i x ∈ s
      · obtain ⟨x0, hx0⟩ := hs
        have e : (fun x => f i x) ⁻¹' s = Set.univ := by
          apply Set.eq_univ_of_forall
          intro y
          rw [Set.mem_preimage, hconst y x0]
          exact hx0
        rw [e]
        exact isOpen_univ
      · have e : (fun x => f i x) ⁻¹' s = ∅ :=
          Set.subset_empty_iff.mp (fun y hy => hs ⟨y, hy⟩)
        rw [e]
        exact isOpen_empty
    exact ⟨@TopCat.ofHom (a i) (ULift.{u} Prop) (a i).str ⊥
      (@ContinuousMap.mk (a i) (ULift.{u} Prop) (a i).str ⊥ (fun x => f i x) hcont), rfl⟩
  obtain ⟨h, hh⟩ := hfin D g hsink
  have hid : ∀ x : S, h x = x := fun x => types_congr_hom hh x
  have hN : IsOpen[S.str] (⇑h ⁻¹' {x : ULift.{u} Prop | ¬ x.down}) :=
    h.hom.continuous.isOpen_preimage _ (@isOpen_discrete _ ⊥ (discreteTopology_bot _) _)
  have hN' : IsOpen[S.str] {x : ULift.{u} Prop | ¬ x.down} := by
    have e : (⇑h ⁻¹' {x : ULift.{u} Prop | ¬ x.down}) = {x : ULift.{u} Prop | ¬ x.down} := by
      ext x
      rw [Set.mem_preimage, hid x]
      exact Iff.rfl
    rw [e] at hN
    exact hN
  obtain ⟨t, ht, hte⟩ := (isOpen_induced_iff (t := sierpinskiSpace) (f := ULift.down)).mp hN'
  have hF : False ∈ t := by
    have : (ULift.up False : ULift.{u} Prop) ∈ ULift.down ⁻¹' t := by
      rw [hte]; exact fun hf => hf
    exact this
  have htu : t = Set.univ := by
    have := ht.mem_nhds hF
    rw [nhds_false, Filter.mem_top] at this
    exact this
  have hT : (ULift.up True : ULift.{u} Prop) ∈ ULift.down ⁻¹' t := by
    rw [htu]; trivial
  rw [hte] at hT
  exact hT trivial

end OMA.Mo194609

open CategoryTheory OMA.Mo194609 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194609.main) := by
  intro h
  exact not_dense (h TopCat (Type _) (forget TopCat) Ind reflective)
