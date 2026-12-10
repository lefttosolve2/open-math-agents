import OMAStatements.S_mo_325702
import Mathlib

-- Problem: mo-325702
-- Upstream: https://mathoverflow.net/questions/325702
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_325702

open OMA.S_mo_325702

theorem correspondence (F : KripkeFrame) :
    ValidOnFrame F lobAxiom ↔ (TransitiveFrame F ∧ ConverselyWellFounded F) := by
  classical
  change (∀ (V : ℕ → F.W → Prop) (w : F.W),
    (∀ u, F.R w u → ((∀ v, F.R u v → V 0 v) → V 0 u)) →
    ∀ u, F.R w u → V 0 u) ↔ _
  constructor
  · intro h
    constructor
    · intro x y z hxy hyz
      by_contra hxz
      let V : ℕ → F.W → Prop := fun _ t => F.R x t ∧ t ≠ y
      have hall : ∀ u, F.R x u → (∀ v, F.R u v → V 0 v) → V 0 u := by
        intro u hu hb
        refine ⟨hu, ?_⟩
        intro e
        subst u
        exact hxz (hb z hyz).1
      exact (h V x hall y hxy).2 rfl
    · let V : ℕ → F.W → Prop := fun _ t => Acc (fun u v => F.R v u) t
      constructor
      intro w
      constructor
      intro u hu
      exact h V w (fun v _ hv => Acc.intro v hv) u hu
  · rintro ⟨ht, hw⟩ V w h
    change WellFounded (fun u v => F.R v u) at hw
    have aux : ∀ u, F.R w u → V 0 u := by
      intro u
      induction u using hw.induction with
      | h u ih =>
        intro hwu
        apply h u hwu
        intro v huv
        exact ih v huv (ht w u v hwu huv)
    exact aux

theorem maximal (F : KripkeFrame) (hw : ConverselyWellFounded F) :
    ∀ S : Set F.W, S.Nonempty → ∃ m ∈ S, ∀ u, F.R m u → u ∉ S := by
  classical
  intro S hS
  obtain ⟨w, hwS⟩ := hS
  change WellFounded (fun u v => F.R v u) at hw
  have aux : ∀ x, x ∈ S → ∃ m ∈ S, ∀ u, F.R m u → u ∉ S := by
    intro x
    induction x using hw.induction with
    | h x ih =>
      intro hx
      by_cases hm : ∀ u, F.R x u → u ∉ S
      · exact ⟨x, hx, hm⟩
      · push Not at hm
        obtain ⟨u, hu, huS⟩ := hm
        exact ih u hu huS
  exact aux w hwS

theorem noChain (F : KripkeFrame) (hw : ConverselyWellFounded F) :
    ¬ ∃ f : ℕ → F.W, ∀ n, F.R (f n) (f (n + 1)) := by
  rintro ⟨f, hf⟩
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := maximal F hw (Set.range f) ⟨f 0, 0, rfl⟩
  exact hm (f (n + 1)) (hf n) ⟨n + 1, rfl⟩

theorem fixedPoint (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop))
    (hw : ConverselyWellFounded F) (hm : IsModalized F T) :
    ∃ P : F.W → Prop, (∀ w, T P w ↔ P w) ∧
      ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w := by
  classical
  change WellFounded (fun u v => F.R v u) at hw
  let step : (w : F.W) → (∀ u, F.R w u → Prop) → Prop :=
    fun w rec => T (fun u => if h : F.R w u then rec u h else False) w
  let P : F.W → Prop := hw.fix step
  have hp : ∀ w, T P w ↔ P w := by
    intro w
    have he : P w = step w (fun u _ => P u) := hw.fix_eq step w
    rw [he]
    apply hm
    intro u hu
    simp [hu]
  refine ⟨P, hp, ?_⟩
  intro Q hQ w
  induction w using hw.induction with
  | h w ih =>
    exact (hQ w).symm.trans ((hm Q P w ih).trans (hp w))

theorem negBoxModalized (F : KripkeFrame) : IsModalized F (negBoxOp F) := by
  intro P Q w h
  change (¬ ∀ u, F.R w u → P u) ↔ (¬ ∀ u, F.R w u → Q u)
  constructor
  · intro hp hq
    exact hp (fun u hu => (h u hu).mpr (hq u hu))
  · intro hq hp
    exact hq (fun u hu => (h u hu).mp (hp u hu))

end OMA.Aux_mo_325702

theorem OMA.solution : type_of% @OMA.S_mo_325702.main := by
  open OMA.S_mo_325702 OMA.Aux_mo_325702 in
  refine ⟨correspondence, ?_, fixedPoint, ?_⟩
  · intro F hw
    exact ⟨maximal F hw, noChain F hw⟩
  · intro F
    refine ⟨negBoxModalized F, ?_⟩
    intro hv
    obtain ⟨P, hp, hu⟩ := fixedPoint F (negBoxOp F) ((correspondence F).mp hv).2
      (negBoxModalized F)
    refine ⟨P, hp, hu, ?_⟩
    intro w hm hP
    exact (hp w).mpr hP (fun u h => False.elim (hm u h))
