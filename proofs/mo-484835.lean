import OMAStatements.S_mo_484835
import Mathlib

/-!
The range of any section of the quotient map is a transversal. If some nonempty open set
contains no full class, choosing in each class a point outside it gives a transversal missing
that open set; conversely a class inside an open set meets every transversal there.
On Bool with the opens ∅, {true}, univ and the full relation, {true} is a dense transversal
and {false} is a transversal that is not dense.
-/

theorem OMA.solution : type_of% @OMA.S_mo_484835.main := by
  constructor
  · intro X _ r
    have tr : ∀ c : Quotient r → X, (∀ q, Quotient.mk r (c q) = q) →
        OMA.S_mo_484835.IsTransversal r (Set.range c) := by
      intro c hc x
      refine ⟨c (Quotient.mk r x), ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
      · exact Quotient.exact (hc (Quotient.mk r x)).symm
      · rintro y ⟨⟨q, rfl⟩, hy⟩
        have : Quotient.mk r x = q := (Quotient.sound (s := r) hy).trans (hc q)
        rw [this]
    constructor
    · constructor
      · intro hSD U hU hne
        by_contra hcon
        have hcon' : ∀ x : X, ∃ y, r.r x y ∧ y ∉ U := by
          intro x
          by_contra hx
          exact hcon ⟨x, fun y hy => Classical.byContradiction fun hyU => hx ⟨y, hy, hyU⟩⟩
        let c : Quotient r → X := fun q => Classical.choose (hcon' q.out)
        have hc : ∀ q, Quotient.mk r (c q) = q := fun q =>
          (Quotient.sound (s := r)
            (r.iseqv.symm (Classical.choose_spec (hcon' q.out)).1)).trans (Quotient.out_eq q)
        have hd := hSD _ (tr c hc)
        rw [dense_iff_inter_open] at hd
        obtain ⟨_, hzU, q, rfl⟩ := hd U hU hne
        exact (Classical.choose_spec (hcon' q.out)).2 hzU
      · intro hcl T hT
        rw [dense_iff_inter_open]
        intro U hU hne
        obtain ⟨x, hx⟩ := hcl U hU hne
        obtain ⟨y, ⟨hyT, hxy⟩, -⟩ := hT x
        exact ⟨y, hx hxy, hyT⟩
    · intro hSD
      unfold OMA.S_mo_484835.WeaklyDense
      exact ⟨_, tr _ Quotient.out_eq, hSD _ (tr _ Quotient.out_eq)⟩
  · let τ : TopologicalSpace Bool := TopologicalSpace.generateFrom {{true}}
    have hopen : ∀ V : Set Bool, @IsOpen Bool τ V → V.Nonempty → true ∈ V := by
      intro V (hV : TopologicalSpace.GenerateOpen {{true}} V)
      induction hV with
      | basic s hs =>
        rw [Set.mem_singleton_iff.mp hs]
        exact fun _ => Set.mem_singleton true
      | univ => exact fun _ => Set.mem_univ true
      | inter _ _ _ _ ihs iht =>
        rintro ⟨z, hzs, hzt⟩
        exact ⟨ihs ⟨z, hzs⟩, iht ⟨z, hzt⟩⟩
      | sUnion _ _ ih =>
        rintro ⟨z, W, hW, hzW⟩
        exact ⟨W, hW, ih W hW ⟨z, hzW⟩⟩
    have hsing : ∀ b : Bool, OMA.S_mo_484835.IsTransversal (⊤ : Setoid Bool) {b} :=
      fun b _ => ⟨b, ⟨Set.mem_singleton b, trivial⟩, fun _ hy => hy.1⟩
    refine ⟨τ, ?_, fun h => ?_⟩
    · unfold OMA.S_mo_484835.WeaklyDense
      refine ⟨{true}, hsing true, ?_⟩
      rw [@dense_iff_inter_open Bool τ]
      intro U hU hne
      exact ⟨true, hopen U hU hne, Set.mem_singleton true⟩
    · have hd := h {false} (hsing false)
      rw [@dense_iff_inter_open Bool τ] at hd
      obtain ⟨z, hz1, hz2⟩ := hd {true}
        (TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _))
        ⟨true, Set.mem_singleton true⟩
      rw [Set.mem_singleton_iff] at hz1 hz2
      exact absurd (hz1.symm.trans hz2) (by decide)
