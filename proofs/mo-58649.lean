import OMAStatements.S_mo_58649
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  intro L M _ A B C hB hC
  letI inst : L.Structure (M × Prop) :=
    { funMap := fun {n} F x =>
        (FirstOrder.Language.Structure.funMap F (fun i => (x i).1),
          (FirstOrder.Language.Structure.funMap F (fun i => (x i).1) ∉ A) ∧ ∃ i, (x i).2)
      RelMap := fun {n} R x => FirstOrder.Language.Structure.RelMap R (fun i => (x i).1) }
  let f : L.Embedding B (M × Prop) :=
    { toFun := fun b => ((b : M), False)
      inj' := by
        intro b1 b2 h
        exact Subtype.ext (congrArg Prod.fst h)
      map_fun' := by
        intro n F x
        refine Prod.ext rfl ?_
        apply propext
        constructor
        · intro h
          exact False.elim h
        · rintro ⟨_, i, hi⟩
          exact hi
      map_rel' := by
        intro n R x
        exact Iff.rfl }
  let g : L.Embedding C (M × Prop) :=
    { toFun := fun c => ((c : M), (c : M) ∉ A)
      inj' := by
        intro c1 c2 h
        exact Subtype.ext (congrArg Prod.fst h)
      map_fun' := by
        intro n F x
        refine Prod.ext rfl ?_
        apply propext
        constructor
        · intro h
          refine ⟨h, ?_⟩
          by_contra hne
          have hall : ∀ i, ((x i : C) : M) ∈ A := by
            intro i
            by_contra hi
            exact hne ⟨i, hi⟩
          exact h (A.fun_mem F _ hall)
        · rintro ⟨h, _⟩
          exact h
      map_rel' := by
        intro n R x
        exact Iff.rfl }
  have hagree : ∀ x : A, f (A.inclusion hB x) = g (A.inclusion hC x) := by
    intro a
    exact Prod.ext rfl (propext ⟨False.elim, fun h => h a.2⟩)
  refine ⟨M × Prop, inst, f, g, hagree, ?_⟩
  ext p
  constructor
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    have hbc : f b = g c := hb.trans hc.symm
    have h1 : (b : M) = (c : M) := congrArg Prod.fst hbc
    have h2 : False = ((c : M) ∉ A) := congrArg Prod.snd hbc
    have hcA : (c : M) ∈ A := by
      by_contra h
      exact h2.mpr h
    have hbA : (b : M) ∈ A := by
      rw [h1]
      exact hcA
    refine ⟨⟨(b : M), hbA⟩, ?_⟩
    rw [← hb]
    rfl
  · rintro ⟨a, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨A.inclusion hC a, (hagree a).symm⟩⟩
