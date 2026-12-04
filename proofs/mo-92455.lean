import OMAStatements.S_mo_92455

namespace OMA.P_mo_92455
open OMA.S_mo_92455 
open scoped ContinuousMap

theorem solution : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
    ∃ e : C(Set.Icc (0 : ℝ) 1, X × Y) ≃
        (C(Set.Icc (0 : ℝ) 1, X) × C(Set.Icc (0 : ℝ) 1, Y)),
      ∀ p t, ((e p).1 t, (e p).2 t) = p t := by
  intro X Y _ _
  refine ⟨{
    toFun := fun p => (ContinuousMap.fst.comp p, ContinuousMap.snd.comp p)
    invFun := fun pq => ContinuousMap.prodMk pq.1 pq.2
    left_inv := fun p => by ext t <;> rfl
    right_inv := fun pq => by ext t <;> rfl
  }, fun p t => rfl⟩

end OMA.P_mo_92455

theorem OMA.solution : type_of% @OMA.S_mo_92455.main := OMA.P_mo_92455.solution
