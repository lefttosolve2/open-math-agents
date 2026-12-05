import OMAStatements.S_mo_163011
import Mathlib
open CategoryTheory OMA.S_mo_163011

theorem OMA.solution : type_of% @OMA.S_mo_163011.main := by
  classical
  intro G _ _ X a n C T fixed cycle
  let N := fun (i : ℕ) (v : C.X i) => ∑ g : G, ((T g).f i).hom v
  have inv (i : ℕ) (v : C.X i) : fixed i (N i v) := by
    intro h
    dsimp only [N]
    rw [map_sum]
    calc
      _ = ∑ g : G, ((T (h*g)).f i).hom v := by
        apply Finset.sum_congr rfl
        intro g _
        rw [map_mul, End.mul_def, HomologicalComplex.comp_f]
        rfl
      _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun g => ((T g).f i).hom v)
  have comm (i j : ℕ) (v : C.X i) (g : G) : (C.d i j).hom (((T g).f i).hom v) = ((T g).f j).hom ((C.d i j).hom v) :=
    ConcreteCategory.congr_hom ((T g).comm i j) v
  constructor
  · intro z _ hf ⟨w, hw⟩
    refine ⟨N _ w, inv _ _, ?_⟩
    dsimp only [N]
    rw [map_sum]
    calc
      _ = ∑ _g : G, z := by
        apply Finset.sum_congr rfl
        intro g _
        rw [comm, hw]
        exact hf g
      _ = _ := by simp
  · intro z hz hg
    choose w hw using hg
    refine ⟨N _ z, ?_, inv _ _, ∑ g, w g, ?_⟩
    · intro j
      dsimp only [N]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro g _
      rw [comm, hz j, map_zero]
    · rw [map_sum]
      simp_rw [hw]
      simp [N, Finset.sum_sub_distrib]
