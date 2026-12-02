import OMAStatements.S_mse_482722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_482722.main := by
  intro f
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := (Finset.univ : Finset (Fin 100))) (t := (Finset.univ : Finset (ZMod 7)))
    (f := fun i => ((f i : ℤ) : ZMod 7)) (n := 14)
    (fun _ _ => Finset.mem_univ _) (by simp [Finset.card_univ, ZMod.card])
  refine ⟨Finset.univ.filter (fun i => ((f i : ℤ) : ZMod 7) = y), by omega, ?_⟩
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  have h := (ZMod.intCast_eq_intCast_iff_dvd_sub (f j) (f i) 7).mp (hj.2.trans hi.2.symm)
  exact_mod_cast h
