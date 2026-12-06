import OMAStatements.S_mo_368757

open scoped BigOperators
open OMA.S_mo_368757

namespace OMA.KummerTheta

private theorem residueBox (a : Coordinates) (N : ℕ) (c : Point → ZMod 2) :
    Fintype.piFinset (fun i => (interval a N i).filter (fun (t : ℤ) => (t : ZMod 2) = c i)) =
      (box a N).filter (fun x => residue x = c) := by
  classical
  ext x
  simp only [Fintype.mem_piFinset, Finset.mem_filter, box, residue, funext_iff, forall_and]

private theorem factor (a : Coordinates) (w : Point → ℂ) (N : ℕ) :
    thetaWindow a w N = factorizedWindow a w N := by
  classical
  unfold factorizedWindow thetaWindow
  simp only [Finset.prod_univ_sum, residueBox]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : residue x ∈ code
  · rw [if_pos (show IsLattice x from hx)]
    symm
    rw [Finset.sum_eq_single_of_mem (residue x) hx]
    · exact if_pos rfl
    · intro c _ h
      exact if_neg (Ne.symm h)
  · rw [if_neg (show ¬ IsLattice x from hx)]
    symm
    apply Finset.sum_eq_zero
    intro c hc
    exact if_neg (fun h : residue x = c => hx (h.symm ▸ hc))

private theorem energyBound (a x : Coordinates) (N : ℕ) (h : energy a x ≤ N) :
    x ∈ box a N := by
  classical
  apply Fintype.mem_piFinset.mpr
  intro i
  have hterm : (2*x i+a i).natAbs ^ 2 ≤ energy a x :=
    Finset.single_le_sum (f := fun j => (2*x j+a j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have habs : (2*x i+a i).natAbs ≤ N := by
    have hsq := hterm.trans h
    have habs_le_sq (m : ℕ) : m ≤ m ^ 2 := by
      cases m with
      | zero => simp
      | succ k =>
        rw [pow_two]
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    exact (habs_le_sq _).trans hsq
  rw [interval, Finset.mem_Icc, bound]
  omega

end OMA.KummerTheta

theorem OMA.solution : type_of% @OMA.S_mo_368757.main := by
  intro a _ w N
  exact ⟨OMA.KummerTheta.factor a w N, fun x => OMA.KummerTheta.energyBound a x N⟩
