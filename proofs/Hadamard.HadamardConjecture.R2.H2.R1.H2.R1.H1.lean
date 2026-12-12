import OMAReductions.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1

/- Remove the known constant term and divide by z. The remaining p−1
coefficients are rational, and the minimal polynomial has degree p−1. -/

open Finset Polynomial

theorem OMA.solution : OMA.R_Hadamard_HadamardConjecture_R2_H2_R1_H2_R1.H1 := by
  intro p inst hp z hz f he k hk
  have deg : (minpoly ℚ z).natDegree = p-1 := by
    rw [← hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hp.pos),
      natDegree_cyclotomic, Nat.totient_prime hp]
  have li := linearIndependent_pow (K := ℚ) z
  rw [deg] at li
  let g := fun i : Fin (p-1) => ((i.val+1 : ℕ) : ZMod p)
  have val (i : Fin (p-1)) : (g i).val = i.val+1 :=
    ZMod.val_natCast_of_lt (by omega)
  have onto (x : ZMod p) (hx : x ≠ 0) : ∃ i, g i = x := by
    have ht := x.val_lt
    have hn := mt (ZMod.val_eq_zero x).mp hx
    refine ⟨⟨x.val-1, by omega⟩, ZMod.val_injective p ?_⟩
    rw [val]
    exact Nat.sub_add_cancel (by omega)
  have sum0 : ∑ i : Fin (p-1), f (g i) • z^i.val = 0 := by
    apply mul_right_cancel₀ (hz.ne_zero hp.ne_zero)
    rw [zero_mul, sum_mul]
    rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p))] at he
    simp only [ZMod.val_zero, pow_zero, mul_one, add_eq_right] at he
    refine Eq.trans ?_ he
    refine sum_bij (fun i _ => g i) ?_ ?_ ?_ ?_
    · intro i _
      exact mem_erase.mpr ⟨fun h => by have := (ZMod.val_eq_zero _).mpr h; rw [val] at this; omega,
        mem_univ _⟩
    · intro i _ j _ hij
      have := congrArg ZMod.val hij
      rw [val, val] at this
      exact Fin.ext (by omega)
    · intro x hx
      obtain ⟨i, hi⟩ := onto x (mem_erase.mp hx).1
      exact ⟨i, mem_univ i, hi⟩
    · intro i _
      rw [val, pow_succ, Algebra.smul_def, mul_assoc]
      simp
  obtain ⟨i, rfl⟩ := onto k hk
  exact Fintype.linearIndependent_iff.mp li (fun j => f (g j)) sum0 i
