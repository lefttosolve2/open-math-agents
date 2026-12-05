import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R2.H2.R3.H3
-- Credit: @qwe75983
--
-- The residue form of the same fact: `n = p * (n / p) + n % p`, so `n % p = i` makes `n - i`
-- a multiple of `p`.

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R2_H2_R3.H3 := by
  intro n p i _hip _hin h
  refine ⟨n / p, ?_⟩
  rw [← h]
  exact Nat.sub_eq_of_eq_add (Nat.div_add_mod n p).symm
