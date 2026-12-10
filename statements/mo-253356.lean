import Mathlib

/-!
# Traces in a subring do not force conjugacy into SL(2,R) (counterexample for Z, Q, every subring of R)
Source: https://mathoverflow.net/questions/253356
The asker asks for which subrings R of the complex numbers the following holds: whenever A, B in SL(2,C)
have tr A, tr B, tr AB in R, the pair (A, B) is simultaneously conjugate (in GL(2,C)) to a pair in SL(2,R).
The claim below shows that it fails for the cases the asker singles out (R = Z and R = Q) and in fact for
every subring R contained in the real numbers: there are A, B in SL(2,C) with all three traces equal to 0
(so in Z) such that no simultaneous conjugate of the pair has all entries in R.
The pair is the quaternion units i, j (the quaternion algebra (-1,-1) is a division algebra over R).
-/

namespace OMA.S_mo_253356

theorem main : ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
    A.det = 1 ∧ B.det = 1 ∧
    (∃ n : ℤ, A.trace = (n : ℂ)) ∧ (∃ n : ℤ, B.trace = (n : ℂ)) ∧
    (∃ n : ℤ, (A * B).trace = (n : ℂ)) ∧
    ∀ R : Subring ℂ, (∀ z ∈ R, z.im = 0) →
      ¬ ∃ g : GL (Fin 2) ℂ,
        (∀ i j, ((g : Matrix (Fin 2) (Fin 2) ℂ) * A * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) i j ∈ R) ∧
        (∀ i j, ((g : Matrix (Fin 2) (Fin 2) ℂ) * B * ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) i j ∈ R) := by
  sorry

end OMA.S_mo_253356
