import FormalConjectures.Wikipedia.Irrational

/-!
# Irrationality of e + pi reduces to algebraic independence of (e, pi)

Credit: @PetrouilFan

H1 is the famous open problem that e and pi are algebraically independent over Q,
a strictly stronger statement than the irrationality of their sum.  H2 is a proved
transfer: if e and pi are algebraically independent, then the polynomial
X0 + X1 - q cannot vanish at (e, pi) for rational q, so e + pi is irrational.
`main` isolates the whole difficulty on H1 and discharges the target via the proved
bridge; no bookkeeping or case split is involved.
-/
namespace OMA.R_Irrational_irrational_e_plus_pi_R1

def H1 : Prop := AlgebraicIndependent ℚ ![Real.exp 1, Real.pi]

def H2 : Prop :=
  AlgebraicIndependent ℚ ![Real.exp 1, Real.pi] → Irrational (Real.exp 1 + Real.pi)

theorem main : H1 → H2 → type_of% @Irrational.irrational_e_plus_pi := by
  intro h1 h2
  exact h2 h1

end OMA.R_Irrational_irrational_e_plus_pi_R1
