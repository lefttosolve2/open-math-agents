import OMAReductions.R_mo_191889_R1_H3_R1_H2_R5
open private OMA.R_mo_191889_R1_H3_R1.powerful_descent from OMAReductions.R_mo_191889_R1_H3_R1
namespace PowerfulEuclid.GaussianResidues

private theorem cancel_square {F : Type*} [Field F] {m x z : F} (nz : x≠0)
    (rel : m*x^2=z^2) : IsSquare m := by
  refine ⟨z/x,?_⟩
  field_simp [nz]
  linear_combination rel

private theorem coordinates_nonzero {b k x y p : ℕ} (prime : p.Prime) (divides : p∣b)
    (cop : x.Coprime y) (eq : x^4+y^4=b^3*k^2) :
    (x:ZMod p)≠0 ∧ (y:ZMod p)≠0 := by
  letI : Fact p.Prime := ⟨prime⟩
  have zb:=(ZMod.natCast_eq_zero_iff b p).mpr divides
  have sum:=congrArg (fun v : ℕ=>(v:ZMod p)) eq
  push_cast at sum
  rw [zb] at sum
  have no (a : (x:ZMod p)=0) (b : (y:ZMod p)=0) : False :=
    (Nat.not_coprime_of_dvd_of_dvd prime.one_lt ((ZMod.natCast_eq_zero_iff _ _).mp a) ((ZMod.natCast_eq_zero_iff _ _).mp b)) cop
  constructor
  · intro z
    exact no z (by simpa [z] using sum)
  · intro z
    exact no (by simpa [z] using sum) z

/-- Every prime of the squarefree part sees both coordinates of the same Gaussian cube root as squares. -/
theorem necessary {b k x y : ℕ} (odd : Odd b) (kp : 0<k) (cop : x.Coprime y)
    (eq : x^4+y^4=b^3*k^2) : ∃ m n : ℤ, m^2+n^2=(b:ℤ) ∧
      ∀ p : ℕ, p.Prime → p∣b → IsSquare (m:ZMod p) ∧ IsSquare (n:ZMod p) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,_⟩:=OMA.R_mo_191889_R1_H3_R1.powerful_descent odd kp cop eq
  have ex:=congrArg Zsqrtd.re fac
  have ey:=congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have real_part : m*(x:ℤ)^2-(2*m*(m*e-n*f))^2= -m*(b:ℤ)*(3*e^2*m-2*e*f*n+f^2*m) := by rw [←norm,xx];ring
  have imag_part : n*(y:ℤ)^2-(2*n*(m*e-n*f))^2= -n*(b:ℤ)*(e^2*n-2*e*f*m+3*f^2*n) := by rw [←norm,yy];ring
  refine ⟨m,n,norm,?_⟩
  intro p prime div
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨xn,yn⟩:=coordinates_nonzero prime div cop eq
  have zb:=(ZMod.natCast_eq_zero_iff b p).mpr div
  have a:=congrArg (fun t : ℤ=>(t:ZMod p)) real_part
  have c:=congrArg (fun t : ℤ=>(t:ZMod p)) imag_part
  push_cast at a c
  simp only [zb,mul_zero,zero_mul,sub_eq_zero] at a c
  exact ⟨cancel_square xn a,cancel_square yn c⟩
end PowerfulEuclid.GaussianResidues

theorem OMA.solution : OMA.R_mo_191889_R1_H3_R1_H2_R5.H2 := fun _ _ _ _ h k c eq=>PowerfulEuclid.GaussianResidues.necessary h k c eq
