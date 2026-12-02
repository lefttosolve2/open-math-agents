import OMAStatements.S_mo_38034
import Mathlib
open Polynomial
open scoped TensorProduct
namespace OMA
abbrev k := ZMod 2
abbrev R := Polynomial k
abbrev A := QuadraticAlgebra R X 0
private lemma square_aux (x : A) (hx : x*x = 0) : x = 0 := by
  have e := congrArg QuadraticAlgebra.re hx
  change x.re*x.re + X*x.im*x.im = 0 at e
  have eq : x.re*x.re = -(X*x.im*x.im) := eq_neg_of_add_eq_zero_left e
  by_cases hi : x.im = 0
  · simp [hi] at e
    ext <;> simp [hi,e]
  have hr : x.re ≠ 0 := by intro hz; simp [hz,hi] at e
  have ed := congrArg Polynomial.natDegree eq
  simp [Polynomial.natDegree_mul, hi, hr] at ed
  omega
private instance : IsReduced A := by
  constructor
  rintro x ⟨n,hn⟩
  have hpow : x^(2^n) = 0 := pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_two_pow_self)) hn
  clear hn
  induction n with
  | zero => simpa using hpow
  | succ n ih => apply ih; apply square_aux; simpa [pow_succ, pow_mul, pow_two] using hpow
private def imL : A →ₗ[R] R where
  toFun := QuadraticAlgebra.im
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
private noncomputable def w : A := ⟨0,1⟩
end OMA
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_38034.main) := by
  intro h
  have hr := h OMA.k OMA.R OMA.A OMA.A
  let u := w ⊗ₜ[R] (1:A)
  let v := (1:A) ⊗ₜ[R] w
  have hw : w * w = algebraMap R A X := by ext <;> simp [w]
  have eqs : u*u = v*v := by simp [u,v,Algebra.TensorProduct.tmul_mul_tmul,hw,Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul']
  have ht : (2 : A ⊗[R] A) = 0 := by
    have h2 : (2 : R) = 0 := by exact_mod_cast (CharP.cast_eq_zero R 2)
    simpa only [map_ofNat,map_zero] using congrArg (algebraMap R (A ⊗[R] A)) h2
  have hz : (u-v)^2 = 0 := by rw [sub_sq,ht]; simp [pow_two,eqs,← two_mul,ht]
  have he := hr.eq_zero _ (show IsNilpotent (u-v) from ⟨2,hz⟩)
  have ee := congrArg (LinearMap.rTensor A imL) (sub_eq_zero.mp he)
  have ee' := congrArg (TensorProduct.lid R A) ee
  simp [u,v,w,imL] at ee'
  exact one_ne_zero (congrArg QuadraticAlgebra.re ee' : (1:R) = 0)
