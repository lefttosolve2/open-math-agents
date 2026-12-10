import OMAStatements.S_mo_165108

namespace D8Hesse
lemma pow_reduce (w : ℂ) (h : w^3=1) (n : ℕ) : w^n=w^(n%3) := by
  calc
    w^n=w^(n%3+3*(n/3)) := by rw [Nat.mod_add_div]
    _ = w^(n%3) := by rw [pow_add,pow_mul,h,one_pow,mul_one]

set_option maxRecDepth 4096 in
lemma product_identity (w x y z : ℂ) (h : w^2+w+1=0) :
    (x^3+y^3+z^3)^3-27*x^3*y^3*z^3=
    ∏ i : Fin 3,∏ j : Fin 3,(x+w^(i:ℕ)*y+w^(j:ℕ)*z) := by
  have h3 : w^3=1 := by linear_combination (w-1)*h
  have h2 : w^2= -w-1 := by linear_combination h
  simp only [Fin.prod_univ_three,Fin.val_zero,Fin.val_one,Fin.val_two,pow_zero,pow_one,one_mul]
  ring_nf
  simp only [pow_reduce w h3 3, pow_reduce w h3 4, pow_reduce w h3 5, pow_reduce w h3 6, pow_reduce w h3 7, pow_reduce w h3 8, pow_reduce w h3 9, pow_reduce w h3 10, pow_reduce w h3 11, pow_reduce w h3 12, pow_reduce w h3 13, pow_reduce w h3 14, pow_reduce w h3 15, pow_reduce w h3 16, pow_reduce w h3 17, pow_reduce w h3 18, pow_reduce w h3 19, pow_reduce w h3 20, pow_reduce w h3 21, pow_reduce w h3 22, pow_reduce w h3 23, pow_reduce w h3 24, pow_reduce w h3 25, pow_reduce w h3 26, pow_reduce w h3 27, pow_reduce w h3 28, pow_reduce w h3 29, pow_reduce w h3 30, pow_reduce w h3 31, pow_reduce w h3 32, pow_reduce w h3 33, pow_reduce w h3 34, pow_reduce w h3 35, pow_reduce w h3 36,Nat.reduceMod,pow_zero,pow_one]
  rw [h2]
  ring

lemma whole : ∀ x y z : ℂ,
    (x^3+y^3+z^3)^3-27*x^3*y^3*z^3=
    ∏ i : Fin 3,∏ j : Fin 3,
      (x+Complex.exp (2*Real.pi*Complex.I/3)^(i:ℕ)*y+
        Complex.exp (2*Real.pi*Complex.I/3)^(j:ℕ)*z) := by
  intro x y z
  let w := Complex.exp (2*Real.pi*Complex.I/3)
  have hp : IsPrimitiveRoot w 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have h3 : w^3=1 := hp.pow_eq_one
  have hn : w ≠ 1 := hp.ne_one (by decide)
  have hm : (w-1)*(w^2+w+1)=0 := by linear_combination h3
  have h2 : w^2+w+1=0 := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)
  exact product_identity w x y z h2
end D8Hesse
theorem OMA.solution : type_of% @OMA.S_mo_165108.main := D8Hesse.whole
