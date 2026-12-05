import OMAStatements.S_mo_359178
import Mathlib
open OMA.S_mo_359178 Polynomial Matrix
private def U {R : Type} [CommRing R] (t : R) : Mat R := !![0,0,0;1,0,0;0,t,0]
private def V {R : Type} [CommRing R] (t : R) : Mat R := !![0,0,0;0,0,t;1,0,0]
private theorem good {R : Type} [CommRing R] (t : R) (ht : t*t=0) : punctual (U t) (V t) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> rfl
  · intro i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [U,V,Matrix.mul_apply, Fin.sum_univ_three,ht]
  · intro u v k
    fin_cases k <;> simp [U,V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;> linear_combination 2*u*v*ht
private theorem obstruct {R : Type} [CommRing R] (t : R) (ht : t^3 = 0) (C D P Q : Mat R) (h : punctual C D)
    (hp : ∀ i j, C i j = U t i j + t^2*P i j) (hq : ∀ i j, D i j = V t i j + t^2*Q i j) : 6*t^2 = 0 := by
  obtain ⟨hC,hD,hcomm,htr⟩ := h
  have hcross : Matrix.trace (C*D) + Matrix.trace (D*C) = 0 := by
    have h := htr 1 1 1
    have h₁ := htr 1 0 1
    have h₂ := htr 0 1 1
    change Matrix.trace ((1 • C + 1 • D)^2) = 0 at h
    change Matrix.trace ((1 • C + 0 • D)^2) = 0 at h₁
    change Matrix.trace ((0 • C + 1 • D)^2) = 0 at h₂
    simp [pow_two, add_mul, mul_add, Matrix.trace_add] at h h₁ h₂
    linear_combination h - h₁ - h₂
  have hcoeff := congrArg (fun M : Mat R => M 1 1) hcomm
  have hcol := congrArg (fun M : Mat R => M 0 0) hcomm
  simp [Matrix.mul_apply,Fin.sum_univ_three,hC,hD] at hcoeff hcol
  simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,hC,hD] at hcross
  simp [hp,hq,U,V] at hcoeff hcol hcross
  have ht4 : t^4 = 0 := by rw [pow_succ, ht, zero_mul]
  ring_nf at hcoeff hcol hcross
  simp [ht,ht4] at hcoeff hcol hcross
  linear_combination hcross - 4*hcoeff - 2*hcol
private theorem hlift (z : J 3) (p : ℂ[X]) (h : red z = q 2 p) : ∃ r : J 3, z = q 3 p + (q 3 X)^2 * r := by
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective z
  change q 3 f = z at hf
  subst z
  have h' : q 2 f = q 2 p := h
  have hm : f - p ∈ Ideal.span ({(X : ℂ[X])^2} : Set ℂ[X]) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q 2 (f-p) = 0
    rw [map_sub,h',sub_self]
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨q 3 g, ?_⟩
  rw [← map_pow, ← map_mul, ← map_add]
  congr 1
  linear_combination hg
private theorem qU (n : ℕ) (i j : Fin 3) : q n (U (X : ℂ[X]) i j) = U (q n X) i j := by
  fin_cases i <;> fin_cases j <;> simp [U]
private theorem qV (n : ℕ) (i j : Fin 3) : q n (V (X : ℂ[X]) i j) = V (q n X) i j := by
  fin_cases i <;> fin_cases j <;> simp [V]
theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  have nilp (n : ℕ) : (q n X)^n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  refine ⟨_,_,good (q 2 X) (by rw [←pow_two,nilp]),?_⟩
  rintro ⟨C,D,h,hCr,hDr⟩
  have hc (i j : Fin 3) := hlift (C i j) (U X i j) (by rw [qU]; exact congrArg (fun M : Mat (J 2) => M i j) hCr)
  have hd (i j : Fin 3) := hlift (D i j) (V X i j) (by rw [qV]; exact congrArg (fun M : Mat (J 2) => M i j) hDr)
  simp only [qU] at hc
  simp only [qV] at hd
  choose P hp using hc
  choose Q hq using hd
  have hz := obstruct (q 3 X) (nilp 3) C D P Q h hp hq
  have hm : 6 * (X : ℂ[X])^2 ∈ Ideal.span ({(X : ℂ[X])^3} : Set ℂ[X]) := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q 3 (6*X^2) = 0
    simpa only [map_mul,map_pow,map_ofNat] using hz
  obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hm
  have hh := congrArg (fun p : ℂ[X] => p.coeff 2) hg
  change (6*X^2 : ℂ[X]).coeff 2 = (X^3*g).coeff 2 at hh
  rw [mul_comm (X^3), coeff_mul_X_pow', coeff_mul_X_pow'] at hh
  norm_num at hh
