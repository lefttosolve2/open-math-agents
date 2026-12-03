import OMAStatements.S_oeis_a301697
import Mathlib

open OMA.S_oeis_a301697 PowerSeries

lemma r6 (k : ℕ) : (A010892 (k+2) : ℚ)=A010892 (k+1)-A010892 k := by
  unfold A010892
  have h := Nat.mod_lt k (show 0<6 by decide)
  rw [show (k+1)%6=(k%6+1)%6 by omega,show (k+2)%6=(k%6+2)%6 by omega]
  generalize k%6=r at h; interval_cases r <;> norm_num

lemma r3 (k : ℕ) : (A049347 (k+2) : ℚ)=-A049347 (k+1)-A049347 k := by
  unfold A049347
  have h := Nat.mod_lt k (show 0<3 by decide)
  rw [show (k+1)%3=(k%3+1)%3 by omega,show (k+2)%3=(k%3+2)%3 by omega]
  generalize k%3=r at h; interval_cases r <;> norm_num

def f30 (n : ℕ) : ℚ :=
  if n=0 then 1 else (32*(n:ℚ)-3*(A010892 (n-1):ℚ)+(A049347 (n-1):ℚ))/6

lemma fl (n : ℕ) (h : 1≤n) :
    f30 n=(32*(n:ℚ)-3*(A010892 (n-1):ℚ)+(A049347 (n-1):ℚ))/6 := by
  unfold f30; rw [if_neg (by omega)]

lemma mk30 :
    mk f30*(X^6-2*X^5+2*X^4-2*X^3+2*X^2-2*X+1 : ℚ⟦X⟧)=
      (X^6+3*X^5+2*X^4+4*X^3+2*X^2+3*X+1 : ℚ⟦X⟧) := by
  have e2 : (2:ℚ⟦X⟧)=C 2 := (map_ofNat C 2).symm
  have e3 : (3:ℚ⟦X⟧)=C 3 := (map_ofNat C 3).symm
  have e4 : (4:ℚ⟦X⟧)=C 4 := (map_ofNat C 4).symm
  have e : mk f30*(X^6-2*X^5+2*X^4-2*X^3+2*X^2-2*X+1 : ℚ⟦X⟧)=
      mk f30*X^6-C 2*(mk f30*X^5)+C 2*(mk f30*X^4)-C 2*(mk f30*X^3)+C 2*(mk f30*X^2)-C 2*(mk f30*X^1)+mk f30 := by
    rw [←e2]; ring
  have eN : (X^6+3*X^5+2*X^4+4*X^3+2*X^2+3*X+1 : ℚ⟦X⟧)=
      X^6+C 3*X^5+C 2*X^4+C 4*X^3+C 2*X^2+C 3*X^1+1 := by
    rw [←e2,←e3,←e4]; ring
  rw [e,eN]; ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_mk,coeff_mul_X_pow',coeff_one,coeff_X_pow,coeff_C]
  rcases Nat.lt_or_ge n 13 with hn | hn
  · interval_cases n <;> simp [f30,A010892,A049347] <;> norm_num
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+13 := ⟨n-13,by omega⟩
    have h : ∀ k, k ≤ 6 → k ≤ m + 13 := fun k hk ↦ by omega
    simp only [h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide),h 5 (by decide),h 6 (by decide),
      show ¬m+13=0 by omega,show ¬m+13=6 by omega,show ¬m+13-1=0 by omega,show ¬m+13-2=0 by omega,
      show ¬m+13-3=0 by omega,show ¬m+13-4=0 by omega,show ¬m+13-5=0 by omega,if_true,if_false]
    simp only [show m+13-1=m+12 by omega,show m+13-2=m+11 by omega,show m+13-3=m+10 by omega,
      show m+13-4=m+9 by omega,show m+13-5=m+8 by omega,show m+13-6=m+7 by omega]
    rw [fl _ (by omega),fl _ (by omega),fl _ (by omega),fl _ (by omega),fl _ (by omega),fl _ (by omega),fl _ (by omega)]
    simp only [show m+13-1=m+12 by omega,show m+12-1=m+11 by omega,show m+11-1=m+10 by omega,
      show m+10-1=m+9 by omega,show m+9-1=m+8 by omega,show m+8-1=m+7 by omega,show m+7-1=m+6 by omega]
    push_cast
    linear_combination (-1/2:ℚ)*(r6 (m+10)-r6 (m+9)-r6 (m+7)+r6 (m+6))
      +(1/6:ℚ)*(r3 (m+10)-3*r3 (m+9)+4*r3 (m+8)-3*r3 (m+7)+r3 (m+6))

theorem OMA.solution : type_of% @OMA.S_oeis_a301697.main := by
  intro n hn
  have hD : constantCoeff (X^6-2*X^5+2*X^4-2*X^3+2*X^2-2*X+1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (X^6+3*X^5+2*X^4+4*X^3+2*X^2+3*X+1 : ℚ⟦X⟧)*
      (X^6-2*X^5+2*X^4-2*X^3+2*X^2-2*X+1)⁻¹=mk f30 := by
    rw [←mk30,mul_assoc,PowerSeries.mul_inv_cancel _ hD,mul_one]
  unfold a; rw [key,coeff_mk,fl n hn]; ring
