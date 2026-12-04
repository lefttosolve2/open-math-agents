import OMAStatements.S_arxiv_2106_04818

/-!
Source: Damiano Rossi and Benjamin Sambale, Restrictions of characters in
p-solvable groups, arXiv:2106.04818v2, proof of Proposition11, Case2.
Journal of Algebra587(2021)130–141, DOI10.1016/j.jalgebra.2021.07.034
(refereed journal).
Uses: #137975 — canonical statement by @ignaciobernardo.

All proof code is newly written. The two explicit conjugators have
explicit two-sided inverses. Diagonal power identities and A^2=zeta I
give the prime-power order and sign identities. This proves every one
of the five exact matrix claims, not any character-theoretic conjecture
or Sylow/wreath-product classification in the paper.
-/

namespace OMA.GL2210604818
open OMA.S_arxiv_2106_04818

variable {F : Type*} [Field F]

def diag (a b : F) : Matrix (Fin 2) (Fin 2) F := !![a,0;0,b]

lemma diag_mul (a b c d : F) : diag a b*diag c d=diag (a*c) (b*d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two]

lemma diag_one : diag (1 : F) 1=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

lemma diag_pow (a b : F) (m : ℕ) : (diag a b)^m=diag (a^m) (b^m) := by
  induction m with
  | zero => simpa using (diag_one (F := F)).symm
  | succ m ih => rw [pow_succ, ih, diag_mul, pow_succ, pow_succ]

lemma A_square (a : F) : (xm a*zm)^2=diag a a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [xm, zm, diag, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma A_even (a : F) (m : ℕ) : (xm a*zm)^(2*m)=diag (a^m) (a^m) := by
  rw [pow_mul, A_square, diag_pow]

lemma half_power (n : ℕ) (hn : 1 ≤ n) (a : F) (ha : orderOf a=2^n) :
    a^(2^(n-1)) = -1 := by
  have hstep : 2^(n-1)*2=2^n := by
    rw [← pow_succ]
    congr 1
    omega
  have hall : a^(2^n)=1 := by simpa only [ha] using pow_orderOf_eq_one a
  have hs : (a^(2^(n-1)))^2=1 := by rw [← pow_mul, hstep, hall]
  have hne : a^(2^(n-1)) ≠ 1 := by
    intro hh
    have hd : 2^n ∣ 2^(n-1) := by rw [← ha]; exact orderOf_dvd_iff_pow_eq_one.mpr hh
    have hle : 2^n ≤ 2^(n-1) := Nat.le_of_dvd (by positivity) hd
    have hlt : 2^(n-1) < (2 : ℕ)^n := pow_lt_pow_right₀ (by decide) (by omega)
    omega
  exact (sq_eq_one_iff.mp hs).resolve_left hne

lemma cast_two_nonzero [Fintype F] (hq : Fintype.card F % 4=1) : (2 : F) ≠ 0 := by
  intro hz
  letI : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hz
  obtain ⟨r,_,hr⟩ := FiniteField.card F 2
  have hd : 2 ∣ Fintype.card F := by
    rw [hr]
    exact dvd_pow_self 2 (n := (r : ℕ)) (Nat.ne_of_gt r.prop)
  have := Nat.mod_eq_zero_of_dvd hd
  omega

def Munit (h2 : (2 : F) ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) F where
  val := !![1,-1;1,1]
  inv := !![1/2,1/2; -1/2,1/2]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring

def Dunit : Matrix.GeneralLinearGroup (Fin 2) F where
  val := diag (-1) 1
  inv := diag (-1) 1
  val_inv := by rw [diag_mul]; simpa using (diag_one (F := F))
  inv_val := by rw [diag_mul]; simpa using (diag_one (F := F))

lemma M_conjugates (h2 : (2 : F) ≠ 0) :
    (↑(Munit h2) : Matrix (Fin 2) (Fin 2) F)*zm*
      (↑((Munit h2)⁻¹) : Matrix (Fin 2) (Fin 2) F)=diag (-1 : F) 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Munit, zm, diag, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h2] <;> ring

lemma D_conjugates (a : F) :
    (↑(Dunit (F := F)) : Matrix (Fin 2) (Fin 2) F)*(xm a*zm)*
      (↑((Dunit (F := F))⁻¹) : Matrix (Fin 2) (Fin 2) F) = -(xm a*zm) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dunit, xm, zm, diag, Matrix.mul_apply, Fin.sum_univ_two]

theorem full_target :
    ∀ (F : Type) [Field F] [Fintype F] (n : ℕ) (ζ : F),
      Fintype.card F % 4=1 → 2^n ∣ Fintype.card F-1 → ¬ 2^(n+1) ∣ Fintype.card F-1 →
      orderOf ζ=2^n →
      (∀ g : Matrix (Fin 2) (Fin 2) F, xm ζ*ym ζ*g=g*(xm ζ*ym ζ)) ∧
      (∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F)*zm*((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F)=xm ζ^(2^(n-1))) ∧
      orderOf (xm ζ*zm)=2^(n+1) ∧
      (xm ζ*zm)^(2^n+1)=-(xm ζ*zm) ∧
      (∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
        (g : Matrix (Fin 2) (Fin 2) F)*(xm ζ*zm)*((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) :
          Matrix (Fin 2) (Fin 2) F)=-(xm ζ*zm)) := by
  intro F _ _ n ζ hq _ hnot ho
  classical
  have h4 : 4 ∣ Fintype.card F-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hn : 2 ≤ n := by
    by_contra! hn
    interval_cases n
    · have h2d : 2 ∣ Fintype.card F-1 := dvd_trans (by decide : 2 ∣ 4) h4
      exact hnot h2d
    · exact hnot h4
  have h2 : (2 : F) ≠ 0 := cast_two_nonzero hq
  have hh : ζ^(2^(n-1)) = -1 := half_power n (by omega) ζ ho
  have hstep : 2*2^(n-1)=2^n := by
    rw [mul_comm, ← pow_succ]
    congr 1
    omega
  have hA : (xm ζ*zm)^(2^n) = -1 := by
    rw [← hstep, A_even, hh]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  have hAfull : (xm ζ*zm)^(2^(n+1))=1 := by
    rw [pow_succ, pow_mul, hA]
    simp
  have hAne : (xm ζ*zm)^(2^n) ≠ 1 := by
    rw [hA]
    intro hh
    have hh0 := congrFun (congrFun hh 0) 0
    change (-1 : F)=1 at hh0
    apply h2
    linear_combination -hh0
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_,?_,orderOf_eq_prime_pow hAne hAfull,?_,Dunit,D_conjugates ζ⟩
  · intro g
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xm, ym, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · refine ⟨Munit h2,?_⟩
    change _ = (diag ζ 1)^(2^(n-1))
    rw [diag_pow, hh, one_pow]
    exact M_conjugates h2
  · rw [pow_succ, hA, neg_one_mul]

end OMA.GL2210604818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main :=
  OMA.GL2210604818.full_target
