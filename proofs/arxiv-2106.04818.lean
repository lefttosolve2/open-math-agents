import OMAStatements.S_arxiv_2106_04818

open Matrix OMA.S_arxiv_2106_04818

namespace OMA.X_arxiv_2106_04818

private theorem xpow {F : Type*} [Field F] (ζ : F) (k : ℕ) :
    xm ζ ^ k = xm (ζ^k) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm,Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm,mul_apply,Fin.sum_univ_two]

private theorem conjugate_of_intertwines {F : Type*} [Field F]
    (P X Y : Matrix (Fin 2) (Fin 2) F) (hP : P.det ≠ 0) (h : P*X = Y*P) :
    ∃ g : Matrix.GeneralLinearGroup (Fin 2) F,
      (g : Matrix (Fin 2) (Fin 2) F) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = Y := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
  refine ⟨g,?_⟩
  change P*X*g.inv = Y
  rw [h,mul_assoc]
  change Y*(g.val*g.inv) = Y
  rw [g.val_inv,mul_one]

end OMA.X_arxiv_2106_04818

open OMA.X_arxiv_2106_04818

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hd hnd hord
  have hn : 1 ≤ n := by
    by_contra! h
    have hz : n=0 := by omega
    subst n
    apply hnd
    change 2 ∣ Fintype.card F - 1
    omega
  let δ := ζ ^ (2^(n-1))
  have hexp : 2^(n-1)*2 = 2^n := by
    rw [← pow_succ,show n-1+1=n by omega]
  have hδsq : δ^2 = 1 := by
    change (ζ^(2^(n-1)))^2 = 1
    rw [← pow_mul,hexp,← hord,pow_orderOf_eq_one]
  have hδne : δ ≠ 1 := by
    intro hz
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < (2:ℕ)) _) (orderOf_dvd_iff_pow_eq_one.mpr hz)
    rw [hord] at hle
    exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (by omega))) hle
  have hδ : δ = -1 := by
    have hh : (δ-1)*(δ+1) = 0 := by linear_combination hδsq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hδne))
  have hodd : (-1 : F) ≠ 1 := hδ ▸ hδne
  let X := xm ζ * zm
  have hxy : xm ζ * ym ζ = Matrix.scalar (Fin 2) ζ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm,ym,Matrix.scalar,Matrix.diagonal,mul_apply,Fin.sum_univ_two]
  have hX : X = !![0,ζ;1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,xm,zm,mul_apply,Fin.sum_univ_two]
  have hXsq : X^2 = Matrix.scalar (Fin 2) ζ := by
    rw [hX,pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.scalar,Matrix.diagonal,mul_apply,Fin.sum_univ_two]
  have hXhalf : X ^ (2^n) = -(1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [← hexp,mul_comm (2^(n-1)) 2,pow_mul,hXsq,← map_pow]
    change Matrix.scalar (Fin 2) δ = _
    rw [hδ,map_neg,map_one]
  have hnegone : (-(1 : Matrix (Fin 2) (Fin 2) F)) ≠ 1 := by
    intro h
    apply hodd
    simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
  have hXfull : X ^ (2^(n+1)) = 1 := by
    rw [show (2:ℕ)^(n+1)=2^n*2 by rw [pow_succ],pow_mul,hXhalf]
    simp [pow_two]
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro g
    rw [hxy]
    exact Matrix.scalar_commute ζ (fun _ => mul_comm _ _) g
  · rw [xpow,show ζ^(2^(n-1)) = δ from rfl,hδ]
    let P : Matrix (Fin 2) (Fin 2) F := !![1,-1;1,1]
    apply conjugate_of_intertwines P
    · simpa [P,det_fin_two_of] using (sub_ne_zero.mpr hodd.symm : (1:F)-(-1) ≠ 0)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P,xm,zm,mul_apply,Fin.sum_univ_two]
  · exact orderOf_eq_prime_pow (hXhalf ▸ hnegone) hXfull
  · change X^(2^n+1) = -X
    rw [pow_succ,hXhalf,neg_mul,one_mul]
  · change ∃ g : Matrix.GeneralLinearGroup (Fin 2) F, g.val*X*g.inv = -X
    let P : Matrix (Fin 2) (Fin 2) F := xm (-1)
    apply conjugate_of_intertwines P
    · simp [P,xm,det_fin_two_of]
    · rw [hX]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P,xm,mul_apply,Fin.sum_univ_two]
