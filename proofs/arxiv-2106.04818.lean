import OMAStatements.S_arxiv_2106_04818
import Mathlib

/-!
Write w = ζ ^ (2 ^ (n - 1)); since n ≥ 2 and ζ has order 2 ^ n, w = -1 and -1 ≠ 1, so 2 ≠ 0.
xy is the scalar matrix ζ • 1, hence central. x ^ k = diag(ζ ^ k, 1), so x ^ (2 ^ (n - 1)) =
diag(-1, 1), conjugate to z by (1 -1; 1 1). M = xz = (0 ζ; 1 0) satisfies M * M = ζ • 1, so
M ^ (2 ^ n) = -1 and M ^ (2 ^ (n + 1)) = 1, giving the order and (xz) ^ (2 ^ n + 1) = -xz;
finally diag(1, -1) conjugates M to -M.
-/

open OMA.S_arxiv_2106_04818 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  intro F _ _ n ζ hq hdvd hnot hord
  have hn : 2 ≤ n := by
    by_contra hlt
    have h4 : 4 ∣ Fintype.card F - 1 := by omega
    interval_cases n
    · norm_num at hnot
      omega
    · norm_num at hnot
      omega
  have hz : ζ ^ (2 ^ n) = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one ζ
  have he : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  have hw1 : ζ ^ (2 ^ (n - 1)) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hord, he] at hd
    have hpos : 0 < 2 ^ (n - 1) := by positivity
    have := Nat.le_of_dvd hpos hd
    omega
  have hw2 : (ζ ^ (2 ^ (n - 1))) ^ 2 = 1 := by
    rw [← pow_mul, ← he, hz]
  have hw : ζ ^ (2 ^ (n - 1)) = -1 := by
    have hm : (ζ ^ (2 ^ (n - 1)) - 1) * (ζ ^ (2 ^ (n - 1)) + 1) = 0 := by
      linear_combination hw2
    rcases mul_eq_zero.1 hm with h | h
    · exact absurd (sub_eq_zero.1 h) hw1
    · exact eq_neg_of_add_eq_zero_left h
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply hw1
    rw [hw]
    linear_combination (-1 : F) * h2
  obtain ⟨h, hh⟩ : ∃ h : F, h * 2 = 1 := ⟨2⁻¹, inv_mul_cancel₀ h2⟩
  have hM : xm ζ * zm = !![0, ζ; 1, 0] := by
    simp [xm, zm]
  have hM2 : !![0, ζ; 1, 0] * !![0, ζ; 1, 0] = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hMpow : ∀ k : ℕ, (!![0, ζ; 1, 0] : Matrix (Fin 2) (Fin 2) F) ^ (2 * k) =
      ζ ^ k • (1 : Matrix (Fin 2) (Fin 2) F) := by
    intro k
    rw [pow_mul, sq, hM2, smul_pow, one_pow]
  have hMn : (!![0, ζ; 1, 0] : Matrix (Fin 2) (Fin 2) F) ^ (2 ^ n) = -1 := by
    rw [he, mul_comm, hMpow, hw, neg_smul, one_smul]
  have hxpow : ∀ k : ℕ, xm ζ ^ k = !![ζ ^ k, 0; 0, 1] := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_fin_two]
    | succ k ih =>
      rw [pow_succ, ih, xm, Matrix.mul_fin_two]
      simp [pow_succ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hxy : xm ζ * ym ζ = ζ • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [xm, ym, Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    intro g
    rw [hxy, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  · have hA : !![1, -1; 1, 1] * !![h, h; -h, h] = (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hh
    have hB : !![h, h; -h, h] * !![1, -1; 1, 1] = (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination hh
    refine ⟨⟨_, _, hA, hB⟩, ?_⟩
    show !![1, -1; 1, 1] * zm * !![h, h; -h, h] = _
    rw [hxpow, hw, zm, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | ring1 | linear_combination hh | linear_combination -hh
  · rw [hM]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    apply orderOf_eq_prime_pow
    · rw [hMn]
      intro h1
      have h00 := congrFun (congrFun h1 0) 0
      rw [Matrix.neg_apply, Matrix.one_apply_eq] at h00
      exact h2 (by linear_combination -h00)
    · rw [pow_succ', hMpow, hz, one_smul]
  · rw [hM, pow_succ, hMn, neg_one_mul]
  · have hA : !![1, 0; 0, -1] * !![1, 0; 0, -1] = (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [Matrix.mul_fin_two, Matrix.one_fin_two]
      simp
    refine ⟨⟨_, _, hA, hA⟩, ?_⟩
    show !![1, 0; 0, -1] * (xm ζ * zm) * !![1, 0; 0, -1] = _
    rw [hM, Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
