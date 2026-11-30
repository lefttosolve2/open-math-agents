import OMAStatements.S_arxiv_2508_21603

open scoped BigOperators
open LaurentPolynomial

namespace OMA.S_arxiv_2508_21603

private lemma T_pow_eq {K : Type} [Field K] (a : ℤ) (k : ℕ) :
    (T a : LaurentPolynomial K) ^ k = T (k * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← T_add]
    congr 1
    push_cast
    ring

private lemma add_T_pow {K : Type} [Field K] (n : ℕ) :
    ((T 1 + T (-1) : LaurentPolynomial K) ^ n) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • (T ((n : ℤ) - 2 * (k : ℤ)) : LaurentPolynomial K) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [T_pow_eq, T_pow_eq, ← T_add, nsmul_eq_mul, mul_comm]
  congr 2
  have hcast : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
  rw [hcast]
  ring

private lemma symmetricPower_expand {K : Type} [Field K] (n : ℕ) :
    ((T 1 + T (-1) : LaurentPolynomial K) ^ n) =
      symmetricPower n +
        ∑ k ∈ Finset.range (n / 2), n.choose (k + 1) • symmetricPower (n - 2 * (k + 1)) := by
  rw [add_T_pow]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · -- n = 2 * m
    cases m with
    | zero =>
      simp [symmetricPower]
    | succ m =>
      have hhalf : 2 * (m + 1) / 2 = m + 1 := by omega
      rw [hhalf]
      -- Split range (2*(m+1) + 1) = [0, m] ++ [m+1] ++ [m+2, 2m+2]
      have hsplit :
          ∑ k ∈ Finset.range (2 * (m + 1) + 1),
            (2 * (m + 1)).choose k • (T ((2 * (m + 1) : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) =
          (∑ k ∈ Finset.range (m + 1),
            (2 * (m + 1)).choose k •
              ((T ((2 * (m + 1) : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) +
               T (-((2 * (m + 1) : ℕ) - 2 * (k : ℤ))))) +
          (2 * (m + 1)).choose (m + 1) • (1 : LaurentPolynomial K) := by
        have h1 : Finset.range (2 * (m + 1) + 1) =
            Finset.range (m + 1) ∪ ({m + 1} ∪ Finset.Ico (m + 2) (2 * (m + 1) + 1)) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_union, Finset.sum_union]
        · rw [Finset.sum_singleton]
          have hmid : (T ((2 * (m + 1) : ℕ) - 2 * ((m + 1 : ℕ) : ℤ)) : LaurentPolynomial K) = 1 := by
            have hz : ((2 * (m + 1) : ℕ) : ℤ) - 2 * ((m + 1 : ℕ) : ℤ) = 0 := by push_cast; ring
            rw [hz, T_zero]
          rw [hmid]
          have hbij :
              ∑ k ∈ Finset.Ico (m + 2) (2 * (m + 1) + 1),
                (2 * (m + 1)).choose k • (T ((2 * (m + 1) : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) =
              ∑ k ∈ Finset.range (m + 1),
                (2 * (m + 1)).choose k • (T (-((2 * (m + 1) : ℕ) - 2 * (k : ℤ))) : LaurentPolynomial K) := by
            refine Finset.sum_nbij (fun k => 2 * (m + 1) - k) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
              omega
            · intro a ha b hb hab
              simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
              dsimp only at hab
              omega
            · intro j hj
              simp only [Finset.mem_coe, Finset.mem_range] at hj
              refine ⟨2 * (m + 1) - j, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_coe, Finset.mem_Ico]
              omega
            · intro k hk
              simp only [Finset.mem_Ico] at hk
              have hle : k ≤ 2 * (m + 1) := by omega
              rw [Nat.choose_symm hle]
              congr 2
              have hsub : ((2 * (m + 1) - k : ℕ) : ℤ) = ((2 * (m + 1) : ℕ) : ℤ) - (k : ℤ) :=
                Int.ofNat_sub hle
              rw [hsub]
              ring
          rw [hbij]
          simp only [smul_add, Finset.sum_add_distrib]
          abel
        · rw [Finset.disjoint_singleton_left]
          simp
        · rw [Finset.disjoint_left]
          intro x hx
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hx ⊢
          omega
      rw [hsplit]
      -- Split left sum at k = 0 and RHS sum at k = m
      rw [Finset.sum_range_succ' _ m, Finset.sum_range_succ _ m]
      have h0 : (2 * (m + 1)).choose 0 •
          ((T ((2 * (m + 1) : ℕ) - 2 * ((0 : ℕ) : ℤ)) : LaurentPolynomial K) +
           T (-((2 * (m + 1) : ℕ) - 2 * ((0 : ℕ) : ℤ)))) =
          symmetricPower (2 * (m + 1)) := by
        simp [symmetricPower]
      rw [h0]
      have hlast : (2 * (m + 1)).choose (m + 1) • (1 : LaurentPolynomial K) =
          (2 * (m + 1)).choose (m + 1) • symmetricPower (2 * (m + 1) - 2 * (m + 1)) := by
        simp [symmetricPower]
      rw [hlast]
      have hmidEq :
          ∑ k ∈ Finset.range m,
            (2 * (m + 1)).choose (k + 1) •
              ((T ((2 * (m + 1) : ℕ) - 2 * ((k + 1 : ℕ) : ℤ)) : LaurentPolynomial K) +
               T (-((2 * (m + 1) : ℕ) - 2 * ((k + 1 : ℕ) : ℤ)))) =
          ∑ k ∈ Finset.range m,
            (2 * (m + 1)).choose (k + 1) • symmetricPower (2 * (m + 1) - 2 * (k + 1)) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        rw [Finset.mem_range] at hk
        have hne : 2 * (m + 1) - 2 * (k + 1) ≠ 0 := by omega
        have hle : 2 * (k + 1) ≤ 2 * (m + 1) := by omega
        have hcast : ((2 * (m + 1) - 2 * (k + 1) : ℕ) : ℤ) =
            ((2 * (m + 1) : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
          rw [Int.ofNat_sub hle]
          push_cast
          ring
        simp [symmetricPower, hne, hcast]
      rw [hmidEq]
      abel
  · -- n = 2 * m + 1
    have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hsplit :
        ∑ k ∈ Finset.range (2 * m + 1 + 1),
          (2 * m + 1).choose k • (T ((2 * m + 1 : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) =
        ∑ k ∈ Finset.range (m + 1),
          (2 * m + 1).choose k •
            ((T ((2 * m + 1 : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) +
             T (-((2 * m + 1 : ℕ) - 2 * (k : ℤ)))) := by
      have h1 : Finset.range (2 * m + 1 + 1) =
          Finset.range (m + 1) ∪ Finset.Ico (m + 1) (2 * m + 1 + 1) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      rw [h1, Finset.sum_union]
      · have hbij :
            ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1 + 1),
              (2 * m + 1).choose k • (T ((2 * m + 1 : ℕ) - 2 * (k : ℤ)) : LaurentPolynomial K) =
            ∑ k ∈ Finset.range (m + 1),
              (2 * m + 1).choose k • (T (-((2 * m + 1 : ℕ) - 2 * (k : ℤ))) : LaurentPolynomial K) := by
          refine Finset.sum_nbij (fun k => 2 * m + 1 - k) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
            omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
            dsimp only at hab
            omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_range] at hj
            refine ⟨2 * m + 1 - j, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_coe, Finset.mem_Ico]
            omega
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            have hle : k ≤ 2 * m + 1 := by omega
            rw [Nat.choose_symm hle]
            congr 2
            have hsub : ((2 * m + 1 - k : ℕ) : ℤ) = ((2 * m + 1 : ℕ) : ℤ) - (k : ℤ) :=
              Int.ofNat_sub hle
            rw [hsub]
            ring
        rw [hbij]
        simp only [smul_add, Finset.sum_add_distrib]
      · rw [Finset.disjoint_left]
        intro x hx
        simp only [Finset.mem_range, Finset.mem_Ico] at hx ⊢
        omega
    rw [hsplit, Finset.sum_range_succ' _ m]
    have h0 : (2 * m + 1).choose 0 •
        ((T ((2 * m + 1 : ℕ) - 2 * ((0 : ℕ) : ℤ)) : LaurentPolynomial K) +
         T (-((2 * m + 1 : ℕ) - 2 * ((0 : ℕ) : ℤ)))) =
        symmetricPower (2 * m + 1) := by
      simp [symmetricPower]
    rw [h0, add_comm]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have hne : 2 * m + 1 - 2 * (k + 1) ≠ 0 := by omega
    have hle : 2 * (k + 1) ≤ 2 * m + 1 := by omega
    have hcast : ((2 * m + 1 - 2 * (k + 1) : ℕ) : ℤ) =
        ((2 * m + 1 : ℕ) : ℤ) - 2 * ((k + 1 : ℕ) : ℤ) := by
      rw [Int.ofNat_sub hle]
      push_cast
      ring
    simp [symmetricPower, hne, hcast]

end OMA.S_arxiv_2508_21603

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_21603.main := by
  intro K _ _ n
  simp only [OMA.S_arxiv_2508_21603.v, OMA.S_arxiv_2508_21603.q]
  rw [OMA.S_arxiv_2508_21603.symmetricPower_expand (K := K) n, add_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [smul_mul_assoc]
