import OMAReductions.R_oeis_a059044_R1
import Mathlib.Data.Nat.ChineseRemainder

open Finset

theorem OMA.solution : OMA.R_oeis_a059044_R1.H2 := by
  intro L hL
  classical
  let F := L.factorial
  let B := (L - 1) * F
  let nthPrime := Nat.nth Nat.Prime
  have strict : StrictMono nthPrime := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have nthLower (k : ℕ) : k ≤ nthPrime k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact lt_of_le_of_lt ih (strict (Nat.lt_succ_self k))
  let p (j : ℕ) := nthPrime (B + L + j + 1)
  have hp (j : ℕ) : (p j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have pLarge (j : ℕ) : B < p j ∧ L < p j := by
    have bound := nthLower (B + L + j + 1)
    dsimp [p]
    omega
  have pInj : Function.Injective p := by
    intro i j h
    have heq := strict.injective h
    omega
  -- Index zero reserves the factorial modulus. The other indices encode offsets.
  let S := (range (B + 2)).filter (fun j => j = 0 ∨ ¬ F ∣ j - 1)
  let modulus (j : ℕ) := if j = 0 then F else p j
  let residue (j : ℕ) := if j = 0 then 1 else p j - (j - 1)
  have hS0 : 0 ∈ S := by simp [S]
  have hpos (j : ℕ) : 0 < modulus j := by
    by_cases hj : j = 0
    · simp [modulus, hj, F, Nat.factorial_pos]
    · simpa [modulus, hj] using (hp j).pos
  have againstFactorial (j : ℕ) : (p j).Coprime F :=
    (hp j).coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt (pLarge j).2) ((hp j).dvd_factorial.mp h))
  have pairwise : Set.Pairwise (↑S : Set ℕ) (Function.onFun Nat.Coprime modulus) := by
    intro i _ j _ hij
    change (modulus i).Coprime (modulus j)
    by_cases hi : i = 0
    · subst i
      simpa [modulus, Ne.symm hij] using (againstFactorial j).symm
    · by_cases hj : j = 0
      · simpa [modulus, hi, hj] using againstFactorial i
      · simpa [modulus, hi, hj] using
          (hp i).coprime_iff_not_dvd.mpr
            (fun h => hij (pInj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h)))
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset residue modulus S (fun j _ => (hpos j).ne') pairwise
  let M := ∏ j ∈ S, modulus j
  have hF : F ∣ M := by
    simpa [modulus] using (dvd_prod_of_mem modulus hS0)
  have haF : a ≡ 1 [MOD F] := by
    simpa [modulus, residue] using (ha 0 hS0)
  have hcover (j : ℕ) (hj : j ∈ S) (h0 : j ≠ 0) : p j ∣ a + (j - 1) := by
    have hj' : j < B + 2 := mem_range.mp (mem_filter.mp hj).1
    have hle : j - 1 ≤ p j := by have := (pLarge j).1; omega
    have hm : a ≡ p j - (j - 1) [MOD p j] := by
      simpa [modulus, residue, h0] using (ha j hj)
    apply Nat.modEq_zero_iff_dvd.mp
    simpa [Nat.sub_add_cancel hle, Nat.ModEq] using hm.add_right (j - 1)
  refine ⟨a, M, prod_pos (fun j _ => hpos j), ?_, ?_, ?_⟩
  · intro q hq hqL
    exact (hq.dvd_factorial.mpr hqL).trans hF
  · intro q hq hqM i hi hqTerm
    obtain ⟨j, hj, hqj⟩ := (hq.prime.dvd_finsetProd_iff modulus).mp hqM
    by_cases h0 : j = 0
    · have hqF : q ∣ F := by simpa [modulus, h0] using hqj
      have hqProd : q ∣ i * F := dvd_mul_of_dvd_right hqF i
      have hf : a + i * F ≡ 1 + 0 [MOD q] :=
        (haF.of_dvd hqF).add (Nat.modEq_zero_iff_dvd.mpr hqProd)
      have one : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp
        (by simpa using hf.symm.trans (Nat.modEq_zero_iff_dvd.mpr hqTerm))
      exact hq.ne_one (Nat.dvd_one.mp one)
    · have heq : q = p j := (Nat.prime_dvd_prime_iff_eq hq (hp j)).mp
        (by simpa [modulus, h0] using hqj)
      subst q
      have hres := (mem_filter.mp hj).2.resolve_left h0
      have hj' : j - 1 ≤ B := by
        have h := mem_range.mp (mem_filter.mp hj).1
        omega
      have hi' : i * F ≤ B := Nat.mul_le_mul_right F (by omega)
      have hmod : i * F ≡ j - 1 [MOD p j] :=
        Nat.ModEq.add_left_cancel' a
          ((Nat.modEq_zero_iff_dvd.mpr hqTerm).trans
            (Nat.modEq_zero_iff_dvd.mpr (hcover j hj h0)).symm)
      have he : i * F = j - 1 := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (hi'.trans_lt (pLarge j).1),
          Nat.mod_eq_of_lt (hj'.trans_lt (pLarge j).1)] using hmod
      exact hres ⟨i, he.symm.trans (Nat.mul_comm i F)⟩
  · intro j hj hnot
    change j ≤ B at hj
    change ¬ F ∣ j at hnot
    have hs : j + 1 ∈ S := by
      simp [S, hj, hnot]
    have hk : j + 1 ≠ 0 := by omega
    refine ⟨p (j + 1), hp _, ?_, ?_⟩
    · simpa [modulus, hk] using (dvd_prod_of_mem modulus hs)
    · simpa using hcover (j + 1) hs hk
