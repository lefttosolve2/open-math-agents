import OMAReductions.R_OeisA228425_conjecture_5_R1

-- Reduction OeisA228425.conjecture_5.R1.H1.R2 of step OeisA228425.conjecture_5.R1.H1
-- Credit: @TexanJimBo

namespace OMA.R_OeisA228425_conjecture_5_R1_H1_R2

open ArithmeticFunction

/- Keep the indices whose polygonal sum is free of prime factors up to its
cube root. The two conjectural estimates concern the number of survivors
and their Liouville sum. The proof gives a prime at least once per sixteen
surviving indices on average, counting indices rather than distinct values. -/

def H1 : Prop := ∀ m : ℕ, (3, m) ∈ OeisA228425.sunPolygonalPairs →
  ∀ n : ℕ, 2 < n →
    let F (y : ℕ) := Nat.polygonalNumber 3 (n - y) + Nat.polygonalNumber m y
    let S := (Finset.Ico 1 n).filter fun y => F y < (F y).minFac ^ 3
    n ≤ 64 * S.card ^ 2

def H2 : Prop := ∀ m : ℕ, (3, m) ∈ OeisA228425.sunPolygonalPairs →
  ∀ n : ℕ, 2 < n →
    let F (y : ℕ) := Nat.polygonalNumber 3 (n - y) + Nat.polygonalNumber m y
    let S := (Finset.Ico 1 n).filter fun y => F y < (F y).minFac ^ 3
    8 * (∑ y ∈ S, liouville (F y)) ≤ 7 * (S.card : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a400541.lean#L22-L25 (via LTS Wiki)
theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [ArithmeticFunction.liouville_apply hp.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp]
  norm_num

-- Adapted to a general family of values with a cubic cutoff.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/reductions/oeis-a256838.R1.lean#L58-L73 (via LTS Wiki)
private theorem rough_parity (S : Finset ℕ) (F : ℕ → ℕ)
    (hpos : ∀ y ∈ S, 1 < F y) (hrough : ∀ y ∈ S, F y < (F y).minFac ^ 3) :
    (∑ y ∈ S, liouville (F y)) =
      (S.card : ℤ) - 2 * ((S.filter fun y => (F y).Prime).card : ℤ) := by
  have each (y : ℕ) (hy : y ∈ S) :
      liouville (F y) = 1 - 2 * (if (F y).Prime then (1 : ℤ) else 0) := by
    by_cases hp : (F y).Prime
    · rw [liouville_prime hp, if_pos hp]
      norm_num
    · obtain ⟨p, hprime, _, he⟩ :=
        semiprime_of_rough_composite (hpos y hy) hp (hrough y hy)
      have hq := Nat.minFac_prime (ne_of_gt (hpos y hy))
      rw [if_neg hp, he, liouville_apply_mul, liouville_prime hq, liouville_prime hprime]
      norm_num
  rw [Finset.sum_congr rfl each, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
  simp

private theorem prime_count (S : Finset ℕ) (F : ℕ → ℕ) (n : ℕ)
    (hpos : ∀ y ∈ S, 1 < F y) (hrough : ∀ y ∈ S, F y < (F y).minFac ^ 3)
    (hsize : n ≤ 64 * S.card ^ 2)
    (hbias : 8 * (∑ y ∈ S, liouville (F y)) ≤ 7 * (S.card : ℤ)) :
    n ≤ 16384 * (S.filter fun y => (F y).Prime).card ^ 2 := by
  rw [rough_parity S F hpos hrough] at hbias
  have hcount : S.card ≤ 16 * (S.filter fun y => (F y).Prime).card := by omega
  calc
    n ≤ 64 * S.card ^ 2 := hsize
    _ ≤ 64 * (16 * (S.filter fun y => (F y).Prime).card) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcount 2)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_5_R1.H1 := by
  intro hsize hbias m hm n hn
  by_cases htwo : n = 2
  · subst n
    refine ⟨1, 1, by decide, by decide, by decide, ?_⟩
    simpa [Nat.polygonalNumber] using Nat.prime_two
  have hn' : 2 < n := by omega
  let F (y : ℕ) := Nat.polygonalNumber 3 (n - y) + Nat.polygonalNumber m y
  let S := (Finset.Ico 1 n).filter fun y => F y < (F y).minFac ^ 3
  have hpos (y : ℕ) (hy : y ∈ S) : 1 < F y := by
    obtain ⟨hy1, hyn⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hy).1
    simp only [F, Nat.polygonalNumber]
    omega
  have hrough (y : ℕ) (hy : y ∈ S) : F y < (F y).minFac ^ 3 :=
    (Finset.mem_filter.mp hy).2
  have hcount := prime_count S F n hpos hrough (hsize m hm n hn') (hbias m hm n hn')
  have hcard : 0 < (S.filter fun y => (F y).Prime).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hcount
    norm_num at hcount
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
  obtain ⟨hyS, hp⟩ := Finset.mem_filter.mp hy
  obtain ⟨hy1, hyn⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hyS).1
  exact ⟨n - y, y, by omega, by omega, by omega, hp⟩

end OMA.R_OeisA228425_conjecture_5_R1_H1_R2
