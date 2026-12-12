import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
Group the simple odd primes by the exact power of two dividing their successors.
For levels at least three, the unitary divisor product forces an odd prime power
with odd exponent to supply the corresponding prime divisor.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R4

private lemma odd_source_of_seven_mod_eight {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors) (hmod : p % 8 = 7) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ Odd (n.factorization q) ∧ p ∣ 1 + q ^ n.factorization q := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  let : Fact p.Prime := ⟨hprime⟩
  have hprod : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨q, hq, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hprod
  have hz := (ZMod.natCast_eq_zero_iff (1 + q ^ n.factorization q) p).mpr hd
  push_cast at hz
  have heq : (q : ZMod p) ^ n.factorization q = -1 := by linear_combination hz
  have hns : ¬ IsSquare ((q : ZMod p) ^ n.factorization q) := by
    rw [heq, ZMod.exists_sq_eq_neg_one_iff]
    omega
  refine ⟨q, hq, ?_, ?_, hd⟩
  · rintro rfl
    have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr hmod)
    exact hns (by simpa using hs.pow (n.factorization 2))
  · exact Nat.not_even_iff_odd.mp fun he => hns (he.isSquare_pow _)

/-- Bound the multiplicity at each fixed valuation; the bound may depend on the level. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
      (fun p => (1 + p).factorization 2 = k)).card ≤ C

/-- Exclude one deep residue class for simple primes supplied by an odd prime
    power whose exponent is odd. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ p ∈ n.primeFactors, n.factorization p = 1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → Odd (n.factorization q) →
    p ∣ 1 + q ^ n.factorization q → ¬ 2 ^ K ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H1 := by
  intro hcount hcut
  choose C hC using hcount
  obtain ⟨K, hK⟩ := hcut
  let levels := Finset.range (max 3 K)
  refine ⟨∑ k ∈ levels, C k * k, fun n hn hnsq => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let v := fun p : ℕ => (1 + p).factorization 2
  have hlevels (p : ℕ) (hp : p ∈ S) : v p ∈ levels := by
    apply Finset.mem_range.mpr
    by_contra! h
    have hthree : 3 ≤ v p := (le_max_left 3 K).trans h
    have hlarge : K ≤ v p := (le_max_right 3 K).trans h
    have hdvd := Nat.prime_two.pow_dvd_iff_le_factorization (k := K) (by positivity : 1 + p ≠ 0)
    have h8 : 8 ∣ 1 + p :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (k := 3) (by positivity)).mpr hthree
    obtain ⟨hpf, _, hsingle⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hodd, hexp, hsource⟩ :=
      odd_source_of_seven_mod_eight hn hpf (by omega)
    exact hK n hn hnsq p hpf hsingle q hq hodd hexp hsource (hdvd.mpr hlarge)
  change ∑ p ∈ S, v p ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hlevels v]
  refine Finset.sum_le_sum fun k _ => ?_
  calc
    ∑ p ∈ S.filter (fun p => v p = k), v p =
        ∑ _p ∈ S.filter (fun p => v p = k), k :=
      Finset.sum_congr rfl fun _ hp => (Finset.mem_filter.mp hp).2
    _ = (S.filter (fun p => v p = k)).card * k := by simp
    _ ≤ C k * k := Nat.mul_le_mul_right k (hC k n hn hnsq)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R4
