import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1

/-!
# Erdős 1052: the unitary-divisor product formula (step H1 of reduction R10.H2.R1.H1.R1)

Step `Erdos1052.erdos_1052.R10.H2.R1.H1.R1` has hypothesis H1 saying that `n` is unitary perfect
iff `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` (the merged reduction, credit
@dogaozden, describes H1 as "the unitary-divisor product formula
sigma*(n) = prod_(p^e || n) (1 + p^e)").

Content:
* `factorization_eq_of_coprime_div`: a unitary divisor `d` of `n` (`d ∣ n`, `d.Coprime (n / d)`)
  contains every prime of `n` to its full exponent (otherwise `p ∣ d` and `p ∣ n / d`);
* hence the unitary divisors of `n` are exactly the prime-power blocks over subsets of
  `n.primeFactors`, and that block map is bijective (injective: `p ∣ blk S ↔ p ∈ S`);
* `unitary_sum_eq_prod`: sigma*(n) = ∑ over subsets S of ∏_{p ∈ S} p ^ v_p(n)
  = ∏_{p ∣ n} (1 + p ^ v_p(n)) by `Finset.prod_one_add`;
* the final step removes `d = n` from the unitary divisors, turning sigma*(n) = 2n into
  (sum of the proper unitary divisors) = n; `n = 0, 1` are handled directly.
-/

open scoped BigOperators
open Finset

namespace Erdos1052UnitaryBridge

/-- The prime-power block of `n` attached to a finite set `S` of primes:
`blk n S = ∏ p ∈ S, p ^ n.factorization p` (the product is `1` for `S = ∅`). -/
def blk (n : ℕ) (S : Finset ℕ) : ℕ := ∏ p ∈ S, p ^ n.factorization p

lemma blk_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) : blk n S ≠ 0 := by
  unfold blk
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro p hp
  exact pow_ne_zero _ (Nat.pos_of_mem_primeFactors (hS hp)).ne'

/-- The `q`-adic valuation of `blk n S` is `n.factorization q` exactly when `q ∈ S`, and `0`
otherwise (for `S` a set of prime factors of `n`). -/
lemma blk_factorization {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors)
    (q : ℕ) :
    (blk n S).factorization q = if q ∈ S then n.factorization q else 0 := by
  unfold blk
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.pos_of_mem_primeFactors (hS hp)).ne'),
    Finsupp.finsetSum_apply]
  have hpt : ∀ p ∈ S, (p ^ n.factorization p).factorization q
      = if p = q then n.factorization p else 0 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hS hp)
    rw [Nat.factorization_pow, hpp.factorization, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq']

/-- `blk n S` divides `n` for any set `S` of prime factors of `n`. -/
lemma blk_dvd {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    blk n S ∣ n := by
  have h0 : blk n S ≠ 0 := blk_ne_zero hS
  refine (Nat.factorization_le_iff_dvd h0 hn).mp ?_
  intro q
  rw [blk_factorization hS q]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- If `q` is a prime dividing `blk n S` with `S ⊆ n.primeFactors`, then `q ∈ S`. -/
lemma mem_of_dvd_blk {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors)
    {q : ℕ} (hq : q.Prime) (hdvd : q ∣ blk n S) : q ∈ S := by
  by_contra hqS
  have h1pos : 1 ≤ (blk n S).factorization q :=
    (hq.dvd_iff_one_le_factorization (blk_ne_zero hS)).mp hdvd
  rw [blk_factorization hS q, if_neg hqS] at h1pos
  exact absurd h1pos (by simp)

/-- The complement block: `blk n S` and `n / blk n S` are coprime. -/
lemma blk_coprime {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    Nat.Coprime (blk n S) (n / blk n S) := by
  have h0 : blk n S ≠ 0 := blk_ne_zero hS
  have hd : blk n S ∣ n := blk_dvd hn hS
  have hmul : blk n S * (n / blk n S) = n := Nat.mul_div_cancel' hd
  have hquot : n / blk n S ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmul
    exact hn hmul.symm
  -- no prime divides both `blk n S` and `n / blk n S`
  have hkey : ∀ q : ℕ, q.Prime → q ∣ blk n S → ¬ q ∣ n / blk n S := by
    intro q hq hqd hqn
    have hqS : q ∈ S := mem_of_dvd_blk hS hq hqd
    have hfac : n.factorization q
        = (blk n S).factorization q + (n / blk n S).factorization q := by
      have h := Nat.factorization_mul (a := blk n S) (b := n / blk n S) h0 hquot
      rw [hmul] at h
      rw [h, Finsupp.add_apply]
    rw [blk_factorization hS q, if_pos hqS] at hfac
    have : (n / blk n S).factorization q = 0 := by omega
    have := (hq.dvd_iff_one_le_factorization hquot).mp hqn
    omega
  by_contra h
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd h
  exact hkey q hq (Nat.dvd_gcd_iff.mp hqg).1 (Nat.dvd_gcd_iff.mp hqg).2

/-- `blk n` restricted to subsets of `n.primeFactors` is injective: the prime set can be read off
from the `q`-adic valuation. -/
lemma mem_of_blk_eq {n : ℕ} (hn : n ≠ 0) {S T : Finset ℕ} (hS : S ⊆ n.primeFactors)
    (hT : T ⊆ n.primeFactors) (hST : blk n S = blk n T) {q : ℕ} (hq : q ∈ S) : q ∈ T := by
  have hqpf : q ∈ n.primeFactors := hS hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hnq : n.factorization q ≠ 0 := by
    have h := (hqprime.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hqpf)
    exact Nat.one_le_iff_ne_zero.mp h
  have h1 : (blk n S).factorization q = n.factorization q := by
    rw [blk_factorization hS q, if_pos hq]
  rw [hST, blk_factorization hT q] at h1
  by_contra hqT
  rw [if_neg hqT] at h1
  exact hnq h1.symm

/-- **The unitary-divisor bridge**: the sum of the unitary divisors of `n` equals the product
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)`. -/
theorem unitary_sum_eq_prod (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  classical
  -- membership in the unitary divisors
  have hmem : ∀ d : ℕ, d ∈ n.divisors.filter (fun d => d.Coprime (n / d)) ↔
      d ∣ n ∧ d.Coprime (n / d) := by
    intro d
    rw [Finset.mem_filter, Nat.mem_divisors, and_iff_left hn]
  -- (A) every unitary divisor is the block of its own set of prime factors
  have hA : ∀ d : ℕ, d ∈ n.divisors.filter (fun d => d.Coprime (n / d)) →
      d = blk n (n.primeFactors.filter (fun p => p ∣ d)) := by
    intro d hd
    obtain ⟨hdvd, hcop⟩ := (hmem d).mp hd
    have hd0 : d ≠ 0 := by
      rintro rfl
      simp only [zero_dvd_iff] at hdvd
      exact hn hdvd
    -- for a prime `p ∣ d`, the exponents of `p` in `d` and in `n` agree
    have hkey : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hnd : n / d ≠ 0 := by
        rintro h
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        rw [h, mul_zero] at hmul
        exact hn hmul.symm
      have hnoda : (n / d).factorization p = 0 := by
        rw [Nat.factorization_eq_zero_of_not_dvd]
        intro hpnod
        have hg : p ∣ d.gcd (n / d) := Nat.dvd_gcd hpd hpnod
        have hgcd : d.gcd (n / d) = 1 := hcop
        rw [hgcd] at hg
        exact hpp.ne_one (Nat.dvd_one.mp hg)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hfac : n.factorization = d.factorization + (n / d).factorization := by
        have h := Nat.factorization_mul (a := d) (b := n / d) hd0 hnd
        rwa [hmul] at h
      have := congrArg (fun f : ℕ →₀ ℕ => f p) hfac
      rw [Finsupp.add_apply, hnoda, add_zero] at this
      exact this
    have hdfin : d.primeFactors = n.primeFactors.filter (fun p => p ∣ d) := by
      ext p
      rw [Nat.mem_primeFactors, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpp, hpd, -⟩
        exact ⟨⟨hpp, hpd.trans hdvd, hn⟩, hpd⟩
      · rintro ⟨⟨hpp, -, -⟩, hpd⟩
        exact ⟨hpp, hpd, hd0⟩
    calc d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
          (Nat.prod_primeFactors_pow_factorization hd0)
      _ = ∏ p ∈ d.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl (fun p hp => by rw [hkey p hp])
      _ = blk n (n.primeFactors.filter (fun p => p ∣ d)) := by
          rw [blk, hdfin]
  -- (B) the block map is a bijection from subsets of `n.primeFactors` onto the unitary divisors
  have himg : (n.primeFactors.powerset).image (blk n) =
      n.divisors.filter (fun d => d.Coprime (n / d)) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_powerset] at hS
      rw [hmem]
      exact ⟨blk_dvd hn hS, blk_coprime hn hS⟩
    · intro x hx
      refine Finset.mem_image.mpr ⟨n.primeFactors.filter (fun p => p ∣ x), ?_, ?_⟩
      · rw [Finset.mem_powerset]
        exact Finset.filter_subset _ _
      · exact (hA x hx).symm
  have hinj : Set.InjOn (blk n) ↑(n.primeFactors.powerset) := by
    intro S hS T hT hST
    rw [Finset.mem_coe, Finset.mem_powerset] at hS hT
    exact Finset.ext fun q => ⟨fun hq => mem_of_blk_eq hn hS hT hST hq,
      fun hq => mem_of_blk_eq hn hT hS hST.symm hq⟩
  rw [← himg, Finset.sum_image hinj]
  simp only [blk]
  rw [Finset.prod_one_add]

end Erdos1052UnitaryBridge

/- ### The step itself -/



/-- `Erdos1052.IsUnitaryPerfect n` is `∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n`, where
`properUnitaryDivisors n = {d ∈ Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}`; for `n ≥ 2` the unitary
divisors of `n` are exactly `properUnitaryDivisors n` together with `n` itself. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R1_H1_R1.H1 := by
  intro n
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors]
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hpos.ne') with h1 | h2
  · subst h1
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors]
  have hn0 : n ≠ 0 := hpos.ne'
  -- the proper unitary divisors are the unitary divisors with `n` removed
  have hproper : Erdos1052.properUnitaryDivisors n =
      (n.divisors.filter (fun d => d.Coprime (n / d))).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_Ico, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hdvd, hcop⟩
      exact ⟨by omega, ⟨hdvd, hn0⟩, hcop⟩
    · rintro ⟨hdn, ⟨hdvd, _⟩, hcop⟩
      have hposd : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hpos
      have hle : d ≤ n := Nat.le_of_dvd hpos hdvd
      exact ⟨⟨hposd, by omega⟩, hdvd, hcop⟩
  have hmem : n ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, hn0⟩, ?_⟩
    rw [Nat.div_self hpos]
    exact Nat.coprime_one_right n
  -- sigma*(n) = (sum of the proper unitary divisors) + n
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n := by
    rw [hproper,
      ← Finset.sum_erase_add (n.divisors.filter (fun d => d.Coprime (n / d))) (fun d => d) hmem]
  have e1 : (∑ d ∈ Erdos1052.properUnitaryDivisors n, d) + n
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← hsum, Erdos1052UnitaryBridge.unitary_sum_eq_prod n hn0]
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hs, -⟩
    exact ⟨hpos, by omega⟩
  · rintro ⟨-, hp⟩
    exact ⟨by omega, hpos⟩
