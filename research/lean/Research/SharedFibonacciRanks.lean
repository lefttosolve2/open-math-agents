import Research.ReciprocalFibonacciPacking

/-! Exact Fibonacci ranks at small indices and a shared rank budget for two
residual cofactors in different reciprocal-square pairs. -/

open FibonacciRecipientPacking

namespace DonorRankLayers

/-- Product of all Fibonacci numbers at proper positive divisor indices. -/
def earlierFibProduct (j : ℕ) :=
  ((List.range j).filter (fun d => d != 0 && j % d == 0)).map Nat.fastFib |>.prod

private def strip (prior : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    let g := x.gcd prior
    if g = 1 then x else strip prior k (x / g)

private def candidate (j : ℕ) := strip (earlierFibProduct j) j (Nat.fastFib j)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem small_check : ∀ j : Fin 256, 3 < j.val → j.val % 2 = 1 →
    1 < candidate j ∧ candidate j ∣ Nat.fastFib j ∧ (candidate j).Coprime (earlierFibProduct j) := by
  decide +kernel

/-- Each odd index in the finite range has a nontrivial factor coprime to
the Fibonacci numbers at all proper positive divisor indices. -/
theorem small_fibonacci_rank_factor {j : ℕ} (hl : 3 < j) (hu : j < 256)
    (ho : j % 2 = 1) : ∃ w : ℕ,
    1 < w ∧ w ∣ Nat.fib j ∧ w.Coprime (earlierFibProduct j) := by
  refine ⟨candidate j, ?_⟩
  simpa only [← Nat.fastFib_eq] using small_check ⟨j, hu⟩ hl ho

private theorem fib_dvd_earlier {d j : ℕ} (hd : 0 < d) (h : d < j) (div : d ∣ j) :
    d.fib ∣ earlierFibProduct j := by
  apply List.dvd_prod
  apply List.mem_map.mpr
  refine ⟨d, ?_, Nat.fastFib_eq d⟩
  simp [List.mem_filter, h, hd.ne', Nat.mod_eq_zero_of_dvd div]

/-- Every odd index from 5 through 255 has an odd prime of that exact rank. -/
theorem small_primitive_fibonacci_prime {j : ℕ} (hl : 3 < j) (hu : j < 256)
    (ho : j % 2 = 1) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ PrimitiveAt p j := by
  obtain ⟨w, hw, hdiv, hcop⟩ := small_fibonacci_rank_factor hl hu ho
  obtain ⟨p, hp, hpw⟩ := Nat.exists_prime_and_dvd (by omega : w ≠ 1)
  have hpf := hpw.trans hdiv
  have primitive : PrimitiveAt p j := by
    refine ⟨by omega, hpf, ?_⟩
    intro k hk hkj hpk
    let d := Nat.gcd k j
    have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hk
    have hdk : d ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_left ..)
    have hpd : p ∣ Nat.fib d := by
      rw [show d = Nat.gcd k j from rfl, Nat.fib_gcd]
      exact Nat.dvd_gcd hpk hpf
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop hpw
      (hpd.trans (fib_dvd_earlier hd (by omega) (Nat.gcd_dvd_right ..))))
  refine ⟨p, hp, ?_, primitive⟩
  have hne : p ≠ 2 := by
    rintro rfl
    exact primitive.2.2 3 (by decide) hl (by decide)
  have := hp.two_le
  omega

/-- All shared ranks across a family of residual row pairs draw on the same
finite set of unreserved repeated primes, even if their row pairs differ. -/
theorem shared_direction_budget (J S paired : Finset ℕ)
    (odd : ∀ d ∈ J, d % 2 = 1) (above : ∀ d ∈ J, 3 < d)
    (large : ∀ d ∈ J, 256 ≤ d → ∃ p : ℕ, p.Prime ∧ 2 < p ∧ PrimitiveAt p d)
    (origins : ∀ d ∈ J, ∃ N M : ℕ, d ∣ N ∧ d ∣ M ∧
      ∀ p, p.Prime → 2 < p → p ∣ N.fib → p ∣ M.fib → p ∈ S \ paired) :
    J.card ≤ (S \ paired).card := by
  classical
  have witness (d : ℕ) (hd : d ∈ J) : ∃ p ∈ S \ paired, PrimitiveAt p d := by
    obtain ⟨p, hp, hp2, pr⟩ := if h : d < 256 then
      small_primitive_fibonacci_prime (above d hd) h (odd d hd) else large d hd (by omega)
    obtain ⟨N,M,dn,dm,payment⟩ := origins d hd
    exact ⟨p, payment p hp hp2 (pr.2.1.trans (Nat.fib_dvd d N dn))
      (pr.2.1.trans (Nat.fib_dvd d M dm)), pr⟩
  let assign (d : J) : ↥(S \ paired) :=
    ⟨(witness d d.property).choose, (witness d d.property).choose_spec.1⟩
  have hinj : Function.Injective assign := by
    intro d e eq
    have h := congrArg Subtype.val eq
    change (witness d d.property).choose = (witness e e.property).choose at h
    have pr := (witness d d.property).choose_spec.2
    rw [h] at pr
    exact Subtype.ext (pr.unique (witness e e.property).choose_spec.2)
  simpa using Fintype.card_le_of_injective assign hinj

/-- Only indices 1 and 3 are omitted for an odd greatest common divisor. -/
theorem shared_rank_budget {N M : ℕ} (S paired : Finset ℕ)
    (hpaired : paired ⊆ S) (hodd : (N.gcd M) % 2 = 1)
    (large : ∀ d ∈ (N.gcd M).divisors, 256 ≤ d →
      ∃ p : ℕ, p.Prime ∧ 2 < p ∧ PrimitiveAt p d)
    (payment : ∀ p, p.Prime → 2 < p → p ∣ N.fib → p ∣ M.fib → p ∈ S \ paired) :
    (N.gcd M).divisors.card + paired.card ≤ S.card + 2 := by
  classical
  let G := N.gcd M
  let A := G.divisors.filter (3 < ·)
  have div (d : ℕ) (hd : d ∈ A) : d ∣ G :=
    (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have inj : A.card ≤ (S \ paired).card := by
    apply shared_direction_budget
    · intro d hd
      by_contra hn
      have he : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have bad := Nat.mod_eq_zero_of_dvd (he.trans (div d hd))
      change G % 2 = 1 at hodd
      omega
    · exact fun d hd => (Finset.mem_filter.mp hd).2
    · exact fun d hd => large d (Finset.mem_filter.mp hd).1
    · exact fun d hd => ⟨N, M, (div d hd).trans (Nat.gcd_dvd_left ..),
        (div d hd).trans (Nat.gcd_dvd_right ..), payment⟩
  have cover : G.divisors ⊆ A ∪ {1, 3} := by
    intro d hd
    by_cases h : 3 < d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hd,h⟩)
    · have dv := (Nat.mem_divisors.mp hd).1
      have hpos := Nat.pos_of_mem_divisors hd
      have hne : d ≠ 2 := by
        rintro rfl
        have bad := Nat.mod_eq_zero_of_dvd dv
        change G % 2 = 1 at hodd
        omega
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
  have cap := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  have two : ({1,3} : Finset ℕ).card = 2 := by decide
  have split := Finset.card_sdiff_add_card_eq_card hpaired
  change G.divisors.card + paired.card ≤ S.card + 2
  omega

/-- The partner already supplies a base of exponent two. It cannot divide
two other residual cofactors, even when one of those rows is its partner. -/
theorem excludes_paired_base {ι : Type*} [Fintype ι] [DecidableEq ι]
    (row : ι → ℕ) (a b partner : ι) (distinct : a ≠ b)
    (q left right : ℕ) (capacity : ¬ q^3 ∣ ∏ i, row i)
    (paid : q ∣ row partner) (hl : left ∣ row a) (hr : right ∣ row b)
    (leftStrip : a = partner → ¬ q ∣ left) (rightStrip : b = partner → ¬ q ∣ right) :
    ¬ (q ∣ left ∧ q ∣ right) := by
  rintro ⟨dl,dr⟩
  have ax : a ≠ partner := fun ha => leftStrip ha dl
  have bx : b ≠ partner := fun hb => rightStrip hb dr
  have small : q^3 ∣ row a * (row b * row partner) := by
    rw [show q ^ 3 = q * (q * q) by ring]
    exact Nat.mul_dvd_mul (dl.trans hl) (Nat.mul_dvd_mul (dr.trans hr) paid)
  have includeRows := Finset.prod_dvd_prod_of_subset ({a,b,partner} : Finset ι)
    Finset.univ row (Finset.subset_univ _)
  apply capacity
  apply small.trans
  simpa [distinct,ax,bx] using includeRows

end DonorRankLayers

#print axioms DonorRankLayers.small_primitive_fibonacci_prime
#print axioms DonorRankLayers.shared_rank_budget
#print axioms DonorRankLayers.excludes_paired_base
#print axioms DonorRankLayers.shared_direction_budget
