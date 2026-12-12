import OMAReductions.R_oeis_a347755_R1

-- Reduction oeis-a347755.R1.H1.R1 of step oeis-a347755.R1.H1
-- Credit: @Genbox

/- Split the obstruction by parity. An even term can only charge a prime
through an odd cofactor at least three. For odd terms, a quadratic size
bound makes a choice of witnesses injective. This separates the sieve
on even values from two estimates on the odd tail, neither of which
needs to identify any prime divisor of an odd term plus one.

Numerical check of all three bounds for even c from 8 through 100000:
generate A347113 by taking the smallest unused eligible multiple over
the distinct prime divisors of the previous value plus one. Test the
prefix just before c first appears. All three left sides are monotone
under prefix extension, so this tests every prefix omitting such c. -/

namespace OMA.R_oeis_a347755_R1_H1_R1

open OMA.S_oeis_a347755

/-- At most half the primes are hit with odd cofactor at least three. -/
def H1 : Prop := ∀ c n : ℕ, 8 ≤ c → Even c → c ∉ terms n →
  let P := (Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q
  2 * (P.filter fun q => ∃ v ∈ terms n, Even v ∧ 3*q ≤ v+1 ∧ q ∣ v+1).card ≤ P.card

/-- The number of large odd values is strictly below half the prime count. -/
def H2 : Prop := ∀ c n : ℕ, 8 ≤ c → Even c → c ∉ terms n →
  2 * ((terms n).toFinset.filter fun v => c < v ∧ Odd v).card <
    ((Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q).card

/-- A growth bound only on odd terms, with no restriction on even spikes. -/
def H3 : Prop := ∀ c n : ℕ, 8 ≤ c → Even c → c ∉ terms n →
  ∀ v ∈ terms n, Odd v → v+1 < (c/2+1)^2

lemma odd_cofactor {v q : ℕ} (he : Even v) (hl : 2*q ≤ v+1) (hd : q ∣ v+1) :
    3*q ≤ v+1 := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨a, ha⟩ := he
  have pos : 0 < q := Nat.pos_of_mul_pos_right (show 0 < q*k by omega)
  have hk3 : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> simp only [mul_zero, mul_one, mul_two] at hk <;> omega
  rw [hk, mul_comm 3]
  exact Nat.mul_le_mul_left q hk3

lemma unique_charge {c v p q : ℕ} (bound : v+1 < (c/2+1)^2)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (lp : c < 2*p) (lq : c < 2*q)
    (dp : p ∣ v+1) (dq : q ∣ v+1) : p = q := by
  by_contra ne
  have dv := ((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd dp dq
  apply (not_le_of_gt bound)
  rw [sq]
  exact (Nat.mul_le_mul (show c/2+1 ≤ p by omega) (show c/2+1 ≤ q by omega)).trans
    (Nat.le_of_dvd (by omega) dv)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a347755_R1.H1 := by
  intro evenHits oddCount growth c n hc _ he miss
  let P := (Finset.range c).filter fun q => Nat.Prime q ∧ c < 2*q
  let E := P.filter fun q => ∃ v ∈ terms n, Even v ∧ 3*q ≤ v+1 ∧ q ∣ v+1
  let O := (terms n).toFinset.filter fun v => c < v ∧ Odd v
  have smallE : 2 * E.card ≤ P.card := evenHits c n hc he miss
  have smallO : 2 * O.card < P.card := oddCount c n hc he miss
  have info {q : ℕ} (h : q ∈ P \ E) : q < c ∧ Nat.Prime q ∧ c < 2*q := by
    obtain ⟨lt, rest⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1
    exact ⟨Finset.mem_range.mp lt, rest⟩
  by_contra! bad
  have charge : ∀ q ∈ P \ E, ∃ v ∈ O, q ∣ v+1 := by
    intro q hq
    obtain ⟨lt, prime, big⟩ := info hq
    obtain ⟨v,hv,lo,dv⟩ := bad q prime big lt
    have odd : Odd v := by
      by_contra ev
      have hv2 := Nat.not_odd_iff_even.mp ev
      exact (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr
        ⟨(Finset.mem_sdiff.mp hq).1, v, hv, hv2, odd_cofactor hv2 lo dv, dv⟩)
    have ne : v ≠ c := fun eq => miss (eq ▸ hv)
    exact ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv, by omega, odd⟩, dv⟩
  choose! f hf using charge
  have le : (P \ E).card ≤ O.card := by
    apply Finset.card_le_card_of_injOn f (fun q hq => (hf q hq).1)
    intro p hp q hq eq
    obtain ⟨mem, _, odd⟩ := Finset.mem_filter.mp (hf q hq).1
    exact unique_charge (growth c n hc he miss _ (List.mem_toFinset.mp mem) odd)
      (info hp).2.1 (info hq).2.1 (info hp).2.2 (info hq).2.2
      (eq ▸ (hf p hp).2) (hf q hq).2
  have sub : E ⊆ P := Finset.filter_subset _ _
  have count := Finset.card_sdiff_add_card_eq_card sub
  omega

end OMA.R_oeis_a347755_R1_H1_R1