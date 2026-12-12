import OMAStatements.S_mo_316298
-- Credit: @billylubanski

/- Sieve at the fourth root. Ignore arbitrary square factors before sieving.
   A residual with odd part 1 mod 4 cannot fail the two-square test at a
   single prime. Thus each failure costs at least two tail incidences. -/
open scoped Classical
open Finset
namespace OMA.R_mo_316298_R2

lemma clean (m : ℕ) (h : ∀ p ∈ m.primeFactors, p % 4 ≠ 3) :
    ∃ x y : ℕ, m = x^2 + y^2 :=
  Nat.eq_sq_add_sq_iff.mpr fun p hp h3 => (h p hp h3).elim

lemma one_bad (k : ℕ) (hk : k % 4 = 1)
    (unique : ∀ p ∈ k.primeFactors, p % 4 = 3 →
      ∀ q ∈ k.primeFactors, q % 4 = 3 → p = q) :
    ∃ x y : ℕ, k = x^2 + y^2 := by
  by_cases h : ∀ p ∈ k.primeFactors, p % 4 ≠ 3
  · exact clean k h
  push Not at h
  obtain ⟨p,hp,h3⟩ := h
  have h0 : k ≠ 0 := by omega
  obtain ⟨b,s,hn,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p (by omega)
  obtain ⟨u,v,huv⟩ := clean s (by
    intro q hq hq3
    have qk : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq, dvd_trans (Nat.dvd_of_mem_primeFactors hq)
        (by rw [he]; exact dvd_mul_left _ _), h0⟩
    exact hn ((unique p hp h3 q qk hq3).symm ▸ Nat.dvd_of_mem_primeFactors hq))
  have square_mod (x : ℕ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> decide
  have hs : s % 4 = 1 := by
    have hr : s % 4 ≠ 3 := by
      rw [huv, Nat.add_mod]
      have := square_mod u
      have := square_mod v
      omega
    rw [he, Nat.mul_mod] at hk
    have z := Nat.mod_lt (p^b) (by decide : 0 < 4)
    interval_cases p^b % 4 <;> omega
  have even : Even b := by
    rcases Nat.even_or_odd b with h | h
    · exact h
    obtain ⟨a,ha⟩ := h
    rw [he, Nat.mul_mod, hs, mul_one, Nat.mod_mod, ha, pow_succ, two_mul a, pow_add,
      Nat.mul_mod, h3] at hk
    have w := square_mod (p^a)
    simp only [pow_two] at w
    omega
  obtain ⟨a,ha⟩ := even
  rw [he, ha, pow_add, ← pow_two]
  exact Nat.sq_add_sq_mul (show (p^a)^2 = (p^a)^2 + (0:ℕ)^2 by simp) huv

lemma lift_residual (r n : ℕ)
    (can : r = 0 ∨ ∃ a b k : ℕ, r = 2^a * b^2 * k ∧ k % 4 = 1 ∧
      ∀ p ∈ k.primeFactors, p % 4 = 3 → n < p^4)
    (few : (r.primeFactors.filter fun p => p % 4 = 3 ∧ n < p^4).card < 2) :
    ∃ x y : ℕ, r = x^2 + y^2 := by
  by_cases zero : r = 0
  · exact ⟨0,0,by simp [zero]⟩
  obtain ⟨a,b,k,hr,hk,rough⟩ := can.resolve_left zero
  let T := r.primeFactors.filter fun p => p % 4 = 3 ∧ n < p^4
  have mem (p : ℕ) (hp : p ∈ k.primeFactors) (h3 : p % 4 = 3) : p ∈ T := by
    have pr : p ∣ r := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (by rw [hr]; exact dvd_mul_left _ _)
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,pr,zero⟩,
      h3,rough p hp h3⟩
  obtain ⟨x,y,hxy⟩ := one_bad k hk (by
    intro p hp h3 q hq h4
    exact Finset.card_le_one.mp (show T.card ≤ 1 by have hT : T.card < 2 := few; omega) p (mem p hp h3) q (mem q hq h4))
  obtain ⟨i,j,ij⟩ := clean (2^a) (by
    intro p hp
    have div := (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    omega)
  obtain ⟨s,t,st⟩ := Nat.sq_add_sq_mul ij (show b^2 = b^2 + (0:ℕ)^2 by simp)
  rw [hr]
  exact Nat.sq_add_sq_mul st hxy

/-- A lower bound for survivors of the small-prime sieve. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let r := fun z : ℕ => n - Nat.totient (z^2)
  let S := (Icc 1 (Nat.sqrt (2*n))).filter fun z =>
    Nat.totient (z^2) ≤ n ∧ (r z = 0 ∨ ∃ a b k : ℕ, r z = 2^a * b^2 * k ∧ k % 4 = 1 ∧
      ∀ p ∈ k.primeFactors, p % 4 = 3 → n < p^4)
  n ≤ (4*S.card)^4

/-- Control the aggregate incidence of large primes 3 mod 4.
    Count every distinct large prime, even when its valuation is even. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  let r := fun z : ℕ => n - Nat.totient (z^2)
  let S := (Icc 1 (Nat.sqrt (2*n))).filter fun z =>
    Nat.totient (z^2) ≤ n ∧ (r z = 0 ∨ ∃ a b k : ℕ, r z = 2^a * b^2 * k ∧ k % 4 = 1 ∧
      ∀ p ∈ k.primeFactors, p % 4 = 3 → n < p^4)
  4 * (∑ z ∈ S, ((r z).primeFactors.filter fun p => p % 4 = 3 ∧ n < p^4).card) ≤ 7*S.card

theorem main : H1 → H2 → type_of% @OMA.S_mo_316298.main := by
  intro lower upper n hn
  let r := fun z : ℕ => n - Nat.totient (z^2)
  let S := (Icc 1 (Nat.sqrt (2*n))).filter fun z =>
    Nat.totient (z^2) ≤ n ∧ (r z = 0 ∨ ∃ a b k : ℕ, r z = 2^a * b^2 * k ∧ k % 4 = 1 ∧
      ∀ p ∈ k.primeFactors, p % 4 = 3 → n < p^4)
  let w (z : ℕ) := ((r z).primeFactors.filter fun p => p % 4 = 3 ∧ n < p^4).card
  have lo : n ≤ (4*S.card)^4 := lower n hn
  have hi : 4 * (∑ z ∈ S, w z) ≤ 7*S.card := upper n hn
  have pos : S.card ≠ 0 := by
    intro he
    simp [he] at lo
    omega
  have pick : ∃ z ∈ S, w z < 2 := by
    by_contra! h
    have hsum : S.card * 2 ≤ ∑ z ∈ S, w z := calc
      _ = ∑ _z ∈ S, 2 := by simp
      _ ≤ _ := sum_le_sum h
    omega
  obtain ⟨z,hz,hw⟩ := pick
  obtain ⟨hz',hle,can⟩ := mem_filter.mp hz
  obtain ⟨x,y,he⟩ := lift_residual (r z) n can hw
  exact ⟨x,y,z,(mem_Icc.mp hz').1,by rw [← he]; exact (Nat.sub_add_cancel hle).symm⟩

end OMA.R_mo_316298_R2
