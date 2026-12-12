import OMAReductions.R_oeis_a337924_R1

/-
A two-stage sieve for the open direction of A337924.
First keep prime q with p = x - 2q and r = x + 2p both having no
prime divisor at or below their own four-ninths power. A composite
survivor must be a product of two primes. It suffices to control the
two marginal counts of these products separately.
Credit: @billylubanski
-/
namespace OMA.R_oeis_a337924_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ x : ℕ, Odd x → 7 ≤ x → x ≤ 2000 → x ≠ 59 → x ≠ 151 →
    ∃ q : ℕ, 2*q+2 ≤ x ∧ q.Prime ∧ (x-2*q).Prime ∧
      ((x + 2*(x-2*q)).Prime ∨ (x + 2*q).Prime)

def H2 : Prop :=
  ∀ x : ℕ, Odd x → 2000 < x →
    let S := (range x).filter fun q =>
      2*q+2 ≤ x ∧ q.Prime ∧
      (x-2*q)^4 < (x-2*q).minFac^9 ∧
      (x + 2*(x-2*q))^4 < (x + 2*(x-2*q)).minFac^9
    2 * (S.filter fun q => (x-2*q).minFac.Prime ∧
      ((x-2*q) / (x-2*q).minFac).Prime).card < S.card

def H3 : Prop :=
  ∀ x : ℕ, Odd x → 2000 < x →
    let S := (range x).filter fun q =>
      2*q+2 ≤ x ∧ q.Prime ∧
      (x-2*q)^4 < (x-2*q).minFac^9 ∧
      (x + 2*(x-2*q))^4 < (x + 2*(x-2*q)).minFac^9
    2 * (S.filter fun q => (x + 2*(x-2*q)).minFac.Prime ∧
      ((x + 2*(x-2*q)) / (x + 2*(x-2*q)).minFac).Prime).card < S.card

lemma semiprime {m : ℕ} (hm : 2 ≤ m) (hrough : m^4 < m.minFac^9)
    (hnp : ¬ m.Prime) : m.minFac.Prime ∧ (m / m.minFac).Prime := by
  have hprime := Nat.minFac_prime (show m ≠ 1 by omega)
  refine ⟨hprime, ?_⟩
  let t := m / m.minFac
  have hmul : m.minFac * t = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have ht : 2 ≤ t := by
    have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hnp
    by_contra! ht
    have := Nat.mul_le_mul_left m.minFac (show t ≤ 1 by omega)
    omega
  change t.Prime
  by_contra hn
  obtain ⟨d, hd, hd2, hdt⟩ := Nat.exists_dvd_of_not_prime2 ht hn
  obtain ⟨e, he⟩ := hd
  have he2 : 2 ≤ e := by
    by_contra! he'
    have := Nat.mul_le_mul_left d (show e ≤ 1 by omega)
    omega
  have hdmin : m.minFac ≤ d := Nat.minFac_le_of_dvd hd2
    ⟨m.minFac*e, hmul.symm.trans (by rw [he]; ring)⟩
  have hemin : m.minFac ≤ e := Nat.minFac_le_of_dvd he2
    ⟨m.minFac*d, hmul.symm.trans (by rw [he]; ring)⟩
  have hc : m.minFac^3 ≤ m := by
    calc
      m.minFac^3 = m.minFac * (m.minFac * m.minFac) := by ring
      _ ≤ m.minFac * (d*e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdmin hemin)
      _ = m := by rw [← he, hmul]
  apply hrough.not_ge
  calc
    m.minFac^9 = (m.minFac^3)^3 := by rw [← pow_mul]
    _ ≤ m^3 := Nat.pow_le_pow_left hc _
    _ ≤ m^4 := Nat.pow_le_pow_right (by omega) (by decide)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a337924_R1.H1 := by
  rintro hsmall hp hr x ⟨hx, h⟩
  by_cases h7 : x < 7
  · obtain ⟨y, hy⟩ := hx
    omega
  by_cases he : x = 59 ∨ x = 151
  · omega
  exfalso
  by_cases h2 : x ≤ 2000
  · obtain ⟨q, hq, hqp, hpp, hrest⟩ := hsmall x hx (by omega) h2 (by omega) (by omega)
    have hh := h (x-2*q) q hpp hqp (by omega)
    exact hrest.elim hh.1 hh.2
  let S := (range x).filter fun q =>
      2*q+2 ≤ x ∧ q.Prime ∧
      (x-2*q)^4 < (x-2*q).minFac^9 ∧
      (x + 2*(x-2*q))^4 < (x + 2*(x-2*q)).minFac^9
  let P := S.filter fun q => (x-2*q).minFac.Prime ∧
      ((x-2*q) / (x-2*q).minFac).Prime
  let R := S.filter fun q => (x + 2*(x-2*q)).minFac.Prime ∧
      ((x + 2*(x-2*q)) / (x + 2*(x-2*q)).minFac).Prime
  have hP : 2 * P.card < S.card := hp x hx (by omega)
  have hR : 2 * R.card < S.card := hr x hx (by omega)
  have hs : S ⊆ P ∪ R := by
    intro q hq
    obtain ⟨hsize, hqp, hpr, hrr⟩ := (mem_filter.mp hq).2
    by_cases hpp : (x-2*q).Prime
    · have hnp := (h (x-2*q) q hpp hqp (by omega)).1
      exact mem_union.mpr (Or.inr (mem_filter.mpr
        ⟨hq, semiprime (by omega) hrr hnp⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr
        ⟨hq, semiprime (by omega) hpr hpp⟩))
  have := (card_le_card hs).trans (card_union_le P R)
  omega

end OMA.R_oeis_a337924_R1_H1_R1
