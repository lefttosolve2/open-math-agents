import OMAReductions.R_oeis_a000926_R1

/-!
Euler's representation with smallest entry one is equivalent to
`n + 1 = u * v` with `2 < u < v`. Factoring the odd part of `n + 1`
leaves three possible forms above the largest listed idoneal number.
The finite check below supplies ordered triples for every unlisted
positive value through 1848.
-/

namespace OMA.R_oeis_a000926_R1_H2_R1

open OMA.S_oeis_a000926

def H1 : Prop := ∀ p : ℕ, p.Prime → 1849 < p → (p - 1) % 5 ≠ 1 →
    ¬ IsIdoneal (p - 1)

def H2 : Prop := ∀ p : ℕ, p.Prime → 1849 < p ^ 2 →
    ¬ IsIdoneal (p ^ 2 - 1)

def H3 : Prop := ∀ p : ℕ, p.Prime → 1849 < 2 * p → (2 * p - 1) % 5 ≠ 1 →
    ¬ IsIdoneal (2 * p - 1)

private theorem small {n : ℕ} (hpos : 0 < n) (hn : n ≤ 1848)
    (hknown : n ∉ knownIdoneal) : ¬ IsIdoneal n := by
  have cert : ∀ i j : Fin 43, let n := 43 * i.val + j.val
      0 < n → n ∉ knownIdoneal →
        ∃ t ∈ ([(1,2), (1,3), (2,3), (1,4), (3,6), (2,6), (2,5), (3,4), (1,6),
          (2,9), (5,6), (4,7), (1,10), (3,8), (4,12), (1,12), (3,10), (4,9),
          (5,8), (6,7), (2,11), (4,19), (1,16), (6,11), (8,11), (1,18), (2,17),
          (5,14), (8,21), (17,20), (2,21), (3,14), (5,12), (5,18), (7,16),
          (9,10)] : List (ℕ × ℕ)),
          let a := t.1
          let b := t.2
          let c := (n - a * b) / (a + b)
          0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + c * a := by
    decide +kernel
  have h := cert ⟨n / 43, by omega⟩ ⟨n % 43, by omega⟩
  dsimp only at h
  rw [Nat.div_add_mod] at h
  obtain ⟨⟨a, b⟩, _, ha, hab, hbc, heq⟩ := h hpos hknown
  exact OMA.R_oeis_a000926_R1.not_idoneal_of_rep ha hab hbc heq

private theorem no_factor_pair {n u v : ℕ} (hid : IsIdoneal n)
    (hu : 2 < u) (huv : u < v) (h : n + 1 = u * v) : False := by
  obtain ⟨a, rfl⟩ : ∃ a, u = a + 1 := ⟨u - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, v = b + 1 := ⟨v - 1, by omega⟩
  exact hid.2 ⟨1, a, b, by decide, by omega, by omega, by nlinarith⟩

private theorem prime_pair {t : ℕ} (ht : 2 ≤ t) (hc : ¬ t.Prime) :
    ∃ p q : ℕ, p.Prime ∧ p ≤ q ∧ t = p * q :=
  ⟨t.minFac, t / t.minFac, Nat.minFac_prime (by omega),
    Nat.minFac_le_div (by omega) hc, (Nat.mul_div_cancel' (Nat.minFac_dvd t)).symm⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000926_R1.H2 := by
  intro hprime hsquare hdouble n hpos hknown _ hfour _ hfive hid
  by_cases hn : n ≤ 1848
  · exact small hpos hn hknown hid
  have hmod : n % 5 ≠ 1 := by omega
  by_cases he : n % 2 = 0
  · by_cases hp : (n + 1).Prime
    · exact hprime (n + 1) hp (by omega) (by simpa using hmod) (by simpa using hid)
    obtain ⟨p, q, hp, hpq, hN⟩ := prime_pair (by omega : 2 ≤ n + 1) hp
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    rcases hpq.eq_or_lt with rfl | hlt
    · have hs : n + 1 = p ^ 2 := by simpa [pow_two] using hN
      exact hsquare p hp (by omega) (by simpa [← hs] using hid)
    · exact no_factor_pair hid hp3 hlt hN
  · let t := (n + 1) / 2
    have ht : n + 1 = 2 * t := by dsimp [t]; omega
    by_cases hp : t.Prime
    · exact hdouble t hp (by omega) (by simpa [← ht] using hmod) (by simpa [← ht] using hid)
    obtain ⟨p, q, hp, hpq, hN⟩ := prime_pair (by omega : 2 ≤ t) hp
    have hp3 : 2 < p := by
      have := hp.two_le
      by_contra! h
      have : p = 2 := by omega
      subst p
      omega
    exact no_factor_pair hid hp3 (v := 2 * q) (by omega) (by rw [ht, hN]; ring)

end OMA.R_oeis_a000926_R1_H2_R1
