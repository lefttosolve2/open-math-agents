import OMAStatements.S_oeis_a264904

-- Reduction oeis-a264904.R1 of A264904: Primes of the form x^2 + y^2 with 0 < x < y such that all the numbers (x-a)^2 + (y+a)^2 (a = 1,...,x) are composite.
-- Credit: @perturbedmuffin
-- Thanks: @EN1AK (desk notes #1586350 / #1586798) for the Nat.find / minimality argument that makes the Good pair
-- on a line unique; observation from desk notes #553613 / #1305119.
-- Idea: both conjectures follow from one statement: every odd line u + v = m with m >= 5 carries two primes
-- u^2 + v^2 with 0 < u < v. The Good pair on the line u + v = m is the pair with the least such u
-- ((x - a)^2 + (y + a)^2 = w^2 + (m - w)^2 with w = x - a), so it exists as soon as the line carries a prime and
-- it is automatically unique. Two different u < m / 2 give different values u^2 + (m - u)^2, so a prime p > 5 on the
-- line always has a second prime q != p next to it. H1 is the finite range 5 <= m <= 1000 (a computation),
-- H2 the open tail m > 1000 (prime values of the quadratics 2u^2 - 2mu + m^2, Bunyakovsky / Schinzel type).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a264904_R1
open OMA.S_oeis_a264904

private theorem odd_line {x y : ℕ} (hp : (x ^ 2 + y ^ 2).Prime) (h5 : 5 < x ^ 2 + y ^ 2) :
    Odd (x + y) := by
  rcases Nat.even_or_odd (x + y) with h | h
  · exfalso
    have hsq : Even ((x + y) ^ 2) := Nat.even_pow.mpr ⟨h, by norm_num⟩
    have hid : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
    rw [hid] at hsq
    have he : Even (x ^ 2 + y ^ 2) := (Nat.even_add.mp hsq).mpr (even_two_mul _)
    have h2 := hp.even_iff.mp he
    omega
  · exact h

private theorem values_ne {m u u' : ℕ} (hu : u < u') (hm : 2 * u' < m) :
    u ^ 2 + (m - u) ^ 2 ≠ u' ^ 2 + (m - u') ^ 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, u' = u + d + 1 := ⟨u' - u - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, m = 2 * u + 2 * d + 3 + e := ⟨m - (2 * u + 2 * d + 3), by omega⟩
  rw [show 2 * u + 2 * d + 3 + e - u = u + 2 * d + 3 + e by omega,
    show 2 * u + 2 * d + 3 + e - (u + d + 1) = u + d + 2 + e by omega]
  intro h
  nlinarith [Nat.zero_le (d * d), Nat.zero_le (d * e), Nat.zero_le (u * d)]

def H1 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m → m ≤ 1000 →
    ∃ u u' : ℕ, 0 < u ∧ u < u' ∧ 2 * u' < m ∧
      (u ^ 2 + (m - u) ^ 2).Prime ∧ (u' ^ 2 + (m - u') ^ 2).Prime

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1000 < m →
    ∃ u u' : ℕ, 0 < u ∧ u < u' ∧ 2 * u' < m ∧
      (u ^ 2 + (m - u) ^ 2).Prime ∧ (u' ^ 2 + (m - u') ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a264904.main := by
  intro h1 h2
  have core : ∀ m : ℕ, Odd m → 5 ≤ m →
      ∃ u u' : ℕ, 0 < u ∧ u < u' ∧ 2 * u' < m ∧
        (u ^ 2 + (m - u) ^ 2).Prime ∧ (u' ^ 2 + (m - u') ^ 2).Prime := by
    intro m hm h5
    by_cases hN : m ≤ 1000
    · exact h1 m hm h5 hN
    · exact h2 m hm (by omega)
  refine ⟨?_, ?_⟩
  · intro x y hx hxy hp h5
    have hodd := odd_line hp h5
    have hm5 : 5 ≤ x + y := by
      by_contra hlt
      obtain ⟨k, hk⟩ := hodd
      have hx1 : x = 1 := by omega
      have hy2 : y = 2 := by omega
      subst hx1
      subst hy2
      norm_num at h5
    obtain ⟨u, u', hu0, huu, hu2, hpu, hpu'⟩ := core (x + y) hodd hm5
    by_cases heq : u ^ 2 + (x + y - u) ^ 2 = x ^ 2 + y ^ 2
    · exact ⟨u', x + y - u', by omega, by omega, by omega, hpu',
        fun h => values_ne huu hu2 (heq.trans h.symm)⟩
    · exact ⟨u, x + y - u, hu0, by omega, by omega, hpu, heq⟩
  · intro m hm h1m
    have hex : ∃ w, (w ^ 2 + (m - w) ^ 2).Prime ∧ 2 * w < m := by
      by_cases h3 : m = 3
      · subst h3
        exact ⟨1, by norm_num, by norm_num⟩
      · have h5 : 5 ≤ m := by
          obtain ⟨k, hk⟩ := hm
          omega
        obtain ⟨u, u', hu0, huu, hu2, hpu, hpu'⟩ := core m hm h5
        exact ⟨u, hpu, by omega⟩
    classical
    have hexP : ∃ w, (w ^ 2 + (m - w) ^ 2).Prime := by
      obtain ⟨w, hw, _⟩ := hex
      exact ⟨w, hw⟩
    obtain ⟨w₀, hw₀, hmin⟩ : ∃ w₀, (w₀ ^ 2 + (m - w₀) ^ 2).Prime ∧
        ∀ w < w₀, ¬ (w ^ 2 + (m - w) ^ 2).Prime :=
      ⟨Nat.find hexP, Nat.find_spec hexP, fun w hw => Nat.find_min hexP hw⟩
    have hle : ∀ w, (w ^ 2 + (m - w) ^ 2).Prime → w₀ ≤ w := by
      intro w hw
      by_contra hlt
      exact hmin w (by omega) hw
    have hw₀lt : 2 * w₀ < m := by
      obtain ⟨w, hw, hw2⟩ := hex
      have := hle w hw
      omega
    have hw₀pos : 0 < w₀ := by
      rcases Nat.eq_zero_or_pos w₀ with h0 | h0
      · exfalso
        rw [h0, Nat.sub_zero] at hw₀
        have hsq : (0 : ℕ) ^ 2 + m ^ 2 = m ^ 2 := by ring
        rw [hsq] at hw₀
        exact Nat.Prime.not_prime_pow (le_refl 2) hw₀
      · exact h0
    refine ⟨(w₀, m - w₀), ⟨?_, ?_⟩, ?_⟩
    · show w₀ + (m - w₀) = m
      omega
    · show 0 < w₀ ∧ w₀ < m - w₀ ∧ (w₀ ^ 2 + (m - w₀) ^ 2).Prime ∧
        ∀ a : ℕ, 1 ≤ a → a ≤ w₀ → ¬ ((w₀ - a) ^ 2 + (m - w₀ + a) ^ 2).Prime
      refine ⟨hw₀pos, by omega, hw₀, ?_⟩
      intro a ha1 ha2
      rw [show m - w₀ + a = m - (w₀ - a) by omega]
      exact hmin _ (by omega)
    · rintro ⟨x', y'⟩ ⟨hsum, hgood⟩
      change x' + y' = m at hsum
      change 0 < x' ∧ x' < y' ∧ (x' ^ 2 + y' ^ 2).Prime ∧
        ∀ a : ℕ, 1 ≤ a → a ≤ x' → ¬ ((x' - a) ^ 2 + (y' + a) ^ 2).Prime at hgood
      obtain ⟨hx'0, hxy', hp', hcomp⟩ := hgood
      have hy' : y' = m - x' := by omega
      have hge : w₀ ≤ x' := hle x' (by rw [← hy']; exact hp')
      have hle' : x' ≤ w₀ := by
        by_contra hlt
        have h := hcomp (x' - w₀) (by omega) (by omega)
        rw [show x' - (x' - w₀) = w₀ by omega, show y' + (x' - w₀) = m - w₀ by omega] at h
        exact h hw₀
      have hx' : x' = w₀ := le_antisymm hle' hge
      rw [hx', hy', hx']

end OMA.R_oeis_a264904_R1
