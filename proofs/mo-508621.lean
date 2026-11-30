import OMAStatements.S_mo_508621
import Mathlib

namespace OMA.P508621

def isPrimeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all (fun d => decide (d < 2 ∨ p < d * d ∨ p % d ≠ 0))

theorem isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h3
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
  · omega
  · subst h
    have := hp.two_le
    nlinarith

theorem check : ∀ p ∈ Finset.range 500, isPrimeB p = true → p ≠ 2 → p ≠ 5 → p ≠ 13 →
    (((∃ x ∈ Finset.range 32, ∃ y ∈ Finset.range 4, x ^ 2 + 65 * y ^ 2 = p) ↔
      (5 ^ (p / 2) % p = 1 ∧ 13 ^ (p / 2) % p = 1 ∧
        ∃ s ∈ Finset.range p, (s ^ 2 + 1) % p = 0 ∧ (4 * s + 7 * p - 7) ^ (p / 2) % p = 1)) ∧
    ∀ s ∈ Finset.range p, (s ^ 2 + 1) % p = 0 → (4 * s + 7 * p - 7) % p ≠ 0) := by
  decide +kernel

theorem sq_iff {p : ℕ} [hp : Fact p.Prime] (a : ℕ) (ha : a % p ≠ 0) :
    IsSquare ((a : ℕ) : ZMod p) ↔ a ^ (p / 2) % p = 1 := by
  have h0 : ((a : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => ha (Nat.mod_eq_zero_of_dvd h)
  rw [ZMod.euler_criterion p h0, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff',
    Nat.one_mod_eq_one.mpr hp.out.one_lt.ne']

theorem root_iff {p : ℕ} (t : ℕ) : (t ^ 2 + 1) % p = 0 ↔ ((t : ZMod p)) ^ 2 = -1 := by
  have : (t ^ 2 + 1) % p = 0 ↔ ((t ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
  rw [this]
  push_cast
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

theorem cast_lin {p : ℕ} (hp : 1 ≤ p) (t : ℕ) :
    ((4 * t + 7 * p - 7 : ℕ) : ZMod p) = -7 + 4 * (t : ZMod p) := by
  have : 7 ≤ 4 * t + 7 * p := by omega
  rw [Nat.cast_sub this]
  push_cast
  rw [ZMod.natCast_self]
  ring

theorem small_mod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) : q % p ≠ 0 := by
  intro h
  have hdvd : p ∣ q := Nat.dvd_of_mod_eq_zero h
  rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h1
  · exact hp.one_lt.ne' h1
  · exact hne h1

end OMA.P508621

open OMA.P508621 in
theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h2 h5 h13
  have := Fact.mk hp
  obtain ⟨hQ, hside⟩ := check p (Finset.mem_range.mpr hlt) (isPrimeB_of_prime hp) h2 h5 h13
  have e5 : IsSquare (5 : ZMod p) ↔ 5 ^ (p / 2) % p = 1 := by
    have := sq_iff (p := p) 5 (small_mod hp (by norm_num) h5)
    simpa using this
  have e13 : IsSquare (13 : ZMod p) ↔ 13 ^ (p / 2) % p = 1 := by
    have := sq_iff (p := p) 13 (small_mod hp (by norm_num) h13)
    simpa using this
  have hp1 : 1 ≤ p := hp.one_lt.le
  have es : (∃ s : ZMod p, s ^ 2 = -1 ∧ IsSquare (-7 + 4 * s)) ↔
      ∃ s ∈ Finset.range p, (s ^ 2 + 1) % p = 0 ∧ (4 * s + 7 * p - 7) ^ (p / 2) % p = 1 := by
    constructor
    · rintro ⟨s, hs, hsq⟩
      have ht : s.val ∈ Finset.range p := Finset.mem_range.mpr (ZMod.val_lt s)
      have hts : ((s.val : ℕ) : ZMod p) = s := ZMod.natCast_zmod_val s
      have hr : (s.val ^ 2 + 1) % p = 0 := by
        rw [root_iff, hts]
        exact hs
      refine ⟨s.val, ht, hr, ?_⟩
      rw [← sq_iff _ (hside s.val ht hr), cast_lin hp1, hts]
      exact hsq
    · rintro ⟨t, ht, hr, hpow⟩
      refine ⟨(t : ZMod p), (root_iff t).mp hr, ?_⟩
      rw [← cast_lin hp1, sq_iff _ (hside t ht hr)]
      exact hpow
  have el : (∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔ ∃ x ∈ Finset.range 32, ∃ y ∈ Finset.range 4, x ^ 2 + 65 * y ^ 2 = p := by
    constructor
    · rintro ⟨x, y, h⟩
      refine ⟨x, Finset.mem_range.mpr ?_, y, Finset.mem_range.mpr ?_, h.symm⟩
      · by_contra hx
        push Not at hx
        nlinarith
      · by_contra hy
        push Not at hy
        nlinarith
    · rintro ⟨x, -, y, -, h⟩
      exact ⟨x, y, h.symm⟩
  rw [el, e5, e13, es]
  exact hQ
