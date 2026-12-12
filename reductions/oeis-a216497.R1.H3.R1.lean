import OMAReductions.R_oeis_a216497_R1

/-!
A descending five-term prime progression with largest term greater than 20
has common difference divisible by 30, unless its smallest term is 5.
In the latter case the common difference is forced and the largest term
is congruent to 5 modulo 24. The hypotheses ask for progressions with
difference divisible by 30 precisely where this exceptional progression
is unavailable. A finite sieve checks the boundary prime 100291.
-/

namespace OMA.R_oeis_a216497_R1_H3_R1

/-- A progression for primes outside the residue class allowing smallest term 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 100291 < p → p % 24 ≠ 5 →
    ∃ t : ℕ, 0 < t ∧ 120 * t < p ∧ (p - 30 * t).Prime ∧
      (p - 60 * t).Prime ∧ (p - 90 * t).Prime ∧ (p - 120 * t).Prime

/-- A progression in the exceptional residue class when its unique candidate through 5 fails. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100291 < p → p % 24 = 5 →
    ¬ ((p - (p - 5) / 4).Prime ∧ (p - 2 * ((p - 5) / 4)).Prime ∧
      (p - 3 * ((p - 5) / 4)).Prime) →
    ∃ t : ℕ, 0 < t ∧ 120 * t < p ∧ (p - 30 * t).Prime ∧
      (p - 60 * t).Prime ∧ (p - 90 * t).Prime ∧ (p - 120 * t).Prime

open OMA.S_oeis_a216497

private theorem difference_sieve {p d : ℕ} (hp : p.Prime) (hpbig : 20 < p)
    (hbound : 4 * d < p) (h₁ : (p - d).Prime) (h₂ : (p - 2 * d).Prime)
    (h₃ : (p - 3 * d).Prime) (h₄ : (p - 4 * d).Prime) :
    30 ∣ d ∨ (p - 4 * d = 5 ∧ p % 24 = 5) := by
  have hlarge : 5 < p - 3 * d := by omega
  have hn₂ : p % 2 ≠ 0 := by
    intro h
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 2)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hn₃ : p % 3 ≠ 0 := by
    intro h
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 3)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hn₅ : p % 5 ≠ 0 := by
    intro h
    have he := (Nat.dvd_prime_two_le hp (by decide : 2 ≤ 5)).mp
      (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  have hd₂ : 2 ∣ d := by
    by_contra h
    have hd : d % 2 ≠ 0 := fun he => h (Nat.dvd_iff_mod_eq_zero.mpr he)
    exact (Nat.not_prime_of_dvd_of_lt (m := 2) (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      (by decide) (by omega)) h₁
  have hd₃ : 3 ∣ d := by
    by_contra h
    have hd : d % 3 ≠ 0 := fun he => h (Nat.dvd_iff_mod_eq_zero.mpr he)
    have hh : (p - d) % 3 = 0 ∨ (p - 2 * d) % 3 = 0 := by
      have hp_upper := Nat.mod_lt p (by decide : 0 < 3)
      have hd_upper := Nat.mod_lt d (by decide : 0 < 3)
      interval_cases hp_mod : p % 3 <;> interval_cases hd_mod : d % 3 <;> omega
    rcases hh with he | he
    · exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) (by decide)
        (by omega)) h₁
    · exact (Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he) (by decide)
        (by omega)) h₂
  have hd₆ : 6 ∣ d := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd₂ hd₃
  by_cases hd₅ : 5 ∣ d
  · exact Or.inl ((by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd hd₆ hd₅)
  have hd : d % 5 ≠ 0 := fun he => hd₅ (Nat.dvd_iff_mod_eq_zero.mpr he)
  have hh : (p - d) % 5 = 0 ∨ (p - 2 * d) % 5 = 0 ∨
      (p - 3 * d) % 5 = 0 ∨ (p - 4 * d) % 5 = 0 := by
    have hp_upper := Nat.mod_lt p (by decide : 0 < 5)
    have hd_upper := Nat.mod_lt d (by decide : 0 < 5)
    interval_cases hp_mod : p % 5 <;> interval_cases hd_mod : d % 5 <;> omega
  rcases hh with he | he | he | he
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he)
      (by decide) (by omega)) h₁)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he)
      (by decide) (by omega)) h₂)
  · exact False.elim ((Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr he)
      (by decide) (by omega)) h₃)
  · have hlast := ((Nat.dvd_prime_two_le h₄ (by decide : 2 ≤ 5)).mp
        (Nat.dvd_iff_mod_eq_zero.mpr he)).symm
    exact Or.inr ⟨hlast, by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem boundary_certificate :
    (List.range 27).all (fun block => (List.range 32).all (fun offset =>
      let t := 32 * block + offset
      (t == 0) || decide (100291 ≤ 120 * t) ||
        [100291 - 30 * t, 100291 - 60 * t, 100291 - 90 * t, 100291 - 120 * t].any
          (fun n => [7, 11, 13, 19, 17, 23, 29, 31, 37, 41, 47, 61, 59, 67, 71, 89, 113,
            149, 73, 131, 163, 97, 107, 109, 127, 211, 257].any
              (fun q => decide (2 ≤ q ∧ q < n) && n % q == 0)))) = true := by
  rfl

private theorem boundary : 100291 ∈ S := by
  have hp : Nat.Prime 100291 := by norm_num
  refine ⟨hp, ?_⟩
  rintro ⟨d, hdpos, hlt, h₁, h₂, h₃, h₄⟩
  rcases difference_sieve hp (by decide) hlt h₁ h₂ h₃ h₄ with hd | ⟨_, he⟩
  · obtain ⟨t, rfl⟩ := hd
    have hblock := List.mem_range.mpr (show t / 32 < 27 by omega)
    have hoffset := List.mem_range.mpr (Nat.mod_lt t (by decide : 0 < 32))
    have hne : t ≠ 0 := by omega
    have h := List.all_eq_true.mp (List.all_eq_true.mp boundary_certificate _ hblock) _ hoffset
    dsimp only at h
    rw [show 32 * (t / 32) + t % 32 = t by omega] at h
    simp [show 2 * (30 * t) = 60 * t by omega, show 3 * (30 * t) = 90 * t by omega,
      show 4 * (30 * t) = 120 * t by omega] at h₁ h₂ h₃ h₄
    simp only [hne, beq_iff_eq, decide_eq_true_eq,
      show ¬ 100291 ≤ 120 * t by omega, Bool.or_eq_true, false_or] at h
    obtain ⟨n, hn, htrial⟩ := List.any_eq_true.mp h
    obtain ⟨q, _, hdiv⟩ := List.any_eq_true.mp htrial
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
    have hnprime : n.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_iff_mod_eq_zero.mpr hdiv.2)
      hdiv.1.1 hdiv.1.2 hnprime
  · omega

private theorem regular_progression {p : ℕ} (hp : p ∈ S)
    (h : ∃ t : ℕ, 0 < t ∧ 120 * t < p ∧ (p - 30 * t).Prime ∧
      (p - 60 * t).Prime ∧ (p - 90 * t).Prime ∧ (p - 120 * t).Prime) : False := by
  obtain ⟨t, ht, hlt, h₁, h₂, h₃, h₄⟩ := h
  apply hp.2
  refine ⟨30 * t, by omega, by omega, h₁, ?_, ?_, ?_⟩
  · simpa only [show 2 * (30 * t) = 60 * t by omega] using h₂
  · simpa only [show 3 * (30 * t) = 90 * t by omega] using h₃
  · simpa only [show 4 * (30 * t) = 120 * t by omega] using h₄

theorem main : H1 → H2 → OMA.R_oeis_a216497_R1.H3 := by
  intro h₁ h₂
  refine ⟨boundary, ?_⟩
  intro p hp
  by_contra! hlarge
  by_cases hres : p % 24 = 5
  · by_cases he : (p - (p - 5) / 4).Prime ∧ (p - 2 * ((p - 5) / 4)).Prime ∧
        (p - 3 * ((p - 5) / 4)).Prime
    · apply hp.2
      refine ⟨(p - 5) / 4, by omega, by omega, he.1, he.2.1, he.2.2, ?_⟩
      rw [show p - 4 * ((p - 5) / 4) = 5 by omega]
      decide
    · exact regular_progression hp (h₂ p hp.1 hlarge hres he)
  · exact regular_progression hp (h₁ p hp.1 hlarge hres)

end OMA.R_oeis_a216497_R1_H3_R1
