import OMAStatements.S_mo_448684
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448684.main := by
  intro C
  obtain ⟨N, hN⟩ : ∃ N, N = (C + 3).factorial := ⟨_, rfl⟩
  have hN6 : 6 ≤ N := by
    have h1 : (3 : ℕ).factorial ≤ (C + 3).factorial := Nat.factorial_le (by omega)
    have h2 : (3 : ℕ).factorial = 6 := by decide
    omega
  have hex : ∃ q, N + 2 ≤ q ∧ q.Prime := Nat.exists_infinite_primes (N + 2)
  classical
  obtain ⟨q, hqspec, hqmin⟩ : ∃ q, (N + 2 ≤ q ∧ q.Prime) ∧
      ∀ j, N + 2 ≤ j → j.Prime → q ≤ j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j h1 h2 => Nat.find_min' hex ⟨h1, h2⟩⟩
  obtain ⟨p, hp3, hpprime, hple, hpmax⟩ : ∃ p, 3 ≤ p ∧ p.Prime ∧ p ≤ N + 1 ∧
      ∀ j, j ≤ N + 1 → j.Prime → j ≤ p :=
    ⟨Nat.findGreatest (fun m => m.Prime) (N + 1),
     Nat.le_findGreatest (P := fun m => m.Prime) (n := N + 1) (by omega) Nat.prime_three,
     Nat.findGreatest_spec (P := fun m => m.Prime) (n := N + 1) (m := 3) (by omega) Nat.prime_three,
     Nat.findGreatest_le (N + 1),
     fun j h1 h2 => Nat.le_findGreatest (P := fun m => m.Prime) h1 h2⟩
  have hcomp : ∀ k, 2 ≤ k → k ≤ C + 3 → ¬ (N + k).Prime := by
    intro k hk1 hk2 hpr
    have hd : k ∣ N + k := by
      have : k ∣ N := hN ▸ Nat.dvd_factorial (by omega) hk2
      exact Nat.dvd_add this (dvd_refl k)
    rcases hpr.eq_one_or_self_of_dvd k hd with h | h <;> omega
  have hqbig : N + C + 4 ≤ q := by
    by_contra hcon
    obtain ⟨k, hk⟩ : ∃ k, q = N + k := ⟨q - N, by omega⟩
    exact hcomp k (by omega) (by omega) (hk ▸ hqspec.2)
  have hgap : ∀ j, j.Prime → j ≤ p ∨ q ≤ j := by
    intro j hj
    by_cases h : j ≤ N + 1
    · exact Or.inl (hpmax j h hj)
    · exact Or.inr (hqmin j (by omega) hj)
  have hpodd : p % 2 = 1 := by
    by_contra hc
    rcases hpprime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  have hqodd : q % 2 = 1 := by
    by_contra hc
    rcases hqspec.2.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega)) with h | h <;> omega
  refine ⟨(p + q) / 2, ⟨p, q, hpprime, hqspec.2, by omega⟩, ?_⟩
  intro a b ha hb hab
  rw [lt_abs]
  rcases hgap a ha with h1 | h1 <;> rcases hgap b hb with h2 | h2 <;> omega
