import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp _ha h6 hD
  have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hna : ¬ (p : ℤ) ∣ a := fun h => h6 (Dvd.dvd.mul_left h 6)
  have hn2 : ¬ (p : ℤ) ∣ 2 := fun h => h6 (by
    have h63 : (6 : ℤ) * a = 2 * (3 * a) := by ring
    rw [h63]
    exact Dvd.dvd.mul_right h (3 * a))
  have h2a : ¬ (p : ℤ) ∣ 2 * a := fun h => (hP.dvd_or_dvd h).elim hn2 hna
  have h4a : ¬ (p : ℤ) ∣ 4 * a := fun h => by
    have h' : (p : ℤ) ∣ 2 * (2 * a) := by
      have h42 : (2 : ℤ) * (2 * a) = 4 * a := by ring
      rw [h42]
      exact h
    exact (hP.dvd_or_dvd h').elim hn2 h2a
  have hcop : IsCoprime (p : ℤ) (2 * a) := (Prime.coprime_iff_not_dvd hP).mpr h2a
  obtain ⟨v, u, huv⟩ := hcop
  obtain ⟨m, hm⟩ := hD
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = -u * (b + a * r) := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : ℤ, k = (b + a * r) * v := ⟨_, rfl⟩
  have hk : 2 * a * n + b + a * r = (p : ℤ) * k := by
    rw [hn, hkdef]
    linear_combination (-(b + a * r)) * huv
  refine ⟨n, ?_, ?_⟩
  · have h : (p : ℤ) ∣ 4 * a * (a * n ^ 2 + b * n + c) :=
      ⟨(p : ℤ) * k ^ 2 - 2 * k * a * r + m, by
        linear_combination (2 * a * n + b + a * r + (p : ℤ) * k - 2 * a * r) * hk + hm⟩
    exact (hP.dvd_or_dvd h).resolve_left h4a
  · have h : (p : ℤ) ∣ 4 * a * (a * (n + r) ^ 2 + b * (n + r) + c) :=
      ⟨(p : ℤ) * k ^ 2 + 2 * k * a * r + m, by
        linear_combination (2 * a * n + b + a * r + (p : ℤ) * k + 2 * a * r) * hk + hm⟩
    exact (hP.dvd_or_dvd h).resolve_left h4a
