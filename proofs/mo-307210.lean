import OMAStatements.S_mo_307210
import Mathlib

private theorem smallTot (n : ℕ) (hn : n ≠ 0) (h : n.totient ∣ 2) : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · exact Or.inl h1
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
    have hd : p ∣ n := ⟨k, hk⟩
    have ht := dvd_trans (Nat.totient_dvd_of_dvd hd) h
    rw [Nat.totient_prime hp] at ht
    have hb := Nat.le_of_dvd (by decide : 0 < 2) ht
    have hp2 := hp.two_le
    have he : p = 2 ∨ p = 3 := by omega
    have hk0 : k ≠ 0 := by intro e; simp [e] at hk; contradiction
    have hkn : k < n := by rcases he with rfl | rfl <;> omega
    have hdk : k ∣ n := ⟨p, by simpa [Nat.mul_comm] using hk⟩
    have hs := ih k hkn hk0 (dvd_trans (Nat.totient_dvd_of_dvd hdk) h)
    rcases he with rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      subst n <;> first | decide | exact False.elim ((by decide : ¬ _) h)

theorem OMA.solution : type_of% @OMA.S_mo_307210.main := by
  constructor
  · intro n
    constructor
    · intro h
      have hn : n ≠ 0 := by rintro rfl; contradiction
      have hd : n.totient ∣ 2 := by rw [h]
      rcases smallTot n hn hd with rfl | rfl | rfl | rfl | rfl
      · contradiction
      · contradiction
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> decide
  · intro p q hp hq
    constructor
    · intro h
      have hp' : (0 : ℚ) < p := by exact_mod_cast hp
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      field_simp [ne_of_gt hp', ne_of_gt hq'] at h
      have he : p * q = 2 * (p + q) := by
        exact_mod_cast (show (p : ℚ) * q = 2 * (p + q) by linarith)
      have hp2 : 2 < p := by
        by_contra! hh
        have hh' : p = 1 ∨ p = 2 := by omega
        rcases hh' with rfl | rfl <;> omega
      have hq2 : 2 < q := by
        by_contra! hh
        have hh' : q = 1 ∨ q = 2 := by omega
        rcases hh' with rfl | rfl <;> omega
      have hb : p ≤ 4 ∨ q ≤ 4 := by
        by_contra! hh
        have hmp := Nat.mul_le_mul_left p (show 5 ≤ q by omega)
        have hmq := Nat.mul_le_mul_right q (show 5 ≤ p by omega)
        omega
      rcases hb with hb | hb
      · have hs : p = 3 ∨ p = 4 := by omega
        rcases hs with rfl | rfl <;> omega
      · have hs : q = 3 ∨ q = 4 := by omega
        rcases hs with rfl | rfl <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num