import OMAStatements.S_mo_472643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ hp hp5 hℓprime hℓ2 hcop habc
  obtain ⟨hab, hac, hbc⟩ := hcop
  have hc : c ^ p = -(a ^ p + b ^ p) := by linarith
  have hΔ : (OMA.S_mo_472643.freyCurve a b p).Δ
      = 16 * (a ^ p) ^ 2 * (b ^ p) ^ 2 * (c ^ p) ^ 2 := by
    simp only [OMA.S_mo_472643.freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hc]; ring
  have hc4 : (OMA.S_mo_472643.freyCurve a b p).c₄
      = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp only [OMA.S_mo_472643.freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have hℓ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓprime
  have h2 : ¬ (ℓ : ℤ) ∣ 2 := by
    intro h
    have h' : ℓ ∣ 2 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓprime Nat.prime_two).mp h')
  have h16 : ¬ (ℓ : ℤ) ∣ 16 := by
    intro h
    have e : (16 : ℤ) = 2 ^ 4 := by norm_num
    rw [e] at h
    exact h2 (hℓ.dvd_of_dvd_pow h)
  have hp0 : p ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · intro hn hd
    rw [hΔ] at hd
    have ha : ¬ (ℓ : ℤ) ∣ a := fun h => hn (Dvd.dvd.mul_right (Dvd.dvd.mul_right h b) c)
    have hb : ¬ (ℓ : ℤ) ∣ b := fun h => hn (Dvd.dvd.mul_right (Dvd.dvd.mul_left h a) c)
    have hc' : ¬ (ℓ : ℤ) ∣ c := fun h => hn (Dvd.dvd.mul_left h (a * b))
    rcases hℓ.dvd_mul.mp hd with h | h
    · rcases hℓ.dvd_mul.mp h with h | h
      · rcases hℓ.dvd_mul.mp h with h | h
        · exact h16 h
        · exact ha (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow h))
      · exact hb (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow h))
    · exact hc' (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow h))
  · intro hd h4
    rw [hc4] at h4
    have hq : (ℓ : ℤ) ∣ (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 := by
      rcases hℓ.dvd_mul.mp h4 with h | h
      · exact absurd h h16
      · exact h
    have key : ∀ x y : ℤ, IsCoprime x y → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False := by
      intro x y hxy hx hy
      exact hℓ.not_unit (hxy.isUnit_of_dvd' hx hy)
    rcases hℓ.dvd_mul.mp hd with h | h
    · rcases hℓ.dvd_mul.mp h with h | h
      · -- ℓ ∣ a
        have hA : (ℓ : ℤ) ∣ a ^ p := dvd_pow h hp0
        have hB2 : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
          have hs := dvd_sub hq (Dvd.dvd.mul_right hA (a ^ p + b ^ p))
          have e : (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 - a ^ p * (a ^ p + b ^ p)
              = (b ^ p) ^ 2 := by ring
          rwa [e] at hs
        exact key a b hab h (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow hB2))
      · -- ℓ ∣ b
        have hB : (ℓ : ℤ) ∣ b ^ p := dvd_pow h hp0
        have hA2 : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
          have hs := dvd_sub hq (Dvd.dvd.mul_right hB (a ^ p + b ^ p))
          have e : (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 - b ^ p * (a ^ p + b ^ p)
              = (a ^ p) ^ 2 := by ring
          rwa [e] at hs
        exact key a b hab (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow hA2)) h
    · -- ℓ ∣ c
      have hC : (ℓ : ℤ) ∣ c ^ p := dvd_pow h hp0
      have hAB : (ℓ : ℤ) ∣ a ^ p + b ^ p := by
        have e : a ^ p + b ^ p = -(c ^ p) := by linarith
        rw [e]
        exact (dvd_neg).mpr hC
      have hA2 : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
        have hs := dvd_sub hq (Dvd.dvd.mul_right hAB (b ^ p))
        have e : (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 - (a ^ p + b ^ p) * b ^ p
            = (a ^ p) ^ 2 := by ring
        rwa [e] at hs
      exact key a c hac (hℓ.dvd_of_dvd_pow (hℓ.dvd_of_dvd_pow hA2)) h
