import OMAStatements.S_mo_472643
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ _ _ hℓ hℓ2 hcop hF
  obtain ⟨hab, hac, hbc⟩ := hcop
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hc : c ^ p = -(a ^ p + b ^ p) := by linarith
  -- the odd prime `ℓ` does not divide 16
  have h16 : ¬ (ℓ : ℤ) ∣ 16 := by
    intro h
    have h2 : (ℓ : ℤ) ∣ 2 := by
      have h' : (ℓ : ℤ) ∣ (2 : ℤ) ^ 4 := by norm_num; exact h
      exact hP.dvd_of_dvd_pow h'
    have h3 : ℓ ∣ 2 := by exact_mod_cast h2
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h3)
  have hΔ : (OMA.S_mo_472643.freyCurve a b p).Δ = 16 * (a ^ p) ^ 2 * (b ^ p) ^ 2 * (c ^ p) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, OMA.S_mo_472643.freyCurve]
    rw [hc]
    ring
  have hc4 : (OMA.S_mo_472643.freyCurve a b p).c₄ =
      16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      OMA.S_mo_472643.freyCurve]
    ring
  constructor
  · intro hn hd
    rw [hΔ] at hd
    apply hn
    have hpow : ∀ z : ℤ, (ℓ : ℤ) ∣ (z ^ p) ^ 2 → (ℓ : ℤ) ∣ z := fun z hz =>
      hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow hz)
    rcases hP.dvd_or_dvd hd with h | h
    · rcases hP.dvd_or_dvd h with h | h
      · rcases hP.dvd_or_dvd h with h | h
        · exact absurd h h16
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hpow a h) b) c
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hpow b h) a) c
    · exact Dvd.dvd.mul_left (hpow c h) (a * b)
  · intro hd h4
    rw [hc4] at h4
    have h4' : (ℓ : ℤ) ∣ (a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2 :=
      (hP.dvd_or_dvd h4).resolve_left h16
    have key : ∀ x y : ℤ, IsCoprime x y → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False := fun x y hxy hx hy =>
      hP.not_unit (hxy.isUnit_of_dvd' hx hy)
    rcases hP.dvd_or_dvd hd with h | h
    · rcases hP.dvd_or_dvd h with ha | hb
      · -- ℓ ∣ a, so ℓ ∣ (b^p)^2, so ℓ ∣ b
        have hA : (ℓ : ℤ) ∣ a ^ p := Dvd.dvd.pow ha (by omega)
        have hB : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
          have e : (b ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - a ^ p * (a ^ p + b ^ p) := by ring
          rw [e]
          exact Dvd.dvd.sub h4' (Dvd.dvd.mul_right hA _)
        exact key a b hab ha (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow hB))
      · have hBp : (ℓ : ℤ) ∣ b ^ p := Dvd.dvd.pow hb (by omega)
        have hA : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
          have e : (a ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) - b ^ p * (a ^ p + b ^ p) := by ring
          rw [e]
          exact Dvd.dvd.sub h4' (Dvd.dvd.mul_right hBp _)
        exact key a b hab (hP.dvd_of_dvd_pow (hP.dvd_of_dvd_pow hA)) hb
    · -- ℓ ∣ c, so ℓ ∣ a^p + b^p, so ℓ ∣ a^p * b^p
      have hC : (ℓ : ℤ) ∣ a ^ p + b ^ p := by
        have e : a ^ p + b ^ p = -(c ^ p) := by linarith
        rw [e]
        exact (Dvd.dvd.pow h (by omega)).neg_right
      have hAB : (ℓ : ℤ) ∣ a ^ p * b ^ p := by
        have e : a ^ p * b ^ p = (a ^ p + b ^ p) * (a ^ p + b ^ p) - ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by ring
        rw [e]
        exact Dvd.dvd.sub (Dvd.dvd.mul_right hC _) h4'
      rcases hP.dvd_or_dvd hAB with h1 | h1
      · exact key a c hac (hP.dvd_of_dvd_pow h1) h
      · exact key b c hbc (hP.dvd_of_dvd_pow h1) h
