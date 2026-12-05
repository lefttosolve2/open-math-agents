import OMAStatements.S_mo_472643
import Mathlib

/-!
With A = a^p, B = b^p, C = c^p and A + B + C = 0, the Frey curve has
Δ = 16 (ABC)^2 and c₄ = 16 (A^2 + AB + B^2). An odd prime ℓ does not divide 16.
(1) If ℓ divides Δ it divides ABC, hence one of a, b, c.
(2) If ℓ divides abc and c₄, then ℓ divides two of a, b, c (using
A^2 + AB + B^2 = C^2 - AB), contradicting pairwise coprimality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p ℓ _ hp5 hℓ hℓ2 ⟨hab, hac, hbc⟩ habc
  have hP : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hp0 : p ≠ 0 := by omega
  have hΔ : (OMA.S_mo_472643.freyCurve a b p).Δ = 16 * (a ^ p * b ^ p * c ^ p) ^ 2 := by
    have hc : c ^ p = -(a ^ p + b ^ p) := by linear_combination habc
    rw [hc]
    simp only [OMA.S_mo_472643.freyCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (OMA.S_mo_472643.freyCurve a b p).c₄
      = 16 * ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
    simp only [OMA.S_mo_472643.freyCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄]
    ring
  have h16 : ¬ (ℓ : ℤ) ∣ 16 := by
    intro h
    have h' : ℓ ∣ 2 ^ 4 := by exact_mod_cast h
    exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow h'))
  have cop : ∀ x y : ℤ, IsCoprime x y → (ℓ : ℤ) ∣ x → (ℓ : ℤ) ∣ y → False := by
    intro x y hxy hx hy
    obtain ⟨u, v, huv⟩ := hxy
    apply hP.not_dvd_one
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right hx u) (dvd_mul_of_dvd_right hy v)
  have pw : ∀ x : ℤ, (ℓ : ℤ) ∣ x ^ p → (ℓ : ℤ) ∣ x := fun x h => hP.dvd_of_dvd_pow h
  refine ⟨fun hn hd => ?_, fun hd hc => ?_⟩
  · rw [hΔ] at hd
    rcases hP.dvd_mul.mp hd with h | h
    · exact h16 h
    have h := hP.dvd_of_dvd_pow h
    apply hn
    rcases hP.dvd_mul.mp h with h | h
    · rcases hP.dvd_mul.mp h with h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pw a h) b) c
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pw b h) a) c
    · exact dvd_mul_of_dvd_right (pw c h) _
  · rw [hc4] at hc
    have hq := (hP.dvd_mul.mp hc).resolve_left h16
    rcases hP.dvd_mul.mp hd with h | h
    · rcases hP.dvd_mul.mp h with h | h
      · have hA : (ℓ : ℤ) ∣ a ^ p := dvd_pow h hp0
        have h2 : (ℓ : ℤ) ∣ (b ^ p) ^ 2 := by
          have e : (b ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2)
              - a ^ p * (a ^ p + b ^ p) := by ring
          rw [e]
          exact dvd_sub hq (dvd_mul_of_dvd_left hA (a ^ p + b ^ p))
        exact cop a b hab h (pw b (hP.dvd_of_dvd_pow h2))
      · have hB : (ℓ : ℤ) ∣ b ^ p := dvd_pow h hp0
        have h2 : (ℓ : ℤ) ∣ (a ^ p) ^ 2 := by
          have e : (a ^ p) ^ 2 = ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2)
              - b ^ p * (a ^ p + b ^ p) := by ring
          rw [e]
          exact dvd_sub hq (dvd_mul_of_dvd_left hB (a ^ p + b ^ p))
        exact cop a b hab (pw a (hP.dvd_of_dvd_pow h2)) h
    · have hC : (ℓ : ℤ) ∣ c ^ p := dvd_pow h hp0
      have e : a ^ p * b ^ p = c ^ p * c ^ p - ((a ^ p) ^ 2 + a ^ p * b ^ p + (b ^ p) ^ 2) := by
        linear_combination (a ^ p + b ^ p - c ^ p) * habc
      have hAB : (ℓ : ℤ) ∣ a ^ p * b ^ p := by
        rw [e]
        exact dvd_sub (dvd_mul_of_dvd_left hC _) hq
      rcases hP.dvd_mul.mp hAB with h' | h'
      · exact cop a c hac (pw a h') h
      · exact cop b c hbc (pw b h') h
