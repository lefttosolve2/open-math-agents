import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Cylonyx

/-!
# Cubic residues on the two input prime supports

After removing the factor 5 from the ramified cofactor, only one term
survives modulo a prime dividing either input. The two surviving
terms give cube conditions in the corresponding prime fields.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem input_cube_constraints {v s t : ℕ} (hcop : (25 * s ^ 3).Coprime v)
    (heq : t ^ 3 =
      v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
        15625 * s ^ 9 * v + 78125 * s ^ 12) :
    (∀ q : ℕ, q.Prime → q ∣ s → ∃ w : ZMod q, w ^ 3 = (v : ZMod q)) ∧
    (∀ q : ℕ, q.Prime → q ∣ v → ∃ w : ZMod q, w ^ 3 = (5 : ZMod q)) := by
  have hsv : s.Coprime v :=
    hcop.coprime_dvd_left ((dvd_pow_self s (by decide : 3 ≠ 0)).mul_left 25)
  have h5v : (5 : ℕ).Coprime v :=
    hcop.coprime_dvd_left ((by decide : (5 : ℕ) ∣ 25).mul_right (s ^ 3))
  constructor
  · intro q hq hqs
    have : Fact q.Prime := ⟨hq⟩
    have hs0 := (ZMod.natCast_eq_zero_iff s q).mpr hqs
    have hv0 : (v : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hq.coprime_iff_not_dvd.mp (hsv.coprime_dvd_left hqs)
    have heqz : (t : ZMod q) ^ 3 = (v : ZMod q) ^ 4 := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod q)) heq
      push_cast at hcast
      simpa [hs0] using hcast
    refine ⟨(t : ZMod q) / v, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hv0), ← pow_succ']
    exact heqz
  · intro q hq hqv
    have : Fact q.Prime := ⟨hq⟩
    have hv0 := (ZMod.natCast_eq_zero_iff v q).mpr hqv
    have hs0 : (s : ZMod q) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hq.coprime_iff_not_dvd.mp (hsv.symm.coprime_dvd_left hqv)
    have h50 : (5 : ZMod q) ≠ 0 := by
      have h5q := hq.coprime_iff_not_dvd.mp (h5v.symm.coprime_dvd_left hqv)
      exact fun h => h5q ((ZMod.natCast_eq_zero_iff 5 q).mp (by exact_mod_cast h))
    have heqz : (t : ZMod q) ^ 3 = 78125 * (s : ZMod q) ^ 12 := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod q)) heq
      push_cast at hcast
      simpa [hv0] using hcast
    refine ⟨(t : ZMod q) / ((5 : ZMod q) ^ 2 * (s : ZMod q) ^ 4), ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 3 (mul_ne_zero (pow_ne_zero 2 h50) (pow_ne_zero 4 hs0)))]
    calc
      (t : ZMod q) ^ 3 = 78125 * (s : ZMod q) ^ 12 := heqz
      _ = 5 * ((5 : ZMod q) ^ 2 * (s : ZMod q) ^ 4) ^ 3 := by ring

/-- The input s is divisible by 3 and v is a cube at its prime factors. -/
def H1 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 0 < t → (25 * s ^ 3).Coprime v → ¬ 5 ∣ t →
    s % 3 = 0 → (v % 9 = 1 ∨ v % 9 = 8) →
    t ^ 3 % 25 = v ^ 4 % 25 → (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 10 = 1 → 11 ≤ t →
    (∀ q : ℕ, q.Prime → q ∣ s → ∃ w : ZMod q, w ^ 3 = (v : ZMod q)) →
    (∀ q : ℕ, q.Prime → q ∣ v → ∃ w : ZMod q, w ^ 3 = (5 : ZMod q)) →
    t ^ 3 ≠ v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12

/-- The other modulo-9 alternatives with the same two cube conditions. -/
def H2 : Prop :=
  ∀ v s t : ℕ, 0 < v → 0 < s → 0 < t → (25 * s ^ 3).Coprime v → ¬ 5 ∣ t →
    s % 3 ≠ 0 → (v % 9 = 3 * s ^ 3 % 9 ∨ (v + s ^ 3) % 9 = 0) →
    t ^ 3 % 25 = v ^ 4 % 25 → (∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1) →
    t % 10 = 1 → 11 ≤ t →
    (∀ q : ℕ, q.Prime → q ∣ s → ∃ w : ZMod q, w ^ 3 = (v : ZMod q)) →
    (∀ q : ℕ, q.Prime → q ∣ v → ∃ w : ZMod q, w ^ 3 = (5 : ZMod q)) →
    t ^ 3 ≠ v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
      15625 * s ^ 9 * v + 78125 * s ^ 12

theorem main : H1 → H2 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 v s t hv hs ht hcop h5 ht9 h25 hpr h10 h11
  dsimp only
  intro heq
  have hnorm : t ^ 3 =
      v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
        15625 * s ^ 9 * v + 78125 * s ^ 12 := by
    symm
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
    calc
      5 * (v ^ 4 + 50 * s ^ 3 * v ^ 3 + 1250 * s ^ 6 * v ^ 2 +
          15625 * s ^ 9 * v + 78125 * s ^ 12) =
        5 * v ^ 4 + (25 * s ^ 3) * (10 * v ^ 3 + 10 * v ^ 2 * (25 * s ^ 3) +
          5 * v * (25 * s ^ 3) ^ 2 + (25 * s ^ 3) ^ 3) := by ring
      _ = 5 * t ^ 3 := heq
  obtain ⟨hvs, h5v⟩ := input_cube_constraints hcop hnorm
  by_cases h3 : s % 3 = 0
  · exact h1 v s t hv hs ht hcop h5 h3 (by simpa [h3] using ht9) h25 hpr h10 h11 hvs h5v hnorm
  · exact h2 v s t hv hs ht hcop h5 h3 (by simpa [h3] using ht9) h25 hpr h10 h11 hvs h5v hnorm

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
