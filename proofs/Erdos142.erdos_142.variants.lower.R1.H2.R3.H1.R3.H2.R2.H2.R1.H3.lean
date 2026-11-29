import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R1
import Mathlib

-- Adapted from radixPalette by @Rexarrior in Erdos142.R2.H1.R1.H2.R2.H1.R2.H2.R1

private theorem lift_radix_palette {m q : ℕ} (hm : 0 < m) (digit : ℕ → Fin q)
    (hstep : ∀ a t : ℕ, digit a = digit (a + t) →
      digit (a + t) = digit (a + 2 * t) → m ∣ t) :
    ∀ k : ℕ, ∃ c : ℕ → Fin (q ^ k), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → m ^ k ∣ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
    intro a t _ _
    simp
  | succ k ih =>
    obtain ⟨tail, htail⟩ := ih
    let c : ℕ → Fin (q ^ (k + 1)) := fun x =>
      ⟨(digit x).val + q * (tail (x / m)).val, by
        rw [pow_succ, Nat.mul_comm (q ^ k) q]
        calc
          _ < q * (tail (x / m)).val + q := by have := (digit x).isLt; omega
          _ = q * ((tail (x / m)).val + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left q (tail (x / m)).isLt⟩
    refine ⟨c, ?_⟩
    have hq : 0 < q := (Nat.zero_le _).trans_lt (digit 0).isLt
    have split {x y : ℕ} (heq : c x = c y) :
        digit x = digit y ∧ tail (x / m) = tail (y / m) := by
      have hv : (digit x).val + q * (tail (x / m)).val =
          (digit y).val + q * (tail (y / m)).val := congrArg Fin.val heq
      have hmod := congrArg (· % q) hv
      have hxy : (digit x).val = (digit y).val := by
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit x).isLt,
          Nat.mod_eq_of_lt (digit y).isLt] using hmod
      rw [hxy] at hv
      exact ⟨Fin.ext hxy, Fin.ext (Nat.mul_left_cancel hq (Nat.add_left_cancel hv))⟩
    intro a t h₁ h₂
    obtain ⟨hd₁, hc₁⟩ := split h₁
    obtain ⟨hd₂, hc₂⟩ := split h₂
    obtain ⟨u, rfl⟩ := hstep a t hd₁ hd₂
    have hmid : (a + m * u) / m = a / m + u := Nat.add_mul_div_left _ _ hm
    have hend : (a + 2 * (m * u)) / m = a / m + 2 * u := by
      rw [show 2 * (m * u) = m * (2 * u) by ring, Nat.add_mul_div_left _ _ hm]
    have hu := htail (a / m) u (by simpa only [hmid] using hc₁)
      (by simpa only [hmid, hend] using hc₂)
    simpa [pow_succ, Nat.mul_comm (m ^ k) m] using Nat.mul_dvd_mul_left m hu

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R1.H3 := by
  let palette : Fin 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]
  have hcyclic : ∀ a t : Fin 12, palette a = palette (a + t) →
      palette (a + t) = palette (a + t + t) → t = 0 := by
    dsimp only [palette]
    decide
  let residue (x : ℕ) : Fin 12 := ⟨x % 12, Nat.mod_lt _ (by decide)⟩
  have hadd (x y : ℕ) : residue (x + y) = residue x + residue y :=
    Fin.ext (Nat.add_mod x y 12)
  apply lift_radix_palette (by decide) (fun x => palette (residue x))
  intro a t h₁ h₂
  change palette (residue a) = palette (residue (a + t)) at h₁
  change palette (residue (a + t)) = palette (residue (a + 2 * t)) at h₂
  rw [hadd] at h₁
  rw [show a + 2 * t = a + t + t by omega, hadd (a + t) t, hadd a t] at h₂
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (hcyclic _ _ h₁ h₂))
