import OMAStatements.S_oeis_a337950
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries (coeff coeff_map coeff_mk coeff_mul map)
open OMA.S_oeis_a337950

theorem OMA.solution : type_of% @OMA.S_oeis_a337950.main := fun A hA n k hk => by
  have ctm {m : ℕ} (hnd : ¬ (4 ∣ m)) : ((coeff m thetaF : ℤ) : ZMod 5) = 0 := by
    unfold thetaF; rw [coeff_mk, if_neg fun (h : m = 0) => hnd (h ▸ dvd_zero 4)]
    split_ifs with hsq
    · have hod : Odd (Nat.sqrt m) := Nat.not_even_iff_odd.mp fun ⟨q, hq⟩ => hnd ⟨q ^ 2, by rw [← hsq, hq]; ring⟩
      push_cast; rw [show (4 : ZMod 5) ^ Nat.sqrt m + 1 = 0 by rw [show (4 : ZMod 5) = -1 by decide, hod.neg_one_pow]; decide, mul_zero]
    · simp
  let phi : PowerSeries ℤ →+* PowerSeries (ZMod 5) := map (Int.castRingHom (ZMod 5))
  have hF0 : coeff 0 (phi thetaF) = 1 := by simp [phi, thetaF, coeff_mk]
  have hFz (j : ℕ) (hj : ¬ 4 ∣ j) : coeff j (phi thetaF) = 0 := by simp only [phi, coeff_map, Int.coe_castRingHom]; exact ctm hj
  have hRz (j : ℕ) (hj : ¬ 4 ∣ j) : coeff j (phi (negXDeriv thetaF)) = 0 := by
    simp only [phi, coeff_map, Int.coe_castRingHom, negXDeriv, coeff_mk, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    rw [ctm hj, mul_zero]
  have hmul : phi thetaF * phi A = phi (negXDeriv thetaF) := by rw [← map_mul, hA.2]
  have hcam : ∀ m : ℕ, ¬ (4 ∣ m) → coeff m (phi A) = 0 := fun m => by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hnd
      have hm := congrArg (coeff m) hmul
      rw [hRz m hnd, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i (phi thetaF) * coeff j (phi A),
        Finset.sum_range_succ'] at hm
      simp only [Nat.sub_zero, hF0, one_mul] at hm
      have hpre : ∑ i ∈ Finset.range m, coeff (i + 1) (phi thetaF) * coeff (m - (i + 1)) (phi A) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Finset.mem_range] at hi
          by_cases h4 : 4 ∣ i + 1
          · rw [ih (m - (i + 1)) (by omega) fun h => hnd <| by rw [← show i + 1 + (m - (i + 1)) = m by omega]; exact dvd_add h4 h, mul_zero]
          · rw [hFz (i + 1) h4, zero_mul]
      rwa [hpre, zero_add] at hm
  change coeff (4 * n + k) A ≡ 0 [ZMOD ((5 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_zero]
  simpa [phi] using hcam (4 * n + k) (by rcases hk with rfl | rfl | rfl <;> omega)
