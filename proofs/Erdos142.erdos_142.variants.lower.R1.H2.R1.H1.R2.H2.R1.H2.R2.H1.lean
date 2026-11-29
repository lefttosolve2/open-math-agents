import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R2.H2.R1.H2.R2.H1

Credit: @DPS0340
-/

namespace W14P_variantslowerR1H2R1H1R2H2R1H2R2H1

open Real

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro k N S hk hN hS hcard hfree
  have hk3 : 1 ≤ k := by omega
  obtain ⟨q, hq_prime, hq_gt, hq_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hq4 : q ≤ 4 * N := by omega
  haveI : NeZero q := ⟨hq_prime.ne_zero⟩
  refine ⟨q, hq_prime, hq_gt, hq4, ?_⟩
  dsimp only
  have hS_lt : ∀ x ∈ S, x < q := fun x hx => by
    have := Finset.mem_Icc.mp (hS hx); omega
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod q)) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' : (x : ZMod q).val = x := ZMod.val_natCast_of_lt (hS_lt x hx)
    have hy' : (y : ZMod q).val = y := ZMod.val_natCast_of_lt (hS_lt y hy)
    rw [← hx', ← hy', hxy]
  have hEcard : (S.image (fun x : ℕ => (x : ZMod q))).card = S.card :=
    Finset.card_image_of_injOn hinj
  refine ⟨hEcard, ?_, ?_⟩
  · rintro ⟨a, d, hd0, hap⟩
    have hdval_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
    have hq_odd : q % 2 = 1 := by
      have hq2 : q ≠ 2 := by omega
      obtain ⟨m, hm⟩ := hq_prime.odd_of_ne_two hq2; omega
    have hstep : ∃ (a' d' : ZMod q), 0 < d'.val ∧ 2 * d'.val < q ∧
        ∀ i : ℕ, i < k → a' + (i : ZMod q) * d' ∈ S.image (fun x : ℕ => (x : ZMod q)) := by
      by_cases hhalf : 2 * d.val < q
      · exact ⟨a, d, hdval_pos, hhalf, hap⟩
      · refine ⟨a + ((k - 1 : ℕ) : ZMod q) * d, -d, ?_, ?_, ?_⟩
        · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd0
          exact Nat.pos_of_ne_zero (fun h => hnd ((ZMod.val_eq_zero (-d)).mp h))
        · have hneg : (-d).val = q - d.val := by
            have hsum : (d.val + (-d).val) % q = 0 := by
              rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
            have hpos_neg : 0 < (-d).val :=
              Nat.pos_of_ne_zero (fun h => neg_ne_zero.mpr hd0 ((ZMod.val_eq_zero (-d)).mp h))
            have hlt_d : d.val < q := d.val_lt
            have hlt_nd : (-d).val < q := (-d).val_lt
            obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hsum
            rcases c with _ | _ | c
            · omega
            · omega
            · have h2q : 2 * q ≤ d.val + (-d).val := by nlinarith
              omega
          have hdlt : d.val < q := d.val_lt
          omega
        · intro i hi
          have hki : k - 1 - i < k := by omega
          have hmem := hap (k - 1 - i) hki
          have heq : a + ((k - 1 : ℕ) : ZMod q) * d + (i : ZMod q) * (-d)
              = a + ((k - 1 - i : ℕ) : ZMod q) * d := by
            have hle : i ≤ k - 1 := by omega
            rw [Nat.cast_sub hle]
            ring
          rw [heq]; exact hmem
    obtain ⟨a', d', hd'_pos, hd'_half, hap'⟩ := hstep
    have hval_mem : ∀ i : ℕ, i < k → (a' + (i : ZMod q) * d').val ∈ S := by
      intro i hi
      obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp (hap' i hi)
      rw [← hxeq, ZMod.val_natCast_of_lt (hS_lt x hxS)]
      exact hxS
    have hlin : ∀ i : ℕ, i < k → (a' + (i : ZMod q) * d').val = a'.val + i * d'.val := by
      intro i hi
      induction i with
      | zero => simp
      | succ m ih =>
        have hm_lt : m < k := by omega
        have hxm_mem : (a' + (m : ZMod q) * d').val ∈ S := hval_mem m hm_lt
        have hxm_le : (a' + (m : ZMod q) * d').val ≤ N := (Finset.mem_Icc.mp (hS hxm_mem)).2
        have hsum_lt : (a' + (m : ZMod q) * d').val + d'.val < q := by omega
        have hcast : a' + ((m + 1 : ℕ) : ZMod q) * d' = (a' + (m : ZMod q) * d') + d' := by
          push_cast; ring
        rw [hcast, ZMod.val_add, Nat.mod_eq_of_lt hsum_lt, ih hm_lt]
        ring
    apply hfree
    refine ⟨a'.val, d'.val, hd'_pos, fun i hi => ?_⟩
    rw [← hlin i hi]
    exact hval_mem i hi
  · rw [hEcard]
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
    have h4N_pos : (0 : ℝ) < 4 * (N : ℝ) := by positivity
    have hq_le_R : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hq4
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hq_pos hq_le_R

end W14P_variantslowerR1H2R1H1R2H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H2_R1_H2_R2.H1 :=
  W14P_variantslowerR1H2R1H1R2H2R1H2R2H1.sol
