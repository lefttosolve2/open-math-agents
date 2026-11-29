import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R2.H2.R1.H1

Credit: @DPS0340
-/

namespace W16P_variantslowerR2H1R2H3R1H1R2H2R1H1

theorem sol : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R1.H1 := by
  intro k N p hk hp S hS hfree
  haveI : NeZero p := ⟨by omega⟩
  have hS_lt : ∀ x ∈ S, x < p := fun x hx => by
    have := Finset.mem_Icc.mp (hS hx); omega
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' : (x : ZMod p).val = x := ZMod.val_natCast_of_lt (hS_lt x hx)
    have hy' : (y : ZMod p).val = y := ZMod.val_natCast_of_lt (hS_lt y hy)
    rw [← hx', ← hy', hxy]
  refine ⟨S.image (fun x : ℕ => (x : ZMod p)), Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd0, hap⟩
  have hdval_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h => hd0 ((ZMod.val_eq_zero d).mp h))
  have hstep : ∃ (a' d' : ZMod p), 0 < d'.val ∧ 2 * d'.val ≤ p ∧
      ∀ i : ℕ, i < k → a' + (i : ZMod p) * d' ∈ S.image (fun x : ℕ => (x : ZMod p)) := by
    by_cases hhalf : 2 * d.val ≤ p
    · exact ⟨a, d, hdval_pos, hhalf, hap⟩
    · refine ⟨a + ((k - 1 : ℕ) : ZMod p) * d, -d, ?_, ?_, ?_⟩
      · have hnd : -d ≠ 0 := neg_ne_zero.mpr hd0
        exact Nat.pos_of_ne_zero (fun h => hnd ((ZMod.val_eq_zero (-d)).mp h))
      · have hneg : (-d).val = p - d.val := by
          have hsum : (d.val + (-d).val) % p = 0 := by
            rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
          have hpos_neg : 0 < (-d).val :=
            Nat.pos_of_ne_zero (fun h => neg_ne_zero.mpr hd0 ((ZMod.val_eq_zero (-d)).mp h))
          have hlt_d : d.val < p := d.val_lt
          have hlt_nd : (-d).val < p := (-d).val_lt
          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hsum
          rcases c with _ | _ | c
          · omega
          · omega
          · have h2p : 2 * p ≤ d.val + (-d).val := by nlinarith
            omega
        have hdlt : d.val < p := d.val_lt
        omega
      · intro i hi
        have hki : k - 1 - i < k := by omega
        have hmem := hap (k - 1 - i) hki
        have heq : a + ((k - 1 : ℕ) : ZMod p) * d + (i : ZMod p) * (-d)
            = a + ((k - 1 - i : ℕ) : ZMod p) * d := by
          have hle : i ≤ k - 1 := by omega
          rw [Nat.cast_sub hle]; ring
        rw [heq]; exact hmem
  obtain ⟨a', d', hd'_pos, hd'_half, hap'⟩ := hstep
  have hval_mem : ∀ i : ℕ, i < k → (a' + (i : ZMod p) * d').val ∈ S := by
    intro i hi
    obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp (hap' i hi)
    rw [← hxeq, ZMod.val_natCast_of_lt (hS_lt x hxS)]
    exact hxS
  have hlin : ∀ i : ℕ, i < k → (a' + (i : ZMod p) * d').val = a'.val + i * d'.val := by
    intro i hi
    induction i with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < k := by omega
      have hxm_mem : (a' + (m : ZMod p) * d').val ∈ S := hval_mem m hm_lt
      have hxm_le : (a' + (m : ZMod p) * d').val ≤ N := (Finset.mem_Icc.mp (hS hxm_mem)).2
      have hsum_lt : (a' + (m : ZMod p) * d').val + d'.val < p := by omega
      have hcast : a' + ((m + 1 : ℕ) : ZMod p) * d' = (a' + (m : ZMod p) * d') + d' := by
        push_cast; ring
      rw [hcast, ZMod.val_add, Nat.mod_eq_of_lt hsum_lt, ih hm_lt]
      ring
  apply hfree
  refine ⟨a'.val, d'.val, hd'_pos, fun i hi => ?_⟩
  rw [← hlin i hi]
  exact hval_mem i hi

end W16P_variantslowerR2H1R2H3R1H1R2H2R1H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R2_H2_R1.H1 :=
  W16P_variantslowerR2H1R2H3R1H1R2H2R1H1.sol
