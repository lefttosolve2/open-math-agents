import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1
import Mathlib

-- Proof of Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R1.H2.R1.H2.R1.H1
-- Credit: @TheBarLab

/-!
# Proof of No-Wraparound Bertrand Prime Embedding (`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R5.H2.R1.H2.R1.H2.R1.H1`)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H1Helper

open Finset
open scoped Classical

lemma nat_cast_injOn_Icc {p N : ℕ} (hp : N < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 N : Set ℕ) := by
  have : NeZero p := ⟨by omega⟩
  intro x hx y hy heq
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hx)).2 hp
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hy)).2 hp
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hval
  exact hval

theorem zmod_embed_ap_free : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1.H1 := by
  intro k N hk hN S hSIcc hfree
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * k * N) (Nat.mul_ne_zero (by omega) (by omega))
  have : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  let E : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (S : Set ℕ) :=
    (nat_cast_injOn_Icc hNp).mono (Finset.coe_subset.mpr hSIcc)
  refine ⟨p, hp, hlt, by linarith, E, Finset.card_image_of_injOn hinj, ?_⟩
  intro a d hd
  by_contra hall
  push Not at hall
  have hex : ∀ j : Fin k, ∃ x ∈ S, (x : ZMod p) = a + (j.val : ZMod p) * d := fun j => by
    obtain ⟨x, hxS, hxeq⟩ := Finset.mem_image.mp (hall j)
    exact ⟨x, hxS, hxeq⟩
  choose x hxS hxeq using hex
  let j0 : Fin k := ⟨0, by omega⟩
  let j1 : Fin k := ⟨1, by omega⟩
  have hx0_le : x j0 ≤ N := (Finset.mem_Icc.mp (hSIcc (hxS j0))).2
  have hx1_le : x j1 ≤ N := (Finset.mem_Icc.mp (hSIcc (hxS j1))).2
  have h0eq : (x j0 : ZMod p) = a := by simpa [j0] using hxeq j0
  have h1eq : (x j1 : ZMod p) = a + d := by simpa [j1] using hxeq j1
  have hne01 : x j0 ≠ x j1 := by
    intro h
    have hcast : (x j0 : ZMod p) = (x j1 : ZMod p) := congrArg Nat.cast h
    rw [h0eq, h1eq] at hcast
    exact hd (by linear_combination -hcast)
  rcases Nat.lt_or_gt_of_ne hne01 with hlt01 | hgt01
  · let step := x j1 - x j0
    have hstep_pos : 0 < step := by omega
    have hstep_le : step ≤ N := by omega
    have hstep_cast : (step : ZMod p) = d := by
      have hadd : x j0 + step = x j1 := by omega
      have hcast : (x j0 : ZMod p) + (step : ZMod p) = (x j1 : ZMod p) := by
        rw [← Nat.cast_add, hadd]
      rw [h0eq, h1eq] at hcast
      linear_combination hcast
    obtain ⟨j, hj⟩ := hfree (x j0) step hstep_pos
    apply hj
    have hsum_lt : x j0 + j.val * step < p := by
      have hm : j.val * step ≤ k * N := Nat.mul_le_mul j.isLt.le hstep_le
      nlinarith
    have hxj_lt : x j < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hSIcc (hxS j))).2 hNp
    have hcast_eq : ((x j0 + j.val * step : ℕ) : ZMod p) = (x j : ZMod p) := by
      push_cast; rw [h0eq, hstep_cast, hxeq j]
    have hval := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt hxj_lt] at hval
    rw [hval]
    exact hxS j
  · let step := x j0 - x j1
    have hstep_pos : 0 < step := by omega
    have hstep_le : step ≤ N := by omega
    have hstep_cast : (step : ZMod p) = -d := by
      have hadd : x j1 + step = x j0 := by omega
      have hcast : (x j1 : ZMod p) + (step : ZMod p) = (x j0 : ZMod p) := by
        rw [← Nat.cast_add, hadd]
      rw [h0eq, h1eq] at hcast
      linear_combination hcast
    let jk : Fin k := ⟨k - 1, by omega⟩
    have hxk_le : x jk ≤ N := (Finset.mem_Icc.mp (hSIcc (hxS jk))).2
    obtain ⟨j, hj⟩ := hfree (x jk) step hstep_pos
    apply hj
    let r : Fin k := ⟨k - 1 - j.val, by omega⟩
    have hsum_lt : x jk + j.val * step < p := by
      have hm : j.val * step ≤ k * N := Nat.mul_le_mul j.isLt.le hstep_le
      nlinarith
    have hxr_lt : x r < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hSIcc (hxS r))).2 hNp
    have hcast_eq : ((x jk + j.val * step : ℕ) : ZMod p) = (x r : ZMod p) := by
      push_cast; rw [hxeq jk, hxeq r, hstep_cast]
      have hr_cast : ((r.val : ℕ) : ZMod p) + (j.val : ZMod p) = ((jk.val : ℕ) : ZMod p) := by
        have hnat : r.val + j.val = jk.val := by dsimp [r, jk]; omega
        rw [← Nat.cast_add, hnat]
      linear_combination -d * hr_cast
    have hval := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt,
      Nat.mod_eq_of_lt hxr_lt] at hval
    rw [hval]
    exact hxS r

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R1_H2_R1_H2_R1_H1Helper.zmod_embed_ap_free
