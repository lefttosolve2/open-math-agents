import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1

-- Proof of Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R6.H2.R1.H1
-- Credit: @TheBarLab

namespace OMA.R_Erdos142_R6_H2_R1_H1Helper

open Erdos142 Finset

lemma nat_cast_injOn_Icc {p N : ℕ} (hp : N < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 N : Set ℕ) := by
  haveI : NeZero p := ⟨by omega⟩
  intro x hx y hy heq
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hx)).2 hp
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_coe.mp hy)).2 hp
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hval
  exact hval

lemma apFree_contradict {S : Finset ℕ} {k a step : ℕ} (hk : 2 ≤ k) (hstep : 0 < step)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (hmem : ∀ j : Fin k, a + j.val * step ∈ S) : False := by
  let f : ℕ → ℕ := fun i => a + i * step
  have hf_inj : Function.Injective f := fun i j h => by
    dsimp [f] at h
    exact Nat.eq_of_mul_eq_mul_right hstep (Nat.add_left_cancel h)
  let T : Finset ℕ := (Finset.range k).image f
  have hTsub : (T : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hmem ⟨i, Finset.mem_range.mp hi⟩)
  have hTcard : ENat.card (T : Set ℕ) = (k : ℕ∞) := by
    rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have hTap : (T : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, step, hTcard, ?_⟩
    ext x
    simp only [T, f, Finset.mem_coe, Finset.mem_image, Finset.mem_range, Set.mem_setOf_eq,
      smul_eq_mul]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by exact_mod_cast hi, rfl⟩
  have hle1 : (k : ℕ∞) ≤ 1 := hfree (T : Set ℕ) hTsub hTap
  have hle1' : k ≤ 1 := by exact_mod_cast hle1
  omega

theorem zmod_embed_ap_free :
    ∀ k N : ℕ, 2 ≤ k → 1 ≤ N →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k →
      ∃ p : ℕ, p.Prime ∧ 2 * k * N < p ∧ p ≤ 4 * k * N ∧
        ∃ E : Finset (ZMod p), E.card = S.card ∧
          ∀ a d : ZMod p, d ≠ 0 → ∃ j : Fin k, a + (j.val : ZMod p) * d ∉ E := by
  intro k N hk hN S hSIcc hfree
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * k * N) (Nat.mul_ne_zero (by omega) (by omega))
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hNp : N < p := by nlinarith
  let E : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (S : Set ℕ) :=
    (nat_cast_injOn_Icc hNp).mono (Finset.coe_subset.mpr hSIcc)
  refine ⟨p, hp, hlt, by linarith, E, Finset.card_image_of_injOn hinj, ?_⟩
  intro a d hd
  by_contra hall
  push Not at hall
  have hex : ∀ j : Fin k, ∃ x ∈ S, (x : ZMod p) = a + (j.val : ZMod p) * d := by
    intro j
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
    refine apFree_contradict hk hstep_pos hfree (a := x j0) fun j => ?_
    have hsum_lt : x j0 + j.val * step < p := by
      have hj : j.val ≤ k := j.isLt.le
      have hm : j.val * step ≤ k * N := Nat.mul_le_mul hj hstep_le
      nlinarith
    have hxj_lt : x j < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hSIcc (hxS j))).2 hNp
    have hcast_eq : ((x j0 + j.val * step : ℕ) : ZMod p) = (x j : ZMod p) := by
      push_cast
      rw [h0eq, hstep_cast, hxeq j]
    have hval := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hxj_lt] at hval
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
    refine apFree_contradict hk hstep_pos hfree (a := x jk) fun j => ?_
    let r : Fin k := ⟨k - 1 - j.val, by omega⟩
    have hsum_lt : x jk + j.val * step < p := by
      have hj : j.val ≤ k := j.isLt.le
      have hm : j.val * step ≤ k * N := Nat.mul_le_mul hj hstep_le
      nlinarith
    have hxr_lt : x r < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hSIcc (hxS r))).2 hNp
    have hcast_eq : ((x jk + j.val * step : ℕ) : ZMod p) = (x r : ZMod p) := by
      push_cast
      rw [hxeq jk, hxeq r, hstep_cast]
      have hr_cast : ((r.val : ℕ) : ZMod p) + (j.val : ZMod p) = ((jk.val : ℕ) : ZMod p) := by
        have hnat : r.val + j.val = jk.val := by dsimp [r, jk]; omega
        rw [← Nat.cast_add, hnat]
      linear_combination -d * hr_cast
    have hval := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt hxr_lt] at hval
    rw [hval]
    exact hxS r

end OMA.R_Erdos142_R6_H2_R1_H1Helper

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R6_H2_R1.H1 :=
  OMA.R_Erdos142_R6_H2_R1_H1Helper.zmod_embed_ap_free
