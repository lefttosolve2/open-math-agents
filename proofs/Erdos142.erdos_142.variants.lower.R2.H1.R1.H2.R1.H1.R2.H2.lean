import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2
import Mathlib

-- Pre-verified proof of PR #37554 H2 (Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R2.H2)
-- Credit: @DPS0340

theorem test_37554_H2 :
    ∀ (k N p : ℕ), 2 ≤ k → 2 * N < p → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (fun n : ℕ ↦ (n : ZMod p))) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  intro k N p hk hp S hS
  rintro ⟨a, d, hd, hAP⟩
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have hlift : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hxS, hx⟩ := Finset.mem_image.mp (hAP i hi)
    exact ⟨x, hxS, hx⟩
  choose x hxS hxeq using hlift
  have hx_le : ∀ i (hi : i < k), x i hi ≤ N := fun i hi => (Finset.mem_Icc.mp (hS (hxS i hi))).2
  have hstep : ∀ i (hi : i + 2 < k), x i (by omega) + x (i + 2) hi = 2 * x (i + 1) (by omega) := by
    intro i hi
    have hmod : ((x i (by omega) + x (i + 2) hi : ℕ) : ZMod p) =
        ((2 * x (i + 1) (by omega) : ℕ) : ZMod p) := by
      push_cast
      rw [hxeq i (by omega), hxeq (i + 2) hi, hxeq (i + 1) (by omega)]
      push_cast
      ring
    have h1 : x i (by omega) + x (i + 2) hi < p := by
      have := hx_le i (by omega); have := hx_le (i + 2) hi; omega
    have h2 : 2 * x (i + 1) (by omega) < p := by
      have := hx_le (i + 1) (by omega); omega
    have hv := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    exact hv
  have hne01 : x 0 (by omega) ≠ x 1 (by omega) := by
    intro heq
    have h1 := hxeq 0 (by omega)
    have h2 := hxeq 1 (by omega)
    rw [heq] at h1
    have : (a : ZMod p) = a + d := by simpa using h1.symm.trans h2
    exact hd (by linear_combination -this)
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · let step := x 1 (by omega) - x 0 (by omega)
    have hform : ∀ i (hi : i < k), x i hi = x 0 (by omega) + i * step := by
      intro i hi
      induction i using Nat.strong_induction_on with
      | h m ih =>
        rcases m with _ | m'
        · simp
        · rcases m' with _ | m''
          · dsimp [step]; omega
          · have h0 := ih m'' (by omega) (by omega)
            have h1 := ih (m'' + 1) (by omega) (by omega)
            have hs := hstep m'' (by omega)
            have hlin : (m'' + 1 + 1) * step + m'' * step = 2 * ((m'' + 1) * step) := by ring
            change x (m'' + 2) hi = x 0 (by omega) + (m'' + 1 + 1) * step
            omega
    refine ⟨x 0 (by omega), step, by dsimp [step]; omega, fun i hi => ?_⟩
    rw [← hform i hi]
    exact hxS i hi
  · let step := x 0 (by omega) - x 1 (by omega)
    have hform : ∀ i (hi : i < k), x i hi + i * step = x 0 (by omega) := by
      intro i hi
      induction i using Nat.strong_induction_on with
      | h m ih =>
        rcases m with _ | m'
        · simp
        · rcases m' with _ | m''
          · dsimp [step]; omega
          · have h0 := ih m'' (by omega) (by omega)
            have h1 := ih (m'' + 1) (by omega) (by omega)
            have hs := hstep m'' (by omega)
            have : (m'' + 1 + 1) * step + m'' * step = 2 * ((m'' + 1) * step) := by ring
            change x (m'' + 2) hi + (m'' + 1 + 1) * step = x 0 (by omega)
            omega
    refine ⟨x (k - 1) (by omega), step, by dsimp [step]; omega, fun i hi => ?_⟩
    have hrev : x (k - 1) (by omega) + i * step = x (k - 1 - i) (by omega) := by
      have hf1 := hform (k - 1) (by omega)
      have hf2 := hform (k - 1 - i) (by omega)
      have : (k - 1 - i) * step + i * step = (k - 1) * step := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [hrev]
    exact hxS (k - 1 - i) (by omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R2.H2 := test_37554_H2
