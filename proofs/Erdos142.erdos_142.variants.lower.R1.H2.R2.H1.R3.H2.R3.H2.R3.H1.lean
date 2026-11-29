import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3
import Mathlib


namespace OMA.ZModMaster

open Erdos142 Finset

theorem zmod_card_le_r : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k m hk hm E hfree
  haveI : NeZero m := ⟨by omega⟩
  let f : ZMod m → ℕ := fun x => x.val + 1
  have hf_inj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    exact ZMod.val_injective m (by omega)
  let S : Finset ℕ := E.image f
  have hS_sub : S ⊆ Finset.Icc 1 m := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ZMod.val_lt x⟩
  have hS_free : (S : Set ℕ).IsAPOfLengthFree (k : ℕ∞) := by
    rintro T hT ⟨a, d, hcard, hTeq⟩
    rw [ENat.card_coe_set_eq] at hcard
    by_contra hnot
    have hd0 : d ≠ 0 := by
      intro hd
      have hTsub : T ⊆ {a} := by
        intro x hx
        rw [hTeq] at hx
        obtain ⟨i, _, rfl⟩ := hx
        simp [hd]
      have hle1 : T.encard ≤ 1 := (Set.encard_le_encard hTsub).trans (by simp)
      rw [hcard] at hle1
      have : k ≤ 1 := by exact_mod_cast hle1
      omega
    have hmem_S : ∀ i : ℕ, i < k → a + i * d ∈ S := by
      intro i hi
      have hmemT : a + i * d ∈ T := by
        rw [hTeq]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      exact Finset.mem_coe.mp (hT hmemT)
    have h0I := Finset.mem_Icc.mp (hS_sub (hmem_S 0 (by omega)))
    have h1I := Finset.mem_Icc.mp (hS_sub (hmem_S 1 (by omega)))
    have ha1 : 1 ≤ a := by simpa using h0I.1
    have hdm : d < m := by
      have h1le : a + d ≤ m := by simpa using h1I.2
      omega
    have hd_zmod : (d : ZMod m) ≠ 0 := by
      intro hz
      have hmd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp hz
      have := Nat.le_of_dvd (by omega) hmd
      omega
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod m), (d : ZMod m), hd_zmod, fun i hi => ?_⟩
    obtain ⟨x, hxE, hxf⟩ := Finset.mem_image.mp (hmem_S i hi)
    have hval_eq : x.val = (a - 1) + i * d := by
      dsimp only [f] at hxf
      omega
    have hcast : ((a - 1 : ℕ) : ZMod m) + (i : ZMod m) * (d : ZMod m) = x := by
      have : ((a - 1 : ℕ) : ZMod m) + (i : ZMod m) * (d : ZMod m) = ((x.val : ℕ) : ZMod m) := by
        rw [hval_eq]; push_cast; ring
      rw [this, ZMod.natCast_zmod_val]
    rw [hcast]
    exact hxE
  have hle : S.card ≤ r k m := by
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨S, hS_sub, hS_free, rfl⟩
    refine ⟨m, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    simpa using Finset.card_le_card hU
  rw [Finset.card_image_of_injective E hf_inj] at hle
  exact hle

end OMA.ZModMaster


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H2_R3.H1 := OMA.ZModMaster.zmod_card_le_r
