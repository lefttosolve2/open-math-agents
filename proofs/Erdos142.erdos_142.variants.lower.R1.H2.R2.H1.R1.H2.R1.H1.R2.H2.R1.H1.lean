import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H2.R1.H1.R2.H2.R1.H1
-/

namespace OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1_H1

open Erdos142

private lemma main_proof : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨by omega⟩
  let lift : ZMod p → ℕ := fun x => x.val + 1
  have hlift_inj : Function.Injective lift := by
    intro x y hxy
    exact ZMod.val_injective p (by dsimp [lift] at hxy; omega)
  let S : Finset ℕ := E.image lift
  have hS_card : S.card = E.card := Finset.card_image_of_injective E hlift_inj
  have hS_sub : S ⊆ Finset.Icc 1 p := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    dsimp [lift]
    exact Finset.mem_Icc.mpr ⟨by omega, by have := ZMod.val_lt x; omega⟩
  have hS_free : (S : Set ℕ).IsAPOfLengthFree k := by
    intro s hs hlen
    rcases hlen with ⟨a, d, hcard, heq⟩
    have hd_pos : 0 < d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      have hs_eq : s = {a} := by
        rw [heq]
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hd_eq, smul_zero, add_zero]
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [hs_eq] at hcard
      have h1 : ENat.card ({a} : Set ℕ) = 1 := by simp
      rw [h1] at hcard
      have hk1 : (1 : ℕ) = k := Nat.cast_injective (R := ℕ∞) (by simpa using hcard)
      omega
    have hmem : ∀ i < k, a + i * d ∈ S := by
      intro i hi
      have hsi : a + i * d ∈ s := by
        rw [heq]
        exact ⟨i, by exact_mod_cast hi, by simp⟩
      exact Finset.mem_coe.mp (hs hsi)
    have ha_ge : 1 ≤ a := (Finset.mem_Icc.mp (hS_sub (by simpa using hmem 0 (by omega)))).1
    have hlast_le : a + (k - 1) * d ≤ p :=
      (Finset.mem_Icc.mp (hS_sub (hmem (k - 1) (by omega)))).2
    have hd_lt_p : d < p := by
      have h1 : 1 * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
      omega
    have hd_ne : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdiv : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd hd_pos hdiv
      omega
    exfalso
    refine hE ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_ne, fun i hi => ?_⟩
    rcases Finset.mem_image.mp (hmem i hi) with ⟨x, hxE, hxeq⟩
    have hval : x.val = (a - 1) + i * d := by dsimp [lift] at hxeq; omega
    have hcast : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have : ((a - 1 + i * d : ℕ) : ZMod p) = (x.val : ZMod p) := by rw [hval]
      rw [ZMod.natCast_zmod_val] at this
      simpa [Nat.cast_add, Nat.cast_mul] using this
    rwa [hcast]
  have hle : S.card ≤ Erdos142.r k p := by
    rcases k with _ | _ | k'
    · omega
    · omega
    · unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
      apply le_csSup
      · refine ⟨p, ?_⟩
        rintro _ ⟨T, hT, _, rfl⟩
        exact (Finset.card_le_card hT).trans (by simp)
      · exact ⟨S, hS_sub, hS_free, rfl⟩
  omega

end OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1.H1 := OMA.Proof_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R1_H1_R2_H2_R1_H1.main_proof
