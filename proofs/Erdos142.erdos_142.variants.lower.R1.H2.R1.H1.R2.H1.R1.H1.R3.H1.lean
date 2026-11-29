import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3
import Mathlib

namespace OMAZModLift

open Erdos142

lemma apFree_of_no_ap {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (hno : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A) :
    A.IsAPOfLengthFree k := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  intro T hsub hT
  obtain ⟨a, d, hcard, hterms⟩ := hT
  have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
    rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
  have hd : 0 < d := by
    by_contra! h
    have he : d = 0 := Nat.eq_zero_of_le_zero h
    have hs : T = {a} := by
      apply Set.Subset.antisymm
      · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
      · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
    rw [hs] at hcard
    exact hk'.ne (by simpa using hcard)
  exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

theorem zmod_le_r : ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p := by
  intro k p hk hp E hfree
  haveI : NeZero p := ⟨by omega⟩
  classical
  let S : Finset ℕ := E.image (fun x : ZMod p => x.val + 1)
  have hcard : S.card = E.card := by
    apply Finset.card_image_of_injective
    intro x y hxy
    have hxy' : x.val + 1 = y.val + 1 := hxy
    exact ZMod.val_injective p (by omega)
  have hsub : S ⊆ Finset.Icc 1 p := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    have hx := ZMod.val_lt x
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    apply apFree_of_no_ap (by omega)
    rintro ⟨a, d, hd, hterms⟩
    have h0 := hterms 0 (by omega)
    have h1 := hterms 1 (by omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    have h0' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h0))
    have h1' := Finset.mem_Icc.mp (hsub (Finset.mem_coe.mp h1))
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), ?_, ?_⟩
    · intro hd0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd0
      have hle := Nat.le_of_dvd hd hdvd
      omega
    · intro i hi
      obtain ⟨x, hxE, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hterms i hi))
      have hval : x.val = a - 1 + i * d := by omega
      have hxeq : x = ((a - 1 + i * d : ℕ) : ZMod p) := by
        rw [← hval, ZMod.natCast_zmod_val]
      have he : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
        rw [hxeq]; push_cast; ring
      rw [he]
      exact hxE
  rw [← hcard]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hsub, hSfree, rfl⟩
  refine ⟨p, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

end OMAZModLift

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R1_H1_R3.H1 :=
  OMAZModLift.zmod_le_r
