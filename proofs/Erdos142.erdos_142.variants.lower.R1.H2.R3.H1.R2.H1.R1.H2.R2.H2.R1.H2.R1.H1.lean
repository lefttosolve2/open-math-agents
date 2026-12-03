import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Tactic.NormNum

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro k p hk hp E hfree
  classical
  haveI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let S := E.image (fun z => z.val + 1)
  have hSsub : S ⊆ Icc 1 p := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    have := ZMod.val_lt z
    simp only [mem_Icc]
    omega
  have hScard : S.card = E.card := by
    apply card_image_of_injective
    intro x y hxy
    apply ZMod.val_injective
    change x.val + 1 = y.val + 1 at hxy
    omega
  have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro T hTS hT
    exfalso
    obtain ⟨a, d, hcard, hshape⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ S := by
      apply hTS
      rw [hshape]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have ha := hSsub (hmem 0 (by omega))
    have had := hSsub (hmem 1 (by omega))
    simp only [mem_Icc, zero_mul, add_zero, one_mul] at ha had
    have hdpos : 0 < d := by
      by_contra hn
      have hd : d = 0 := by omega
      have hsingle : T ⊆ {a} := by
        intro x hx
        rw [hshape] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        simp [hd]
      have hle := Set.encard_mono hsingle
      change ENat.card T ≤ ENat.card ({a} : Set ℕ) at hle
      rw [hcard] at hle
      have hgt : (1 : ℕ∞) < k := by exact_mod_cast (show 1 < k by omega)
      exact (not_le_of_gt hgt) (by simpa using hle)
    have hdlt : d < p := by omega
    have hdmod : (d : ZMod p) ≠ 0 := by
      intro hd
      have hdiv : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hd
      exact (not_le_of_gt hdlt) (Nat.le_of_dvd hdpos hdiv)
    apply hfree
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hdmod, ?_⟩
    intro i hi
    obtain ⟨z, hz, hzeq⟩ := mem_image.mp (hmem i hi)
    have hnat : a - 1 + i * d = z.val := by omega
    have heq : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = z := by
      calc
        _ = ((a - 1 + i * d : ℕ) : ZMod p) := by simp
        _ = (z.val : ZMod p) := congrArg (fun j : ℕ => (j : ZMod p)) hnat
        _ = z := ZMod.natCast_zmod_val z
    simpa only [heq] using hz
  rw [← hScard]
  change S.card ≤ sSup {Finset.card U | (U : Finset ℕ) (_ : U ⊆ Icc 1 p)
    (_ : (U : Set ℕ).IsAPOfLengthFree k)}
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro n ⟨U, hU, hfreeU, rfl⟩
    exact (card_le_card hU).trans_eq (by simp)
  · exact ⟨S, hSsub, hSfree, rfl⟩

