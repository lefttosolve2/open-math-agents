import OMAReductions.R_mo_350448_R1_H2_R1
import Mathlib

/-! For each `z ≠ v` choose `g z` with `g z • u = v` and `g z • v = z`. Then
`(g a * g b) • u = g a • v = a`, so a product of two chosen elements determines its left
factor, and the `d - 1` chosen elements form a Sidon set. Since `|G| ≤ B d (d - 1)` and
`d ≥ 2`, we get `|G| ≤ 2 B (d - 1) ^ 2`, i.e. `√|G| / √(2B) ≤ d - 1 ≤ Sid G`. -/

namespace OMA.Proof_mo_350448_R1_H2_R1_H1

open OMA.S_mo_350448

theorem sid_ge {G : Type} [Group G] [Fintype G] (S : Finset G) (hS : IsSidonSubset S) :
    S.card ≤ Sid G := by
  apply le_csSup
  · refine ⟨Fintype.card G, ?_⟩
    rintro k ⟨T, rfl, -⟩
    exact Finset.card_le_univ T
  · exact ⟨S, rfl, hS⟩

end OMA.Proof_mo_350448_R1_H2_R1_H1

open OMA.S_mo_350448 in
theorem OMA.solution : OMA.R_mo_350448_R1_H2_R1.H1 := by
  intro B hB G X _ _ _ _ u v huv htrans hcard
  classical
  have hch : ∀ z : X, ∃ g : G, z ≠ v → g • u = v ∧ g • v = z := by
    intro z
    by_cases hz : z = v
    · exact ⟨1, fun h => absurd hz h⟩
    · obtain ⟨g, hg⟩ := htrans v z (Ne.symm hz)
      exact ⟨g, fun _ => hg⟩
  choose g hg using hch
  set S : Finset G := (Finset.univ.erase v).image g with hSdef
  have hinj : Set.InjOn g ((Finset.univ.erase v : Finset X) : Set X) := by
    intro a ha b hb hab
    simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ,
      Set.mem_singleton_iff, true_and] at ha hb
    rw [← (hg a ha).2, ← (hg b hb).2, hab]
  have hd : 1 < Fintype.card X := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card X = m + 1 := ⟨Fintype.card X - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hSc : S.card = m := by
    rw [hSdef, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hm, Nat.add_sub_cancel]
  have hsid : IsSidonSubset S := by
    intro a ha b hb c hc d hd' hab hac had hbc hbd hcd heq
    simp only [hSdef, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at ha hb hc hd'
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    obtain ⟨c', hc', rfl⟩ := hc
    obtain ⟨d', hd'', rfl⟩ := hd'
    have h1 : (g a' * g b') • u = a' := by rw [mul_smul, (hg b' hb').1, (hg a' ha').2]
    have h2 : (g c' * g d') • u = c' := by rw [mul_smul, (hg d' hd'').1, (hg c' hc').2]
    rw [heq, h2] at h1
    exact hac (by rw [h1])
  have hsidm : (m : ℝ) ≤ (Sid G : ℝ) := by
    have := OMA.Proof_mo_350448_R1_H2_R1_H1.sid_ge S hsid
    rw [hSc] at this
    exact_mod_cast this
  have hGn : Fintype.card G ≤ 2 * B * m ^ 2 := by
    rw [hm, Nat.add_sub_cancel] at hcard
    calc Fintype.card G ≤ B * (m + 1) * m := hcard
      _ ≤ 2 * B * m ^ 2 := by nlinarith [Nat.mul_le_mul_left (B * m) hm1]
  have hGr : (Fintype.card G : ℝ) ≤ 2 * (B : ℝ) * (m : ℝ) ^ 2 := by exact_mod_cast hGn
  have hBpos : (0 : ℝ) < 2 * (B : ℝ) := by positivity
  have hs : 0 < Real.sqrt (2 * (B : ℝ)) := Real.sqrt_pos.mpr hBpos
  have h1 : Real.sqrt (Fintype.card G) ≤ Real.sqrt (2 * (B : ℝ)) * m := by
    calc Real.sqrt (Fintype.card G) ≤ Real.sqrt (2 * (B : ℝ) * (m : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt hGr
      _ = Real.sqrt (2 * (B : ℝ)) * m := by
          rw [Real.sqrt_mul hBpos.le, Real.sqrt_sq (Nat.cast_nonneg m)]
  calc (1 / Real.sqrt (2 * (B : ℝ))) * Real.sqrt (Fintype.card G)
      ≤ (1 / Real.sqrt (2 * (B : ℝ))) * (Real.sqrt (2 * (B : ℝ)) * m) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity
    _ = m := by field_simp
    _ ≤ Sid G := hsidm
