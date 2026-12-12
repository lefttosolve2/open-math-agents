import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1.H2 := by
  intro k N hk B hB hlt
  by_contra hcon
  have hsub : {p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B} ⊆
      (((Finset.Icc 1 N).image (fun a : ℕ => ((a, 0) : ℕ × ℕ)) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨a, d⟩ hp
    have hp' : ∀ i < k, a + i * d ∈ B := hp
    have hd : d = 0 := by
      by_contra hd
      exact hcon ⟨a, d, Nat.pos_of_ne_zero hd, hp'⟩
    subst hd
    have h0 : a ∈ B := by simpa using hp' 0 (by omega)
    have ha : a ∈ Set.Icc 1 N := hB h0
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨ha.1, ha.2⟩, rfl⟩)
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.card_image_le (s := Finset.Icc 1 N) (f := fun a : ℕ => ((a, 0) : ℕ × ℕ))
  simp only [Nat.card_Icc] at h2
  omega
