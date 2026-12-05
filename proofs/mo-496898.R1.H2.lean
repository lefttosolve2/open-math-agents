import OMAReductions.R_mo_496898_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  have hcard : (insert 0 ((Finset.range (p - 2)).image fun n => (n + 2).factorial % p)).card
      < (Finset.range p).card := by
    have h1 := Finset.card_insert_le 0 ((Finset.range (p - 2)).image fun n => (n + 2).factorial % p)
    have h2 := Finset.card_image_le (s := Finset.range (p - 2))
      (f := fun n => (n + 2).factorial % p)
    rw [Finset.card_range] at h2 ⊢
    have h3 := hp.two_le
    omega
  obtain ⟨c, hc, hcS⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨⟨c, Finset.mem_range.mp hc⟩, fun n heq => hcS ?_⟩
  simp only at heq
  rw [← heq]
  by_cases hnp : n + 2 < p
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
  · have hdvd : p ∣ (n + 2).factorial := Nat.dvd_factorial hp.pos (by omega)
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    exact Finset.mem_insert_self _ _
