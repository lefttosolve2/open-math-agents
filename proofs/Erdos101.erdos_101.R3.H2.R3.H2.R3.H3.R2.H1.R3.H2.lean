import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3.H2 := by
  intro U Δ v w hΔ hne
  classical
  let L := Δ.filter (fun s => v ∈ s ∧ w ∈ s)
  let R := U.filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)
  have hL : L = R.image (fun u => ({v, w, u} : Finset ℝ²)) := by
    ext s
    constructor
    · intro hs
      have hsΔ : s ∈ Δ := (Finset.mem_filter.mp hs).1
      have hv : v ∈ s := (Finset.mem_filter.mp hs).2.1
      have hw : w ∈ s := (Finset.mem_filter.mp hs).2.2
      have hsub : s ⊆ U ∧ s.card = 3 := Finset.mem_powersetCard.mp (hΔ hsΔ)
      have hwv : w ≠ v := hne.symm
      have hwmem : w ∈ s.erase v := Finset.mem_erase.mpr ⟨hwv, hw⟩
      have hcard1 : ((s.erase v).erase w).card = 1 := by
        rw [Finset.card_erase_of_mem hwmem, Finset.card_erase_of_mem hv, hsub.2]
        omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
      have hu_s : u ∈ s := by
        have hu1 : u ∈ (s.erase v).erase w := by
          rw [hu]
          exact Finset.mem_singleton_self u
        exact Finset.mem_of_subset (Finset.erase_subset w _)
          (Finset.mem_of_subset (Finset.erase_subset v _) hu1)
      have hus : s = ({v, w, u} : Finset ℝ²) := by
        ext x
        constructor
        · intro hx
          by_cases hx1 : x = v
          · simp [hx1]
          · have hxerase : x ∈ s.erase v := Finset.mem_erase.mpr ⟨hx1, hx⟩
            by_cases hx2 : x = w
            · simp [hx2]
            · have hx2e : x ∈ (s.erase v).erase w := Finset.mem_erase.mpr ⟨hx2, hxerase⟩
              have hxu : x = u := by
                have : x ∈ ({u} : Finset ℝ²) := by simpa [hu] using hx2e
                simpa using this
              simp [hxu]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hv
          · exact hw
          · exact hu_s
      have huU : u ∈ U := hsub.1 hu_s
      have huv : u ≠ v := by
        intro h
        have : u ∈ s.erase v := by
          have : u ∈ (s.erase v).erase w := by
            rw [hu]
            exact Finset.mem_singleton_self u
          exact Finset.mem_of_subset (Finset.erase_subset _ _) this
        exact (Finset.mem_erase.mp this).1 h
      have huw : u ≠ w := by
        intro h
        have : u ∈ (s.erase v).erase w := by
          rw [hu]
          exact Finset.mem_singleton_self u
        exact (Finset.mem_erase.mp this).1 h
      have huR : u ∈ R := by
        refine Finset.mem_filter.mpr ⟨huU, huv, huw, ?_⟩
        simpa [hus] using hsΔ
      exact Finset.mem_image.mpr ⟨u, huR, hus.symm⟩
    · intro hs
      obtain ⟨u, huR, hus⟩ := Finset.mem_image.mp hs
      have huU : u ∈ U := (Finset.mem_filter.mp huR).1
      have huv : u ≠ v := (Finset.mem_filter.mp huR).2.1
      have huw : u ≠ w := (Finset.mem_filter.mp huR).2.2.1
      have huΔ : ({v, w, u} : Finset ℝ²) ∈ Δ := (Finset.mem_filter.mp huR).2.2.2
      have hv : v ∈ s := by
        rw [hus]
        simp
      have hw : w ∈ s := by
        rw [hus]
        simp [hne.symm]
      have hsΔ : s ∈ Δ := by
        simpa [hus] using huΔ
      exact Finset.mem_filter.mpr ⟨hsΔ, hv, hw⟩
  have hinj : Set.InjOn (fun u => ({v, w, u} : Finset ℝ²)) R := by
    intro u1 hu1 u2 hu2 heq
    have hu1v : u1 ≠ v := (Finset.mem_filter.mp hu1).2.1
    have hu1w : u1 ≠ w := (Finset.mem_filter.mp hu1).2.2.1
    have hmem : u1 ∈ ({v, w, u2} : Finset ℝ²) := by
      rw [← heq]
      simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact absurd h hu1v
    · exact absurd h hu1w
    · exact h
  simpa [hL] using Finset.card_image_of_injOn hinj
