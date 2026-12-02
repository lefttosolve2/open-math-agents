import OMAStatements.S_mo_222508
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222508.main := by
  intro n l μ _ _ P m v t hv hmax hinj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  set S : Finset (Fin m) := Finset.univ.filter (fun i => g i ≠ 0) with hS
  have hSne : (S.image t).Nonempty := ⟨t i0, Finset.mem_image.2 ⟨i0, by simp [hS, hi0], rfl⟩⟩
  obtain ⟨x, hx⟩ := @Finset.exists_maximal _ P.toLE ⟨fun a b c => @le_trans _ P.toPreorder a b c⟩ _ hSne
  obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 hx.1
  have hgi : g i ≠ 0 := by simpa [hS] using hiS
  have hev := congrFun hg (t i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · exact mul_ne_zero hgi (hv i) hev
  · intro j _ hji
    by_cases hgj : g j = 0
    · simp [hgj]
    · by_cases hvj : v j (t i) = 0
      · simp [hvj]
      · exfalso
        have hle := hmax j (t i) hvj
        have hjS : t j ∈ S.image t := Finset.mem_image.2 ⟨j, by simp [hS, hgj], rfl⟩
        have hge := hx.2 hjS hle
        exact hji (hinj (@le_antisymm _ P _ _ hge hle))
  · intro h; exact absurd (Finset.mem_univ i) h

