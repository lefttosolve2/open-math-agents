import OMAReductions.R_opg_fractional_hadwiger_R1
import Mathlib

open OMA.S_opg_fractional_hadwiger

theorem OMA.solution : OMA.R_opg_fractional_hadwiger_R1.H1 := by
  unfold OMA.R_opg_fractional_hadwiger_R1.H1
  intro V _ _ G
  classical
  obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
  let cls : Fin G.chromaticNumber.toNat → Finset V := fun j => Finset.univ.filter (fun v => C v = j)
  let K : Finset (Finset V) := Finset.univ.image cls
  let w : Finset V → ℝ := fun I => if I ∈ K then 1 else 0
  have h0 : ∀ I, 0 ≤ w I := by
    intro I
    simp only [w]
    split_ifs <;> norm_num
  have hind : ∀ I, w I ≠ 0 → G.IsIndepSet (I : Set V) := by
    intro I hI
    have hK : I ∈ K := by
      by_contra h
      exact hI (by simp [w, h])
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hK
    exact fun u hu v hv _ hadj => C.valid hadj (by
      simp only [cls, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hu hv
      rw [hu, hv])
  have hcov : ∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I := by
    intro v
    have hvK : cls (C v) ∈ Finset.univ.filter (fun I : Finset V => v ∈ I) := by
      simp [cls]
    have h1 : w (cls (C v)) = 1 := by
      have : cls (C v) ∈ K := Finset.mem_image.mpr ⟨C v, Finset.mem_univ _, rfl⟩
      simp [w, this]
    calc (1 : ℝ) = w (cls (C v)) := h1.symm
      _ ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => v ∈ I), w I :=
        Finset.single_le_sum (f := w) (fun I _ => h0 I) hvK
  have hsum : ∑ I, w I ≤ (G.chromaticNumber.toNat : ℝ) := by
    have hK : ∑ I, w I = (K.card : ℝ) := by
      simp only [w]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hK]
    have : K.card ≤ G.chromaticNumber.toNat :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast this
  unfold chif chi
  refine le_trans (csInf_le ?_ ?_) hsum
  · refine ⟨0, ?_⟩
    rintro s ⟨w', hw', -, -, rfl⟩
    exact Finset.sum_nonneg (fun I _ => hw' I)
  · rw [Set.mem_setOf_eq]
    exact ⟨w, h0, hind, hcov, rfl⟩
