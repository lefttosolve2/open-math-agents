import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1
import Mathlib

/-!
# Proof of Erdos142.erdos_142.variants.lower.R40.H2.R1.H1.R1.H2
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R3_H2_R3_H3_R1.H3 := by
  intro k N p hk hp h2N A hA hno
  rintro ⟨a, d, hd_ne, hmem⟩
  apply hno
  have hval_mem : ∀ i < k, ∃ x ∈ A, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    rcases Finset.mem_image.mp (hmem i hi) with ⟨x, hxA, hxeq⟩
    exact ⟨x, hxA, by simpa [nsmul_eq_mul] using hxeq⟩
  obtain ⟨x0, hx0A, hx0eq⟩ := hval_mem 0 (by omega)
  obtain ⟨x1, hx1A, hx1eq⟩ := hval_mem 1 (by omega)
  have hx0I := Finset.mem_Icc.mp (hA hx0A)
  have hx1I := Finset.mem_Icc.mp (hA hx1A)
  have hd_cast : ((x1 : ℤ) - (x0 : ℤ) : ZMod p) = d := by
    have h0 : (x0 : ZMod p) = a := by simpa using hx0eq
    have h1 : (x1 : ZMod p) = a + d := by simpa using hx1eq
    have : ((x1 : ZMod p) - (x0 : ZMod p)) = d := by rw [h0, h1]; ring
    simpa using this
  have hx01_ne : x1 ≠ x0 := by
    rintro rfl
    simp at hd_cast
    exact hd_ne hd_cast.symm
  have hstep_z : ∀ i < k, ∃ x ∈ A, (x : ℤ) = (x0 : ℤ) + (i : ℤ) * ((x1 : ℤ) - (x0 : ℤ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨x0, hx0A, by ring⟩
    | succ i ih =>
      intro hi
      obtain ⟨xi, hxiA, hxi_eq⟩ := ih (by omega)
      obtain ⟨xj, hxjA, hxj_eq⟩ := hval_mem (i + 1) hi
      have hxiI := Finset.mem_Icc.mp (hA hxiA)
      have hxjI := Finset.mem_Icc.mp (hA hxjA)
      have hdiff_mod : ((((xj : ℤ) - (xi : ℤ) - ((x1 : ℤ) - (x0 : ℤ))) : ℤ) : ZMod p) = 0 := by
        have hxi_zmod : (xi : ZMod p) = a + (i : ZMod p) * d := by
          have := congr_arg (Int.cast (R := ZMod p)) hxi_eq
          push_cast at this
          have hsub : ((x1 : ZMod p) - (x0 : ZMod p)) = d := by simpa using hd_cast
          have hx0a : (x0 : ZMod p) = a := by simpa using hx0eq
          rw [this, hsub, hx0a]
        have hxj_zmod : (xj : ZMod p) = a + ((i + 1 : ℕ) : ZMod p) * d := hxj_eq
        have h1 : (xj : ZMod p) - (xi : ZMod p) = d := by
          rw [hxj_zmod, hxi_zmod]; push_cast; ring
        have h2 : ((x1 : ZMod p) - (x0 : ZMod p)) = d := by simpa using hd_cast
        push_cast
        rw [h1, h2, sub_self]
      have hdvd : (p : ℤ) ∣ ((xj : ℤ) - (xi : ℤ) - ((x1 : ℤ) - (x0 : ℤ))) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hdiff_mod
      rcases hdvd with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hqne
        have habs : (p : ℤ) ≤ |(p : ℤ) * q| := by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ p)]
          have h1 : 1 ≤ |q| := Int.one_le_abs hqne
          nlinarith
        rw [← hq] at habs
        have hlt : |(xj : ℤ) - (xi : ℤ) - ((x1 : ℤ) - (x0 : ℤ))| < (p : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        omega
      rw [hq0, mul_zero] at hq
      refine ⟨xj, hxjA, ?_⟩
      push_cast
      linarith
  by_cases hgt : x0 < x1
  · refine ⟨x0, x1 - x0, by omega, fun i hi => ?_⟩
    obtain ⟨x, hxA, hxeq⟩ := hstep_z i hi
    have hnat : x = x0 + i * (x1 - x0) := by
      have hdiff : ((x1 - x0 : ℕ) : ℤ) = (x1 : ℤ) - (x0 : ℤ) := by omega
      have : (x : ℤ) = (x0 : ℤ) + (i : ℤ) * ((x1 - x0 : ℕ) : ℤ) := by rw [hdiff]; exact hxeq
      exact_mod_cast this
    rwa [← hnat]
  · have hlt : x1 < x0 := by omega
    obtain ⟨xlast, hxlastA, hxlast_eq⟩ := hstep_z (k - 1) (by omega)
    refine ⟨xlast, x0 - x1, by omega, fun i hi => ?_⟩
    obtain ⟨x, hxA, hxeq⟩ := hstep_z (k - 1 - i) (by omega)
    have hnat : x = xlast + i * (x0 - x1) := by
      have hk1 : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - (i : ℤ) := by omega
      rw [hk1] at hxeq
      have hdiff : ((x0 - x1 : ℕ) : ℤ) = (x0 : ℤ) - (x1 : ℤ) := by omega
      have : (x : ℤ) = (xlast : ℤ) + (i : ℤ) * ((x0 - x1 : ℕ) : ℤ) := by
        rw [hdiff]; linarith
      exact_mod_cast this
    rwa [← hnat]
