import OMAStatements.S_mo_330703

open scoped RealInnerProductSpace Classical

namespace OMA.P_mo_330703

private lemma solve_main (m n : ℕ) (Y : Fin m → OMA.S_mo_330703.V n →L[ℝ] ℝ)
    (z : OMA.S_mo_330703.V n) :
    ∃ s : Finset (Fin m), (∀ i, 0 ≤ Y i (OMA.S_mo_330703.candidate Y z s)) ∧
      ∀ x : OMA.S_mo_330703.V n, (∀ i, 0 ≤ Y i x) →
        dist z (OMA.S_mo_330703.candidate Y z s) ≤ dist z x := by
  let K : Set (OMA.S_mo_330703.V n) := {x | ∀ i, 0 ≤ Y i x}
  have hK_ne : K.Nonempty := ⟨0, fun i => by simp⟩
  have hK_closed : IsClosed K := by
    have hK_eq : K = ⋂ i : Fin m, (Y i) ⁻¹' Set.Ici (0 : ℝ) := by
      ext x
      simp [K]
    rw [hK_eq]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (Y i).continuous
  have hK_comp : IsComplete K := hK_closed.isComplete
  have hK_conv : Convex ℝ K := by
    intro x hx y hy a b ha hb _ i
    simp only [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  obtain ⟨v, hvK, hv_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv z
  have hv_le : ∀ x ∈ K, ‖z - v‖ ≤ ‖z - x‖ := by
    intro x hx
    rw [hv_min]
    have hbdd : BddBelow (Set.range (fun w : K => ‖z - (w : OMA.S_mo_330703.V n)‖)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
    exact ciInf_le hbdd ⟨x, hx⟩
  let s : Finset (Fin m) := Finset.univ.filter fun i => Y i v = 0
  let W : Submodule ℝ (OMA.S_mo_330703.V n) := ⨅ i : s, (Y i).ker
  have hvW : v ∈ W := by
    rw [Submodule.mem_iInf]
    rintro ⟨i, hi⟩
    rw [LinearMap.mem_ker]
    exact (Finset.mem_filter.mp hi).2
  have horth : ∀ w ∈ W, ⟪z - v, w⟫ = 0 := by
    intro w hw
    have hw_zero : ∀ i ∈ s, Y i w = 0 := by
      intro i hi
      have hmem : w ∈ (Y i).ker := (Submodule.mem_iInf _).mp hw ⟨i, hi⟩
      exact LinearMap.mem_ker.mp hmem
    let s' : Finset (Fin m) := Finset.univ.filter fun i => Y i v ≠ 0
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, |t| ≤ ε → v + t • w ∈ K := by
      by_cases hs' : s'.Nonempty
      · refine ⟨s'.inf' hs' (fun i => Y i v / (|Y i w| + 1)), ?_, ?_⟩
        · rw [Finset.lt_inf'_iff]
          intro i hi
          have hne : Y i v ≠ 0 := (Finset.mem_filter.mp hi).2
          have hpos : 0 < Y i v := lt_of_le_of_ne (hvK i) hne.symm
          exact div_pos hpos (by positivity)
        · intro t ht i
          simp only [map_add, map_smul, smul_eq_mul]
          by_cases h0 : Y i v = 0
          · have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
            rw [h0, hw_zero i hi_s, mul_zero, add_zero]
          · have hi_s' : i ∈ s' := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
            have hle : |t| ≤ Y i v / (|Y i w| + 1) :=
              ht.trans (Finset.inf'_le (fun j => Y j v / (|Y j w| + 1)) hi_s')
            have hden : (0 : ℝ) < |Y i w| + 1 := by positivity
            have hmul : |t| * (|Y i w| + 1) ≤ Y i v := (le_div_iff₀ hden).mp hle
            have habs : |t * Y i w| ≤ Y i v := by
              rw [abs_mul]
              nlinarith [abs_nonneg t, abs_nonneg (Y i w)]
            linarith [(abs_le.mp habs).1]
      · refine ⟨1, zero_lt_one, fun t _ i => ?_⟩
        simp only [map_add, map_smul, smul_eq_mul]
        have h0 : Y i v = 0 := by
          by_contra hne
          exact hs' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
        have hi_s : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
        rw [h0, hw_zero i hi_s, mul_zero, add_zero]
    rcases hε with ⟨ε, hε_pos, hε_mem⟩
    have hineq : ∀ t : ℝ, |t| ≤ ε → 2 * t * ⟪z - v, w⟫ ≤ t ^ 2 * ‖w‖ ^ 2 := by
      intro t ht
      have h1 : ‖z - v‖ ≤ ‖z - (v + t • w)‖ := hv_le (v + t • w) (hε_mem t ht)
      have h2 : ‖z - v‖ ^ 2 ≤ ‖z - (v + t • w)‖ ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
      have hsub : z - (v + t • w) = (z - v) - t • w := by abel
      rw [hsub, norm_sub_sq_real (z - v) (t • w), inner_smul_right, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs] at h2
      linarith
    by_contra hne
    set a : ℝ := ⟪z - v, w⟫
    set r : ℝ := min ε (|a| / (‖w‖ ^ 2 + 1))
    have hr_pos : 0 < r := lt_min hε_pos (div_pos (abs_pos.mpr hne) (by positivity))
    have hr_le_ε : r ≤ ε := min_le_left _ _
    have hr_le_a : r ≤ |a| / (‖w‖ ^ 2 + 1) := min_le_right _ _
    have hrw : r * ‖w‖ ^ 2 < |a| := by
      have hden : (0 : ℝ) < ‖w‖ ^ 2 + 1 := by positivity
      have h1 : r * (‖w‖ ^ 2 + 1) ≤ |a| := (le_div_iff₀ hden).mp hr_le_a
      linarith
    by_cases ha : 0 < a
    · have h1 := hineq r (by rwa [abs_of_pos hr_pos])
      rw [abs_of_pos ha] at hrw
      nlinarith
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hne
      have h1 := hineq (-r) (by rw [abs_neg, abs_of_pos hr_pos]; exact hr_le_ε)
      rw [abs_of_neg ha_neg] at hrw
      nlinarith
  have hproj : OMA.S_mo_330703.candidate Y z s = v := by
    unfold OMA.S_mo_330703.candidate
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hvW horth
  refine ⟨s, ?_, ?_⟩
  · rw [hproj]
    exact hvK
  · intro x hx
    rw [hproj, dist_eq_norm, dist_eq_norm]
    exact hv_le x hx

end OMA.P_mo_330703

theorem OMA.solution : type_of% @OMA.S_mo_330703.main :=
  OMA.P_mo_330703.solve_main
