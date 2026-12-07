import OMAStatements.S_mo_482209

open Real Filter
open scoped Topology

namespace OMA.S_mo_482209

private lemma mass_eq (n : ℕ) : mass n = (1 - Real.exp (-1)) * (Real.exp (-1))^n := by
  unfold mass
  have h : -(n:ℝ) = (n:ℝ) * (-1) := by ring
  rw [h, Real.exp_nat_mul]

private lemma exp_neg_one_pos : 0 < Real.exp (-1) := Real.exp_pos _

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  rw [Real.exp_lt_one_iff]
  norm_num

end OMA.S_mo_482209

open OMA.S_mo_482209

theorem OMA.solution : type_of% @OMA.S_mo_482209.main := by
  have hrpos : 0 < Real.exp (-1) := exp_neg_one_pos
  have hrlt : Real.exp (-1) < 1 := exp_neg_one_lt_one
  have hne : 1 - Real.exp (-1) ≠ 0 := ne_of_gt (sub_pos.mpr hrlt)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold mass
    exact mul_pos (sub_pos.mpr hrlt) (Real.exp_pos _)
  · have hgeom : HasSum (fun n : ℕ => (Real.exp (-1))^n) (1 - Real.exp (-1))⁻¹ := by
      have hnorm : ‖Real.exp (-1)‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_pos hrpos]
        exact hrlt
      simpa using hasSum_geometric_of_norm_lt_one hnorm
    have heq : mass = fun n : ℕ => (1 - Real.exp (-1)) * (Real.exp (-1))^n := by
      funext n; exact mass_eq n
    rw [heq]
    have h := hgeom.mul_left (1 - Real.exp (-1))
    rwa [mul_inv_cancel₀ hne] at h
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · show Continuous (fun _ : ℝ => (n:ℝ))
      exact continuous_const
    · simp [S_mo_482209.solution]
    · intro t
      have h1 : HasDerivAt (fun t : ℝ => (n:ℝ) * t) (n:ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n:ℝ)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp ((n:ℝ) * t)) (Real.exp ((n:ℝ) * t) * (n:ℝ)) t :=
        (Real.hasDerivAt_exp _).comp t h1
      have h3 : HasDerivAt (fun t : ℝ => Real.exp ((n:ℝ) * t)) ((n:ℝ) * Real.exp ((n:ℝ) * t)) t := by
        simpa [mul_comm] using h2
      show HasDerivAt (S_mo_482209.solution n) (drift n t * S_mo_482209.solution n t) t
      unfold S_mo_482209.solution drift
      exact h3
  · intro N
    have hnorm : ‖Real.exp (-1)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hrpos]
      exact hrlt
    have h := summable_pow_mul_geometric_of_norm_lt_one N hnorm
    have heq : (fun n : ℕ => mass n * |drift n 1|^N) =
        fun n : ℕ => (1 - Real.exp (-1)) * ((n:ℝ)^N * (Real.exp (-1))^n) := by
      funext n
      rw [mass_eq]
      simp only [drift]
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ))]
      ring
    rw [heq]
    exact h.mul_left _
  · refine ⟨1/2, by norm_num, ?_⟩
    have hc : ‖Real.exp (-1/2)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [Real.exp_lt_one_iff]
      norm_num
    have h := summable_geometric_of_norm_lt_one hc
    have heq : (fun n : ℕ => mass n * Real.exp ((1/2) * |drift n 1|)) =
        fun n : ℕ => (1 - Real.exp (-1)) * (Real.exp (-1/2))^n := by
      funext n
      unfold mass
      simp only [drift]
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ))]
      have key : Real.exp (-(n:ℝ)) * Real.exp ((1/2) * (n:ℝ)) = Real.exp (-1/2)^n := by
        rw [← Real.exp_add]
        rw [show -(n:ℝ) + (1/2) * (n:ℝ) = (n:ℝ) * (-1/2) by ring]
        rw [Real.exp_nat_mul]
      calc
        (1 - Real.exp (-1)) * Real.exp (-(n:ℝ)) * Real.exp ((1/2) * (n:ℝ))
            = (1 - Real.exp (-1)) * (Real.exp (-(n:ℝ)) * Real.exp ((1/2) * (n:ℝ))) := by ring
        _ = (1 - Real.exp (-1)) * Real.exp (-1/2)^n := by rw [key]
    rw [heq]
    exact h.mul_left _
  · intro hsum
    have h0 : Tendsto (fun n : ℕ => mass n * |S_mo_482209.solution n 1|) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero
    have hconst : (fun n : ℕ => mass n * |S_mo_482209.solution n 1|) =
        fun _ => (1 - Real.exp (-1)) := by
      funext n
      have hpos : 0 < Real.exp (n:ℝ) := Real.exp_pos _
      have habs : |S_mo_482209.solution n 1| = Real.exp (n:ℝ) := by
        have hs : S_mo_482209.solution n 1 = Real.exp (n:ℝ) := by simp [S_mo_482209.solution]
        rw [hs, abs_of_pos hpos]
      calc
        mass n * |S_mo_482209.solution n 1|
            = (1 - Real.exp (-1)) * Real.exp (-(n:ℝ)) * Real.exp (n:ℝ) := by
              rw [habs]; simp [mass]
        _ = (1 - Real.exp (-1)) * (Real.exp (-(n:ℝ)) * Real.exp (n:ℝ)) := by ring
        _ = (1 - Real.exp (-1)) * Real.exp (-(n:ℝ) + (n:ℝ)) := by rw [← Real.exp_add]
        _ = (1 - Real.exp (-1)) * Real.exp 0 := by rw [neg_add_cancel]
        _ = 1 - Real.exp (-1) := by simp
    have hlim : Tendsto (fun _ : ℕ => 1 - Real.exp (-1)) atTop (𝓝 0) := by
      rw [← hconst]; exact h0
    have heq : 1 - Real.exp (-1) = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    linarith [sub_pos.mpr hrlt]
