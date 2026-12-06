import OMAStatements.S_mo_287195

open Filter
open scoped Topology

private noncomputable def y (ε t : ℝ) : ℝ := 1 + ε⁻¹ - (t + ε)⁻¹
private noncomputable def x (ε t : ℝ) : ℝ := (y ε t)⁻¹
private noncomputable def z (ε t : ℝ) : ℝ := (1 - (y ε t)^3) / 3

private theorem inv_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  simpa only [one_div] using one_div_le_one_div_of_le ha hab

theorem OMA.solution : type_of% @OMA.S_mo_287195.main := by
  refine ⟨x, y, z, ?_, ?_⟩
  · intro ε hε
    have hy₀ : y ε 0 = 1 := by simp [y]
    refine ⟨by simp [x, hy₀], hy₀, by simp [z, hy₀], ?_⟩
    intro t ht
    have hs : 0 < t + ε := by linarith
    have hbound := inv_le hε (show ε ≤ t + ε by linarith)
    have hypos : 0 < y ε t := by unfold y; linarith
    have hy : HasDerivAt (y ε) (1 / (t + ε)^2) t := by
      have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have hu : HasDerivAt (fun s : ℝ => (s + ε)⁻¹) (-1 / (t + ε)^2) t :=
        (hid.add_const ε).inv hs.ne' 
      change HasDerivAt (fun s : ℝ => 1 + ε⁻¹ - (s + ε)⁻¹) _ t
      rw [show 1 / (t + ε)^2 = -(-1 / (t + ε)^2) by ring]
      exact hu.const_sub (1 + ε⁻¹)
    refine ⟨?_, ?_, ?_⟩
    · have hx := hy.inv hypos.ne'
      change HasDerivAt (fun s => (y ε s)⁻¹) (0 - ((y ε t)⁻¹)^2 / (t + ε)^2) t
      rw [show 0 - ((y ε t)⁻¹)^2 / (t + ε)^2 = -(1 / (t + ε)^2) / (y ε t)^2 by
        field_simp [hypos.ne', hs.ne'] <;> ring]
      exact hx
    · rw [show x ε t * y ε t / (t + ε)^2 = 1 / (t + ε)^2 by simp [x, hypos.ne']]
      exact hy
    · have hz := ((hy.pow 3).const_sub 1).div_const 3
      change HasDerivAt (fun s => (1 - (y ε s)^3) / 3) (0 - (y ε t)^2 / (t + ε)^2) t
      rw [show 0 - (y ε t)^2 / (t + ε)^2 =
        -(3 * (y ε t)^2 * (1 / (t + ε)^2)) / 3 by ring]
      exact hz
  · intro t ht
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_atTop.1 (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)) (b + t⁻¹),
      self_mem_nhdsWithin] with ε hε hpos
    have hbound := inv_le ht (show t ≤ t + ε by
      have : 0 < ε := hpos
      linarith)
    unfold y
    linarith
