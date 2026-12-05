import OMAStatements.S_mo_307559
import Mathlib

/-!
Since p α is irrational, the multiples of p α are dense in the circle, so there are integers k n
with k n • (p α) tending to -α. Then a n := 1 + p k n satisfies a n • α → 0, hence a n +ᵥ x → x and
f (a n +ᵥ x) → f x. As Y is discrete, eventually f (a n +ᵥ x) = f x, but this equals 1 +ᵥ f x.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_307559.main := by
  intro α hα p hp X _ _ hX hiff Y _ _ _ hY ⟨f, hfc, hf⟩
  obtain ⟨x⟩ := hX
  have hd : DenseRange (fun j : ℤ => j • (((p : ℝ) * α : ℝ) : AddCircle (1:ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.2 (by rw [div_one]; exact hα.natCast_mul (by omega))
  have hmem : -(α : AddCircle (1:ℝ)) ∈ closure (Set.range
      (fun j : ℤ => j • (((p : ℝ) * α : ℝ) : AddCircle (1:ℝ)))) := by
    rw [hd.closure_range]
    exact Set.mem_univ _
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose k hk using hu
  have hrel : ∀ n, (1 + (p:ℤ) * k n) • (α : AddCircle (1:ℝ)) = α + u n := by
    intro n
    have e : ((1 + (p:ℤ) * k n) • α : ℝ) = α + k n • ((p:ℝ) * α) := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [← AddCircle.coe_zsmul, e, AddCircle.coe_add, AddCircle.coe_zsmul]
    exact congrArg (fun z => (α : AddCircle (1:ℝ)) + z) (hk n)
  have ha : Tendsto (fun n => (1 + (p:ℤ) * k n) • (α : AddCircle (1:ℝ))) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (α : AddCircle (1:ℝ)))).add hlim
    rw [add_neg_cancel] at this
    exact this.congr (fun n => (hrel n).symm)
  have h1 := (hiff x (fun n => 1 + (p:ℤ) * k n)).2 ha
  have h2 := (hfc.tendsto x).comp h1
  rw [nhds_discrete, Filter.tendsto_pure] at h2
  obtain ⟨n, hn⟩ := h2.exists
  have hn' : f ((1 + (p:ℤ) * k n) +ᵥ x) = f x := hn
  rw [hf] at hn'
  have hc : (((1 + (p:ℤ) * k n : ℤ)) : ZMod p) = 1 := by
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero]
  rw [hc] at hn'
  exact hY _ hn'
