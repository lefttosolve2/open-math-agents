import OMAStatements.S_mo_315224

/-!
# Disproof of MathOverflow 315224

For the 1-manifold `M = Circle`, the space `C(Circle, Circle)` of continuous maps to the unit
circle is disconnected: the subset `liftedSet` of maps admitting a continuous real lift through
`Circle.exp` is clopen, contains the constant map `1`, and does not contain `ContinuousMap.id Circle`.
Multiplying by `t⁻¹` shows `id * t ∉ connectedComponent t` for every `t : C(Circle, Circle)`.
-/

-- Credit: @Oceanswave

namespace OMA.P_mo_315224

private def liftedSet : Set C(Circle, Circle) :=
  {f | ∃ φ : C(Circle, ℝ), ∀ z : Circle, Circle.exp (φ z) = f z}

private lemma one_mem_liftedSet : (1 : C(Circle, Circle)) ∈ liftedSet :=
  ⟨ContinuousMap.const Circle 0, fun _ => Circle.exp_zero⟩

private lemma id_notMem_liftedSet : ContinuousMap.id Circle ∉ liftedSet := by
  rintro ⟨φ, hφ⟩
  let ψ : ℝ → ℝ := fun t => φ (Circle.exp t) - t
  have hψ_cont : Continuous ψ :=
    (φ.continuous.comp Circle.exp.continuous).sub continuous_id
  have hψ_one : ∀ t : ℝ, Circle.exp (ψ t) = 1 := fun t => by
    dsimp only [ψ]
    rw [Circle.exp_sub, hφ (Circle.exp t), ContinuousMap.coe_id, id_eq, div_eq_mul_inv,
      mul_inv_cancel]
  have h2pi : ψ (2 * Real.pi) = ψ 0 - 2 * Real.pi := by
    dsimp only [ψ]
    rw [Circle.exp_two_pi, Circle.exp_zero, sub_zero]
  have hmid : ψ 0 - Real.pi ∈ Set.Icc (ψ (2 * Real.pi)) (ψ 0) := by
    rw [h2pi]
    constructor <;> linarith [Real.pi_pos]
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' h2pi_nonneg hψ_cont.continuousOn hmid
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (hψ_one 0)
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp (hψ_one t)
  have hreal : ((2 * m - 2 * n : ℤ) : ℝ) * Real.pi = 1 * Real.pi := calc
    ((2 * m - 2 * n : ℤ) : ℝ) * Real.pi
        = (m : ℝ) * (2 * Real.pi) - (n : ℝ) * (2 * Real.pi) := by push_cast; ring
    _ = ψ 0 - ψ t := by rw [hm, hn]
    _ = 1 * Real.pi := by linarith [ht]
  have heq : ((2 * m - 2 * n : ℤ) : ℝ) = 1 := mul_right_cancel₀ Real.pi_ne_zero hreal
  have hint : (2 * m - 2 * n : ℤ) = 1 := by exact_mod_cast heq
  omega

private lemma mem_slitPlane_of_coe_ne_neg_one {w : Circle} (hw : (w : ℂ) ≠ -1) :
    (w : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hsq : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := by
    simpa [Complex.normSq_apply] using Circle.normSq_coe w
  have hre : (w : ℂ).re = -1 := by
    rw [h.2] at hsq
    nlinarith only [h.1, hsq]
  exact hw (Complex.ext (by simpa using hre) (by simpa using h.2))

private lemma mem_liftedSet_of_mul_inv_ne_neg_one {f h : C(Circle, Circle)}
    (hf : f ∈ liftedSet) (hh : ∀ z : Circle, ((h z * (f z)⁻¹ : Circle) : ℂ) ≠ -1) :
    h ∈ liftedSet := by
  obtain ⟨φ, hφ⟩ := hf
  let q : Circle → Circle := fun z => h z * (f z)⁻¹
  have hq_cont : Continuous (fun z : Circle => (q z : ℂ)) :=
    continuous_subtype_val.comp (h.continuous.mul f.continuous.inv)
  have hα_cont : Continuous (fun z : Circle => Complex.arg (q z : ℂ)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ContinuousAt.comp (g := Complex.arg) (f := fun w : Circle => (q w : ℂ))
        (Complex.continuousAt_arg (mem_slitPlane_of_coe_ne_neg_one (hh z)))
        hq_cont.continuousAt
  refine ⟨⟨fun z => φ z + Complex.arg (q z : ℂ), φ.continuous.add hα_cont⟩, fun z => ?_⟩
  change Circle.exp (φ z + Complex.arg (q z : ℂ)) = h z
  rw [Circle.exp_add, hφ z, Circle.exp_arg (q z)]
  dsimp only [q]
  rw [mul_comm (h z), ← mul_assoc, mul_inv_cancel, one_mul]

private lemma isOpen_nbhd (f : C(Circle, Circle)) :
    IsOpen {h : C(Circle, Circle) | ∀ z : Circle, ((h z * (f z)⁻¹ : Circle) : ℂ) ≠ -1} := by
  have hV : IsOpen {w : Circle | (w : ℂ) ≠ -1} :=
    (isClosed_singleton (x := (-1 : ℂ))).isOpen_compl.preimage continuous_subtype_val
  have hU : IsOpen {k : C(Circle, Circle) | Set.range k ⊆ {w : Circle | (w : ℂ) ≠ -1}} :=
    ContinuousMap.isOpen_setOfPred_range_subset hV
  have hEq :
      {h : C(Circle, Circle) | ∀ z : Circle, ((h z * (f z)⁻¹ : Circle) : ℂ) ≠ -1} =
        (fun h : C(Circle, Circle) => h * f⁻¹) ⁻¹'
          {k : C(Circle, Circle) | Set.range k ⊆ {w : Circle | (w : ℂ) ≠ -1}} := by
    ext h
    simp [Set.range_subset_iff]
  rw [hEq]
  exact hU.preimage (continuous_id.mul continuous_const)

private lemma self_mem_nbhd (f : C(Circle, Circle)) :
    ∀ z : Circle, ((f z * (f z)⁻¹ : Circle) : ℂ) ≠ -1 := fun z => by
  rw [mul_inv_cancel, Circle.coe_one]
  norm_num

private lemma isClopen_liftedSet : IsClopen liftedSet := by
  refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
    refine Filter.mem_of_superset ((isOpen_nbhd f).mem_nhds (self_mem_nbhd f)) ?_
    intro h hh hS
    apply hf
    refine mem_liftedSet_of_mul_inv_ne_neg_one hS fun z hneg => hh z ?_
    have hmul : (f z * (h z)⁻¹) * (h z * (f z)⁻¹) = 1 := by
      rw [mul_assoc, ← mul_assoc (h z)⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]
    have hcoe : ((f z * (h z)⁻¹ : Circle) : ℂ) * ((h z * (f z)⁻¹ : Circle) : ℂ) = 1 := by
      simpa only [Circle.coe_mul, Circle.coe_one] using congrArg ((↑) : Circle → ℂ) hmul
    rw [hneg, neg_one_mul] at hcoe
    simpa using congrArg Neg.neg hcoe
  · refine isOpen_iff_mem_nhds.mpr fun f hf => ?_
    exact Filter.mem_of_superset ((isOpen_nbhd f).mem_nhds (self_mem_nbhd f))
      fun _ hh => mem_liftedSet_of_mul_inv_ne_neg_one hf hh

end OMA.P_mo_315224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro hmain
  obtain ⟨t, ht⟩ := hmain 1 Circle
  have hmem : ContinuousMap.id Circle * t ∈ connectedComponent t := ht (ContinuousMap.id Circle)
  have hcont : Continuous (fun f : C(Circle, Circle) => f * t⁻¹) :=
    continuous_id.mul continuous_const
  have h1 : ContinuousMap.id Circle ∈ connectedComponent (1 : C(Circle, Circle)) := by
    have hsub := hcont.image_connectedComponent_subset t
    have himg : (ContinuousMap.id Circle * t) * t⁻¹ ∈ connectedComponent (t * t⁻¹) :=
      hsub ⟨ContinuousMap.id Circle * t, hmem, rfl⟩
    simpa [mul_inv_cancel_right, mul_inv_cancel] using himg
  exact OMA.P_mo_315224.id_notMem_liftedSet
    (OMA.P_mo_315224.isClopen_liftedSet.connectedComponent_subset
      OMA.P_mo_315224.one_mem_liftedSet h1)
