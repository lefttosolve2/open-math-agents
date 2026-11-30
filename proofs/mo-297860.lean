import OMAStatements.S_mo_297860

namespace WeightedOperators

open OMA.S_mo_297860 Filter BoundedContinuousFunction
open scoped Topology
open ContinuousLinearMap

abbrev E := ℕ →ᵇ ℂ
abbrev Op := E →L[ℂ] E

noncomputable def weight (n : ℕ) : ℂ := ((n : ℂ) + 1)⁻¹

theorem norm_weight (n : ℕ) : ‖weight n‖ = ((n : ℝ) + 1)⁻¹ := by
  rw [weight, norm_inv]
  have h : 0 ≤ (n : ℝ) + 1 := by positivity
  rw [show (n : ℂ) + 1 = Complex.ofReal ((n : ℝ) + 1) by simp]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

theorem weight_ne_zero (n : ℕ) : weight n ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (show (n : ℝ) + 1 ≠ 0 by positivity)

noncomputable def J : Op :=
  ContinuousLinearMap.mul ℂ E
    (ofNormedAddCommGroupDiscrete weight 1 fun n => by
      rw [norm_weight]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem J_apply (x : E) (n : ℕ) : J x n = weight n * x n := rfl

noncomputable def basis (n : ℕ) : E :=
  ofNormedAddCommGroupDiscrete (fun k => if k = n then 1 else 0) 1 (by
    intro k
    split <;> simp)

theorem basis_apply (n k : ℕ) : basis n k = if k = n then 1 else 0 := rfl

theorem norm_basis (n : ℕ) : ‖basis n‖ = 1 := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le zero_le_one).2
    intro k
    rw [basis_apply]
    split <;> simp
  · simpa [basis_apply] using (basis n).norm_coe_le_norm n

theorem J_basis (n : ℕ) : J (basis n) = weight n • basis n := by
  ext k
  change weight k * basis n k = weight n * basis n k
  by_cases h : k = n
  · subst k
    rfl
  · simp [basis_apply, h]

noncomputable def compatible : Subalgebra ℂ (Op × Op) where
  carrier := {p | J.comp p.1 = p.2.comp J}
  zero_mem' := by simp
  one_mem' := by ext x; rfl
  add_mem' := by
    intro p q hp hq
    change J.comp p.1 = p.2.comp J at hp
    change J.comp q.1 = q.2.comp J at hq
    change J.comp (p.1+q.1) = (p.2+q.2).comp J
    rw [comp_add, add_comp, hp, hq]
  mul_mem' := by
    intro p q hp hq
    change J.comp p.1 = p.2.comp J at hp
    change J.comp q.1 = q.2.comp J at hq
    change J.comp (p.1.comp q.1) = (p.2.comp q.2).comp J
    rw [← comp_assoc, hp, comp_assoc, hq, comp_assoc]
  algebraMap_mem' := by
    intro c
    change J.comp (algebraMap ℂ Op c) = (algebraMap ℂ Op c).comp J
    apply ContinuousLinearMap.ext
    intro x
    simp

theorem closed_compatible : IsClosed (compatible : Set (Op × Op)) := by
  change IsClosed {p : Op × Op | J.comp p.1 = p.2.comp J}
  apply isClosed_eq
  · exact (compL ℂ E E E J).continuous.comp continuous_fst
  · exact ((compL ℂ E E E).flip J).continuous.comp continuous_snd

abbrev A := ↥compatible

noncomputable def act : A →ₙₐ[ℂ] Op :=
  ((AlgHom.fst ℂ Op Op).comp compatible.val).toNonUnitalAlgHom

theorem act_apply (a : A) (x : E) : act a x = (a : Op × Op).1 x := rfl

theorem act_bound (a : A) (x : E) : ‖act a x‖ ≤ ‖a‖ * ‖x‖ := by
  rw [act_apply]
  exact ((a : Op × Op).1.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_fst_le (a : Op × Op)) (norm_nonneg x))

theorem act_irreducible : IrreducibleAction (fun a x => act a x) := by
  intro x hx y
  have h : ∃ n, x n ≠ 0 := by
    by_contra! h
    apply hx
    ext n
    exact h n
  obtain ⟨n, hn⟩ := h
  let eval : E →L[ℂ] ℂ := (x n)⁻¹ • evalCLM ℂ n
  have hev (z : E) : eval z = (x n)⁻¹ * z n := rfl
  let s : Op := eval.smulRight y
  let r : Op := ((weight n)⁻¹ • eval).smulRight (J y)
  have hc : (s,r) ∈ compatible := by
    change J.comp s = r.comp J
    apply ContinuousLinearMap.ext
    intro z
    change J (eval z • y) = ((weight n)⁻¹ * eval (J z)) • J y
    rw [map_smul]
    congr 1
    rw [hev, hev, J_apply]
    field_simp [weight_ne_zero n]
  refine ⟨⟨(s,r), hc⟩, ?_⟩
  change eval x • y = y
  rw [hev, inv_mul_cancel₀ hn, one_smul]

theorem leaking_coordinate (a : A) (n : ℕ) :
    ‖(act a (basis n)) 0‖ ≤ ‖a‖ * ((n : ℝ)+1)⁻¹ := by
  have hc : J.comp (a : Op × Op).1 = (a : Op × Op).2.comp J := a.property
  have he : J (act a (basis n)) = (a : Op × Op).2 (J (basis n)) :=
    DFunLike.congr_fun hc (basis n)
  have h0 : (J (act a (basis n))) 0 = (act a (basis n)) 0 := by
    rw [J_apply]
    simp [weight]
  rw [← h0, he]
  calc
    _ ≤ ‖(a : Op × Op).2 (J (basis n))‖ := norm_coe_le_norm _ _
    _ ≤ ‖(a : Op × Op).2‖ * ‖J (basis n)‖ := le_opNorm _ _
    _ ≤ _ := by
      rw [J_basis, norm_smul, norm_basis, mul_one, norm_weight]
      exact mul_le_mul_of_nonneg_right (norm_snd_le (a : Op × Op)) (by positivity)

theorem index_escapes {ι : Type*} {U : Ultrafilter ι} (h : CountablyIncomplete U) :
    ∃ k : ι → ℕ, Tendsto k (U : Filter ι) atTop := by
  classical
  obtain ⟨s, hs, hnot⟩ := h
  have hcomp : (⋂ n, s n)ᶜ ∈ (U : Filter ι) := by
    exact U.compl_mem_iff_notMem.mpr hnot
  have hf : ∀ᶠ i in (U : Filter ι), ∃ n, i ∉ s n := by
    filter_upwards [hcomp] with i hi
    simpa only [Set.mem_compl_iff, Set.mem_iInter, not_forall] using hi
  let k (i : ι) : ℕ := if hi : ∃ n, i ∉ s n then Nat.find hi else 0
  refine ⟨k, tendsto_atTop.mpr ?_⟩
  intro n
  have hfin : ∀ᶠ i in (U : Filter ι), ∀ j < n, i ∈ s j := by
    induction n with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih, hs n] with i hi his j hj
      by_cases e : j = n
      · simpa [e] using his
      · exact hi j (by omega)
  filter_upwards [hf, hfin] with i hi his
  rw [show k i = Nat.find hi by simp [k, hi]]
  by_contra! hlt
  exact Nat.find_spec hi (his _ hlt)

theorem no_ultra_irreducible {ι : Type*} {U : Ultrafilter ι} (h : CountablyIncomplete U) :
    ¬ IrreducibleUltrapower U (fun a x => act a x) := by
  intro hir
  obtain ⟨k, hk⟩ := index_escapes h
  have hxb : NormBounded (fun i => basis (k i)) := ⟨1, fun i => (norm_basis _).le⟩
  have hyb : NormBounded (fun _ : ι => basis 0) := ⟨1, fun _ => (norm_basis _).le⟩
  have hne : ¬ Tendsto (fun i => ‖basis (k i)‖) (U : Filter ι) (𝓝 0) := by
    simp only [norm_basis, tendsto_const_nhds_iff, one_ne_zero, not_false_eq_true]
  obtain ⟨a, ⟨C, hC⟩, ha⟩ := hir _ hxb hne _ hyb
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun i => ((k i : ℝ) + 1)⁻¹) (U : Filter ι) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hnat.comp hk)
  have hlim' : Tendsto (fun i => C * ((k i : ℝ) + 1)⁻¹ +
      ‖act (a i) (basis (k i)) - basis 0‖) (U : Filter ι) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlim.const_mul C).add ha
  have hle (i : ι) : 1 ≤ C * ((k i : ℝ) + 1)⁻¹ + ‖act (a i) (basis (k i)) - basis 0‖ := by
    let v := act (a i) (basis (k i))
    have hc : ‖v 0‖ ≤ C * ((k i : ℝ) + 1)⁻¹ :=
      (leaking_coordinate (a i) (k i)).trans (mul_le_mul_of_nonneg_right (hC i) (by positivity))
    have he : ‖v 0 - 1‖ ≤ ‖v - basis 0‖ := by
      simpa [basis_apply] using (v - basis 0).norm_coe_le_norm 0
    calc
      1 = ‖(1 : ℂ)‖ := by simp
      _ = ‖v 0 - (v 0 - 1)‖ := by congr 1; ring
      _ ≤ ‖v 0‖ + ‖v 0 - 1‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hc he
  have hbad := ge_of_tendsto' hlim' hle
  norm_num at hbad

end WeightedOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297860.main) := by
  intro h
  let : CompleteSpace WeightedOperators.A := WeightedOperators.closed_compatible.completeSpace_coe
  let : Nontrivial WeightedOperators.E := ⟨⟨WeightedOperators.basis 0, 0, by
    intro he
    have hn := congrArg norm he
    rw [WeightedOperators.norm_basis, norm_zero] at hn
    exact one_ne_zero hn⟩⟩
  open WeightedOperators in
  obtain ⟨ι, U, hU, hu⟩ := h ℂ A E act
    ⟨1, fun a x => by simpa only [one_mul] using act_bound a x⟩ act_irreducible
  exact WeightedOperators.no_ultra_irreducible hU hu
