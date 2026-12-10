import OMAStatements.S_mo_81635

open OMA.S_mo_81635
open scoped TensorProduct Topology
open Filter UniformSpace

namespace OMA.P_mo_81635

abbrev V := ℕ → ℝ

lemma finite_support_map {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : V →L[ℝ] B) :
    ∃ s : Finset ℕ, ∀ x : V, (∀ i ∈ s, x i = 0) → T x = 0 := by
  classical
  let U : Set V := {x | ‖T x‖ < 1}
  have ho : IsOpen U := isOpen_lt T.continuous.norm continuous_const
  have hz : (0 : V) ∈ U := by simp [U]
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp ho 0 hz
  refine ⟨s, fun x hx => ?_⟩
  by_contra h
  have hn : 0 < ‖T x‖ := norm_pos_iff.mpr h
  have hm : ‖T (‖T x‖⁻¹ • x)‖ < 1 := hs (by
    intro i hi
    simpa [Pi.smul_apply, hx i hi] using (hu i hi).2)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
    inv_mul_cancel₀ hn.ne'] at hm
  exact (lt_irrefl 1) hm

noncomputable def normedVector {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (x : B) : B := (‖x‖ + 1)⁻¹ • x

lemma normedVector_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (x : B) : ‖normedVector x‖ ≤ 1 := by
  have hp : 0 < ‖x‖ + 1 := by positivity
  rw [normedVector, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div]
  exact (div_le_one hp).mpr (by linarith)

lemma normedVector_smul {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (x : B) : (‖x‖ + 1) • normedVector x = x := by
  rw [normedVector, smul_smul, mul_inv_cancel₀ (by positivity : ‖x‖ + 1 ≠ 0), one_smul]

def Rep {E B : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : E →L[ℝ] B) : Prop :=
  ∃ (a : ℕ → ℝ) (f : ℕ → (E →L[ℝ] ℝ)) (y : ℕ → B) (p : Seminorm ℝ E),
      Summable (fun n => ‖a n‖) ∧ Continuous p ∧
      (∀ n x, ‖f n x‖ ≤ p x) ∧ (∀ n, ‖y n‖ ≤ 1) ∧
      ∀ x, HasSum (fun n => (a n * f n x) • y n) (T x)

lemma rep_comp {E F B : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (T : F →L[ℝ] B) (H : E →L[ℝ] F)
    (h : Rep T) : Rep (T.comp H) := by
  obtain ⟨a, f, y, p, ha, hp, hf, hy, ht⟩ := h
  exact ⟨a, fun i => (f i).comp H, y, p.comp H.toLinearMap,
    ha, hp.comp H.continuous, fun i x => hf i (H x), hy, fun x => ht (H x)⟩

lemma nuclearV {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : V →L[ℝ] B) : Rep T := by
  classical
  obtain ⟨s, hs⟩ := finite_support_map T
  let z : ℕ → B := fun i => T (Pi.single i 1)
  let a : ℕ → ℝ := fun i => if i ∈ s then ‖z i‖ + 1 else 0
  let f : ℕ → V →L[ℝ] ℝ := fun i => if i ∈ s then ContinuousLinearMap.proj i else 0
  let p : Seminorm ℝ V := ∑ i ∈ s, (LinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) i).toSeminorm
  refine ⟨a, f, fun i => normedVector (z i), p, ?_, ?_, ?_, fun i => normedVector_le (z i), ?_⟩
  · exact (hasSum_sum_of_ne_finset_zero (s := s) (by intro i hi; simp [a, hi])).summable
  · exact Seminorm.continuous_finsetSum (fun i _ =>
      (continuous_apply (A := fun _ : ℕ => ℝ) i).norm)
  · intro i x
    by_cases hi : i ∈ s
    · simp only [f, hi, if_pos, ContinuousLinearMap.proj_apply]
      change ‖x i‖ ≤ FunLike.coeAddMonoidHom _ _ _ (∑ j ∈ s,
        (LinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) j).toSeminorm) x
      simp_rw [map_sum, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) hi
    · simp [f, hi, apply_nonneg]
  · intro x
    have he : T x = ∑ i ∈ s, x i • z i := by
      have h := hs (x - ∑ i ∈ s, x i • Pi.single i (1 : ℝ)) (by
        intro i hi
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [Pi.single_eq_of_ne hji.symm]
        · exact fun h => (h hi).elim)
      simpa [map_sub, map_sum, map_smul, z, sub_eq_zero] using h
    have hs' : HasSum (fun i => (a i * f i x) • normedVector (z i))
        (∑ i ∈ s, (a i * f i x) • normedVector (z i)) :=
      hasSum_sum_of_ne_finset_zero (by intro i hi; simp [a, hi])
    have eq : (∑ i ∈ s, (a i * f i x) • normedVector (z i)) = T x := by
      rw [he]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [a, f, hi, if_pos, ContinuousLinearMap.proj_apply]
      rw [mul_comm, ← smul_smul, normedVector_smul]
    rwa [eq] at hs' 

lemma nuclearR {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : ℝ →L[ℝ] B) : Rep T := by
  let z := T 1
  let a : ℕ → ℝ := fun n => if n = 0 then ‖z‖ + 1 else 0
  refine ⟨a, fun _ => ContinuousLinearMap.id ℝ ℝ, fun _ => normedVector z,
    normSeminorm ℝ ℝ, ?_, continuous_norm, ?_, fun _ => normedVector_le z, ?_⟩
  · exact (hasSum_sum_of_ne_finset_zero (s := {0}) (by intro i hi; simp_all [a])).summable
  · intro n x
    rfl
  · intro x
    have h : T x = x • z := by simpa [z] using T.map_smul x (1 : ℝ)
    change HasSum (fun i => (a i * x) • normedVector z) (T x)
    have hs : HasSum (fun i => (a i * x) • normedVector z)
        (∑ i ∈ ({0} : Finset ℕ), (a i * x) • normedVector z) :=
      hasSum_sum_of_ne_finset_zero (by intro i hi; simp_all [a])
    simp only [Finset.sum_singleton] at hs
    change HasSum (fun i => (a i * x) • normedVector z) (( (‖z‖ + 1) * x) • normedVector z) at hs
    rw [mul_comm, ← smul_smul, normedVector_smul] at hs
    rwa [h]

lemma interpolate {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [PolynormableSpace ℝ E]
    (g : E →ₗ[ℝ] ℝ) (s : Finset E) :
    ∃ f : WeakDual ℝ E, ∀ x ∈ s, f x = g x := by
  let S := Submodule.span ℝ (s : Set E)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let l : S →ₗ[ℝ] ℝ := g.comp S.subtype
  obtain ⟨f, hf⟩ := StrongDual.exists_extension S (⟨l, l.continuous_of_finiteDimensional⟩ : StrongDual ℝ S)
  exact ⟨f.toWeakDual, fun x hx => hf ⟨x, Submodule.subset_span hx⟩⟩

end OMA.P_mo_81635

open OMA.P_mo_81635


set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81635.main) := by
  classical
  intro h
  let E := ULift.{_} ℕ → ℝ
  let W := ULift.{_} ℝ
  let A : E ≃L[ℝ] V := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : ℕ => ℝ) Equiv.ulift
  let C : W ≃L[ℝ] ℝ := ContinuousLinearEquiv.ulift
  have hE : IsNuclear ℝ E := by
    intro B _ _ _ T
    have hr := rep_comp (T.comp A.symm.toContinuousLinearMap) A.toContinuousLinearMap
      (nuclearV (T.comp A.symm.toContinuousLinearMap))
    change Rep T
    have eq : (T.comp A.symm.toContinuousLinearMap).comp A.toContinuousLinearMap = T := by
      ext x
      simp
    rwa [eq] at hr
  have hW : IsNuclear ℝ W := by
    intro B _ _ _ T
    have hr := rep_comp (T.comp C.symm.toContinuousLinearMap) C.toContinuousLinearMap
      (nuclearR (T.comp C.symm.toContinuousLinearMap))
    change Rep T
    have eq : (T.comp C.symm.toContinuousLinearMap).comp C.toContinuousLinearMap = T := by
      ext x
      simp
    rwa [eq] at hr
  obtain ⟨e, he⟩ := h ℝ E W hE hW
  obtain ⟨g₀, hg⟩ := Module.exists_dual_forall_apply_eq_one
    ((Pi.linearIndependent_single_one ℕ ℝ).linearIndepOn Set.univ)
  let g : E →ₗ[ℝ] ℝ := g₀.comp A.toLinearMap
  choose f hf using interpolate g
  let L : WeakDual ℝ E →ₗ[ℝ] (WeakDual ℝ E ⊗[ℝ] W) :=
    (TensorProduct.mk ℝ (WeakDual ℝ E) W).flip (ULift.up 1)
  have hL : Continuous L := by
    apply WithSeminorms.continuous_of_continuous_comp
      (q := projectiveSeminorms ℝ E W) ⟨rfl⟩ L
    intro p
    exact p.property.comp (continuous_id.prodMk continuous_const)
  letI : UniformSpace (WeakDual ℝ E) := IsTopologicalAddGroup.rightUniformSpace _
  letI : IsUniformAddGroup (WeakDual ℝ E) := isUniformAddGroup_of_addCommGroup
  have hc : Cauchy (map f atTop) := by
    rw [cauchy_map_iff', uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
    apply (tendsto_iff_forall_eval_tendsto_topDualPairing (x := 0)).mpr
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [(eventually_ge_atTop ({x} : Finset E)).prod_mk
      (eventually_ge_atTop ({x} : Finset E))] with p hp
    have h₁ := hf p.1 x (hp.1 (by simp))
    have h₂ := hf p.2 x (hp.2 (by simp))
    change (0 : ℝ) = f p.2 x - f p.1 x
    rw [h₁, h₂, sub_self]
  have hcu := hc.map (uniformContinuous_addMonoidHom_of_continuous (f := L.toAddMonoidHom) hL)
  have hcc := hcu.map (Completion.uniformContinuous_coe (α := WeakDual ℝ E ⊗[ℝ] W))
  rw [map_map, map_map] at hcc
  obtain ⟨t, ht⟩ := cauchy_map_iff_exists_tendsto.mp hcc
  have ht' (x : E) : C (e t x) = g x := by
    let ev := tensorEvaluation ℝ E W x
    have hu := (C.continuous.tendsto _).comp
      (((ev.toLinearMap.toAddMonoidHom.continuous_extension ev.continuous).tendsto t).comp ht)
    have hv : Tendsto (fun s : Finset E => f s x) atTop (𝓝 (g x)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({x} : Finset E)] with s hs
      exact (hf s x (hs (by simp))).symm
    have h_eq : (fun s : Finset E => f s x) = (fun s => C (completedEvaluation ℝ E W x (↑(L (f s)) : Completion (WeakDual ℝ E ⊗[ℝ] W)))) := by
      funext s
      change f s x = C (ev.toLinearMap.toAddMonoidHom.extension ev.continuous (↑(L (f s)) : Completion (WeakDual ℝ E ⊗[ℝ] W)))
      have hc' := AddMonoidHom.extension_coe ev.toLinearMap.toAddMonoidHom ev.continuous (L (f s))
      calc
        f s x = C (ev (L (f s))) := by
          simp [ev, tensorEvaluation, L, LinearMap.lsmul, C]
          change f s x = f s x * 1
          simp
        _ = _ := congrArg C hc'.symm
    rw [he]
    apply tendsto_nhds_unique ?_ hv
    rw [h_eq]
    exact hu
  let T := C.toContinuousLinearMap.comp ((e t).comp A.symm.toContinuousLinearMap)
  obtain ⟨s, hs⟩ := finite_support_map T
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have hh := hs (Pi.single n 1) (by
    intro i hi
    exact Pi.single_eq_of_ne (show i ≠ n from fun hin => hn (hin ▸ hi)) _)
  change C (e t (A.symm (Pi.single n 1))) = 0 at hh
  rw [ht'] at hh
  change g₀ (A (A.symm (Pi.single n 1))) = 0 at hh
  rw [A.apply_symm_apply, hg n (Set.mem_univ n)] at hh
  exact one_ne_zero hh
