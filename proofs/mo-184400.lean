import OMAStatements.S_mo_184400
import Mathlib

open MeasureTheory MeasureTheory.Measure ContinuousMap OMA.S_mo_184400

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OMA.S_mo_184400.main := by
  classical
  intro G X _ _ _ _ _ _ _ _ _ _ _ μ _ _
  let odd : Set C(X, ℂ) := OrbitOdd μ
  let A := NonUnitalAlgebra.adjoin ℂ odd
  have orbitContinuous (f : C(X, ℂ)) (x : X) :
      Continuous (fun g : G => f (g • x)) := by fun_prop
  have orbitIntegrable (f : C(X, ℂ)) (x : X) :
      Integrable (fun g : G => f (g • x)) μ := (orbitContinuous f x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  let integralG (f : C(G, ℂ)) : ℂ := ∫ g, f g ∂μ
  have intCont : Continuous integralG := by
    apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro f h
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    change ‖(∫ g, f g ∂μ) - ∫ g, h g ∂μ‖ ≤ ‖f - h‖
    rw [← integral_sub
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all μ fun g => (f - h).norm_coe_le_norm g))
  let avg (f : C(X, ℂ)) : C(X, ℂ) :=
    ⟨fun x => ∫ g, f (g • x) ∂μ, by
      let F : C(X × G, ℂ) := ⟨fun p => f (p.2 • p.1), by fun_prop⟩
      exact intCont.comp F.curry.continuous⟩
  have avg_inv (f : C(X, ℂ)) (g : G) (x : X) : avg f (g • x) = avg f x := by
    change (∫ h, f (h • (g • x)) ∂μ) = ∫ h, f (h • x) ∂μ
    simp_rw [← mul_smul]
    exact integral_mul_right_eq_self (fun h : G => f (h • x)) g
  have avg_sub (f : C(X, ℂ)) : f - avg f ∈ odd := by
    intro x
    change (∫ g, f (g • x) - avg f (g • x) ∂μ) = 0
    simp_rw [avg_inv]
    rw [integral_sub (orbitIntegrable f x) (integrable_const _)]
    rw [integral_const]
    change (∫ a, f (a • x) ∂μ) - (μ Set.univ).toReal • (∫ a, f (a • x) ∂μ) = 0
    simp
  have absorb_gen (f h : C(X, ℂ)) (hh : h ∈ odd) : f * h ∈ A := by
    have h1 : avg f * h ∈ odd := by
      intro x
      change (∫ g, avg f (g • x) * h (g • x) ∂μ) = 0
      simp_rw [avg_inv]
      rw [integral_const_mul, hh x, mul_zero]
    have h2 := A.mul_mem (NonUnitalAlgebra.subset_adjoin ℂ (avg_sub f))
      (NonUnitalAlgebra.subset_adjoin ℂ hh)
    simpa [sub_mul, add_comm, add_left_comm, add_assoc] using
      A.add_mem (NonUnitalAlgebra.subset_adjoin ℂ h1) h2
  have absorb (h : C(X, ℂ)) (hh : h ∈ A) : ∀ f : C(X, ℂ), f * h ∈ A := by
    induction hh using NonUnitalAlgebra.adjoin_induction with
    | mem h hh => exact fun f => absorb_gen f h hh
    | zero => exact fun f => by simp
    | add x y _ _ hx hy => exact fun f => by rw [mul_add]; exact A.add_mem (hx f) (hy f)
    | mul x y _ hy hx _ =>
      exact fun f => by rw [← mul_assoc]; exact A.mul_mem (hx f) hy
    | smul r x _ hx => exact fun f => by rw [mul_smul_comm]; exact A.smul_mem r (hx f)
  let I : Ideal C(X, ℂ) :=
    { carrier := A
      zero_mem' := A.zero_mem
      add_mem' := A.add_mem
      smul_mem' := fun f h hh => absorb h hh f }
  let U : Set X := {x | ∃ g : G, g • x ≠ x}
  have hset : setOfIdeal I = U := by
    ext x
    rw [mem_setOfIdeal]
    constructor
    · rintro ⟨f, hf, hn⟩
      by_contra hx
      have hfix (g : G) : g • x = x := by
        by_contra hg
        exact hx ⟨g, hg⟩
      have hzero (h : C(X, ℂ)) (hh : h ∈ A) : h x = 0 := by
        induction hh using NonUnitalAlgebra.adjoin_induction with
        | mem h hh =>
          have he : (∫ g : G, h (g • x) ∂μ) = 0 := hh x
          simp_rw [hfix] at he
          simpa using he
        | zero => rfl
        | add f g _ _ ha hb =>
          change f x + g x = 0
          rw [ha, hb, add_zero]
        | mul f g _ _ ha _ =>
          change f x * g x = 0
          rw [ha, zero_mul]
        | smul c f _ ha =>
          change c * f x = 0
          rw [ha, mul_zero]
      exact hn (hzero f hf)
    · rintro ⟨g, hg⟩
      obtain ⟨h, hh0, hh1, _⟩ :=
        exists_continuous_zero_one_of_isClosed (X := X) (s := {g • x}) (t := {x})
          isClosed_singleton isClosed_singleton (by simpa using hg)
      let f : C(X, ℂ) := ⟨fun y => (h y : ℂ), by fun_prop⟩
      let translated : C(X, ℂ) := ⟨fun y => f (g • y), by fun_prop⟩
      let w := f - translated
      have hw : w ∈ odd := by
        intro y
        change (∫ a, f (a • y) - translated (a • y) ∂μ) = 0
        rw [integral_sub (orbitIntegrable f y) (orbitIntegrable translated y)]
        change (∫ a, f (a • y) ∂μ) - (∫ a, f (g • (a • y)) ∂μ) = 0
        simp_rw [← mul_smul, mul_comm g]
        rw [integral_mul_right_eq_self (fun a : G => f (a • y)) g, sub_self]
      refine ⟨w, NonUnitalAlgebra.subset_adjoin ℂ hw, ?_⟩
      have hone := hh1 (Set.mem_singleton x)
      have hzero := hh0 (Set.mem_singleton (g • x))
      change (h x : ℂ) - (h (g • x) : ℂ) ≠ 0
      rw [hone, hzero]
      norm_num
  change closure (I : Set C(X, ℂ)) = _
  rw [← Ideal.coe_closure, ← idealOfSet_ofIdeal_eq_closure, hset]
  ext f
  simp [mem_idealOfSet, U]
