import OMAStatements.S_mo_381568

open OMA.S_mo_381568 Filter Topology ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem cancelOp {B : Op F} (u : IsUnit B) (v : F) :
    B (Ring.inverse B v) = v := by
  change (B * Ring.inverse B) v = v
  rw [Ring.mul_inverse_cancel _ u]
  rfl

private theorem fixed {P : Op F} {W : Submodule ℂ F} (h : Projects P W) (v : F) :
    P v = v ↔ v ∈ W := by
  exact ⟨fun e => e ▸ h.1 v, h.2 v⟩

private theorem idem {P : Op F} {W : Submodule ℂ F} (h : Projects P W) :
    P * P = P := by
  ext v
  exact h.2 _ (h.1 v)

variable [FiniteDimensional ℂ F]

private theorem nearUnit {B : E → Op F} {x : E} (d : DifferentiableAt ℂ B x)
    (e : B x = 1) : ∀ᶠ y in 𝓝 x, IsUnit (B y) := by
  exact d.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (B x) by
    rw [e]; exact isUnit_one))

private theorem conjugate {B : E → Op F} {y : E} (d : DifferentiableAt ℂ B y)
    (u : IsUnit (B y)) (R : Op F) :
    DifferentiableAt ℂ (fun z => B z * R * Ring.inverse (B z)) y :=
  (d.mul (differentiableAt_const R)).mul ((differentiableAt_inverse u).comp y d)

private theorem criterion (x : E) (W : E → Submodule ℂ F) :
    HolSub W x ↔ ∃ Q : E → Op F, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ Q y ∧ Projects (Q y) (W y) := by
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨Z, hz⟩ := (W x).exists_isCompl
    let R : Op F := ((W x).projection Z hz).toContinuousLinearMap
    refine ⟨fun y => B y * R * Ring.inverse (B y), ?_⟩
    filter_upwards [h] with y hy
    obtain ⟨d, u, t⟩ := hy
    refine ⟨conjugate d u R, fun v => (t _).2 (Submodule.projection_apply_mem hz _), ?_⟩
    intro v hv
    have m := (t (Ring.inverse (B y) v)).1 (by rwa [cancelOp u])
    have e : R (Ring.inverse (B y) v) = Ring.inverse (B y) v :=
      (Submodule.projection_eq_self_iff hz _).2 m
    change B y (R (Ring.inverse (B y) v)) = v
    rw [e, cancelOp u]
  · rintro ⟨Q, h⟩
    let B : E → Op F := fun y => Q y * Q x + (1 - Q y) * (1 - Q x)
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y := by
      filter_upwards [h] with y hy
      unfold B
      exact (hy.1.mul (differentiableAt_const _)).add
        (((differentiableAt_const (1 : Op F)).sub hy.1).mul (differentiableAt_const _))
    have px := h.self_of_nhds.2
    have e : B x = 1 := by
      unfold B
      simp only [sub_mul, mul_sub, one_mul, mul_one, idem px]
      abel
    refine ⟨B, ?_⟩
    filter_upwards [h, hd, nearUnit hd.self_of_nhds e] with y hy dy u
    have eq : Q y * B y = B y * Q x := by
      unfold B
      rw [mul_add, add_mul, ← mul_assoc, idem hy.2, ← mul_assoc, mul_sub (Q y) 1 (Q y), mul_one,
        idem hy.2, sub_self, zero_mul, mul_assoc, idem px, mul_assoc, sub_mul 1 (Q x) (Q x),
        one_mul, idem px, sub_self, mul_zero]
    refine ⟨dy, u, fun v => ?_⟩
    rw [← fixed hy.2, ← fixed px]
    change (Q y * B y) v = B y v ↔ _
    rw [eq]
    change B y (Q x v) = B y v ↔ _
    constructor
    · intro hv
      have a := congrArg (fun w => Ring.inverse (B y) w) hv
      change (Ring.inverse (B y) * B y) (Q x v) = (Ring.inverse (B y) * B y) v at a
      rw [Ring.inverse_mul_cancel _ u] at a
      exact a
    · exact fun hv => congrArg (B y) hv

omit [FiniteDimensional ℂ F] [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem separates {ι : Type} [Fintype ι] {A : E → Op F} {μ : ι → E → ℂ}
    {P : ι → E → Op F} {y : E} (s : Spectral A μ P y)
    {i j : ι} (ne : i ≠ j) {R : Op F} (r : Projects R (eig A (μ j) y)) :
    P i y * R = 0 := by
  ext v
  exact s.2.2 i j ne _ (r.1 v)

theorem OMA.solution : type_of% @OMA.S_mo_381568.main := by
  classical
  intro E F _ _ _ _ _ x
  refine ⟨criterion x, ?_⟩
  intro ι _ A μ P h
  constructor
  · intro lines
    choose Q hQ using fun i => (criterion x _).mp (lines i)
    have allQ := eventually_all.mpr hQ
    have sx := h.self_of_nhds
    let B : E → Op F := fun y => ∑ j, Q j y * P j x
    have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y := by
      filter_upwards [allQ] with y hy
      exact DifferentiableAt.fun_sum (A := fun j z => Q j z * P j x)
        (fun j _ => (hy j).1.mul (differentiableAt_const _))
    have e : B x = 1 := by
      unfold B
      refine Eq.trans (Finset.sum_congr rfl ?_) sx.1
      intro j _
      ext v
      exact (allQ.self_of_nhds j).2.2 _ ((sx.2.1 j).1 v)
    have inter : ∀ᶠ y in 𝓝 x, ∀ i, P i y * B y = B y * P i x := by
      filter_upwards [h, allQ] with y sy q
      intro i
      unfold B
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i = j
      · subst j
        have a : P i y * Q i y = Q i y := by
          ext v
          exact (sy.2.1 i).2 _ ((q i).2.1 v)
        rw [← mul_assoc, a, mul_assoc, idem (sx.2.1 i)]
      · rw [← mul_assoc, separates sy hij (q j).2, zero_mul, mul_assoc,
          separates sx (Ne.symm hij) (sx.2.1 i), mul_zero]
    intro i
    have eq : P i =ᶠ[𝓝 x] fun y => B y * P i x * Ring.inverse (B y) := by
      filter_upwards [inter, nearUnit hd.self_of_nhds e] with y t u
      rw [← t i, mul_assoc, Ring.mul_inverse_cancel _ u, mul_one]
    filter_upwards [hd, nearUnit hd.self_of_nhds e, eq.eventuallyEq_nhds] with y d u g
    exact (conjugate d u (P i x)).congr_of_eventuallyEq g
  · intro d i
    apply (criterion x _).mpr
    refine ⟨P i, ?_⟩
    filter_upwards [h, d i] with y s dy
    exact ⟨dy, s.2.1 i⟩
