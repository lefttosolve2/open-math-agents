import OMAStatements.S_mo_509270
import Mathlib

open OMA.S_mo_509270
open scoped ContDiff Topology

private abbrev Bivariate := MvPolynomial (Fin 2) ℝ
private noncomputable abbrev X : Bivariate := MvPolynomial.X 0
private noncomputable abbrev Y : Bivariate := MvPolynomial.X 1

private noncomputable def system (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 - v 1 ^ 2, v 1 * (v 0 - v 1 ^ 2)]

private noncomputable def truncations : Fin 2 → Bivariate := ![X - Y ^ 2, X * Y]

private theorem truncation_ok (i : Fin 2) :
    TaylorTruncation 2 (fun v => system v i) (truncations i) := by
  fin_cases i
  · constructor
    · change (X - Y ^ 2).totalDegree ≤ 2
      exact (MvPolynomial.totalDegree_sub _ _).trans (by simp [MvPolynomial.totalDegree_X_pow])
    · apply Asymptotics.IsBigO.of_bound 1
      apply Filter.Eventually.of_forall
      intro v
      change ‖v 0 - v 1 ^ 2 - (X - Y ^ 2).eval v‖ ≤ _
      simp
  · constructor
    · change (X * Y).totalDegree ≤ 2
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · apply Asymptotics.IsBigO.of_bound 1
      apply Filter.Eventually.of_forall
      intro v
      rw [one_mul]
      change ‖v 1 * (v 0 - v 1 ^ 2) - (X * Y).eval v‖ ≤ ‖‖v‖ ^ 3‖
      simp only [map_mul, MvPolynomial.eval_X]
      rw [show v 1 * (v 0 - v 1 ^ 2) - v 0 * v 1 = -(v 1 ^ 3) by ring,
        norm_neg, norm_pow, Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖ ^ 3)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 1) 3

private theorem dimension_bound :
    ringKrullDim (Bivariate ⧸ Ideal.span (Set.range truncations)) ≤ 0 := by
  rw [← Nat.cast_zero, ← Ring.krullDimLE_iff]
  apply Ring.KrullDimLE.mk₀
  intro J hJ
  let I := Ideal.span (Set.range truncations)
  let q : Bivariate →+* Bivariate ⧸ I := Ideal.Quotient.mk I
  let P := J.comap q
  let hprime : P.IsPrime := Ideal.comap_isPrime q J
  have hmem (i : Fin 2) : truncations i ∈ P := by
    change q (truncations i) ∈ J
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))]
    exact J.zero_mem
  have hxpy : X - Y ^ 2 ∈ P := hmem 0
  have hxy : X * Y ∈ P := hmem 1
  have hy3 : Y ^ 3 ∈ P := by
    convert P.sub_mem hxy (P.mul_mem_left Y hxpy) using 1
    ring
  have hy : Y ∈ P := Ideal.IsPrime.mem_of_pow_mem hprime 3 hy3
  have hx : X ∈ P := by
    have h := P.add_mem hxpy (P.mul_mem_left Y hy)
    convert h using 1
    ring
  have hv (i : Fin 2) : MvPolynomial.X i ∈ P := by fin_cases i <;> assumption
  let ev : Bivariate →+* ℝ := MvPolynomial.eval (fun _ => 0)
  have hsurj : Function.Surjective ev := fun z => ⟨MvPolynomial.C z, by simp [ev]⟩
  have hker : RingHom.ker ev ≤ P := by
    have aux (p : Bivariate) : p - MvPolynomial.C (ev p) ∈ P := by
      induction p using MvPolynomial.induction_on with
      | C z => simp [ev]
      | add p q hp hq =>
        convert P.add_mem hp hq using 1
        simp only [map_add]
        ring
      | mul_X p i _ =>
        have hv0 : ev (MvPolynomial.X i) = 0 := by simp [ev]
        rw [map_mul, hv0, mul_zero, map_zero, sub_zero]
        exact P.mul_mem_left p (hv i)
    intro p hp
    have hp0 : ev p = 0 := hp
    simpa [hp0] using aux p
  have hmax : (RingHom.ker ev).IsMaximal := RingHom.ker_isMaximal_of_surjective ev hsurj
  have heq : RingHom.ker ev = P := hmax.eq_of_le hprime.ne_top hker
  have hP : P.IsMaximal := heq ▸ hmax
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le hq (Ideal.ker_le_comap (K := J) q)
  rwa [Ideal.map_comap_of_surjective q hq] at hm

private theorem countable_zero_dim {s : Set (Fin 2 → ℝ)} (hs : SmoothPiece 0 s) :
    s.Countable := by
  obtain ⟨c, _⟩ := hs
  let cSpace := c
  have : DiscreteTopology (Fin 0 → ℝ) := inferInstance
  have : DiscreteTopology s := ChartedSpace.discreteTopology (Fin 0 → ℝ) s
  exact (Set.countable_coe_iff).mp (countable_of_Lindelof_of_discrete (X := s))

private def parabola (t : ℝ) : Fin 2 → ℝ := ![t ^ 2, t]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by
  intro h
  have hf : ContDiff ℝ ∞ system := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [system] <;> fun_prop
  have hd := dimension_bound
  obtain ⟨U, hU, h0, pieces, dims, hcover, hp⟩ :=
    h 2 2 2 system truncations (by decide) (by decide) hf truncation_ok (by simpa using hd)
  have hcount : ({x | system x = 0} ∩ U : Set (Fin 2 → ℝ)).Countable := by
    rw [hcover]
    apply Set.countable_iUnion
    intro i
    have hi : dims i = 0 := by have := (hp i).1; omega
    exact countable_zero_dim (hi ▸ (hp i).2)
  have hinj : Function.Injective parabola := by
    intro a b hab
    simpa [parabola] using congrFun hab (1 : Fin 2)
  have hpre := hcount.preimage hinj
  have hc : Continuous parabola := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [parabola] <;> fun_prop
  have hpre_open := hU.preimage hc
  have hpre_zero : (0 : ℝ) ∈ parabola ⁻¹' U := by
    have he : parabola 0 = 0 := by ext i; fin_cases i <;> simp [parabola]
    simpa only [Set.mem_preimage, he] using h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre_open 0 hpre_zero
  have hsub : Set.Ioo (-r) r ⊆ parabola ⁻¹' ({x | system x = 0} ∩ U) := by
    intro t ht
    refine ⟨?_, hball ?_⟩
    · change system (parabola t) = 0
      ext i
      fin_cases i <;> simp [system, parabola]
    · rwa [Real.ball_eq_Ioo, zero_sub, zero_add]
  have hsmall := (Cardinal.le_aleph0_iff_set_countable).mpr (hpre.mono hsub)
  rw [Cardinal.mk_Ioo_real (by linarith : -r < r)] at hsmall
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hsmall
