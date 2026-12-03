import OMAStatements.S_mo_105598

open OMA.S_mo_105598
open scoped BigOperators

namespace OMA.IntervalDescent

private def right (u : Y) : X :=
  ⟨u.val, by constructor <;> linarith [u.property.1, u.property.2]⟩

private def left (u : Y) : X := reflect (right u)

private theorem orbit_right (u : Y) : orbit (right u) = u :=
  Subtype.ext (abs_of_nonneg u.property.1)

private theorem orbit_left (u : Y) : orbit (left u) = u :=
  Subtype.ext (by change |-(u : ℝ)| = (u : ℝ); rw [abs_neg, abs_of_nonneg u.property.1])

private theorem right_orbit (x : X) (hx : 0 ≤ x.val) : right (orbit x) = x :=
  Subtype.ext (abs_of_nonneg hx)

private theorem left_orbit (x : X) (hx : x.val ≤ 0) : left (orbit x) = x :=
  Subtype.ext (by change -|x.val| = x.val; rw [abs_of_nonpos hx, neg_neg])

private noncomputable def r (f : C(X, ℂ)) : C(Y, ℂ) :=
  f.comp ⟨right, continuous_subtype_val.subtype_mk _⟩

private noncomputable def l (f : C(X, ℂ)) : C(Y, ℂ) :=
  f.comp ⟨left, continuous_subtype_val.neg.subtype_mk _⟩

private theorem r_apply (f : C(X, ℂ)) (u : Y) : r f u = f (right u) := rfl

private theorem l_apply (f : C(X, ℂ)) (u : Y) : l f u = f (left u) := rfl

private noncomputable def restriction : C(X, ℂ) →+* C(Y, ℂ) where
  toFun := r
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem restriction_pullback :
    restriction.comp pullback = RingHom.id C(Y, ℂ) := by
  ext f u
  change f (orbit (right u)) = f u
  rw [orbit_right]

private noncomputable def onLeft (d : C(Y, ℝ)) (hd : d 0 = 0) : C(X, ℂ) where
  toFun x := if x.val < 0 then (d (orbit x) : ℂ) else 0
  continuous_toFun := by
    apply Continuous.if _ (Complex.continuous_ofReal.comp
      (d.continuous.comp (continuous_subtype_val.abs.subtype_mk _))) continuous_const
    intro x hx
    have hzero : x.val = 0 :=
      frontier_lt_subset_eq continuous_subtype_val continuous_const hx
    have ho : orbit x = 0 := Subtype.ext (by change |x.val| = 0; simp [hzero])
    change (d (orbit x) : ℂ) = 0
    rw [ho, hd, Complex.ofReal_zero]

private theorem ratioContinuous (n : C(Y, ℂ)) (d : C(Y, ℝ))
    (hd : d 0 = 0) (hpos : ∀ u : Y, u ≠ 0 → 0 < d u)
    (hb : ∀ u, ‖n u‖ ≤ (d u)^2) :
    Continuous (fun u : Y => n u / (d u : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp d.continuous.continuousAt ε hε
    refine ⟨δ, hδ, fun v hv => ?_⟩
    rw [hd, Complex.ofReal_zero, div_zero, dist_zero_right]
    by_cases hzero : v = 0
    · simp [hzero, hd, hε]
    · have hp := hpos v hzero
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
      have hs := hnear hv
      rw [hd, Real.dist_eq, sub_zero] at hs
      exact ((div_le_iff₀ hp).mpr (by simpa [pow_two] using hb v)).trans_lt
        ((le_abs_self _).trans_lt hs)
  · exact n.continuous.continuousAt.div
      (Complex.continuous_ofReal.comp d.continuous).continuousAt
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos u hu)))

private theorem pullback_flat : pullback.Flat := by
  let _ : Algebra C(Y, ℂ) C(X, ℂ) := pullback.toAlgebra
  change Module.Flat C(Y, ℂ) C(X, ℂ)
  apply Module.Flat.iff_forall_isTrivialRelation.mpr
  intro m a f h
  let n (i : Fin m) : C(Y, ℂ) := l (f i) - r (f i)
  have hn (i : Fin m) : n i 0 = 0 := by
    change f i (left 0) - f i (right 0) = 0
    have he : left 0 = right 0 := Subtype.ext (by change -(0 : ℝ) = 0; simp)
    simp [he]
  let v : C(Y, ℝ) := ⟨fun u => u.val + ∑ i, ‖n i u‖,
    continuous_subtype_val.add (continuous_finsetSum _ fun i _ => (n i).continuous.norm)⟩
  let d : C(Y, ℝ) := ⟨fun u => Real.sqrt (v u), Real.continuous_sqrt.comp v.continuous⟩
  have hv (u : Y) : 0 ≤ v u :=
    add_nonneg u.property.1 (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hz : d 0 = 0 := by
    change Real.sqrt ((0 : ℝ) + ∑ i, ‖n i 0‖) = 0
    simp [hn]
  have hp (u : Y) (hu : u ≠ 0) : 0 < d u := by
    have hval : 0 < u.val := lt_of_le_of_ne u.property.1
      (fun he => hu (Subtype.ext he.symm))
    exact Real.sqrt_pos.2
      (add_pos_of_pos_of_nonneg hval (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hb (i : Fin m) (u : Y) : ‖n i u‖ ≤ (d u)^2 := by
    change ‖n i u‖ ≤ Real.sqrt (v u)^2
    rw [Real.sq_sqrt (hv u)]
    exact (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => norm_nonneg (n j u))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left u.property.1)
  let c (i : Fin m) : C(Y, ℂ) :=
    ⟨fun u => n i u / (d u : ℂ), ratioContinuous (n i) d hz hp (hb i)⟩
  have hprod (i : Fin m) (u : Y) : c i u * (d u : ℂ) = n i u := by
    by_cases hu : u = 0
    · simp [hu, hz, hn]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hp u hu)))
  let b (i : Fin m) (j : Fin 2) : C(Y, ℂ) := if j = 0 then r (f i) else c i
  let e (j : Fin 2) : C(X, ℂ) := if j = 0 then 1 else onLeft d hz
  have sm (g : C(Y, ℂ)) (k : C(X, ℂ)) (x : X) :
      (g • k) x = g (orbit x) * k x := rfl
  refine ⟨2, b, e, ?_, ?_⟩
  · intro i
    apply ContinuousMap.ext
    intro x
    simp only [Fin.sum_univ_two, b, e, if_true, Fin.isValue,
      Fin.reduceEq, if_false, ContinuousMap.add_apply, sm, ContinuousMap.one_apply, mul_one]
    change f i x = f i (right (orbit x)) +
      c i (orbit x) * (if x.val < 0 then (d (orbit x) : ℂ) else 0)
    by_cases hx : x.val < 0
    · rw [if_pos hx, hprod]
      change f i x = f i (right (orbit x)) +
        (f i (left (orbit x)) - f i (right (orbit x)))
      rw [left_orbit x hx.le]
      ring
    · rw [if_neg hx, right_orbit x (le_of_not_gt hx), mul_zero, add_zero]
  · intro j
    apply ContinuousMap.ext
    intro u
    have hr := congrArg (fun g : C(X, ℂ) => g (right u)) h
    have hl := congrArg (fun g : C(X, ℂ) => g (left u)) h
    simp only [ContinuousMap.sum_apply, ContinuousMap.zero_apply, sm, orbit_right] at hr
    simp only [ContinuousMap.sum_apply, ContinuousMap.zero_apply, sm, orbit_left] at hl
    fin_cases j
    · simpa [b, r_apply] using hr
    · have hs : (∑ i, a i u * n i u) = 0 := by
        simpa only [n, ContinuousMap.sub_apply, r_apply, l_apply,
          mul_sub, Finset.sum_sub_distrib, hr, hl, sub_zero]
      have he : (∑ i, a i u * c i u) * (d u : ℂ) = 0 := by
        rw [Finset.sum_mul]
        simpa only [mul_assoc, hprod] using hs
      simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.zero_apply, b]
      by_cases hu : u = 0
      · simp [hu, c, hz]
      · have hne := Complex.ofReal_ne_zero.mpr (ne_of_gt (hp u hu))
        have hh := (mul_eq_zero.mp he).resolve_right hne
        simpa using hh

theorem result : type_of% @OMA.S_mo_105598.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact Subtype.ext (neg_neg x.val)
  · exact ⟨right 0, Subtype.ext (by change -(0 : ℝ) = 0; simp)⟩
  · refine ⟨right 1, ?_⟩
    intro h
    have he := congrArg Subtype.val h
    change -(1 : ℝ) = 1 at he
    norm_num at he
  · intro f
    constructor
    · intro hf
      refine ⟨r f, ?_⟩
      apply ContinuousMap.ext
      intro x
      change f (right (orbit x)) = f x
      by_cases hx : 0 ≤ x.val
      · rw [right_orbit x hx]
      · rw [← hf (right (orbit x))]
        exact congrArg f (left_orbit x (le_of_not_ge hx))
    · rintro ⟨g, rfl⟩ x
      change g (orbit (reflect x)) = g (orbit x)
      exact congrArg g (Subtype.ext (abs_neg x.val))
  · refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
      ⟨pullback_flat, fun p => ⟨PrimeSpectrum.comap restriction p, ?_⟩⟩
    rw [← PrimeSpectrum.comap_comp_apply, restriction_pullback, PrimeSpectrum.comap_id]

end OMA.IntervalDescent

theorem OMA.solution : type_of% @OMA.S_mo_105598.main := by
  exact OMA.IntervalDescent.result
