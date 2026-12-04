import OMAStatements.S_mo_451253

/-!
# Proof of the smooth-basis Darboux criterion and counterexample

Source: NicAG, https://mathoverflow.net/questions/451253 (CC BY-SA 4.0).
Credit: @thomasharvey94.
-/
open Finset Set Filter OMA.S_mo_451253
open scoped BigOperators Topology
noncomputable section
namespace DarbouxProof

theorem smooth : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => coord p.1 p.2) := by
  unfold coord
  exact contDiff_snd.add (((Real.contDiff_arctan.comp contDiff_fst).mul
    (Real.contDiff_sin.comp (contDiff_snd.mul contDiff_const))).div_const 10)

theorem yDeriv (x y : ℝ) : HasDerivAt (coord x)
    (1 + Real.arctan x * (Real.cos (y * Real.pi) * Real.pi) / 10) y := by
  change HasDerivAt (fun t : ℝ => t + Real.arctan x * Real.sin (t*Real.pi) / 10) _ y
  simpa [Pi.add_def, id] using (hasDerivAt_id y).add
    ((((hasDerivAt_id y).mul_const Real.pi).sin.const_mul (Real.arctan x)).div_const 10)

theorem positive_y (x y : ℝ) : 0 < deriv (coord x) y := by
  rw [(yDeriv x y).deriv]
  have ha : |Real.arctan x| < 2 := abs_lt.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four],
    by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]⟩
  have hcos := Real.abs_cos_le_one (y*Real.pi)
  have h₁ : |Real.arctan x * (Real.cos (y * Real.pi) * Real.pi)| ≤ (2:ℝ)*(1*4) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_mul ha.le (mul_le_mul hcos Real.pi_lt_four.le Real.pi_pos.le (by norm_num))
      (by positivity) (by norm_num)
  have := neg_abs_le (Real.arctan x * (Real.cos (y * Real.pi) * Real.pi))
  linarith

theorem curve_zero (j : ℕ) (x y : ℝ) : curve j x y = 0 ↔ y = j := by
  have hm : StrictMono (coord x) := strictMono_of_deriv_pos (positive_y x)
  have fix : coord x (j : ℝ) = j := by simp [coord, Real.sin_nat_mul_pi]
  rw [curve, sub_eq_zero]
  exact ⟨fun h => hm.injective (h.trans fix.symm), fun h => h ▸ fix⟩

theorem poles {n : ℕ} {a w : Fin n → ℝ} (inj : Function.Injective a)
    {S : Set ℝ} (inf : S.Infinite) (avoid : ∀ x ∈ S, ∀ i, x ≠ a i)
    (zero : ∀ x ∈ S, ∑ i, w i / (x-a i) = 0) : ∀ i, w i = 0 := by
  classical
  let P : Polynomial ℝ := ∑ i, Polynomial.C (w i) *
    ∏ j ∈ (Finset.univ.erase i), (Polynomial.X - Polynomial.C (a j))
  have evalP (x : ℝ) : P.eval x =
      ∑ i, w i * ∏ j ∈ (Finset.univ.erase i), (x-a j) := by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have vanish : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply inf.mono
    intro x hx
    change P.eval x = 0
    rw [evalP]
    calc
      _ = ∑ i, (w i / (x-a i)) * ∏ j, (x-a j) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_prod_erase Finset.univ (fun j => x-a j) (Finset.mem_univ i)]
        field_simp [sub_ne_zero.mpr (avoid x hx i)]
      _ = _ := by rw [← Finset.sum_mul, zero x hx, zero_mul]
  intro i
  have e := evalP (a i)
  rw [vanish, Polynomial.eval_zero] at e
  rw [Finset.sum_eq_single i] at e
  · have nz : (∏ j ∈ Finset.univ.erase i, (a i - a j)) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (inj h).symm)
    exact (mul_eq_zero.mp e.symm).resolve_right nz
  · intro j _ hji
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ _⟩
    rw [Finset.prod_eq_zero hi (by simp), mul_zero]
  · simp

theorem factor (j : ℕ) (x y : ℝ) : curve j x y = (y-j) * unitFactor j x y := by
  have hsin : Real.sin (y*Real.pi) = (-1:ℝ)^j * Real.sin ((y-j)*Real.pi) := by
    convert Real.sin_add_nat_mul_pi ((y-j)*Real.pi) j using 2
    ring
  have hsc : (y-j)*Real.pi * Real.sinc ((y-j)*Real.pi) = Real.sin ((y-j)*Real.pi) := by
    by_cases h : (y-j)*Real.pi = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h]
      rw [mul_div_assoc', mul_comm, mul_div_cancel_right₀ _ h]
  unfold curve coord unitFactor sincFactor
  rw [hsin, ← hsc]
  ring

theorem unit_pos (j : ℕ) (x y : ℝ) : 0 < unitFactor j x y := by
  have ha : |Real.arctan x| ≤ 2 := abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan x, Real.pi_lt_four],
    by linarith [Real.arctan_lt_pi_div_two x, Real.pi_lt_four]⟩
  have hb : |sincFactor j y| ≤ 4/10 := by
    simp only [sincFactor, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 10)]
    have h := mul_le_mul (Real.abs_sinc_le_one ((y-j)*Real.pi)) Real.pi_lt_four.le
      Real.pi_pos.le (by norm_num : (0:ℝ)≤1)
    linarith
  have hh := mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
  rw [← abs_mul] at hh
  have ht := neg_abs_le (Real.arctan x * sincFactor j y)
  unfold unitFactor
  linarith

theorem cofactor_spec (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => cofactor j p.1 p.2) ∧
    ∀ x y, HasDerivAt (fun t => curve j t y) (cofactor j x y * curve j x y) x := by
  have hc : Continuous (fun p : ℝ × ℝ => sincFactor j p.2) := by
    unfold sincFactor
    exact ((continuous_const.mul (Real.continuous_sinc.comp
      ((continuous_snd.sub continuous_const).mul continuous_const))).mul continuous_const).div_const _
  constructor
  · unfold cofactor
    have hden : Continuous (fun p : ℝ × ℝ => unitFactor j p.1 p.2) :=
      continuous_const.add ((Real.continuous_arctan.comp continuous_fst).mul hc)
    have hn : Continuous (fun p : ℝ × ℝ => 1 / (1 + p.1^2) * sincFactor j p.2) :=
      (continuous_const.div (continuous_const.add (continuous_fst.pow 2))
        (fun p : ℝ × ℝ => (show (1:ℝ)+p.1^2 ≠ 0 by positivity))).mul hc
    exact hn.div hden (fun p => (unit_pos j p.1 p.2).ne')
  · intro x y
    simp_rw [factor]
    have hd := ((((Real.hasDerivAt_arctan x).mul_const (sincFactor j y)).const_add 1).const_mul (y-j))
    apply hd.congr_deriv
    unfold cofactor
    field_simp [(unit_pos j x y).ne']

theorem xDeriv (x y : ℝ) : HasDerivAt (fun t => coord t y)
    (1 / (1+x^2) * Real.sin (y*Real.pi) / 10) x := by
  simpa [coord, Pi.add_def] using (((Real.hasDerivAt_arctan x).mul_const (Real.sin (y*Real.pi))).div_const 10).const_add y

theorem rigidity {n : ℕ} {a : Fin n → ℕ} (inj : Function.Injective a) (w : Fin n → ℝ)
    {y lo hi d : ℝ} (hy : Real.sin (y*Real.pi) ≠ 0) (hlt : lo < hi)
    (h : ∀ x ∈ Set.Ioo lo hi, logProduct a w x y = d) : ∀ i, w i = 0 := by
  have away (x : ℝ) (i : Fin n) : curve (a i) x y ≠ 0 := by
    intro hz
    have := (curve_zero _ _ _).mp hz
    subst y
    exact hy (Real.sin_nat_mul_pi _)
  have inject : Function.Injective (fun x => coord x y) := by
    intro x t eq
    apply Real.arctan_injective
    unfold coord at eq
    have e : Real.arctan x * Real.sin (y*Real.pi) =
        Real.arctan t * Real.sin (y*Real.pi) := by linarith
    exact mul_right_cancel₀ hy e
  apply poles (a := fun i => (a i : ℝ)) (fun i j hij => inj (Nat.cast_inj.mp hij))
    ((Set.Ioo_infinite hlt).image inject.injOn)
  · rintro _ ⟨x, _, rfl⟩ i he
    exact away x i (sub_eq_zero.mpr he)
  · rintro _ ⟨x, hx, rfl⟩
    let v := 1/(1+x^2)*Real.sin (y*Real.pi)/10
    have hv : v ≠ 0 := by dsimp [v]; positivity
    have hf : HasDerivAt (fun t => logProduct a w t y)
        (∑ i, w i * (v / curve (a i) x y)) x := by
      apply HasDerivAt.fun_sum
      intro i _
      exact (((xDeriv x y).sub_const (a i : ℝ)).log (away x i)).const_mul (w i)
    have here : (fun t => logProduct a w t y) =ᶠ[𝓝 x] (fun _ => d) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun t ht => h t ht
    have hz := hf.unique ((hasDerivAt_const x d).congr_of_eventuallyEq here)
    have hr : (∑ i, w i / (coord x y - (a i : ℝ))) * v = 0 := by
      rw [Finset.sum_mul]
      convert hz using 1
      apply Finset.sum_congr rfl
      intro i _
      unfold curve
      ring
    exact (mul_eq_zero.mp hr).resolve_right hv

theorem smooth_observable {F : ℝ → ℝ} (smoothF : ContDiff ℝ 1 F)
    (inv : ∀ x y : ℝ, F (coord x y) = F (coord 0 y)) : ∀ y z : ℝ, F y = F z := by
  have prod_zero (y : ℝ) : deriv F y * Real.sin (y*Real.pi) = 0 := by
    have hd : HasDerivAt (fun t => coord t y) (Real.sin (y*Real.pi) / 10) 0 := by
      simpa [coord, Pi.add_def] using (((Real.hasDerivAt_arctan 0).mul_const
        (Real.sin (y*Real.pi))).div_const 10).const_add y
    have e := ((smoothF.differentiable_one (coord 0 y)).hasDerivAt.comp 0 hd).unique
      ((hasDerivAt_const 0 (F (coord 0 y))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun t => inv t y)))
    simp [coord] at e
    rcases e with h | h <;> simp [h]
  apply is_const_of_deriv_eq_zero smoothF.differentiable_one
  intro y
  by_contra hn
  have he : ∀ᶠ t in 𝓝 y, deriv F t ≠ 0 :=
    (smoothF.continuous_deriv le_rfl).continuousAt.eventually_ne hn
  have hs : (fun t => Real.sin (t*Real.pi)) =ᶠ[𝓝 y] (fun _ => 0) :=
    he.mono fun t ht => (mul_eq_zero.mp (prod_zero t)).resolve_left ht
  have hc := (((hasDerivAt_id y).mul_const Real.pi).sin).unique
    ((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hs)
  have hsc : Real.sin (y*Real.pi) = 0 := (mul_eq_zero.mp (prod_zero y)).resolve_left hn
  have hcos : Real.cos (y*Real.pi) = 0 := by
    simpa [Real.pi_ne_zero] using hc
  simpa [hsc, hcos] using Real.sin_sq_add_cos_sq (y*Real.pi)

theorem speed_pos (x y : ℝ) : 0 < speed x y := by
  unfold speed
  positivity

theorem speed_nonpoly (P : Polynomial ℝ) :
    ¬ ∀ x : ℝ, P.eval x = speed x (1/2) := by
  intro h
  have hs : Real.sin ((1/2:ℝ)*Real.pi) = 1 := by
    rw [show (1/2:ℝ)*Real.pi = Real.pi/2 by ring, Real.sin_pi_div_two]
  have hdeg : P.degree ≤ 0 := by
    apply P.isBoundedUnder_abs_atTop_iff.mp
    refine ⟨2, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun x => ?_)⟩
    rw [h x, abs_of_pos (speed_pos _ _)]
    unfold speed coord
    rw [hs, mul_one]
    have hu := Real.arctan_lt_pi_div_two x
    have hl := Real.neg_pi_div_two_lt_arctan x
    have hh : |(1/2:ℝ)+Real.arctan x/10| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_lt_four]⟩
    nlinarith [(sq_le_sq).mpr (show |(1/2:ℝ)+Real.arctan x/10| ≤ |1| by rw [abs_one]; exact hh)]
  have same : speed 0 (1/2) = speed 1 (1/2) := by
    rw [← h 0, ← h 1, Polynomial.eq_C_of_degree_le_zero hdeg]
    simp
  unfold speed coord at same
  rw [hs, Real.arctan_one, Real.arctan_zero] at same
  nlinarith [Real.pi_pos, sq_nonneg Real.pi]

theorem speed_observable {F : ℝ → ℝ} (hf : ContDiff ℝ 1 F)
    (h : ∀ x y : ℝ, speed x y * deriv (fun t => F (coord t y)) x = 0) :
    ∀ s t : ℝ, F s = F t := by
  apply smooth_observable hf
  intro x y
  have diff : Differentiable ℝ (fun t => F (coord t y)) := by
    apply hf.differentiable_one.comp
    exact (smooth.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const y))
  exact is_const_of_deriv_eq_zero diff
    (fun t => (mul_eq_zero.mp (h t y)).resolve_left (speed_pos t y).ne') x 0

theorem speed_cofactor (j : ℕ) (x y : ℝ) : speed x y * deriv (fun t => curve j t y) x =
    (speed x y * cofactor j x y) * curve j x y := by
  rw [((cofactor_spec j).2 x y).deriv, mul_assoc]

/-- The cofactor dimension gives weights independent of the orbit. Along
every orbit segment where the factors do not vanish, the weighted sum of
their logarithms (equivalently, the product of absolute real powers) is constant. -/
theorem criterion {E : Type*} {n : ℕ} (W : Submodule ℝ (E → ℝ)) [FiniteDimensional ℝ W]
    (K : Fin n → W) (f : Fin n → E → ℝ) (dim : Module.finrank ℝ W < n) :
    ∃ w : Fin n → ℝ, (∃ i, w i ≠ 0) ∧
      (∀ p, ∑ i, w i * (K i : E → ℝ) p = 0) ∧
      ∀ (γ : ℝ → E) (lo hi : ℝ),
        (∀ t ∈ Set.Ioo lo hi, ∀ i, f i (γ t) ≠ 0 ∧
          HasDerivAt (fun s => f i (γ s)) ((K i : E → ℝ) (γ t) * f i (γ t)) t) →
        ∃ d : ℝ, ∀ t ∈ Set.Ioo lo hi, ∑ i, w i * Real.log (f i (γ t)) = d := by
  have dep : ¬ LinearIndependent ℝ K := fun h =>
    (not_le_of_gt dim) (by simpa using h.fintype_card_le_finrank)
  obtain ⟨w, hw, hne⟩ := Fintype.not_linearIndependent_iff.mp dep
  have relation (p : E) : ∑ i, w i * (K i : E → ℝ) p = 0 := by
    have e := congrArg (fun g : W => (g : E → ℝ) p) hw
    simpa [Submodule.coe_sum, Finset.sum_apply] using e
  refine ⟨w, hne, relation, ?_⟩
  intro γ lo hi h
  have derivs (t : ℝ) (ht : t ∈ Set.Ioo lo hi) : HasDerivAt
      (fun s => ∑ i, w i * Real.log (f i (γ s))) 0 t := by
    rw [← relation (γ t)]
    apply HasDerivAt.fun_sum
    intro i _
    have hd := ((h t ht i).2.log (h t ht i).1).const_mul (w i)
    simpa [mul_div_cancel_right₀ _ (h t ht i).1] using hd
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (derivs t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (derivs t ht).deriv)

theorem absPowers {n : ℕ} (w g : Fin n → ℝ) (hg : ∀ i, g i ≠ 0) :
    (∏ i, |g i| ^ w i) = Real.exp (∑ i, w i * Real.log (g i)) := by
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (abs_pos.mpr (hg i)), Real.log_abs, mul_comm]

theorem not_constant {E : Type*} {n : ℕ} (f : Fin n → E → ℝ)
    (ind : LinearIndependent ℝ (fun i : Fin n => fun p : E × E =>
      Real.log (f i p.1) - Real.log (f i p.2)))
    {w : Fin n → ℝ} (hn : ∃ i, w i ≠ 0) :
    ∃ x z : E, ∑ i, w i * Real.log (f i x) ≠ ∑ i, w i * Real.log (f i z) := by
  by_contra! h
  have rel : ∑ i, w i • (fun p : E × E => Real.log (f i p.1) - Real.log (f i p.2)) = 0 := by
    funext p
    simpa [Finset.sum_apply, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr (h p.1 p.2)
  obtain ⟨i, hi⟩ := hn
  exact hi (Fintype.linearIndependent_iff.mp ind w rel i)

theorem product_rigidity {n : ℕ} (a : Fin n → ℕ) (inj : Function.Injective a) (w : Fin n → ℝ)
    {y lo hi d : ℝ} (hy : Real.sin (y*Real.pi) ≠ 0) (hlt : lo < hi)
    (h : ∀ x ∈ Set.Ioo lo hi, ∏ i, |curve (a i) x y| ^ w i = d) : ∀ i, w i = 0 := by
  apply rigidity inj w hy hlt (d := Real.log d)
  intro x hx
  have away (i : Fin n) : curve (a i) x y ≠ 0 := by
    intro h
    have := (curve_zero _ _ _).mp h
    subst y
    exact hy (Real.sin_nat_mul_pi _)
  have he := h x hx
  rw [absPowers w (fun i => curve (a i) x y) away] at he
  simpa [logProduct] using congrArg Real.log he

theorem faithful : Function.Injective (fun P : Polynomial ℝ => fun z : ℝ × ℝ => P.eval (coord z.1 z.2)) := by
  intro P Q h
  apply Polynomial.funext
  intro t
  simpa [coord] using congrFun h (0,t)

end DarbouxProof

open DarbouxProof in
theorem OMA.solution : type_of% @OMA.S_mo_451253.main :=
  ⟨smooth, faithful, fun j => Polynomial.irreducible_X_sub_C (j : ℝ),
   positive_y, curve_zero, cofactor_spec,
   fun _ a hinj w _ _ _ _ hsin hlt hc => product_rigidity a hinj w hsin hlt hc,
   fun _ hf h => smooth_observable hf h,
   speed_pos, speed_nonpoly, speed_cofactor, fun _ hf h => speed_observable hf h,
   fun _ _ W _ K f h => criterion W K f h,
   fun _ => absPowers, fun _ _ f h _ hw => not_constant f h hw⟩
