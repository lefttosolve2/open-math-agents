import OMAStatements.S_mo_333528

open scoped ContDiff BigOperators

namespace MO333528Proof

open OMA.S_mo_333528 ContinuousAlternatingMap

/-! ### Helper lemmas on periodicity, forms, and calculus -/

private lemma isPeriodic_add_int {n : ℕ} {α : Type*} {f : Vec n → α} (hf : IsPeriodic f)
    (x : Vec n) (j : Fin n) (m : ℤ) :
    f (x + Pi.single j ((m : ℝ) * (2 * Real.pi))) = f x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : x + Pi.single j ((((k : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi)) =
        (x + Pi.single j (((k : ℤ) : ℝ) * (2 * Real.pi))) + Pi.single j (2 * Real.pi) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp; ring
      · simp [Pi.single_eq_of_ne hi]
    rw [h1, hf, ih]
  | pred k ih =>
    have h1 : (x + Pi.single j (((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))) +
        Pi.single j (2 * Real.pi) =
        x + Pi.single j (((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) := by
      ext i
      by_cases hi : i = j
      · subst hi; simp; ring
      · simp [Pi.single_eq_of_ne hi]
    rw [← hf _ j, h1, ih]

private lemma isPeriodic_add_lattice {n : ℕ} {α : Type*} {f : Vec n → α} (hf : IsPeriodic f)
    (x : Vec n) (m : Fin n → ℤ) :
    f (x + fun j => (m j : ℝ) * (2 * Real.pi)) = f x := by
  have hsum : (fun j : Fin n => (m j : ℝ) * (2 * Real.pi)) =
      ∑ j : Fin n, Pi.single j ((m j : ℝ) * (2 * Real.pi)) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  suffices ∀ (s : Finset (Fin n)),
      f (x + ∑ j ∈ s, Pi.single j ((m j : ℝ) * (2 * Real.pi))) = f x from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : x + ∑ j ∈ insert a s, Pi.single j ((m j : ℝ) * (2 * Real.pi)) =
        (x + ∑ j ∈ s, Pi.single j ((m j : ℝ) * (2 * Real.pi))) +
          Pi.single a ((m a : ℝ) * (2 * Real.pi)) := by
      rw [Finset.sum_insert ha]
      abel
    rw [hrew, isPeriodic_add_int hf, ih]

private lemma fderiv_periodic {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec n → F} (hper : IsPeriodic f) : IsPeriodic (fderiv ℝ f) := by
  intro x j
  set p : Vec n := Pi.single j (2 * Real.pi)
  have hcomp : (fun y => f (y + p)) = f := funext fun y => hper y j
  have h1 : fderiv ℝ (fun y => f (y + p)) x = fderiv ℝ f (x + p) := fderiv_comp_add_right p
  rw [hcomp] at h1
  exact h1.symm

private lemma wedgeOne_apply {n k : ℕ} (α : AltForm n k) (β : Vec n →L[ℝ] ℝ)
    (v : Fin (k + 1) → Vec n) :
    wedgeOne α β v =
      ((-1 : ℝ) ^ k) * ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) * (β (v i) * α (i.removeNth v)) := by
  simp [wedgeOne, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private lemma wedgeOne_wedgeOne_self {n k : ℕ} (α : AltForm n k) (β : Vec n →L[ℝ] ℝ) :
    wedgeOne (wedgeOne α β) β = 0 := by
  ext v
  change wedgeOne (wedgeOne α β) β v = 0
  rw [wedgeOne_apply]
  suffices h : ∑ j : Fin (k + 2), ((-1 : ℝ) ^ (j : ℕ)) *
      (β (v j) * (((-1 : ℝ) ^ k) * ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) *
        (β (j.removeNth v i) * α (i.removeNth (j.removeNth v))))) = 0 by
    simp only [wedgeOne_apply]
    rw [h, mul_zero]
  have hfactor :
      ∑ j : Fin (k + 2), ((-1 : ℝ) ^ (j : ℕ)) *
        (β (v j) * (((-1 : ℝ) ^ k) * ∑ i : Fin (k + 1), ((-1 : ℝ) ^ (i : ℕ)) *
          (β (j.removeNth v i) * α (i.removeNth (j.removeNth v))))) =
      ((-1 : ℝ) ^ k) * ∑ j : Fin (k + 2), ∑ i : Fin (k + 1),
        ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ))) *
          (β (v j) * β (v (j.succAbove i)) * α (i.removeNth (j.removeNth v))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.removeNth_apply, pow_add]
    ring
  rw [hfactor]
  suffices hsum : ∑ j : Fin (k + 2), ∑ i : Fin (k + 1),
      ((-1 : ℝ) ^ ((j : ℕ) + (i : ℕ))) *
        (β (v j) * β (v (j.succAbove i)) * α (i.removeNth (j.removeNth v))) = 0 by
    rw [hsum, mul_zero]
  rw [Fin.sum_sum_eq_sum_triangle_add]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_Ici] at hb
  have h1 : a.castSucc.succAbove b = b.succ := Fin.succAbove_of_le_castSucc a.castSucc b hb
  have h2 : b.succ.succAbove a = a.castSucc :=
    Fin.succAbove_of_castSucc_lt b.succ a (Fin.castSucc_lt_succ_iff.mpr hb)
  have hrem : b.removeNth (a.castSucc.removeNth v) = a.removeNth (b.succ.removeNth v) := by
    ext r
    simp only [Fin.removeNth_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.succAbove]
    have hab : (a : ℕ) ≤ (b : ℕ) := hb
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  rw [h1, h2, hrem]
  simp only [Fin.val_castSucc, Fin.val_succ, pow_add, pow_one]
  ring

/-! ### Part 1: Unconditional subcomplex closure -/

lemma part1_subcomplex_closed :
    ∀ (n k : ℕ) (M : TorusMetric n) (X : TorusVectorField n) (φ : TorusForm n k),
      IsSubcomplexForm M X φ →
      ∃ dφ : TorusForm n (k + 1), dφ.1 = extDeriv φ.1 ∧ IsSubcomplexForm M X dφ := by
  intro n k M X φ hφ
  have hsmooth : ContDiff ℝ ∞ (extDeriv φ.1) := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ φ.1) := φ.2.1.fderiv_right (by simp)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Vec n) ℝ).contDiff.comp hfd
  have hper : IsPeriodic (extDeriv φ.1) := by
    intro x j
    simp only [extDeriv, fderiv_periodic φ.2.2 x j]
  refine ⟨⟨extDeriv φ.1, hsmooth, hper⟩, rfl, fun x => ?_⟩
  have hdd : extDeriv (extDeriv φ.1) x = 0 :=
    extDeriv_extDeriv_apply φ.2.1.contDiffAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  change extDeriv (extDeriv φ.1) x = wedgeOne (extDeriv φ.1 x) (metricOneForm M X x)
  rw [hdd, hφ x, wedgeOne_wedgeOne_self]

/-! ### Part 2: Infinite-dimensionality and metric dependence on `𝕋²` -/

private noncomputable def projCLM {n : ℕ} (i : Fin n) : Vec n →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

private lemma projCLM_apply {n : ℕ} (i : Fin n) (v : Vec n) : projCLM i v = v i := rfl

private lemma contDiff_smul_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : F) :
    ContDiff ℝ ∞ (fun x => f x • c) := by
  have hL : ContDiff ℝ ∞ ((ContinuousLinearMap.id ℝ ℝ).smulRight c) :=
    ContinuousLinearMap.contDiff _
  exact hL.comp hf

private lemma eq_zero_of_integral_eq_zero_of_nonneg {a b : ℝ} {f : ℝ → ℝ}
    (hab : a < b) (hf : ContinuousOn f (Set.Icc a b)) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hint : ∫ x in a..b, f x = 0) : ∀ x ∈ Set.Icc a b, f x = 0 := by
  intro x hx
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hi : 0 < ∫ t in a..b, f t :=
    intervalIntegral.integral_pos hab hf (fun t ht => hnn t ⟨ht.1.le, ht.2⟩) ⟨x, hx, hpos⟩
  linarith

private noncomputable def vec2Field : TorusVectorField 2 :=
  ⟨fun _ => ![1, 0], contDiff_const, fun _ _ => rfl⟩

private noncomputable def flatMetric2 : TorusMetric 2 where
  g := fun _ =>
    (projCLM (0 : Fin 2)).smulRight (projCLM (0 : Fin 2)) +
      (projCLM (1 : Fin 2)).smulRight (projCLM (1 : Fin 2))
  smooth := contDiff_const
  periodic := fun _ _ => rfl
  symm := fun _ u v => by
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      projCLM_apply, smul_eq_mul]
    ring
  pos := fun _ v hv => by
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      projCLM_apply, smul_eq_mul]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]

private noncomputable def twistedMetric2 : TorusMetric 2 where
  g := fun p =>
    (projCLM (0 : Fin 2)).smulRight (projCLM (0 : Fin 2)) +
      (projCLM (1 : Fin 2)).smulRight (projCLM (1 : Fin 2)) +
      ((1 / 2 : ℝ) * Real.sin (p 0)) •
        ((projCLM (0 : Fin 2)).smulRight (projCLM (1 : Fin 2)) +
          (projCLM (1 : Fin 2)).smulRight (projCLM (0 : Fin 2)))
  smooth := by
    have h0 : ContDiff ℝ ∞ (fun p : Vec 2 => (1 / 2 : ℝ) * Real.sin (p 0)) :=
      contDiff_const.mul (Real.contDiff_sin.comp (projCLM (0 : Fin 2)).contDiff)
    let B : Vec 2 →L[ℝ] Vec 2 →L[ℝ] ℝ :=
      (projCLM (0 : Fin 2)).smulRight (projCLM (1 : Fin 2)) +
        (projCLM (1 : Fin 2)).smulRight (projCLM (0 : Fin 2))
    exact (contDiff_const.add contDiff_const).add (contDiff_smul_const h0 B)
  periodic := fun x j => by
    fin_cases j
    · simp [Real.sin_add_two_pi]
    · simp
  symm := fun p u v => by
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, projCLM_apply, smul_eq_mul]
    ring
  pos := fun p v hv => by
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, projCLM_apply, smul_eq_mul]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h]
    have hsum_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
    have hcs : |Real.sin (p 0) * (v 0 * v 1)| ≤ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
      have hs : |Real.sin (p 0)| ≤ 1 := Real.abs_sin_le_one (p 0)
      have hab : |v 0 * v 1| ≤ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
      rw [abs_mul]
      calc |Real.sin (p 0)| * |v 0 * v 1| ≤ 1 * |v 0 * v 1| :=
            mul_le_mul_of_nonneg_right hs (abs_nonneg _)
        _ = |v 0 * v 1| := one_mul _
        _ ≤ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := hab
    have hle := neg_abs_le (Real.sin (p 0) * (v 0 * v 1))
    nlinarith

private lemma flatMetric2_beta (p v : Vec 2) :
    metricOneForm flatMetric2 vec2Field p v = v 0 := by
  simp [metricOneForm, flatMetric2, vec2Field, projCLM_apply]

private lemma twistedMetric2_beta (p v : Vec 2) :
    metricOneForm twistedMetric2 vec2Field p v = v 0 + (1 / 2 : ℝ) * Real.sin (p 0) * v 1 := by
  simp [metricOneForm, twistedMetric2, vec2Field, projCLM_apply]

private lemma zeroForm_extDeriv_apply {n : ℕ} (f : TorusForm n 0) (x v : Vec n) :
    extDeriv f.1 x ![v] = fderiv ℝ (zeroFormVal f) x v := by
  have h1 : f.1 = fun y => constOfIsEmpty ℝ (Vec n) (Fin 0) (zeroFormVal f y) := by
    ext y w
    simp [zeroFormVal, Subsingleton.elim w Fin.elim0]
  rw [h1, extDeriv_constOfIsEmpty]
  rfl

private lemma zeroForm_wedgeOne_apply {n : ℕ} (f : AltForm n 0) (β : Vec n →L[ℝ] ℝ) (v : Vec n) :
    wedgeOne f β ![v] = f Fin.elim0 * β v := by
  rw [wedgeOne_apply]
  simp [Subsingleton.elim (Fin.removeNth (0 : Fin 1) ![v]) Fin.elim0, mul_comm]

private lemma hasDerivAt_vec2_fst (t y : ℝ) :
    HasDerivAt (fun s : ℝ => (![s, y] : Vec 2)) (![1, 0] : Vec 2) t := by
  have heq : (fun s : ℝ => (![s, y] : Vec 2)) = fun s => (![0, y] : Vec 2) + s • ![1, 0] := by
    ext s i; fin_cases i <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (![1, 0] : Vec 2)).const_add (![0, y] : Vec 2)

private lemma hasDerivAt_vec2_snd (x t : ℝ) :
    HasDerivAt (fun s : ℝ => (![x, s] : Vec 2)) (![0, 1] : Vec 2) t := by
  have heq : (fun s : ℝ => (![x, s] : Vec 2)) = fun s => (![x, 0] : Vec 2) + s • ![0, 1] := by
    ext s i; fin_cases i <;> simp
  rw [heq]
  simpa using ((hasDerivAt_id t).smul_const (![0, 1] : Vec 2)).const_add (![x, 0] : Vec 2)

private lemma hasDerivAt_vec1 (t : ℝ) :
    HasDerivAt (fun s : ℝ => (![s] : Vec 1)) (![1] : Vec 1) t := by
  have heq : (fun s : ℝ => (![s] : Vec 1)) = fun s => s • (![1] : Vec 1) := by
    ext s i; fin_cases i; simp
  rw [heq]
  simpa using (hasDerivAt_id t).smul_const (![1] : Vec 1)

private lemma flatMetric2_C0_eq_zero (f : TorusForm 2 0)
    (hf : IsSubcomplexForm flatMetric2 vec2Field f) : f.1 = 0 := by
  ext p w
  have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
  subst hw
  change zeroFormVal f p = 0
  set y : ℝ := p 1
  set h : ℝ → ℝ := fun t => zeroFormVal f ![t, y]
  have hsmooth_val : ContDiff ℝ ∞ (zeroFormVal f) :=
    (ContinuousAlternatingMap.apply ℝ (Vec 2) ℝ (Fin.elim0 : Fin 0 → Vec 2)).contDiff.comp f.2.1
  have hderiv : ∀ t : ℝ, HasDerivAt h (h t) t := by
    intro t
    have hcomp := (hsmooth_val.differentiable (by simp) ![t, y]).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_vec2_fst t y)
    have hval : fderiv ℝ (zeroFormVal f) ![t, y] ![1, 0] = h t := by
      rw [← zeroForm_extDeriv_apply f ![t, y] ![1, 0], hf ![t, y], zeroForm_wedgeOne_apply,
        flatMetric2_beta]
      simp [h, zeroFormVal]
    exact hcomp.congr_deriv hval
  have hconst_deriv : ∀ t : ℝ, HasDerivAt (fun s => h s * Real.exp (-s)) 0 t := by
    intro t
    have he : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
      ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    exact ((hderiv t).mul he).congr_deriv (by ring)
  have hconst : ∀ t : ℝ, h t * Real.exp (-t) = h 0 * Real.exp 0 := by
    intro t
    have hdiff : ∀ s, deriv (fun u => h u * Real.exp (-u)) s = 0 := fun s => (hconst_deriv s).deriv
    have hc := is_const_of_deriv_eq_zero (fun s => (hconst_deriv s).differentiableAt) hdiff t 0
    simpa using hc
  have hper2 : h (2 * Real.pi) = h 0 := by
    have hp : (![2 * Real.pi, y] : Vec 2) = ![0, y] + Pi.single (0 : Fin 2) (2 * Real.pi) := by
      ext i; fin_cases i <;> simp
    simp only [h, zeroFormVal, hp, f.2.2 ![0, y] 0]
  have h2pi := hconst (2 * Real.pi)
  rw [hper2, Real.exp_zero, mul_one] at h2pi
  have hexp_ne : Real.exp (-(2 * Real.pi)) ≠ 1 := by
    intro heq
    have h0 : -(2 * Real.pi) = 0 := Real.exp_injective (by rw [heq, Real.exp_zero])
    linarith [Real.pi_pos]
  have hh0 : h 0 = 0 := by
    by_contra hne
    have : Real.exp (-(2 * Real.pi)) = 1 := mul_left_cancel₀ hne (by linarith)
    exact hexp_ne this
  have hpt := hconst (p 0)
  rw [hh0, zero_mul] at hpt
  have hp0 : h (p 0) = 0 := (mul_eq_zero.mp hpt).resolve_right (Real.exp_ne_zero _)
  have heq_p : (![p 0, y] : Vec 2) = p := by ext i; fin_cases i <;> simp [y]
  simpa [h, heq_p] using hp0

private lemma integral_cos_nat_mul_zero (k : ℕ) (hk : 0 < k) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * x) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (k : ℝ))).div_const (k : ℝ)
    exact h1.congr_deriv (by field_simp [hk_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    have : (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin]

private lemma integral_cos_mul_cos_eq (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * x) =
      if a = b then Real.pi else 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos ((a : ℝ) * x) * Real.cos ((b : ℝ) * x) =
        (1 / 2 : ℝ) * Real.cos (((a : ℝ) - (b : ℝ)) * x) +
        (1 / 2 : ℝ) * Real.cos (((a : ℝ) + (b : ℝ)) * x) := by
    intro x
    have h1 := Real.cos_add ((a : ℝ) * x) ((b : ℝ) * x)
    have h2 := Real.cos_sub ((a : ℝ) * x) ((b : ℝ) * x)
    have ha1 : (a : ℝ) * x + (b : ℝ) * x = ((a : ℝ) + (b : ℝ)) * x := by ring
    have ha2 : (a : ℝ) * x - (b : ℝ) * x = ((a : ℝ) - (b : ℝ)) * x := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith
  simp_rw [hprod]
  have hint1 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * Real.cos (((a : ℝ) - (b : ℝ)) * x))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x => (1 / 2 : ℝ) * Real.cos (((a : ℝ) + (b : ℝ)) * x))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hadd : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (((a : ℝ) + (b : ℝ)) * x) = 0 := by
    have : ((a : ℝ) + (b : ℝ)) = ((a + b : ℕ) : ℝ) := by push_cast; ring
    simp_rw [this]
    exact integral_cos_nat_mul_zero (a + b) (Nat.add_pos_left ha b)
  rw [hadd, mul_zero, add_zero]
  split_ifs with hab
  · subst hab
    simp [sub_self, Real.cos_zero, intervalIntegral.integral_const]
  · have hsub : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (((a : ℝ) - (b : ℝ)) * x) = 0 := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have heq : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * x) =
            Real.cos (((b - a : ℕ) : ℝ) * x) := by
          intro x
          rw [← Real.cos_neg]
          congr 1
          rw [Nat.cast_sub hlt.le]
          ring
        simp_rw [heq]
        exact integral_cos_nat_mul_zero (b - a) (Nat.sub_pos_of_lt hlt)
      · have heq : ∀ x, Real.cos (((a : ℝ) - (b : ℝ)) * x) =
            Real.cos (((a - b : ℕ) : ℝ) * x) := by
          intro x
          congr 1
          rw [Nat.cast_sub hgt.le]
        simp_rw [heq]
        exact integral_cos_nat_mul_zero (a - b) (Nat.sub_pos_of_lt hgt)
    rw [hsub, mul_zero]

private noncomputable def dxForm2 : AltForm 2 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Vec 2) ℝ (0 : Fin 1) (projCLM (0 : Fin 2))

private lemma dxForm2_apply (v : Fin 1 → Vec 2) : dxForm2 v = v 0 0 := rfl

private noncomputable def cosDxForm2 (k : ℕ) : TorusForm 2 1 where
  val := fun p => Real.cos ((k : ℝ) * p 0) • dxForm2
  property := by
    refine ⟨?_, ?_⟩
    · exact contDiff_smul_const
        (Real.contDiff_cos.comp (contDiff_const.mul (projCLM (0 : Fin 2)).contDiff)) dxForm2
    · intro x j
      fin_cases j
      · have hx : (x + (Pi.single (0 : Fin 2) (2 * Real.pi) : Vec 2)) 0 = x 0 + 2 * Real.pi := by
          simp
        change Real.cos ((k : ℝ) * (x + (Pi.single (0 : Fin 2) (2 * Real.pi) : Vec 2)) 0) •
          dxForm2 = Real.cos ((k : ℝ) * x 0) • dxForm2
        rw [hx]
        have h : (k : ℝ) * (x 0 + 2 * Real.pi) = (k : ℝ) * x 0 + (k : ℕ) * (2 * Real.pi) := by ring
        rw [h, Real.cos_add_nat_mul_two_pi]
      · simp

private lemma cosDxForm2_isCocycle (k : ℕ) :
    IsSubcomplexCocycle flatMetric2 vec2Field (cosDxForm2 k) := by
  have hd : extDeriv (cosDxForm2 k).1 = 0 := by
    ext p v
    change extDeriv (cosDxForm2 k).1 p v = 0
    rw [extDeriv_apply ((cosDxForm2 k).2.1.differentiable (by simp) p)]
    have hfd : ∀ (c : ℝ) (w : Vec 2),
        fderiv ℝ (fun y : Vec 2 => Real.cos ((k : ℝ) * y 0) * c) p w =
          -(Real.sin ((k : ℝ) * p 0) * (k : ℝ) * w 0) * c := by
      intro c w
      have h1 : HasFDerivAt (fun y : Vec 2 => (k : ℝ) * y 0) ((k : ℝ) • projCLM (0 : Fin 2)) p :=
        ((projCLM (0 : Fin 2)).hasFDerivAt).const_mul (k : ℝ)
      have h2 := (Real.hasDerivAt_cos ((k : ℝ) * p 0)).comp_hasFDerivAt p h1
      have h3 : HasFDerivAt (fun y : Vec 2 => Real.cos ((k : ℝ) * y 0) * c) _ p := h2.mul_const c
      rw [h3.fderiv]
      simp [projCLM_apply]
      ring
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul, cosDxForm2,
      ContinuousAlternatingMap.smul_apply, dxForm2_apply, smul_eq_mul, Fin.removeNth_apply]
    have h0 : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) := by decide
    have h1 : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) := by decide
    rw [h0, h1, hfd (v 1 0) (v 0), hfd (v 0 0) (v 1)]
    ring
  refine ⟨fun p => ?_, hd⟩
  rw [hd]
  ext v
  change (0 : ℝ) = wedgeOne ((cosDxForm2 k).1 p) (metricOneForm flatMetric2 vec2Field p) v
  rw [wedgeOne_apply]
  change (0 : ℝ) = (-1 : ℝ) ^ 1 * ∑ i : Fin 2, ((-1 : ℝ) ^ (i : ℕ)) *
      (metricOneForm flatMetric2 vec2Field p (v i) * (cosDxForm2 k).1 p (i.removeNth v))
  rw [Fin.sum_univ_two]
  have h0 : Fin.succAbove (0 : Fin 2) (0 : Fin 1) = (1 : Fin 2) := by decide
  have h1 : Fin.succAbove (1 : Fin 2) (0 : Fin 1) = (0 : Fin 2) := by decide
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, cosDxForm2,
    ContinuousAlternatingMap.smul_apply, dxForm2_apply, flatMetric2_beta,
    Fin.removeNth_apply, h0, h1, smul_eq_mul]
  ring

private lemma flatMetric2_infinite_dim :
    HasInfiniteDimSubcomplexCohomology (k := 0) flatMetric2 vec2Field := by
  intro m
  refine ⟨fun i => cosDxForm2 (i.1 + 1), fun i => cosDxForm2_isCocycle (i.1 + 1), ?_⟩
  intro c ⟨α, hα, hαeq⟩ k
  have hα0 : α.1 = 0 := flatMetric2_C0_eq_zero α hα
  have hsum0 : (fun x => ∑ i : Fin m, c i • (cosDxForm2 (i.1 + 1)).1 x) = 0 := by
    rw [← hαeq, hα0]
    ext p v
    change extDeriv (0 : Vec 2 → AltForm 2 0) p v = 0
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hpt : ∀ x : ℝ, ∑ i : Fin m, c i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * x) = 0 := by
    intro x
    have hx := congr_fun hsum0 ![x, 0]
    have hv := congr_arg (fun F : AltForm 2 1 => F ![![1, 0]]) hx
    simpa [cosDxForm2, dxForm2_apply, Finset.sum_apply, smul_eq_mul] using hv
  have hint0 : ∫ x in (0 : ℝ)..(2 * Real.pi),
      (∑ i : Fin m, c i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * x)) *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = 0 := by
    have hfun : (fun x : ℝ => (∑ i : Fin m, c i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * x)) *
        Real.cos (((k.1 + 1 : ℕ) : ℝ) * x)) = fun _ => 0 := funext fun x => by
      rw [hpt x, zero_mul]
    rw [hfun]
    simp
  have hsum_int :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (∑ i : Fin m, c i * Real.cos (((i.1 + 1 : ℕ) : ℝ) * x)) *
          Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) = c k * Real.pi := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      have hterm : ∀ i : Fin m,
          c i * ∫ x in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((i.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) =
          if i = k then c k * Real.pi else 0 := by
        intro i
        rw [integral_cos_mul_cos_eq (i.1 + 1) (k.1 + 1) (Nat.succ_pos _) (Nat.succ_pos _)]
        by_cases hik : i = k
        · subst hik; simp
        · have hne : (i : ℕ) ≠ (k : ℕ) := fun h => hik (Fin.ext h)
          simp [hik, hne]
      have hsum_eq : ∑ i : Fin m,
          c i * ∫ x in (0 : ℝ)..(2 * Real.pi),
            Real.cos (((i.1 + 1 : ℕ) : ℝ) * x) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * x) =
          ∑ i : Fin m, if i = k then c k * Real.pi else 0 :=
        Finset.sum_congr rfl fun i _ => hterm i
      rw [hsum_eq]
      simp
    · intro i _
      exact (continuous_const.mul ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hsum_int] at hint0
  exact (mul_eq_zero.mp hint0).resolve_right Real.pi_ne_zero

private lemma flatMetric2_nonexact_cocycle :
    ∃ φ : TorusForm 2 1, IsSubcomplexCocycle flatMetric2 vec2Field φ ∧ ¬ IsExactTorusForm φ.1 := by
  refine ⟨cosDxForm2 0, cosDxForm2_isCocycle 0, ?_⟩
  rintro ⟨α, hα⟩
  set h : ℝ → ℝ := fun t => zeroFormVal α ![t, 0]
  have hsmooth_val : ContDiff ℝ ∞ (zeroFormVal α) :=
    (ContinuousAlternatingMap.apply ℝ (Vec 2) ℝ (Fin.elim0 : Fin 0 → Vec 2)).contDiff.comp α.2.1
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt h 1 t := by
    intro t _
    have hcomp := (hsmooth_val.differentiable (by simp) ![t, 0]).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_vec2_fst t 0)
    have hval : fderiv ℝ (zeroFormVal α) ![t, 0] ![1, 0] = 1 := by
      rw [← zeroForm_extDeriv_apply α ![t, 0] ![1, 0], hα]
      simp [cosDxForm2, dxForm2_apply]
    exact hcomp.congr_deriv hval
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_const.intervalIntegrable _ _)
  have hper : h (2 * Real.pi) = h 0 := by
    have hp : (![2 * Real.pi, 0] : Vec 2) = ![0, 0] + Pi.single (0 : Fin 2) (2 * Real.pi) := by
      ext i; fin_cases i <;> simp
    simp only [h, zeroFormVal, hp, α.2.2 ![0, 0] 0]
  rw [hper, sub_self, intervalIntegral.integral_const] at hint
  simp [Real.pi_ne_zero] at hint

private lemma twistedMetric2_cocycle_eq_zero (φ : TorusForm 2 1)
    (hφ : IsSubcomplexCocycle twistedMetric2 vec2Field φ) : φ.1 = 0 := by
  set e₀ : Vec 2 := ![1, 0]
  set e₁ : Vec 2 := ![0, 1]
  set a : ℝ → ℝ → ℝ := fun x y => φ.1 ![x, y] ![e₀]
  set b : ℝ → ℝ → ℝ := fun x y => φ.1 ![x, y] ![e₁]
  have ha_smooth : ContDiff ℝ ∞ (fun p : Vec 2 => φ.1 p ![e₀]) :=
    (ContinuousAlternatingMap.apply ℝ (Vec 2) ℝ ![e₀]).contDiff.comp φ.2.1
  have hb_smooth : ContDiff ℝ ∞ (fun p : Vec 2 => φ.1 p ![e₁]) :=
    (ContinuousAlternatingMap.apply ℝ (Vec 2) ℝ ![e₁]).contDiff.comp φ.2.1
  -- Step 1: b(x, y) = (1/2) * sin(x) * a(x, y) from φ ∧ β = 0
  have hb_eq : ∀ x y, b x y = (1 / 2 : ℝ) * Real.sin x * a x y := by
    intro x y
    have hw := hφ.1 ![x, y]
    rw [hφ.2] at hw
    have hv := congr_arg (fun F : AltForm 2 2 => F ![e₀, e₁]) hw.symm
    change wedgeOne (φ.1 ![x, y]) (metricOneForm twistedMetric2 vec2Field ![x, y]) ![e₀, e₁] = 0
      at hv
    rw [wedgeOne_apply] at hv
    change (-1 : ℝ) ^ 1 * ∑ i : Fin 2, ((-1 : ℝ) ^ (i : ℕ)) *
      (metricOneForm twistedMetric2 vec2Field ![x, y] (![e₀, e₁] i) *
        φ.1 ![x, y] (i.removeNth ![e₀, e₁])) = 0 at hv
    rw [Fin.sum_univ_two] at hv
    have hr0 : Fin.removeNth (0 : Fin 2) ![e₀, e₁] = ![e₁] := by ext i; fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) ![e₀, e₁] = ![e₀] := by ext i; fin_cases i; rfl
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, twistedMetric2_beta, hr0, hr1] at hv
    change (-1 : ℝ) * (1 * ((1 + (1 / 2) * Real.sin x * 0) * b x y) +
      (-1) * ((0 + (1 / 2) * Real.sin x * 1) * a x y)) = 0 at hv
    linarith
  -- Step 2: PDE (1/2) cos(x) a + (1/2) sin(x) ∂_x a = ∂_y a from dφ = 0
  set ax : ℝ → ℝ → ℝ := fun x y => fderiv ℝ (fun p : Vec 2 => φ.1 p ![e₀]) ![x, y] e₀
  set ay : ℝ → ℝ → ℝ := fun x y => fderiv ℝ (fun p : Vec 2 => φ.1 p ![e₀]) ![x, y] e₁
  have hax_deriv : ∀ x y, HasDerivAt (fun t => a t y) (ax x y) x := fun x y => by
    have hd := (ha_smooth.differentiable (by simp) ![x, y]).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_vec2_fst x y)
    exact hd
  have hay_deriv : ∀ x y, HasDerivAt (fun s => a x s) (ay x y) y := fun x y => by
    have hd := (ha_smooth.differentiable (by simp) ![x, y]).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_vec2_snd x y)
    exact hd
  have hpde : ∀ x y, (1 / 2 : ℝ) * Real.cos x * a x y + (1 / 2 : ℝ) * Real.sin x * ax x y =
      ay x y := by
    intro x y
    have hd0 := congr_arg (fun F : AltForm 2 2 => F ![e₀, e₁]) (congr_fun hφ.2 ![x, y])
    change extDeriv φ.1 ![x, y] ![e₀, e₁] = 0 at hd0
    rw [extDeriv_apply (φ.2.1.differentiable (by simp) ![x, y])] at hd0
    rw [Fin.sum_univ_two] at hd0
    have hr0 : Fin.removeNth (0 : Fin 2) ![e₀, e₁] = ![e₁] := by ext i; fin_cases i; rfl
    have hr1 : Fin.removeNth (1 : Fin 2) ![e₀, e₁] = ![e₀] := by ext i; fin_cases i; rfl
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_zsmul, hr0, hr1] at hd0
    have hbx1 : HasDerivAt (fun t => b t y)
        (fderiv ℝ (fun p : Vec 2 => φ.1 p ![e₁]) ![x, y] e₀) x := by
      have hd := (hb_smooth.differentiable (by simp) ![x, y]).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_vec2_fst x y)
      exact hd
    have hbx2 : HasDerivAt (fun t => b t y)
        ((1 / 2 : ℝ) * Real.cos x * a x y + (1 / 2 : ℝ) * Real.sin x * ax x y) x := by
      have hfun : (fun t => b t y) = fun t => ((1 / 2 : ℝ) * Real.sin t) * a t y :=
        funext fun t => hb_eq t y
      rw [hfun]
      have hs : HasDerivAt (fun t => (1 / 2 : ℝ) * Real.sin t) ((1 / 2 : ℝ) * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul (1 / 2 : ℝ)
      exact hs.mul (hax_deriv x y)
    have hbx_eq := hbx1.unique hbx2
    change fderiv ℝ (fun p => φ.1 p ![e₁]) ![x, y] e₀ + -ay x y = 0 at hd0
    rw [hbx_eq] at hd0
    linarith
  -- Step 3: Energy E(x) = ∫_0^{2π} a(x, y)^2 dy satisfies sin(x) E'(x) + 2 cos(x) E(x) = 0
  set E : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..(2 * Real.pi), (a x y) ^ 2
  have ha_cont : Continuous (fun q : ℝ × ℝ => a q.1 q.2) := by
    have hmk : Continuous (fun q : ℝ × ℝ => (![q.1, q.2] : Vec 2)) :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    exact ha_smooth.continuous.comp hmk
  have hax_cont : Continuous (fun q : ℝ × ℝ => ax q.1 q.2) := by
    have hmk : Continuous (fun q : ℝ × ℝ => (![q.1, q.2] : Vec 2)) :=
      continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
    have hfcont : Continuous (fun p : Vec 2 => fderiv ℝ (fun q => φ.1 q ![e₀]) p) :=
      (ha_smooth.fderiv_right (m := ∞) (by simp)).continuous
    exact (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp (hfcont.comp hmk)
  have hE_deriv : ∀ x : ℝ,
      HasDerivAt E (∫ y in (0 : ℝ)..(2 * Real.pi), 2 * a x y * ax x y) x := by
    intro x
    have hcomp : IsCompact (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    have h2_cont : Continuous (fun q : ℝ × ℝ => 2 * a q.1 q.2 * ax q.1 q.2) :=
      (continuous_const.mul ha_cont).mul hax_cont
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn h2_cont.continuousOn
    have hball : Metric.ball x 1 ∈ nhds x := Metric.ball_mem_nhds x zero_lt_one
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t y => (a t y) ^ 2) (F' := fun t y => 2 * a t y * ax t y)
      (bound := fun _ => max C 0) (s := Metric.ball x 1) (x₀ := x) (a := 0) (b := 2 * Real.pi)
      (μ := MeasureTheory.volume)
      hball
      (Filter.Eventually.of_forall fun t =>
        ((ha_cont.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable)
      (((ha_cont.comp (continuous_const.prodMk continuous_id)).pow 2).intervalIntegrable _ _)
      ((h2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y hy => fun t ht => by
        have ht' : t ∈ Set.Icc (x - 1) (x + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
          exact ⟨by linarith, by linarith⟩
        have hy' : y ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hy
          exact ⟨hy.1.le, hy.2⟩
        exact (hC (t, y) ⟨ht', hy'⟩).trans (le_max_left _ _))
      (continuous_const.intervalIntegrable _ _)
      (Filter.Eventually.of_forall fun y _ => fun t _ =>
        ((hax_deriv t y).pow 2).congr_deriv (by ring))
    exact hres.2
  have hE_ode : ∀ x : ℝ, Real.sin x * (∫ y in (0 : ℝ)..(2 * Real.pi), 2 * a x y * ax x y) =
      -2 * Real.cos x * E x := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    have hrew : ∀ y : ℝ, Real.sin x * (2 * a x y * ax x y) =
        2 * (2 * a x y * ay x y) + (-2 * Real.cos x) * (a x y) ^ 2 := by
      intro y
      have h4 := congr_arg (4 * a x y * ·) (hpde x y)
      linarith
    simp_rw [hrew]
    have hay_cont : Continuous (fun y : ℝ => ay x y) := by
      have hmk : Continuous (fun y : ℝ => (![x, y] : Vec 2)) :=
        continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]
      have hfcont : Continuous (fun p : Vec 2 => fderiv ℝ (fun q => φ.1 q ![e₀]) p) :=
        (ha_smooth.fderiv_right (m := ∞) (by simp)).continuous
      exact (ContinuousLinearMap.apply ℝ ℝ e₁).continuous.comp (hfcont.comp hmk)
    have ha_y_cont : Continuous (fun y : ℝ => a x y) :=
      ha_cont.comp (continuous_const.prodMk continuous_id)
    have hint1 : IntervalIntegrable (fun y => 2 * (2 * a x y * ay x y))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul ((continuous_const.mul ha_y_cont).mul hay_cont)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun y => (-2 * Real.cos x) * (a x y) ^ 2)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (ha_y_cont.pow 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    have hftc : ∫ y in (0 : ℝ)..(2 * Real.pi), 2 * a x y * ay x y = 0 := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s => (a x s) ^ 2) (2 * a x y * ay x y) y := fun y _ =>
        ((hay_deriv x y).pow 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.mul ha_y_cont).mul hay_cont).intervalIntegrable _ _)]
      have hper : a x (2 * Real.pi) = a x 0 := by
        have hp : (![x, 2 * Real.pi] : Vec 2) = ![x, 0] + Pi.single (1 : Fin 2) (2 * Real.pi) := by
          ext i; fin_cases i <;> simp
        simp only [a, hp, φ.2.2 ![x, 0] 1]
      rw [hper, sub_self]
    rw [hftc, mul_zero, zero_add]
  -- Step 4: d/dx (sin(x)^2 * E(x)) = 0 => sin(x)^2 * E(x) = 0 => a = 0 => φ = 0
  have hF_deriv : ∀ x : ℝ, HasDerivAt (fun t => (Real.sin t) ^ 2 * E t) 0 x := by
    intro x
    have hs2 : HasDerivAt (fun t => (Real.sin t) ^ 2) (2 * Real.sin x * Real.cos x) x :=
      ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by ring)
    refine (hs2.mul (hE_deriv x)).congr_deriv ?_
    have hode := hE_ode x
    calc 2 * Real.sin x * Real.cos x * E x +
          (Real.sin x) ^ 2 * ∫ y in (0 : ℝ)..(2 * Real.pi), 2 * a x y * ax x y
        = 2 * Real.sin x * Real.cos x * E x +
          Real.sin x * (Real.sin x * ∫ y in (0 : ℝ)..(2 * Real.pi), 2 * a x y * ax x y) := by ring
      _ = 2 * Real.sin x * Real.cos x * E x + Real.sin x * (-2 * Real.cos x * E x) := by rw [hode]
      _ = 0 := by ring
  have hF_zero : ∀ x : ℝ, (Real.sin x) ^ 2 * E x = 0 := by
    intro x
    have hconst := is_const_of_deriv_eq_zero
      (fun t => (hF_deriv t).differentiableAt) (fun t => (hF_deriv t).deriv) x 0
    simpa [Real.sin_zero] using hconst
  have ha_zero_sin_ne : ∀ x y : ℝ, Real.sin x ≠ 0 → a x y = 0 := by
    intro x y hsin
    have hEx : E x = 0 := (mul_eq_zero.mp (hF_zero x)).resolve_left (pow_ne_zero 2 hsin)
    have hzero_Icc : ∀ z ∈ Set.Icc (0 : ℝ) (2 * Real.pi), a x z = 0 := by
      intro z hz
      have hcont : ContinuousOn (fun s => (a x s) ^ 2) (Set.Icc 0 (2 * Real.pi)) :=
        ((ha_cont.comp (continuous_const.prodMk continuous_id)).pow 2).continuousOn
      have hsq0 : (a x z) ^ 2 = 0 :=
        eq_zero_of_integral_eq_zero_of_nonneg (by linarith [Real.pi_pos]) hcont
          (fun s _ => sq_nonneg _) hEx z hz
      exact sq_eq_zero_iff.mp hsq0
    -- Reduce y modulo 2π into [0, 2π]
    set k : ℤ := ⌊y / (2 * Real.pi)⌋
    set z : ℝ := y - (k : ℝ) * (2 * Real.pi)
    have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    have hz : z ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨?_, ?_⟩
      · have hle : (k : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
        have := (le_div_iff₀ h2pi_pos).mp hle
        linarith
      · have hlt : y / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
        have := (div_lt_iff₀ h2pi_pos).mp hlt
        linarith
    have hper_y : a x y = a x z := by
      have hp : (![x, y] : Vec 2) = ![x, z] + Pi.single (1 : Fin 2) ((k : ℝ) * (2 * Real.pi)) := by
        ext i; fin_cases i <;> simp [z]
      simp only [a, hp, isPeriodic_add_int φ.2.2 ![x, z] 1 k]
    rw [hper_y]
    exact hzero_Icc z hz
  have ha_zero : ∀ x y : ℝ, a x y = 0 := by
    intro x y
    by_cases hsin : Real.sin x ≠ 0
    · exact ha_zero_sin_ne x y hsin
    · push Not at hsin
      have hseq : Filter.Tendsto (fun n : ℕ => x + 1 / ((n : ℝ) + 2)) Filter.atTop (nhds x) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
            (Filter.tendsto_add_atTop_nat 1)).congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring
        simpa using tendsto_const_nhds.add h1
      have hcont_x : Continuous (fun t : ℝ => a t y) :=
        ha_cont.comp (continuous_id.prodMk continuous_const)
      have htend : Filter.Tendsto (fun n : ℕ => a (x + 1 / ((n : ℝ) + 2)) y)
          Filter.atTop (nhds (a x y)) := (hcont_x.tendsto x).comp hseq
      have hev : ∀ n : ℕ, a (x + 1 / ((n : ℝ) + 2)) y = 0 := by
        intro n
        apply ha_zero_sin_ne
        have hcos : Real.cos x = 1 ∨ Real.cos x = -1 := by
          have hsq : Real.cos x ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq x, hsin]
          exact sq_eq_one_iff.mp hsq
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hlt : 1 / ((n : ℝ) + 2) < Real.pi := by
          have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith [Real.pi_gt_three]
        have hs_pos : 0 < Real.sin (1 / ((n : ℝ) + 2)) := Real.sin_pos_of_pos_of_lt_pi hpos hlt
        rw [Real.sin_add, hsin, zero_mul, zero_add]
        rcases hcos with hc | hc
        · rw [hc, one_mul]; exact hs_pos.ne'
        · rw [hc, neg_one_mul, neg_ne_zero]; exact hs_pos.ne'
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hev n).symm)
  ext p v
  have hp : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  have hv : v 0 = v 0 0 • e₀ + v 0 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  have hv_fun : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hp, hv_fun, hv]
  have hlin : φ.1 ![p 0, p 1] ![v 0 0 • e₀ + v 0 1 • e₁] =
      v 0 0 * a (p 0) (p 1) + v 0 1 * b (p 0) (p 1) := by
    have hadd := (φ.1 ![p 0, p 1]).map_update_add ![v 0 0 • e₀ + v 0 1 • e₁] 0
      (v 0 0 • e₀) (v 0 1 • e₁)
    have hsm0 := (φ.1 ![p 0, p 1]).map_update_smul ![e₀] 0 (v 0 0) e₀
    have hsm1 := (φ.1 ![p 0, p 1]).map_update_smul ![e₁] 0 (v 0 1) e₁
    have hu1 : Function.update (![v 0 0 • e₀ + v 0 1 • e₁]) 0 (v 0 0 • e₀ + v 0 1 • e₁) =
        ![v 0 0 • e₀ + v 0 1 • e₁] := by ext i; fin_cases i; simp
    have hu2 : Function.update (![v 0 0 • e₀ + v 0 1 • e₁]) 0 (v 0 0 • e₀) =
        Function.update ![e₀] 0 (v 0 0 • e₀) := by ext i; fin_cases i; simp
    have hu3 : Function.update (![v 0 0 • e₀ + v 0 1 • e₁]) 0 (v 0 1 • e₁) =
        Function.update ![e₁] 0 (v 0 1 • e₁) := by ext i; fin_cases i; simp
    have hu4 : Function.update ![e₀] 0 e₀ = ![e₀] := by ext i; fin_cases i; simp
    have hu5 : Function.update ![e₁] 0 e₁ = ![e₁] := by ext i; fin_cases i; simp
    rw [← hu1, hadd, hu2, hu3, hsm0, hsm1, hu4, hu5]
    simp [a, b, smul_eq_mul]
  rw [hlin, hb_eq, ha_zero]
  simp

lemma part2_torus2 :
    ∃ (X : TorusVectorField 2) (M₁ M₂ : TorusMetric 2),
      (∀ x, X.1 x ≠ 0) ∧
      HasInfiniteDimSubcomplexCohomology (k := 0) M₁ X ∧
      (∃ φ : TorusForm 2 1, IsSubcomplexCocycle M₁ X φ ∧ ¬ IsExactTorusForm φ.1) ∧
      (∀ φ : TorusForm 2 1, IsSubcomplexCocycle M₂ X φ → φ.1 = 0) :=
  ⟨vec2Field, flatMetric2, twistedMetric2,
    fun _ h => by simpa [vec2Field] using congr_fun h 0,
    flatMetric2_infinite_dim, flatMetric2_nonexact_cocycle, twistedMetric2_cocycle_eq_zero⟩

/-! ### Part 3: Metric dependence of closed-`β` twisted cohomology on `𝕋¹` -/

private noncomputable def sinField1 : TorusVectorField 1 where
  val := fun x => ![Real.sin (x 0)]
  property := by
    refine ⟨?_, ?_⟩
    · exact contDiff_pi.mpr fun i => by
        fin_cases i
        exact Real.contDiff_sin.comp (projCLM (0 : Fin 1)).contDiff
    · intro x j
      fin_cases j
      ext i; fin_cases i
      simp [Real.sin_add_two_pi]

private noncomputable def metric1A : TorusMetric 1 where
  g := fun _ => (projCLM (0 : Fin 1)).smulRight (projCLM (0 : Fin 1))
  smooth := contDiff_const
  periodic := fun _ _ => rfl
  symm := fun _ u v => by simp [projCLM_apply, mul_comm]
  pos := fun _ v hv => by
    have h0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
    simpa [projCLM_apply, sq] using sq_pos_of_ne_zero h0

private noncomputable def metric1B : TorusMetric 1 where
  g := fun x => (2 + Real.sin (x 0)) • (projCLM (0 : Fin 1)).smulRight (projCLM (0 : Fin 1))
  smooth :=
    contDiff_smul_const
      (contDiff_const.add (Real.contDiff_sin.comp (projCLM (0 : Fin 1)).contDiff))
      ((projCLM (0 : Fin 1)).smulRight (projCLM (0 : Fin 1)))
  periodic := fun x j => by
    fin_cases j
    simp [Real.sin_add_two_pi]
  symm := fun x u v => by
    simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, projCLM_apply, smul_eq_mul]
    ring
  pos := fun x v hv => by
    have h0 : v 0 ≠ 0 := fun h => hv (by ext i; fin_cases i; exact h)
    have hsin : -1 ≤ Real.sin (x 0) := Real.neg_one_le_sin (x 0)
    simp only [_root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      projCLM_apply, smul_eq_mul]
    nlinarith [sq_pos_of_ne_zero h0]

private noncomputable def dxForm1 : AltForm 1 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Vec 1) ℝ (0 : Fin 1) (projCLM (0 : Fin 1))

private lemma dxForm1_apply (v : Fin 1 → Vec 1) : dxForm1 v = v 0 0 := rfl

private lemma altForm1_ext {α β : AltForm 1 1} (h : α ![![1]] = β ![![1]]) : α = β := by
  ext v
  have hv : v = ![v 0 0 • (![1] : Vec 1)] := by ext i j; fin_cases i; fin_cases j; simp
  rw [hv]
  have hsα := α.map_update_smul ![![1]] 0 (v 0 0) ![1]
  have hsβ := β.map_update_smul ![![1]] 0 (v 0 0) ![1]
  have hu1 : Function.update (![![1]] : Fin 1 → Vec 1) 0 (v 0 0 • ![1]) =
      ![v 0 0 • (![1] : Vec 1)] := by ext i; fin_cases i; simp
  have hu2 : Function.update (![![1]] : Fin 1 → Vec 1) 0 ![1] = ![![1]] := by
    ext i; fin_cases i; simp
  rw [← hu1, hsα, hsβ, hu2, h]

private lemma twistedDeriv1_eval (M : TorusMetric 1) (X : TorusVectorField 1)
    (f : TorusForm 1 0) (t : ℝ) :
    twistedDeriv M X f ![t] ![![1]] =
      deriv (fun s => zeroFormVal f ![s]) t -
        zeroFormVal f ![t] * metricOneForm M X ![t] ![1] := by
  simp only [twistedDeriv, ContinuousAlternatingMap.sub_apply, zeroForm_extDeriv_apply,
    zeroForm_wedgeOne_apply]
  have hsmooth_val : ContDiff ℝ ∞ (zeroFormVal f) :=
    (ContinuousAlternatingMap.apply ℝ (Vec 1) ℝ (Fin.elim0 : Fin 0 → Vec 1)).contDiff.comp f.2.1
  have hcomp : HasDerivAt (fun s => zeroFormVal f ![s])
      (fderiv ℝ (zeroFormVal f) ![t] ![1]) t := by
    have hd := (hsmooth_val.differentiable (by simp) ![t]).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_vec1 t)
    exact hd
  rw [hcomp.deriv]
  rfl

private lemma contDiff_intervalIntegral_right {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_primitive (fun a b => hF.continuous.intervalIntegrable a b) 0
  | succ k _ =>
    simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t =>
        (intervalIntegral.integral_hasDerivAt_right
          (hF.continuous.intervalIntegrable 0 t)
          (hF.continuous.stronglyMeasurableAtFilter _ _)
          hF.continuous.continuousAt).differentiableAt, ?_⟩
    have hderiv : deriv (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) = F := funext fun t =>
      (intervalIntegral.integral_hasDerivAt_right
        (hF.continuous.intervalIntegrable 0 t)
        (hF.continuous.stronglyMeasurableAtFilter _ _)
        hF.continuous.continuousAt).deriv
    rw [hderiv]
    exact ⟨fun h => by simp at h, hF.of_le (WithTop.coe_le_coe.mpr le_top)⟩

private noncomputable def antiderivB (t : ℝ) : ℝ :=
  -2 * Real.cos t + t / 2 - Real.sin (2 * t) / 4

private lemma hasDerivAt_antiderivB (t : ℝ) :
    HasDerivAt antiderivB ((2 + Real.sin t) * Real.sin t) t := by
  have h1 : HasDerivAt (fun s => -2 * Real.cos s) (2 * Real.sin t) t :=
    ((Real.hasDerivAt_cos t).const_mul (-2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => s / 2) (1 / 2 : ℝ) t :=
    ((hasDerivAt_id t).div_const (2 : ℝ)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s => Real.sin (2 * s) / 4) ((1 / 2 : ℝ) * Real.cos (2 * t)) t :=
    (((Real.hasDerivAt_sin (2 * t)).comp t
      ((hasDerivAt_id t).const_mul (2 : ℝ))).div_const 4).congr_deriv (by ring)
  refine ((h1.add h2).sub h3).congr_deriv ?_
  have hcos2 := Real.cos_two_mul' t
  have hpyth := Real.sin_sq_add_cos_sq t
  nlinarith

private lemma antiderivB_add_two_pi (t : ℝ) :
    antiderivB (t + 2 * Real.pi) = antiderivB t + Real.pi := by
  simp only [antiderivB, Real.cos_add_two_pi]
  have hs : Real.sin (2 * (t + 2 * Real.pi)) = Real.sin (2 * t) := by
    have : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  rw [hs]; ring

private lemma contDiff_antiderivB : ContDiff ℝ ∞ antiderivB := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => -2 * Real.cos t) := contDiff_const.mul Real.contDiff_cos
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => t / 2) := contDiff_id.div_const 2
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => Real.sin (2 * t) / 4) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4
  exact (h1.add h2).sub h3

lemma part3_torus1_twisted :
    ∃ (X : TorusVectorField 1) (M₁ M₂ : TorusMetric 1),
      (∃ f : TorusForm 1 0, f.1 ≠ 0 ∧ twistedDeriv M₁ X f = 0) ∧
      (∃ φ : TorusForm 1 1, ∀ h : TorusForm 1 0, twistedDeriv M₁ X h ≠ φ.1) ∧
      (∀ f : TorusForm 1 0, twistedDeriv M₂ X f = 0 → f.1 = 0) ∧
      (∀ φ : TorusForm 1 1, ∃ h : TorusForm 1 0, twistedDeriv M₂ X h = φ.1) := by
  refine ⟨sinField1, metric1A, metric1B, ?_, ?_, ?_, ?_⟩
  -- 3a: nonzero f with d_{β₁} f = 0
  · let fA : TorusForm 1 0 :=
      ⟨fun x => constOfIsEmpty ℝ (Vec 1) (Fin 0) (Real.exp (-Real.cos (x 0))),
        (constOfIsEmptyLIE ℝ (Vec 1) ℝ (Fin 0)).toContinuousLinearMap.contDiff.comp
          (Real.contDiff_exp.comp (Real.contDiff_cos.comp (projCLM (0 : Fin 1)).contDiff).neg),
        fun x j => by fin_cases j; simp [Real.cos_add_two_pi]⟩
    refine ⟨fA, ?_, ?_⟩
    · intro h0
      have hv := congr_arg (fun F : Vec 1 → AltForm 1 0 => F ![0] Fin.elim0) h0
      simp [fA] at hv
    · funext x
      have hx : x = ![x 0] := by ext i; fin_cases i; rfl
      rw [hx]
      apply altForm1_ext
      change twistedDeriv metric1A sinField1 fA ![x 0] ![![1]] = 0
      rw [twistedDeriv1_eval]
      have hd : HasDerivAt (fun s : ℝ => Real.exp (-Real.cos s))
          (Real.sin (x 0) * Real.exp (-Real.cos (x 0))) (x 0) := by
        have h0 := (Real.hasDerivAt_exp (-Real.cos (x 0))).comp (x 0)
          (Real.hasDerivAt_cos (x 0)).neg
        exact h0.congr_deriv (by ring)
      have hzv : (fun s => zeroFormVal fA ![s]) = fun s => Real.exp (-Real.cos s) := rfl
      rw [hzv, hd.deriv]
      simp [fA, zeroFormVal, metricOneForm, metric1A, sinField1, projCLM_apply]
      ring
  -- 3b: 1-form φ not in image of d_{β₁}
  · let φA : TorusForm 1 1 :=
      ⟨fun x => Real.exp (-Real.cos (x 0)) • dxForm1,
        contDiff_smul_const
          (Real.contDiff_exp.comp (Real.contDiff_cos.comp (projCLM (0 : Fin 1)).contDiff).neg)
          dxForm1,
        fun x j => by fin_cases j; simp [Real.cos_add_two_pi]⟩
    refine ⟨φA, fun h heq => ?_⟩
    set u : ℝ → ℝ := fun t => zeroFormVal h ![t]
    have hu_smooth : ContDiff ℝ ∞ u := by
      have hval := (ContinuousAlternatingMap.apply ℝ (Vec 1) ℝ
        (Fin.elim0 : Fin 0 → Vec 1)).contDiff.comp h.2.1
      exact hval.comp (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun s => Real.exp (Real.cos s) * u s) 1 t := by
      intro t _
      have hev := congr_arg (fun F : Vec 1 → AltForm 1 1 => F ![t] ![![1]]) heq
      rw [twistedDeriv1_eval] at hev
      simp only [φA, ContinuousAlternatingMap.smul_apply, dxForm1_apply, smul_eq_mul,
        metricOneForm, metric1A, sinField1, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
        projCLM_apply, Matrix.cons_val_zero, mul_one] at hev
      have hev' : deriv u t - u t * Real.sin t = Real.exp (-Real.cos t) := hev
      have hu_d : HasDerivAt u (deriv u t) t := (hu_smooth.differentiable (by simp) t).hasDerivAt
      have he_d : HasDerivAt (fun s => Real.exp (Real.cos s))
          (-Real.sin t * Real.exp (Real.cos t)) t :=
        ((Real.hasDerivAt_exp (Real.cos t)).comp t (Real.hasDerivAt_cos t)).congr_deriv (by ring)
      refine (he_d.mul hu_d).congr_deriv ?_
      have hmul_exp : Real.exp (Real.cos t) * Real.exp (-Real.cos t) = 1 := by
        rw [← Real.exp_add]; simp
      calc -Real.sin t * Real.exp (Real.cos t) * u t + Real.exp (Real.cos t) * deriv u t
          = Real.exp (Real.cos t) * (deriv u t - u t * Real.sin t) := by ring
        _ = Real.exp (Real.cos t) * Real.exp (-Real.cos t) := by rw [hev']
        _ = 1 := hmul_exp
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_const.intervalIntegrable _ _)
    have hper : u (2 * Real.pi) = u 0 := by
      have hp : (![2 * Real.pi] : Vec 1) = ![0] + Pi.single (0 : Fin 1) (2 * Real.pi) := by
        ext i; fin_cases i; simp
      simp only [u, zeroFormVal, hp, h.2.2 ![0] 0]
    rw [Real.cos_two_pi, Real.cos_zero, hper, sub_self, intervalIntegral.integral_const] at hint
    simp [Real.pi_ne_zero] at hint
  -- 3c: ker(d_{β₂}) = 0
  · intro f hf
    set u : ℝ → ℝ := fun t => zeroFormVal f ![t]
    have hu_smooth : ContDiff ℝ ∞ u := by
      have hval := (ContinuousAlternatingMap.apply ℝ (Vec 1) ℝ
        (Fin.elim0 : Fin 0 → Vec 1)).contDiff.comp f.2.1
      exact hval.comp (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id)
    have hcd : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-antiderivB s) * u s) 0 t := by
      intro t
      have hev := congr_arg (fun F : Vec 1 → AltForm 1 1 => F ![t] ![![1]]) hf
      change twistedDeriv metric1B sinField1 f ![t] ![![1]] = 0 at hev
      rw [twistedDeriv1_eval] at hev
      simp only [metricOneForm, metric1B, sinField1, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, projCLM_apply, smul_eq_mul,
        Matrix.cons_val_zero, mul_one] at hev
      have hdu : deriv u t = u t * ((2 + Real.sin t) * Real.sin t) := by linarith
      have he_d : HasDerivAt (fun s => Real.exp (-antiderivB s))
          (-((2 + Real.sin t) * Real.sin t) * Real.exp (-antiderivB t)) t := by
        have h0 := (Real.hasDerivAt_exp (-antiderivB t)).comp t (hasDerivAt_antiderivB t).neg
        exact h0.congr_deriv (by ring)
      have hu_d : HasDerivAt u (deriv u t) t := (hu_smooth.differentiable (by simp) t).hasDerivAt
      refine (he_d.mul hu_d).congr_deriv ?_
      rw [hdu]; ring
    have hconst : ∀ t, Real.exp (-antiderivB t) * u t = Real.exp (-antiderivB 0) * u 0 :=
      fun t => is_const_of_deriv_eq_zero (fun s => (hcd s).differentiableAt)
        (fun s => (hcd s).deriv) t 0
    have hper : u (2 * Real.pi) = u 0 := by
      have hp : (![2 * Real.pi] : Vec 1) = ![0] + Pi.single (0 : Fin 1) (2 * Real.pi) := by
        ext i; fin_cases i; simp
      simp only [u, zeroFormVal, hp, f.2.2 ![0] 0]
    have h2pi := hconst (2 * Real.pi)
    have hB2pi : antiderivB (2 * Real.pi) = antiderivB 0 + Real.pi := by
      simpa using antiderivB_add_two_pi 0
    rw [hB2pi, hper, neg_add, Real.exp_add] at h2pi
    have hexp_ne : Real.exp (-Real.pi) ≠ 1 := by
      intro heq
      have : -Real.pi = 0 := Real.exp_injective (by rw [heq, Real.exp_zero])
      linarith [Real.pi_pos]
    have hu0 : u 0 = 0 := by
      by_contra hne
      have h1 : Real.exp (-antiderivB 0) * u 0 ≠ 0 := mul_ne_zero (Real.exp_ne_zero _) hne
      have h2 : (Real.exp (-antiderivB 0) * u 0) * Real.exp (-Real.pi) =
          (Real.exp (-antiderivB 0) * u 0) * 1 := by linarith
      exact hexp_ne (mul_left_cancel₀ h1 h2)
    ext x w
    have hw : w = Fin.elim0 := Subsingleton.elim w Fin.elim0
    subst hw
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx]
    change u (x 0) = 0
    have hxt := hconst (x 0)
    rw [hu0, mul_zero] at hxt
    exact (mul_eq_zero.mp hxt).resolve_left (Real.exp_ne_zero _)
  -- 3d: surjectivity of d_{β₂} onto Ω¹(𝕋¹)
  · intro φ
    set a : ℝ → ℝ := fun t => φ.1 ![t] ![![1]]
    have ha_smooth : ContDiff ℝ ∞ a := by
      have hev := (ContinuousAlternatingMap.apply ℝ (Vec 1) ℝ ![![1]]).contDiff.comp φ.2.1
      exact hev.comp (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id)
    have ha_per : ∀ t, a (t + 2 * Real.pi) = a t := by
      intro t
      have hp : (![t + 2 * Real.pi] : Vec 1) = ![t] + Pi.single (0 : Fin 1) (2 * Real.pi) := by
        ext i; fin_cases i; simp
      simp only [a, hp, φ.2.2 ![t] 0]
    set F : ℝ → ℝ := fun s => Real.exp (-antiderivB s) * a s
    have hF_smooth : ContDiff ℝ ∞ F :=
      (Real.contDiff_exp.comp contDiff_antiderivB.neg).mul ha_smooth
    have hden_ne : 1 - Real.exp Real.pi ≠ 0 := by
      intro h0
      have : Real.exp Real.pi = 1 := by linarith
      have : Real.pi = 0 := Real.exp_injective (by rw [this, Real.exp_zero])
      linarith [Real.pi_pos]
    set c₀ : ℝ := (Real.exp Real.pi / (1 - Real.exp Real.pi)) *
      ∫ s in (0 : ℝ)..(2 * Real.pi), F s
    set hfun : ℝ → ℝ := fun t => Real.exp (antiderivB t) * (c₀ + ∫ s in (0 : ℝ)..t, F s)
    have hh_smooth : ContDiff ℝ ∞ hfun :=
      (Real.contDiff_exp.comp contDiff_antiderivB).mul
        (contDiff_const.add (contDiff_intervalIntegral_right hF_smooth))
    have hh_per : ∀ t, hfun (t + 2 * Real.pi) = hfun t := by
      intro t
      simp only [hfun, antiderivB_add_two_pi, Real.exp_add]
      have hsplit : ∫ s in (0 : ℝ)..(t + 2 * Real.pi), F s =
          (∫ s in (0 : ℝ)..(2 * Real.pi), F s) +
            ∫ s in (2 * Real.pi)..(t + 2 * Real.pi), F s :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hF_smooth.continuous.intervalIntegrable _ _)
          (hF_smooth.continuous.intervalIntegrable _ _)).symm
      have hshift : ∫ s in (2 * Real.pi)..(t + 2 * Real.pi), F s =
          Real.exp (-Real.pi) * ∫ s in (0 : ℝ)..t, F s := by
        have hcomp := intervalIntegral.integral_comp_add_right F (2 * Real.pi) (a := 0) (b := t)
        simp only [zero_add] at hcomp
        rw [← hcomp, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [F, antiderivB_add_two_pi, ha_per, neg_add, Real.exp_add]
        ring
      rw [hsplit, hshift]
      have hexp_inv : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
        rw [← Real.exp_add]; simp
      have hc0_eq : Real.exp Real.pi * (c₀ + ∫ s in (0 : ℝ)..(2 * Real.pi), F s) = c₀ := by
        simp only [c₀]
        field_simp [hden_ne]
        ring
      calc Real.exp (antiderivB t) * Real.exp Real.pi *
            (c₀ + ((∫ s in (0 : ℝ)..(2 * Real.pi), F s) +
              Real.exp (-Real.pi) * ∫ s in (0 : ℝ)..t, F s))
          = Real.exp (antiderivB t) *
              (Real.exp Real.pi * (c₀ + ∫ s in (0 : ℝ)..(2 * Real.pi), F s) +
                (Real.exp Real.pi * Real.exp (-Real.pi)) * ∫ s in (0 : ℝ)..t, F s) := by ring
        _ = Real.exp (antiderivB t) * (c₀ + ∫ s in (0 : ℝ)..t, F s) := by
              rw [hc0_eq, hexp_inv, one_mul]
    let hForm : TorusForm 1 0 :=
      ⟨fun x => constOfIsEmpty ℝ (Vec 1) (Fin 0) (hfun (x 0)),
        (constOfIsEmptyLIE ℝ (Vec 1) ℝ (Fin 0)).toContinuousLinearMap.contDiff.comp
          (hh_smooth.comp (projCLM (0 : Fin 1)).contDiff),
        fun x j => by fin_cases j; simp [hh_per]⟩
    refine ⟨hForm, ?_⟩
    funext x
    have hx : x = ![x 0] := by ext i; fin_cases i; rfl
    rw [hx]
    apply altForm1_ext
    rw [twistedDeriv1_eval]
    have hI : HasDerivAt (fun s => c₀ + ∫ u in (0 : ℝ)..s, F u) (F (x 0)) (x 0) :=
      (intervalIntegral.integral_hasDerivAt_right
        (hF_smooth.continuous.intervalIntegrable 0 (x 0))
        (hF_smooth.continuous.stronglyMeasurableAtFilter _ _)
        hF_smooth.continuous.continuousAt).const_add c₀
    have heB : HasDerivAt (fun s => Real.exp (antiderivB s))
        (((2 + Real.sin (x 0)) * Real.sin (x 0)) * Real.exp (antiderivB (x 0))) (x 0) :=
      ((Real.hasDerivAt_exp (antiderivB (x 0))).comp (x 0)
        (hasDerivAt_antiderivB (x 0))).congr_deriv (by ring)
    have hd_h : HasDerivAt hfun
        (((2 + Real.sin (x 0)) * Real.sin (x 0)) * hfun (x 0) + a (x 0)) (x 0) := by
      refine (heB.mul hI).congr_deriv ?_
      have hinv : Real.exp (antiderivB (x 0)) * Real.exp (-antiderivB (x 0)) = 1 := by
        rw [← Real.exp_add]; simp
      simp only [hfun, F]
      calc (2 + Real.sin (x 0)) * Real.sin (x 0) * Real.exp (antiderivB (x 0)) *
              (c₀ + ∫ s in (0 : ℝ)..(x 0), Real.exp (-antiderivB s) * a s) +
            Real.exp (antiderivB (x 0)) * (Real.exp (-antiderivB (x 0)) * a (x 0))
          = (2 + Real.sin (x 0)) * Real.sin (x 0) *
              (Real.exp (antiderivB (x 0)) *
                (c₀ + ∫ s in (0 : ℝ)..(x 0), Real.exp (-antiderivB s) * a s)) +
            (Real.exp (antiderivB (x 0)) * Real.exp (-antiderivB (x 0))) * a (x 0) := by ring
        _ = (2 + Real.sin (x 0)) * Real.sin (x 0) *
              (Real.exp (antiderivB (x 0)) *
                (c₀ + ∫ s in (0 : ℝ)..(x 0), Real.exp (-antiderivB s) * a s)) +
            a (x 0) := by rw [hinv, one_mul]
    have hzv : (fun s => zeroFormVal hForm ![s]) = hfun := rfl
    rw [hzv, hd_h.deriv]
    simp [hForm, zeroFormVal, a, metricOneForm, metric1B, sinField1, projCLM_apply]
    ring

/-! ### Part 4: Dynamical information on `(𝕋ⁿ, g, X)` -/

private lemma zeroForm_grad_lyapunov {n : ℕ} (M : TorusMetric n) (X : TorusVectorField n)
    (f : TorusForm n 0) (hf : IsSubcomplexForm M X f) (hne : f.1 ≠ 0) :
    (∀ x, zeroFormVal f x ≠ 0) ∧
    let u : Vec n → ℝ := fun x => Real.log |zeroFormVal f x|
    ContDiff ℝ ∞ u ∧ IsPeriodic u ∧
    (∀ x v, fderiv ℝ u x v = M.g x (X.1 x) v) ∧
    (∀ (γ : ℝ → Vec n), (∀ t, HasDerivAt γ (X.1 (γ t)) t) →
      ∀ t, HasDerivAt (fun s => u (γ s)) (M.g (γ t) (X.1 (γ t)) (X.1 (γ t))) t) := by
  have hf_val_smooth : ContDiff ℝ ∞ (zeroFormVal f) :=
    (ContinuousAlternatingMap.apply ℝ (Vec n) ℝ (Fin.elim0 : Fin 0 → Vec n)).contDiff.comp f.2.1
  have hf_fderiv : ∀ x v, fderiv ℝ (zeroFormVal f) x v = zeroFormVal f x * M.g x (X.1 x) v := by
    intro x v
    rw [← zeroForm_extDeriv_apply f x v, hf x, zeroForm_wedgeOne_apply]
    rfl
  -- Step 1: f never vanishes
  have hnv : ∀ x, zeroFormVal f x ≠ 0 := by
    have hex : ∃ x₀, zeroFormVal f x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext x w
      rw [Subsingleton.elim w Fin.elim0]
      exact hall x
    obtain ⟨x₀, hx₀⟩ := hex
    intro x
    set c : ℝ → Vec n := fun t => x₀ + t • (x - x₀)
    set ψ : ℝ → ℝ := fun t => zeroFormVal f (c t)
    set βc : ℝ → ℝ := fun t => M.g (c t) (X.1 (c t)) (x - x₀)
    have hc_deriv : ∀ t, HasDerivAt c (x - x₀) t := fun t => by
      simpa [c] using ((hasDerivAt_id t).smul_const (x - x₀)).const_add x₀
    have hψ_deriv : ∀ t, HasDerivAt ψ (ψ t * βc t) t := fun t => by
      have hd := (hf_val_smooth.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt
        t (hc_deriv t)
      rw [hf_fderiv] at hd
      exact hd
    have hβc_cont : Continuous βc := by
      have hc_cont : Continuous c := continuous_const.add (continuous_id.smul continuous_const)
      have hg_cont : Continuous (fun t => M.g (c t) (X.1 (c t))) :=
        ((M.smooth.continuous.comp hc_cont).clm_apply (X.2.1.continuous.comp hc_cont))
      exact (ContinuousLinearMap.apply ℝ ℝ (x - x₀)).continuous.comp hg_cont
    set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, βc s
    have hI_deriv : ∀ t, HasDerivAt I (βc t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hβc_cont.intervalIntegrable 0 t)
        (hβc_cont.stronglyMeasurableAtFilter _ _)
        hβc_cont.continuousAt
    have hcd : ∀ t, HasDerivAt (fun s => ψ s * Real.exp (-I s)) 0 t := fun t => by
      have he0 := (Real.hasDerivAt_exp (-I t)).comp t (hI_deriv t).neg
      have he : HasDerivAt (fun s => Real.exp (-I s)) (-(βc t) * Real.exp (-I t)) t :=
        he0.congr_deriv (by ring)
      exact ((hψ_deriv t).mul he).congr_deriv (by ring)
    have hconst := is_const_of_deriv_eq_zero (fun s => (hcd s).differentiableAt)
      (fun s => (hcd s).deriv) 1 0
    have hc0 : c 0 = x₀ := by simp [c]
    have hc1 : c 1 = x := by simp [c]
    have hI0 : I 0 = 0 := intervalIntegral.integral_same
    rw [hI0, neg_zero, Real.exp_zero, mul_one] at hconst
    intro hfx
    have hψ1 : ψ 1 = 0 := by simpa [ψ, hc1] using hfx
    rw [hψ1, zero_mul] at hconst
    exact hx₀ (by simpa [ψ, hc0] using hconst.symm)
  -- Step 2: u = log |f| is smooth, periodic, with fderiv u = β
  let u : Vec n → ℝ := fun x => Real.log |zeroFormVal f x|
  have hu_smooth : ContDiff ℝ ∞ u := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have heq : u = fun y => Real.log (zeroFormVal f y) := funext fun y => Real.log_abs _
    rw [heq]
    exact (Real.contDiffAt_log.mpr (hnv x)).comp x hf_val_smooth.contDiffAt
  have hu_per : IsPeriodic u := fun x j => by simp [u, zeroFormVal, f.2.2 x j]
  have hu_fderiv : ∀ x v, fderiv ℝ u x v = M.g x (X.1 x) v := by
    intro x v
    have heq : u = Real.log ∘ zeroFormVal f := funext fun y => Real.log_abs _
    have hcomp := (Real.hasDerivAt_log (hnv x)).comp_hasFDerivAt x
      (hf_val_smooth.differentiable (by simp) x).hasFDerivAt
    rw [heq, hcomp.fderiv]
    simp only [_root_.smul_apply, smul_eq_mul, hf_fderiv]
    field_simp [hnv x]
  refine ⟨hnv, hu_smooth, hu_per, hu_fderiv, ?_⟩
  intro γ hγ t
  have hcomp := (hu_smooth.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  exact hcomp.congr_deriv (hu_fderiv (γ t) (X.1 (γ t)))

lemma part4_dynamics :
    ∀ (n : ℕ) (M : TorusMetric n) (X : TorusVectorField n),
      ((∃ φ : TorusForm n 0, IsSubcomplexCocycle M X φ ∧ φ.1 ≠ 0) ↔ X.1 = 0) ∧
      (HasNonconstantPeriodicOrbit X → ∀ f : TorusForm n 0, IsSubcomplexForm M X f → f.1 = 0) ∧
      (∀ f : TorusForm n 0, IsSubcomplexForm M X f → f.1 ≠ 0 →
        (∀ x, zeroFormVal f x ≠ 0) ∧
        let u : Vec n → ℝ := fun x => Real.log |zeroFormVal f x|
        ContDiff ℝ ∞ u ∧ IsPeriodic u ∧
        (∀ x v, fderiv ℝ u x v = M.g x (X.1 x) v) ∧
        (∀ (γ : ℝ → Vec n), (∀ t, HasDerivAt γ (X.1 (γ t)) t) →
          ∀ t, HasDerivAt (fun s => u (γ s)) (M.g (γ t) (X.1 (γ t)) (X.1 (γ t))) t)) := by
  intro n M X
  refine ⟨?_, ?_, fun f hf hne => zeroForm_grad_lyapunov M X f hf hne⟩
  -- 4a: H^0(C*, d) ≠ 0 ↔ X = 0
  · constructor
    · rintro ⟨φ, ⟨hsub, hd0⟩, hne⟩
      have hnv := (zeroForm_grad_lyapunov M X φ hsub hne).1
      funext x
      have hgx : M.g x (X.1 x) (X.1 x) = 0 := by
        have h1 : extDeriv φ.1 x ![X.1 x] = 0 := by rw [hd0]; simp
        rw [hsub x, zeroForm_wedgeOne_apply] at h1
        exact (mul_eq_zero.mp h1).resolve_left (hnv x)
      by_contra hX0
      linarith [M.pos x (X.1 x) hX0]
    · intro hX0
      let φ1 : TorusForm n 0 :=
        ⟨fun _ => constOfIsEmpty ℝ (Vec n) (Fin 0) 1, contDiff_const, fun _ _ => rfl⟩
      have hd0 : extDeriv φ1.1 = 0 := by
        ext x v
        rw [extDeriv_constOfIsEmpty]
        simp
      refine ⟨φ1, ⟨fun x => ?_, hd0⟩, ?_⟩
      · rw [hd0]
        ext v
        have hv : v = ![v 0] := by ext i; fin_cases i; rfl
        rw [hv, zeroForm_wedgeOne_apply]
        simp [metricOneForm, hX0]
      · intro h0
        have := congr_arg (fun F : Vec n → AltForm n 0 => F 0 Fin.elim0) h0
        simp [φ1] at this
  -- 4b: Non-constant periodic orbit forces C^0(𝕋ⁿ, M, X) = 0
  · rintro ⟨γ, T, m, hT, hγ_smooth, hγ_ode, hγ_per, ⟨t₀, ht₀⟩⟩ f hf
    by_contra hne
    obtain ⟨_, hu_smooth, hu_per, _, hu_ode⟩ := zeroForm_grad_lyapunov M X f hf hne
    let u : Vec n → ℝ := fun x => Real.log |zeroFormVal f x|
    have hγ_has : ∀ t, HasDerivAt γ (X.1 (γ t)) t := fun t => by
      rw [← hγ_ode t]
      exact (hγ_smooth.differentiable (by simp) t).hasDerivAt
    have hg_cont : Continuous (fun t => M.g (γ t) (X.1 (γ t)) (X.1 (γ t))) :=
      (((M.smooth.continuous.comp hγ_smooth.continuous).clm_apply
        (X.2.1.continuous.comp hγ_smooth.continuous)).clm_apply
        (X.2.1.continuous.comp hγ_smooth.continuous))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hu_ode γ hγ_has t) (hg_cont.intervalIntegrable 0 T)
    have huT : u (γ T) = u (γ 0) := by
      have h0T : γ T = γ 0 + fun j => (m j : ℝ) * (2 * Real.pi) := by simpa using hγ_per 0
      rw [h0T]
      exact isPeriodic_add_lattice hu_per (γ 0) m
    change ∫ y in (0 : ℝ)..T, M.g (γ y) (X.1 (γ y)) (X.1 (γ y)) = u (γ T) - u (γ 0) at hint
    rw [huT, sub_self] at hint
    have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ M.g (γ t) (X.1 (γ t)) (X.1 (γ t)) := by
      intro t _
      by_cases h0 : X.1 (γ t) = 0
      · simp [h0]
      · exact (M.pos (γ t) (X.1 (γ t)) h0).le
    have hzero_Icc : ∀ t ∈ Set.Icc (0 : ℝ) T, M.g (γ t) (X.1 (γ t)) (X.1 (γ t)) = 0 :=
      eq_zero_of_integral_eq_zero_of_nonneg hT hg_cont.continuousOn hnonneg hint
    -- Reduce t₀ modulo T into [0, T]
    set k : ℤ := ⌊t₀ / T⌋
    set t₁ : ℝ := t₀ - (k : ℝ) * T
    have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) T := by
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hT).mp (Int.floor_le (t₀ / T)); linarith
      · have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t₀ / T)); linarith
    have hγ_shift : ∀ (s : ℝ) (r : ℤ),
        γ (s + (r : ℝ) * T) = γ s + fun j => ((r * m j : ℤ) : ℝ) * (2 * Real.pi) := by
      intro s r
      induction r using Int.induction_on with
      | zero => simp; rfl
      | succ q ih =>
        have h1 : s + (((q : ℤ) + 1 : ℤ) : ℝ) * T = (s + ((q : ℤ) : ℝ) * T) + T := by
          push_cast; ring
        rw [h1, hγ_per, ih]
        ext j; simp only [Pi.add_apply]; push_cast; ring
      | pred q ih =>
        have h1 : (s + ((-(q : ℤ) - 1 : ℤ) : ℝ) * T) + T = s + ((-(q : ℤ) : ℤ) : ℝ) * T := by
          push_cast; ring
        have h2 := hγ_per (s + ((-(q : ℤ) - 1 : ℤ) : ℝ) * T)
        rw [h1, ih] at h2
        ext j
        have h2j := congr_fun h2 j
        simp only [Pi.add_apply] at h2j ⊢
        push_cast at h2j ⊢
        linarith
    have hXt1 : X.1 (γ t₁) = X.1 (γ t₀) := by
      have h0 : t₀ = t₁ + (k : ℝ) * T := by simp [t₁]
      rw [h0, hγ_shift t₁ k]
      exact (isPeriodic_add_lattice X.2.2 (γ t₁) (fun j => k * m j)).symm
    have hpos : 0 < M.g (γ t₁) (X.1 (γ t₁)) (X.1 (γ t₁)) :=
      M.pos (γ t₁) (X.1 (γ t₁)) (by rw [hXt1]; exact ht₀)
    linarith [hzero_Icc t₁ ht₁]

/-! ### Part 5: Simplicial cochain counterexample on `Δ²` -/

private def betaDelta2 : Cochain2 1 := fun σ =>
  if σ.1 0 = 0 ∧ σ.1 1 = 1 then 1
  else if σ.1 0 = 1 ∧ σ.1 1 = 2 then 1
  else if σ.1 0 = 0 ∧ σ.1 1 = 2 then 3
  else 0

private def alphaDelta2 : Cochain2 0 := fun σ =>
  if σ.1 0 = 0 then 1
  else if σ.1 0 = 1 then 2
  else 4

lemma part5_simplicial :
    ∃ (β : Cochain2 1) (α : Cochain2 0),
      simplicialCoboundary α = simplicialCup α β ∧
      simplicialCoboundary (simplicialCoboundary α) ≠
        simplicialCup (simplicialCoboundary α) β := by
  refine ⟨betaDelta2, alphaDelta2, ?_, ?_⟩
  · ext ⟨σ, hσ⟩
    simp only [simplicialCoboundary, simplicialCup, face2, frontFace2, backFace2,
      betaDelta2, alphaDelta2]
    have hle : σ 0 ≤ σ 1 := hσ (by decide : (0 : Fin 2) ≤ 1)
    generalize hσ0 : σ 0 = a at hle ⊢
    generalize hσ1 : σ 1 = b at hle ⊢
    fin_cases a <;> fin_cases b <;> simp_all [Fin.sum_univ_succ, Fin.succAbove] <;> norm_num
  · intro heq
    let σ012 : Simplex2 2 := ⟨id, fun _ _ h => h⟩
    have hv := congr_fun heq σ012
    simp only [simplicialCoboundary, simplicialCup, face2, frontFace2, backFace2,
      betaDelta2, alphaDelta2, σ012, id, Fin.sum_univ_succ, Fin.sum_univ_zero] at hv
    simp [Fin.succAbove, Fin.castLE, Fin.natAdd] at hv
    norm_num at hv

/-! ### Part 6: Positive graded-commutative CDGA subcomplex theorem -/

lemma part6_cdga :
    ∀ (C : GradedCommDGA) (β : C.A 1) (k : ℕ) (α : C.A k),
      C.d α = C.mul α β → C.d (C.d α) = C.mul (C.d α) β := by
  intro C β k α hα
  let _ := C.instAddCommGroup 2
  let _ := C.instModule 2
  let _ := C.instAddCommGroup (k + 2)
  have hβ2 : C.mul β β = 0 := by
    have hcomm := C.mul_comm_graded β β
    simp only [mul_one, pow_one, neg_one_smul] at hcomm
    have h2 : (2 : ℝ) • C.mul β β = 0 := by
      rw [two_smul]
      nth_rw 2 [hcomm]
      exact add_neg_cancel _
    have := congr_arg (fun z : C.A 2 => (2 : ℝ)⁻¹ • z) h2
    simpa [smul_smul] using this
  have hdd : C.d (C.d α) = 0 := C.d_d α
  have hmul : C.mul (C.d α) β = 0 := by
    rw [hα, C.mul_assoc, hβ2, C.mul_zero]
  rw [hdd, hmul]

end MO333528Proof

theorem OMA.solution : type_of% @OMA.S_mo_333528.main :=
  ⟨MO333528Proof.part1_subcomplex_closed, MO333528Proof.part2_torus2,
    MO333528Proof.part3_torus1_twisted, MO333528Proof.part4_dynamics,
    MO333528Proof.part5_simplicial, MO333528Proof.part6_cdga⟩
