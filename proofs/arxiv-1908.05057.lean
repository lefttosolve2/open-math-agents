import OMAStatements.S_arxiv_1908_05057

open OMA.S_arxiv_1908_05057
open NormedSpace
open scoped Matrix.Norms.Operator

section RackCounterexample

noncomputable section

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev V := Fin 3 → ℂ
private abbrev EndC := V →L[ℂ] V

private def inc : V →L[ℂ] M :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun x => !![x 0, x 1; x 2, -(x 0)]
    map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
    map_smul' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp
  } : V →ₗ[ℂ] M)

local instance : Coe V M := ⟨inc⟩

private theorem inc_injective : Function.Injective inc := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun a : M => a 0 0) h
  · exact congrArg (fun a : M => a 0 1) h
  · exact congrArg (fun a : M => a 1 0) h

private theorem tr_zero (x : V) : (x : M).trace = 0 := by
  change Matrix.trace (!![x 0, x 1; x 2, -(x 0)] : M) = 0
  simp [Matrix.trace, Fin.sum_univ_two]

private def proj : M →L[ℂ] V :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun a => ![a 0 0, a 0 1, a 1 0]
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl
  } : M →ₗ[ℂ] V)

private theorem proj_coe {x : M} (hx : x.trace = 0) : (proj x : M) = x := by
  change (!![x 0 0, x 0 1; x 1 0, -(x 0 0)] : M) = x
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  linear_combination -hx

private def restrictEnd : EndC →L[ℝ] V →L[ℝ] V :=
  ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ

private def transportEnd : (M →L[ℂ] M) →L[ℂ] EndC :=
  LinearMap.toContinuousLinearMap ({
    toFun := fun f => proj.comp (f.comp inc)
    map_add' := by intros; ext x; simp
    map_smul' := by intros; ext x; simp
  } : (M →L[ℂ] M) →ₗ[ℂ] EndC)

private def conjMap (p q : M) : EndC :=
  transportEnd (ContinuousLinearMap.mulLeftRight ℂ M p q)

private def commutatorMap (x : M) : M →L[ℂ] M :=
  ContinuousLinearMap.mul ℂ M x - (ContinuousLinearMap.mul ℂ M).flip x

private def bracketC (x : V) : EndC := transportEnd (commutatorMap x)

private def bracket : V →L[ℝ] V →L[ℝ] V :=
  let b : V →L[ℂ] EndC := LinearMap.toContinuousLinearMap ({
    toFun := bracketC
    map_add' := by
      intro x y
      have h : commutatorMap (inc (x + y)) = commutatorMap (inc x) + commutatorMap (inc y) := by
        unfold commutatorMap
        simp only [map_add]
        abel
      show transportEnd (commutatorMap (inc (x + y))) =
        transportEnd (commutatorMap (inc x)) + transportEnd (commutatorMap (inc y))
      rw [h, transportEnd.map_add]
    map_smul' := by
      intro c x
      have h : commutatorMap (inc (c • x)) = c • commutatorMap (inc x) := by
        unfold commutatorMap
        simp only [map_smul]
        exact (smul_sub c _ _).symm
      show transportEnd (commutatorMap (inc (c • x))) = c • transportEnd (commutatorMap (inc x))
      rw [h, transportEnd.map_smul]
  } : V →ₗ[ℂ] EndC)
  restrictEnd.comp (b.restrictScalars ℝ)

private theorem bracket_val (x y : V) :
    (bracket x y : M) = (x : M) * (y : M) - (y : M) * (x : M) := by
  change (proj ((x : M) * (y : M) - (y : M) * (x : M)) : M) = _
  apply proj_coe
  rw [Matrix.trace_sub, Matrix.trace_mul_comm (x : M) (y : M), sub_self]

private def E (a : ℂ) : V := ![0, a, 0]
private def F (a : ℂ) : V := ![0, 0, a]
private def D (a : ℂ) : V := ![a, 0, 0]

private theorem bracket_ED (a b : ℂ) : bracket (E a) (D b) = E (-2 * b * a) := by
  apply inc_injective
  rw [bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, E, D] <;> ring

private theorem bracket_FD (a b : ℂ) : bracket (F a) (D b) = F (2 * b * a) := by
  apply inc_injective
  rw [bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, F, D] <;> ring

private theorem bracket_DE (a b : ℂ) : bracket (D a) (E b) = E (2 * a * b) := by
  apply inc_injective
  rw [bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, E, D] <;> ring

private theorem bracket_EF (a b : ℂ) : bracket (E a) (F b) = D (a * b) := by
  apply inc_injective
  rw [bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, E, F, D] <;> ring

private theorem bracket_FE (a b : ℂ) : bracket (F a) (E b) = D (-a * b) := by
  apply inc_injective
  rw [bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, E, F, D] <;> ring

private theorem double_E (x : V) : bracket (E 1) (bracket (E 1) x) = E (-2 * (x : M) 1 0) := by
  apply inc_injective
  rw [bracket_val, bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, E] <;> ring

private theorem double_F (x : V) : bracket (F 1) (bracket (F 1) x) = F (-2 * (x : M) 0 1) := by
  apply inc_injective
  rw [bracket_val, bracket_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inc, F] <;> ring

private theorem decompose (x : V) :
    x = D ((x : M) 0 0) + E ((x : M) 0 1) + F ((x : M) 1 0) := by
  ext i
  fin_cases i <;> simp [D, E, F, inc]

private theorem D_one_ne_zero : D 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun x : V => (x : M) 0 0) h
  norm_num [D, inc] at hh

private theorem simple : IsSimpleBracket bracket := by
  refine ⟨?_, ?_, ⟨E 1, F 1, ?_⟩, ?_⟩
  · intro x
    apply inc_injective
    simp [bracket_val]
  · intro x y z
    apply inc_injective
    simp only [map_add, bracket_val]
    noncomm_ring
  · simpa [bracket_EF] using D_one_ne_zero
  · intro I hi
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    obtain ⟨x, hx, hn⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra! h
      apply hI
      exact le_antisymm (fun y hy => (Submodule.mem_bot ℝ).mpr (h y hy)) bot_le
    have toD (a : ℂ) (ha : a ≠ 0) (he : E a ∈ I) : D 1 ∈ I := by
      have q := hi (F (-a⁻¹)) (E a) he
      rw [bracket_FE, neg_neg, inv_mul_cancel₀ ha] at q
      exact q
    have hd : D 1 ∈ I := by
      by_cases h10 : (x : M) 1 0 = 0
      · by_cases h01 : (x : M) 0 1 = 0
        · have hdiag : (x : M) 0 0 ≠ 0 := by
            intro hd0
            apply hn
            rw [decompose x, hd0, h10, h01]
            apply inc_injective
            ext i j
            fin_cases i <;> fin_cases j <;> simp [D, E, F, inc]
          have ex : E 1 ∈ I := by
            have q := hi (E ((-2 * (x : M) 0 0)⁻¹)) x hx
            have hx' : x = D ((x : M) 0 0) := by
              rw [decompose x, h10, h01]
              apply inc_injective
              ext i j
              fin_cases i <;> fin_cases j <;> simp [D, E, F, inc]
            have q' : bracket (E ((-2 * (x : M) 0 0)⁻¹)) (D ((x : M) 0 0)) ∈ I := hx' ▸ q
            rw [bracket_ED, mul_inv_cancel₀ (mul_ne_zero (by norm_num) hdiag)] at q'
            exact q'
          exact toD 1 one_ne_zero ex
        · have hf := hi (F 1) _ (hi (F 1) x hx)
          rw [double_F] at hf
          have q := hi (E (-2 * (x : M) 0 1)⁻¹) _ hf
          rw [bracket_EF, inv_mul_cancel₀ (mul_ne_zero (by norm_num) h01)] at q
          exact q
      · have he := hi (E 1) _ (hi (E 1) x hx)
        rw [double_E] at he
        exact toD _ (mul_ne_zero (by norm_num) h10) he
    have he (a : ℂ) : E a ∈ I := by
      have q := hi (E (-a / 2)) (D 1) hd
      rw [bracket_ED, show -2 * (1 : ℂ) * (-a / 2) = a by ring] at q
      exact q
    have hf (a : ℂ) : F a ∈ I := by
      have q := hi (F (a / 2)) (D 1) hd
      rw [bracket_FD, show 2 * (1 : ℂ) * (a / 2) = a by ring] at q
      exact q
    have ha (a : ℂ) : D a ∈ I := by
      simpa [bracket_EF] using hi (E a) (F 1) (hf 1)
    apply top_unique
    intro y _
    rw [decompose y]
    exact I.add_mem (I.add_mem (ha _) (he _)) (hf _)

private def twist (x : V) : M :=
  (x : M) + ((Real.pi : ℂ) * Complex.I / 4 * ((x : M) * (x : M)).trace) • (x : M)

private def conjugator (x : V) : Mˣ where
  val := exp (twist x)
  inv := exp (-twist x)
  val_inv := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (twist x)).neg_right, add_neg_cancel, exp_zero]
  inv_val := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (twist x)).neg_left, neg_add_cancel, exp_zero]

private theorem conjugator_val (x : V) : (conjugator x : M) = exp (twist x) := rfl

private theorem conjugator_inv (x : V) : ((conjugator x)⁻¹ : Mˣ).val = exp (-twist x) := rfl

private def rackC (x : V) : EndC :=
  conjMap (exp (twist x)) (exp (-twist x))

private def rack (x : V) : V →L[ℝ] V := restrictEnd (rackC x)

private theorem trace_conj (u : Mˣ) (y : V) :
    (((u : M) * (y : M)) * (↑u⁻¹ : M)).trace = 0 := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, tr_zero]

private theorem rack_val (x y : V) :
    (rack x y : M) = (conjugator x : M) * (y : M) * (↑(conjugator x)⁻¹ : M) := by
  have hh := proj_coe (trace_conj (conjugator x) y)
  rw [conjugator_val, conjugator_inv] at hh ⊢
  exact hh

private theorem conjugator_equivariant (x y : V) :
    conjugator (rack x y) = conjugator x * conjugator y * (conjugator x)⁻¹ := by
  let u := conjugator x
  have hm (y z : M) :
      ((u : M) * y * ↑u⁻¹) * ((u : M) * z * ↑u⁻¹) = (u : M) * (y * z) * ↑u⁻¹ := by
    simp only [mul_assoc]
    rw [← mul_assoc (↑u⁻¹ : M) (u : M), Units.inv_mul, one_mul]
  have ht (y : M) : ((u : M) * y * ↑u⁻¹).trace = y.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have htw : twist (rack x y) = (u : M) * twist y * ↑u⁻¹ := by
    unfold twist
    rw [rack_val]
    change (u : M) * (y : M) * ↑u⁻¹ + _ = _
    rw [hm, ht, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  apply Units.ext
  simp only [conjugator_val, Units.val_mul]
  rw [htw, Matrix.exp_units_conj]
  rfl

private theorem rackC_analytic (x : V) : AnalyticAt ℂ rackC x := by
  have hX : AnalyticAt ℂ (inc : V → M) x := inc.analyticAt x
  let tr : M →L[ℂ] ℂ := (Matrix.traceLinearMap (Fin 2) ℂ ℂ).toContinuousLinearMap
  have htr := (tr.analyticAt _).comp (hX.mul hX)
  have ht : AnalyticAt ℂ twist x :=
    hX.add (((analyticAt_const (v := (Real.pi : ℂ) * Complex.I / 4)).mul htr).smul hX)
  have h₁ : AnalyticAt ℂ (fun y => exp (twist y)) x := (exp_analytic (𝕂 := ℂ) (twist x)).comp ht
  have hn : AnalyticAt ℂ (fun y => -twist y) x := ht.neg
  have h₂ : AnalyticAt ℂ (fun y => exp (-twist y)) x := (exp_analytic (𝕂 := ℂ) (-twist x)).comp (f := fun y : V => -twist y) hn
  exact (transportEnd.analyticAt _).comp
    (((ContinuousLinearMap.mulLeftRight ℂ M).analyticAt_bilinear _).comp (h₁.prod h₂))

private theorem rack_analytic : IsAnalyticRack rack := by
  refine ⟨?_, ?_, ?_, contDiff_iff_contDiffAt.mpr (fun x =>
    ((restrictEnd.analyticAt _).comp ((rackC_analytic x).restrictScalars (𝕜 := ℝ))).contDiffAt), ?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    apply inc_injective
    have h0 : twist (0 : V) = 0 := by simp [twist]
    simp only [rack_val, conjugator_val, conjugator_inv, h0, neg_zero, exp_zero, one_mul, mul_one]
    rfl
  · intro x
    let u := conjugator x
    let inv (y : V) : V := proj ((↑u⁻¹ : M) * (y : M) * (u : M))
    have hv (y : V) : (inv y : M) = (↑u⁻¹ : M) * (y : M) * (u : M) :=
      proj_coe (by simpa using trace_conj u⁻¹ y)
    have hl : Function.LeftInverse inv (rack x) := by
      intro y
      apply inc_injective
      rw [hv, rack_val]
      change (↑u⁻¹ : M) * ((u : M) * (y : M) * ↑u⁻¹) * (u : M) = (y : M)
      simp only [← mul_assoc, Units.inv_mul, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hr : Function.RightInverse inv (rack x) := by
      intro y
      apply inc_injective
      rw [rack_val, hv]
      change (u : M) * ((↑u⁻¹ : M) * (y : M) * (u : M)) * ↑u⁻¹ = (y : M)
      simp only [← mul_assoc, Units.mul_inv, one_mul]
      rw [mul_assoc, Units.mul_inv, mul_one]
    exact ⟨hl.injective, hr.surjective⟩
  · intro x y z
    apply inc_injective
    change (rack x (rack y z) : M) = (rack (rack x y) (rack x z) : M)
    simp only [rack_val, conjugator_equivariant, mul_inv_rev, inv_inv, Units.val_mul]
    let u := conjugator x
    let v := conjugator y
    change (u : M) * ((v : M) * (z : M) * ↑v⁻¹) * ↑u⁻¹ =
      ((u : M) * (v : M) * ↑u⁻¹) * ((u : M) * (z : M) * ↑u⁻¹) *
        ((u : M) * (↑v⁻¹ * ↑u⁻¹))
    simp only [mul_assoc]
    simp only [← mul_assoc (↑u⁻¹ : M) (u : M), Units.inv_mul, one_mul]
  · obtain ⟨p, hp⟩ := rackC_analytic 0
    refine ⟨restrictEnd.compFormalMultilinearSeries (p.restrictScalars ℝ), ?_⟩
    intro x
    let u : ℂ →L[ℂ] V := (1 : ℂ →L[ℂ] ℂ).smulRight x
    have hu0 : u 0 = 0 := map_zero _
    have hp0 : HasFPowerSeriesAt rackC p (u 0) := hu0.symm ▸ hp
    obtain ⟨r, hr⟩ := hp0.compContinuousLinearMap (u := u)
    have hdiff : Differentiable ℂ rackC := fun t => (rackC_analytic t).differentiableAt
    have hd : Differentiable ℂ (rackC ∘ u) := hdiff.comp u.differentiable
    have hg := hd.hasFPowerSeriesOnBall 0 (R := 1) (by norm_num)
    have hh := (hr.exchange_radius hg).hasSum (y := (1 : ℂ)) (by simp)
    have hh' := hh.map restrictEnd.toLinearMap restrictEnd.continuous
    change HasSum (fun n => restrictEnd (p n (fun _ => u 1)))
      (restrictEnd (rackC (u (0 + 1)))) at hh'
    change HasSum (fun n => restrictEnd (p n (fun _ => x))) (rack x)
    simpa only [u, zero_add, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, one_smul, rack] using hh'

private theorem tangent : HasTangentBracket rack bracket := by
  intro x y
  let X : M := x
  let Y : M := y
  let c : ℂ := (Real.pi : ℂ) * Complex.I / 4
  have hformula (t : ℝ) : twist (t • x) = t • X + t ^ 3 • ((c * (X * X).trace) • X) := by
    have hs : inc (t • x) = t • X := (inc.restrictScalars ℝ).map_smul t x
    unfold twist
    change inc (t • x) + (c * (inc (t • x) * inc (t • x)).trace) • inc (t • x) = _
    rw [hs, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    change (c * ((t : ℂ) * ((t : ℂ) * (X * X).trace))) • ((t : ℂ) • X) =
      ((↑(t ^ 3) : ℂ)) • ((c * (X * X).trace) • X)
    rw [smul_smul, smul_smul, Complex.ofReal_pow]
    congr 1
    ring
  have hlin := (hasDerivAt_id' (0 : ℝ)).smul_const X
  have hcub := ((hasDerivAt_id' (0 : ℝ)).pow 3).smul_const ((c * (X * X).trace) • X)
  have ht := hlin.add hcub
  simp only [Pi.pow_apply, one_smul,
    zero_pow (by decide : 3 - 1 ≠ 0), mul_zero, zero_mul, zero_smul, add_zero] at ht
  have htfun :
      ((fun t : ℝ => t • X) + fun t : ℝ => t ^ 3 • ((c * (X * X).trace) • X)) =
        fun t : ℝ => twist (t • x) := funext fun t => (hformula t).symm
  rw [htfun] at ht
  have hzero : twist (0 : V) = 0 := by simp [twist, show inc (0 : V) = 0 from map_zero inc]
  have he := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := M)
  have h0 : twist ((0 : ℝ) • x) = 0 := by simp [hzero]
  have hepos := he
  rw [← h0] at hepos
  have he' := hepos.comp_hasDerivAt 0 ht
  have hh0 : -twist ((0 : ℝ) • x) = 0 := by rw [h0, neg_zero]
  have heneg := he
  rw [← hh0] at heneg
  have hen' := heneg.comp_hasDerivAt 0 (f := fun t : ℝ => -twist (t • x)) ht.neg
  have hg := (he'.mul_const Y).mul hen'
  simp only [one_apply_eq_self, Function.comp_apply, h0, neg_zero, exp_zero, one_mul,
    mul_one, mul_neg, ← sub_eq_add_neg] at hg
  have hp := (proj.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  convert hp using 1
  · funext t
    rfl
  · rfl

private theorem E_one_eigen :
    bracket (D 1) (E 1) = (2 : ℝ) • E 1 := by
  rw [bracket_DE]
  apply inc_injective
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, inc, Complex.real_smul]

private theorem exp_eigen (A : V →L[ℝ] V) (v : V) (s : ℝ) (h : A v = s • v) :
    exp A v = exp s • v := by
  have hn (n : ℕ) : (A ^ n) v = s ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ]
  let ev : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  let sv : ℝ →L[ℝ] V := (1 : ℝ →L[ℝ] ℝ).smulRight v
  have h₁ := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map ev.toLinearMap ev.continuous
  have h₂ := (exp_series_hasSum_exp' (𝕂 := ℝ) s).map sv.toLinearMap sv.continuous
  exact (by simpa [ev, Function.comp_def, hn, smul_smul] using h₁ : HasSum
    (fun n => ((n.factorial : ℝ)⁻¹ * s ^ n) • v) (exp A v)).unique
    (by simpa [sv, Function.comp_def] using h₂)

private theorem witness_entry :
    (rack (D 1) (E 1) : M) 0 1 = -(Real.exp 2 : ℂ) := by
  let z : ℂ := 1 + (Real.pi : ℂ) * Complex.I / 2
  have hz : twist (D 1) = Matrix.diagonal ![z, -z] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [z, twist, D, inc, Matrix.trace, Fin.sum_univ_two] <;> ring
  rw [rack_val, conjugator_val, conjugator_inv, hz, Matrix.diagonal_neg, Matrix.exp_diagonal,
    Matrix.exp_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have h0 : exp (![(z : ℂ), -z] : Fin 2 → ℂ) 0 = exp z := by
    rw [Pi.coe_exp]
    rfl
  have h1 : exp (fun i : Fin 2 => -(![z, -z] i)) 1 = exp z := by
    rw [Pi.coe_exp]
    simp
  rw [h0, h1]
  have hE : (inc (E 1)) 0 1 = 1 := rfl
  rw [hE, mul_one, ← exp_add_of_commute (Commute.refl z)]
  rw [show z + z = (2 : ℂ) + (Real.pi : ℂ) * Complex.I by dsimp [z]; ring]
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  exact congrArg Neg.neg (Complex.ofReal_exp (2 : ℝ)).symm

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1908_05057.main) := by
  intro h
  obtain ⟨p, P, f, _, _, _, hf⟩ := h V bracket simple rack rack_analytic tangent
  let s := f (P (fun _ => D 1))
  have hx : (s • bracket (D 1)) (E 1) = (s * 2) • E 1 := by
    simp only [smul_apply, E_one_eigen, smul_smul]
  have q := congrArg (fun a : V →L[ℝ] V => inc (a (E 1)) 0 1) (hf (D 1))
  change inc (rack (D 1) (E 1)) 0 1 = inc (exp (s • bracket (D 1)) (E 1)) 0 1 at q
  rw [witness_entry, exp_eigen _ _ _ hx] at q
  have hs : inc (exp (s * 2) • E 1) 0 1 = (↑(exp (s * 2) : ℝ) : ℂ) := by
    have hlin := (inc.restrictScalars ℝ).map_smul (exp (s * 2)) (E 1)
    change inc (exp (s * 2) • E 1) = exp (s * 2) • inc (E 1) at hlin
    rw [hlin]
    change (exp (s * 2) : ℝ) • (inc (E 1) 0 1) = _
    simp [show inc (E 1) 0 1 = 1 from rfl, Complex.real_smul]
  rw [hs] at q
  have qr := congrArg Complex.re q
  have qr' : -Real.exp 2 = Real.exp (s * 2) := by
    simpa only [Complex.neg_re, Complex.ofReal_re, ← Real.exp_eq_exp_ℝ] using qr
  linarith only [qr', Real.exp_pos 2, Real.exp_pos (s * 2)]

end RackCounterexample
