import OMAStatements.S_arxiv_2003_12732

open scoped ENNReal
open Filter OMA.S_arxiv_2003_12732

noncomputable section

private abbrev Hilbert := lp (fun _ : ℤ => ℂ) 2
private abbrev Operator := Hilbert →L[ℂ] Hilbert

private theorem exponent_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def translateVector (i : ℤ) (x : Hilbert) : Hilbert := by
  refine ⟨fun n => x (n - i), ?_⟩
  apply memℓp_gen (p := 2) (E := fun _ : ℤ => ℂ)
  change Summable (fun n : ℤ => ‖x (n - i)‖ ^ (2 : ℝ≥0∞).toReal)
  exact (Equiv.subRight i).summable_iff.mpr (lp.memℓp x |>.summable exponent_pos)

private def shift (i : ℤ) : Unitary Hilbert where
  toFun := translateVector i
  invFun := translateVector (-i)
  left_inv x := by
    ext n
    change x (n - (-i) - i) = x n
    rw [show n - (-i) - i = n by omega]
  right_inv x := by
    ext n
    change x (n - i - (-i)) = x n
    rw [show n - i - (-i) = n by omega]
  map_add' x y := by ext n; rfl
  map_smul' c x := by ext n; rfl
  norm_map' x := by
    change ‖translateVector i x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow exponent_pos (translateVector i x),
      lp.norm_eq_tsum_rpow exponent_pos x]
    change (∑' n : ℤ, ‖x (n - i)‖ ^ (2 : ℝ≥0∞).toReal) ^ _ =
      (∑' n : ℤ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal) ^ _
    rw [show (∑' n : ℤ, ‖x (n - i)‖ ^ (2 : ℝ≥0∞).toReal) = _ from
      (Equiv.subRight i).tsum_eq (fun n : ℤ => ‖x n‖ ^ (2 : ℝ≥0∞).toReal)]

private abbrev sh (i : ℤ) : Operator := (shift i).toLinearIsometry.toContinuousLinearMap

private theorem sh_apply (a n : ℤ) (x : Hilbert) : sh a x n = x (n - a) := rfl

private theorem sh_add (i j : ℤ) : sh (i + j) = sh i * sh j := by
  ext x n
  change x (n - (i + j)) = x (n - i - j)
  rw [show n - (i + j) = n - i - j by omega]

private theorem sh_zero : sh 0 = 1 := by ext x n; change x (n - 0) = x n; simp

private def basis (n : ℤ) : Hilbert := lp.single 2 n 1

private theorem sh_basis (n : ℤ) : sh n (basis 0) = basis n := by
  ext k
  simp only [sh_apply, basis, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp_all <;> omega

private theorem commute_shifts {A : Operator} (h : Commute A (sh 1)) (i : ℤ) :
    Commute A (sh i) := by
  have hn : Commute A (sh (-1)) := by
    have h₁ : sh 1 * sh (-1) = 1 := by rw [← sh_add]; norm_num [sh_zero]
    have h₂ : sh (-1) * sh 1 = 1 := by rw [← sh_add]; norm_num [sh_zero]
    show A * sh (-1) = sh (-1) * A
    calc
      A * sh (-1) = (sh (-1) * sh 1) * (A * sh (-1)) := by rw [h₂, one_mul]
      _ = sh (-1) * ((sh 1 * A) * sh (-1)) := by simp only [mul_assoc]
      _ = sh (-1) * ((A * sh 1) * sh (-1)) := by rw [h.eq]
      _ = sh (-1) * A := by rw [mul_assoc A, h₁, mul_one]
  induction i using Int.induction_on with
  | zero => rw [sh_zero]; exact Commute.one_right _
  | succ n ih => rw [show (n : ℤ) + 1 = (n : ℤ) + 1 from rfl, sh_add]; exact ih.mul_right h
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, sh_add]
    exact ih.mul_right hn

private theorem commutant_formula {A : Operator} (h : Commute A (sh 1))
    (x : Hilbert) (k : ℤ) :
    A x k = ∑' i : ℤ, x i * A (basis 0) (k - i) := by
  have sub : ∀ i : ℤ, lp.single 2 i (x i) = x i • basis i := by
    intro i
    ext n
    by_cases hi : n = i <;> simp [basis, hi, lp.coeFn_smul]
  have s := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).map A A.continuous
  have s' := s.map (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k) (lp.evalCLM ℂ (fun _ : ℤ => ℂ) 2 k).continuous
  change HasSum (fun i : ℤ => A (lp.single 2 i (x i)) k) (A x k) at s'
  rw [← s'.tsum_eq]
  congr with i
  rw [sub, map_smul, ← sh_basis i]
  have eq := congrArg (fun T : Operator => T (basis 0)) (commute_shifts h i).eq
  change A (sh i (basis 0)) = sh i (A (basis 0)) at eq
  rw [eq, lp.coeFn_smul, Pi.smul_apply, sh_apply]
  rfl

private theorem shift_commutant_commutes {A B : Operator}
    (ha : Commute A (sh 1)) (hb : Commute B (sh 1)) : Commute A B := by
  suffices h : ∀ i, (A * B).comp (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i) =
      (B * A).comp (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => ℂ) 2 i) by
    exact lp.ext_continuousLinearMap (by norm_num) h
  have hc : Commute (A * B) (sh 1) := ha.mul_left hb
  have hd : Commute (B * A) (sh 1) := hb.mul_left ha
  intro i
  apply ContinuousLinearMap.ext
  intro c
  change (A * B) (lp.single 2 i c) = (B * A) (lp.single 2 i c)
  have hs : lp.single 2 i c = c • sh i (basis 0) := by
    rw [sh_basis]
    ext k
    by_cases hk : k = i <;> simp [basis, hk, lp.coeFn_smul]
  rw [hs, map_smul, map_smul]
  congr 1
  have eq₁ := congrArg (fun T : Operator => T (basis 0)) (commute_shifts hc i).eq
  have eq₂ := congrArg (fun T : Operator => T (basis 0)) (commute_shifts hd i).eq
  change (A * B) (sh i (basis 0)) = sh i ((A * B) (basis 0)) at eq₁
  change (B * A) (sh i (basis 0)) = sh i ((B * A) (basis 0)) at eq₂
  rw [eq₁, eq₂]
  congr 1
  ext k
  change A (B (basis 0)) k = B (A (basis 0)) k
  rw [commutant_formula ha, commutant_formula hb]
  rw [← (Equiv.subLeft k).tsum_eq (fun i : ℤ => A (basis 0) i * B (basis 0) (k - i))]
  congr with i
  change B (basis 0) i * A (basis 0) (k - i) =
    A (basis 0) (k - i) * B (basis 0) (k - (k - i))
  rw [show k - (k - i) = i by omega, mul_comm]

private def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_periodic (n : ℤ) : phase ((2 * Real.pi) * n) = 1 := by
  unfold phase
  push_cast
  rw [show (2 * (Real.pi : ℂ) * (n : ℂ)) * Complex.I =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring,
    Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private def gaugeVector (t : ℝ) (x : Hilbert) : Hilbert :=
  ⟨fun n => phase (t * n) * x n, memℓp_gen (p := 2) (E := fun _ : ℤ => ℂ) (by
    simpa only [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul] using
      (lp.memℓp x).summable exponent_pos)⟩
  where
  /-- Multiplication by the position phases preserves each coefficient norm. -/
  norm (n : ℤ) : ‖phase (t * n) * x n‖ = ‖x n‖ := by
    rw [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]

private def positionUnitary (t : ℝ) : Unitary Hilbert where
  toFun := gaugeVector t
  invFun := gaugeVector (-t)
  left_inv x := by
    ext n
    change phase (-t * n) * (phase (t * n) * x n) = x n
    rw [← mul_assoc, ← phase_add, show -t * (n : ℝ) + t * n = 0 by ring, phase_zero, one_mul]
  right_inv x := by
    ext n
    change phase (t * n) * (phase (-t * n) * x n) = x n
    rw [← mul_assoc, ← phase_add, show t * (n : ℝ) + -t * n = 0 by ring, phase_zero, one_mul]
  map_add' x y := by
    ext n
    change phase (t * n) * (x n + y n) = phase (t * n) * x n + phase (t * n) * y n
    exact mul_add ..
  map_smul' c x := by
    ext n
    change phase (t * n) * (c * x n) = c * (phase (t * n) * x n)
    ring
  norm_map' x := by
    change ‖gaugeVector t x‖ = ‖x‖
    rw [lp.norm_eq_tsum_rpow exponent_pos (gaugeVector t x),
      lp.norm_eq_tsum_rpow exponent_pos x]
    congr with n
    rw [show ‖gaugeVector t x n‖ = ‖x n‖ from gaugeVector.norm t x n]

private theorem gauge_apply (t : ℝ) (x : Hilbert) (n : ℤ) :
    positionUnitary t x n = phase (t * n) * x n := rfl

private theorem positionUnitary_zero : positionUnitary 0 = 1 := by
  ext x n
  simp [gauge_apply, phase_zero]

private theorem gauge_add (s t : ℝ) : positionUnitary (s + t) = positionUnitary s * positionUnitary t := by
  ext x n
  change positionUnitary (s + t) x n = positionUnitary s (positionUnitary t x) n
  rw [gauge_apply, gauge_apply, gauge_apply, add_mul, phase_add, mul_assoc]

private theorem gauge_full_turn : positionUnitary (2 * Real.pi) = 1 := by
  ext x n
  simp [gauge_apply, phase_periodic]

private theorem gauge_strong (x : Hilbert) : Continuous fun t : ℝ => positionUnitary t x := by
  let approx (s : Finset ℤ) := ∑ n ∈ s, lp.single 2 n (x n)
  have hx : Tendsto approx Filter.atTop (nhds x) :=
    lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  have hu : TendstoUniformly (fun s t => positionUnitary t (approx s)) (fun t => positionUnitary t x)
      Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hx ε hε] with s hs t
    simpa only [(positionUnitary t).isometry.dist_eq, dist_comm x] using hs
  apply hu.continuous
  apply Filter.Eventually.frequently
  apply Filter.Eventually.of_forall
  intro s
  have heq (t : ℝ) (n : ℤ) :
      positionUnitary t (lp.single 2 n (x n)) = (phase (t * n) * x n) • basis n := by
    ext k
    by_cases hk : k = n
    · subst k
      simp [gauge_apply, basis, lp.coeFn_smul]
    · simp [gauge_apply, basis, lp.coeFn_smul, hk]
  simp only [approx, map_sum, heq]
  apply continuous_finsetSum
  intro n _
  unfold phase
  fun_prop

private def coordValue (k : EuclideanSpace ℝ (Fin 1)) : ℝ := k.ofLp 0

private def coords : Coordinates 1 Hilbert where
  toFun k := positionUnitary (coordValue k.toAdd)
  map_one' := positionUnitary_zero
  map_mul' s t := gauge_add (coordValue s.toAdd) (coordValue t.toAdd)

private def axis (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => t)

private theorem cont_axis : Continuous axis :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

private theorem cont_coordValue : Continuous coordValue := PiLp.continuous_apply 2 _ 0

private abbrev op (e : Unitary Hilbert) : Operator := e.toLinearIsometry.toContinuousLinearMap
private abbrev conjugateOperator (t : ℝ) (A : Operator) : Operator := op (positionUnitary t) * A * op (positionUnitary (-t))

private theorem conj_shift (t : ℝ) : conjugateOperator t (sh 1) = phase t • sh 1 := by
  ext x n
  change positionUnitary t (sh 1 (positionUnitary (-t) x)) n = (phase t • sh 1 x) n
  rw [gauge_apply, sh_apply, gauge_apply, lp.coeFn_smul, Pi.smul_apply, sh_apply]
  change phase (t * n) * (phase (-t * (↑(n - 1) : ℝ)) * _) = phase t * _
  rw [← mul_assoc, ← phase_add]
  congr 2
  push_cast
  ring

private theorem conjugateOperator_mul (t : ℝ) (A B : Operator) :
    conjugateOperator t (A * B) = conjugateOperator t A * conjugateOperator t B := by
  have hv : op (positionUnitary (-t)) * op (positionUnitary t) = 1 := by
    change op (positionUnitary (-t) * positionUnitary t) = op 1
    rw [← gauge_add, neg_add_cancel, positionUnitary_zero]
  symm
  calc
    conjugateOperator t A * conjugateOperator t B =
        op (positionUnitary t) * A * (op (positionUnitary (-t)) * op (positionUnitary t)) * B * op (positionUnitary (-t)) := by
      simp only [mul_assoc]
    _ = conjugateOperator t (A * B) := by rw [hv, mul_one]; simp only [mul_assoc]

private theorem conj_at_zero (A : Operator) : conjugateOperator 0 A = A := by
  simp [conjugateOperator, positionUnitary_zero, show op 1 = 1 from rfl]

private theorem conj_at_full_turn (A : Operator) : conjugateOperator (2 * Real.pi) A = A := by
  have hinv : positionUnitary (-(2 * Real.pi)) = 1 := by
    have h := gauge_add (-(2 * Real.pi)) (2 * Real.pi)
    rw [neg_add_cancel, positionUnitary_zero, gauge_full_turn, mul_one] at h
    exact h.symm
  simp only [conjugateOperator, gauge_full_turn, hinv, show op 1 = 1 from rfl, one_mul, mul_one]

private theorem involution_close {A : Operator} (ha : A * A = 1)
    (h : ‖A - 1‖ < 1) : A = 1 := by
  let P : Operator := (1 / 2 : ℂ) • (1 - A)
  have hp : P * P = P := by
    dsimp [P]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    have heq : (1 - A) * (1 - A) = 2 • (1 - A) := by
      rw [sub_mul, mul_sub, mul_sub, ha]
      simp only [one_mul, mul_one, two_smul]
      abel
    rw [heq]
    change ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ((2 : ℕ) • (1 - A)) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  have hlt : ‖P‖ < 1 := by
    rw [show ‖P‖ = ‖(1 / 2 : ℂ)‖ * ‖1 - A‖ by exact norm_smul .., norm_sub_rev,
      norm_div, norm_one, Complex.norm_ofNat]
    nlinarith [norm_nonneg (A - 1)]
  have hle : ‖P‖ ≤ ‖P‖ * ‖P‖ := by
    calc
      ‖P‖ = ‖P * P‖ := congrArg norm hp.symm
      _ ≤ _ := norm_mul_le P P
  have hz : P = 0 := by
    apply norm_eq_zero.mp
    by_contra hne
    have hpos := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hne)
    nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).symm

private theorem no_uniform_square_root (u : Unitary Hilbert)
    (hcontinuous : Continuous (fun t : ℝ => conjugateOperator t (op u)))
    (hsquare : op u * op u = sh 1) : False := by
  let A := op u
  let Ainv := op u⁻¹
  change A * A = sh 1 at hsquare
  let T (t : ℝ) : Operator := phase (-t / 2) • conjugateOperator t A
  have hTc : Continuous T := by
    change Continuous (fun t : ℝ => phase (-t / 2) • conjugateOperator t A)
    have hc : Continuous (fun t : ℝ => phase (-t / 2)) := by unfold phase; fun_prop
    exact hc.smul hcontinuous
  have hT (t : ℝ) : T t * T t = sh 1 := by
    dsimp [T]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← conjugateOperator_mul, hsquare,
      conj_shift, smul_smul, ← phase_add, ← phase_add]
    rw [show -t / 2 + -t / 2 + t = 0 by ring, phase_zero, one_smul]
  have h0 : T 0 = A := by simp [T, phase_zero, conj_at_zero]
  have hfull : T (2 * Real.pi) = -A := by
    dsimp [T]
    rw [conj_at_full_turn, show -(2 * Real.pi) / 2 = -Real.pi by ring]
    simp [phase, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hinv : Ainv * A = 1 := by
    change op (u⁻¹ * u) = op 1
    rw [inv_mul_cancel]
  have hinv' : A * Ainv = 1 := by
    change op (u * u⁻¹) = op 1
    rw [mul_inv_cancel]
  have hcA : Commute A (sh 1) := by
    rw [← hsquare]
    exact (Commute.refl A).mul_right (Commute.refl A)
  have hcT (t : ℝ) : Commute (T t) (sh 1) := by
    rw [← hT t]
    exact (Commute.refl (T t)).mul_right (Commute.refl (T t))
  let D (t : ℝ) := Ainv * T t
  have hDc : Continuous D := continuous_const.mul hTc
  have hD (t : ℝ) : D t * D t = 1 := by
    have hcomm := shift_commutant_commutes (hcT t) hcA
    have hi : T t * Ainv = Ainv * T t := by
      calc
        T t * Ainv = Ainv * (A * T t) * Ainv := by rw [← mul_assoc, hinv, one_mul]
        _ = Ainv * (T t * A) * Ainv := by rw [hcomm.eq]
        _ = Ainv * T t := by simp only [mul_assoc, hinv', mul_one]
    calc
      D t * D t = Ainv * (T t * Ainv) * T t := by simp only [D, mul_assoc]
      _ = Ainv * Ainv * (T t * T t) := by simp only [hi, mul_assoc]
      _ = Ainv * (Ainv * A) * A := by rw [hT, ← hsquare]; simp only [mul_assoc]
      _ = 1 := by rw [hinv, mul_one, hinv]
  let S : Set ℝ := {t | D t = 1}
  have hsOpen : IsOpen S := by
    have heq : S = D ⁻¹' Metric.ball 1 1 := by
      ext t
      exact ⟨fun h => by change D t = 1 at h; simpa [h],
        fun h => involution_close (hD t) (by
          simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using h)⟩
    rw [heq]
    exact hDc.isOpen_preimage _ Metric.isOpen_ball
  have hsClosed : IsClosed S := isClosed_eq hDc continuous_const
  have hsNonempty : S.Nonempty := ⟨0, by change Ainv * T 0 = 1; rw [h0, hinv]⟩
  have hall := IsClopen.eq_univ ⟨hsClosed, hsOpen⟩ hsNonempty
  have hbad : D (2 * Real.pi) = 1 := by
    change 2 * Real.pi ∈ S
    simp [hall]
  rw [show D (2 * Real.pi) = -(1 : Operator) by
    change Ainv * T (2 * Real.pi) = _
    rw [hfull, mul_neg, hinv]] at hbad
  have h := congrArg (fun X : Operator => X (basis 0) 0) hbad
  change - basis 0 0 = basis 0 0 at h
  norm_num [basis] at h

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) := by
  intro h
  have hr : Realizable := h
  have hcoord (x : Hilbert) : Continuous fun k : EuclideanSpace ℝ (Fin 1) =>
      coords (Multiplicative.ofAdd k) x :=
    (gauge_strong x).comp cont_coordValue
  have huniform : IsUniform coords (shift 1) := by
    unfold IsUniform
    change Continuous fun k : EuclideanSpace ℝ (Fin 1) => conjugateOperator (coordValue k) (sh 1)
    simp_rw [conj_shift]
    have hc : Continuous (fun k => phase (coordValue k)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp cont_coordValue).mul
        continuous_const)
    exact hc.smul (continuous_const (y := sh 1))
  obtain ⟨v, hv, _, hu⟩ := hr 1 Hilbert coords hcoord (shift 1) huniform
  let u := v (Multiplicative.ofAdd (1 / 2 : ℝ))
  have hcont := (hu (1 / 2)).comp cont_axis
  change Continuous (fun t : ℝ => conjugateOperator t (op u)) at hcont
  have hunit : u * u = shift 1 := by
    dsimp [u]
    rw [← map_mul]
    exact (congrArg v (show Multiplicative.ofAdd (1 / 2 : ℝ) *
      Multiplicative.ofAdd (1 / 2 : ℝ) = Multiplicative.ofAdd 1 by
        change Multiplicative.ofAdd ((1 / 2 : ℝ) + 1 / 2) = _
        norm_num)).trans hv
  exact no_uniform_square_root u hcont (congrArg op hunit)
