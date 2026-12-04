import OMAStatements.S_arxiv_2003_12732

namespace OMA.X_arxiv_2003_12732

open Filter Topology
open scoped ENNReal BigOperators

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2
abbrev Op := H →L[ℂ] H
abbrev Walk := H ≃ₗᵢ[ℂ] H

noncomputable def op (U : Walk) : Op :=
  U.toLinearIsometry.toContinuousLinearMap

lemma op_apply (U : Walk) (x : H) : op U x = U x := rfl

lemma op_mul (U V : Walk) : op (U * V) = op U * op V := by
  ext x : 1
  rfl

lemma op_one : op (1 : Walk) = 1 := rfl

lemma norm_rpow_two : 0 < (2 : ℝ≥0∞).toReal := by norm_num

lemma two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

noncomputable def rearrange (e : ℤ ≃ ℤ) (a : ℤ → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (x : H) : H :=
  ⟨fun i => a i * x (e i), by
    apply memℓp_gen
    simp only [norm_mul, ha, one_mul]
    exact e.summable_iff.mpr ((lp.memℓp x).summable norm_rpow_two)⟩

@[simp]
lemma rearrange_apply (e : ℤ ≃ ℤ) (a : ℤ → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (x : H) (i : ℤ) :
    rearrange e a ha x i = a i * x (e i) := rfl

lemma norm_rearrange (e : ℤ ≃ ℤ) (a : ℤ → ℂ) (ha : ∀ i, ‖a i‖ = 1) (x : H) :
    ‖rearrange e a ha x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow norm_rpow_two, lp.norm_eq_tsum_rpow norm_rpow_two]
  simp only [rearrange_apply, norm_mul, ha, one_mul]
  exact congrArg (fun s : ℝ => s ^ (1 / (2 : ℝ≥0∞).toReal))
    (e.tsum_eq (fun i : ℤ => ‖x i‖ ^ (2 : ℝ≥0∞).toReal))

noncomputable def rearrangement (e : ℤ ≃ ℤ) (a : ℤ → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    Walk where
  toFun := rearrange e a ha
  invFun := rearrange e.symm (fun i => (a (e.symm i))⁻¹) (by simp [norm_inv, ha])
  left_inv := by
    intro x
    ext i
    have hne : a (e.symm i) ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    simp [hne]
  right_inv := by
    intro x
    ext i
    have hne : a i ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
    simp [hne]
  map_add' := by
    intro x y
    ext i
    simp [mul_add]
  map_smul' := by
    intro c x
    ext i
    simp [mul_left_comm]
  norm_map' := norm_rearrange e a ha

@[simp]
lemma rearrangement_apply (e : ℤ ≃ ℤ) (a : ℤ → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (x : H) (i : ℤ) :
    rearrangement e a ha x i = a i * x (e i) := rfl

noncomputable def shift : Walk :=
  rearrangement (Equiv.addRight (-1 : ℤ)) (fun _ => 1) (by simp)

@[simp]
lemma shift_apply (x : H) (i : ℤ) : shift x i = x (i - 1) := by
  simp [shift, Equiv.addRight, sub_eq_add_neg]

noncomputable def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

@[simp]
lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, add_mul, Complex.exp_add]

lemma continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

@[simp]
lemma phase_int_mul_two_pi (i : ℤ) : phase ((i : ℝ) * (2 * Real.pi)) = 1 := by
  simpa [phase, mul_assoc] using Complex.exp_int_mul_two_pi_mul_I i

noncomputable def modulation (t : ℝ) : Walk :=
  rearrangement (Equiv.refl ℤ) (fun i => phase ((i : ℝ) * t)) (fun _ => norm_phase _)

@[simp]
lemma modulation_apply (t : ℝ) (x : H) (i : ℤ) :
    modulation t x i = phase ((i : ℝ) * t) * x i := rfl

lemma modulation_zero : modulation 0 = 1 := by
  ext x i
  change modulation 0 x i = x i
  simp

lemma modulation_add (s t : ℝ) : modulation (s + t) = modulation s * modulation t := by
  ext x i
  change modulation (s + t) x i = modulation s (modulation t x) i
  simp [mul_add, phase_add, mul_assoc]

lemma modulation_two_pi : modulation (2 * Real.pi) = 1 := by
  ext x i
  change modulation (2 * Real.pi) x i = x i
  simp

lemma modulation_single (t : ℝ) (i : ℤ) (z : ℂ) :
    modulation t (lp.single 2 i z) = lp.single 2 i (phase ((i : ℝ) * t) * z) := by
  classical
  ext j
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, h]

-- Finite-coordinate truncations converge uniformly in the modulation parameter.
lemma continuous_modulation_apply (x : H) : Continuous fun t : ℝ => modulation t x := by
  let approx (s : Finset ℤ) (t : ℝ) := modulation t (∑ i ∈ s, lp.single 2 i (x i))
  have hlim : TendstoUniformly approx (fun t => modulation t x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsum := (lp.hasSum_single two_ne_top x)
    rw [HasSum, Metric.tendsto_nhds] at hsum
    filter_upwards [hsum ε hε] with s hs t
    rw [dist_comm, (modulation t).isometry.dist_eq]
    exact hs
  apply hlim.continuous
  have hcont : ∀ s, Continuous (approx s) := fun s => by
    change Continuous fun t : ℝ => modulation t (∑ i ∈ s, lp.single 2 i (x i))
    simp only [map_sum, modulation_single]
    refine continuous_finsetSum _ fun i _ => ?_
    exact (lp.singleContinuousLinearMap ℂ _ 2 i).continuous.comp
      ((continuous_phase.comp (continuous_const.mul continuous_id)).mul continuous_const)
  exact (Filter.Eventually.of_forall hcont).frequently

noncomputable def basis (i : ℤ) : H := lp.single 2 i (1 : ℂ)

lemma shift_basis (j : ℤ) : shift (basis j) = basis (j + 1) := by
  classical
  ext i
  rw [shift_apply]
  have hi : i - 1 = j ↔ i = j + 1 := by omega
  simp [basis, lp.single_apply, Pi.single_apply, hi]

-- Commuting with the shift makes the matrix coefficients constant on each diagonal.
lemma commute_shift_coeff (T : Op) (hT : Commute T (op shift)) (j i : ℤ) :
    T (basis j) i = T (basis 0) (i - j) := by
  have step (j i : ℤ) : T (basis (j + 1)) i = T (basis j) (i - 1) := by
    have h := congrArg (fun X : Op => X (basis j) i) hT.eq
    change T (shift (basis j)) i = shift (T (basis j)) i at h
    simpa only [shift_basis, shift_apply] using h
  induction j using Int.induction_on generalizing i with
  | zero => simp
  | succ j ih =>
    rw [step, ih, show i - 1 - (j : ℤ) = i - ((j : ℤ) + 1) by omega]
  | pred j ih =>
    rw [show i - (-(j : ℤ) - 1) = (i + 1) - (-(j : ℤ)) by omega, ← ih]
    simpa only [sub_add_cancel, add_sub_cancel_right] using (step (-(j : ℤ) - 1) (i + 1)).symm

lemma single_eq_smul (j : ℤ) (z : ℂ) : lp.single 2 j z = z • basis j := by
  classical
  ext i
  by_cases h : i = j
  · subst i
    simp [basis]
  · simp [basis, lp.single_apply, h]

lemma op_apply_tsum (T : Op) (x : H) (i : ℤ) :
    T x i = ∑' j, x j * T (basis j) i := by
  let C : H →L[ℂ] ℂ := (lp.evalCLM ℂ _ 2 i).comp T
  have h := (lp.hasSum_single two_ne_top x).map C C.continuous
  refine h.tsum_eq.symm.trans (tsum_congr fun j => ?_)
  change T (lp.single 2 j (x j)) i = x j * T (basis j) i
  rw [single_eq_smul, map_smul]
  rfl

-- On the basis vector at zero, the product coefficients are a scalar convolution.
lemma commuting_of_commute_shift (A B : Op) (hA : Commute A (op shift))
    (hB : Commute B (op shift)) : Commute A B := by
  have hAB := commute_shift_coeff (A * B) (hA.mul_left hB)
  have hBA := commute_shift_coeff (B * A) (hB.mul_left hA)
  have h₀ (i : ℤ) : (A * B) (basis 0) i = (B * A) (basis 0) i := by
    change A (B (basis 0)) i = B (A (basis 0)) i
    rw [op_apply_tsum A (B (basis 0)), op_apply_tsum B (A (basis 0))]
    let e : ℤ ≃ ℤ :=
      { toFun := fun j => i - j
        invFun := fun j => i - j
        left_inv := by intro j; change i - (i - j) = j; omega
        right_inv := by intro j; change i - (i - j) = j; omega }
    calc
      (∑' j, B (basis 0) j * A (basis j) i) =
          ∑' j, B (basis 0) j * A (basis 0) (i - j) :=
        tsum_congr fun j => by rw [commute_shift_coeff A hA]
      _ = ∑' j, A (basis 0) (e j) * B (basis 0) (i - e j) := by
        congr with j
        change B (basis 0) j * A (basis 0) (i - j) =
          A (basis 0) (i - j) * B (basis 0) (i - (i - j))
        rw [show i - (i - j) = j by omega, mul_comm]
      _ = ∑' j, A (basis 0) j * B (basis 0) (i - j) :=
        e.tsum_eq (fun j => A (basis 0) j * B (basis 0) (i - j))
      _ = ∑' j, A (basis 0) j * B (basis j) i :=
        tsum_congr fun j => by rw [← commute_shift_coeff B hB j i]
  show A * B = B * A
  apply lp.ext_continuousLinearMap two_ne_top
  intro j
  apply DFunLike.ext
  intro z
  apply Subtype.ext
  funext i
  change (A * B) (lp.single 2 j z) i = (B * A) (lp.single 2 j z) i
  rw [single_eq_smul, map_smul, map_smul]
  change z * (A * B) (basis j) i = z * (B * A) (basis j) i
  rw [hAB, hBA, h₀]

lemma modulation_conj_shift (t : ℝ) :
    op (modulation t * shift * modulation (-t)) = phase t • op shift := by
  apply DFunLike.ext
  intro x
  apply Subtype.ext
  funext i
  change modulation t (shift (modulation (-t) x)) i = phase t * shift x i
  simp only [modulation_apply, shift_apply]
  rw [← mul_assoc, ← phase_add]
  congr 2
  push_cast
  ring

-- The identity is isolated in the space of involutions in operator norm.
lemma involution_path (P : ℝ → Op) (hc : Continuous P) (hP : ∀ t, P t * P t = 1)
    (hzero : P 0 = 1) (t : ℝ) : P t = 1 := by
  have hnear (s : ℝ) (h : ‖P s - 1‖ < 1) : P s = 1 := by
    by_contra hne
    have hpos : 0 < ‖P s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hfactor : (P s - 1) * (P s - 1) = (-2 : ℂ) • (P s - 1) := by
      rw [neg_smul, two_smul, sub_mul, mul_sub, hP s, mul_one, one_mul]
      abel
    have hbound := norm_mul_le (P s - 1) (P s - 1)
    rw [hfactor, norm_smul] at hbound
    norm_num at hbound
    nlinarith [mul_pos hpos (show 0 < 2 - ‖P s - 1‖ by linarith)]
  let E : Set ℝ := {s | P s = 1}
  have hE : E = {s | ‖P s - 1‖ < 1} := by
    ext s
    change P s = 1 ↔ ‖P s - 1‖ < 1
    exact ⟨fun hs => by simp [hs], hnear s⟩
  have hopen : IsOpen E := by
    rw [hE]
    exact isOpen_lt (hc.sub continuous_const).norm continuous_const
  have hclosed : IsClosed E := isClosed_eq hc continuous_const
  have hmem : (0 : ℝ) ∈ E := hzero
  have huniv : E = Set.univ :=
    (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hmem⟩)
  exact show t ∈ E by rw [huniv]; exact Set.mem_univ _

lemma no_uniform_square_root (V : Walk) (hV : V * V = shift)
    (hc : Continuous fun t : ℝ => op (modulation t * V * modulation (-t))) : False := by
  let T := op V
  let I := op (V⁻¹)
  have hTI : T * I = 1 := by
    dsimp [T, I]
    rw [← op_mul, mul_inv_cancel, op_one]
  have hIT : I * T = 1 := by
    dsimp [T, I]
    rw [← op_mul, inv_mul_cancel, op_one]
  have hT2 : T * T = op shift := by
    rw [← op_mul, hV]
  -- Compensate for the phase acquired by the shift under conjugation.
  let D (t : ℝ) := phase (-(t / 2)) • op (modulation t * V * modulation (-t))
  have hD2 (t : ℝ) : D t * D t = op shift := by
    have hcancel : modulation (-t) * modulation t = 1 := by
      rw [← modulation_add, neg_add_cancel, modulation_zero]
    have hcomp :
        (modulation t * V * modulation (-t)) * (modulation t * V * modulation (-t)) =
          modulation t * (V * V) * modulation (-t) := by
      calc
        _ = modulation t * V * (modulation (-t) * modulation t) * V *
            modulation (-t) := by simp only [mul_assoc]
        _ = _ := by rw [hcancel, mul_one, mul_assoc (modulation t) V V]
    dsimp [D]
    rw [smul_mul_assoc, mul_smul_comm, ← op_mul, hcomp, hV, modulation_conj_shift]
    rw [smul_smul, smul_smul, ← phase_add, ← phase_add]
    rw [show -(t / 2) + -(t / 2) + t = 0 by ring, phase_zero, one_smul]
  let W (t : ℝ) := D t * I
  have hW2 (t : ℝ) : W t * W t = 1 := by
    have hcommS (X : Op) (hX : X * X = op shift) : Commute X (op shift) := by
      rw [← hX]
      exact (mul_assoc X X X).symm
    have hDT := commuting_of_commute_shift (D t) T (hcommS _ (hD2 t)) (hcommS _ hT2)
    have hID : I * D t = D t * I := by
      calc
        _ = I * D t * (T * I) := by rw [hTI, mul_one]
        _ = I * (D t * T) * I := by simp only [mul_assoc]
        _ = I * (T * D t) * I := by rw [hDT.eq]
        _ = _ := by rw [← mul_assoc I T, hIT, one_mul]
    calc
      W t * W t = D t * (I * D t) * I := by simp only [W, mul_assoc]
      _ = (D t * D t) * I * I := by rw [hID]; simp only [mul_assoc]
      _ = T * (T * I) * I := by rw [hD2, ← hT2]; simp only [mul_assoc]
      _ = 1 := by rw [hTI, mul_one, hTI]
  have hcW : Continuous W :=
    ((continuous_phase.comp (continuous_neg.comp (continuous_id.div_const 2))).smul hc).mul
      continuous_const
  have hW0 : W 0 = 1 := by simpa [W, D, modulation_zero] using hTI
  have hWπ := involution_path W hcW hW2 hW0 (2 * Real.pi)
  have hVconj : modulation (2 * Real.pi) * V * modulation (-(2 * Real.pi)) = V := by
    have hmod : modulation (-(2 * Real.pi)) = 1 := by
      simpa [modulation_two_pi, modulation_zero] using
        (modulation_add (-(2 * Real.pi)) (2 * Real.pi)).symm
    simp [modulation_two_pi, hmod]
  have hphase : phase (-(2 * Real.pi / 2)) = -1 := by
    rw [show -(2 * Real.pi / 2) = -Real.pi by ring]
    simp [phase, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hneg : -(1 : Op) = 1 := by
    simpa only [W, D, hVconj, hphase, neg_smul, one_smul, neg_mul, hTI, T] using hWπ
  have h := congrArg (fun f : Op => f (basis 0) 0) hneg
  change -(basis 0 0) = basis 0 0 at h
  norm_num [basis] at h

end OMA.X_arxiv_2003_12732

namespace OMA.X_arxiv_2003_12732

open OMA.S_arxiv_2003_12732

abbrev Position := EuclideanSpace ℝ (Fin 1)

noncomputable def coordinates : Coordinates 1 H where
  toFun k := modulation (k.toAdd 0)
  map_one' := modulation_zero
  map_mul' k l := modulation_add (k.toAdd 0) (l.toAdd 0)

lemma continuous_coordinates_apply (x : H) :
    Continuous fun k : Position => coordinates (Multiplicative.ofAdd k) x :=
  (continuous_modulation_apply x).comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)

lemma shift_uniform : IsUniform coordinates shift := by
  change Continuous fun k : Position => op (modulation (k 0) * shift * modulation (-(k 0)))
  simp only [modulation_conj_shift]
  exact (continuous_phase.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)).smul continuous_const

noncomputable def positionAt (t : ℝ) : Position := WithLp.toLp 2 (fun _ : Fin 1 => t)

lemma continuous_positionAt : Continuous positionAt := by
  show Continuous (WithLp.toLp 2 ∘ fun t : ℝ => fun _ : Fin 1 => t)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)

end OMA.X_arxiv_2003_12732

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2003_12732.main) := by
  open OMA.X_arxiv_2003_12732 in
  intro h
  change OMA.S_arxiv_2003_12732.Realizable at h
  obtain ⟨v, hv, _, huni⟩ := h 1 H coordinates continuous_coordinates_apply shift shift_uniform
  let V := v (Multiplicative.ofAdd (1 / 2 : ℝ))
  have hV : V * V = shift := by
    dsimp [V]
    rw [← map_mul]
    change v (Multiplicative.ofAdd (1 / 2 + 1 / 2 : ℝ)) = shift
    rwa [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  apply no_uniform_square_root V hV
  have hh := (huni (1 / 2 : ℝ)).comp continuous_positionAt
  change Continuous (fun t : ℝ => op (modulation t * V * modulation (-t))) at hh
  exact hh
