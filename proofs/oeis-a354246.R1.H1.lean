import OMAReductions.R_oeis_a354246_R1

/-!
The derivatives at zero of the tangent, secant and exponential are integers.
Leibniz's formula gives their residues modulo two. The exponential contributes
only its constant term, and every even derivative of the secant is odd.
-/

open Filter Finset
open scoped Topology

private def Residue (x : ℝ) (r : ZMod 2) : Prop :=
  ∃ z : ℤ, (z : ℝ) = x ∧ (z : ZMod 2) = r

private theorem residue_nat (n : ℕ) : Residue (n : ℝ) (n : ZMod 2) :=
  ⟨(n : ℤ), by simp, by simp⟩

private theorem residue_add {x y : ℝ} {r s : ZMod 2}
    (hx : Residue x r) (hy : Residue y s) : Residue (x + y) (r + s) := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hy
  exact ⟨i + j, by simp [hi, hj], by simp [hi', hj']⟩

private theorem residue_mul {x y : ℝ} {r s : ZMod 2}
    (hx : Residue x r) (hy : Residue y s) : Residue (x * y) (r * s) := by
  obtain ⟨i, hi, hi'⟩ := hx
  obtain ⟨j, hj, hj'⟩ := hy
  exact ⟨i * j, by simp [hi, hj], by simp [hi', hj']⟩

private theorem residue_neg {x : ℝ} {r : ZMod 2} (hx : Residue x r) : Residue (-x) (-r) := by
  obtain ⟨i, hi, hi'⟩ := hx
  exact ⟨-i, by simp [hi], by simp [hi']⟩

private theorem residue_sum {α : Type*} (S : Finset α) {h : α → ℝ} {r : α → ZMod 2}
    (hs : ∀ x ∈ S, Residue (h x) (r x)) : Residue (∑ x ∈ S, h x) (∑ x ∈ S, r x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using residue_nat 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact residue_add (hs i (Finset.mem_insert_self i S)) (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))

private noncomputable abbrev jet (f : ℝ → ℝ) (n : ℕ) : ℝ := iteratedDeriv n f 0

private theorem product_jet {f g : ℝ → ℝ} {r s : ℕ → ZMod 2} (n : ℕ)
    (hf : ContDiffAt ℝ ⊤ f 0) (hg : ContDiffAt ℝ ⊤ g 0)
    (hr : ∀ i ≤ n, Residue (jet f i) (r i)) (hs : ∀ i ≤ n, Residue (jet g i) (s i)) :
    Residue (jet (fun x => f x * g x) n)
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod 2) * r i * s (n - i)) := by
  unfold jet
  rw [iteratedDeriv_fun_mul (hf.of_le le_top) (hg.of_le le_top)]
  apply residue_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact residue_mul (residue_mul (residue_nat (n.choose i)) (hr i (by omega))) (hs _ (by omega))

private theorem cos_ne_near_zero : ∀ᶠ x in 𝓝 (0 : ℝ), Real.cos x ≠ 0 :=
  Real.continuous_cos.continuousAt.eventually_ne (show Real.cos 0 ≠ 0 by simp)

private theorem tan_smooth : ContDiffAt ℝ ⊤ Real.tan 0 := by
  rw [show Real.tan = (fun x => Real.sin x / Real.cos x) by ext; rw [Real.tan_eq_sin_div_cos]]
  exact Real.analyticAt_sin.contDiffAt.div Real.analyticAt_cos.contDiffAt (by simp)

private theorem tan_derivative {x : ℝ} (hx : Real.cos x ≠ 0) :
    HasDerivAt Real.tan (1 + Real.tan x * Real.tan x) x := by
  convert Real.hasDerivAt_tan hx using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

private theorem tan_deriv_near_zero : deriv Real.tan =ᶠ[𝓝 (0 : ℝ)]
    (fun x => 1 + Real.tan x * Real.tan x) := by
  filter_upwards [cos_ne_near_zero] with x hx
  exact (tan_derivative hx).deriv

private def firstOnly (n : ℕ) : ZMod 2 := if n = 1 then 1 else 0

private theorem firstOnly_square (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod 2) * firstOnly i * firstOnly (n - i)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases he : i = 1
  · subst i
    by_cases he : n - 1 = 1
    · have hn : n = 2 := by omega
      subst n
      decide
    · simp [firstOnly, he]
  · simp [firstOnly, he]

private theorem tan_jet (n : ℕ) : Residue (jet Real.tan n) (firstOnly n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [jet, firstOnly] using residue_nat 0
    | succ n =>
      change Residue (iteratedDeriv (n + 1) Real.tan 0) (firstOnly (n + 1))
      rw [iteratedDeriv_succ', tan_deriv_near_zero.iteratedDeriv_eq n]
      by_cases hn : n = 0
      · subst n
        simpa [firstOnly] using residue_nat 1
      · rw [iteratedDeriv_const_add (by omega)]
        have h := product_jet (r := firstOnly) (s := firstOnly) n tan_smooth tan_smooth
          (fun i hi => ih i (by omega)) (fun i hi => ih i (by omega))
        rw [firstOnly_square] at h
        simpa [firstOnly, hn] using h

private noncomputable def sec (x : ℝ) : ℝ := (Real.cos x)⁻¹

private theorem sec_smooth : ContDiffAt ℝ ⊤ sec 0 := by
  exact Real.analyticAt_cos.contDiffAt.inv (by simp)

private theorem sec_deriv_near_zero : deriv sec =ᶠ[𝓝 (0 : ℝ)] (fun x => Real.tan x * sec x) := by
  filter_upwards [cos_ne_near_zero] with x hx
  have hd := ((Real.hasDerivAt_cos x).inv hx).deriv
  change deriv sec x = _ at hd
  rw [hd, sec, Real.tan_eq_sin_div_cos]
  field_simp

private def secResidue (n : ℕ) : ZMod 2 := (n + 1 : ℕ)

private theorem residue_square : ∀ r : ZMod 2, r * r = r := by decide

private theorem sec_convolution (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod 2) * firstOnly i * secResidue (n - i)) =
      secResidue (n + 1) := by
  by_cases hn : n = 0
  · subst n
    decide
  · rw [Finset.sum_eq_single 1]
    · have he : n - 1 + 1 = n := by omega
      simp only [Nat.choose_one_right, secResidue, he]
      change (n : ZMod 2) * 1 * (n : ZMod 2) = ((n + 1 + 1 : ℕ) : ZMod 2)
      rw [mul_one, residue_square]
      push_cast
      have htwo : (2 : ZMod 2) = 0 := by decide
      rw [add_assoc, one_add_one_eq_two, htwo, add_zero]
    · intro i hi hi1
      simp [firstOnly, hi1]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

private theorem sec_jet (n : ℕ) : Residue (jet sec n) (secResidue n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [jet, sec, secResidue] using residue_nat 1
    | succ n =>
      change Residue (iteratedDeriv (n + 1) sec 0) (secResidue (n + 1))
      rw [iteratedDeriv_succ', sec_deriv_near_zero.iteratedDeriv_eq n]
      have h := product_jet (r := firstOnly) (s := secResidue) n tan_smooth sec_smooth
        (fun i _ => tan_jet i) (fun i hi => ih i (by omega))
      rwa [sec_convolution] at h

private noncomputable def phase (x : ℝ) : ℝ := -(x * Real.tan x)

private noncomputable def phaseDerivative (x : ℝ) : ℝ := -(Real.tan x + x * (1 + Real.tan x * Real.tan x))

private theorem phase_smooth : ContDiffAt ℝ ⊤ phase 0 :=
  (contDiffAt_id.mul tan_smooth).neg

private theorem phase_derivative_smooth : ContDiffAt ℝ ⊤ phaseDerivative 0 :=
  (tan_smooth.add (contDiffAt_id.mul (contDiffAt_const.add (tan_smooth.mul tan_smooth)))).neg

private theorem phase_has_deriv {x : ℝ} (hx : Real.cos x ≠ 0) : HasDerivAt phase (phaseDerivative x) x := by
  unfold phaseDerivative
  have h := ((hasDerivAt_id x).mul (tan_derivative hx)).neg
  change HasDerivAt phase _ x at h
  simpa only [id_eq, one_mul, mul_one, add_comm] using h

private theorem id_jet (n : ℕ) : Residue (jet id n) (firstOnly n) := by
  change Residue (iteratedDeriv n (fun x : ℝ => x) 0) (firstOnly n)
  rw [iteratedDeriv_fun_id_zero]
  by_cases hn : n = 1
  · simpa [firstOnly, hn] using residue_nat 1
  · simpa [firstOnly, hn] using residue_nat 0

private theorem phase_jet (n : ℕ) : Residue (jet phase n) 0 := by
  have h := product_jet (r := firstOnly) (s := firstOnly) n contDiffAt_id tan_smooth
    (fun i _ => id_jet i) (fun i _ => tan_jet i)
  rw [firstOnly_square] at h
  change Residue (iteratedDeriv n (fun x => -(x * Real.tan x)) 0) 0
  rw [iteratedDeriv_fun_neg]
  simpa only [id_eq, neg_zero, jet] using residue_neg h

private theorem phase_derivative_jet (n : ℕ) : Residue (jet phaseDerivative n) 0 := by
  have he : deriv phase =ᶠ[𝓝 (0 : ℝ)] phaseDerivative := by
    filter_upwards [cos_ne_near_zero] with x hx
    exact (phase_has_deriv hx).deriv
  rw [jet, ← he.iteratedDeriv_eq n, ← iteratedDeriv_succ']
  exact phase_jet (n + 1)

private noncomputable def expPhase (x : ℝ) : ℝ := Real.exp (phase x)

private theorem exp_phase_smooth : ContDiffAt ℝ ⊤ expPhase 0 :=
  Real.contDiff_exp.contDiffAt.comp 0 phase_smooth

private theorem exp_phase_deriv_near_zero : deriv expPhase =ᶠ[𝓝 (0 : ℝ)]
    (fun x => expPhase x * phaseDerivative x) := by
  filter_upwards [cos_ne_near_zero] with x hx
  exact (phase_has_deriv hx).exp.deriv

private def zerothOnly (n : ℕ) : ZMod 2 := if n = 0 then 1 else 0

private theorem exp_phase_jet (n : ℕ) : Residue (jet expPhase n) (zerothOnly n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [jet, zerothOnly, expPhase, phase] using residue_nat 1
    | succ n =>
      change Residue (iteratedDeriv (n + 1) expPhase 0) (zerothOnly (n + 1))
      rw [iteratedDeriv_succ', exp_phase_deriv_near_zero.iteratedDeriv_eq n]
      have h := product_jet (r := zerothOnly) (s := fun _ => 0) n exp_phase_smooth
        phase_derivative_smooth (fun i hi => ih i (by omega)) (fun i _ => phase_derivative_jet i)
      simpa [zerothOnly] using h

private theorem final_convolution (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ZMod 2) * zerothOnly i * secResidue (n - i)) =
      secResidue n := by
  rw [Finset.sum_eq_single 0]
  · simp [zerothOnly]
  · intro i _ hi
    simp [zerothOnly, hi]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem even_jet_nonzero (n : ℕ) (hn : Even n) :
    jet (fun x => expPhase x * sec x) n ≠ 0 := by
  have h := product_jet (r := zerothOnly) (s := secResidue) n exp_phase_smooth sec_smooth
    (fun i _ => exp_phase_jet i) (fun i _ => sec_jet i)
  rw [final_convolution] at h
  obtain ⟨k, hk⟩ := hn
  have hcast : secResidue n = 1 := by
    rw [secResidue, hk, Nat.cast_add, Nat.cast_add]
    have he : ∀ x : ZMod 2, x + x = 0 := by decide
    rw [he]
    simp
  rw [hcast] at h
  obtain ⟨z, hz, hz'⟩ := h
  intro hzero
  have hz0 : z = 0 := by exact_mod_cast hz.trans hzero
  simp [hz0] at hz'

theorem OMA.solution : OMA.R_oeis_a354246_R1.H1 := by
  intro k
  unfold OMA.S_oeis_a354246.A OMA.S_oeis_a354246.f
  simp only [div_eq_mul_inv]
  exact even_jet_nonzero (2 * k - 2) ⟨k - 1, by omega⟩
