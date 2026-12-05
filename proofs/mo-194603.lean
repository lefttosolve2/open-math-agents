import OMAStatements.S_mo_194603

namespace OMA.S_mo_194603.WhitneyAlgebra

open MvPolynomial

noncomputable section

theorem original_irreducible : Irreducible original := by
  let e : Ambient ≃ₐ[ℂ] Polynomial Contact :=
    (renameEquiv ℂ (Equiv.swap (0 : Fin 3) 2)).trans (MvPolynomial.finSuccEquiv ℂ 2)
  have h₀ : ¬a ∣ b ^ 2 * a + b ^ 4 := by
    intro hd
    have h := map_dvd (eval ![(0 : ℂ), 1]) hd
    simp [a, b] at h
  have hprime : Prime a := MvPolynomial.X_prime (i := (0 : Fin 2))
  have hrel : IsRelPrime a (b ^ 2 * a + b ^ 4) := hprime.irreducible.isRelPrime_iff_not_dvd.mpr h₀
  have hm : Irreducible (Polynomial.C (a ^ 3) * Polynomial.X + Polynomial.C (b ^ 2 * a + b ^ 4)) :=
    Polynomial.irreducible_C_mul_X_add_C (pow_ne_zero 3 hprime.ne_zero) hrel.pow_left
  have he : e original = Polynomial.C (a ^ 3) * Polynomial.X + Polynomial.C (b ^ 2 * a + b ^ 4) := by
    simp [e, original, x, z, t, a, b, Equiv.swap_apply_def, MvPolynomial.finSuccEquiv_apply]
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl]
    simp only [Fin.cases_succ]
    ring
  exact (MulEquiv.irreducible_iff e).mp (he.symm ▸ hm)

private theorem deriv_numerals (i : Fin 3) :
    pderiv i (2 : Ambient) = 0 ∧ pderiv i (3 : Ambient) = 0 ∧
    pderiv i (4 : Ambient) = 0 ∧ pderiv i (5 : Ambient) = 0 ∧
    pderiv i (6 : Ambient) = 0 ∧ pderiv i (18 : Ambient) = 0 ∧
    pderiv i (108 : Ambient) = 0 ∧ pderiv i (216 : Ambient) = 0 :=
  ⟨(pderiv i).map_natCast 2, (pderiv i).map_natCast 3, (pderiv i).map_natCast 4,
    (pderiv i).map_natCast 5, (pderiv i).map_natCast 6, (pderiv i).map_natCast 18,
    (pderiv i).map_natCast 108, (pderiv i).map_natCast 216⟩

theorem coordinate_change : toNewCoordinates original = shifted := by
  simp [toNewCoordinates, original, shifted, x, z, t, map_ofNat]
  ring

theorem contact_from_derivative : pderiv 0 (pderiv 0 original) = 2 * (z + 6 * x ^ 2) := by
  simp [original, x, z, t, nsmul_eq_mul, smul_eq_mul, deriv_numerals]
  ring

theorem to_from : toNewCoordinates.comp fromNewCoordinates = AlgHom.id ℂ Ambient := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [toNewCoordinates, fromNewCoordinates, x, z, t, map_ofNat]

theorem from_to : fromNewCoordinates.comp toNewCoordinates = AlgHom.id ℂ Ambient := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [toNewCoordinates, fromNewCoordinates, x, z, t, map_ofNat]

theorem factor_axis (s : ℂ) : eval ![0, s] openFactor = 1 := by
  simp [openFactor, a, b]

theorem zeroth_jet :
    onContact shifted = a ^ 3 * (-5 * a - 216 * b * a ^ 3) := by
  simp [onContact, shifted, x, z, t, map_ofNat]
  ring

def firstQuotient : Fin 3 → Contact :=
  ![-20 * a - 1296 * b * a ^ 3, openFactor, -216 * a ^ 4]

theorem first_jet (i : Fin 3) :
    onContact (pderiv i shifted) = a ^ 2 * firstQuotient i := by
  fin_cases i <;>
    simp [onContact, shifted, x, z, t, firstQuotient, openFactor,
      map_ofNat, nsmul_eq_mul, smul_eq_mul, deriv_numerals] <;> ring

def secondQuotient : Fin 3 → Fin 3 → Contact :=
  ![![-60 * a - 6480 * b * a ^ 3, 2 + 432 * b * a ^ 2, -1296 * a ^ 4],
    ![2 + 432 * b * a ^ 2, -36 * b * a, 108 * a ^ 3],
    ![-1296 * a ^ 4, 108 * a ^ 3, 0]]

theorem second_jet (i j : Fin 3) :
    onContact (pderiv i (pderiv j shifted)) = a * secondQuotient i j := by
  fin_cases i <;> fin_cases j <;>
    simp [onContact, shifted, x, z, t, secondQuotient,
      map_ofNat, nsmul_eq_mul, smul_eq_mul, deriv_numerals] <;> ring

def principal (k : ℕ) : Ideal Neighbourhood := Ideal.span {localX ^ k}

theorem principal_le {j k : ℕ} (h : j ≤ k) : principal k ≤ principal j := by
  apply Ideal.span_singleton_le_span_singleton.mpr
  exact pow_dvd_pow _ h

theorem zeroth_le : derivatives₀ ≤ principal 3 := by
  apply Ideal.span_le.mpr
  intro y hy
  obtain rfl : y = r shifted := hy
  apply Ideal.mem_span_singleton.mpr
  unfold r
  rw [zeroth_jet, map_mul, map_pow]
  exact dvd_mul_right _ _

theorem first_le : derivatives₁ ≤ principal 2 := by
  apply sup_le (zeroth_le.trans (principal_le (by decide)))
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply Ideal.mem_span_singleton.mpr
  change localX ^ 2 ∣ loc (onContact (pderiv i shifted))
  rw [first_jet, map_mul, map_pow]
  exact dvd_mul_right _ _

theorem second_le : derivatives₂ ≤ principal 1 := by
  apply sup_le (first_le.trans (principal_le (by decide)))
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨i, j⟩, rfl⟩
  apply Ideal.mem_span_singleton.mpr
  change localX ^ 1 ∣ loc (onContact (pderiv i (pderiv j shifted)))
  rw [second_jet, map_mul, pow_one]
  exact dvd_mul_right _ _

theorem principal_pow (k n : ℕ) : principal k ^ n = principal (k * n) := by
  unfold principal
  rw [Ideal.span_singleton_pow, pow_mul]

theorem coefficient_eq : coefficientIdeal = principal 6 := by
  apply le_antisymm
  · unfold coefficientIdeal
    apply sup_le (sup_le _ _) _
    · simpa only [principal_pow] using pow_le_pow_left' zeroth_le 2
    · simpa only [principal_pow] using pow_le_pow_left' first_le 3
    · simpa only [principal_pow] using pow_le_pow_left' second_le 6
  · apply Ideal.span_le.mpr
    intro y hy
    obtain rfl : y = localX ^ 6 := hy
    have hw : r (pderiv 1 shifted) ∈ derivatives₁ :=
      (le_sup_right : _ ≤ derivatives₁) (Ideal.subset_span ⟨1, rfl⟩)
    have hw' := Ideal.pow_mem_pow hw 3
    have heq : r (pderiv 1 shifted) = localX ^ 2 * loc openFactor := by
      unfold r
      rw [first_jet, map_mul, map_pow]
      rfl
    rw [heq, mul_pow, ← pow_mul] at hw'
    have hu : loc openFactor * IsLocalization.Away.invSelf (S := Neighbourhood) openFactor = 1 :=
      IsLocalization.Away.mul_invSelf openFactor
    have hmul := (derivatives₁ ^ 3).mul_mem_left
      ((IsLocalization.Away.invSelf (S := Neighbourhood) openFactor) ^ 3) hw'
    have hm : derivatives₁ ^ 3 ≤ coefficientIdeal := le_sup_right.trans le_sup_left
    apply hm
    convert hmul using 1
    calc
      localX ^ 6 = localX ^ 6 * (1 : Neighbourhood) ^ 3 := by simp
      _ = localX ^ 6 * (loc openFactor * IsLocalization.Away.invSelf openFactor) ^ 3 := by rw [hu]
      _ = IsLocalization.Away.invSelf openFactor ^ 3 * (localX ^ (2 * 3) * loc openFactor ^ 3) := by
        rw [mul_pow]
        ring

theorem axis_order (s : ℂ) : orderAt ![0, 0, s] original 3 := by
  constructor
  · intro l hl
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
    · simp [jet, original, x, z, t]
    · fin_cases i <;>
        simp [jet, original, x, z, t, smul_eq_mul, nsmul_eq_mul]
    · fin_cases i <;> fin_cases j <;>
        simp [jet, original, x, z, t, smul_eq_mul, nsmul_eq_mul, deriv_numerals]
    · simp at hl
      omega
  · refine ⟨[1, 0, 0], rfl, ?_⟩
    change eval ![0, 0, s] (pderiv 1 (pderiv 0 (pderiv 0 original))) ≠ 0
    rw [contact_from_derivative]
    norm_num [x, z, smul_eq_mul, nsmul_eq_mul, deriv_numerals]

theorem original_eval (u v s : ℂ) :
    eval ![u, v, s] original = u ^ 2 * v + s * v ^ 3 + u ^ 4 := by
  simp [original, x, z, t]

theorem off_axis_order (u v s : ℂ) (hv : v ≠ 0)
    (hf : eval ![u, v, s] original = 0) : orderAt ![u, v, s] original 1 := by
  constructor
  · intro l hl
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he, jet] using hf
  · refine ⟨[2], rfl, ?_⟩
    simpa [jet, original, x, z, t, smul_eq_mul, nsmul_eq_mul, deriv_numerals] using hv

theorem orderAt_unique {ι : Type} {u : ι → ℂ} {f : MvPolynomial ι ℂ} {i j : ℕ}
    (hi : orderAt u f i) (hj : orderAt u f j) : i = j := by
  obtain ⟨li, hli, hvi⟩ := hi.2
  obtain ⟨lj, hlj, hvj⟩ := hj.2
  exact Nat.le_antisymm (Nat.le_of_not_gt fun h => hvj (hi.1 lj (hlj ▸ h)))
    (Nat.le_of_not_gt fun h => hvi (hj.1 li (hli ▸ h)))

theorem jet_power_of_coordinate (l : List (Fin 2)) (k : ℕ) :
    ∃ c : ℂ, jet l (a ^ k) = C c * a ^ (k - l.length) := by
  induction l with
  | nil => exact ⟨1, by simp [jet]⟩
  | cons i rest ih =>
    obtain ⟨c, hc⟩ := ih
    change ∃ d : ℂ, pderiv i (jet rest (a ^ k)) = C d * a ^ (k - (rest.length + 1))
    rw [hc, pderiv_C_mul, pderiv_pow]
    by_cases hi : i = 0
    · subst i
      refine ⟨c * (↑(k - rest.length) : ℂ), ?_⟩
      rw [show k - (rest.length + 1) = k - rest.length - 1 by omega]
      simp [a, map_mul, map_natCast, mul_assoc]
    · exact ⟨0, by simp [a, pderiv_X_of_ne (Ne.symm hi)]⟩

theorem terminal_jet (l : List (Fin 2)) (hl : l.length < 6) :
    terminalRestriction (jet l (a ^ 6)) = 0 := by
  obtain ⟨c, hc⟩ := jet_power_of_coordinate l 6
  have hpow : 6 - l.length ≠ 0 := by omega
  rw [hc]
  simp [terminalRestriction, a, zero_pow hpow]

theorem terminal_eq : terminalIdeal = ⊥ := by
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  simp [terminal_jet l hl]

private theorem replicate_jet_power (n : ℕ) :
    ∀ k : ℕ, jet (List.replicate n (0 : Fin 2)) (a ^ k) =
      C ((k.descFactorial n : ℕ) : ℂ) * a ^ (k - n) := by
  induction n with
  | zero => intro k; simp [jet]
  | succ n ih =>
    intro k
    rw [List.replicate_succ, jet, ih, pderiv_C_mul, pderiv_pow,
      show k - (n + 1) = k - n - 1 by omega]
    simp [a, Nat.descFactorial_succ, Nat.cast_mul, map_mul, map_natCast, mul_assoc, mul_left_comm]

theorem terminal_contact_from_derivative :
    jet (List.replicate 5 (0 : Fin 2)) (a ^ 6) = 720 * a := by
  rw [replicate_jet_power]
  norm_num [Nat.descFactorial, map_ofNat]

theorem contact_order (s : ℂ) : orderAt ![0, s] (a ^ 6) 6 := by
  constructor
  · intro l hl
    obtain ⟨c, hc⟩ := jet_power_of_coordinate l 6
    have hpow : 6 - l.length ≠ 0 := by omega
    rw [hc]
    simp [a, zero_pow hpow]
  · refine ⟨List.replicate 6 0, by simp, ?_⟩
    rw [replicate_jet_power]
    norm_num [Nat.descFactorial]

theorem factor_outside (s : ℂ) : openFactor ∈ (axisMaximal s).primeCompl := by
  change openFactor ∉ axisMaximal s
  simp [axisMaximal, factor_axis]

theorem restrictionToGerm_loc (s : ℂ) (q : Contact) :
    restrictionToGerm s (loc q) = algebraMap Contact (Germ s) q := by
  exact IsLocalization.Away.lift_eq openFactor _ q

theorem germ_coefficient_eq (s : ℂ) :
    Ideal.map (restrictionToGerm s) coefficientIdeal =
      Ideal.span {algebraMap Contact (Germ s) (a ^ 6)} := by
  rw [coefficient_eq, principal, Ideal.map_span, Set.image_singleton, map_pow]
  rw [localX, restrictionToGerm_loc, map_pow]

end

end OMA.S_mo_194603.WhitneyAlgebra

namespace OMA.S_mo_194603.WhitneyGeometry

noncomputable section

open Filter
open scoped Topology

def upperPoint (s : ℂ) : Point := (0, s, 0)

def lowerPoint (s : ℂ) : Point := (0, 0, s)

def secant : Point := (0, 1, -1)

def dt : Point →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))

def dx : Point →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)

def dz : Point →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))

theorem upper_equation (s : ℂ) : equation (upperPoint s) = 0 := by
  simp [equation, upperPoint]

theorem lower_equation (s : ℂ) : equation (lowerPoint s) = 0 := by
  simp [equation, lowerPoint]

theorem equation_deriv_upper (s : ℂ) :
    HasFDerivAt equation (s ^ 3 • dt) (upperPoint s) := by
  have hx := dx.hasFDerivAt (x := upperPoint s)
  have hz := dz.hasFDerivAt (x := upperPoint s)
  have ht := dt.hasFDerivAt (x := upperPoint s)
  have h := (((hx.pow 2).mul hz).add (ht.mul (hz.pow 3))).add (hx.pow 4)
  convert h using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro p
  simp [dx, dz, dt, upperPoint]

theorem curveTangent_upper_subset (s : ℂ) (hs : s ≠ 0) :
    curveTangent (upperPoint s) ⊆ {v | v.2.2 = 0} := by
  rintro v ⟨g, hg0, hg, he⟩
  have hf := equation_deriv_upper s
  rw [← hg0] at hf
  have hc := hf.comp_hasDerivAt 0 hg
  have hc0 : HasDerivAt (fun _ : ℂ => (0 : ℂ)) ((s ^ 3 • dt) v) 0 :=
    hc.congr_of_eventuallyEq (he.mono fun w hw => hw.symm)
  have h := hc0.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  change s ^ 3 * v.2.2 = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 3 hs)

def tangentCurve (s : ℂ) (v : Point) (w : ℂ) : Point :=
  let a := w * v.1
  let b := s + w * v.2.1
  (a, b, -(a ^ 2 * b + a ^ 4) / b ^ 3)

theorem tangentCurve_deriv (s : ℂ) (hs : s ≠ 0) (v : Point) (hv : v.2.2 = 0) :
    HasDerivAt (tangentCurve s v) v 0 := by
  have hx : HasDerivAt (fun w : ℂ => w * v.1) v.1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const v.1
  have hz : HasDerivAt (fun w : ℂ => s + w * v.2.1) v.2.1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).mul_const v.2.1 |>.const_add s
  have hs' : (s + (0 : ℂ) * v.2.1) ^ 3 ≠ 0 := by simpa using pow_ne_zero 3 hs
  have ht := (((hx.pow 2).mul hz).add (hx.pow 4)).neg.div (hz.pow 3) hs'
  have hh : HasDerivAt (fun w : ℂ =>
      -((w * v.1) ^ 2 * (s + w * v.2.1) + (w * v.1) ^ 4) / (s + w * v.2.1) ^ 3) 0 0 := by
    convert ht using 1 <;> try rfl
    norm_num [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
  have hp : (v.1, v.2.1, (0 : ℂ)) = v := by ext <;> simp [hv]
  have hd : HasDerivAt (tangentCurve s v) (v.1, v.2.1, (0 : ℂ)) 0 :=
    hx.prodMk (hz.prodMk hh)
  exact hp ▸ hd

theorem curveTangent_upper (s : ℂ) (hs : s ≠ 0) :
    curveTangent (upperPoint s) = {v | v.2.2 = 0} := by
  apply Set.Subset.antisymm (curveTangent_upper_subset s hs)
  intro v hv
  have hv' : v.2.2 = 0 := hv
  refine ⟨tangentCurve s v, by simp [tangentCurve, upperPoint],
    tangentCurve_deriv s hs v hv', ?_⟩
  have hz : ContinuousAt (fun w : ℂ => s + w * v.2.1) 0 := by fun_prop
  have hne : ∀ᶠ w in 𝓝 (0 : ℂ), s + w * v.2.1 ≠ 0 :=
    hz.eventually_ne (by simpa using hs)
  filter_upwards [hne] with w hw
  dsimp [equation, tangentCurve]
  field_simp [hw]
  ring

def step (n : ℕ) : ℂ := 1 / ((n : ℂ) + 1)

theorem step_nonzero (n : ℕ) : step n ≠ 0 := by
  unfold step
  exact div_ne_zero one_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)

theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem upper_limit : Tendsto (fun n => upperPoint (step n)) atTop (𝓝 0) := by
  have hc : Continuous upperPoint := by unfold upperPoint; fun_prop
  exact (hc.continuousAt (x := (0 : ℂ))).tendsto.comp step_limit

theorem lower_limit : Tendsto (fun n => lowerPoint (step n)) atTop (𝓝 0) := by
  have hc : Continuous lowerPoint := by unfold lowerPoint; fun_prop
  exact (hc.continuousAt (x := (0 : ℂ))).tendsto.comp step_limit

theorem upper_is_regular (s : ℂ) (hs : s ≠ 0) : fderiv ℂ equation (upperPoint s) ≠ 0 := by
  intro h
  rw [(equation_deriv_upper s).fderiv] at h
  have hc := congrArg (fun A : Point →L[ℂ] ℂ => A (0, 0, 1)) h
  have hzero : s ^ 3 = 0 := by simpa [dt] using hc
  exact (pow_ne_zero 3 hs) hzero

/-- Necessary case of complex Whitney (b): the tangent plane and secant line are
constant along the two sequences, hence equal to their Grassmannian limits. -/
def WhitneyBConstant (high low : Set Point) : Prop :=
  ∀ (p q : ℕ → Point) (L : Set Point) (v : Point),
    (∀ n, p n ∈ high) → (∀ n, q n ∈ low) →
    Tendsto p atTop (𝓝 0) → Tendsto q atTop (𝓝 0) →
    (∀ n, curveTangent (p n) = L) → v ≠ 0 →
    (∀ n, ∃ a : ℂ, a ≠ 0 ∧ p n - q n = a • v) → v ∈ L

theorem fails_constant_whitneyB :
    ¬ WhitneyBConstant {p | equation p = 0 ∧ fderiv ℂ equation p ≠ 0} axis := by
  intro h
  have bad := h (fun n => upperPoint (step n)) (fun n => lowerPoint (step n))
    {v | v.2.2 = 0} secant
    (fun n => ⟨upper_equation _, upper_is_regular _ (step_nonzero n)⟩)
    (fun n => by simp [axis, lowerPoint]) upper_limit lower_limit
    (fun n => curveTangent_upper _ (step_nonzero n))
    (by intro he; have h1 := congrArg (fun x : Point => x.2.1) he; norm_num [secant] at h1)
    (fun n => ⟨step n, step_nonzero n, by ext <;> simp [upperPoint, lowerPoint, secant]⟩)
  norm_num [secant] at bad

theorem upper_ne_lower (s : ℂ) (hs : s ≠ 0) : upperPoint s ≠ lowerPoint s := by
  intro he
  exact hs (congrArg (fun p : Point => p.2.1) he)

theorem tangent_gap (s : ℂ) (hs : s ≠ 0) :
    Metric.infDist (upperPoint s - lowerPoint s) (curveTangent (upperPoint s)) = ‖s‖ := by
  rw [curveTangent_upper s hs]
  have hne : ({v : Point | v.2.2 = 0} : Set Point).Nonempty := ⟨(0 : Point), rfl⟩
  refine le_antisymm ?_ ?_
  · calc
      _ ≤ dist (upperPoint s - lowerPoint s) (upperPoint s) :=
        Metric.infDist_le_dist_of_mem (show upperPoint s ∈ {v : Point | v.2.2 = 0} from rfl)
      _ = _ := by
        simp [upperPoint, lowerPoint, dist_eq_norm]
  · apply (Metric.le_infDist hne).mpr
    intro v hv
    have hvₜ : v.2.2 = 0 := hv
    calc
      ‖s‖ = dist (upperPoint s - lowerPoint s).2.2 v.2.2 := by
        simp [upperPoint, lowerPoint, hvₜ, dist_eq_norm]
      _ ≤ dist (upperPoint s - lowerPoint s) v := by
        rw [Prod.dist_eq, Prod.dist_eq]
        exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem chord_norm (s : ℂ) : ‖upperPoint s - lowerPoint s‖ = ‖s‖ := by
  simp [upperPoint, lowerPoint, Prod.norm_def]

theorem fails_whitneyB :
    ¬ WhitneyBAt {p | equation p = 0 ∧ fderiv ℂ equation p ≠ 0} axis 0 := by
  intro h
  have ht := h (fun n => upperPoint (step n)) (fun n => lowerPoint (step n))
    (fun n => ⟨upper_equation _, upper_is_regular _ (step_nonzero n)⟩)
    (fun n => by simp [axis, lowerPoint])
    (fun n => upper_ne_lower _ (step_nonzero n)) upper_limit lower_limit
  have hconst : (fun n => Metric.infDist (upperPoint (step n) - lowerPoint (step n))
      (curveTangent (upperPoint (step n))) / ‖upperPoint (step n) - lowerPoint (step n)‖) =
      fun _ => (1 : ℝ) := by
    funext n
    rw [tangent_gap _ (step_nonzero n), chord_norm,
      div_self (norm_ne_zero_iff.mpr (step_nonzero n))]
  rw [hconst] at ht
  have hlim : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht
  exact one_ne_zero hlim

end

end OMA.S_mo_194603.WhitneyGeometry

namespace OMA.S_mo_194603.WhitneyCounterexample

open Filter
open scoped Topology
open WhitneyGeometry WhitneyAlgebra

noncomputable section

theorem equation_is_polynomial (p : Point) :
    MvPolynomial.eval (coordinates p) original = equation p :=
  original_eval p.1 p.2.1 p.2.2

theorem order_three_is_axis : hypersurfaceOrder 3 = axis := by
  ext p
  constructor
  · rintro ⟨hp, ho⟩
    have hz : p.2.1 = 0 := by
      by_contra hz
      have h₁ := off_axis_order p.1 p.2.1 p.2.2 hz ((equation_is_polynomial p).trans hp)
      have h := orderAt_unique ho h₁
      omega
    have hx : p.1 = 0 := by
      simpa [equation, hz] using hp
    exact ⟨hx, hz⟩
  · rintro ⟨hx, hz⟩
    refine ⟨by simp [equation, hx, hz], ?_⟩
    simpa [coordinates, hx, hz] using axis_order p.2.2

theorem order_one_is_complement :
    hypersurfaceOrder 1 = {p | equation p = 0 ∧ p ∉ axis} := by
  ext p
  constructor
  · rintro ⟨hp, ho⟩
    refine ⟨hp, fun ha => ?_⟩
    rw [← order_three_is_axis] at ha
    have h := orderAt_unique ho ha.2
    omega
  · rintro ⟨hp, ha⟩
    refine ⟨hp, ?_⟩
    have hz : p.2.1 ≠ 0 := by
      intro hz
      have hx : p.1 = 0 := by simpa [equation, hz] using hp
      exact ha ⟨hx, hz⟩
    exact off_axis_order p.1 p.2.1 p.2.2 hz ((equation_is_polynomial p).trans hp)

theorem new_chart_equation (p : Point) :
    MvPolynomial.eval ![p.1, p.2.1 + 6 * p.1 ^ 2, p.2.2] shifted = equation p := by
  simp [shifted, equation, x, z, t]
  ring

theorem actual_restriction (q : Ambient) (u s : ℂ) :
    MvPolynomial.eval ![u, s] (onContact q) = MvPolynomial.eval ![u, 0, s] q := by
  have hm : (MvPolynomial.eval ![u, s]).comp onContact.toRingHom =
      MvPolynomial.eval ![u, 0, s] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [onContact]
    · intro i
      fin_cases i <;> simp [onContact, a, b]
  exact RingHom.congr_fun hm q

theorem value_pair_fails_whitneyB :
    ¬ WhitneyBAt (hypersurfaceOrder 1) (hypersurfaceOrder 3) 0 := by
  rw [order_one_is_complement, order_three_is_axis]
  intro h
  apply fails_whitneyB
  intro p q hp hq hpq hp₀ hq₀
  apply h p q ?_ hq hpq hp₀ hq₀
  intro n
  refine ⟨(hp n).1, ?_⟩
  rintro ⟨hx, hz⟩
  apply (hp n).2
  have hzero : p n = lowerPoint (p n).2.2 :=
    Prod.ext hx (Prod.ext hz rfl)
  have hlower : fderiv ℂ equation (lowerPoint (p n).2.2) = 0 := by
    have hx := dx.hasFDerivAt (x := lowerPoint (p n).2.2)
    have hz := dz.hasFDerivAt (x := lowerPoint (p n).2.2)
    have ht := dt.hasFDerivAt (x := lowerPoint (p n).2.2)
    have hraw := (((hx.pow 2).mul hz).add (ht.mul (hz.pow 3))).add (hx.pow 4)
    have ht₀ : HasFDerivAt (𝕜 := ℂ) equation 0 (lowerPoint (p n).2.2) := by
      convert hraw using 1 <;> try rfl
      apply ContinuousLinearMap.ext
      intro v
      simp [dx, dz, dt, lowerPoint]
    exact ht₀.fderiv
  rw [hzero]
  exact hlower

theorem smooth_terminal : smoothTerminal = ⊥ := by
  have h : smoothRestriction original = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  simp [smoothTerminal, h]

theorem regular_level : {p | yearZeroValue p regularValue} = hypersurfaceOrder 1 := by
  ext p
  constructor
  · rintro (h | ⟨_, _, _, m, _, he⟩)
    · exact h.1
    · have h := congrArg List.length he
      simp [regularValue, residualValue] at h
  · intro hp
    exact Or.inl ⟨hp, smooth_terminal, rfl⟩

theorem triple_level : {p | yearZeroValue p (residualValue 6)} = axis := by
  rw [← order_three_is_axis]
  ext p
  constructor
  · rintro (⟨_, _, he⟩ | h)
    · have h := congrArg List.length he
      simp [regularValue, residualValue] at h
    · exact h.1
  · intro hp
    exact Or.inr ⟨hp, germ_coefficient_eq _, terminal_eq, 6, contact_order _, rfl⟩

theorem values_exhaustive {p : Point} (hp : equation p = 0) :
    ∃! v : Invariant, yearZeroValue p v := by
  by_cases ha : p ∈ axis
  · have h₃ := show p ∈ hypersurfaceOrder 3 by rwa [order_three_is_axis]
    refine ⟨residualValue 6, Or.inr ⟨h₃, germ_coefficient_eq _, terminal_eq, 6, contact_order _, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨h₁, _, _⟩ | ⟨_, _, _, m, hm, hvalue⟩
    · have he := orderAt_unique h₁.2 h₃.2
      omega
    · simpa [orderAt_unique hm (contact_order _)] using hvalue
  · have h₁ := show p ∈ hypersurfaceOrder 1 by exact order_one_is_complement.symm ▸ ⟨hp, ha⟩
    refine ⟨regularValue, Or.inl ⟨h₁, smooth_terminal, rfl⟩, ?_⟩
    intro v hv
    rcases hv with ⟨_, _, he⟩ | ⟨h₃, _⟩
    · exact he
    · have he := orderAt_unique h₁.2 h₃.2
      omega

theorem computed_level_pair_fails :
    ¬ WhitneyBAt {p | yearZeroValue p regularValue} {p | yearZeroValue p [3, 0, 1, 0, ⊤]} 0 := by
  have hvalue : residualValue 6 = [3, 0, 1, 0, ⊤] := by norm_num [residualValue]
  rw [← hvalue, regular_level, triple_level, ← order_three_is_axis]
  exact value_pair_fails_whitneyB

end

end OMA.S_mo_194603.WhitneyCounterexample

open OMA.S_mo_194603.WhitneyAlgebra OMA.S_mo_194603.WhitneyGeometry OMA.S_mo_194603.WhitneyCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_194603.main := by
  refine ⟨original_irreducible, equation_is_polynomial, to_from, from_to, contact_from_derivative,
    coordinate_change, new_chart_equation, actual_restriction, germ_coefficient_eq,
    terminal_contact_from_derivative, terminal_eq, fun _ h => values_exhaustive h,
    regular_level.trans order_one_is_complement, ?_, computed_level_pair_fails⟩
  have hvalue : residualValue 6 = [3, 0, 1, 0, ⊤] := by norm_num [residualValue]
  rw [← hvalue]
  exact triple_level
