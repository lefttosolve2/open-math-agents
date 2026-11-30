import OMAStatements.S_arxiv_1802_00248

open scoped BigOperators Matrix
open OMA.S_arxiv_1802_00248

noncomputable section

namespace HopfBackground

private def gram : Tangent → ℚ := ![2, 2, 4, 2, 2, 2, 2]

private def coefficients {K : Type*} [Ring K] : Form K 3 :=
  alternating fun u =>
    if u = ![0, 3, 4] ∨ u = ![0, 5, 6] ∨ u = ![1, 4, 6] then 1
    else if u = ![1, 3, 5] then -1 else 0

private def rationalForm : Form ℚ 3 := coefficients

private def metric : Tangent → ℝ := fun i => gram i

private def amplitude : ℝ := Real.sqrt 32

private def flux : Form ℝ 3 := fun u => amplitude * (rationalForm u : ℝ)

private lemma amplitude_sq : amplitude ^ 2 = 32 :=
  Real.sq_sqrt (by norm_num)

private lemma amplitude_pos : 0 < amplitude :=
  Real.sqrt_pos.2 (by norm_num)

private lemma alternating_cast {n : ℕ} (p : Form ℚ n) (u : Fin n → Tangent) :
    alternating (fun v => (p v : ℝ)) u = (alternating (K := ℚ) p u : ℝ) := by
  unfold alternating sign
  split <;> push_cast <;> rfl

private lemma alternating_scale {n : ℕ} (c : ℝ) (p : Form ℝ n) (u : Fin n → Tangent) :
    alternating (fun v => c * p v) u = c * alternating p u := by
  unfold alternating
  ring

private lemma exterior_cast {n : ℕ} (p : Form ℚ n) (u : Fin (n + 1) → Tangent) :
    exterior (fun v => (p v : ℝ)) u = (exterior (K := ℚ) p u : ℝ) := by
  unfold exterior
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> push_cast <;> rfl

private lemma exterior_scale {n : ℕ} (c : ℝ) (p : Form ℝ n) (u : Fin (n + 1) → Tangent) :
    exterior (fun v => c * p v) u = c * exterior p u := by
  unfold exterior
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp

private lemma sign_cast (u : List Tangent) : (sign u : ℝ) = ((sign u : ℚ) : ℝ) := by
  unfold sign
  split <;> push_cast <;> rfl

private lemma hodge_cast (p : Form ℚ 3) (u : Fin 4 → Tangent) :
    hodge metric 16 (fun v => (p v : ℝ)) u = (hodge (K := ℚ) gram 16 p u : ℝ) := by
  simp only [hodge, metric, sign_cast, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_div, Rat.cast_prod]

private lemma hodge_scale (c : ℝ) (p : Form ℝ 3) (u : Fin 4 → Tangent) :
    hodge metric 16 (fun v => c * p v) u = c * hodge metric 16 p u := by
  unfold hodge
  dsimp only
  ring

private lemma flux_hodge (u : Fin 4 → Tangent) :
    hodge metric 16 flux u = amplitude * (hodge (K := ℚ) gram 16 rationalForm u : ℝ) := by
  unfold flux
  rw [hodge_scale, hodge_cast]

private lemma connection_cast (i j k : Tangent) :
    connection metric i j k = (connection (K := ℚ) gram i j k : ℝ) := by
  unfold connection metric
  push_cast
  rfl

private lemma ricci_cast (i j : Tangent) :
    ricci metric i j = (ricci (K := ℚ) gram i j : ℝ) := by
  unfold ricci
  push_cast
  simp only [connection_cast]

private lemma metric_cast (i j : Tangent) :
    metricMatrix metric i j = (metricMatrix (K := ℚ) gram i j : ℝ) := by
  unfold metricMatrix metric
  split <;> push_cast <;> rfl

private lemma norm_flux :
    formNormSq metric flux = (32 * formNormSq gram rationalForm : ℚ) := by
  simp only [formNormSq, metric, flux, mul_pow, amplitude_sq,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_prod, Rat.cast_pow,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma contraction_flux (i j : Tangent) :
    contractionPairing metric flux i j =
      (32 * contractionPairing gram rationalForm i j : ℚ) := by
  simp only [contractionPairing, metric, flux, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h :
      amplitude * (rationalForm ![i, u 0, u 1] : ℝ) *
        (amplitude * (rationalForm ![j, u 0, u 1] : ℝ)) =
        amplitude ^ 2 * ((rationalForm ![i, u 0, u 1] : ℝ) *
          (rationalForm ![j, u 0, u 1] : ℝ)) := by ring
  rw [h, amplitude_sq, mul_div_assoc]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma positive_gram : ∀ i, 0 < gram i := by decide +kernel

private lemma gram_volume : (16 : ℚ) ^ 2 = ∏ i, gram i := by decide +kernel

private lemma nonzero_coeff : rationalForm ![0, 3, 4] = 1 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma no_third_contraction : ∀ j k : Tangent, rationalForm ![2, j, k] = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma alt_coeff : ∀ u, alternating rationalForm u = rationalForm u := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma metric_invariant : ∀ h i j, preservesMetric gram h i j = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma form_invariant :
    ∀ (h : Isotropy) (u : ↥(tupleSet 3)), preservesForm rationalForm h u.val = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma maxwell :
    ∀ u : ↥(tupleSet 4), exterior rationalForm u.val = -2 * hodge gram 16 rationalForm u.val := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma closure :
    ∀ u : ↥(tupleSet 5), exterior (hodge gram 16 rationalForm) u.val = 0 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma einstein :
    ∀ i j, ricci gram i j =
      (4 + 2 * (32 * formNormSq gram rationalForm)) / 6 * metricMatrix gram i j -
        (32 * contractionPairing gram rationalForm i j) / 2 := by decide +kernel

private def genericCoefficients {K : Type*} [Ring K] : Form K 3 := alternating fun u =>
  if u = ![0, 1, 6] ∨ u = ![2, 3, 6] ∨ u = ![4, 5, 6] ∨ u = ![0, 2, 4] then 1
  else if u = ![1, 3, 4] ∨ u = ![0, 3, 5] ∨ u = ![1, 2, 5] then -1 else 0

private def firstPartner : Tangent → Tangent := ![1, 0, 3, 2, 5, 4, 0]
private def secondPartner : Tangent → Tangent := ![6, 6, 6, 6, 6, 6, 1]
private def genericSign : Tangent → ℚ := ![1, -1, 1, -1, 1, -1, 1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma generic_coeff_table :
    ∀ i a : Tangent, genericCoefficients (K := ℚ) ![a, firstPartner i, secondPartner i] =
      if a = i then genericSign i else 0 := by decide +kernel

private lemma generic_sign_nonzero : ∀ i, genericSign i ≠ 0 := by decide +kernel

private lemma generic_cast (u : Fin 3 → Tangent) :
    genericModel u = (genericCoefficients (K := ℚ) u : ℝ) := by
  unfold genericModel genericCoefficients
  rw [← alternating_cast]
  congr 1
  ext v
  split
  · simp
  · split <;> simp

private theorem flux_not_generic : ¬ IsGeneric flux := by
  intro ⟨A, hA⟩
  let e (i : Tangent) : Tangent → ℝ := Pi.single i 1
  have hker (j k : Tangent) : flux ![2, j, k] = 0 := by
    simp [flux, no_third_contraction]
  have contracted (j k : Tangent) :
      ∑ i, genericModel ![i, j, k] * (A (e 2)) i = 0 := by
    have h := hA (e 2) (A.symm (e j)) (A.symm (e k))
    simp only [LinearEquiv.apply_symm_apply] at h
    have hleft :
        (∑ i, ∑ a, ∑ b,
          flux ![i, a, b] * e 2 i * A.symm (e j) a * A.symm (e k) b) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = 2
      · subst i
        simp [hker]
      · simp [e, Pi.single_eq_of_ne hi]
    rw [hleft] at h
    have he (i j : Tangent) : e i j = if j = i then 1 else 0 := by
      by_cases h : j = i
      · subst j
        simp [e]
      · simp [e, h]
    simpa [he] using h.symm
  have hzero : A (e 2) = 0 := by
    ext i
    have h := contracted (firstPartner i) (secondPartner i)
    simp only [generic_cast, generic_coeff_table] at h
    have hf (a : Tangent) :
        ((if a = i then genericSign i else 0 : ℚ) : ℝ) =
          if a = i then (genericSign i : ℝ) else 0 := by
      split <;> simp
    simp only [hf, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast generic_sign_nonzero i)
  have he0 : e 2 = 0 := A.injective (by simpa using hzero)
  have he2 := congrFun he0 2
  simp [e] at he2

end HopfBackground

open HopfBackground in
theorem OMA.solution : type_of% @OMA.S_arxiv_1802_00248.main := by
  refine ⟨metric, 16, -2, flux, ?_, by norm_num, ?_, by norm_num, ?_, ?_,
    flux_not_generic, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Rat.cast_pos.mpr (positive_gram i)
  · have h := congrArg (fun x : ℚ => (x : ℝ)) gram_volume
    simpa only [metric, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_prod] using h
  · intro h
    have hz := congrFun h ![0, 3, 4]
    simp [flux, nonzero_coeff, ne_of_gt amplitude_pos] at hz
  · funext u
    unfold flux
    rw [alternating_scale, alternating_cast, alt_coeff]
  · intro h i j
    have he := congrArg (fun x : ℚ => (x : ℝ)) (metric_invariant h i j)
    simpa [preservesMetric, metric] using he
  · intro h u hu
    have he := congrArg (fun x : ℚ => (x : ℝ)) (form_invariant h ⟨u, hu⟩)
    have hscale : preservesForm flux h u = amplitude * (preservesForm (K := ℚ) rationalForm h u : ℝ) := by
      simp only [preservesForm, flux, Rat.cast_sum, Rat.cast_add, Rat.cast_mul,
        Rat.cast_intCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hscale, he, Rat.cast_zero, mul_zero]
  · intro u hu
    have he := congrArg (fun x : ℚ => (x : ℝ)) (maxwell ⟨u, hu⟩)
    rw [flux_hodge]
    unfold flux
    rw [exterior_scale, exterior_cast]
    push_cast at he
    rw [he]
    ring
  · intro u hu
    have he := congrArg (fun x : ℚ => (x : ℝ)) (closure ⟨u, hu⟩)
    change exterior (hodge metric 16 flux) u = 0
    have hstar : hodge metric 16 flux =
        fun v => amplitude * (hodge (K := ℚ) gram 16 rationalForm v : ℝ) :=
      funext flux_hodge
    rw [hstar]
    rw [exterior_scale, exterior_cast, he, Rat.cast_zero, mul_zero]
  · intro i j
    have he := congrArg (fun x : ℚ => (x : ℝ)) (einstein i j)
    rw [ricci_cast, norm_flux, metric_cast, contraction_flux]
    convert he using 1 <;> norm_num
