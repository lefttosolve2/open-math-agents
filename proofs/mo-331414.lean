import OMAStatements.S_mo_331414

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Mo331414Proof

open MvPolynomial

private lemma continuous_mvEval (f : MvPolynomial (Fin 2) ℝ) :
    Continuous (fun v : Fin 2 → ℝ => MvPolynomial.eval v f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun v : Fin 2 → ℝ => MvPolynomial.eval v (p + q)) =
        (fun v => MvPolynomial.eval v p + MvPolynomial.eval v q) := by
      funext v; exact map_add _ _ _
    rw [this]
    exact hp.add hq
  | mul_X p j hp =>
    have : (fun v : Fin 2 → ℝ => MvPolynomial.eval v (p * X j)) =
        (fun v => MvPolynomial.eval v p * v j) := by
      funext v; rw [map_mul, MvPolynomial.eval_X]
    rw [this]
    exact hp.mul (continuous_apply j)

private lemma hasDerivAt_mvEval (f : MvPolynomial (Fin 2) ℝ)
    (γ : ℝ → Fin 2 → ℝ) (γ' : Fin 2 → ℝ) (t : ℝ)
    (hγ : ∀ i : Fin 2, HasDerivAt (fun s => γ s i) (γ' i) t) :
    HasDerivAt (fun s => MvPolynomial.eval (γ s) f)
      (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i f) * γ' i) t := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (C a)) * γ' i) = 0 := by
      simp [MvPolynomial.pderiv_C]
    rw [h0]
    simpa only [MvPolynomial.eval_C] using hasDerivAt_const t a
  | add p q hp hq =>
    have hsum :
        (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (p + q)) * γ' i) =
        (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i p) * γ' i) +
        (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i q) * γ' i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_add, add_mul]
    rw [hsum]
    have hfun : (fun s => MvPolynomial.eval (γ s) (p + q)) =
        (fun s => MvPolynomial.eval (γ s) p + MvPolynomial.eval (γ s) q) := by
      funext s; exact map_add _ _ _
    rw [hfun]
    exact hp.add hq
  | mul_X p j hp =>
    have hprod :
        HasDerivAt (fun s => MvPolynomial.eval (γ s) p * γ s j)
          ((∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i p) * γ' i) * γ t j +
            MvPolynomial.eval (γ t) p * γ' j) t :=
      hp.mul (hγ j)
    have hsum :
        (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (p * X j)) * γ' i) =
        (∑ i : Fin 2, MvPolynomial.eval (γ t) (MvPolynomial.pderiv i p) * γ' i) * γ t j +
          MvPolynomial.eval (γ t) p * γ' j := by
      rw [Finset.sum_mul]
      have hterm : ∀ i : Fin 2,
          MvPolynomial.eval (γ t) (MvPolynomial.pderiv i (p * X j)) * γ' i =
          MvPolynomial.eval (γ t) (MvPolynomial.pderiv i p) * γ' i * γ t j +
            (if i = j then MvPolynomial.eval (γ t) p * γ' j else 0) := by
        intro i
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          MvPolynomial.eval_X, MvPolynomial.pderiv_X]
        by_cases hij : i = j
        · subst hij
          simp only [Pi.single_eq_same, map_one, mul_one, ↓reduceIte]
          ring
        · simp only [Pi.single_eq_of_ne (Ne.symm hij), map_zero, mul_zero, zero_add, hij,
            ↓reduceIte, add_zero]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hfun : (fun s => MvPolynomial.eval (γ s) (p * X j)) =
        (fun s => MvPolynomial.eval (γ s) p * γ s j) := by
      funext s; rw [map_mul, MvPolynomial.eval_X]
    rw [hfun]
    exact hprod

private lemma exists_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t : ℝ, Real.cos t = x ∧ Real.sin t = y := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hsq : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · refine ⟨Real.arccos x, Real.cos_arccos hx1 hx2, ?_⟩
    rw [Real.sin_arccos, hsq, Real.sqrt_sq hy]
  · refine ⟨-Real.arccos x, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hx1 hx2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hy)]
      ring

private lemma pderiv_zero_of_localMax_on_openDisk (f : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 < 1)
    (hmax : ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 ≤ 1 →
      MvPolynomial.eval w f ≤ MvPolynomial.eval v f) :
    ∀ i : Fin 2, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0 := by
  intro i
  let γ : ℝ → Fin 2 → ℝ := fun s => Function.update v i (v i + s)
  have hγ0 : γ 0 = v := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [γ]
    · simp [γ, hji]
  have hγderiv : ∀ j : Fin 2, HasDerivAt (fun s => γ s j) (if j = i then 1 else 0) 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [γ, Function.update_self, ↓reduceIte]
      exact (hasDerivAt_id (0 : ℝ)).const_add (v j)
    · simp only [γ, Function.update_of_ne hji, hji, ↓reduceIte]
      exact hasDerivAt_const (0 : ℝ) (v j)
  have hderiv : HasDerivAt (fun s => MvPolynomial.eval (γ s) f)
      (MvPolynomial.eval v (MvPolynomial.pderiv i f)) 0 := by
    have h := hasDerivAt_mvEval f γ (fun j => if j = i then 1 else 0) 0 hγderiv
    rw [hγ0] at h
    have hsum : (∑ j : Fin 2, MvPolynomial.eval v (MvPolynomial.pderiv j f) *
        (if j = i then (1 : ℝ) else 0)) = MvPolynomial.eval v (MvPolynomial.pderiv i f) := by
      simp [mul_ite]
    rwa [hsum] at h
  have hcont : Continuous (fun s : ℝ => (γ s 0) ^ 2 + (γ s 1) ^ 2) := by
    have h0 : Continuous (fun s => γ s 0) := by
      by_cases h : (0 : Fin 2) = i
      · subst h; simp only [γ, Function.update_self]; exact continuous_const.add continuous_id
      · simp only [γ, Function.update_of_ne h]; exact continuous_const
    have h1 : Continuous (fun s => γ s 1) := by
      by_cases h : (1 : Fin 2) = i
      · subst h; simp only [γ, Function.update_self]; exact continuous_const.add continuous_id
      · simp only [γ, Function.update_of_ne h]; exact continuous_const
    exact (h0.pow 2).add (h1.pow 2)
  have hnhds : ∀ᶠ s in nhds (0 : ℝ), (γ s 0) ^ 2 + (γ s 1) ^ 2 < 1 := by
    have hv' : (γ 0 0) ^ 2 + (γ 0 1) ^ 2 < 1 := by rwa [hγ0]
    exact hcont.continuousAt.eventually (gt_mem_nhds hv')
  have hloc : IsLocalMax (fun s => MvPolynomial.eval (γ s) f) 0 := by
    filter_upwards [hnhds] with s hs
    rw [hγ0]
    exact hmax (γ s) (le_of_lt hs)
  exact hloc.hasDerivAt_eq_zero hderiv

private lemma pderiv_zero_of_localMin_on_openDisk (f : MvPolynomial (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 < 1)
    (hmin : ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 ≤ 1 →
      MvPolynomial.eval v f ≤ MvPolynomial.eval w f) :
    ∀ i : Fin 2, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0 := by
  have hneg := pderiv_zero_of_localMax_on_openDisk (-f) v hv (fun w hw => by
    simp only [map_neg, neg_le_neg_iff]
    exact hmin w hw)
  intro i
  have hi := hneg i
  simp only [map_neg, neg_eq_zero] at hi
  exact hi

end OMA.Mo331414Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331414.main) := by
  open MvPolynomial OMA.Mo331414Proof in
  intro hmain
  let pCircle : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1
  rcases hmain pCircle with ⟨f, hf⟩
  have hcrit : ∀ v : Fin 2 → ℝ,
      (∀ i : Fin 2, eval v (pderiv i f) = 0) ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v
    have hmem : v ∈ {w : Fin 2 → ℝ | ∀ i, eval w (pderiv i f) = 0} ↔
        v ∈ {w : Fin 2 → ℝ | eval w pCircle = 0} := by
      rw [hf]
    simpa [pCircle, sub_eq_zero] using hmem
  -- f is constant along the unit circle
  let γ : ℝ → Fin 2 → ℝ := fun t => ![Real.cos t, Real.sin t]
  have hγderiv : ∀ t : ℝ, HasDerivAt (fun s => eval (γ s) f) 0 t := by
    intro t
    have h1 : ∀ i : Fin 2, HasDerivAt (fun s => γ s i) (![-Real.sin t, Real.cos t] i) t := by
      intro i
      fin_cases i
      · simpa [γ] using Real.hasDerivAt_cos t
      · simpa [γ] using Real.hasDerivAt_sin t
    have h2 := hasDerivAt_mvEval f γ ![-Real.sin t, Real.cos t] t h1
    have hunit : (γ t 0) ^ 2 + (γ t 1) ^ 2 = 1 := by
      simp [γ, Real.cos_sq_add_sin_sq]
    have hzero : ∀ i : Fin 2, eval (γ t) (pderiv i f) = 0 := (hcrit (γ t)).mpr hunit
    have hsum : (∑ i : Fin 2, eval (γ t) (pderiv i f) * ![-Real.sin t, Real.cos t] i) = 0 := by
      simp [hzero]
    rwa [hsum] at h2
  have hconst_γ : ∀ t : ℝ, eval (γ t) f = eval (γ 0) f := by
    intro t
    exact is_const_of_deriv_eq_zero
      (fun s => (hγderiv s).differentiableAt)
      (fun s => (hγderiv s).deriv) t 0
  let C : ℝ := eval (γ 0) f
  have hconst_S1 : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 → eval v f = C := by
    intro v hv
    rcases exists_cos_sin hv with ⟨t, ht0, ht1⟩
    have hv_eq : v = γ t := by
      ext i
      fin_cases i
      · simpa [γ] using ht0.symm
      · simpa [γ] using ht1.symm
    rw [hv_eq]
    exact hconst_γ t
  -- Closed unit disk D is compact and nonempty
  let D : Set (Fin 2 → ℝ) := {v : Fin 2 → ℝ | v 0 ^ 2 + v 1 ^ 2 ≤ 1}
  have hD_compact : IsCompact D := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : D ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-1 : ℝ) 1 := by
      intro v hv i _
      have hv' : v 0 ^ 2 + v 1 ^ 2 ≤ 1 := hv
      fin_cases i
      · change -1 ≤ v 0 ∧ v 0 ≤ 1
        constructor <;> nlinarith
      · change -1 ≤ v 1 ∧ v 1 ≤ 1
        constructor <;> nlinarith
    have hclosed : IsClosed D :=
      isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)) continuous_const
    exact hbox.of_isClosed_subset hclosed hsub
  have h0_mem : (0 : Fin 2 → ℝ) ∈ D := by
    show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
    norm_num
  have hD_nonempty : D.Nonempty := ⟨0, h0_mem⟩
  rcases hD_compact.exists_isMaxOn hD_nonempty (continuous_mvEval f).continuousOn with
    ⟨vmax, hvmaxD, hvmax⟩
  rcases hD_compact.exists_isMinOn hD_nonempty (continuous_mvEval f).continuousOn with
    ⟨vmin, hvminD, hvmin⟩
  by_cases hgt : C < eval vmax f
  · have hlt1 : vmax 0 ^ 2 + vmax 1 ^ 2 < 1 := by
      refine lt_of_le_of_ne hvmaxD fun heq => ?_
      linarith [hconst_S1 vmax heq]
    have hzero := pderiv_zero_of_localMax_on_openDisk f vmax hlt1 (fun w hw => hvmax hw)
    have heq1 := (hcrit vmax).mp hzero
    linarith
  · by_cases hlt : eval vmin f < C
    · have hlt1 : vmin 0 ^ 2 + vmin 1 ^ 2 < 1 := by
        refine lt_of_le_of_ne hvminD fun heq => ?_
        linarith [hconst_S1 vmin heq]
      have hzero := pderiv_zero_of_localMin_on_openDisk f vmin hlt1 (fun w hw => hvmin hw)
      have heq1 := (hcrit vmin).mp hzero
      linarith
    · -- f is constant equal to C on D, so 0 is a maximizer on D!
      have hconst_D : ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 ≤ 1 → eval w f ≤ eval (0 : Fin 2 → ℝ) f := by
        intro w hw
        have h1 : eval w f ≤ eval vmax f := hvmax hw
        have h2 : eval vmin f ≤ eval (0 : Fin 2 → ℝ) f := hvmin h0_mem
        linarith
      have hzero := pderiv_zero_of_localMax_on_openDisk f 0 (by norm_num) hconst_D
      have heq1 := (hcrit 0).mp hzero
      norm_num at heq1
