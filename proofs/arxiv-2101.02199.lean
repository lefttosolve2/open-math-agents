import OMAStatements.S_arxiv_2101_02199

open MeasureTheory ProbabilityTheory Finset

namespace OMA.X_arxiv_2101_02199

abbrev PairSpace (ι : Type*) := (ι ⊕ ι) → ℝ

def exchangeIndex {ι : Type*} [DecidableEq ι] (S : Finset ι) : (ι ⊕ ι) ≃ (ι ⊕ ι) where
  toFun := Sum.elim (fun i => if i ∈ S then Sum.inr i else Sum.inl i)
    (fun i => if i ∈ S then Sum.inl i else Sum.inr i)
  invFun := Sum.elim (fun i => if i ∈ S then Sum.inr i else Sum.inl i)
    (fun i => if i ∈ S then Sum.inl i else Sum.inr i)
  left_inv := by intro k; cases k with | inl i | inr i => by_cases h : i ∈ S <;> simp [h]
  right_inv := by intro k; cases k with | inl i | inr i => by_cases h : i ∈ S <;> simp [h]

def exchange {ι : Type*} [DecidableEq ι] (S : Finset ι) : PairSpace ι ≃ᵐ PairSpace ι :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (exchangeIndex S)

lemma exchange_inl {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : PairSpace ι) (i : ι) :
    exchange S u (Sum.inl i) = if i ∈ S then u (Sum.inr i) else u (Sum.inl i) := by
  rw [exchange, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp only [eq_rec_constant]
  change u (if i ∈ S then Sum.inr i else Sum.inl i) = _
  split <;> rfl

lemma exchange_inr {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : PairSpace ι) (i : ι) :
    exchange S u (Sum.inr i) = if i ∈ S then u (Sum.inl i) else u (Sum.inr i) := by
  rw [exchange, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  simp only [eq_rec_constant]
  change u (if i ∈ S then Sum.inl i else Sum.inr i) = _
  split <;> rfl

def draw {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : PairSpace ι) (i : ι) : ℝ :=
  if i ∈ S then u (Sum.inr i) else u (Sum.inl i)

lemma measurable_draw {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    Measurable (draw S) :=
  measurable_pi_lambda _ fun i => by
    by_cases h : i ∈ S <;> simp [draw, h, measurable_pi_apply]

lemma draw_empty_exchange {ι : Type*} [DecidableEq ι] (S : Finset ι) (u : PairSpace ι) :
    draw ∅ (exchange S u) = draw S u := by
  funext i
  simp [draw, exchange_inl]

lemma draw_insert_exchange {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) (u : PairSpace ι) :
    draw (insert i S) (exchange {i} u) = draw S u := by
  funext j
  by_cases h : j = i
  · subst j; simp [draw, exchange_inr, hi]
  · simp [draw, h, exchange_inl, exchange_inr]

lemma draw_exchange_insert {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) (u : PairSpace ι) :
    draw S (exchange {i} u) = draw (insert i S) u := by
  funext j
  by_cases h : j = i
  · subst j; simp [draw, exchange_inl, hi]
  · simp [draw, h, exchange_inl, exchange_inr]

lemma draw_single_exchange {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι}
    (hi : i ∉ S) (u : PairSpace ι) :
    draw {i} (exchange S u) = draw (insert i S) u := by
  funext j
  by_cases h : j = i
  · subst j; simp [draw, exchange_inr, hi]
  · simp [draw, h, exchange_inl]

noncomputable abbrev copies {ι : Type*} [Fintype ι] (ν : ι → Measure ℝ) : Measure (PairSpace ι) :=
  Measure.pi (Sum.elim ν ν)

lemma preserve_exchange {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, SigmaFinite (ν i)] (S : Finset ι) :
    MeasurePreserving (exchange S) (copies ν) (copies ν) := by
  letI (k : ι ⊕ ι) : SigmaFinite (Sum.elim ν ν k) := by
    cases k with
    | inl i | inr i => exact (inferInstance : SigmaFinite (ν i))
  have he : (fun i => Sum.elim ν ν (exchangeIndex S i)) = Sum.elim ν ν := by
    funext k
    cases k with | inl i | inr i => by_cases h : i ∈ S <;> simp [exchangeIndex, h]
  have h := measurePreserving_piCongrLeft (α := fun _ => ℝ) (Sum.elim ν ν) (exchangeIndex S)
  rw [he] at h
  exact h

lemma two_copies {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (f : (ι → ℝ) → ℝ) :
    (∫ u, f (draw ∅ u) * f (draw univ u) ∂copies ν) =
      (∫ u, f (draw ∅ u) ∂copies ν) ^ 2 := by
  letI (k : ι ⊕ ι) : SigmaFinite (Sum.elim ν ν k) := by
    cases k with
    | inl i | inr i => exact (inferInstance : SigmaFinite (ν i))
  have hp := measurePreserving_sumPiEquivProdPi (X := fun _ => ℝ) (Sum.elim ν ν)
  let μ := Measure.pi ν
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hempty (u : PairSpace ι) : draw ∅ u = (fun i => u (Sum.inl i)) := by
    funext i; simp [draw]
  have huniv (u : PairSpace ι) : draw univ u = (fun i => u (Sum.inr i)) := by
    funext i; simp [draw]
  have h₁ : (∫ u, f (draw ∅ u) * f (draw univ u) ∂copies ν) =
      ∫ v : (ι → ℝ) × (ι → ℝ), f v.1 * f v.2 ∂μ.prod μ := by
    simp_rw [hempty, huniv]
    exact
      hp.integral_comp' (fun v => f v.1 * f v.2)
  have h₂ : (∫ u, f (draw ∅ u) ∂copies ν) =
      ∫ v : (ι → ℝ) × (ι → ℝ), f v.1 ∂μ.prod μ := by
    simp_rw [hempty]
    exact hp.integral_comp' (fun v => f v.1)
  have hμ : μ.real Set.univ = 1 := by simp [measureReal_def]
  rw [h₁, h₂, integral_prod_mul, integral_fun_fst, hμ, one_smul, pow_two]

lemma copies_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] {f : (ι → ℝ) → ℝ}
    (h : MemLp (fun u => f (draw ∅ u)) 2 (copies ν)) :
    variance (fun u => f (draw ∅ u)) (copies ν) ≤
      (1 / 2) * ∑ i, ∫ u, (f (draw ∅ u) - f (draw {i} u))^2 ∂copies ν := by
  let μ := copies ν
  letI (k : ι ⊕ ι) : IsProbabilityMeasure (Sum.elim ν ν k) := by
    cases k with
    | inl i | inr i => exact (inferInstance : IsProbabilityMeasure (ν i))
  let F (S : Finset ι) (u : PairSpace ι) := f (draw S u)
  let covar (S : Finset ι) := ∫ u, F ∅ u * F S u ∂μ
  let effect (i : ι) := ∫ u, (F ∅ u - F {i} u)^2 ∂μ
  have hLp (S : Finset ι) : MemLp (F S) 2 μ := by
    have h' := h.comp_measurePreserving (preserve_exchange ν S)
    simpa [F, Function.comp_def, draw_empty_exchange] using h'
  have hProd (S T : Finset ι) : Integrable (fun u => F S u * F T u) μ :=
    (hLp S).integrable_mul (hLp T)
  have hstep (S : Finset ι) (i : ι) (hi : i ∉ S) :
      covar S - covar (insert i S) ≤ (1/2) * effect i := by
    let a (u : PairSpace ι) := F ∅ u - F {i} u
    let b (u : PairSpace ι) := F S u - F (insert i S) u
    have hA : MemLp a 2 μ := (hLp ∅).sub (hLp {i})
    have hB : MemLp b 2 μ := (hLp S).sub (hLp (insert i S))
    have hj : covar S - covar (insert i S) = ∫ u, F ∅ u * b u ∂μ := by
      simp only [covar, b, mul_sub, integral_sub (hProd ∅ S) (hProd ∅ (insert i S))]
    have hswapBF (u : PairSpace ι) : b (exchange {i} u) = -b u := by
      simp only [b, F, draw_exchange_insert hi, draw_insert_exchange hi]
      ring
    have hsn :
        (∫ u, F ∅ u * b u ∂μ) = -(∫ u, F {i} u * b u ∂μ) := by
      have hi' := (preserve_exchange ν {i}).integral_comp' (fun u => F ∅ u * b u)
      change (∫ u, F ∅ (exchange {i} u) * b (exchange {i} u) ∂μ) =
        (∫ u, F ∅ u * b u ∂μ) at hi'
      have hswapF (u : PairSpace ι) : F ∅ (exchange {i} u) = F {i} u :=
        congrArg f (draw_empty_exchange {i} u)
      simp_rw [hswapF, hswapBF, mul_neg, integral_neg] at hi'
      exact hi'.symm
    have hCov : 2 * (covar S - covar (insert i S)) = ∫ u, a u * b u ∂μ := by
      rw [hj]
      simp only [a, sub_mul]
      have hi₀ : Integrable (fun u => F ∅ u * b u) μ := (hLp ∅).integrable_mul hB
      have hi₁ : Integrable (fun u => F {i} u * b u) μ := (hLp {i}).integrable_mul hB
      rw [integral_sub hi₀ hi₁]
      linarith
    have hbs (u : PairSpace ι) : b u = a (exchange S u) := by
      simp only [a, b, F, draw_empty_exchange, draw_single_exchange hi]
    have hb2 : (∫ u, b u ^ 2 ∂μ) = effect i := by
      simp_rw [hbs]
      exact (preserve_exchange ν S).integral_comp' (fun u => a u ^ 2)
    have ha2 : (∫ u, a u ^ 2 ∂μ) = effect i := rfl
    have hAB := integral_mono ((hA.integrable_mul hB : Integrable (a * b) μ))
      ((hA.integrable_sq.add hB.integrable_sq).div_const 2)
      (fun u => show a u * b u ≤ (a u ^ 2 + b u ^ 2) / 2 by nlinarith [sq_nonneg (a u - b u)])
    change (∫ u, a u * b u ∂μ) ≤ ∫ u, (a u ^ 2 + b u ^ 2) / 2 ∂μ at hAB
    rw [← hCov, integral_div, integral_add hA.integrable_sq hB.integrable_sq, ha2, hb2] at hAB
    linarith
  have htel (S : Finset ι) : covar ∅ - covar S ≤ (1/2) * ∑ i ∈ S, effect i := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      rw [Finset.sum_insert hi, mul_add]
      linarith [hstep S i hi]
  have hvar : variance (F ∅) μ = covar ∅ - covar univ := by
    rw [variance_eq_sub (hLp ∅)]
    dsimp only [covar, F]
    rw [two_copies ν f, pow_two]
    rfl
  rw [hvar]
  exact htel univ

end OMA.X_arxiv_2101_02199

open OMA.X_arxiv_2101_02199

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_02199.main := by
  intro Ω ι _ _ _ P _ η η' f hη hη' hf hind hident hLp
  let ν (i : ι) := P.map fun ω => η ω i
  let Z (ω : Ω) (k : ι ⊕ ι) := Sum.elim (fun i => η ω i) (fun i => η' ω i) k
  have hcoord (i : ι) : Measurable fun ω => η ω i := (measurable_pi_apply i).comp hη
  letI (i : ι) : IsProbabilityMeasure (ν i) := Measure.isProbabilityMeasure_map (hcoord i).aemeasurable
  have hZc (k : ι ⊕ ι) : Measurable fun ω => Z ω k := by
    cases k with
    | inl i => exact hcoord i
    | inr i => exact (measurable_pi_apply i).comp hη'
  have hZ : Measurable Z := measurable_pi_lambda _ hZc
  have hν (k : ι ⊕ ι) : P.map (fun ω => Z ω k) = Sum.elim ν ν k := by
    cases k with
    | inl i => rfl
    | inr i => exact (hident i).map_eq.symm
  have hp : MeasurePreserving Z P (copies ν) := by
    refine ⟨hZ, ?_⟩
    have hi : iIndepFun (fun k ω => Z ω k) P := by
      convert hind using 1
      funext k ω
      cases k <;> rfl
    exact (hi.map_fun_eq_pi_map (fun k => (hZc k).aemeasurable)).trans
      (congrArg Measure.pi (funext hν))
  have hZd (ω : Ω) : draw ∅ (Z ω) = η ω := by funext i; simp [draw, Z]
  have hZu (ω : Ω) (i : ι) : draw {i} (Z ω) = Function.update (η ω) i (η' ω i) := by
    funext j
    by_cases h : j = i <;> simp [draw, Z, Function.update_apply, h]
  have hf0 : Measurable (fun u => f (draw ∅ u)) := hf.comp (measurable_draw ∅)
  have hLc : MemLp (fun u => f (draw ∅ u)) 2 (copies ν) := by
    rw [← hp.map_eq]
    apply (memLp_map_measure_iff hf0.aestronglyMeasurable hZ.aemeasurable).mpr
    simpa [Function.comp_def, hZd] using hLp
  have hvar := hp.variance_fun_comp hf0.aemeasurable
  simp_rw [hZd] at hvar
  rw [hvar]
  have hterm (i : ι) :
      (∫ u, (f (draw ∅ u) - f (draw {i} u))^2 ∂copies ν) =
        ∫ ω, (f (η ω) - f (Function.update (η ω) i (η' ω i)))^2 ∂P := by
    have hm : Measurable (fun u => (f (draw ∅ u) - f (draw {i} u))^2) :=
      (hf0.sub (hf.comp (measurable_draw {i}))).pow_const 2
    rw [← hp.map_eq, integral_map hZ.aemeasurable hm.aestronglyMeasurable]
    simp_rw [hZd, hZu]
  simpa only [hterm] using copies_bound ν hLc
