import OMAStatements.S_mo_128912

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_128912

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Polynomial moments follow from a geometrically decaying tail for a natural-valued variable. -/
theorem integrable_nat_pow_of_geometric_tail (X : Ω → ℕ) (hX : Measurable X)
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq' : q < 1)
    (h : ∀ n : ℕ, μ {ω | n ≤ X ω} ≤ ENNReal.ofReal (C * q ^ n)) (k : ℕ) :
    Integrable (fun ω => (X ω : ℝ) ^ k) μ := by
  have hs : Summable (fun n : ℕ => C * ((n : ℝ) ^ k * q ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one k
      (show ‖q‖ < 1 by rwa [Real.norm_eq_abs, abs_of_nonneg hq])).mul_left C
  have hm : Measurable (fun n : ℕ => (n : ℝ) ^ k) := measurable_of_countable _
  apply (integrable_map_measure hm.aestronglyMeasurable hX.aemeasurable).1
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun n : ℕ => by positivity)),
    lintegral_countable']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hs.tsum_ofReal_lt_top
  rw [Measure.map_apply hX (measurableSet_singleton n)]
  have hmass : μ (X ⁻¹' {n}) ≤ ENNReal.ofReal (C * q ^ n) :=
    le_trans (measure_mono (by intro ω hω; exact le_of_eq (Set.mem_singleton_iff.mp hω).symm)) (h n)
  refine (mul_le_mul_right (α := ℝ≥0∞) hmass _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  grind

/-- If the variable vanishes off the conditioning event, finiteness of its
moment can be checked under the original law. -/
theorem integrable_cond_iff_of_zero_off [IsFiniteMeasure μ] {s : Set Ω}
    (hs : MeasurableSet s) (hpos : 0 < μ s) {f : Ω → ℝ}
    (hf : ∀ ω ∉ s, f ω = 0) : Integrable f (cond μ s) ↔ Integrable f μ := by
  rw [ProbabilityTheory.cond, integrable_inv_smul_measure hpos.ne' (measure_ne_top μ s)]
  change IntegrableOn f s μ ↔ Integrable f μ
  rw [← integrable_indicator_iff hs]
  have hi : s.indicator f = f := by
    funext ω
    by_cases hx : ω ∈ s
    · simp [Set.indicator_of_mem, hx]
    · simp [Set.indicator_of_notMem, hx, hf ω hx]
  rw [hi]

/-- A finite moment of order at least two controls the square times the tail,
including thresholds at which the random variable has an atom. -/
theorem square_mul_tail_le_of_integrable [IsFiniteMeasure μ]
    (X : Ω → ℕ) (hX : Measurable X) {p : ℝ} (hp : 2 ≤ p)
    (hm : Integrable (fun ω => (X ω : ℝ) ^ p) μ) (n : ℕ) :
    (n : ℝ) ^ 2 * μ.real {ω | n ≤ X ω} ≤ ∫ ω, (X ω : ℝ) ^ p ∂μ := by
  let s := {ω | n ≤ X ω}
  have hs : MeasurableSet s := hX (t := Set.Ici n) measurableSet_Ici
  have hi : Integrable (s.indicator (fun _ : Ω => (n : ℝ) ^ 2)) μ :=
    (integrable_const _).indicator hs
  have hpoint : s.indicator (fun _ : Ω => (n : ℝ) ^ 2) ≤ fun ω => (X ω : ℝ) ^ p := by
    intro ω
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      have hn : n ≤ X ω := hω
      by_cases hx : X ω = 0
      · have hn0 : n = 0 := by omega
        simp [hx, hn0, Real.zero_rpow (by linarith : p ≠ 0)]
      · have hx1 : (1 : ℝ) ≤ X ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
        calc
          (n : ℝ)^2 ≤ (X ω : ℝ)^2 := by gcongr
          _ = (X ω : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ ≤ (X ω : ℝ) ^ p := Real.rpow_le_rpow_of_exponent_le hx1 hp
    · rw [Set.indicator_of_notMem hω]
      positivity
  have hi' := integral_mono hi hm hpoint
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm] at hi'
  exact hi'

/-- Markov's bound at the same real exponent as the moment. -/
theorem power_mul_tail_le_of_integrable [IsFiniteMeasure μ]
    (X : Ω → ℕ) (hX : Measurable X) {p : ℝ} (hp : 0 ≤ p)
    (hm : Integrable (fun ω => (X ω : ℝ) ^ p) μ) (n : ℕ) :
    (n:ℝ)^p * μ.real {ω | n ≤ X ω} ≤ ∫ ω, (X ω : ℝ)^p ∂μ := by
  let s := {ω | n ≤ X ω}
  have hs : MeasurableSet s := hX (t := Set.Ici n) measurableSet_Ici
  have hi : Integrable (s.indicator (fun _ : Ω => (n:ℝ)^p)) μ :=
    (integrable_const _).indicator hs
  have hpt : s.indicator (fun _ : Ω => (n:ℝ)^p) ≤ fun ω => (X ω : ℝ)^p := by
    intro ω
    by_cases hx : ω ∈ s
    · rw [Set.indicator_of_mem hx]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (show n ≤ X ω from hx)) hp
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hh := integral_mono hi hm hpt
  rwa [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_comm] at hh

end OMA.S_mo_128912

/-!
MO-128912. Credit: @SimonkingCat.

H1 supplies Borel measurability in the countable marked-cell model, an explicit
bound below the percolation threshold and an itinerary bound for all endpoints.
H2 and H3 isolate the subcritical and supercritical moment estimates.
H4 asks for a critical selection with unbounded rescaled tail at
every moment exponent strictly above two.
-/

open OMA.S_mo_128912 MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OMA.R_mo_128912_R1

def H1 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  ((∀ y : Sample → Plane, Measurable y → Measurable (fun ω => hops (sites ω) (y ω))) ∧
  (1/9 : ℝ≥0∞) ≤ criticalIntensity ∧
  ∀ (lam : ℝ≥0) (Y : Sample → Plane) (n : ℕ),
    processLaw lam {ω | n ≤ (hops (sites ω) (Y ω)).toNat} ≤ (9 * (lam : ℝ≥0∞)) ^ n) ∧ weak

def H2 : Prop := ∀ lam : ℝ≥0, 1 ≤ 9 * (lam : ℝ) →
  (lam : ℝ≥0∞) < criticalIntensity → neighborMomentProperty lam

def H3 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  weak → ∀ lam : ℝ≥0, 1 ≤ 9 * (lam : ℝ) →
  criticalIntensity < (lam : ℝ≥0∞) → neighborMomentProperty lam

def H4 : Prop :=
  let p := fun (l : ℝ≥0) (b : Bool) (w h : ℝ) => (processLaw l).real {ω |
    ∃ a d : Plane, a 0 = 0 ∧ d 0 = w ∧ ∃ γ : Path a d, Set.range γ ⊆
      (if b then ⋃ z : sites ω, Metric.ball (z:Plane) (1/2)
       else (⋃ z : sites ω, Metric.closedBall (z:Plane) (1/2))ᶜ) ∩
      {z | ∀ j : Fin 2, 0 ≤ z j ∧ z j ≤ (!₂[w,h] : Plane) j}}
  let weak := ∀ l : ℝ≥0, 0 < l → ∀ b : Bool, (∀ r : ℝ, 32 ≤ r → 1/100 ≤ p l b r (4*r)) →
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 2 ≤ r → c ≤ p l b (2*r) r
  weak → ∀ lam : ℝ≥0, 0 < lam → 1 ≤ 9 * (lam : ℝ) →
  (lam : ℝ≥0∞) = criticalIntensity → ∃ choose : Set Plane → Plane,
    Measurable (fun ω => choose (sites ω)) ∧
    (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) ∧
    0 < processLaw lam (connectionEvent choose) ∧
    ∀ ε : ℝ, 0 < ε → ∀ B : ℝ, ∃ n : ℕ, B < (n : ℝ) ^ (2+ε) *
      (processLaw lam).real {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_128912.main := by
  rintro ⟨⟨hm, hcrit, hbound⟩,hrsw⟩ hsub hsupplied hfailed lam hpos
  have hsup := hsupplied hrsw
  have hfail := hfailed hrsw
  have zeroOff (choose : Set Plane → Plane) {ω : Sample} (hω : ω ∉ connectionEvent choose) :
      (hops (sites ω) (choose (sites ω))).toNat = 0 := by
    have ht : hops (sites ω) (choose (sites ω)) = ⊤ := Classical.not_not.mp hω
    simp [ht]
  have measEvent (choose : Set Plane → Plane) (hc : Measurable (fun ω => choose (sites ω))) :
      MeasurableSet (connectionEvent choose) :=
    ((hm _ hc) (measurableSet_singleton ⊤)).compl
  have third (choose : Set Plane → Plane) (hc : Measurable (fun ω => choose (sites ω)))
      (hp : 0 < processLaw lam (connectionEvent choose))
      (ht : ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ,
        processLaw lam {ω | n ≤ (hops (sites ω) (choose (sites ω))).toNat} ≤ ENNReal.ofReal (C * q ^ n)) :
      Integrable (fun ω => ((hops (sites ω) (choose (sites ω))).toNat : ℝ) ^ ((2:ℝ) + 1))
        (cond (processLaw lam) (connectionEvent choose)) := by
    obtain ⟨C,q,hC,hq,hq1,ht⟩ := ht
    let X := fun ω => (hops (sites ω) (choose (sites ω))).toNat
    have hX : Measurable X := (measurable_of_countable ENat.toNat).comp (hm _ hc)
    have hi := integrable_nat_pow_of_geometric_tail X hX hC hq hq1 ht 3
    have heq : (2 : ℝ) + 1 = (3 : ℕ) := by norm_num
    simp only [heq, Real.rpow_natCast]
    exact (integrable_cond_iff_of_zero_off (measEvent choose hc) hp
      (fun ω hω => by simp [zeroOff choose hω])).2 hi
  by_cases hs : 9 * (lam : ℝ) < 1
  · have hreal : (lam : ℝ) < 1 / 9 := by linarith
    have henn : (lam : ℝ≥0∞) < (1/9 : ℝ≥0∞) := by
      apply (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (by norm_num)).1
      simpa [ENNReal.toReal_div] using hreal
    refine iff_of_true ?_ ((henn.trans_le hcrit).ne)
    intro choose hc _ hp
    refine ⟨1, by norm_num, third choose hc hp ⟨1, 9 * (lam : ℝ), zero_le_one, by positivity, hs, fun n => ?_⟩⟩
    simpa [ENNReal.ofReal_pow (by positivity : 0 ≤ 9 * (lam : ℝ)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)] using hbound lam (fun ω => choose (sites ω)) n
  · have hl := le_of_not_gt hs
    constructor
    · intro hp he
      obtain ⟨choose, hc, hd, hn, ht⟩ := hfail lam hpos hl he
      obtain ⟨ε, hε, hi⟩ := hp choose hc hd hn
      let X := fun ω => (hops (sites ω) (choose (sites ω))).toNat
      have hX : Measurable X := (measurable_of_countable ENat.toNat).comp (hm _ hc)
      have hi' := (integrable_cond_iff_of_zero_off (measEvent choose hc) hn
        (f := fun ω => (X ω : ℝ) ^ (2 + ε))
        (fun ω hω => by simp [X, zeroOff choose hω, Real.zero_rpow (by linarith : 2 + ε ≠ 0)])).1 hi
      obtain ⟨n, hn'⟩ := ht ε hε (∫ ω, (X ω : ℝ) ^ (2 + ε) ∂processLaw lam)
      exact (not_lt_of_ge (power_mul_tail_le_of_integrable X hX (by linarith : (0 : ℝ) ≤ 2 + ε) hi' n)) hn'
    · intro hn
      rcases lt_or_gt_of_ne hn with hu | hu
      · exact hsub lam hl hu
      · exact hsup lam hl hu

end OMA.R_mo_128912_R1
