import OMAStatements.S_mo_479673

open MeasureTheory

namespace OMA.Doob

theorem hit_none {Ω : Type} (u : ℕ → Ω → ℝ) (s : Set ℝ) (n m : ℕ) (ω : Ω)
    (h : ∀ j, n ≤ j → j ≤ m → u j ω ∉ s) : hittingBtwn u s n m ω = m := by
  simp only [hittingBtwn]
  rw [if_neg]
  rintro ⟨j, ⟨h1, h2⟩, h3⟩
  exact h j h1 h2 h3

theorem hit_first {Ω : Type} (u : ℕ → Ω → ℝ) (s : Set ℝ) (n m i : ℕ) (ω : Ω)
    (hin : n ≤ i) (him : i ≤ m) (his : u i ω ∈ s)
    (h : ∀ j, n ≤ j → j < i → u j ω ∉ s) : hittingBtwn u s n m ω = i := by
  apply le_antisymm (hittingBtwn_le_of_mem hin him his)
  by_contra hlt
  rw [not_le] at hlt
  have hex : ∃ j ∈ Set.Icc n m, u j ω ∈ s := ⟨i, ⟨hin, him⟩, his⟩
  exact h _ (le_hittingBtwn (hin.trans him) ω) hlt (hittingBtwn_mem_set hex)

theorem up_one {Ω : Type} (a b : ℝ) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    upperCrossingTime a b f N 1 ω =
      hittingBtwn f (Set.Ici b) (hittingBtwn f (Set.Iic a) 0 N ω) N ω := rfl

theorem up_two {Ω : Type} (a b : ℝ) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    upperCrossingTime a b f N 2 ω =
      hittingBtwn f (Set.Ici b)
        (hittingBtwn f (Set.Iic a) (upperCrossingTime a b f N 1 ω) N ω) N ω := rfl

theorem ub_zero {Ω : Type} (a b : ℝ) (hab : a < b) (f : ℕ → Ω → ℝ) (N : ℕ) (hN : 0 < N) (ω : Ω)
    (h : upperCrossingTime a b f N 1 ω = N) : upcrossingsBefore a b f N ω = 0 := by
  by_contra hne
  have h1 : 1 ≤ upcrossingsBefore a b f N ω := Nat.one_le_iff_ne_zero.mpr hne
  have h2 := upperCrossingTime_lt_of_le_upcrossingsBefore hN hab h1
  omega

theorem ub_one {Ω : Type} (a b : ℝ) (hab : a < b) (f : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω)
    (h1 : upperCrossingTime a b f N 1 ω < N)
    (h2 : upperCrossingTime a b f N 2 ω = N) : upcrossingsBefore a b f N ω = 1 := by
  apply le_antisymm
  · by_contra hne
    have h3 : 2 ≤ upcrossingsBefore a b f N ω := by omega
    have h4 := upperCrossingTime_lt_of_le_upcrossingsBefore (by omega) hab h3
    omega
  · exact le_csSup (upperCrossingTime_lt_bddAbove hab) h1

theorem e_one {Ω : Type} (a : ℝ) (f : ℕ → Ω → ℝ) (ω : Ω)
    (h0 : a < f 0 ω) (h1 : f 1 ω = a) : hittingBtwn f (Set.Iic a) 0 3 ω = 1 := by
  apply hit_first _ _ _ _ _ _ (by norm_num) (by norm_num)
  · simp [h1]
  · intro j _ hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Set.mem_Iic, not_le]
    exact h0

theorem pathA {Ω : Type} (a b : ℝ) (hab : a < b) (f : ℕ → Ω → ℝ) (ω : Ω)
    (h0 : a < f 0 ω) (h1 : f 1 ω = a) (h2 : f 2 ω = b) (h3 : f 3 ω = b) :
    upcrossingsBefore a b f 3 ω = 1 := by
  have u1 : upperCrossingTime a b f 3 1 ω = 2 := by
    rw [up_one, e_one a f ω h0 h1]
    apply hit_first _ _ _ _ _ _ (by norm_num) (by norm_num)
    · simp [h2]
    · intro j hj1 hj2
      have hj : j = 1 := by omega
      subst hj
      simp only [Set.mem_Ici, not_le, h1]
      exact hab
  have u2 : upperCrossingTime a b f 3 2 ω = 3 := by
    rw [up_two, u1]
    have e2 : hittingBtwn f (Set.Iic a) 2 3 ω = 3 := by
      apply hit_none
      intro j hj1 hj2
      have hj : j = 2 ∨ j = 3 := by omega
      rcases hj with rfl | rfl
      · simp only [Set.mem_Iic, not_le, h2]
        exact hab
      · simp only [Set.mem_Iic, not_le, h3]
        exact hab
    rw [e2]
    exact hittingBtwn_of_le le_rfl
  exact ub_one a b hab f 3 ω (by rw [u1]; norm_num) u2

theorem pathB {Ω : Type} (a b : ℝ) (hab : a < b) (f : ℕ → Ω → ℝ) (ω : Ω)
    (h0 : a < f 0 ω) (h1 : f 1 ω = a) (h2 : f 2 ω < b) (h3 : f 3 ω < b) :
    upcrossingsBefore a b f 3 ω = 0 := by
  apply ub_zero a b hab f 3 (by norm_num)
  rw [up_one, e_one a f ω h0 h1]
  apply hit_none
  intro j hj1 hj2
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl
  · simp only [Set.mem_Ici, not_le, h1]
    exact hab
  · simp only [Set.mem_Ici, not_le]
    exact h2
  · simp only [Set.mem_Ici, not_le]
    exact h3

theorem pathC {Ω : Type} (a b : ℝ) (hab : a < b) (f : ℕ → Ω → ℝ) (ω : Ω)
    (h : ∀ j, j ≤ 3 → a < f j ω) :
    upcrossingsBefore a b f 3 ω = 0 := by
  apply ub_zero a b hab f 3 (by norm_num)
  have e : hittingBtwn f (Set.Iic a) 0 3 ω = 3 := by
    apply hit_none
    intro j _ hj2
    simp only [Set.mem_Iic, not_le]
    exact h j hj2
  rw [up_one, e]
  exact hittingBtwn_of_le le_rfl


def g : Fin 4 → Bool := ![true, true, false, false]

noncomputable def X (a b : ℝ) : ℕ → Fin 4 → ℝ
  | 0 => fun _ => (a + b) / 2
  | 1 => fun ω => if g ω then a else b
  | _ + 2 => ![b, 2 * a - b, b, b]

theorem X0 (a b : ℝ) : X a b 0 = fun _ => (a + b) / 2 := rfl
theorem X1 (a b : ℝ) : X a b 1 = fun ω => if g ω then a else b := rfl
theorem X2 (a b : ℝ) : X a b 2 = ![b, 2 * a - b, b, b] := rfl
theorem X3 (a b : ℝ) : X a b 3 = ![b, 2 * a - b, b, b] := rfl

noncomputable def mu : Measure (Fin 4) := (4 : ENNReal)⁻¹ • Measure.count

instance mu_prob : IsProbabilityMeasure mu := by
  constructor
  rw [mu, Measure.smul_apply, Measure.count_univ]
  simp
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem mu_real (x : Fin 4) : mu.real {x} = 1 / 4 := by
  simp [mu, Measure.real, Measure.smul_apply]

theorem int4 (F : Fin 4 → ℝ) : ∫ ω, F ω ∂mu = (F 0 + F 1 + F 2 + F 3) / 4 := by
  rw [integral_countable Integrable.of_finite, tsum_fintype, Fin.sum_univ_four]
  simp only [mu_real, smul_eq_mul]
  ring

def seq : ℕ → MeasurableSpace (Fin 4)
  | 0 => ⊥
  | 1 => MeasurableSpace.comap g inferInstance
  | _ + 2 => inferInstance

theorem seq_le (i : ℕ) : seq i ≤ (inferInstance : MeasurableSpace (Fin 4)) :=
  fun _ _ => MeasurableSet.of_discrete

theorem seq_mono : Monotone seq := by
  intro i j hij
  match i, j, hij with
  | 0, _, _ => exact bot_le
  | 1, 0, h => omega
  | 1, 1, _ => exact le_rfl
  | 1, _ + 2, _ => exact seq_le 1
  | _ + 2, 0, h => omega
  | _ + 2, 1, h => omega
  | _ + 2, _ + 2, _ => exact le_rfl

def filt : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)) := ⟨seq, seq_mono, seq_le⟩

theorem X_meas (a b : ℝ) (i : ℕ) : StronglyMeasurable[seq i] (X a b i) := by
  match i with
  | 0 => exact stronglyMeasurable_const
  | 1 =>
    have h : @Measurable _ _ (seq 1) _ (X a b 1) :=
      (Measurable.of_discrete (f := fun t : Bool => if t then a else b)).comp (comap_measurable g)
    exact h.stronglyMeasurable
  | k + 2 =>
    have h : Measurable (X a b (k + 2)) := Measurable.of_discrete
    exact h.stronglyMeasurable

theorem X_int (a b : ℝ) (i : ℕ) : Integrable (X a b i) mu := Integrable.of_finite

theorem X_mart (a b : ℝ) : Martingale (X a b) filt mu := by
  apply martingale_nat
  · exact X_meas a b
  · exact X_int a b
  · intro i
    match i with
    | 0 =>
      show X a b 0 =ᵐ[mu] mu[X a b 1 | ⊥]
      rw [condExp_bot]
      apply Filter.EventuallyEq.of_eq
      funext ω
      rw [int4]
      simp [X0, X1, g]
      ring
    | 1 =>
      show X a b 1 =ᵐ[mu] mu[X a b 2 | MeasurableSpace.comap g inferInstance]
      apply ae_eq_condExp_of_forall_setIntegral_eq (seq_le 1) (X_int a b 2)
      · intro s _ _
        exact (X_int a b 1).integrableOn
      · intro s hs _
        obtain ⟨t, -, rfl⟩ := hs
        rw [← integral_indicator MeasurableSet.of_discrete,
          ← integral_indicator MeasurableSet.of_discrete, int4, int4]
        by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;>
          simp [X1, X2, g, h1, h2] <;> ring
      · exact (X_meas a b 1).aestronglyMeasurable
    | k + 2 =>
      show X a b (k + 2) =ᵐ[mu] mu[X a b (k + 2) | (inferInstance : MeasurableSpace (Fin 4))]
      rw [condExp_of_stronglyMeasurable le_rfl (Measurable.of_discrete.stronglyMeasurable)
        (X_int a b (k + 2))]

theorem U0 (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 0 = 1 :=
  pathA a b hab _ 0 (by simp only [X0]; linarith) (by simp [X1, g]) (by simp [X2]) (by simp [X3])

theorem U1 (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 1 = 0 :=
  pathB a b hab _ 1 (by simp only [X0]; linarith) (by simp [X1, g])
    (by simp [X2]; linarith) (by simp [X3]; linarith)

theorem U2 (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 2 = 0 := by
  apply pathC a b hab
  intro j hj
  interval_cases j
  · simp only [X0]; linarith
  · simp [X1, g]; exact hab
  · simp [X2]; exact hab
  · simp [X3]; exact hab

theorem U3 (a b : ℝ) (hab : a < b) : upcrossingsBefore a b (X a b) 3 3 = 0 := by
  apply pathC a b hab
  intro j hj
  interval_cases j
  · simp only [X0]; linarith
  · simp [X1, g]; exact hab
  · simp [X2]; exact hab
  · simp [X3]; exact hab

end OMA.Doob

theorem OMA.solution : type_of% @OMA.S_mo_479673.main := by
  intro a b hab
  have hU : ∫ ω, (upcrossingsBefore a b (OMA.Doob.X a b) 3 ω : ℝ) ∂OMA.Doob.mu = 1 / 4 := by
    rw [OMA.Doob.int4, OMA.Doob.U0 a b hab, OMA.Doob.U1 a b hab, OMA.Doob.U2 a b hab,
      OMA.Doob.U3 a b hab]
    norm_num
  refine ⟨Fin 4, inferInstance, OMA.Doob.mu, OMA.Doob.mu_prob, OMA.Doob.filt, OMA.Doob.X a b, 3,
    OMA.Doob.X_mart a b, ?_, ?_, ?_⟩
  · intro ω
    simp only [OMA.Doob.X0]
    constructor <;> linarith
  · rw [hU]
    norm_num
  · rw [hU, OMA.Doob.int4]
    simp only [OMA.Doob.X3]
    have e1 : max (a - b) 0 = 0 := max_eq_right (by linarith)
    have e2 : max (a - (2 * a - b)) 0 = b - a := by
      rw [max_eq_left (by linarith)]
      ring
    simp [e1, e2]
    ring
