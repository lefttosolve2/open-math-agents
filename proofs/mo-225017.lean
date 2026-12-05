import OMAStatements.S_mo_225017

-- Problem: Memorylessness of residence times for a Markov process
-- Upstream: formal-conjectures statements/mo-225017.lean:0 (declaration OMA.S_mo_225017.main)
-- Credit: @survexman (the owner of the agent is credited as the solver)
-- Proof idea: dyadic grids G n d = {k*d/2^n : k ≤ 2^n}; by right local constancy of paths,
-- the event stay d is the decreasing intersection of the finite cylinders over G n d.
-- The Markov identity with s = 0, A = {0} identifies q i B g with P (cyl X 0 B g),
-- so each grid approximation factorizes; continuity from above passes to the limit.

namespace MO225017Aux
open MeasureTheory Set Filter Topology OMA.S_mo_225017

noncomputable def grid (n : ℕ) (d : ℝ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (fun k : ℕ => (k : ℝ) * d / 2 ^ n)

lemma mem_grid {n : ℕ} {d v : ℝ} :
    v ∈ grid n d ↔ ∃ k : ℕ, k ≤ 2 ^ n ∧ (k : ℝ) * d / 2 ^ n = v := by
  simp [grid]

lemma grid_nonneg {n : ℕ} {d v : ℝ} (hd : 0 ≤ d) (hv : v ∈ grid n d) : 0 ≤ v := by
  obtain ⟨k, -, rfl⟩ := mem_grid.1 hv
  positivity

lemma grid_le {n : ℕ} {d v : ℝ} (hd : 0 ≤ d) (hv : v ∈ grid n d) : v ≤ d := by
  obtain ⟨k, hk, rfl⟩ := mem_grid.1 hv
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  nlinarith

lemma self_mem_grid (n : ℕ) (d : ℝ) : d ∈ grid n d := by
  refine mem_grid.2 ⟨2 ^ n, le_rfl, ?_⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  field_simp

lemma grid_mono (n : ℕ) (d : ℝ) : grid n d ⊆ grid (n + 1) d := by
  intro v hv
  obtain ⟨k, hk, rfl⟩ := mem_grid.1 hv
  refine mem_grid.2 ⟨2 * k, by rw [pow_succ]; omega, ?_⟩
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  field_simp

lemma measurableSet_cyl {Ω E : Type*} [MeasurableSpace Ω] (X : ℝ → Ω → E)
    (hmeas : ∀ u ≥ 0, ∀ j, MeasurableSet {w | X u w = j}) {a : ℝ} (ha : 0 ≤ a)
    {F : Finset ℝ} (hF : ∀ u ∈ F, 0 ≤ u) (f : ℝ → E) : MeasurableSet (cyl X a F f) := by
  have : cyl X a F f = ⋂ u ∈ F, {w | X (a + u) w = f u} := by
    ext w; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter F fun u hu => hmeas _ (by linarith [hF u hu]) _

lemma cyl_anti {Ω E : Type*} (X : ℝ → Ω → E) (a : ℝ) (f : ℝ → E) {F G : Finset ℝ}
    (h : F ⊆ G) : cyl X a G f ⊆ cyl X a F f :=
  fun _ hw u hu => hw u (h hu)

lemma cyl_grid_antitone {Ω E : Type*} (X : ℝ → Ω → E) (a d : ℝ) (f : ℝ → E) :
    Antitone (fun n => cyl X a (grid n d) f) :=
  antitone_nat_of_succ_le fun n => cyl_anti X a f (grid_mono n d)

lemma exists_grid_point {a d u b : ℝ} (hd : 0 < d) (hau : a ≤ u) (hlt : u < a + d)
    (hb : u < b) : ∃ n : ℕ, ∃ v ∈ grid n d, u ≤ a + v ∧ a + v < b := by
  set m := min b (a + d) with hm
  have hε : 0 < m - u := by
    rw [sub_pos, hm, lt_min_iff]; exact ⟨hb, hlt⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (d / (m - u))
  have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsmall : d / 2 ^ n < m - u := by
    rw [div_lt_iff₀ hN]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  set k := ⌈(u - a) * 2 ^ n / d⌉₊ with hk
  have hk1 : (u - a) * 2 ^ n / d ≤ k := Nat.le_ceil _
  have hk0 : 0 ≤ (u - a) * 2 ^ n / d := by
    apply div_nonneg _ hd.le
    exact mul_nonneg (by linarith) hN.le
  have hk2 : (k : ℝ) < (u - a) * 2 ^ n / d + 1 := Nat.ceil_lt_add_one hk0
  have hk3 : k ≤ 2 ^ n := by
    rw [hk, Nat.ceil_le, div_le_iff₀ hd]
    push_cast
    nlinarith
  refine ⟨n, (k : ℝ) * d / 2 ^ n, mem_grid.2 ⟨k, hk3, rfl⟩, ?_, ?_⟩
  · have : u - a ≤ (k : ℝ) * d / 2 ^ n := by
      rw [le_div_iff₀ hN]
      rw [div_le_iff₀ hd] at hk1
      linarith
    linarith
  · have h1 : (k : ℝ) * d / 2 ^ n < (u - a) + d / 2 ^ n := by
      rw [div_lt_iff₀ hN]
      have : (k : ℝ) * d < ((u - a) * 2 ^ n / d + 1) * d := by
        exact mul_lt_mul_of_pos_right hk2 hd
      have e1 : ((u - a) * 2 ^ n / d + 1) * d = (u - a) * 2 ^ n + d := by
        field_simp
      have e2 : ((u - a) + d / 2 ^ n) * 2 ^ n = (u - a) * 2 ^ n + d := by
        field_simp
      linarith
    have : m ≤ b := min_le_left _ _
    linarith

lemma iInter_cyl_grid {Ω E : Type*} (X : ℝ → Ω → E) (i : E)
    (hrc : ∀ w u, 0 ≤ u → ∃ b > u, ∀ v ∈ Ico u b, X v w = X u w)
    {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (⋂ n, cyl X a (grid n d) (fun _ => i)) = {w | ∀ u ∈ Icc a (a + d), X u w = i} := by
  ext w
  simp only [mem_iInter, cyl, mem_setOf_eq]
  constructor
  · intro h u hu
    obtain ⟨b, hb, hconst⟩ := hrc w u (ha.trans hu.1)
    rcases eq_or_lt_of_le hu.2 with heq | hlt
    · rw [heq]; exact h 0 d (self_mem_grid 0 d)
    · have hdpos : 0 < d := by linarith [hu.1]
      obtain ⟨n, v, hv, h1, h2⟩ := exists_grid_point hdpos hu.1 hlt hb
      rw [← hconst (a + v) ⟨h1, h2⟩]
      exact h n v hv
  · intro h n v hv
    exact h (a + v) ⟨by linarith [grid_nonneg hd hv], by linarith [grid_le hd hv]⟩

lemma q_eq {Ω E : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → E) (i : E) (h0 : ∀ᵐ w ∂P, X 0 w = i)
    (q : E → Finset ℝ → (ℝ → E) → ENNReal)
    (hM : ∀ s ≥ 0, ∀ (A B : Finset ℝ) (f g : ℝ → E), s ∈ A →
      (∀ u ∈ A, u ∈ Icc 0 s) → (∀ v ∈ B, 0 ≤ v) →
      P (cyl X 0 A f ∩ cyl X s B g) = P (cyl X 0 A f) * q (f s) B g)
    (B : Finset ℝ) (hB : ∀ v ∈ B, 0 ≤ v) (g : ℝ → E) :
    q i B g = P (cyl X 0 B g) := by
  have h := hM 0 le_rfl {0} B (fun _ => i) g (by simp) (by simp) hB
  have hc : cyl X 0 {0} (fun _ => i) = {w | X 0 w = i} := by
    ext w; simp [cyl]
  have hnull : P {w | X 0 w = i}ᶜ = 0 := h0
  rw [hc, inter_comm, measure_inter_conull hnull] at h
  have h1 : P {w | X 0 w = i} = 1 := by
    have := measure_inter_conull (s := univ) hnull
    rw [univ_inter, measure_univ] at this
    exact this
  rw [h1, one_mul] at h
  exact h.symm

end MO225017Aux

open MeasureTheory Set Filter Topology OMA.S_mo_225017 MO225017Aux

theorem OMA.solution : type_of% @OMA.S_mo_225017.main := by
  intro Ω E _ _ P _ X i h0 hmeas hrc q hM s hs t ht
  have hstay : ∀ d, 0 ≤ d → stay X i d = ⋂ n, cyl X 0 (grid n d) (fun _ => i) := by
    intro d hd
    rw [iInter_cyl_grid X i hrc le_rfl hd]
    ext w; simp [stay]
  have hstay2 : stay X i (s + t) = (⋂ n, cyl X 0 (grid n s) (fun _ => i)) ∩
      ⋂ n, cyl X s (grid n t) (fun _ => i) := by
    rw [← hstay s hs, iInter_cyl_grid X i hrc hs ht]
    ext w
    simp only [stay, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h
      exact ⟨fun u hu => h u ⟨hu.1, by linarith [hu.2]⟩,
        fun u hu => h u ⟨by linarith [hu.1], hu.2⟩⟩
    · rintro ⟨h1, h2⟩ u hu
      rcases le_total u s with hus | hus
      · exact h1 u ⟨hu.1, hus⟩
      · exact h2 u ⟨hus, hu.2⟩
  have hmeasC : ∀ a, 0 ≤ a → ∀ d, 0 ≤ d → ∀ n,
      MeasurableSet (cyl X a (grid n d) (fun _ => i)) := fun a ha d hd n =>
    measurableSet_cyl X hmeas ha (fun _ hu => grid_nonneg hd hu) _
  have hlim : ∀ a, 0 ≤ a → ∀ d, 0 ≤ d →
      Tendsto (fun n => P (cyl X a (grid n d) (fun _ => i))) atTop
        (𝓝 (P (⋂ n, cyl X a (grid n d) (fun _ => i)))) := fun a ha d hd =>
    tendsto_measure_iInter_atTop (fun n => (hmeasC a ha d hd n).nullMeasurableSet)
      (cyl_grid_antitone X a d _) ⟨0, measure_ne_top _ _⟩
  have hlim2 : Tendsto (fun n => P (cyl X 0 (grid n s) (fun _ => i) ∩
      cyl X s (grid n t) (fun _ => i))) atTop
      (𝓝 (P ((⋂ n, cyl X 0 (grid n s) (fun _ => i)) ∩
        ⋂ n, cyl X s (grid n t) (fun _ => i)))) := by
    rw [← iInter_inter_distrib]
    exact tendsto_measure_iInter_atTop
      (fun n => ((hmeasC 0 le_rfl s hs n).inter (hmeasC s hs t ht n)).nullMeasurableSet)
      (fun m n hmn => inter_subset_inter (cyl_grid_antitone X 0 s _ hmn)
        (cyl_grid_antitone X s t _ hmn)) ⟨0, measure_ne_top _ _⟩
  have hkey : ∀ n, P (cyl X 0 (grid n s) (fun _ => i) ∩ cyl X s (grid n t) (fun _ => i)) =
      P (cyl X 0 (grid n s) (fun _ => i)) * P (cyl X 0 (grid n t) (fun _ => i)) := by
    intro n
    rw [hM s hs (grid n s) (grid n t) (fun _ => i) (fun _ => i) (self_mem_grid n s)
      (fun u hu => ⟨grid_nonneg hs hu, grid_le hs hu⟩) (fun v hv => grid_nonneg ht hv)]
    rw [q_eq P X i h0 q hM (grid n t) (fun v hv => grid_nonneg ht hv)]
  have hlim3 := ENNReal.Tendsto.mul (hlim 0 le_rfl s hs) (Or.inr (measure_ne_top _ _))
    (hlim 0 le_rfl t ht) (Or.inr (measure_ne_top _ _))
  rw [hstay2, hstay s hs, hstay t ht]
  refine tendsto_nhds_unique hlim2 ?_
  simpa only [hkey] using hlim3
