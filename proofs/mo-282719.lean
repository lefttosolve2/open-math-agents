import OMAStatements.S_mo_282719
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter Topology

namespace OMA.X181w4b

noncomputable section

open OMA.S_mo_282719

def rho (x : X) : ℝ × ℝ := (x.1.1 / x.2, x.1.2 / x.2)

def cone (E : Set (ℝ × ℝ)) : Set X := {x | x.2 ≠ 0 ∧ rho x ∈ E}

def ind (s : Set X) : X → ℂ := s.indicator (fun _ => (1 : ℂ))

def box (R t : ℝ) : Set (ℝ × ℝ) := {p | |p.1 + t| < R ∧ |p.2| < R}

def U (R : ℝ) : ℕ → Set (ℝ × ℝ)
  | 0 => ∅
  | n + 1 => U R n ∪ box R (2 * R * n)

def gt (t : ℝ) : G := ⟨(((1, 0), (0, 1)), (t, 0)), by norm_num⟩

theorem measurable_rho : Measurable rho := by
  unfold rho; fun_prop

theorem measurableSet_cone {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) : MeasurableSet (cone E) := by
  have : cone E = {x : X | x.2 ≠ 0} ∩ rho ⁻¹' E := rfl
  rw [this]
  refine MeasurableSet.inter ?_ (measurable_rho hE)
  exact (measurableSet_singleton (0:ℝ)).compl.preimage measurable_snd

theorem measurableSet_box (R t : ℝ) : MeasurableSet (box R t) := by
  have : box R t = {p : ℝ × ℝ | |p.1 + t| < R} ∩ {p | |p.2| < R} := rfl
  rw [this]
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (measurableSet_lt (by fun_prop) measurable_const)

theorem measurableSet_U (R : ℝ) (n : ℕ) : MeasurableSet (U R n) := by
  induction n with
  | zero => exact MeasurableSet.empty
  | succ n ih => exact ih.union (measurableSet_box _ _)

theorem cone_smul (E : Set (ℝ × ℝ)) (r : ℝ) (hr : r ≠ 0) (x : X) :
    r • x ∈ cone E ↔ x ∈ cone E := by
  simp only [cone, rho, Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_div_mul_left _ _ hr, ne_eq, mul_eq_zero, hr, false_or]

theorem ind_smul (E : Set (ℝ × ℝ)) (r : ℝ) (hr : r ≠ 0) (x : X) :
    ind (cone E) (r • x) = ind (cone E) x := by
  unfold ind
  by_cases hx : x ∈ cone E
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((cone_smul E r hr x).2 hx)]
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (fun h => hx ((cone_smul E r hr x).1 h))]

theorem projL2_ind (μ : Measure X) [IsFiniteMeasure μ] {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) : ProjectiveL2 μ (ind (cone E)) :=
  ⟨fun r hr x => ind_smul E r hr x,
    memLp_indicator_const 2 (measurableSet_cone hE) (1 : ℂ) (Or.inr (measure_ne_top μ _))⟩

theorem projL2_one (μ : Measure X) [IsFiniteMeasure μ] : ProjectiveL2 μ (fun _ => 1) :=
  ⟨fun _ _ _ => rfl, memLp_const 1⟩

theorem projL2_sub (μ : Measure X) {f h : X → ℂ} (hf : ProjectiveL2 μ f)
    (hh : ProjectiveL2 μ h) : ProjectiveL2 μ (f - h) :=
  ⟨fun r hr x => by simp only [Pi.sub_apply, hf.1 r hr x, hh.1 r hr x], hf.2.sub hh.2⟩

theorem norm_ind_sq (s : Set X) (x : X) : ‖ind s x‖ ^ 2 = s.indicator 1 x := by
  unfold ind
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

theorem norm_one_sub_ind_sq (s : Set X) (x : X) :
    ‖(((fun _ => (1 : ℂ)) - ind s : X → ℂ) x)‖ ^ 2 = sᶜ.indicator 1 x := by
  unfold ind
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx, hx]
  · simp [Set.indicator_of_notMem hx, hx]

theorem integral_ind_le (μ : Measure X) [IsFiniteMeasure μ] {s : Set X} (hs : MeasurableSet s) :
    ∫ x, ‖ind s x‖ ^ 2 ∂μ ≤ μ.real Set.univ := by
  simp_rw [norm_ind_sq]
  rw [integral_indicator_one hs]
  exact measureReal_mono (Set.subset_univ _)

theorem integral_one_sub_ind (μ : Measure X) [IsFiniteMeasure μ] {s : Set X}
    (hs : MeasurableSet s) :
    ∫ x, ‖(((fun _ => (1 : ℂ)) - ind s : X → ℂ) x)‖ ^ 2 ∂μ = μ.real sᶜ := by
  simp_rw [norm_one_sub_ind_sq]
  rw [integral_indicator_one hs.compl]

theorem box_shift (R t : ℝ) : {p : ℝ × ℝ | (p.1 + t, p.2) ∈ box R 0} = box R t := by
  ext p; simp [box]

theorem ind_comp_act (E : Set (ℝ × ℝ)) (t : ℝ) :
    ind (cone E) ∘ act (gt t) = ind (cone {p : ℝ × ℝ | (p.1 + t, p.2) ∈ E}) := by
  funext x
  have key : act (gt t) x ∈ cone E ↔ x ∈ cone {p : ℝ × ℝ | (p.1 + t, p.2) ∈ E} := by
    simp only [cone, rho, act, gt, Set.mem_ofPred_eq, one_mul, zero_mul, add_zero, zero_add]
    have e : x.2 ≠ 0 → (x.1.1 + t * x.2) / x.2 = x.1.1 / x.2 + t := fun h => by field_simp
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [e h1] at h2; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [e h1]; exact h2⟩
  unfold ind
  simp only [Function.comp]
  by_cases hx : x ∈ cone {p : ℝ × ℝ | (p.1 + t, p.2) ∈ E}
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (key.2 hx)]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (key.1 h))]

theorem U_mem (R : ℝ) (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ U R n) :
    ∃ k : ℕ, k < n ∧ |p.1 + 2 * R * k| < R := by
  induction n with
  | zero => simp [U] at hp
  | succ n ih =>
    rcases hp with hp | hp
    · obtain ⟨k, hk, h⟩ := ih hp
      exact ⟨k, by omega, h⟩
    · exact ⟨n, by omega, hp.1⟩

theorem U_disj (R : ℝ) (hR : 0 < R) (n : ℕ) : Disjoint (U R n) (box R (2 * R * n)) := by
  rw [Set.disjoint_left]
  intro p hp hb
  obtain ⟨k, hk, h⟩ := U_mem R n p hp
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have h1 := abs_lt.mp h
  have h2 := abs_lt.mp hb.1
  nlinarith

theorem cone_union (E F : Set (ℝ × ℝ)) : cone (E ∪ F) = cone E ∪ cone F := by
  ext x; simp only [cone, Set.mem_union, Set.mem_ofPred_eq]; tauto

theorem cone_disj {E F : Set (ℝ × ℝ)} (h : Disjoint E F) : Disjoint (cone E) (cone F) := by
  rw [Set.disjoint_left]
  intro x hx hy
  exact Set.disjoint_left.mp h hx.2 hy.2

theorem ind_U_succ (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ind (cone (U R (n + 1))) - ind (cone (box R (2 * R * n))) = ind (cone (U R n)) := by
  have : U R (n + 1) = U R n ∪ box R (2 * R * n) := rfl
  rw [this, cone_union]
  unfold ind
  rw [Set.indicator_union_of_disjoint (cone_disj (U_disj R hR n))]
  exact add_sub_cancel_right _ _

theorem ind_U_zero (R : ℝ) : ind (cone (U R 0)) = 0 := by
  funext x
  simp [ind, cone, U]

theorem small_rest (μ : Measure X) [IsFiniteMeasure μ] (hz : ∀ᵐ x ∂μ, x.2 ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) : ∃ R : ℝ, 0 < R ∧ μ.real (cone (box R 0))ᶜ < δ := by
  set s : ℕ → Set X := fun n => (cone (box ((n : ℝ) + 1) 0))ᶜ with hs
  have hmeas : ∀ n, NullMeasurableSet (s n) μ := fun n =>
    ((measurableSet_cone (measurableSet_box _ _)).compl).nullMeasurableSet
  have hanti : Antitone s := by
    intro m n hmn x hx hx'
    apply hx
    obtain ⟨h1, h2, h3⟩ := hx'
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact ⟨h1, lt_of_lt_of_le h2 (by linarith), lt_of_lt_of_le h3 (by linarith)⟩
  have hinter : μ (⋂ n, s n) = 0 := by
    apply measure_mono_null _ (ae_iff.mp hz)
    intro x hx
    simp only [Set.mem_ofPred_eq, not_not]
    by_contra h0
    set a := |(rho x).1| with ha
    set b := |(rho x).2| with hb
    obtain ⟨n, hn⟩ := exists_nat_gt (max a b)
    have := Set.mem_iInter.mp hx n
    apply this
    refine ⟨h0, ?_, ?_⟩
    · simp only [add_zero]
      linarith [le_max_left a b]
    · linarith [le_max_right a b]
  have ht := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top μ _⟩
  rw [hinter] at ht
  have hev := (tendsto_order.1 ht).2 (ENNReal.ofReal δ) (by simpa using hδ)
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  exact ENNReal.toReal_lt_of_lt_ofReal hn

theorem triv_of_fix {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : G → V →L[ℂ] V) (hA : Irred A) (D : Set G) (hD : Dense D) (v : V) (hv : v ≠ 0)
    (hfix : ∀ d ∈ D, A d v = v) : ∀ g w, A g w = w := by
  have hall : ∀ g, A g v = v := by
    have := Continuous.ext_on hD (hA.1 v) continuous_const hfix
    exact fun g => congrFun this g
  have hW := hA.2 (ℂ ∙ v) (Submodule.closed_of_finiteDimensional _) (by
    intro g w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hall g]
    exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v))
  rcases hW with hW | hW
  · exfalso
    have : v ∈ (ℂ ∙ v) := Submodule.mem_span_singleton_self v
    rw [hW, Submodule.mem_bot] at this
    exact hv this
  · intro g w
    have : w ∈ (ℂ ∙ v) := by rw [hW]; exact Submodule.mem_top
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp this
    rw [map_smul, hall g]

theorem T_zero (μ : Measure X) [IsFiniteMeasure μ] {I : Type} [MeasurableSpace I]
    (ν : Measure I) {V : I → Type} (T : (X → ℂ) → ∀ i, V i)
    [∀ i, NormedAddCommGroup (V i)]
    (hadd : ∀ f h, ProjectiveL2 μ f → ProjectiveL2 μ h →
      ∀ᵐ i ∂ν, T (f - h) i = T f i - T h i) :
    ∀ᵐ i ∂ν, T 0 i = 0 := by
  have h0 : ProjectiveL2 μ (0 : X → ℂ) := ⟨fun _ _ _ => rfl, MemLp.zero⟩
  filter_upwards [hadd 0 0 h0 h0] with i hi
  simpa only [sub_self] using hi

theorem part_one (μ : Measure X) [IsFiniteMeasure μ] (hz : ∀ᵐ x ∂μ, x.2 ≠ 0)
    {I : Type} [MeasurableSpace I] (ν : Measure I)
    {V : I → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
    (A : ∀ i, G → V i →L[ℂ] V i) (T : (X → ℂ) → ∀ i, V i) (C : ℝ)
    (hirr : ∀ᵐ i ∂ν, Irred (A i))
    (hbd : ∀ f, ProjectiveL2 μ f → Integrable (fun i => ‖T f i‖ ^ 2) ν ∧
      (∫ i, ‖T f i‖ ^ 2 ∂ν) ≤ C * ∫ x, ‖f x‖ ^ 2 ∂μ)
    (hadd : ∀ f h, ProjectiveL2 μ f → ProjectiveL2 μ h →
      ∀ᵐ i ∂ν, T (f - h) i = T f i - T h i)
    (hint : ∀ g f, ProjectiveL2 μ f → ProjectiveL2 μ (f ∘ act g) →
      ∀ᵐ i ∂ν, T (f ∘ act g) i = A i g (T f i)) :
    ∀ᵐ i ∂ν, T (fun _ => 1) i = 0 := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense G
  have := hDc.to_subtype
  have hfix : ∀ᵐ i ∂ν, ∀ d : D, T (fun _ => 1) i = A i d (T (fun _ => 1) i) := by
    rw [ae_all_iff]
    intro d
    exact hint d (fun _ => 1) (projL2_one μ) (projL2_one μ)
  have hP : ∀ᵐ i ∂ν, T (fun _ => 1) i ≠ 0 → ∀ g w, A i g w = w := by
    filter_upwards [hirr, hfix] with i hi hf hne
    exact triv_of_fix (A i) hi D hD _ hne (fun d hd => (hf ⟨d, hd⟩).symm)
  have hS : ∀ R : ℝ, 0 < R → ∀ n : ℕ, ∀ᵐ i ∂ν, (∀ g w, A i g w = w) →
      T (ind (cone (U R n))) i = (n : ℂ) • T (ind (cone (box R 0))) i := by
    intro R hR n
    induction n with
    | zero =>
      filter_upwards [T_zero μ ν T hadd] with i hi _
      rw [ind_U_zero, hi]
      simp
    | succ n ih =>
      have hg := hint (gt (2 * R * n)) (ind (cone (box R 0)))
        (projL2_ind μ (measurableSet_box _ _))
        (by rw [ind_comp_act, box_shift]; exact projL2_ind μ (measurableSet_box _ _))
      have ha := hadd (ind (cone (U R (n + 1)))) (ind (cone (box R (2 * R * n))))
        (projL2_ind μ (measurableSet_U _ _)) (projL2_ind μ (measurableSet_box _ _))
      filter_upwards [ih, hg, ha] with i h1 h2 h3 htriv
      rw [ind_U_succ R hR n] at h3
      rw [ind_comp_act, box_shift, htriv] at h2
      rw [h2, h1 htriv, eq_sub_iff_add_eq] at h3
      rw [← h3]
      push_cast
      rw [add_smul, one_smul]
  set f1 : X → ℂ := fun _ => 1 with hf1
  set M := μ.real Set.univ with hM
  set K := |C| with hK
  have hK0 : 0 ≤ K := abs_nonneg C
  have hM0 : 0 ≤ M := measureReal_nonneg
  have hest : ∀ R : ℝ, 0 < R → ∀ N : ℕ, 0 < N →
      ∫ i, ‖T f1 i‖ ^ 2 ∂ν ≤
        2 / (N : ℝ) ^ 2 * (K * M) + 2 * (K * μ.real (cone (box R 0))ᶜ) := by
    intro R hR N hN
    have hB := projL2_ind μ (measurableSet_box R 0)
    have hSN := projL2_ind μ (measurableSet_U R N)
    have hrest := projL2_sub μ (projL2_one μ) hB
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hpt : ∀ᵐ i ∂ν, ‖T f1 i‖ ^ 2 ≤
        2 / (N : ℝ) ^ 2 * ‖T (ind (cone (U R N))) i‖ ^ 2 +
          2 * ‖T (f1 - ind (cone (box R 0))) i‖ ^ 2 := by
      filter_upwards [hP, hS R hR N, hadd f1 _ (projL2_one μ) hB] with i hp hs ha
      by_cases h0 : T f1 i = 0
      · rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
      · rw [hs (hp h0), ha, norm_smul]
        set a := ‖T (ind (cone (box R 0))) i‖
        have hle : ‖T f1 i‖ ≤ a + ‖T f1 i - T (ind (cone (box R 0))) i‖ := by
          calc ‖T f1 i‖ = ‖T (ind (cone (box R 0))) i +
                (T f1 i - T (ind (cone (box R 0))) i)‖ := by rw [add_sub_cancel]
            _ ≤ _ := norm_add_le _ _
        set b := ‖T f1 i - T (ind (cone (box R 0))) i‖
        have hn : ‖(N : ℂ)‖ = N := by simp
        rw [hn]
        have e : 2 / (N : ℝ) ^ 2 * ((N : ℝ) * a) ^ 2 = 2 * a ^ 2 := by field_simp
        rw [e]
        have h0' : 0 ≤ ‖T f1 i‖ := norm_nonneg _
        have ha0 : 0 ≤ a := norm_nonneg _
        have hb0 : 0 ≤ b := norm_nonneg _
        have : ‖T f1 i‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ h0' hle 2
        nlinarith [sq_nonneg (a - b)]
    have i1 := hbd f1 (projL2_one μ)
    have i2 := hbd _ hSN
    have i3 := hbd _ hrest
    calc ∫ i, ‖T f1 i‖ ^ 2 ∂ν
        ≤ ∫ i, (2 / (N : ℝ) ^ 2 * ‖T (ind (cone (U R N))) i‖ ^ 2 +
          2 * ‖T (f1 - ind (cone (box R 0))) i‖ ^ 2) ∂ν :=
          integral_mono_ae i1.1 ((i2.1.const_mul _).add (i3.1.const_mul _)) hpt
      _ = 2 / (N : ℝ) ^ 2 * ∫ i, ‖T (ind (cone (U R N))) i‖ ^ 2 ∂ν +
          2 * ∫ i, ‖T (f1 - ind (cone (box R 0))) i‖ ^ 2 ∂ν := by
          rw [integral_add (i2.1.const_mul _) (i3.1.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ 2 / (N : ℝ) ^ 2 * (K * M) + 2 * (K * μ.real (cone (box R 0))ᶜ) := by
          have j1 := integral_ind_le μ (measurableSet_cone (measurableSet_U R N))
          have j0 : 0 ≤ ∫ x, ‖ind (cone (U R N)) x‖ ^ 2 ∂μ :=
            integral_nonneg (fun _ => by positivity)
          have j2 := integral_one_sub_ind μ (measurableSet_cone (measurableSet_box R 0))
          have j3 : 0 ≤ μ.real (cone (box R 0))ᶜ := measureReal_nonneg
          have k1 : ∫ i, ‖T (ind (cone (U R N))) i‖ ^ 2 ∂ν ≤ K * M := by
            refine i2.2.trans ?_
            have := le_abs_self C
            nlinarith
          have k2 : ∫ i, ‖T (f1 - ind (cone (box R 0))) i‖ ^ 2 ∂ν ≤
              K * μ.real (cone (box R 0))ᶜ := by
            refine i3.2.trans ?_
            rw [j2]
            have := le_abs_self C
            nlinarith
          have : 0 ≤ 2 / (N : ℝ) ^ 2 := by positivity
          gcongr
  have hzero : ∫ i, ‖T f1 i‖ ^ 2 ∂ν ≤ 0 := by
    apply le_of_forall_pos_lt_add
    intro ε hε
    obtain ⟨R, hR, hm⟩ := small_rest μ hz (ε / (4 * K + 4)) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * K * M / ε)
    have h := hest R hR (n + 1) (Nat.succ_pos n)
    have hm0 : 0 ≤ μ.real (cone (box R 0))ᶜ := measureReal_nonneg
    have hm' : μ.real (cone (box R 0))ᶜ * (4 * K + 4) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hm
    have hn' : 4 * K * M < ε * n := by
      rw [div_lt_iff₀ hε] at hn; linarith
    have hN1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have t1 : 2 / ((n + 1 : ℕ) : ℝ) ^ 2 * (K * M) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hKM : 0 ≤ K * M := mul_nonneg hK0 hM0
      nlinarith
    have t2 : 2 * (K * μ.real (cone (box R 0))ᶜ) < ε / 2 := by nlinarith
    linarith
  have hint1 := (hbd f1 (projL2_one μ)).1
  have hz' : ∫ i, ‖T f1 i‖ ^ 2 ∂ν = 0 :=
    le_antisymm hzero (integral_nonneg (fun _ => by positivity))
  rw [integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint1] at hz'
  filter_upwards [hz'] with i hi
  simpa using hi

end

end OMA.X181w4b

theorem OMA.solution : type_of% @OMA.S_mo_282719.main := by
  intro μ _ hμ hz I _ ν V _ _ A T C hirr hbd hadd hint
  have h1 := OMA.X181w4b.part_one μ hz ν A T C hirr hbd hadd hint
  refine ⟨h1, ?_⟩
  rintro ⟨R, hR1, hR2⟩
  have h0 := OMA.X181w4b.T_zero μ ν T hadd
  have heq : ∀ᵐ i ∂ν, T (fun _ => 1) i = T 0 i := by
    filter_upwards [h1, h0] with i a b
    rw [a, b]
  have e1 := hR1 _ _ heq
  have e2 := hR2 _ (OMA.X181w4b.projL2_one μ)
  have e3 := hR2 0 ⟨fun _ _ _ => rfl, MemLp.zero⟩
  have hae : (fun _ : OMA.S_mo_282719.X => (1 : ℂ)) =ᵐ[μ] 0 := e2.symm.trans (e1.trans e3)
  have hf : ∀ᵐ _x ∂μ, False := by
    filter_upwards [hae] with x hx
    simp at hx
  exact hμ (ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp hf))
