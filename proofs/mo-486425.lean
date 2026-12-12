import OMAStatements.S_mo_486425
open MeasureTheory Filter Topology OMA.S_mo_486425

private lemma below {μ : ℕ → Measure Row} {ν : Measure Row}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (ho : ∀ n, ∀ᵐ x ∂(μ n), ordered x) (hv : ∀ᵐ x ∂ν, ordered x)
    (hw : Weak μ ν) {F : Row → ℝ} (hp : ∀ x, 0 ≤ F x)
    (hl : LocalTest F) (hi : ∀ n, Integrable F (μ n))
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ x, F x ≤ C) :
    ∀ b < ∫ x, F x ∂ν, ∀ᶠ n in atTop, b < ∫ x, F x ∂(μ n) := by
  obtain ⟨a,hl⟩ := hl
  choose g hg he using hl
  let w (m : ℕ) (x : Row) := max 0 (min 1 (a - x m))
  let L (m : ℕ) (x : Row) := w m x * max 0 (min C (g m x))
  have hw0 (m : ℕ) (x : Row) : 0 ≤ w m x := le_max_left _ _
  have hw1 (m : ℕ) (x : Row) : w m x ≤ 1 :=
    max_le zero_le_one (min_le_left _ _)
  have htest (m : ℕ) : prefixTest (m+1) (L m) := by
    constructor
    · have hgm := (hg m).1
      unfold L w
      fun_prop
    intro x y hxy
    unfold L w
    rw [hxy m (Nat.lt_succ_self m), (hg m).2 x y
      (fun i hi => hxy i (Nat.lt_succ_of_lt hi))]
  have hbound (m : ℕ) (x : Row) : ‖L m x‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw0 m x) (le_max_left _ _))]
    exact (mul_le_mul (hw1 m x) (max_le hc (min_le_left _ _))
      (le_max_left _ _) zero_le_one).trans (le_of_eq (one_mul C))
  have hsub (m : ℕ) (x : Row) (hx : ordered x) : L m x ≤ F x := by
    by_cases hm : x m ≤ a
    · unfold L
      rw [← he m x hx hm, min_eq_right (hb x), max_eq_right (hp x)]
      exact mul_le_of_le_one_left (hp x) (hw1 m x)
    have hz : w m x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    simpa [L,hz] using hp x
  have hlim : Tendsto (fun m => ∫ x, L m x ∂ν) atTop (𝓝 (∫ x, F x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun m => (htest m).1.aestronglyMeasurable) (integrable_const C)
      (fun m => ae_of_all _ (hbound m))
    filter_upwards [hv] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx.2.eventually (eventually_le_atBot (a-1))] with m hm
    have hm' : x m ≤ a - 1 := hm
    have hone : w m x = 1 := by
      unfold w
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    unfold L
    rw [hone,one_mul,← he m x hx (by linarith),min_eq_right (hb x),max_eq_right (hp x)]
  intro b h
  obtain ⟨m,hm⟩ := ((tendsto_order.mp hlim).1 b h).exists
  filter_upwards [(tendsto_order.mp
    (hw _ _ (htest m) ⟨C,hbound m⟩)).1 b hm] with n hn
  exact lt_of_lt_of_le hn (integral_mono_ae
    ((integrable_const C).mono' (htest m).1.aestronglyMeasurable
      (ae_of_all _ (hbound m))) (hi n) ((ho n).mono (hsub m)))

private lemma bounded_edge {μ : ℕ → Measure Row} {ν : Measure Row}
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ν]
    (ho : ∀ n, ∀ᵐ x ∂(μ n), ordered x) (hv : ∀ᵐ x ∂ν, ordered x)
    (hw : Weak μ ν) {F : Row → ℝ} (hp : ∀ x, 0 ≤ F x)
    (hl : LocalTest F) (hj : Integrable F ν) (hi : ∀ n, Integrable F (μ n))
    {C : ℝ} (hb : ∀ x, F x ≤ C) :
    Tendsto (fun n => ∫ x, F x ∂(μ n)) atTop (𝓝 (∫ x, F x ∂ν)) := by
  have hc := (hp 0).trans (hb 0)
  refine tendsto_order.mpr ⟨below ho hv hw hp hl hi hc hb,?_⟩
  let G (x : Row) := C - F x
  have hg : LocalTest G := by
    obtain ⟨a,ha⟩ := hl
    refine ⟨a,fun m => ?_⟩
    obtain ⟨g,⟨hgc,hge⟩,h⟩ := ha m
    exact ⟨fun x => C - g x, ⟨continuous_const.sub hgc,
      fun x y hxy => congrArg (C - ·) (hge x y hxy)⟩,
      fun x hx hxm => congrArg (C - ·) (h x hx hxm)⟩
  have eq (ρ : Measure Row) [IsProbabilityMeasure ρ] (h : Integrable F ρ) :
      (∫ x, G x ∂ρ) = C - ∫ x, F x ∂ρ := by
    unfold G
    rw [integral_sub (integrable_const C) h]
    simp
  intro b h
  have ha := below ho hv hw (F := G) (fun x => sub_nonneg.mpr (hb x)) hg
    (fun n => (integrable_const C).sub (hi n)) hc
    (fun x => sub_le_self C (hp x)) (C - b)
    (by rw [eq ν hj]; linarith)
  filter_upwards [ha] with n hn
  rw [eq _ (hi n)] at hn
  linarith


theorem OMA.solution : type_of% @OMA.S_mo_486425.main := by
  intro μ ν _ _ ho hv hw F hm hp hl hj hi
  constructor
  · rintro ⟨C,hC⟩
    exact bounded_edge ho hv hw hp hl hj hi hC
  have hp' (k : ℕ) (x : Row) : 0 ≤ cap F k x := le_min (hp x) (by positivity)
  have hmeas (k : ℕ) : Measurable (cap F k) := hm.min measurable_const
  have hdom (k : ℕ) (x : Row) : ‖cap F k x‖ ≤ F x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hp' k x)]
    exact min_le_left _ _
  have ci (ρ : Measure Row) (hρ : Integrable F ρ) (k : ℕ) :
      Integrable (cap F k) ρ :=
    hρ.mono' (hmeas k).aestronglyMeasurable (ae_of_all _ (hdom k))
  have hc (k : ℕ) : Tendsto (fun n => ∫ x, cap F k x ∂(μ n)) atTop
      (𝓝 (∫ x, cap F k x ∂ν)) := by
    refine bounded_edge ho hv hw (hp' k) ?_ (ci ν hj k)
      (fun n => ci _ (hi n) k) (C := k) (fun x => min_le_right _ _)
    obtain ⟨a,h⟩ := hl
    refine ⟨a,fun m => ?_⟩
    obtain ⟨g,⟨hgc,hge⟩,hg⟩ := h m
    refine ⟨cap g k,⟨hgc.min continuous_const,fun x y hxy => ?_⟩,fun x hx hxm => ?_⟩
    · simp only [cap,hge x y hxy]
    · simp only [cap,hg x hx hxm]
  have hcap : Tendsto (fun k => ∫ x, cap F k x ∂ν) atTop (𝓝 (∫ x, F x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence F
      (fun k => (hmeas k).aestronglyMeasurable) hj (fun k => ae_of_all _ (hdom k))
    apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (F x))] with k hk
    exact (min_eq_left hk).symm
  constructor
  · intro ht ε hε
    obtain ⟨k,hk⟩ := ((tendsto_order.mp hcap).1
      ((∫ x, F x ∂ν) - ε / 3) (by linarith)).exists
    refine ⟨k,?_⟩
    filter_upwards [(tendsto_order.mp ht).2 ((∫ x, F x ∂ν) + ε / 3) (by linarith),
      (tendsto_order.mp (hc k)).1 _ hk] with n hn hn'
    linarith
  intro htail
  apply tendsto_order.mpr
  constructor
  · intro b h
    obtain ⟨k,hk⟩ := ((tendsto_order.mp hcap).1 b h).exists
    filter_upwards [(tendsto_order.mp (hc k)).1 b hk] with n hn
    exact lt_of_lt_of_le hn (integral_mono (ci _ (hi n) k) (hi n)
      (fun x => min_le_left _ _))
  intro b h
  obtain ⟨k,hk⟩ := htail ((b - ∫ x, F x ∂ν)/2) (by linarith)
  have hle : (∫ x, cap F k x ∂ν) ≤ ∫ x, F x ∂ν :=
    integral_mono (ci _ hj k) hj (fun x => min_le_left _ _)
  filter_upwards [hk,(tendsto_order.mp (hc k)).2
    ((b + ∫ x, F x ∂ν)/2) (by linarith)] with n hn hn'
  linarith

