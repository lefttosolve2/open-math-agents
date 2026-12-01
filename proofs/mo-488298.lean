import OMAStatements.S_mo_488298

-- Problem: Deformable vs deformable relative to a point
-- Upstream: formal-conjectures statements/mo-488298.lean:0 (declaration OMA.S_mo_488298.main)
-- Credit: @oddscope11
universe u

namespace K488298
open Set Topology

def S : Set ℝ := {x | (-1 ≤ x ∧ x ≤ 0) ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

abbrev X : Type u := ULift.{u} S

def v (x : X.{u}) : ℝ := x.down.1

lemma hv : Continuous (v : X.{u} → ℝ) := continuous_subtype_val.comp continuous_uliftDown

lemma v_inj {x y : X.{u}} (h : v x = v y) : x = y := ULift.ext _ _ (Subtype.ext h)

def mk (x : ℝ) (h : x ∈ S) : X.{u} := ⟨⟨x, h⟩⟩

lemma S_neg {x : ℝ} (hx : x ∈ S) : -1 ≤ x := by
  rcases hx with h | ⟨n, rfl⟩
  · exact h.1
  · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

lemma S_cases {x : ℝ} (hx : x ∈ S) : (-1 ≤ x ∧ x ≤ 0) ∨ (0 < x ∧ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)) := by
  rcases hx with h | ⟨n, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨by positivity, n, rfl⟩

def a : X.{u} := mk (-1) (Or.inl ⟨le_refl _, by norm_num⟩)

def A : Set X.{u} := {x | v x = -1 ∨ 0 ≤ v x}

lemma Hmem (x : ℝ) (hx : x ∈ S) (t : unitInterval) : max x ((1 - (t : ℝ)) * x) ∈ S := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases S_cases hx with h | ⟨hp, n, hn⟩
  · left
    constructor
    · exact le_max_of_le_left h.1
    · refine max_le h.2 ?_
      nlinarith
  · have : max x ((1 - (t : ℝ)) * x) = x := max_eq_left (by nlinarith)
    rw [this]; exact hx

def H : C(X.{u} × unitInterval, X.{u}) where
  toFun z := mk (max (v z.1) ((1 - (z.2 : ℝ)) * v z.1)) (Hmem _ z.1.down.2 z.2)
  continuous_toFun := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    have := hv.{u}
    fun_prop

def uu (x t : ℝ) : ℝ := (x + 1) - t * max (-x) 0

lemma rmem (x : ℝ) (hx : x ∈ S) (t : unitInterval) : max (uu x t) 0 - 1 ∈ S := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases S_cases hx with h | ⟨hp, n, hn⟩
  · left
    have : max (-x) 0 = -x := max_eq_left (by linarith)
    constructor
    · have := le_max_right (uu x t) 0
      linarith
    · have : max (uu x t) 0 ≤ 1 := by
        refine max_le ?_ zero_le_one
        unfold uu; rw [this]; nlinarith
      linarith
  · have e : max (-x) 0 = 0 := max_eq_right (by linarith)
    have : max (uu x t) 0 - 1 = x := by
      unfold uu; rw [e, max_eq_left] <;> linarith
    rw [this]; exact hx

lemma rmem' (x : ℝ) (hx : x ∈ S) (t : unitInterval) : max (-(uu x t)) 0 ∈ unitInterval := by
  have h0 := t.2.1
  have h1 := t.2.2
  have hm := S_neg hx
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  unfold uu
  rcases le_total (-x) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; nlinarith

def r : C(X.{u} × unitInterval, X.{u} × unitInterval) where
  toFun z := (mk (max (uu (v z.1) z.2) 0 - 1) (rmem _ z.1.down.2 z.2),
    ⟨max (-(uu (v z.1) z.2)) 0, rmem' _ z.1.down.2 z.2⟩)
  continuous_toFun := by
    have := hv.{u}
    refine Continuous.prodMk (continuous_uliftUp.comp (Continuous.subtype_mk ?_ _))
      (Continuous.subtype_mk ?_ _)
    · unfold uu; fun_prop
    · unfold uu; fun_prop

lemma v_mk (x : ℝ) (h : x ∈ S) : v (mk.{u} x h) = x := rfl
lemma v_mem (x : X.{u}) : v x ∈ S := x.down.2

theorem key : ¬ (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X) (a : X),
      a ∈ A → IsClosed ({a} : Set X) →
      (∃ r : ContinuousMap (X × unitInterval) (X × unitInterval),
        (∀ x : X, r (x, 0) = (x, 0)) ∧
        (∀ t : unitInterval, r (a, t) = (a, t)) ∧
        (∀ z : X × unitInterval, (r z).2 = 0 ∨ (r z).1 = a)) →
      (∃ H : ContinuousMap (X × unitInterval) X,
        (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A)) →
      ∃ K : ContinuousMap (X × unitInterval) X,
        (∀ x : X, K (x, 0) = x) ∧ (∀ x : X, K (x, 1) ∈ A) ∧
        (∀ t : unitInterval, K (a, t) = a)) := by
  intro h
  obtain ⟨K, K0, K1, Ka⟩ := h X.{u} A a (Or.inl rfl) isClosed_singleton
    ⟨r, by
      intro x
      have hm := S_neg (v_mem x)
      refine Prod.ext (v_inj ?_) (Subtype.ext ?_)
      · change max (uu (v x) ((0 : unitInterval) : ℝ)) 0 - 1 = v x
        unfold uu; rw [max_eq_left] <;> simp <;> linarith
      · change max (-(uu (v x) ((0 : unitInterval) : ℝ))) 0 = 0
        unfold uu; rw [max_eq_right]; simp; linarith, by
      intro t
      have h0 := t.2.1
      have e : uu (-1) t = -t := by unfold uu; norm_num
      refine Prod.ext (v_inj ?_) (Subtype.ext ?_)
      · change max (uu (-1) t) 0 - 1 = -1
        rw [e, max_eq_right] <;> linarith
      · change max (-(uu (-1) t)) 0 = t
        rw [e, max_eq_left] <;> linarith, by
      intro z
      rcases le_total 0 (uu (v z.1) z.2) with h | h
      · left
        refine Subtype.ext ?_
        change max (-(uu (v z.1) z.2)) 0 = 0
        exact max_eq_right (by linarith)
      · right
        refine v_inj ?_
        change max (uu (v z.1) z.2) 0 - 1 = -1
        rw [max_eq_right h]; norm_num⟩
    ⟨H, by
      intro x
      refine v_inj ?_
      change max (v x) ((1 - ((0 : unitInterval) : ℝ)) * v x) = v x
      simp, by
      intro x
      right
      change 0 ≤ max (v x) ((1 - ((1 : unitInterval) : ℝ)) * v x)
      simp⟩
  -- whisker
  have hKc : Continuous fun x : X.{u} => v (K (x, 1)) :=
    hv.comp (K.continuous.comp (by fun_prop))
  let w : Icc (-1 : ℝ) 0 → X.{u} := fun s => mk s.1 (Or.inl s.2)
  have hw : Continuous w := continuous_uliftUp.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hbad : ∀ x : X.{u}, v (K (x, 1)) ≠ -1/2 := by
    intro x hx
    rcases K1 x with h | h
    · rw [hx] at h; norm_num at h
    · rw [hx] at h; norm_num at h
  have hz : v (K (mk 0 (Or.inl ⟨by norm_num, le_refl _⟩), 1)) < -1/2 := by
    by_contra hcon
    push Not at hcon
    have hc : Continuous fun s : Icc (-1 : ℝ) 0 => v (K (w s, 1)) := hKc.comp hw
    have : PreconnectedSpace (Icc (-1 : ℝ) 0) := Subtype.preconnectedSpace isPreconnected_Icc
    have hl : v (K (w ⟨-1, by norm_num⟩, 1)) ≤ -1/2 := by
      have : K (w ⟨-1, by norm_num⟩, 1) = a := Ka 1
      rw [this]
      change (-1 : ℝ) ≤ -1/2
      norm_num
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨_, hl⟩ ⟨⟨0, by norm_num⟩, hcon⟩
    exact hbad _ hs
  -- points tending to zero
  let p : ℕ → X.{u} := fun n => mk (1 / ((n : ℝ) + 1)) (Or.inr ⟨n, rfl⟩)
  have hp : Filter.Tendsto p Filter.atTop (𝓝 (mk 0 (Or.inl ⟨by norm_num, le_refl _⟩))) := by
    refine (continuous_uliftUp.tendsto _).comp (tendsto_subtype_rng.2 ?_)
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ᶠ n in Filter.atTop, v (K (p n, 1)) < -1/2 :=
    ((hKc.tendsto _).comp hp).eventually (gt_mem_nhds hz)
  obtain ⟨n, hn⟩ := hev.exists
  have hc : Continuous fun t : unitInterval => v (K (p n, t)) :=
    hv.comp (K.continuous.comp (by fun_prop))
  have hc0 : (0 : ℝ) < 1 / ((n : ℝ) + 3/2) := by positivity
  have h1 : v (K (p n, 1)) ≤ 1 / ((n : ℝ) + 3/2) := by linarith
  have h2 : 1 / ((n : ℝ) + 3/2) ≤ v (K (p n, 0)) := by
    rw [K0]
    change 1 / ((n : ℝ) + 3/2) ≤ 1 / ((n : ℝ) + 1)
    apply one_div_le_one_div_of_le <;> [positivity; linarith]
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩
  have hm := v_mem (K (p n, t))
  change v (K (p n, t)) = _ at ht
  rw [ht] at hm
  rcases S_cases hm with h | ⟨-, m, hm⟩
  · linarith [h.2]
  · have : (n : ℝ) + 3/2 = m + 1 := by
      have := congrArg (fun x => 1 / x) hm
      simpa using this
    have h2 : (2 * n + 1 : ℝ) = 2 * m := by linarith
    have h3 : 2 * n + 1 = 2 * m := by exact_mod_cast h2
    omega

end K488298

theorem OMA.solution : type_of% @OMA.S_mo_488298.main := K488298.key
