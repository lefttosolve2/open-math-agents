import OMAStatements.S_mo_496669

open Set Topology

namespace OMAProof

lemma line_pre {A : Type} [TopologicalSpace A] (a : A) (lo hi : ℝ) :
    IsPreconnected ((fun t : ℝ => (a, t)) '' Ioo lo hi) :=
  isPreconnected_Ioo.image _ (by fun_prop : Continuous fun t : ℝ => (a, t)).continuousOn

lemma core {A : Type} [TopologicalSpace A] (a0 : A) (s0 : ℝ)
    (U V P Q : Set (A × ℝ)) (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cover : ∀ a t, 0 < t → t < 1 → (a, t) ≠ (a0, s0) → (a, t) ∈ U ∪ V)
    (hz : (a0, s0) ∉ U)
    (hP : (fun t : ℝ => (a0, t)) '' Ioo 0 s0 ⊆ P) (hQ : (fun t : ℝ => (a0, t)) '' Ioo s0 1 ⊆ Q)
    (hUP : Disjoint U P) (hUQ : Disjoint U Q) (hs0 : 0 < s0) (hs1 : s0 < 1)
    (acc : ∀ W, IsOpen W → (a0, s0) ∈ W → (W ∩ U).Nonempty) : False := by
  have hray : ∀ t, 0 < t → t < 1 → (a0, t) ∉ U := by
    intro t h0 h1 hm
    rcases lt_trichotomy t s0 with h | h | h
    · exact Set.disjoint_left.mp hUP hm (hP ⟨t, ⟨h0, h⟩, rfl⟩)
    · exact hz (h ▸ hm)
    · exact Set.disjoint_left.mp hUQ hm (hQ ⟨t, ⟨h, h1⟩, rfl⟩)
  set t1 := s0 / 2
  have ht1 : 0 < t1 := by positivity
  have ht1' : t1 < 1 := by show s0/2 < 1; linarith
  have ht1s : t1 ≠ s0 := by show s0/2 ≠ s0; intro h; linarith
  let G : Set A := {a | (a, t1) ∈ V}
  have hG : IsOpen G := hV.preimage (by fun_prop)
  have ha0 : a0 ∈ G := by
    have := cover a0 t1 ht1 ht1' (by intro h; exact ht1s (Prod.mk.inj h).2)
    rcases this with h | h
    · exact absurd h (hray t1 ht1 ht1')
    · exact h
  obtain ⟨⟨a, t⟩, ⟨haG, ht⟩, htU⟩ :=
    acc (G ×ˢ Ioo 0 1) (hG.prod isOpen_Ioo) ⟨ha0, hs0, hs1⟩
  have hne : a ≠ a0 := by
    rintro rfl; exact hray t ht.1 ht.2 htU
  have hsub : (fun t : ℝ => (a, t)) '' Ioo 0 1 ⊆ U ∪ V := by
    rintro _ ⟨t', ht', rfl⟩
    exact cover a t' ht'.1 ht'.2 (by intro h; exact hne (Prod.mk.inj h).1)
  have := (line_pre a 0 1).subset_left_of_subset_union hU hV hUV hsub
    ⟨(a, t), ⟨t, ht, rfl⟩, htU⟩
  have h1 : (a, t1) ∈ U := this ⟨t1, ⟨ht1, ht1'⟩, rfl⟩
  exact Set.disjoint_left.mp hUV h1 haG

lemma ray_in {A : Type} [TopologicalSpace A] (S U1 U2 U3 : Set (A × ℝ))
    (o1 : IsOpen U1) (o2 : IsOpen U2) (o3 : IsOpen U3)
    (d12 : Disjoint U1 U2) (d13 : Disjoint U1 U3) (d23 : Disjoint U2 U3)
    (hS : IsPreconnected S) (hcov : S ⊆ U1 ∪ (U2 ∪ U3)) (x : A × ℝ) (hx : x ∈ S) :
    S ⊆ U1 ∨ S ⊆ U2 ∨ S ⊆ U3 := by
  rcases hcov hx with h | h | h
  · left
    exact hS.subset_left_of_subset_union o1 (o2.union o3)
      (Disjoint.union_right d12 d13) hcov ⟨x, hx, h⟩
  · right; left
    have hc : S ⊆ U2 ∪ (U1 ∪ U3) := fun y hy => by
      rcases hcov hy with h | h | h <;> simp [h]
    exact hS.subset_left_of_subset_union o2 (o1.union o3)
      (Disjoint.union_right d12.symm d23) hc ⟨x, hx, h⟩
  · right; right
    have hc : S ⊆ U3 ∪ (U1 ∪ U2) := fun y hy => by
      rcases hcov hy with h | h | h <;> simp [h]
    exact hS.subset_left_of_subset_union o3 (o1.union o2)
      (Disjoint.union_right d13.symm d23.symm) hc ⟨x, hx, h⟩

lemma tri {A : Type} [TopologicalSpace A] (a0 : A) (s0 : ℝ) (hs0 : 0 < s0) (hs1 : s0 < 1)
    (U1 U2 U3 : Set (A × ℝ)) (o1 : IsOpen U1) (o2 : IsOpen U2) (o3 : IsOpen U3)
    (d12 : Disjoint U1 U2) (d13 : Disjoint U1 U3) (d23 : Disjoint U2 U3)
    (cover : ∀ a t, 0 < t → t < 1 → (a, t) ≠ (a0, s0) → (a, t) ∈ U1 ∪ (U2 ∪ U3))
    (z1 : (a0, s0) ∉ U1) (z2 : (a0, s0) ∉ U2) (z3 : (a0, s0) ∉ U3)
    (acc1 : ∀ W, IsOpen W → (a0, s0) ∈ W → (W ∩ U1).Nonempty)
    (acc2 : ∀ W, IsOpen W → (a0, s0) ∈ W → (W ∩ U2).Nonempty)
    (acc3 : ∀ W, IsOpen W → (a0, s0) ∈ W → (W ∩ U3).Nonempty) : False := by
  have hL : (fun t : ℝ => (a0, t)) '' Ioo 0 s0 ⊆ U1 ∪ (U2 ∪ U3) := by
    rintro _ ⟨t, ht, rfl⟩
    exact cover a0 t ht.1 (by linarith [ht.2]) (by intro h; have := (Prod.mk.inj h).2; linarith [ht.2])
  have hR : (fun t : ℝ => (a0, t)) '' Ioo s0 1 ⊆ U1 ∪ (U2 ∪ U3) := by
    rintro _ ⟨t, ht, rfl⟩
    exact cover a0 t (by linarith [ht.1]) ht.2 (by intro h; have := (Prod.mk.inj h).2; linarith [ht.1])
  have mL := ray_in _ U1 U2 U3 o1 o2 o3 d12 d13 d23 (line_pre a0 0 s0) hL
    (a0, s0/2) ⟨s0/2, ⟨by positivity, by linarith⟩, rfl⟩
  have mR := ray_in _ U1 U2 U3 o1 o2 o3 d12 d13 d23 (line_pre a0 s0 1) hR
    (a0, (s0+1)/2) ⟨(s0+1)/2, ⟨by linarith, by linarith⟩, rfl⟩
  have c1 : ∀ a t, 0 < t → t < 1 → (a, t) ≠ (a0, s0) → (a, t) ∈ U1 ∪ (U2 ∪ U3) := cover
  have c2 : ∀ a t, 0 < t → t < 1 → (a, t) ≠ (a0, s0) → (a, t) ∈ U2 ∪ (U1 ∪ U3) := by
    intro a t h0 h1 hne; rcases cover a t h0 h1 hne with h | h | h <;> simp [h]
  have c3 : ∀ a t, 0 < t → t < 1 → (a, t) ≠ (a0, s0) → (a, t) ∈ U3 ∪ (U1 ∪ U2) := by
    intro a t h0 h1 hne; rcases cover a t h0 h1 hne with h | h | h <;> simp [h]
  have k1 := fun P Q => core a0 s0 U1 (U2 ∪ U3) P Q o1 (o2.union o3)
    (Disjoint.union_right d12 d13) c1 z1
  have k2 := fun P Q => core a0 s0 U2 (U1 ∪ U3) P Q o2 (o1.union o3)
    (Disjoint.union_right d12.symm d23) c2 z2
  have k3 := fun P Q => core a0 s0 U3 (U1 ∪ U2) P Q o3 (o1.union o2)
    (Disjoint.union_right d13.symm d23.symm) c3 z3
  rcases mL with hl | hl | hl <;> rcases mR with hr | hr | hr
  · exact k2 _ _ hl hr d12.symm d12.symm hs0 hs1 acc2
  · exact k3 _ _ hl hr d13.symm d23.symm hs0 hs1 acc3
  · exact k2 _ _ hl hr d12.symm d23 hs0 hs1 acc2
  · exact k3 _ _ hl hr d23.symm d13.symm hs0 hs1 acc3
  · exact k1 _ _ hl hr d12 d12 hs0 hs1 acc1
  · exact k1 _ _ hl hr d12 d13 hs0 hs1 acc1
  · exact k2 _ _ hl hr d23 d12.symm hs0 hs1 acc2
  · exact k1 _ _ hl hr d13 d12 hs0 hs1 acc1
  · exact k1 _ _ hl hr d13 d13 hs0 hs1 acc1


abbrev I01 : Set ℝ := Icc (0:ℝ) 1
abbrev B2 : Set (Fin 2 → ℝ) := Metric.ball (0 : Fin 2 → ℝ) 1
abbrev CB2 : Set (Fin 2 → ℝ) := Metric.closedBall (0 : Fin 2 → ℝ) 1

abbrev Z : Type := I01 ⊕ (Σ _ : ℕ, CB2)
def X : Type := I01 ⊕ (ℕ × B2)

noncomputable def wv (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

lemma wv_pos (k : ℕ) : 0 < wv k := by unfold wv; positivity
lemma wv_le (k : ℕ) : wv k ≤ 1 / 2 := by
  unfold wv; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; have := k.cast_nonneg (α := ℝ); linarith
lemma wv_inj {j k : ℕ} (h : wv j = wv k) : j = k := by
  unfold wv at h
  have h2 : ((j : ℝ) + 2) = (k : ℝ) + 2 := by
    have := congrArg (fun x => 1 / x) h; simpa using this
  exact_mod_cast (by linarith : (j : ℝ) = k)

noncomputable def wpt (k : ℕ) : I01 := ⟨wv k, (wv_pos k).le, by linarith [wv_le k]⟩

noncomputable def qmap : Z → X
  | .inl t => .inl t
  | .inr ⟨k, x⟩ => if h : ‖x.1‖ < 1 then .inr (k, ⟨x.1, by simpa using h⟩) else .inl (wpt k)

noncomputable instance topX : TopologicalSpace X := TopologicalSpace.coinduced qmap inferInstance

lemma qcont : Continuous qmap := continuous_coinduced_rng

lemma cont_of {T : Type} [TopologicalSpace T] (g : X → T) (h : Continuous (g ∘ qmap)) :
    Continuous g := continuous_coinduced_dom.2 h

lemma open_iff (U : Set X) : IsOpen U ↔ IsOpen (qmap ⁻¹' U) := isOpen_coinduced

lemma cb_norm (x : CB2) : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
lemma b_norm (x : B2) : ‖x.1‖ < 1 := mem_ball_zero_iff.mp x.2

lemma q_lt (k : ℕ) (x : CB2) (h : ‖x.1‖ < 1) :
    qmap (.inr ⟨k, x⟩) = .inr (k, ⟨x.1, mem_ball_zero_iff.mpr h⟩) := by
  exact dif_pos h

lemma q_ge (k : ℕ) (x : CB2) (h : ¬ ‖x.1‖ < 1) :
    qmap (.inr ⟨k, x⟩) = .inl (wpt k) := by
  exact dif_neg h

noncomputable def piX : X → ℝ
  | .inl t => t.1
  | .inr (k, _) => wv k

lemma piX_cont : Continuous piX := by
  apply cont_of
  rw [continuous_sum_dom]
  constructor
  · exact continuous_subtype_val
  · rw [continuous_sigma_iff]
    intro k
    have : (fun a : CB2 => (piX ∘ qmap) (Sum.inr ⟨k, a⟩)) = fun _ => wv k := by
      funext a
      simp only [Function.comp]
      by_cases h : ‖a.1‖ < 1
      · rw [q_lt k a h]; rfl
      · rw [q_ge k a h]; rfl
    rw [show (fun a : CB2 => ((piX ∘ qmap) ∘ Sum.inr) ⟨k, a⟩) = fun _ => wv k from this]
    exact continuous_const

noncomputable def emb : X → ℝ × (Fin 2 → ℝ) × ℝ
  | .inl t => (t.1, 0, 0)
  | .inr (k, x) => (wv k, (1 - ‖x.1‖) • x.1, 1 - ‖x.1‖)

lemma emb_cont : Continuous emb := by
  apply cont_of
  rw [continuous_sum_dom]
  constructor
  · exact (continuous_subtype_val.prodMk continuous_const)
  · rw [continuous_sigma_iff]
    intro k
    have : (fun a : CB2 => ((emb ∘ qmap) ∘ Sum.inr) ⟨k, a⟩) =
        fun a => (wv k, (1 - ‖a.1‖) • a.1, 1 - ‖a.1‖) := by
      funext a
      simp only [Function.comp]
      by_cases h : ‖a.1‖ < 1
      · rw [q_lt k a h]; rfl
      · rw [q_ge k a h]
        have h1 : ‖a.1‖ = 1 := le_antisymm (cb_norm a) (not_lt.mp h)
        simp [emb, h1, wpt]
    rw [this]
    fun_prop

lemma emb_inj : Function.Injective emb := by
  intro y y' h
  rcases y with t | ⟨k, x⟩ <;> rcases y' with t' | ⟨k', x'⟩ <;> simp only [emb, Prod.mk.injEq] at h
  · exact congrArg Sum.inl (Subtype.ext h.1)
  · have := b_norm x'
    linarith [h.2.2]
  · have := b_norm x
    linarith [h.2.2]
  · obtain ⟨h1, h2, h3⟩ := h
    have hk := wv_inj h1
    subst hk
    have hn : 1 - ‖x.1‖ ≠ 0 := by have := b_norm x; linarith
    rw [h3] at h2
    have := smul_right_injective _ (by rwa [← h3]) h2
    exact congrArg (fun z => Sum.inr (k, z)) (Subtype.ext this)

instance : T2Space X := T2Space.of_injective_continuous emb_inj emb_cont

def i0 : I01 := ⟨0, le_refl _, zero_le_one⟩
def i1 : I01 := ⟨1, zero_le_one, le_refl _⟩

def pt0 (b : Bool) : X := .inl (if b then i1 else i0)

noncomputable def pe0 (b : Bool) : PartialEquiv (Fin 0 → ℝ) X where
  toFun _ := pt0 b
  invFun _ := 0
  source := Metric.ball 0 1
  target := {pt0 b}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ hy := hy.symm

noncomputable def c1 (x : Fin 1 → ℝ) : I01 := projIcc 0 1 zero_le_one ((x 0 + 1) / 2)

lemma c1_val (x : Fin 1 → ℝ) (hx : |x 0| ≤ 1) : (c1 x).1 = (x 0 + 1) / 2 := by
  rw [c1, projIcc_of_mem]
  rw [abs_le] at hx
  constructor <;> linarith [hx.1, hx.2]

lemma ball1 (x : Fin 1 → ℝ) : x ∈ Metric.ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
  simp [Fin.forall_fin_one, Real.norm_eq_abs]

noncomputable def pe1 : PartialEquiv (Fin 1 → ℝ) X where
  toFun x := .inl (c1 x)
  invFun y := fun _ => 2 * piX y - 1
  source := Metric.ball 0 1
  target := {y | ∃ t : I01, y = .inl t ∧ 0 < t.1 ∧ t.1 < 1}
  map_source' x hx := by
    rw [ball1] at hx
    have h := c1_val x hx.le
    rw [abs_lt] at hx
    exact ⟨c1 x, rfl, by rw [h]; linarith, by rw [h]; linarith⟩
  map_target' y hy := by
    obtain ⟨t, rfl, h0, h1⟩ := hy
    rw [ball1, abs_lt]
    simp only [piX]
    constructor <;> linarith
  left_inv' x hx := by
    rw [ball1] at hx
    funext i
    rw [Subsingleton.elim i 0]
    simp only [piX]
    rw [c1_val x hx.le]; ring
  right_inv' y hy := by
    obtain ⟨t, rfl, h0, h1⟩ := hy
    simp only [piX]
    congr 1
    apply Subtype.ext
    rw [c1_val]
    · ring
    · rw [abs_le]; constructor <;> linarith

noncomputable def clampB (x : Fin 2 → ℝ) : CB2 :=
  ⟨fun i => max (-1) (min (x i) 1), by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_right _ _)⟩

lemma clampB_of (x : Fin 2 → ℝ) (hx : ‖x‖ ≤ 1) : (clampB x).1 = x := by
  funext i
  have := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs, abs_le] at this
  show max (-1) (min (x i) 1) = x i
  rw [min_eq_left this.2, max_eq_right this.1]

lemma clampB_cont : Continuous clampB := Continuous.subtype_mk (by fun_prop) _

lemma pe2_ball (k : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ Metric.ball (0 : Fin 2 → ℝ) 1) :
    qmap (.inr ⟨k, clampB x⟩) = .inr (k, ⟨x, hx⟩) := by
  have hn := mem_ball_zero_iff.mp hx
  have h1 := clampB_of x hn.le
  rw [q_lt k _ (by rw [h1]; exact hn)]
  exact congrArg (fun z => Sum.inr (k, z)) (Subtype.ext h1)

def inv2 : X → (Fin 2 → ℝ)
  | .inl _ => 0
  | .inr (_, x) => x.1

noncomputable def pe2 (k : ℕ) : PartialEquiv (Fin 2 → ℝ) X where
  toFun x := qmap (.inr ⟨k, clampB x⟩)
  invFun := inv2
  source := Metric.ball 0 1
  target := {y | ∃ x : B2, y = .inr (k, x)}
  map_source' x hx := ⟨⟨x, hx⟩, pe2_ball k x hx⟩
  map_target' y hy := by
    obtain ⟨x, rfl⟩ := hy
    exact x.2
  left_inv' x hx := by
    show inv2 (qmap (.inr ⟨k, clampB x⟩)) = x
    rw [pe2_ball k x hx]; rfl
  right_inv' y hy := by
    obtain ⟨x, rfl⟩ := hy
    exact pe2_ball k x.1 x.2

def cellT : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => ℕ
  | _ + 3 => Empty

noncomputable def mapC : (n : ℕ) → cellT n → PartialEquiv (Fin n → ℝ) X
  | 0, b => pe0 b
  | 1, _ => pe1
  | 2, k => pe2 k
  | _ + 3, e => nomatch (e : Empty)


lemma c1_cont : Continuous c1 := continuous_projIcc.comp (by fun_prop)

noncomputable def Gk (k : ℕ) : X → (Fin 2 → ℝ)
  | .inl _ => 0
  | .inr (j, x) => if j = k then (1 - ‖x.1‖) • x.1 else 0

noncomputable def Nk (k : ℕ) : X → ℝ
  | .inl _ => 1
  | .inr (j, x) => if j = k then ‖x.1‖ else 1

lemma Gk_cont (k : ℕ) : Continuous (Gk k) := by
  apply cont_of
  rw [continuous_sum_dom]
  constructor
  · exact continuous_const
  · rw [continuous_sigma_iff]
    intro j
    have : (fun a : CB2 => ((Gk k ∘ qmap) ∘ Sum.inr) ⟨j, a⟩) =
        fun a => if j = k then (1 - ‖a.1‖) • a.1 else 0 := by
      funext a
      simp only [Function.comp]
      by_cases h : ‖a.1‖ < 1
      · rw [q_lt j a h]; rfl
      · rw [q_ge j a h]
        have h1 : ‖a.1‖ = 1 := le_antisymm (cb_norm a) (not_lt.mp h)
        simp [Gk, h1]
    rw [this]
    by_cases hj : j = k
    · simp only [hj, if_true]; fun_prop
    · simp only [hj, if_false]; exact continuous_const

lemma Nk_cont (k : ℕ) : Continuous (Nk k) := by
  apply cont_of
  rw [continuous_sum_dom]
  constructor
  · exact continuous_const
  · rw [continuous_sigma_iff]
    intro j
    have : (fun a : CB2 => ((Nk k ∘ qmap) ∘ Sum.inr) ⟨j, a⟩) =
        fun a => if j = k then ‖a.1‖ else 1 := by
      funext a
      simp only [Function.comp]
      by_cases h : ‖a.1‖ < 1
      · rw [q_lt j a h]; rfl
      · rw [q_ge j a h]
        have h1 : ‖a.1‖ = 1 := le_antisymm (cb_norm a) (not_lt.mp h)
        simp [Nk, h1]
    rw [this]
    by_cases hj : j = k
    · simp only [hj, if_true]; fun_prop
    · simp only [hj, if_false]; exact continuous_const

lemma pe2_symm_cont (k : ℕ) : ContinuousOn (pe2 k).symm (pe2 k).target := by
  have h1 : ContinuousOn (fun y => (1 - Nk k y)⁻¹ • Gk k y) (pe2 k).target := by
    refine ContinuousOn.smul (f := fun y => (1 - Nk k y)⁻¹) (g := Gk k) ?_ ?_
    · apply ContinuousOn.inv₀ (continuous_const.sub (Nk_cont k)).continuousOn
      rintro y ⟨x, rfl⟩
      have := b_norm x
      show (1:ℝ) - (if k = k then ‖x.1‖ else 1) ≠ 0
      rw [if_pos rfl]
      linarith
    · exact (Gk_cont k).continuousOn
  apply h1.congr
  rintro y ⟨x, rfl⟩
  have := b_norm x
  have hn : 1 - ‖x.1‖ ≠ 0 := by linarith
  show inv2 (Sum.inr (k, x)) = _
  simp only [inv2, Nk, Gk, if_true, smul_smul, inv_mul_cancel₀ hn, one_smul]

noncomputable def lab : X → (Σ n, cellT n)
  | .inl t => if t.1 = 0 then ⟨0, (false : Bool)⟩ else if t.1 = 1 then ⟨0, (true : Bool)⟩ else ⟨1, ()⟩
  | .inr (k, _) => ⟨2, (k : ℕ)⟩

lemma lab_map (ni : Σ n, cellT n) (x : Fin ni.1 → ℝ) (hx : x ∈ Metric.ball 0 1) :
    lab (mapC ni.1 ni.2 x) = ni := by
  obtain ⟨n, i⟩ := ni
  match n, i with
  | 0, b =>
    show lab (pt0 b) = _
    cases b <;> simp [lab, pt0, i0, i1]
  | 1, u =>
    show lab (.inl (c1 x)) = _
    rw [ball1] at hx
    have h := c1_val x hx.le
    rw [abs_lt] at hx
    have h0 : (c1 x).1 ≠ 0 := by rw [h]; intro h'; linarith
    have h1 : (c1 x).1 ≠ 1 := by rw [h]; intro h'; linarith
    simp only [lab, h0, h1, if_false]
    rfl
  | 2, k =>
    show lab (qmap (.inr ⟨k, clampB x⟩)) = _
    rw [pe2_ball k x hx]
    rfl
  | _ + 3, e => exact (e : Empty).elim

lemma mem_S1 (t : I01) : (Sum.inl t : X) ∈ mapC 1 () '' Metric.closedBall 0 1 := by
  refine ⟨fun _ => 2 * t.1 - 1, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  · show (Sum.inl (c1 _) : X) = _
    congr 1
    apply Subtype.ext
    rw [c1_val]
    · ring
    · rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

lemma mem_S2 (k : ℕ) (x : CB2) : qmap (.inr ⟨k, x⟩) ∈ mapC 2 k '' Metric.closedBall 0 1 := by
  refine ⟨x.1, x.2, ?_⟩
  show qmap (.inr ⟨k, clampB x.1⟩) = _
  rw [show clampB x.1 = x from Subtype.ext (clampB_of x.1 (cb_norm x))]

instance : DecidableEq (cellT 0) := inferInstanceAs (DecidableEq Bool)

noncomputable instance cw : Topology.CWComplex (univ : Set X) where
  cell := cellT
  map := mapC
  source_eq n i := by
    match n, i with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | _ + 3, e => exact (e : Empty).elim
  continuousOn n i := by
    match n, i with
    | 0, _ => exact continuousOn_const
    | 1, _ =>
      exact (qcont.comp (continuous_inl.comp c1_cont)).continuousOn
    | 2, k =>
      exact (qcont.comp (continuous_inr.comp (continuous_sigmaMk.comp clampB_cont))).continuousOn
    | _ + 3, e => exact (e : Empty).elim
  continuousOn_symm n i := by
    match n, i with
    | 0, _ => exact continuousOn_const
    | 1, _ =>
      exact (continuous_pi fun _ => (continuous_const.mul piX_cont).sub continuous_const).continuousOn
    | 2, k => exact pe2_symm_cont k
    | _ + 3, e => exact (e : Empty).elim
  pairwiseDisjoint' := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x, hx, rfl⟩ ⟨x', hx', hxy⟩
    exact hab (by rw [← lab_map a x hx, ← hxy, lab_map b x' hx'])
  mapsTo' n i := by
    match n, i with
    | 0, _ =>
      refine ⟨fun _ => ∅, ?_⟩
      intro x hx
      exfalso
      rw [mem_sphere_zero_iff_norm, Subsingleton.elim x 0, norm_zero] at hx
      exact zero_ne_one hx
    | 1, _ =>
      refine ⟨fun m => match m with | 0 => ({false, true} : Finset Bool) | _ + 1 => ∅, ?_⟩
      intro x hx
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hle : |x 0| ≤ 1 := by
        have := norm_le_pi_norm x 0
        rw [Real.norm_eq_abs] at this; linarith
      have hnl : ¬ |x 0| < 1 := by
        rw [← ball1, mem_ball_zero_iff, hx1]; exact lt_irrefl _
      have habs : |x 0| = 1 := le_antisymm hle (not_lt.mp hnl)
      have hc := c1_val x hle
      rcases abs_eq (zero_le_one) |>.mp habs with h | h
      · refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨zero_lt_one, Set.mem_iUnion.2 ⟨(true : Bool),
          Set.mem_iUnion.2 ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), 0, by simp, ?_⟩⟩⟩⟩
        show pt0 true = (Sum.inl (c1 x) : X)
        simp only [pt0, if_true]
        congr 1
        apply Subtype.ext
        rw [hc, h]; simp [i1]
      · refine Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨zero_lt_one, Set.mem_iUnion.2 ⟨(false : Bool),
          Set.mem_iUnion.2 ⟨Finset.mem_insert_self _ _, 0, by simp, ?_⟩⟩⟩⟩
        show pt0 false = (Sum.inl (c1 x) : X)
        simp only [pt0]
        congr 1
        apply Subtype.ext
        rw [hc, h]; simp [i0]
    | 2, k =>
      refine ⟨fun m => match m with | 0 => ∅ | 1 => ({()} : Finset Unit) | _ + 2 => ∅, ?_⟩
      intro x hx
      have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have hcl : clampB x = ⟨x, mem_closedBall_zero_iff.mpr hx1.le⟩ :=
        Subtype.ext (clampB_of x hx1.le)
      have hq : mapC 2 k x = Sum.inl (wpt k) := by
        show qmap (.inr ⟨k, clampB x⟩) = _
        rw [hcl]
        exact q_ge k _ (by show ¬ ‖x‖ < 1; rw [hx1]; exact lt_irrefl _)
      rw [hq]
      exact Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2 ⟨by norm_num, Set.mem_iUnion.2 ⟨(),
          Set.mem_iUnion.2 ⟨Finset.mem_singleton_self _, mem_S1 (wpt k)⟩⟩⟩⟩
    | _ + 3, e => exact (e : Empty).elim
  closed' A _ hA := by
    have key : IsClosed (qmap ⁻¹' A) := by
      rw [isClosed_sum_iff]
      constructor
      · have h := (hA 1 ()).preimage (qcont.comp continuous_inl)
        convert h using 1
        ext t
        simp only [mem_preimage, Function.comp, mem_inter_iff]
        exact ⟨fun h => ⟨h, mem_S1 t⟩, fun h => h.1⟩
      · rw [isClosed_sigma_iff]
        intro k
        have h := (hA 2 k).preimage (qcont.comp (continuous_inr.comp (continuous_sigmaMk (i := k))))
        convert h using 1
        ext x
        simp only [mem_preimage, Function.comp, mem_inter_iff]
        exact ⟨fun h => ⟨h, mem_S2 k x⟩, fun h => h.1⟩
    exact isClosed_coinduced.mpr key
  union' := by
    apply eq_univ_of_forall
    intro y
    simp only [mem_iUnion]
    rcases y with t | ⟨k, x⟩
    · exact ⟨1, (), mem_S1 t⟩
    · exact ⟨2, k, x.1, mem_closedBall_zero_iff.mpr (b_norm x).le, pe2_ball k x.1 x.2⟩


section Cyl
open OMA.S_mo_496669

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

omit [TopologicalSpace A] [TopologicalSpace B] in
lemma cq_lt (f : A → B) (a : A) (t : ClosedTime) (h : t.val < 1) :
    cylinderQ f (.inl (a, t)) = .inl (a, ⟨t.val, t.2.1, h⟩) := dif_pos h

omit [TopologicalSpace A] [TopologicalSpace B] in
lemma cq_ge (f : A → B) (a : A) (t : ClosedTime) (h : ¬ t.val < 1) :
    cylinderQ f (.inl (a, t)) = .inr (f a) := dif_neg h

lemma cq_cont (f : A → B) : Continuous (cylinderQ f) := continuous_coinduced_rng

def Wc (f : A → B) (W : Set (A × ℝ)) : Set (Cylinder f) :=
  {c | ∃ (a : A) (t : HalfTime), 0 < t.val ∧ (a, t.val) ∈ W ∧ c = Sum.inl (a, t)}

lemma Wc_open (f : A → B) (W : Set (A × ℝ)) (hW : IsOpen W) : IsOpen (Wc f W) := by
  apply isOpen_coinduced.mpr
  rw [isOpen_sum_iff]
  constructor
  · have : (Sum.inl ⁻¹' (cylinderQ f ⁻¹' Wc f W)) =
        {z : A × ClosedTime | (z.1, z.2.val) ∈ W ∧ 0 < z.2.val ∧ z.2.val < 1} := by
      ext ⟨a, t⟩
      simp only [mem_preimage, mem_ofPred_eq, Wc]
      constructor
      · rintro ⟨a', t', h0, hW', heq⟩
        by_cases ht : t.val < 1
        · rw [cq_lt f a t ht] at heq
          have h2 := Sum.inl.inj heq
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          exact ⟨hW', h0, ht⟩
        · rw [cq_ge f a t ht] at heq
          exact absurd heq Sum.inr_ne_inl
      · rintro ⟨hW', h0, h1⟩
        exact ⟨a, ⟨t.val, t.2.1, h1⟩, h0, hW', cq_lt f a t h1⟩
    rw [this]
    have hc : Continuous fun z : A × ClosedTime => z.2.val := continuous_subtype_val.comp continuous_snd
    exact (hW.preimage (continuous_fst.prodMk hc)).inter ((isOpen_lt continuous_const hc).inter
      (isOpen_lt hc continuous_const))
  · convert isOpen_empty
    ext y
    simp only [mem_preimage, mem_empty_iff_false, iff_false, Wc, mem_ofPred_eq]
    rintro ⟨a, t, -, -, h⟩
    exact Sum.inr_ne_inl h

variable {N : Set X}

noncomputable def psi (f : A → B) (e : Cylinder f ≃ₜ N) (z : A × ℝ) : X :=
  (e (cylinderQ f (.inl (z.1, projIcc 0 1 zero_le_one z.2)))).val

lemma psi_cont (f : A → B) (e : Cylinder f ≃ₜ N) : Continuous (psi f e) :=
  continuous_subtype_val.comp (e.continuous.comp ((cq_cont f).comp
    (continuous_inl.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))))

lemma psi_eq (f : A → B) (e : Cylinder f ≃ₜ N) (a : A) (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    psi f e (a, t) = (e (.inl (a, ⟨t, h0, h1⟩))).val := by
  unfold psi
  simp only
  rw [projIcc_of_mem _ ⟨h0, h1.le⟩, cq_lt f a _ h1]

lemma psi_inj (f : A → B) (e : Cylinder f ≃ₜ N) (a a' : A) (t t' : ℝ) (h0 : 0 ≤ t) (h1 : t < 1)
    (h0' : 0 ≤ t') (h1' : t' < 1) (h : psi f e (a, t) = psi f e (a', t')) : (a, t) = (a', t') := by
  rw [psi_eq f e a t h0 h1, psi_eq f e a' t' h0' h1'] at h
  have h2 := Sum.inl.inj (e.injective (Subtype.ext h))
  simp only [Prod.mk.injEq] at h2
  rw [h2.1, show t = t' from congrArg Subtype.val h2.2]

lemma psi_open (f : A → B) (e : Cylinder f ≃ₜ N)
    (hV : IsOpen ((Subtype.val ∘ e) '' cylinderInterior f))
    (W : Set (A × ℝ)) (hW : IsOpen W) :
    IsOpen (psi f e '' (W ∩ {z | 0 < z.2 ∧ z.2 < 1})) := by
  have h1 : IsOpen (e '' Wc f W) := e.isOpenMap _ (Wc_open f W hW)
  obtain ⟨G, hG, hGe⟩ := isOpen_induced_iff.mp h1
  have : psi f e '' (W ∩ {z | 0 < z.2 ∧ z.2 < 1}) = G ∩ (Subtype.val ∘ e) '' cylinderInterior f := by
    ext x
    constructor
    · rintro ⟨⟨a, t⟩, ⟨hw, h0, h1⟩, rfl⟩
      rw [psi_eq f e a t h0.le h1]
      constructor
      · have : e (Sum.inl (a, ⟨t, h0.le, h1⟩)) ∈ Subtype.val ⁻¹' G := by
          rw [hGe]; exact ⟨_, ⟨a, ⟨t, h0.le, h1⟩, h0, hw, rfl⟩, rfl⟩
        exact this
      · exact ⟨Sum.inl (a, ⟨t, h0.le, h1⟩), h0, rfl⟩
    · rintro ⟨hxG, c, hc, rfl⟩
      have : e c ∈ Subtype.val ⁻¹' G := hxG
      rw [hGe] at this
      obtain ⟨c', ⟨a, t, h0, hw, rfl⟩, hcc⟩ := this
      have := e.injective hcc
      subst this
      refine ⟨(a, t.val), ⟨hw, h0, t.2.2⟩, ?_⟩
      rw [psi_eq f e a t.val t.2.1 t.2.2]
      rfl
  rw [this]
  exact hG.inter hV

end Cyl


section Final
open OMA.S_mo_496669

noncomputable def cmap (s : ℝ) : X := qmap (.inl (projIcc 0 1 zero_le_one s))

lemma cmap_cont : Continuous cmap := qcont.comp (continuous_inl.comp continuous_projIcc)

lemma cmap_eq (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : cmap s = .inl ⟨s, h0, h1⟩ := by
  unfold cmap; rw [projIcc_of_mem _ ⟨h0, h1⟩]; rfl

noncomputable def dmap (k : ℕ) (r : ℝ) : X := qmap (.inr ⟨k, clampB (fun _ => r)⟩)

lemma dmap_cont (k : ℕ) : Continuous (dmap k) :=
  qcont.comp (continuous_inr.comp ((continuous_sigmaMk (i := k)).comp
    (clampB_cont.comp (continuous_pi fun _ => continuous_id))))

def Dk (k : ℕ) : Set X := {y | ∃ x : B2, y = .inr (k, x)}

lemma Dk_open (k : ℕ) : IsOpen (Dk k) := by
  rw [open_iff, isOpen_sum_iff]
  constructor
  · convert isOpen_empty
    ext t
    simp only [mem_preimage, mem_empty_iff_false, iff_false, Dk, mem_ofPred_eq]
    rintro ⟨x, hx⟩
    exact Sum.inl_ne_inr hx
  · rw [isOpen_sigma_iff]
    intro j
    have : (Sigma.mk j ⁻¹' (Sum.inr ⁻¹' (qmap ⁻¹' Dk k))) =
        {x : CB2 | ‖x.1‖ < 1} ∩ {_x | j = k} := by
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, Dk]
      by_cases h : ‖x.1‖ < 1
      · rw [q_lt j x h]
        constructor
        · rintro ⟨y, hy⟩
          exact ⟨h, (Prod.mk.inj (Sum.inr.inj hy)).1⟩
        · rintro ⟨-, rfl⟩
          exact ⟨_, rfl⟩
      · rw [q_ge j x h]
        constructor
        · rintro ⟨y, hy⟩; exact absurd hy Sum.inl_ne_inr
        · rintro ⟨h', -⟩; exact absurd h' h
    rw [this]
    exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      isOpen_const

lemma wpt_val (k : ℕ) : (wpt k).val = wv k := rfl

lemma accL (k : ℕ) (G : Set X) (hG : IsOpen G) (hp : (Sum.inl (wpt k) : X) ∈ G) :
    (G ∩ piX ⁻¹' Iio (wv k)).Nonempty := by
  have hw0 := wv_pos k
  have hw1 := wv_le k
  have hc : cmap (wv k) ∈ G := by rw [cmap_eq _ hw0.le (by linarith)]; exact hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hG.preimage cmap_cont) (wv k) hc
  have hm : 0 < min ε (wv k) := lt_min hε hw0
  have hm1 := min_le_left ε (wv k)
  have hm2 := min_le_right ε (wv k)
  set t := wv k - min ε (wv k) / 2
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have ht1 : t ≤ 1 := by simp only [t]; linarith
  have htG : cmap t ∈ G := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> simp only [t] <;> linarith)
  refine ⟨cmap t, htG, ?_⟩
  rw [cmap_eq t ht0 ht1]
  show t < wv k
  simp only [t]; linarith

lemma accR (k : ℕ) (G : Set X) (hG : IsOpen G) (hp : (Sum.inl (wpt k) : X) ∈ G) :
    (G ∩ piX ⁻¹' Ioi (wv k)).Nonempty := by
  have hw0 := wv_pos k
  have hw1 := wv_le k
  have hc : cmap (wv k) ∈ G := by rw [cmap_eq _ hw0.le (by linarith)]; exact hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hG.preimage cmap_cont) (wv k) hc
  have hm : 0 < min ε (1/2) := lt_min hε (by norm_num)
  have hm1 := min_le_left ε (1/2)
  have hm2 := min_le_right ε (1/2 : ℝ)
  set t := wv k + min ε (1/2) / 2
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have ht1 : t ≤ 1 := by simp only [t]; linarith
  have htG : cmap t ∈ G := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> simp only [t] <;> linarith)
  refine ⟨cmap t, htG, ?_⟩
  rw [cmap_eq t ht0 ht1]
  show wv k < t
  simp only [t]; linarith

lemma normc (r : ℝ) : ‖(fun _ : Fin 2 => r)‖ = |r| := by
  rw [pi_norm_const, Real.norm_eq_abs]

lemma accD (k : ℕ) (G : Set X) (hG : IsOpen G) (hp : (Sum.inl (wpt k) : X) ∈ G) :
    (G ∩ Dk k).Nonempty := by
  have hd1 : dmap k 1 = Sum.inl (wpt k) := by
    have h1 : ‖(fun _ : Fin 2 => (1:ℝ))‖ = 1 := by rw [normc]; simp
    have hcl : clampB (fun _ => 1) = ⟨fun _ => 1, mem_closedBall_zero_iff.mpr h1.le⟩ :=
      Subtype.ext (clampB_of _ h1.le)
    unfold dmap
    rw [hcl]
    exact q_ge k _ (by show ¬ ‖(fun _ : Fin 2 => (1:ℝ))‖ < 1; rw [h1]; exact lt_irrefl _)
  have hc : dmap k 1 ∈ G := by rw [hd1]; exact hp
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hG.preimage (dmap_cont k)) 1 hc
  have hm : 0 < min ε 1 := lt_min hε (by norm_num)
  have hm1 := min_le_left ε 1
  have hm2 := min_le_right ε (1 : ℝ)
  set r := 1 - min ε 1 / 2
  have hrG : dmap k r ∈ G := hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> simp only [r] <;> linarith)
  refine ⟨dmap k r, hrG, ?_⟩
  have hr : (fun _ : Fin 2 => r) ∈ Metric.ball (0 : Fin 2 → ℝ) 1 := by
    rw [mem_ball_zero_iff, normc, abs_lt]; constructor <;> simp only [r] <;> linarith
  unfold dmap
  rw [pe2_ball k _ hr]
  exact ⟨_, rfl⟩

lemma X_cover (k : ℕ) (y : X) (hy : y ≠ Sum.inl (wpt k)) :
    y ∈ piX ⁻¹' Iio (wv k) ∪ (piX ⁻¹' Ioi (wv k) ∪ Dk k) := by
  rcases y with t | ⟨j, x⟩
  · have : t.val ≠ wv k := fun h => hy (congrArg Sum.inl (Subtype.ext h))
    rcases lt_or_gt_of_ne this with h | h
    · left; exact h
    · right; left; exact h
  · by_cases hj : j = k
    · subst hj; right; right; exact ⟨x, rfl⟩
    · have : wv j ≠ wv k := fun h => hj (wv_inj h)
      rcases lt_or_gt_of_ne this with h | h
      · left; exact h
      · right; left; exact h

lemma Y_mem (y : X) (hy : y ∈ (Topology.CWComplex.skeletonLT (univ : Set X) 1 : Set X)) :
    piX y = 0 ∨ piX y = 1 := by
  obtain ⟨m, hm, j, hj⟩ := Topology.CWComplex.mem_skeletonLT_iff.mp hy
  have hm' : m < 1 := by exact_mod_cast hm
  have hm0 : m = 0 := by omega
  subst hm0
  obtain ⟨x, -, rfl⟩ := hj
  have : ∀ b : Bool, piX (pt0 b) = 0 ∨ piX (pt0 b) = 1 := by
    intro b; cases b <;> simp [pt0, piX, i0, i1]
  exact this j

def x0 : X := Sum.inl i0

lemma Y_has0 : x0 ∈ (Topology.CWComplex.skeletonLT (univ : Set X) 1 : Set X) := by
  apply Topology.CWComplex.mem_skeletonLT_iff.mpr
  refine ⟨0, by norm_num, (false : Bool), ?_⟩
  show _ ∈ mapC 0 false '' Metric.ball 0 1
  exact ⟨0, by simp, rfl⟩

theorem key : ¬ HasMappingCylinderNeighborhood
    ((Topology.CWComplex.skeletonLT (univ : Set X) 1 : Set X)) := by
  rintro ⟨N, -, -, A, tA, f, -, e, he, hV⟩
  have h0V : cmap 0 ∈ (Subtype.val ∘ e) '' cylinderInterior f := by
    refine ⟨cylinderTarget f ⟨x0, Y_has0⟩, trivial, ?_⟩
    rw [Function.comp_apply, he, cmap_eq 0 le_rfl zero_le_one]
    rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV.preimage cmap_cont) 0 h0V
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have hw0 := wv_pos k
  have hw1 := wv_le k
  have hwk : wv k < δ := by
    refine lt_of_le_of_lt ?_ hk
    unfold wv
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpc : cmap (wv k) = Sum.inl (wpt k) := cmap_eq _ hw0.le (by linarith)
  have hpV : (Sum.inl (wpt k) : X) ∈ (Subtype.val ∘ e) '' cylinderInterior f := by
    rw [← hpc]; apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hw0]; exact hwk
  obtain ⟨z, hz, hzp⟩ := hpV
  rcases z with ⟨a0, s⟩ | y
  · have hs0 : 0 < s.val := hz
    have hs1 : s.val < 1 := s.2.2
    have hψp : psi f e (a0, s.val) = Sum.inl (wpt k) := by
      rw [psi_eq f e a0 s.val s.2.1 s.2.2]; exact hzp
    have lift : ∀ S : Set X, (∀ G : Set X, IsOpen G → (Sum.inl (wpt k) : X) ∈ G → (G ∩ S).Nonempty) →
        ∀ W, IsOpen W → (a0, s.val) ∈ W → (W ∩ psi f e ⁻¹' S).Nonempty := by
      intro S hS W hW hmem
      obtain ⟨y, ⟨z, hz, rfl⟩, hyS⟩ := hS _ (psi_open f e hV W hW)
        ⟨(a0, s.val), ⟨hmem, hs0, hs1⟩, hψp⟩
      exact ⟨z, hz.1, hyS⟩
    have dLR : Disjoint (piX ⁻¹' Iio (wv k)) (piX ⁻¹' Ioi (wv k)) :=
      by
        rw [Set.disjoint_left]
        intro y h1 h2
        exact lt_asymm (show piX y < wv k from h1) (show wv k < piX y from h2)
    have dLD : Disjoint (piX ⁻¹' Iio (wv k)) (Dk k) := by
      rw [Set.disjoint_left]
      rintro y h1 ⟨x, rfl⟩
      exact lt_irrefl (wv k) h1
    have dRD : Disjoint (piX ⁻¹' Ioi (wv k)) (Dk k) := by
      rw [Set.disjoint_left]
      rintro y h1 ⟨x, rfl⟩
      exact lt_irrefl (wv k) h1
    refine tri a0 s.val hs0 hs1 (psi f e ⁻¹' (piX ⁻¹' Iio (wv k)))
      (psi f e ⁻¹' (piX ⁻¹' Ioi (wv k))) (psi f e ⁻¹' Dk k)
      ((isOpen_Iio.preimage piX_cont).preimage (psi_cont f e))
      ((isOpen_Ioi.preimage piX_cont).preimage (psi_cont f e))
      ((Dk_open k).preimage (psi_cont f e))
      (dLR.preimage _) (dLD.preimage _) (dRD.preimage _) ?_ ?_ ?_ ?_
      (lift _ (accL k)) (lift _ (accR k)) (lift _ (accD k))
    · intro a t h0 h1 hne
      have hne' : psi f e (a, t) ≠ Sum.inl (wpt k) := by
        intro heq
        exact hne (psi_inj f e a a0 t s.val h0.le h1 s.2.1 s.2.2 (heq.trans hψp.symm))
      exact X_cover k _ hne'
    · intro h
      have h' : piX (psi f e (a0, s.val)) < wv k := h
      rw [hψp] at h'; exact lt_irrefl (wv k) h'
    · intro h
      have h' : wv k < piX (psi f e (a0, s.val)) := h
      rw [hψp] at h'; exact lt_irrefl (wv k) h'
    · intro h
      obtain ⟨x, hx⟩ := h
      rw [hψp] at hx; exact Sum.inl_ne_inr hx
  · exfalso
    have hyp : y.val = Sum.inl (wpt k) := (he y).symm.trans hzp
    have h := Y_mem y.val y.2
    rw [hyp] at h
    change wv k = 0 ∨ wv k = 1 at h
    rcases h with h | h <;> linarith

end Final

end OMAProof

theorem OMA.solution : type_of% @OMA.S_mo_496669.main :=
  ⟨OMAProof.X, OMAProof.topX, inferInstance, OMAProof.cw,
    Topology.CWComplex.skeletonLT _ 1, OMAProof.key⟩
