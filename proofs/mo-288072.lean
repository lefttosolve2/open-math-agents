import OMAStatements.S_mo_288072

-- Credit: @faddat

/-- The counterexample ring: all functions `ℝ → ℝ` (with pointwise operations). -/
def OMA.Fn288072 : Type := ℝ → ℝ

noncomputable instance OMA.instCommRing288072 : CommRing OMA.Fn288072 :=
  inferInstanceAs (CommRing (ℝ → ℝ))

/-- The part of the support of `f` inside `(0, 1]`. -/
def OMA.supp288072 (f : OMA.Fn288072) : Set ℝ := {t | f t ≠ 0} ∩ Set.Ioc 0 1

/-- The outer Lebesgue measure of the support of `f` inside `(0, 1]`. -/
noncomputable def OMA.phi288072 (f : OMA.Fn288072) : ℝ :=
  (MeasureTheory.volume (OMA.supp288072 f)).toReal

theorem OMA.volIoc_ne_top288072 (a b : ℝ) : MeasureTheory.volume (Set.Ioc a b) ≠ ⊤ := by
  rw [Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

theorem OMA.toReal_mono288072 {A B : Set ℝ} (h : A ⊆ B) (hB : MeasureTheory.volume B ≠ ⊤) :
    (MeasureTheory.volume A).toReal ≤ (MeasureTheory.volume B).toReal :=
  ENNReal.toReal_mono hB (MeasureTheory.measure_mono h)

theorem OMA.supp_fin288072 (f : OMA.Fn288072) :
    MeasureTheory.volume (OMA.supp288072 f) ≠ ⊤ :=
  ne_top_of_le_ne_top (OMA.volIoc_ne_top288072 0 1)
    (MeasureTheory.measure_mono Set.inter_subset_right)

theorem OMA.phi_nonneg288072 (f : OMA.Fn288072) : 0 ≤ OMA.phi288072 f := ENNReal.toReal_nonneg

theorem OMA.phi_zero288072 : OMA.phi288072 0 = 0 := by
  have : OMA.supp288072 0 = ∅ := by
    ext t
    simp only [OMA.supp288072, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h
    exact absurd rfl h
  simp [OMA.phi288072, this]

theorem OMA.phi_neg288072 (f : OMA.Fn288072) : OMA.phi288072 (-f) = OMA.phi288072 f := by
  have : OMA.supp288072 (-f) = OMA.supp288072 f := by
    ext t
    have h1 : (-f) t = -(f t) := rfl
    simp [OMA.supp288072, h1]
  simp [OMA.phi288072, this]

theorem OMA.phi_add288072 (f g : OMA.Fn288072) :
    OMA.phi288072 (f + g) ≤ OMA.phi288072 f + OMA.phi288072 g := by
  have hsub : OMA.supp288072 (f + g) ⊆ OMA.supp288072 f ∪ OMA.supp288072 g := by
    rintro t ⟨ht, hI⟩
    have h1 : (f + g) t = f t + g t := rfl
    simp only [Set.mem_ofPred_eq, h1] at ht
    by_cases hf : f t = 0
    · right
      refine ⟨?_, hI⟩
      simp only [Set.mem_ofPred_eq]
      intro hg
      apply ht
      rw [hf, hg, add_zero]
    · left
      exact ⟨hf, hI⟩
  have hfin : MeasureTheory.volume (OMA.supp288072 f) + MeasureTheory.volume (OMA.supp288072 g) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨OMA.supp_fin288072 f, OMA.supp_fin288072 g⟩
  unfold OMA.phi288072
  rw [← ENNReal.toReal_add (OMA.supp_fin288072 f) (OMA.supp_fin288072 g)]
  exact ENNReal.toReal_mono hfin
    ((MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _))

theorem OMA.phi_mul_le_left288072 (f g : OMA.Fn288072) :
    OMA.phi288072 (f * g) ≤ OMA.phi288072 f := by
  apply OMA.toReal_mono288072 _ (OMA.supp_fin288072 f)
  rintro t ⟨ht, hI⟩
  have h1 : (f * g) t = f t * g t := rfl
  simp only [Set.mem_ofPred_eq, h1] at ht
  exact ⟨left_ne_zero_of_mul ht, hI⟩

theorem OMA.phi_mul_le_right288072 (f g : OMA.Fn288072) :
    OMA.phi288072 (f * g) ≤ OMA.phi288072 g := by
  apply OMA.toReal_mono288072 _ (OMA.supp_fin288072 g)
  rintro t ⟨ht, hI⟩
  have h1 : (f * g) t = f t * g t := rfl
  simp only [Set.mem_ofPred_eq, h1] at ht
  exact ⟨right_ne_zero_of_mul ht, hI⟩

noncomputable instance OMA.instPMS288072 : PseudoMetricSpace OMA.Fn288072 where
  dist f g := OMA.phi288072 (f - g)
  dist_self f := by
    show OMA.phi288072 (f - f) = 0
    rw [sub_self]
    exact OMA.phi_zero288072
  dist_comm f g := by
    show OMA.phi288072 (f - g) = OMA.phi288072 (g - f)
    rw [← OMA.phi_neg288072 (g - f), neg_sub]
  dist_triangle f g h := by
    show OMA.phi288072 (f - h) ≤ OMA.phi288072 (f - g) + OMA.phi288072 (g - h)
    have : f - h = (f - g) + (g - h) := by ring
    rw [this]
    exact OMA.phi_add288072 _ _

theorem OMA.dist_def288072 (f g : OMA.Fn288072) : dist f g = OMA.phi288072 (f - g) := rfl

theorem OMA.dist_add288072 (a b a' b' : OMA.Fn288072) :
    dist (a + b) (a' + b') ≤ dist a a' + dist b b' := by
  rw [OMA.dist_def288072, OMA.dist_def288072, OMA.dist_def288072]
  have : a + b - (a' + b') = (a - a') + (b - b') := by ring
  rw [this]
  exact OMA.phi_add288072 _ _

theorem OMA.dist_mul288072 (a b a' b' : OMA.Fn288072) :
    dist (a * b) (a' * b') ≤ dist a a' + dist b b' := by
  rw [OMA.dist_def288072, OMA.dist_def288072, OMA.dist_def288072]
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]
  exact (OMA.phi_add288072 _ _).trans
    (add_le_add (OMA.phi_mul_le_left288072 _ _) (OMA.phi_mul_le_right288072 _ _))

theorem OMA.dist_neg288072 (a b : OMA.Fn288072) : dist (-a) (-b) = dist a b := by
  rw [OMA.dist_def288072, OMA.dist_def288072]
  have : -a - -b = -(a - b) := by ring
  rw [this, OMA.phi_neg288072]

theorem OMA.isTopologicalRing288072 : IsTopologicalRing OMA.Fn288072 where
  continuous_add := by
    rw [Metric.continuous_iff]
    intro q ε hε
    refine ⟨ε / 2, by positivity, fun p hp => ?_⟩
    have h1 : dist p.1 q.1 < ε / 2 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hp
    have h2 : dist p.2 q.2 < ε / 2 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hp
    have := OMA.dist_add288072 p.1 p.2 q.1 q.2
    show dist (p.1 + p.2) (q.1 + q.2) < ε
    linarith
  continuous_mul := by
    rw [Metric.continuous_iff]
    intro q ε hε
    refine ⟨ε / 2, by positivity, fun p hp => ?_⟩
    have h1 : dist p.1 q.1 < ε / 2 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_left _ _) hp
    have h2 : dist p.2 q.2 < ε / 2 := lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hp
    have := OMA.dist_mul288072 p.1 p.2 q.1 q.2
    show dist (p.1 * p.2) (q.1 * q.2) < ε
    linarith
  continuous_neg := by
    rw [Metric.continuous_iff]
    intro q ε hε
    refine ⟨ε, hε, fun p hp => ?_⟩
    rw [OMA.dist_neg288072]
    exact hp

/-- The function vanishing exactly on `(a, b]`. -/
noncomputable def OMA.cut288072 (a b : ℝ) : OMA.Fn288072 :=
  fun t => if a < t ∧ t ≤ b then 0 else 1

theorem OMA.dist_cut288072 (a b : ℝ) (hab : a ≤ b) : dist (OMA.cut288072 a b) 1 ≤ b - a := by
  rw [OMA.dist_def288072]
  have hsub : OMA.supp288072 (OMA.cut288072 a b - 1) ⊆ Set.Ioc a b := by
    rintro t ⟨ht, -⟩
    have h1 : (OMA.cut288072 a b - 1) t = (if a < t ∧ t ≤ b then (0 : ℝ) else 1) - 1 := rfl
    simp only [Set.mem_ofPred_eq, h1] at ht
    by_contra hmem
    have hmem' : ¬ (a < t ∧ t ≤ b) := hmem
    apply ht
    rw [if_neg hmem', sub_self]
  have := OMA.toReal_mono288072 hsub (OMA.volIoc_ne_top288072 a b)
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at this
  exact this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288072.main) := by
  intro h
  let _ : IsTopologicalRing OMA.Fn288072 := OMA.isTopologicalRing288072
  let N : Set OMA.Fn288072 := {f | 0 < OMA.phi288072 f}
  have hphi : ∀ f : OMA.Fn288072, OMA.phi288072 f = dist f 0 := by
    intro f
    rw [OMA.dist_def288072, sub_zero]
  have hNopen : IsOpen N := by
    have : N = {f : OMA.Fn288072 | (0 : ℝ) < dist f 0} := by
      ext f
      simp only [N, Set.mem_ofPred_eq, hphi]
    rw [this]
    exact isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hNsys : ∀ x ∈ N, ∃ f : OMA.Fn288072, x * f * x ∈ N := by
    intro x hx
    refine ⟨1, ?_⟩
    have hsupp : OMA.supp288072 (x * x) = OMA.supp288072 x := by
      ext t
      have h1 : (x * x) t = x t * x t := rfl
      simp [OMA.supp288072, h1]
    show 0 < OMA.phi288072 (x * 1 * x)
    rw [mul_one]
    unfold OMA.phi288072
    rw [hsupp]
    exact hx
  have h1N : (1 : OMA.Fn288072) ∈ N := by
    have hsupp : OMA.supp288072 1 = Set.Ioc 0 1 := by
      ext t
      have h1 : (1 : OMA.Fn288072) t = 1 := rfl
      simp [OMA.supp288072, h1]
    show 0 < OMA.phi288072 1
    unfold OMA.phi288072
    rw [hsupp, Real.volume_Ioc]
    norm_num
  obtain ⟨M, hMopen, hMsys, h1M, hMN⟩ := h OMA.Fn288072 N hNopen hNsys 1 h1N
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hMopen 1 h1M
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcut : ∀ k : ℕ, OMA.cut288072 ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) ∈ M := by
    intro k
    apply hball
    rw [Metric.mem_ball]
    have hle : (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
      apply div_le_div_of_nonneg_right _ hnpos.le
      linarith
    have := OMA.dist_cut288072 _ _ hle
    have heq : ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    rw [heq] at this
    linarith
  have hP : ∀ k : ℕ, ∃ m ∈ M, ∀ t : ℝ, 0 < t → t ≤ (k : ℝ) / ((n : ℝ) + 1) → m t = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, h1M, fun t ht0 ht => ?_⟩
      simp at ht
      linarith
    | succ k ih =>
      obtain ⟨m, hm, hz⟩ := ih
      obtain ⟨g, hg⟩ := hMsys m hm _ (hcut k)
      refine ⟨_, hg, fun t ht0 ht => ?_⟩
      show m t * g t * (if (k : ℝ) / ((n : ℝ) + 1) < t ∧ t ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1)
        then (0 : ℝ) else 1) = 0
      by_cases hk : t ≤ (k : ℝ) / ((n : ℝ) + 1)
      · rw [hz t ht0 hk]
        simp
      · have ht' : t ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
          push_cast at ht
          exact ht
        rw [if_pos ⟨not_le.mp hk, ht'⟩]
        simp
  obtain ⟨m, hm, hz⟩ := hP (n + 1)
  have hmN : 0 < OMA.phi288072 m := hMN hm
  have hsupp : OMA.supp288072 m = ∅ := by
    ext t
    simp only [OMA.supp288072, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioc,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hne ht0 ht1
    apply hne
    apply hz t ht0
    push_cast
    rw [div_self hnpos.ne']
    exact ht1
  unfold OMA.phi288072 at hmN
  rw [hsupp] at hmN
  simp at hmN
