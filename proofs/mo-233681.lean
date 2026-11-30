import OMAStatements.S_mo_233681

namespace ZetaAux

def Gs : Set (ℝ × ℝ) := {p | p.1 = 0 ∨ ∃ k : ℤ, p.2 = k * p.1}

abbrev GG := {p : ℝ × ℝ // p ∈ Gs}

lemma Gs_closed : IsClosed Gs := by
  have hcl : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have hopen : IsOpen ({q : ℝ × ℝ | q.1 ≠ 0} ∩
      (fun q : ℝ × ℝ => q.2 / q.1) ⁻¹' (Set.range ((↑) : ℤ → ℝ))ᶜ) := by
    apply ContinuousOn.isOpen_inter_preimage
    · exact ContinuousOn.div continuous_snd.continuousOn continuous_fst.continuousOn
        (fun q hq => hq)
    · exact isOpen_ne_fun continuous_fst continuous_const
    · exact hcl.isOpen_compl
  rw [← isOpen_compl_iff]
  convert hopen using 1
  ext q
  simp only [Gs, Set.mem_compl_iff, Set.mem_setOf_eq, not_or, not_exists, Set.mem_inter_iff,
    Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨h0, hk⟩
    refine ⟨h0, fun k hk' => hk k ?_⟩
    rw [hk', div_mul_cancel₀ _ h0]
  · rintro ⟨h0, hk⟩
    refine ⟨h0, fun k hk' => hk k ?_⟩
    rw [hk', mul_div_cancel_right₀ _ h0]

instance : LocallyCompactSpace GG := Gs_closed.locallyCompactSpace

def π0 (p : GG) : ℝ := p.1.1

lemma π0_cont : Continuous π0 := continuous_fst.comp continuous_subtype_val

lemma mem_add {p q : ℝ × ℝ} (hp : p ∈ Gs) (hq : q ∈ Gs) (h : p.1 = q.1) :
    (p.1, p.2 + q.2) ∈ Gs := by
  rcases hp with hp | ⟨k, hk⟩
  · exact Or.inl hp
  rcases hq with hq | ⟨l, hl⟩
  · exact Or.inl (h.trans hq)
  · refine Or.inr ⟨k + l, ?_⟩
    simp only
    rw [hk, hl, ← h]
    push_cast
    ring

lemma mem_neg {p : ℝ × ℝ} (hp : p ∈ Gs) : (p.1, -p.2) ∈ Gs := by
  rcases hp with hp | ⟨k, hk⟩
  · exact Or.inl hp
  · refine Or.inr ⟨-k, ?_⟩
    simp only
    rw [hk]
    push_cast
    ring

def e0 (x : ℝ) : GG := ⟨(x, 0), Or.inr ⟨0, by simp⟩⟩

noncomputable def mul0 (g h : GG) : GG :=
  if hh : g.1.1 = h.1.1 then ⟨(g.1.1, g.1.2 + h.1.2), mem_add g.2 h.2 hh⟩ else g

def inv0 (g : GG) : GG := ⟨(g.1.1, -g.1.2), mem_neg g.2⟩

lemma mul0_val {g h : GG} (hh : g.1.1 = h.1.1) : (mul0 g h).1 = (g.1.1, g.1.2 + h.1.2) := by
  rw [mul0, dif_pos hh]

lemma unit_l (g : GG) : mul0 (e0 (π0 g)) g = g :=
  Subtype.ext (by rw [mul0_val (g := e0 (π0 g)) (h := g) rfl]; simp [e0, π0])

lemma unit_r (g : GG) : mul0 g (e0 (π0 g)) = g :=
  Subtype.ext (by rw [mul0_val (g := g) (h := e0 (π0 g)) rfl]; simp [e0, π0])

lemma inv_l (g : GG) : mul0 (inv0 g) g = e0 (π0 g) :=
  Subtype.ext (by rw [mul0_val (g := inv0 g) (h := g) rfl]; simp [e0, π0, inv0])

lemma inv_r (g : GG) : mul0 g (inv0 g) = e0 (π0 g) :=
  Subtype.ext (by rw [mul0_val (g := g) (h := inv0 g) rfl]; simp [e0, π0, inv0])

lemma isOpenMap_π0 : IsOpenMap π0 := by
  intro W hW
  rw [Metric.isOpen_iff]
  rintro _ ⟨p, hpW, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW p hpW
  have hp : p.1.1 = 0 ∨ ∃ k : ℤ, p.1.2 = k * p.1.1 := p.2
  rcases hp with h0 | ⟨k, hk⟩
  · refine ⟨r, hr, fun t ht => ?_⟩
    have htr : |t| < r := by simpa [π0, h0, Real.dist_eq] using ht
    by_cases ht0 : t = 0
    · exact ⟨p, hpW, by simp [π0, h0, ht0]⟩
    · refine ⟨⟨(t, ⌊p.1.2 / t⌋ * t), Or.inr ⟨⌊p.1.2 / t⌋, rfl⟩⟩, hball ?_, rfl⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq,
        Real.dist_eq]
      simp only
      constructor
      · rw [h0, sub_zero]; exact htr
      · have hfl1 := Int.floor_le (p.1.2 / t)
        have hfl2 := Int.lt_floor_add_one (p.1.2 / t)
        have habs : |(⌊p.1.2 / t⌋ : ℝ) - p.1.2 / t| < 1 := by
          rw [abs_lt]; constructor <;> linarith
        have heq : (⌊p.1.2 / t⌋ : ℝ) * t - p.1.2 = t * ((⌊p.1.2 / t⌋ : ℝ) - p.1.2 / t) := by
          rw [mul_sub, mul_comm t (p.1.2 / t), div_mul_cancel₀ _ ht0]; ring
        rw [heq, abs_mul]
        have htpos : 0 < |t| := abs_pos.mpr ht0
        calc |t| * _ < |t| * 1 := mul_lt_mul_of_pos_left habs htpos
          _ = |t| := mul_one _
          _ < r := htr
  · have hk1 : 0 < |(k : ℝ)| + 1 := by positivity
    refine ⟨r / (|(k : ℝ)| + 1), by positivity, fun t ht => ?_⟩
    refine ⟨⟨(t, k * t), Or.inr ⟨k, rfl⟩⟩, hball ?_, rfl⟩
    have hd : |t - p.1.1| < r / (|(k : ℝ)| + 1) := by simpa [π0, Real.dist_eq] using ht
    have h1 : |t - p.1.1| * (|(k : ℝ)| + 1) < r := by rwa [lt_div_iff₀ hk1] at hd
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only
    rw [hk, show (k : ℝ) * t - k * p.1.1 = k * (t - p.1.1) by ring, abs_mul]
    have ha := abs_nonneg (t - p.1.1)
    have hb := abs_nonneg (k : ℝ)
    constructor <;> nlinarith

lemma const_of_int {α : Type} [TopologicalSpace α] [PreconnectedSpace α] (F : α → ℝ)
    (hF : Continuous F) (hint : ∀ a, ∃ k : ℤ, F a = k) (a b : α) : F a = F b := by
  by_contra hne
  have hpc : IsPreconnected (Set.range F) := isPreconnected_range hF
  have key : ∀ x y : α, F x < F y → False := by
    intro x y hxy
    obtain ⟨m, hm⟩ := hint x
    obtain ⟨n, hn⟩ := hint y
    have hmn : m < n := by rw [hm, hn] at hxy; exact_mod_cast hxy
    have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Int.add_one_le_of_lt hmn
    have hmem : (m : ℝ) + 1 / 2 ∈ Set.range F :=
      hpc.Icc_subset ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨by rw [hm]; linarith, by rw [hn]; linarith⟩
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨j, hj⟩ := hint z
    rw [hj] at hz
    rcases le_or_gt j m with h | h
    · have : (j : ℝ) ≤ m := by exact_mod_cast h
      linarith
    · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt h
      linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key a b h
  · exact key b a h

def g0 : GG := ⟨(0, 1), Or.inl rfl⟩

lemma no_section (U : Set ℝ) (hU : IsOpen U) (s : U → GG) (hs : Continuous s)
    (hπ : ∀ u, π0 (s u) = u) (u0 : U) (hu0 : s u0 = g0) : False := by
  have hu00 : (u0 : ℝ) = 0 := by
    have := hπ u0
    rw [hu0] at this
    exact this.symm
  obtain ⟨δ, hδ, hballU⟩ := Metric.isOpen_iff.mp hU 0 (by rw [← hu00]; exact u0.2)
  have hsub : ∀ t : Set.Ioo (0 : ℝ) δ, (t : ℝ) ∈ U := by
    intro t
    apply hballU
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos t.2.1]
    exact t.2.2
  let σ : Set.Ioo (0 : ℝ) δ → GG := fun t => s ⟨t, hsub t⟩
  have hσ : Continuous σ := hs.comp (continuous_subtype_val.subtype_mk _)
  have hσπ : ∀ t, (σ t).1.1 = t := fun t => hπ ⟨t, hsub t⟩
  let F : Set.Ioo (0 : ℝ) δ → ℝ := fun t => (σ t).1.2 / (t : ℝ)
  have hF : Continuous F :=
    ((continuous_snd.comp continuous_subtype_val).comp hσ).div continuous_subtype_val
      (fun t => t.2.1.ne')
  have hint : ∀ t, ∃ k : ℤ, F t = k := by
    intro t
    have hm : (σ t).1.1 = 0 ∨ ∃ k : ℤ, (σ t).1.2 = k * (σ t).1.1 := (σ t).2
    rw [hσπ] at hm
    rcases hm with h | ⟨k, hk⟩
    · exact absurd h t.2.1.ne'
    · exact ⟨k, by simp only [F]; rw [hk, mul_div_cancel_right₀ _ t.2.1.ne']⟩
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) δ) := Subtype.preconnectedSpace isPreconnected_Ioo
  let t₁ : Set.Ioo (0 : ℝ) δ := ⟨δ / 2, by constructor <;> linarith⟩
  obtain ⟨k0, hk0⟩ := hint t₁
  have hval : ∀ t : Set.Ioo (0 : ℝ) δ, (σ t).1.2 = k0 * t := by
    intro t
    have h1 : F t = k0 := (const_of_int F hF hint t t₁).trans hk0
    simp only [F] at h1
    rw [div_eq_iff t.2.1.ne'] at h1
    exact h1
  obtain ⟨η, hη, hcont⟩ := Metric.continuous_iff.mp hs u0 (1 / 2) (by norm_num)
  have hK : 0 < |(k0 : ℝ)| + 1 := by positivity
  set t : ℝ := min (δ / 2) (min (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1)))) with ht
  have htpos : 0 < t := by positivity
  have htδ : t < δ := by
    have := min_le_left (δ / 2) (min (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1)))); linarith
  have htη : t < η := by
    have h1 := min_le_right (δ / 2) (min (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1))))
    have h2 := min_le_left (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1)))
    linarith
  have htk : t * (2 * (|(k0 : ℝ)| + 1)) ≤ 1 := by
    have h1 := min_le_right (δ / 2) (min (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1))))
    have h2 := min_le_right (η / 2) (1 / (2 * (|(k0 : ℝ)| + 1)))
    rw [← le_div_iff₀ (by positivity)]
    linarith
  let tt : Set.Ioo (0 : ℝ) δ := ⟨t, htpos, htδ⟩
  have hd : dist (⟨t, hsub tt⟩ : U) u0 < η := by
    rw [Subtype.dist_eq, hu00, Real.dist_eq, sub_zero, abs_of_pos htpos]
    exact htη
  have hc := hcont _ hd
  rw [hu0, Subtype.dist_eq, Prod.dist_eq] at hc
  have hc2 := lt_of_le_of_lt (le_max_right _ _) hc
  have hv := hval tt
  change (s ⟨t, hsub tt⟩).1.2 = k0 * t at hv
  rw [Real.dist_eq, hv] at hc2
  simp only [g0] at hc2
  have hkt : |(k0 : ℝ) * t| ≤ |(k0 : ℝ)| * t := by rw [abs_mul, abs_of_pos htpos]
  have := abs_sub_abs_le_abs_sub (1 : ℝ) ((k0 : ℝ) * t)
  rw [abs_sub_comm] at this
  have h1 : |(1 : ℝ)| = 1 := abs_one
  nlinarith [abs_nonneg (k0 : ℝ)]

end ZetaAux

open ZetaAux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233681.main) := by
  intro h
  have hmulc : Continuous (fun p : {p : GG × GG // π0 p.1 = π0 p.2} => mul0 p.1.1 p.1.2) := by
    have : (fun p : {p : GG × GG // π0 p.1 = π0 p.2} => mul0 p.1.1 p.1.2) =
        fun p => ⟨(p.1.1.1.1, p.1.1.1.2 + p.1.2.1.2), mem_add p.1.1.2 p.1.2.2 p.2⟩ := by
      funext p
      exact Subtype.ext (mul0_val p.2)
    rw [this]
    apply Continuous.subtype_mk
    fun_prop
  obtain ⟨U, hU, s, hs, hπ, u0, hu0⟩ := h ℝ GG π0 e0 mul0 inv0 π0_cont isOpenMap_π0
    (fun x => ⟨e0 x, rfl⟩) (fun x => rfl)
    (fun g h hgh => by show (mul0 g h).1.1 = g.1.1; rw [mul0_val hgh]) (fun g => rfl)
    (fun g h k hgh hhk => by
      apply Subtype.ext
      have h1 : (mul0 g h).1.1 = k.1.1 := by rw [mul0_val hgh]; exact hgh.trans hhk
      have h2 : g.1.1 = (mul0 h k).1.1 := by rw [mul0_val hhk]; exact hgh
      rw [mul0_val h1, mul0_val h2, mul0_val hgh, mul0_val hhk]
      simp only [add_assoc])
    (fun g => ⟨unit_l g, unit_r g⟩) (fun g => ⟨inv_l g, inv_r g⟩)
    (fun x => (isClosed_singleton.preimage π0_cont).locallyCompactSpace)
    (Continuous.subtype_mk (by fun_prop) _) hmulc
    (Continuous.subtype_mk (by fun_prop) _) g0
  exact no_section U hU s hs hπ u0 hu0
