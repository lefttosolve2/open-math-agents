import OMAStatements.S_mo_509270
open OMA.S_mo_509270
open scoped Manifold ContDiff Topology
namespace OMAAux_S_mo_509270
open scoped Manifold ContDiff Topology
open MvPolynomial Set

lemma no_interval (a b : ℝ) (hab : a < b) (h : Icc a b ⊆ cantorSet) : False := by
  have hc : Continuous (fun x : Icc a b => cantorSetHomeomorphNatToBool ⟨x.1, h x.2⟩) :=
    cantorSetHomeomorphNatToBool.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
  haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  have h1 := (isPreconnected_range hc).subsingleton
  have h2 := h1 (mem_range_self (⟨a, le_rfl, hab.le⟩ : Icc a b)) (mem_range_self ⟨b, hab.le, le_rfl⟩)
  have h3 := cantorSetHomeomorphNatToBool.injective h2
  exact hab.ne (Subtype.ext_iff.1 h3)

lemma third (x : ℝ) (hx : x ∈ cantorSet) : x / 3 ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨x, hx, rfl⟩

lemma pow_third (k : ℕ) (x : ℝ) (hx : x ∈ cantorSet) : x / 3^k ∈ cantorSet := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := third _ ih
    rwa [div_div, ← pow_succ] at this

lemma cantor_unc : ¬ cantorSet.Countable := by
  intro h
  have : Countable cantorSet := h.to_subtype
  have h2 : Countable (ℕ → Bool) := cantorSetEquivNatToBool.symm.injective.countable
  have h3 : Countable (Set ℕ) := by
    classical
    refine Function.Injective.countable (f := fun (s : Set ℕ) (n : ℕ) => decide (n ∈ s)) ?_
    intro s t hst
    ext n
    have := congrFun hst n
    simpa using this
  obtain ⟨g, hg⟩ := h3.exists_injective_nat
  exact Function.cantor_injective g hg
theorem main_aux : ¬ (∀ (n m d : ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ))
    (p : Fin m → MvPolynomial (Fin n) ℝ),
    m ≤ n → 0 < d → ContDiff ℝ ∞ f →
    (∀ i, TaylorTruncation d (fun x => f x i) (p i)) →
    ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ Ideal.span (Set.range p)) ≤
      ((n - m : ℕ) : WithBot ℕ∞) →
    ∃ U : Set (Fin n → ℝ), IsOpen U ∧ 0 ∈ U ∧
      CountablyManyPieces (n - m) ({x | f x = 0} ∩ U)) := by
  intro h
  obtain ⟨φ, hsup, hφ, hrange⟩ := (isClosed_cantorSet.isOpen_compl).exists_contDiff_support_eq (n := ⊤)
  have hφ0 : ∀ y, φ y = 0 ↔ y ∈ cantorSet := by
    intro y
    have : y ∈ Function.support φ ↔ y ∈ cantorSetᶜ := by rw [hsup]
    rw [Function.mem_support, mem_compl_iff] at this
    exact not_iff_not.1 this
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ => x 0 ^ 2 + x 1 ^ 4 * φ (x 1)
  let p : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ => X 0 ^ 2
  have hf : ContDiff ℝ ∞ f := by
    refine contDiff_pi.2 fun _ => ?_
    have h0 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 0) := contDiff_apply ℝ ℝ 0
    have h1 : ContDiff ℝ ∞ (fun x : Fin 2 → ℝ => x 1) := contDiff_apply ℝ ℝ 1
    have h2 : ContDiff ℝ ∞ φ := hφ.of_le (by exact_mod_cast le_rfl)
    exact (h0.pow 2).add ((h1.pow 4).mul (h2.comp h1))
  have htay : ∀ i, TaylorTruncation 2 (fun x => f x i) (p i) := by
    intro i
    refine ⟨?_, ?_⟩
    · simp [p, totalDegree_X_pow]
    · refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) one_pos] with x hx
      rw [mem_ball_zero_iff] at hx
      have e : f x i - eval x (p i) = x 1 ^ 4 * φ (x 1) := by
        simp [f, p]
      rw [e, one_mul, norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg x) _)]
      have h1 : ‖x 1‖ ≤ ‖x‖ := norm_le_pi_norm x 1
      have h2 : ‖φ (x 1)‖ ≤ 1 := by
        have := hrange (mem_range_self (x 1))
        rw [Real.norm_of_nonneg this.1]
        exact this.2
      calc ‖x 1‖ ^ 4 * ‖φ (x 1)‖ ≤ ‖x‖ ^ 4 * 1 := by
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _) h2 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖x‖ ^ (2+1) := by
            rw [mul_one]
            exact pow_le_pow_of_le_one (norm_nonneg _) hx.le (by norm_num)
  have hdim : ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span (Set.range p)) ≤ ((2 - 1 : ℕ) : WithBot ℕ∞) := by
    have e : Set.range p = {X 0 ^ 2} := Set.range_const
    rw [e]
    have h1 : (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) ∈ nonZeroDivisors (MvPolynomial (Fin 2) ℝ) :=
      mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (X_ne_zero 0))
    have h2 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor h1
    have h3 : ringKrullDim (MvPolynomial (Fin 2) ℝ) = 2 := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp
    rw [h3] at h2
    change ringKrullDim _ ≤ 1
    generalize ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ Ideal.span {(X 0 ^ 2 : MvPolynomial (Fin 2) ℝ)}) = d at h2 ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe d =>
      have h4 : d + 1 ≤ 2 := WithBot.coe_le_coe.1 h2
      have h5 : d ≤ 1 := by
        cases d using ENat.recTopCoe with
        | top => simp at h4
        | coe d =>
          have : d + 1 ≤ 2 := by exact_mod_cast h4
          exact_mod_cast (show d ≤ 1 by omega)
      exact_mod_cast h5
  obtain ⟨U, hU, h0U, pieces, dims, hunion, hpiece⟩ := h 2 1 2 f p (by norm_num) (by norm_num) hf htay hdim
  have hzero : ∀ y ∈ cantorSet, (![0, y] : Fin 2 → ℝ) ∈ {x | f x = 0} := by
    intro y hy
    funext i
    simp [f, (hφ0 y).2 hy]
  have hline : ∀ x : Fin 2 → ℝ, f x = 0 → x 0 = 0 ∧ x 1 ∈ cantorSet := by
    intro x hx
    have h1 : x 0 ^ 2 + x 1 ^ 4 * φ (x 1) = 0 := congrFun hx 0
    have h2 : 0 ≤ x 1 ^ 4 * φ (x 1) :=
      mul_nonneg (by positivity) (hrange (mem_range_self (x 1))).1
    have h3 := sq_nonneg (x 0)
    have h4 : x 0 ^ 2 = 0 := by linarith
    have h5 : x 1 ^ 4 * φ (x 1) = 0 := by linarith
    refine ⟨pow_eq_zero_iff two_ne_zero |>.1 h4, ?_⟩
    rcases mul_eq_zero.1 h5 with h6 | h6
    · rw [pow_eq_zero_iff (by norm_num : 4 ≠ 0)] at h6
      rw [h6]; exact zero_mem_cantorSet
    · exact (hφ0 _).1 h6
  have hcount : ∀ i, (pieces i).Countable := by
    intro i
    obtain ⟨hdle, c, _, hemb⟩ := hpiece i
    letI := c
    have hsub : ∀ x ∈ pieces i, x 0 = 0 ∧ x 1 ∈ cantorSet := by
      intro x hx
      have : x ∈ {x | f x = 0} ∩ U := by
        rw [hunion]; exact mem_iUnion.2 ⟨i, hx⟩
      exact hline x this.1
    have hd : dims i = 0 ∨ dims i = 1 := by omega
    rcases hd with hd | hd
    · have hdisc : DiscreteTopology (pieces i) := by
        refine discreteTopology_iff_isOpen_singleton.2 fun x => ?_
        have e : ({x} : Set (pieces i)) = (chartAt (Fin (dims i) → ℝ) x).source := by
          refine Set.Subset.antisymm ?_ fun y hy => ?_
          · rintro y rfl
            exact mem_chart_source _ _
          · haveI : IsEmpty (Fin (dims i)) := by rw [hd]; infer_instance
            exact (chartAt (Fin (dims i) → ℝ) x).injOn hy (mem_chart_source _ _) (Subsingleton.elim _ _)
        rw [e]
        exact (chartAt (Fin (dims i) → ℝ) x).open_source
      have : Countable (pieces i) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
      exact Set.countable_coe_iff.1 this
    · by_contra hne
      have hne' : (pieces i).Nonempty := by
        by_contra h0
        rw [Set.not_nonempty_iff_eq_empty] at h0
        exact hne (h0 ▸ countable_empty)
      obtain ⟨x0, hx0⟩ := hne'
      set x : pieces i := ⟨x0, hx0⟩
      set ψ := chartAt (Fin (dims i) → ℝ) x with hψ
      have hx : x ∈ ψ.source := mem_chart_source _ _
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ x) (ψ.map_source hx)
      have j0 : Fin (dims i) := ⟨0, by omega⟩
      let γ : ℝ → (Fin (dims i) → ℝ) := fun t => ψ x + fun _ => t
      have hγ : ∀ t ∈ Icc (0:ℝ) (r/2), γ t ∈ ψ.target := by
        intro t ht
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have : γ t - ψ x = fun _ => t := by simp [γ]
        rw [this]
        refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg ht.1).2 fun _ => ?_) (by linarith [ht.2] : t < r)
        rw [Real.norm_of_nonneg ht.1]
      let g : ℝ → ℝ := fun t => (ψ.symm (γ t)).1 1
      have hgc : ContinuousOn g (Icc 0 (r/2)) := by
        have h1 : ContinuousOn (fun t => ψ.symm (γ t)) (Icc 0 (r/2)) :=
          ψ.continuousOn_symm.comp (by fun_prop) hγ
        exact (continuous_apply 1).comp_continuousOn (continuous_subtype_val.comp_continuousOn h1)
      have hr2 : (0:ℝ) ≤ r/2 := by linarith
      have hne01 : g 0 ≠ g (r/2) := by
        intro e
        have h1 := hsub _ (ψ.symm (γ 0)).2
        have h2 := hsub _ (ψ.symm (γ (r/2))).2
        have e2 : ψ.symm (γ 0) = ψ.symm (γ (r/2)) := by
          apply Subtype.ext
          funext k
          fin_cases k
          · exact h1.1.trans h2.1.symm
          · exact e
        have e3 := congrArg ψ e2
        rw [ψ.right_inv (hγ 0 ⟨le_rfl, hr2⟩), ψ.right_inv (hγ _ ⟨hr2, le_rfl⟩)] at e3
        have e4 := congrFun e3 j0
        simp [γ] at e4
        linarith
      have hmem : ∀ t, g t ∈ cantorSet := fun t => (hsub _ (ψ.symm (γ t)).2).2
      have hsubI : uIcc (g 0) (g (r/2)) ⊆ cantorSet := by
        have h1 := intermediate_value_uIcc (f := g) (a := 0) (b := r/2) (by rwa [uIcc_of_le hr2])
        refine h1.trans ?_
        rintro y ⟨t, _, rfl⟩
        exact hmem t
      exact no_interval _ _ (min_lt_max.2 hne01) hsubI
  have hZ : ({x | f x = 0} ∩ U).Countable := by
    rw [hunion]
    exact countable_iUnion hcount
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1:ℝ)/3 < 1)
  have hmap : MapsTo (fun y : ℝ => (![0, y / 3^k] : Fin 2 → ℝ)) cantorSet ({x | f x = 0} ∩ U) := by
    intro y hy
    have h1 := pow_third k y hy
    refine ⟨hzero _ h1, hball ?_⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ (1/3)^k)).2 fun i => ?_) hk
    have hy1 := cantorSet_subset_unitInterval hy
    fin_cases i
    · simp
    · change ‖y / 3^k‖ ≤ (1/3)^k
      rw [Real.norm_of_nonneg (div_nonneg hy1.1 (by positivity)), div_pow, one_pow]
      exact div_le_div_of_nonneg_right hy1.2 (by positivity)
  have hinj : InjOn (fun y : ℝ => (![0, y / 3^k] : Fin 2 → ℝ)) cantorSet := by
    intro a _ b _ hab
    have := congrFun hab 1
    simp at this
    exact this
  exact cantor_unc (hmap.countable_of_injOn hinj hZ)
end OMAAux_S_mo_509270

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509270.main) := by exact @OMAAux_S_mo_509270.main_aux
