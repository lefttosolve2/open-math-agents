import OMAStatements.S_mo_444454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444454.main) := by
  intro hmain
  let w : ℕ → ℝ → ℝ := fun n x => max 0 (1 - ((n : ℝ) + 1) * x)
  let g : ℕ → ℝ → ℝ := fun n x => (1 - w n x) * Real.sin (1 / x)
  let lo : ℕ → ℝ → ℝ := fun n x => g n x - w n x
  let hi : ℕ → ℝ → ℝ := fun n x => g n x + w n x
  let S : ℕ → Set (ℝ × ℝ) := fun n =>
    {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ lo n p.1 ≤ p.2 ∧ p.2 ≤ hi n p.1}
  have hw_cont : ∀ n, Continuous (w n) := fun n =>
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))
  have hg_cont : ∀ n, Continuous (g n) := fun n => by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine ⟨ε / ((n : ℝ) + 1), div_pos hε hn1, fun y hy => ?_⟩
      rw [Real.dist_eq, sub_zero] at hy
      have hg0 : g n 0 = 0 := by
        dsimp only [g, w]
        simp
      rw [Real.dist_eq, hg0, sub_zero]
      dsimp only [g]
      rw [abs_mul]
      have h1w : |1 - w n y| ≤ ((n : ℝ) + 1) * |y| := by
        dsimp only [w]
        rcases le_total 0 (1 - ((n : ℝ) + 1) * y) with h | h
        · rw [max_eq_right h, show 1 - (1 - ((n : ℝ) + 1) * y) = ((n : ℝ) + 1) * y by ring,
            abs_mul, abs_of_pos hn1]
        · rw [max_eq_left h, sub_zero, abs_one]
          have hy_le : y ≤ |y| := le_abs_self y
          nlinarith
      have hsin : |Real.sin (1 / y)| ≤ 1 := Real.abs_sin_le_one _
      have hmul : ((n : ℝ) + 1) * |y| < ε := by
        have h := mul_lt_mul_of_pos_left hy hn1
        rwa [mul_div_cancel₀ _ hn1.ne'] at h
      nlinarith [abs_nonneg (1 - w n y), abs_nonneg (Real.sin (1 / y))]
    · exact (continuous_const.sub (hw_cont n)).continuousAt.mul
        (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx))
  have hlo_cont : ∀ n, Continuous (lo n) := fun n => (hg_cont n).sub (hw_cont n)
  have hhi_cont : ∀ n, Continuous (hi n) := fun n => (hg_cont n).add (hw_cont n)
  have hcomp : ∀ n, IsCompact (S n) := fun n => by
    have hclosed : IsClosed (S n) :=
      (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le ((hlo_cont n).comp continuous_fst) continuous_snd).inter
            (isClosed_le continuous_snd ((hhi_cont n).comp continuous_fst))))
    have hsub : S n ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
      rintro ⟨x, y⟩ ⟨hx0, hx1, hlo, hhi⟩
      have hw0 : 0 ≤ w n x := le_max_left _ _
      have hw1 : w n x ≤ 1 := max_le zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      have hsin := abs_le.mp (Real.abs_sin_le_one (1 / x))
      dsimp only [lo, hi, g] at hlo hhi
      exact ⟨⟨hx0, hx1⟩, ⟨by nlinarith, by nlinarith⟩⟩
    exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hclosed hsub
  have hsc : ∀ n, SimplyConnectedSpace (S n) := fun n => by
    let toF : C(S n, Set.Icc (0 : ℝ) 1) :=
      ⟨fun p => ⟨p.1.1, p.2.1, p.2.2.1⟩, (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
    let invF : C(Set.Icc (0 : ℝ) 1, S n) :=
      ⟨fun x => ⟨(x.1, lo n x.1), x.2.1, x.2.2, le_rfl, by
        dsimp only [lo, hi]
        linarith [le_max_left (0 : ℝ) (1 - ((n : ℝ) + 1) * x.1)]⟩,
        (continuous_subtype_val.prodMk ((hlo_cont n).comp continuous_subtype_val)).subtype_mk _⟩
    let H : ContinuousMap.Homotopy (invF.comp toF) (ContinuousMap.id (S n)) :=
      { toFun := fun q =>
          ⟨(q.2.1.1, (1 - q.1.1) * lo n q.2.1.1 + q.1.1 * q.2.1.2),
            q.2.2.1, q.2.2.2.1,
            by nlinarith [q.1.2.1, q.1.2.2, q.2.2.2.2.1, q.2.2.2.2.2],
            by nlinarith [q.1.2.1, q.1.2.2, q.2.2.2.2.1, q.2.2.2.2.2]⟩
        continuous_toFun := by
          refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_).subtype_mk _
          have ht : Continuous (fun q : unitInterval × S n => q.1.1) :=
            continuous_subtype_val.comp continuous_fst
          have hx : Continuous (fun q : unitInterval × S n => q.2.1.1) :=
            continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
          have hy : Continuous (fun q : unitInterval × S n => q.2.1.2) :=
            continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
          exact ((continuous_const.sub ht).mul ((hlo_cont n).comp hx)).add (ht.mul hy)
        map_zero_left := fun p => Subtype.ext (Prod.ext rfl (by
          change (1 - (0 : ℝ)) * lo n p.1.1 + 0 * p.1.2 = lo n p.1.1; ring))
        map_one_left := fun p => Subtype.ext (Prod.ext rfl (by
          change (1 - (1 : ℝ)) * lo n p.1.1 + 1 * p.1.2 = p.1.2; ring)) }
    let e : ContinuousMap.HomotopyEquiv (S n) (Set.Icc (0 : ℝ) 1) :=
      { toFun := toF
        invFun := invF
        left_inv := ⟨H⟩
        right_inv := by
          have heq : toF.comp invF = ContinuousMap.id (Set.Icc (0 : ℝ) 1) := by
            ext x; rfl
          rw [heq] }
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num, by norm_num⟩
    have : ContractibleSpace (S n) := e.contractibleSpace
    exact SimplyConnectedSpace.ofContractible (S n)
  have hmono : ∀ n, S (n + 1) ⊆ S n := fun n ⟨x, y⟩ ⟨hx0, hx1, hlo, hhi⟩ => by
    have hw_le : w (n + 1) x ≤ w n x :=
      max_le_max_left 0 (by push_cast; nlinarith)
    have hsin := abs_le.mp (Real.abs_sin_le_one (1 / x))
    dsimp only [lo, hi, g] at hlo hhi ⊢
    exact ⟨hx0, hx1, by nlinarith, by nlinarith⟩
  have hsc_inter : SimplyConnectedSpace (⋂ n, S n : Set (ℝ × ℝ)) :=
    hmain S hcomp hsc hmono
  have hpc : PathConnectedSpace (⋂ n, S n : Set (ℝ × ℝ)) :=
    (simply_connected_iff_paths_homotopic.mp hsc_inter).1
  have h0C : ((0 : ℝ), (0 : ℝ)) ∈ ⋂ n, S n := by
    rw [Set.mem_iInter]
    intro n
    have hw0 : w n 0 = 1 := by dsimp only [w]; simp
    refine ⟨le_rfl, zero_le_one, ?_, ?_⟩ <;> (dsimp only [lo, hi, g]; rw [hw0]; norm_num)
  have h1C : ((1 : ℝ), Real.sin 1) ∈ ⋂ n, S n := by
    rw [Set.mem_iInter]
    intro n
    have hw1 : w n 1 = 0 := by
      dsimp only [w]
      exact max_eq_left (by linarith [Nat.cast_nonneg (α := ℝ) n])
    refine ⟨zero_le_one, le_rfl, ?_, ?_⟩ <;> (dsimp only [lo, hi, g]; rw [hw1]; simp)
  have hC_eq : ∀ p ∈ (⋂ n, S n : Set (ℝ × ℝ)), 0 < p.1 → p.2 = Real.sin (1 / p.1) := by
    intro ⟨x, y⟩ hp hx
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / x)
    have h1 : 1 < (N : ℝ) * x := (div_lt_iff₀ hx).mp hN
    have hNmem := Set.mem_iInter.mp hp N
    have hwN : w N x = 0 := by dsimp only [w]; exact max_eq_left (by nlinarith)
    have hlo := hNmem.2.2.1
    have hhi := hNmem.2.2.2
    dsimp only [lo, hi, g] at hlo hhi
    rw [hwN] at hlo hhi
    linarith
  obtain ⟨γ⟩ := hpc.joined ⟨(0, 0), h0C⟩ ⟨(1, Real.sin 1), h1C⟩
  let fx : unitInterval → ℝ := fun u => (γ u).1.1
  let fy : unitInterval → ℝ := fun u => (γ u).1.2
  have hfx_cont : Continuous fx := continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
  have hfy_cont : Continuous fy := continuous_snd.comp (continuous_subtype_val.comp γ.continuous)
  let Z : Set ℝ := {t | ∃ ht : t ∈ Set.Icc (0 : ℝ) 1, fx ⟨t, ht⟩ = 0}
  have h0Z : (0 : ℝ) ∈ Z := ⟨⟨le_rfl, zero_le_one⟩, by
    change (γ 0).1.1 = 0; rw [γ.source]⟩
  have hZ_bdd : BddAbove Z := ⟨1, fun _ ⟨ht, _⟩ => ht.2⟩
  let t₀ : ℝ := sSup Z
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨le_csSup hZ_bdd h0Z, csSup_le ⟨0, h0Z⟩ fun _ ⟨ht, _⟩ => ht.2⟩
  have ht₀_zero : fx ⟨t₀, ht₀_mem⟩ = 0 := by
    by_contra hne
    have hpos : 0 < |fx ⟨t₀, ht₀_mem⟩| := abs_pos.mpr hne
    obtain ⟨δ, hδ, hδx⟩ := Metric.continuousAt_iff.mp
      (hfx_cont.continuousAt (x := ⟨t₀, ht₀_mem⟩)) |fx ⟨t₀, ht₀_mem⟩| hpos
    have hlt : t₀ - δ / 2 < sSup Z := by dsimp only [t₀]; linarith
    obtain ⟨t, ⟨ht_mem, hft⟩, hgt⟩ := (lt_csSup_iff hZ_bdd ⟨0, h0Z⟩).mp hlt
    have hle : t ≤ t₀ := le_csSup hZ_bdd ⟨ht_mem, hft⟩
    have hdist : dist (⟨t, ht_mem⟩ : unitInterval) ⟨t₀, ht₀_mem⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hfx_lt := hδx hdist
    rw [Real.dist_eq, hft, zero_sub, abs_neg] at hfx_lt
    exact lt_irrefl _ hfx_lt
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h => by
    have h1 : fx 1 = 1 := by change (γ 1).1.1 = 1; rw [γ.target]
    have h0 : fx 1 = 0 := by
      have : (⟨t₀, ht₀_mem⟩ : unitInterval) = 1 := Subtype.ext h
      rwa [this] at ht₀_zero
    linarith
  obtain ⟨δ, hδ, hδy⟩ := Metric.continuousAt_iff.mp
    (hfy_cont.continuousAt (x := ⟨t₀, ht₀_mem⟩)) (1 / 2) (by norm_num)
  let t₁ : ℝ := min 1 (t₀ + δ / 2)
  have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
  have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.trans ht₁_gt.le, min_le_left _ _⟩
  have ht₁_pos : 0 < fx ⟨t₁, ht₁_mem⟩ := by
    have hnn : 0 ≤ fx ⟨t₁, ht₁_mem⟩ := (Set.mem_iInter.mp (γ ⟨t₁, ht₁_mem⟩).2 0).1
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hle : t₁ ≤ t₀ := le_csSup hZ_bdd ⟨ht₁_mem, h0.symm⟩
    linarith
  let clamp : ℝ → unitInterval := fun t =>
    ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclamp_cont : Continuous (fx ∘ clamp) :=
    hfx_cont.comp ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _)
  have hclamp_eq : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), clamp t = ⟨t, ht⟩ := fun t ht =>
    Subtype.ext (by dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1])
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (fx ⟨t₁, ht₁_mem⟩ * (2 * Real.pi)))
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hk_mul : 1 / fx ⟨t₁, ht₁_mem⟩ < (k : ℝ) * (2 * Real.pi) := by
    have h1 : 1 < (k : ℝ) * (fx ⟨t₁, ht₁_mem⟩ * (2 * Real.pi)) :=
      (div_lt_iff₀ (mul_pos ht₁_pos h2pi)).mp hk
    rw [div_lt_iff₀ ht₁_pos]
    rwa [mul_comm (fx ⟨t₁, ht₁_mem⟩), ← mul_assoc] at h1
  have hreach : ∀ a : ℝ, 0 < a → a ≤ fx ⟨t₁, ht₁_mem⟩ →
      ∃ s : ℝ, s ∈ Set.Icc t₀ t₁ ∧
        ∃ hs : s ∈ Set.Icc (0 : ℝ) 1, fx ⟨s, hs⟩ = a ∧ |fy ⟨s, hs⟩ - fy ⟨t₀, ht₀_mem⟩| < 1 / 2 := by
    intro a ha0 hale
    have ha_mem : a ∈ Set.Icc ((fx ∘ clamp) t₀) ((fx ∘ clamp) t₁) := by
      simp only [Function.comp_apply, hclamp_eq t₀ ht₀_mem, hclamp_eq t₁ ht₁_mem, ht₀_zero]
      exact ⟨ha0.le, hale⟩
    obtain ⟨s, hs_Icc, hfs⟩ := intermediate_value_Icc ht₁_gt.le hclamp_cont.continuousOn ha_mem
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_mem.1.trans hs_Icc.1, hs_Icc.2.trans ht₁_mem.2⟩
    have hfx_s : fx ⟨s, hs_mem⟩ = a := by
      simpa only [Function.comp_apply, hclamp_eq s hs_mem] using hfs
    have hdist_s : dist (⟨s, hs_mem⟩ : unitInterval) ⟨t₀, ht₀_mem⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have ht₁_le : t₁ ≤ t₀ + δ / 2 := min_le_right _ _
      constructor <;> linarith [hs_Icc.1, hs_Icc.2]
    have hfy_s : |fy ⟨s, hs_mem⟩ - fy ⟨t₀, ht₀_mem⟩| < 1 / 2 := by
      simpa only [Real.dist_eq] using hδy hdist_s
    exact ⟨s, hs_Icc, hs_mem, hfx_s, hfy_s⟩
  let θ₁ : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
  let θ₂ : ℝ := Real.pi / 2 + Real.pi + (k : ℝ) * (2 * Real.pi)
  have hθ₁_pos : 0 < θ₁ := by
    dsimp only [θ₁]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
  have hθ₂_pos : 0 < θ₂ := by
    dsimp only [θ₂]
    nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
  have h1_le : 1 / θ₁ ≤ fx ⟨t₁, ht₁_mem⟩ := by
    have hgt : 1 / fx ⟨t₁, ht₁_mem⟩ < θ₁ := by dsimp only [θ₁]; linarith [Real.pi_pos]
    have h := one_div_le_one_div_of_le (div_pos one_pos ht₁_pos) hgt.le
    rwa [one_div_one_div] at h
  have h2_le : 1 / θ₂ ≤ fx ⟨t₁, ht₁_mem⟩ := by
    have hgt : 1 / fx ⟨t₁, ht₁_mem⟩ < θ₂ := by dsimp only [θ₂]; linarith [Real.pi_pos]
    have h := one_div_le_one_div_of_le (div_pos one_pos ht₁_pos) hgt.le
    rwa [one_div_one_div] at h
  obtain ⟨s₁, _, hs₁_mem, hfx₁, hfy₁⟩ := hreach (1 / θ₁) (div_pos one_pos hθ₁_pos) h1_le
  obtain ⟨s₂, _, hs₂_mem, hfx₂, hfy₂⟩ := hreach (1 / θ₂) (div_pos one_pos hθ₂_pos) h2_le
  have hval₁ : fy ⟨s₁, hs₁_mem⟩ = 1 := by
    have h := hC_eq (γ ⟨s₁, hs₁_mem⟩).1 (γ ⟨s₁, hs₁_mem⟩).2
      (by change 0 < fx ⟨s₁, hs₁_mem⟩; rw [hfx₁]; exact div_pos one_pos hθ₁_pos)
    change fy ⟨s₁, hs₁_mem⟩ = Real.sin (1 / fx ⟨s₁, hs₁_mem⟩) at h
    rw [h, hfx₁, one_div_one_div]
    dsimp only [θ₁]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hval₂ : fy ⟨s₂, hs₂_mem⟩ = -1 := by
    have h := hC_eq (γ ⟨s₂, hs₂_mem⟩).1 (γ ⟨s₂, hs₂_mem⟩).2
      (by change 0 < fx ⟨s₂, hs₂_mem⟩; rw [hfx₂]; exact div_pos one_pos hθ₂_pos)
    change fy ⟨s₂, hs₂_mem⟩ = Real.sin (1 / fx ⟨s₂, hs₂_mem⟩) at h
    rw [h, hfx₂, one_div_one_div]
    dsimp only [θ₂]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hval₁, abs_lt] at hfy₁
  rw [hval₂, abs_lt] at hfy₂
  linarith
