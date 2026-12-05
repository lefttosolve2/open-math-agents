import OMAStatements.S_mo_117837

/-!
# Proof of MO-117837: Uniform closure of `B_1(A)` for isometric copies of `ℓ¹` in `C([0,1])`

Credit: @bdolan02 (Antigravity / Gemini 4 Neon)

Classical proof (Johnson / Godefroy, MathOverflow 117837):
For a linear isometry `T : ℓ¹(ℕ, ℝ) ≃ₗᵢ[ℝ] A ⊆ C([0,1], ℝ)`, compactness of `[0,1]`
forces every sign sequence `s ∈ {-1, 1}^ℕ` to be realized (up to an overall sign `±1`)
by evaluation at some `t_s ∈ [0,1]`. Hence pointwise convergence of a sequence `T(x_n)` on
`[0,1]` implies convergence of `∑' k, x_n k * s k` for every `s ∈ {-1, 1}^ℕ`. By Schur's
sliding-hump lemma, `(x_n)` is norm-Cauchy in `ℓ¹(ℕ, ℝ)`, so `B_1(A) = A`, which is closed
in `C([0,1], ℝ)` and therefore uniformly closed.
-/

open Filter Topology

namespace MO117837Proof

abbrev L1 := lp (fun _ : ℕ => ℝ) 1

lemma summable_abs (x : L1) : Summable (fun k : ℕ => |x k|) := by
  have h := x.property.summable (by norm_num : 0 < (1 : ENNReal).toReal)
  simpa [Real.norm_eq_abs] using h

lemma norm_eq_tsum_abs (x : L1) : ‖x‖ = ∑' k : ℕ, |x k| := by
  have h := lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal) x
  simpa [Real.norm_eq_abs] using h

noncomputable def basis (k : ℕ) : L1 :=
  lp.single (p := 1) k (1 : ℝ)

lemma basis_apply (k j : ℕ) : (basis k) j = if j = k then (1 : ℝ) else 0 := by
  simp only [basis, lp.single_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

lemma norm_basis (k : ℕ) : ‖basis k‖ = 1 := by
  simp [basis, lp.norm_single]

lemma sum_smul_basis_apply (c : ℕ → ℝ) (m j : ℕ) :
    (∑ k ∈ Finset.range m, c k • basis k) j = if j < m then c j else 0 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ih, basis_apply]
    by_cases hj : j < m
    · have hne : j ≠ m := ne_of_lt hj
      have hlt : j < m + 1 := Nat.lt_succ_of_lt hj
      simp [hj, hne, hlt]
    · by_cases heq : j = m
      · subst heq; simp
      · have hnot : ¬ j < m + 1 := by omega
        simp [hj, heq, hnot]

lemma norm_sum_sign_basis (s : ℕ → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) (m : ℕ) :
    ‖∑ k ∈ Finset.range m, s k • basis k‖ = (m : ℝ) := by
  rw [norm_eq_tsum_abs]
  have hterm : ∀ j : ℕ, |(∑ k ∈ Finset.range m, s k • basis k) j| =
      if j ∈ Finset.range m then (1 : ℝ) else 0 := by
    intro j
    rw [sum_smul_basis_apply]
    by_cases hj : j < m
    · have hmem : j ∈ Finset.range m := Finset.mem_range.mpr hj
      rw [if_pos hj, if_pos hmem]
      rcases hs j with h1 | h1 <;> simp [h1]
    · have hmem : j ∉ Finset.range m := by simp [hj]
      rw [if_neg hj, if_neg hmem, abs_zero]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk => if_neg hk)]
  rw [Finset.sum_congr rfl fun k hk => if_pos hk]
  simp

lemma summable_tail_abs (x : L1) (N : ℕ) :
    Summable (fun k : ℕ => if k < N then (0 : ℝ) else |x k|) := by
  refine (summable_abs x).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · split_ifs <;> positivity
  · split_ifs <;> linarith [abs_nonneg (x k)]

lemma tsum_abs_split (x : L1) (N : ℕ) :
    (∑' k : ℕ, |x k|) = (∑ k ∈ Finset.range N, |x k|) +
      ∑' k : ℕ, (if k < N then (0 : ℝ) else |x k|) := by
  have h1 : Summable (fun k : ℕ => if k < N then |x k| else (0 : ℝ)) := by
    refine (summable_abs x).of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    · split_ifs <;> positivity
    · split_ifs <;> linarith [abs_nonneg (x k)]
  have h2 := summable_tail_abs x N
  have hsum : (fun k : ℕ => |x k|) =
      (fun k : ℕ => (if k < N then |x k| else (0 : ℝ)) +
                    (if k < N then (0 : ℝ) else |x k|)) := by
    ext k; split_ifs <;> ring
  have hhead : (∑' k : ℕ, if k < N then |x k| else (0 : ℝ)) = ∑ k ∈ Finset.range N, |x k| := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (Finset.mem_range.mp hk)]
    · intro k hk
      rw [if_neg (by simpa [Finset.mem_range] using hk)]
  calc ∑' k : ℕ, |x k|
      = ∑' k : ℕ, ((if k < N then |x k| else (0 : ℝ)) +
                   (if k < N then (0 : ℝ) else |x k|)) := by rw [← hsum]
    _ = (∑' k : ℕ, if k < N then |x k| else (0 : ℝ)) +
        (∑' k : ℕ, if k < N then (0 : ℝ) else |x k|) := h1.tsum_add h2
    _ = (∑ k ∈ Finset.range N, |x k|) +
        (∑' k : ℕ, if k < N then (0 : ℝ) else |x k|) := by rw [hhead]

lemma norm_sub_partial_sum (x : L1) (N : ℕ) :
    ‖x - ∑ k ∈ Finset.range N, x k • basis k‖ =
      (∑' k : ℕ, |x k|) - ∑ k ∈ Finset.range N, |x k| := by
  rw [norm_eq_tsum_abs]
  have hterm : ∀ k : ℕ, |(x - ∑ j ∈ Finset.range N, x j • basis j) k| =
      if k < N then (0 : ℝ) else |x k| := by
    intro k
    rw [lp.coeFn_sub, Pi.sub_apply, sum_smul_basis_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  linarith [tsum_abs_split x N]

lemma tendsto_partial_sum (x : L1) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, x k • basis k) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrev : (fun N => ‖(∑ k ∈ Finset.range N, x k • basis k) - x‖) =
      (fun N => (∑' k : ℕ, |x k|) - ∑ k ∈ Finset.range N, |x k|) := by
    ext N
    rw [norm_sub_rev, norm_sub_partial_sum]
  rw [hrev]
  have hsum : Tendsto (fun N => ∑ k ∈ Finset.range N, |x k|) atTop (𝓝 (∑' k : ℕ, |x k|)) :=
    (summable_abs x).hasSum.tendsto_sum_nat
  simpa using (tendsto_const_nhds (x := ∑' k : ℕ, |x k|)).sub hsum

lemma summable_mul_bounded (x : L1) (b : ℕ → ℝ) (hb : ∀ k, |b k| ≤ 1) :
    Summable (fun k : ℕ => x k * b k) := by
  refine (summable_abs x).of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc |x k| * |b k| ≤ |x k| * 1 := mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
    _ = |x k| := mul_one _

lemma tsum_mul_split (x : L1) (b : ℕ → ℝ) (hb : ∀ k, |b k| ≤ 1) (N M : ℕ) (hNM : N ≤ M) :
    (∑' k : ℕ, x k * b k) =
      (∑ k ∈ Finset.range N, x k * b k) +
      (∑ k ∈ Finset.Ico N M, x k * b k) +
      (∑' k : ℕ, if k < M then (0 : ℝ) else x k * b k) := by
  have hs := summable_mul_bounded x b hb
  have h1 : Summable (fun k : ℕ => if k < M then x k * b k else (0 : ℝ)) := by
    refine hs.abs.of_norm_bounded fun k => ?_
    split_ifs <;> (simp [Real.norm_eq_abs]; try positivity)
  have h2 : Summable (fun k : ℕ => if k < M then (0 : ℝ) else x k * b k) := by
    refine hs.abs.of_norm_bounded fun k => ?_
    split_ifs <;> (simp [Real.norm_eq_abs]; try positivity)
  have hsplit : (fun k : ℕ => x k * b k) =
      (fun k : ℕ => (if k < M then x k * b k else (0 : ℝ)) +
                    (if k < M then (0 : ℝ) else x k * b k)) := by
    ext k; split_ifs <;> ring
  have hhead : (∑' k : ℕ, if k < M then x k * b k else (0 : ℝ)) =
      ∑ k ∈ Finset.range M, x k * b k := by
    rw [tsum_eq_sum (s := Finset.range M)]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [if_pos (Finset.mem_range.mp hk)]
    · intro k hk
      rw [if_neg (by simpa [Finset.mem_range] using hk)]
  have hrange : (∑ k ∈ Finset.range M, x k * b k) =
      (∑ k ∈ Finset.range N, x k * b k) + ∑ k ∈ Finset.Ico N M, x k * b k := by
    rw [← Finset.sum_range_add_sum_Ico _ hNM]
  calc ∑' k : ℕ, x k * b k
      = ∑' k : ℕ, ((if k < M then x k * b k else (0 : ℝ)) +
                   (if k < M then (0 : ℝ) else x k * b k)) := by rw [← hsplit]
    _ = (∑' k : ℕ, if k < M then x k * b k else (0 : ℝ)) +
        (∑' k : ℕ, if k < M then (0 : ℝ) else x k * b k) := h1.tsum_add h2
    _ = (∑ k ∈ Finset.range N, x k * b k) +
        (∑ k ∈ Finset.Ico N M, x k * b k) +
        (∑' k : ℕ, if k < M then (0 : ℝ) else x k * b k) := by rw [hhead, hrange]

lemma abs_tsum_tail_le (x : L1) (b : ℕ → ℝ) (hb : ∀ k, |b k| ≤ 1) (M : ℕ) :
    |∑' k : ℕ, (if k < M then (0 : ℝ) else x k * b k)| ≤
      ∑' k : ℕ, (if k < M then (0 : ℝ) else |x k|) := by
  have h2 : Summable (fun k : ℕ => if k < M then (0 : ℝ) else x k * b k) := by
    refine (summable_abs x).of_norm_bounded fun k => ?_
    split_ifs
    · simp
    · rw [Real.norm_eq_abs, abs_mul]
      calc |x k| * |b k| ≤ |x k| * 1 := mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
        _ = |x k| := mul_one _
  have habs : Summable (fun k : ℕ => |if k < M then (0 : ℝ) else x k * b k|) := h2.abs
  calc |∑' k : ℕ, (if k < M then (0 : ℝ) else x k * b k)|
      ≤ ∑' k : ℕ, |if k < M then (0 : ℝ) else x k * b k| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h2.norm
    _ ≤ ∑' k : ℕ, (if k < M then (0 : ℝ) else |x k|) := by
        refine Summable.tsum_le_tsum (fun k => ?_) habs (summable_tail_abs x M)
        split_ifs
        · simp
        · rw [abs_mul]
          calc |x k| * |b k| ≤ |x k| * 1 := mul_le_mul_of_nonneg_left (hb k) (abs_nonneg _)
            _ = |x k| := mul_one _

/-! ### Realizing all sign vectors `{-1, 1}^ℕ` via compactness of `[0, 1]` -/

lemma tendsto_eval_of_tendsto {u : ℕ → C(unitInterval, ℝ)} {u₀ : C(unitInterval, ℝ)}
    (hu : Tendsto u atTop (𝓝 u₀)) (t : unitInterval) :
    Tendsto (fun n => u n t) atTop (𝓝 (u₀ t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hu
  simpa using ContinuousMap.norm_coe_le_norm (u n - u₀) t

lemma eval_sum_smul_basis {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : L1 ≃ₗᵢ[ℝ] A) (c : ℕ → ℝ) (m : ℕ) (t : unitInterval) :
    (T (∑ k ∈ Finset.range m, c k • basis k)).val t =
      ∑ k ∈ Finset.range m, c k * (T (basis k)).val t := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have h0 : T 0 = 0 := T.toLinearMap.map_zero
    rw [h0]
    rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, map_add, map_smul]
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_range_succ, ih]

lemma eval_eq_tsum {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : L1 ≃ₗᵢ[ℝ] A) (x : L1) (t : unitInterval) :
    (T x).val t = ∑' k : ℕ, x k * (T (basis k)).val t := by
  have hb : ∀ k : ℕ, |(T (basis k)).val t| ≤ 1 := by
    intro k
    have h1 : ‖(T (basis k)).val t‖ ≤ ‖(T (basis k)).val‖ := ContinuousMap.norm_coe_le_norm _ t
    have h2 : ‖(T (basis k)).val‖ = ‖T (basis k)‖ := rfl
    rw [h2, T.norm_map, norm_basis, Real.norm_eq_abs] at h1
    exact h1
  have hs := summable_mul_bounded x (fun k => (T (basis k)).val t) hb
  have ht1 : Tendsto (fun N => ∑ k ∈ Finset.range N, x k * (T (basis k)).val t)
      atTop (𝓝 (∑' k : ℕ, x k * (T (basis k)).val t)) :=
    hs.hasSum.tendsto_sum_nat
  have hcont : Continuous (fun y : L1 => (T y).val) :=
    continuous_subtype_val.comp T.continuous
  have ht2 : Tendsto (fun N => (T (∑ k ∈ Finset.range N, x k • basis k)).val t)
      atTop (𝓝 ((T x).val t)) :=
    tendsto_eval_of_tendsto ((hcont.tendsto x).comp (tendsto_partial_sum x)) t
  have heq : (fun N => (T (∑ k ∈ Finset.range N, x k • basis k)).val t) =
      (fun N => ∑ k ∈ Finset.range N, x k * (T (basis k)).val t) := by
    ext N
    exact eval_sum_smul_basis T x N t
  rw [heq] at ht2
  exact tendsto_nhds_unique ht2 ht1

lemma exists_point_signs {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : L1 ≃ₗᵢ[ℝ] A) (s : ℕ → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    ∃ (t : unitInterval) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ k : ℕ, (T (basis k)).val t = σ * s k := by
  let h : ℕ → C(unitInterval, ℝ) := fun k => (T (basis k)).val
  have hle : ∀ k t, |h k t| ≤ 1 := by
    intro k t
    have h1 : ‖h k t‖ ≤ ‖h k‖ := ContinuousMap.norm_coe_le_norm _ t
    have h2 : ‖h k‖ = ‖T (basis k)‖ := rfl
    rw [h2, T.norm_map, norm_basis, Real.norm_eq_abs] at h1
    exact h1
  let F : ℕ → Set unitInterval :=
    fun m => {t | (∀ k < m, h k t = s k) ∨ (∀ k < m, h k t = -s k)}
  have hclosed : ∀ m : ℕ, IsClosed (F m) := by
    intro m
    have hrew : F m =
        (⋂ k ∈ Finset.range m, (h k) ⁻¹' {s k}) ∪
        (⋂ k ∈ Finset.range m, (h k) ⁻¹' {-s k}) := by
      ext t
      simp [F]
    rw [hrew]
    refine IsClosed.union ?_ ?_
    · exact isClosed_biInter fun k _ => isClosed_singleton.preimage (h k).continuous
    · exact isClosed_biInter fun k _ => isClosed_singleton.preimage (h k).continuous
  have hanti : Antitone F := by
    intro m₁ m₂ hm t ht
    rcases ht with hpos | hneg
    · exact Or.inl fun k hk => hpos k (lt_of_lt_of_le hk hm)
    · exact Or.inr fun k hk => hneg k (lt_of_lt_of_le hk hm)
  have hne : ∀ m : ℕ, (F m).Nonempty := by
    intro m
    cases m with
    | zero =>
      exact ⟨0, Or.inl fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ m =>
      let v : L1 := ∑ k ∈ Finset.range (m + 1), s k • basis k
      let u : C(unitInterval, ℝ) := (T v).val
      have hunorm : ‖u‖ = ((m + 1 : ℕ) : ℝ) := by
        change ‖T v‖ = ((m + 1 : ℕ) : ℝ)
        rw [T.norm_map]
        exact norm_sum_sign_basis s hs (m + 1)
      have hmax_ex := isCompact_univ.exists_isMaxOn (s := Set.univ) Set.univ_nonempty
        (continuous_abs.comp u.continuous).continuousOn
      rcases hmax_ex with ⟨t₀, _, ht₀_max⟩
      have hu_le : ‖u‖ ≤ |u t₀| := by
        refine (ContinuousMap.norm_le u (abs_nonneg (u t₀))).mpr fun t => ?_
        rw [Real.norm_eq_abs]
        exact ht₀_max (Set.mem_univ t)
      have hu_ge : |u t₀| ≤ ‖u‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm u t₀
      have hu_abs : |u t₀| = ((m + 1 : ℕ) : ℝ) := by linarith
      have hu_eval : u t₀ = ∑ k ∈ Finset.range (m + 1), s k * h k t₀ :=
        eval_sum_smul_basis T s (m + 1) t₀
      have hterm_abs : ∀ k, |s k * h k t₀| ≤ 1 := by
        intro k
        rw [abs_mul]
        rcases hs k with h1 | h1
        · rw [h1, abs_one, one_mul]; exact hle k t₀
        · rw [h1, abs_neg, abs_one, one_mul]; exact hle k t₀
      rcases eq_or_eq_neg_of_abs_eq hu_abs with hpos | hneg
      · refine ⟨t₀, Or.inl fun k hk => ?_⟩
        have hsum_eq : ∑ j ∈ Finset.range (m + 1), s j * h j t₀ =
            ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := by
          rw [← hu_eval, hpos, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hle_one : ∀ j ∈ Finset.range (m + 1), s j * h j t₀ ≤ 1 :=
          fun j _ => (abs_le.mp (hterm_abs j)).2
        have hprod : s k * h k t₀ = 1 := by
          by_contra hne1
          have hlt1 : s k * h k t₀ < 1 :=
            lt_of_le_of_ne (hle_one k (Finset.mem_range.mpr hk)) hne1
          have hsum_lt := Finset.sum_lt_sum hle_one ⟨k, Finset.mem_range.mpr hk, hlt1⟩
          linarith
        rcases hs k with h1 | h1 <;> rw [h1] at hprod ⊢ <;> linarith
      · refine ⟨t₀, Or.inr fun k hk => ?_⟩
        have hsum_eq : ∑ j ∈ Finset.range (m + 1), -(s j * h j t₀) =
            ∑ _j ∈ Finset.range (m + 1), (1 : ℝ) := by
          rw [Finset.sum_neg_distrib, ← hu_eval, hneg, neg_neg,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hle_one : ∀ j ∈ Finset.range (m + 1), -(s j * h j t₀) ≤ 1 :=
          fun j _ => by linarith [(abs_le.mp (hterm_abs j)).1]
        have hprod : -(s k * h k t₀) = 1 := by
          by_contra hne1
          have hlt1 : -(s k * h k t₀) < 1 :=
            lt_of_le_of_ne (hle_one k (Finset.mem_range.mpr hk)) hne1
          have hsum_lt := Finset.sum_lt_sum hle_one ⟨k, Finset.mem_range.mpr hk, hlt1⟩
          linarith
        rcases hs k with h1 | h1 <;> rw [h1] at hprod ⊢ <;> linarith
  have hinter := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F (fun i => hanti (Nat.le_succ i)) hne (hclosed 0).isCompact hclosed
  rcases hinter with ⟨t, ht⟩
  have ht1 : t ∈ F 1 := Set.mem_iInter.mp ht 1
  rcases ht1 with h0pos | h0neg
  · have h0 : h 0 t = s 0 := h0pos 0 (Nat.zero_lt_one)
    refine ⟨t, 1, Or.inl rfl, fun k => ?_⟩
    rw [one_mul]
    have htk : t ∈ F (k + 1) := Set.mem_iInter.mp ht (k + 1)
    rcases htk with hp | hn
    · exact hp k (Nat.lt_succ_self k)
    · have h0' : h 0 t = -s 0 := hn 0 (Nat.succ_pos k)
      rcases hs 0 with h1 | h1 <;> linarith
  · have h0 : h 0 t = -s 0 := h0neg 0 (Nat.zero_lt_one)
    refine ⟨t, -1, Or.inr rfl, fun k => ?_⟩
    rw [neg_one_mul]
    have htk : t ∈ F (k + 1) := Set.mem_iInter.mp ht (k + 1)
    rcases htk with hp | hn
    · have h0' : h 0 t = s 0 := hp 0 (Nat.succ_pos k)
      rcases hs 0 with h1 | h1 <;> linarith
    · exact hn k (Nat.lt_succ_self k)

/-! ### Schur's lemma on `ℓ¹(ℕ, ℝ)` using only `{-1, 1}^ℕ` sign tests -/

lemma schur_cauchy (x : ℕ → L1)
    (hconv : ∀ s : ℕ → ℝ, (∀ k, s k = 1 ∨ s k = -1) →
      ∃ L : ℝ, Tendsto (fun n => ∑' k : ℕ, x n k * s k) atTop (𝓝 L)) :
    CauchySeq x := by
  have hcoord : ∀ k : ℕ, ∃ c : ℝ, Tendsto (fun n => x n k) atTop (𝓝 c) := by
    intro k
    let s₁ : ℕ → ℝ := fun _ => 1
    let s₂ : ℕ → ℝ := fun j => if j = k then -1 else 1
    rcases hconv s₁ (fun _ => Or.inl rfl) with ⟨L₁, hL₁⟩
    rcases hconv s₂ (fun j => by dsimp only [s₂]; split_ifs <;> simp) with ⟨L₂, hL₂⟩
    refine ⟨(L₁ - L₂) / 2, ?_⟩
    have hEq : (fun n => x n k) =
        (fun n => ((∑' j : ℕ, x n j * s₁ j) - (∑' j : ℕ, x n j * s₂ j)) / 2) := by
      ext n
      have hs1 : Summable (fun j : ℕ => x n j * s₁ j) :=
        summable_mul_bounded (x n) s₁ (fun _ => by simp [s₁])
      have hs2 : Summable (fun j : ℕ => x n j * s₂ j) :=
        summable_mul_bounded (x n) s₂ (fun j => by dsimp only [s₂]; split_ifs <;> simp)
      rw [← hs1.tsum_sub hs2]
      have hterm : (fun j : ℕ => x n j * s₁ j - x n j * s₂ j) =
          (fun j : ℕ => if j = k then 2 * x n k else (0 : ℝ)) := by
        ext j
        dsimp only [s₁, s₂]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [hterm, tsum_ite_eq]
      ring
    rw [hEq]
    exact (hL₁.sub hL₂).div_const 2
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  rcases hnot with ⟨ε, hε, hpair⟩
  choose p hp q hq hdist using hpair
  let z : ℕ → L1 := fun j => x (q j) - x (p j)
  have hz_norm : ∀ j : ℕ, ε ≤ ‖z j‖ := by
    intro j
    have h1 := hdist j
    rw [dist_eq_norm, norm_sub_rev] at h1
    exact h1
  have hz_test : ∀ s : ℕ → ℝ, (∀ k, s k = 1 ∨ s k = -1) →
      Tendsto (fun j => ∑' k : ℕ, z j k * s k) atTop (𝓝 0) := by
    intro s hs
    rcases hconv s hs with ⟨L, hL⟩
    have hp_top : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
    have hq_top : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
    have hEq : (fun j => ∑' k : ℕ, z j k * s k) =
        (fun j => (∑' k : ℕ, x (q j) k * s k) - (∑' k : ℕ, x (p j) k * s k)) := by
      ext j
      have hbs : ∀ k, |s k| ≤ 1 := fun k => by rcases hs k with h1 | h1 <;> simp [h1]
      have hsq := summable_mul_bounded (x (q j)) s hbs
      have hsp := summable_mul_bounded (x (p j)) s hbs
      rw [← hsq.tsum_sub hsp]
      congr 1; ext k
      simp only [z, lp.coeFn_sub, Pi.sub_apply]
      ring
    rw [hEq]
    simpa using (hL.comp hq_top).sub (hL.comp hp_top)
  have hz_coord : ∀ k : ℕ, Tendsto (fun j => z j k) atTop (𝓝 0) := by
    intro k
    rcases hcoord k with ⟨c, hc⟩
    have hp_top : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
    have hq_top : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
    have hEq : (fun j => z j k) = (fun j => x (q j) k - x (p j) k) := by
      ext j; simp [z]
    rw [hEq]
    simpa using (hc.comp hq_top).sub (hc.comp hp_top)
  have hstep_exists : ∀ (N_prev J_prev : ℕ),
      ∃ (J_next N_next : ℕ), J_prev < J_next ∧ N_prev < N_next ∧
        (∑ k ∈ Finset.range N_prev, |z J_next k| < ε / 5) ∧
        (∑' k : ℕ, (if k < N_next then (0 : ℝ) else |z J_next k|) < ε / 5) := by
    intro N_prev J_prev
    have hhead_tendsto : Tendsto (fun j => ∑ k ∈ Finset.range N_prev, |z j k|) atTop (𝓝 0) := by
      have hsum : Tendsto (fun j => ∑ k ∈ Finset.range N_prev, |z j k|)
          atTop (𝓝 (∑ _k ∈ Finset.range N_prev, (0 : ℝ))) :=
        tendsto_finsetSum _ fun k _ => by simpa using (hz_coord k).abs
      simpa using hsum
    have hhead_ev : ∀ᶠ j in atTop, ∑ k ∈ Finset.range N_prev, |z j k| < ε / 5 :=
      hhead_tendsto.eventually (gt_mem_nhds (by linarith))
    rcases (hhead_ev.and (eventually_gt_atTop J_prev)).exists with ⟨J_next, hJ_head, hJ_gt⟩
    have htail_tendsto : Tendsto (fun M => ∑' k : ℕ, (if k < M then (0 : ℝ) else |z J_next k|))
        atTop (𝓝 0) := by
      have hEq : (fun M => ∑' k : ℕ, (if k < M then (0 : ℝ) else |z J_next k|)) =
          (fun M => (∑' k : ℕ, |z J_next k|) - ∑ k ∈ Finset.range M, |z J_next k|) := by
        ext M; linarith [tsum_abs_split (z J_next) M]
      rw [hEq]
      simpa using (tendsto_const_nhds (x := ∑' k : ℕ, |z J_next k|)).sub
        (summable_abs (z J_next)).hasSum.tendsto_sum_nat
    have htail_ev : ∀ᶠ M in atTop,
        ∑' k : ℕ, (if k < M then (0 : ℝ) else |z J_next k|) < ε / 5 :=
      htail_tendsto.eventually (gt_mem_nhds (by linarith))
    rcases (htail_ev.and (eventually_gt_atTop N_prev)).exists with ⟨N_next, hN_tail, hN_gt⟩
    exact ⟨J_next, N_next, hJ_gt, hN_gt, hJ_head, hN_tail⟩
  let nextJ : ℕ → ℕ → ℕ := fun N_prev J_prev => Classical.choose (hstep_exists N_prev J_prev)
  let nextN : ℕ → ℕ → ℕ := fun N_prev J_prev =>
    Classical.choose (Classical.choose_spec (hstep_exists N_prev J_prev))
  have hnext_spec : ∀ N_prev J_prev,
      J_prev < nextJ N_prev J_prev ∧
      N_prev < nextN N_prev J_prev ∧
      (∑ k ∈ Finset.range N_prev, |z (nextJ N_prev J_prev) k| < ε / 5) ∧
      (∑' k : ℕ, (if k < nextN N_prev J_prev then (0 : ℝ) else |z (nextJ N_prev J_prev) k|) < ε / 5) :=
    fun N_prev J_prev => Classical.choose_spec (Classical.choose_spec (hstep_exists N_prev J_prev))
  let seq : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p => (nextN p.1 p.2, nextJ p.1 p.2)
  let N : ℕ → ℕ := fun r => (seq r).1
  let J : ℕ → ℕ := fun r => (seq (r + 1)).2
  have hN0 : N 0 = 0 := rfl
  have hN_lt : ∀ r, N r < N (r + 1) := fun r => (hnext_spec (seq r).1 (seq r).2).2.1
  have hJ_lt : ∀ r, J r < J (r + 1) := fun r => (hnext_spec (seq (r + 1)).1 (seq (r + 1)).2).1
  have hhead_lt : ∀ r, ∑ k ∈ Finset.range (N r), |z (J r) k| < ε / 5 :=
    fun r => (hnext_spec (seq r).1 (seq r).2).2.2.1
  have htail_lt : ∀ r, ∑' k : ℕ, (if k < N (r + 1) then (0 : ℝ) else |z (J r) k|) < ε / 5 :=
    fun r => (hnext_spec (seq r).1 (seq r).2).2.2.2
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_lt
  have hJ_strict : StrictMono J := strictMono_nat_of_lt_succ hJ_lt
  have hN_ge_id : ∀ r, r ≤ N r := by
    intro r
    induction r with
    | zero => exact le_rfl
    | succ r ih => have := hN_lt r; omega
  have hblk_ex : ∀ k : ℕ, ∃ r : ℕ, k < N (r + 1) := fun k =>
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hN_ge_id (k + 1))⟩
  let blk : ℕ → ℕ := fun k => Nat.find (hblk_ex k)
  have hblk_eq : ∀ r k, N r ≤ k → k < N (r + 1) → blk k = r := by
    intro r k hge hlt
    have h1 : k < N (blk k + 1) := Nat.find_spec (hblk_ex k)
    have h2 : blk k ≤ r := Nat.find_min' (hblk_ex k) hlt
    by_contra hne
    have hlt_r : blk k < r := lt_of_le_of_ne h2 hne
    have hle_succ : blk k + 1 ≤ r := hlt_r
    have hN_le : N (blk k + 1) ≤ N r := hN_strict.monotone hle_succ
    omega
  let s : ℕ → ℝ := fun k => if 0 ≤ z (J (blk k)) k then 1 else -1
  have hs_sign : ∀ k, s k = 1 ∨ s k = -1 := fun k => by
    dsimp only [s]; split_ifs <;> simp
  have hs_abs : ∀ k, |s k| ≤ 1 := fun k => by
    rcases hs_sign k with h1 | h1 <;> simp [h1]
  have hlower : ∀ r : ℕ, ε / 5 < ∑' k : ℕ, z (J r) k * s k := by
    intro r
    have hsplit := tsum_mul_split (z (J r)) s hs_abs (N r) (N (r + 1)) (le_of_lt (hN_lt r))
    have hmid_eq : ∑ k ∈ Finset.Ico (N r) (N (r + 1)), z (J r) k * s k =
        ∑ k ∈ Finset.Ico (N r) (N (r + 1)), |z (J r) k| := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      dsimp only [s]
      rw [hblk_eq r k hk.1 hk.2]
      split_ifs with hnn
      · rw [mul_one, abs_of_nonneg hnn]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hnn)]
    have hmid_gt : 3 * ε / 5 < ∑ k ∈ Finset.Ico (N r) (N (r + 1)), |z (J r) k| := by
      have htot : ε ≤ ∑' k : ℕ, |z (J r) k| := by
        rw [← norm_eq_tsum_abs]; exact hz_norm (J r)
      have hts := tsum_abs_split (z (J r)) (N (r + 1))
      rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt (hN_lt r))] at hts
      linarith [hhead_lt r, htail_lt r]
    have hhead_abs : |∑ k ∈ Finset.range (N r), z (J r) k * s k| < ε / 5 := by
      calc |∑ k ∈ Finset.range (N r), z (J r) k * s k|
          ≤ ∑ k ∈ Finset.range (N r), |z (J r) k * s k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range (N r), |z (J r) k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            calc |z (J r) k| * |s k| ≤ |z (J r) k| * 1 :=
                  mul_le_mul_of_nonneg_left (hs_abs k) (abs_nonneg _)
              _ = |z (J r) k| := mul_one _
        _ < ε / 5 := hhead_lt r
    have htail_abs : |∑' k : ℕ, (if k < N (r + 1) then (0 : ℝ) else z (J r) k * s k)| < ε / 5 :=
      lt_of_le_of_lt (abs_tsum_tail_le (z (J r)) s hs_abs (N (r + 1))) (htail_lt r)
    have h1 := (abs_lt.mp hhead_abs).1
    have h2 := (abs_lt.mp htail_abs).1
    linarith
  have hzero : Tendsto (fun r => ∑' k : ℕ, z (J r) k * s k) atTop (𝓝 0) :=
    (hz_test s hs_sign).comp hJ_strict.tendsto_atTop
  have hev : ∀ᶠ r in atTop, ∑' k : ℕ, z (J r) k * s k < ε / 5 :=
    hzero.eventually (gt_mem_nhds (by linarith))
  rcases hev.exists with ⟨r, hr⟩
  linarith [hlower r]

/-! ### `B_1(A) = A` and uniform closure -/

lemma mem_B1_eq_coe {A : Submodule ℝ C(unitInterval, ℝ)}
    (T : L1 ≃ₗᵢ[ℝ] A) {f : unitInterval → ℝ} (hf : f ∈ OMA.S_mo_117837.B1 A) :
    ∃ a : A, ∀ t : unitInterval, f t = a.val t := by
  rcases hf with ⟨_, u, huA, hlim⟩
  let x : ℕ → L1 := fun n => T.symm ⟨u n, huA n⟩
  have hTx : ∀ n, (T (x n)).val = u n := fun n => by
    simp [x]
  have hconv : ∀ s : ℕ → ℝ, (∀ k, s k = 1 ∨ s k = -1) →
      ∃ L : ℝ, Tendsto (fun n => ∑' k : ℕ, x n k * s k) atTop (𝓝 L) := by
    intro s hs
    rcases exists_point_signs T s hs with ⟨t, σ, hσ, ht⟩
    refine ⟨σ * f t, ?_⟩
    have hEq : (fun n => ∑' k : ℕ, x n k * s k) = (fun n => σ * u n t) := by
      ext n
      have hev := eval_eq_tsum T (x n) t
      rw [hTx n] at hev
      have htsum : (∑' k : ℕ, x n k * (T (basis k)).val t) =
          σ * ∑' k : ℕ, x n k * s k := by
        rw [← tsum_mul_left]
        congr 1; ext k
        rw [ht k]; ring
      rw [htsum] at hev
      rcases hσ with rfl | rfl <;> linarith
    rw [hEq]
    exact tendsto_const_nhds.mul (hlim t)
  have hcauchy : CauchySeq x := schur_cauchy x hconv
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x₀, hx₀⟩
  refine ⟨T x₀, fun t => ?_⟩
  have hcont : Continuous (fun y : L1 => (T y).val) :=
    continuous_subtype_val.comp T.continuous
  have ht1 : Tendsto (fun n => u n t) atTop (𝓝 ((T x₀).val t)) := by
    have h := tendsto_eval_of_tendsto ((hcont.tendsto x₀).comp hx₀) t
    have hfun : (fun n => (T (x n)).val t) = (fun n => u n t) := by
      ext n; rw [hTx n]
    simpa [Function.comp_def, hfun] using h
  exact tendsto_nhds_unique (hlim t) ht1

end MO117837Proof

theorem OMA.solution : type_of% @OMA.S_mo_117837.main := by
  intro A hT g f hg huni
  rcases hT with ⟨T⟩
  choose a ha using fun k => MO117837Proof.mem_B1_eq_coe T (hg k)
  have hg_eq : g = fun k t => (a k).val t := by
    ext k t; exact ha k t
  rw [hg_eq] at huni
  have hf_cont : Continuous f :=
    huni.continuous ((Filter.Eventually.of_forall (f := atTop) fun k => (a k).val.continuous).frequently)
  let fC : C(unitInterval, ℝ) := ⟨f, hf_cont⟩
  have htend_fC : Tendsto (fun k => (a k).val) atTop (𝓝 fC) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr huni
  have hcauchy_val : CauchySeq (fun k => (a k).val) := htend_fC.cauchySeq
  have hcauchy_x : CauchySeq (fun k => T.symm (a k)) := by
    rw [Metric.cauchySeq_iff] at hcauchy_val ⊢
    intro ε hε
    rcases hcauchy_val ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist : dist (T.symm (a m)) (T.symm (a n)) = dist (a m).val (a n).val := by
      rw [T.symm.dist_map]
      rfl
    rw [hdist]
    exact hN m hm n hn
  rcases cauchySeq_tendsto_of_complete hcauchy_x with ⟨x₀, hx₀⟩
  have htend_Tx : Tendsto (fun k => (a k).val) atTop (𝓝 (T x₀).val) := by
    have h := (continuous_subtype_val.comp T.continuous).tendsto x₀ |>.comp hx₀
    have hfun : ((Subtype.val ∘ ⇑T) ∘ fun k => T.symm (a k)) = fun k => (a k).val := by
      ext k t; simp
    rwa [hfun] at h
  have hf_eq : fC = (T x₀).val := tendsto_nhds_unique htend_fC htend_Tx
  refine ⟨⟨‖fC‖, fun t => ?_⟩, fun _ => fC, fun _ => ?_, fun _ => tendsto_const_nhds⟩
  · simpa [fC, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm fC t
  · rw [hf_eq]; exact (T x₀).property
