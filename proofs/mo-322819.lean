import OMAStatements.S_mo_322819

-- Problem: Smoothed Weyl sum inequality
-- Upstream: formal-conjectures statements/mo-322819.lean:0 (declaration OMA.S_mo_322819.main)
-- Credit: @ssepic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Proof. Write `z = e(α)`, `N = ⌊X⌋`, `c_j = w((j+1)/X)` and `T = ∑_{j<N} c_j z^{j+1}`.
* Trivially `‖T‖ ≤ N · sup_{[0,1]} ‖w‖ ≤ W X`.
* Multiplying by `1 - z` telescopes the coefficients:
  `(1 - z) T = ∑_{j<N} (c_j - c_{j-1}) z^{j+1} - c_{N-1} z^{N+1}` (with `c_{-1} = 0`), so
  `‖1 - z‖ ‖T‖ ≤ 2W + N · K/X ≤ 2W + K`, where `K` is a Lipschitz constant of `w` on `[0,1]`
  (`w` is `C¹`, so Lipschitz on the compact convex `[0,1]`).
* `‖1 - z‖ = 2|sin(πα)| ≥ 4‖α‖` by Jordan's inequality.
Together `‖T‖ ≤ (W + K + 1) · min(X, ‖α‖⁻¹)`, and `‖T‖ ≤ (W + K + 1) X` when `‖α‖ = 0`.
Only the smoothness of `w` on `[0,1]` is used; the decay hypothesis is not needed.
-/

open Finset

lemma OMA.mo322819_tele (z : ℂ) (c : ℕ → ℂ) (N : ℕ) :
    (1 - z) * ∑ j ∈ range N, c j * z ^ (j + 1) =
      ∑ j ∈ range N, (c j - (if j = 0 then 0 else c (j - 1))) * z ^ (j + 1)
        - (if N = 0 then 0 else c (N - 1)) * z ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, sum_range_succ]
    rcases n with _ | n
    · simp; ring
    · simp; ring

lemma OMA.mo322819_phase (α : ℝ) :
    4 * OMA.S_mo_322819.distanceToInt α ≤ ‖1 - OMA.S_mo_322819.phase α‖ := by
  set k : ℤ := ⌊α + 1 / 2⌋ with hk
  set β : ℝ := α - k with hβ
  have h1 := Int.floor_le (α + 1 / 2)
  have h2 := Int.lt_floor_add_one (α + 1 / 2)
  have hβabs : |β| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hd : OMA.S_mo_322819.distanceToInt α = |β| := rfl
  have hnorm : ‖1 - OMA.S_mo_322819.phase α‖ = 2 * |Real.sin (Real.pi * β)| := by
    unfold OMA.S_mo_322819.phase
    rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
    have : 2 * Real.pi * α / 2 = Real.pi * β + k * Real.pi := by rw [hβ]; ring
    rw [this, Real.sin_add_int_mul_pi]
    simp [abs_mul, abs_neg_one_zpow]
  rw [hd, hnorm]
  have hpi := Real.pi_pos
  have hj := Real.mul_abs_le_abs_sin (x := Real.pi * β) (by
    rw [abs_mul, abs_of_pos hpi]; nlinarith)
  rw [abs_mul, abs_of_pos hpi] at hj
  have : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by field_simp
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_322819.main := by
  intro w hw _hdecay
  have hw1 : ContDiff ℝ 1 w := hw.of_le le_top
  obtain ⟨K, hK⟩ := (hw1.contDiffOn (s := Set.Icc (0:ℝ) 1)).exists_lipschitzOnWith one_ne_zero
    (convex_Icc 0 1) isCompact_Icc
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw1.continuous.continuousOn (s := Set.Icc (0:ℝ) 1))
  set L : ℝ := (K : ℝ) with hL
  have hL0 : 0 ≤ L := K.2
  refine ⟨|W| + L + 1, by positivity, ?_⟩
  intro α X hX
  set N := ⌊X⌋₊ with hN
  set z := OMA.S_mo_322819.phase α with hzdef
  set d := OMA.S_mo_322819.distanceToInt α with hddef
  have hNX : (N:ℝ) ≤ X := Nat.floor_le hX.le
  have hz : ‖z‖ = 1 := by
    rw [hzdef]; unfold OMA.S_mo_322819.phase; exact Complex.norm_exp_I_mul_ofReal _
  have hmem : ∀ j : ℕ, j ≤ N → ((j:ℝ)) / X ∈ Set.Icc (0:ℝ) 1 := by
    intro j hj
    have : (j:ℝ) ≤ N := by exact_mod_cast hj
    exact ⟨by positivity, (div_le_one hX).2 (by linarith)⟩
  have hmem' : ∀ j : ℕ, j < N → ((j:ℝ) + 1) / X ∈ Set.Icc (0:ℝ) 1 := by
    intro j hj
    have := hmem (j + 1) hj
    push_cast at this
    exact this
  have hcW : ∀ j : ℕ, j < N → ‖w (((j:ℝ) + 1) / X)‖ ≤ |W| := fun j hj =>
    (hW _ (hmem' j hj)).trans (le_abs_self W)
  set T := ∑ j ∈ range N, w (((j:ℝ) + 1) / X) * z ^ (j + 1) with hT
  -- trivial bound
  have b1 : ‖T‖ ≤ |W| * X := by
    calc ‖T‖ ≤ ∑ j ∈ range N, ‖w (((j:ℝ) + 1) / X) * z ^ (j + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ range N, |W| := sum_le_sum fun j hj => by
          rw [norm_mul, norm_pow, hz, one_pow, mul_one]; exact hcW j (mem_range.1 hj)
      _ = N * |W| := by simp
      _ ≤ |W| * X := by nlinarith [abs_nonneg W]
  -- telescoped bound
  have b2 : ‖1 - z‖ * ‖T‖ ≤ 2 * |W| + L := by
    have htele := OMA.mo322819_tele z (fun j : ℕ => w (((j:ℝ) + 1) / X)) N
    rw [← norm_mul, hT, htele]
    have hterm : ∀ j ∈ range N, ‖(w (((j:ℝ) + 1) / X) -
        (if j = 0 then 0 else w ((((j - 1 : ℕ) : ℝ) + 1) / X))) * z ^ (j + 1)‖ ≤
        L / X + (if j = 0 then |W| else 0) := by
      intro j hj
      have hjN := mem_range.1 hj
      rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      split_ifs with h0
      · rw [sub_zero]; have := hcW j hjN; have : 0 ≤ L / X := by positivity
        linarith
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 h0
        have hcast : (((j - 1 : ℕ) : ℝ) + 1) = (j : ℝ) := by
          rw [Nat.cast_sub hj1]; ring
        rw [hcast, add_zero]
        have hd := hK.dist_le_mul _ (hmem' j hjN) _ (hmem j hjN.le)
        rw [dist_eq_norm] at hd
        have : dist (((j:ℝ) + 1) / X) ((j:ℝ) / X) = 1 / X := by
          rw [Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
        rw [this] at hd
        calc _ ≤ (K:ℝ) * (1 / X) := hd
          _ = L / X := by rw [hL]; ring
    have hlast : ‖(if N = 0 then 0 else w ((((N - 1 : ℕ) : ℝ) + 1) / X)) * z ^ (N + 1)‖ ≤ |W| := by
      rw [norm_mul, norm_pow, hz, one_pow, mul_one]
      split_ifs with h0
      · simp
      · exact hcW (N - 1) (by omega)
    calc _ ≤ ‖∑ j ∈ range N, (w (((j:ℝ) + 1) / X) -
          (if j = 0 then 0 else w ((((j - 1 : ℕ) : ℝ) + 1) / X))) * z ^ (j + 1)‖ +
          ‖(if N = 0 then 0 else w ((((N - 1 : ℕ) : ℝ) + 1) / X)) * z ^ (N + 1)‖ :=
          norm_sub_le _ _
      _ ≤ ∑ j ∈ range N, (L / X + (if j = 0 then |W| else 0)) + |W| :=
          add_le_add ((norm_sum_le _ _).trans (sum_le_sum hterm)) hlast
      _ ≤ 2 * |W| + L := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq' (range N) 0]
          have h1 : (N:ℝ) * (L / X) ≤ L := by
            rw [mul_div_assoc', div_le_iff₀ hX]; nlinarith
          have h2 : (if (0:ℕ) ∈ range N then |W| else 0) ≤ |W| := by
            split_ifs <;> simp
          linarith
  have hC0 : 0 ≤ |W| + L + 1 := by positivity
  split_ifs with hd0
  · calc ‖T‖ ≤ |W| * X := b1
      _ ≤ (|W| + L + 1) * X := by nlinarith
  · have hdpos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
    have hph := OMA.mo322819_phase α
    rcases min_choice X d⁻¹ with h | h <;> rw [h]
    · calc ‖T‖ ≤ |W| * X := b1
        _ ≤ (|W| + L + 1) * X := by nlinarith
    · rw [← div_eq_mul_inv, le_div_iff₀ hdpos]
      have hT0 : 0 ≤ ‖T‖ := norm_nonneg _
      have : 4 * d * ‖T‖ ≤ ‖1 - z‖ * ‖T‖ := mul_le_mul_of_nonneg_right hph hT0
      nlinarith [abs_nonneg W]
