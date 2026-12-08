import OMAStatements.S_mo_167493
import Mathlib

open MeasureTheory Set Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167493.main) := by
  intro hmain
  let c : ℕ → ℝ := fun k => (-1) ^ k / k
  let f : ℝ → ℝ := fun x => c ⌊x⁻¹⌋₊
  have hcc : ∀ k : ℕ, |c k| = (k : ℝ)⁻¹ := fun k => by simp [c, abs_div]
  have h1 : ∀ i : ℕ, ((i : ℝ) + 1)⁻¹ ≤ 1 := fun i =>
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hlt : ∀ i : ℕ, ((i : ℝ) + 1 + 1)⁻¹ < ((i : ℝ) + 1)⁻¹ := fun i =>
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by linarith)
  have hsub : ∀ i : ℕ, Ioo ((i : ℝ) + 1 + 1)⁻¹ ((i : ℝ) + 1)⁻¹ ⊆ OMA.S_mo_167493.D := fun i =>
    Ioo_subset_Ioo (by positivity) (h1 i)
  have hfl : ∀ (i : ℕ) (x : ℝ), 0 < x → (⌊x⁻¹⌋₊ = i + 1 ↔
      ((i : ℝ) + 1 + 1)⁻¹ < x ∧ x ≤ ((i : ℝ) + 1)⁻¹) := by
    intro i x hx
    rw [Nat.floor_eq_iff (inv_nonneg.2 hx.le), le_inv_comm₀ (by positivity) hx,
      inv_lt_comm₀ hx (by positivity)]
    push_cast
    exact and_comm
  have hnice : OMA.S_mo_167493.Nice f := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun i => c ((i : ℕ) + 1), fun i => Ioo (((i : ℕ) : ℝ) + 1 + 1)⁻¹ (((i : ℕ) : ℝ) + 1)⁻¹,
      fun i => ⟨isOpen_Ioo, isConnected_Ioo (hlt i), hsub i⟩, ?_⟩
    have hS : ∀ᵐ x ∂(volume.restrict OMA.S_mo_167493.D),
        x ∉ range (fun k : ℕ => ((k : ℝ) + 1)⁻¹) :=
      ae_restrict_of_ae ((countable_range _).ae_notMem _)
    filter_upwards [hS, ae_restrict_mem measurableSet_Ioo] with x hxS hxD
    obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌊x⁻¹⌋₊ = j + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 (one_lt_inv_iff₀.2 hxD).le).ne'
    have hmem : ∀ i : Fin N, x ∈ Ioo (((i : ℕ) : ℝ) + 1 + 1)⁻¹ (((i : ℕ) : ℝ) + 1)⁻¹ ↔ (i : ℕ) = j :=
      fun i => ⟨fun h => by have := (hfl i x hxD.1).2 ⟨h.1, h.2.le⟩; omega, fun h => by
        have := (hfl i x hxD.1).1 (by omega)
        exact ⟨this.1, this.2.lt_of_ne fun e => hxS ⟨i, e.symm⟩⟩⟩
    have hfx : f x = c (j + 1) := by
      show c ⌊x⁻¹⌋₊ = _
      rw [hj]
    rw [hfx]
    rcases lt_or_ge j N with hjN | hjN
    · rw [Finset.sum_eq_single ⟨j, hjN⟩
        (fun b _ hb => indicator_of_notMem (fun h => hb (Fin.ext ((hmem b).1 h))) _)
        (fun h => absurd (Finset.mem_univ _) h),
        indicator_of_mem ((hmem ⟨j, hjN⟩).2 rfl)]
      simp [hε.le]
    · rw [Finset.sum_eq_zero (fun i _ => indicator_of_notMem
        (fun h => by have := (hmem i).1 h; omega) _), sub_zero, hcc]
      push_cast
      rw [inv_le_comm₀ (by positivity) hε]
      have : (N : ℝ) ≤ j := by exact_mod_cast hjN
      linarith
  have hnot : ¬ ∃ g : ℝ → ℝ, f =ᵐ[volume.restrict OMA.S_mo_167493.D] g ∧
      BoundedVariationOn g OMA.S_mo_167493.D := by
    rintro ⟨g, hfg, hbv⟩
    have hpt : ∀ j : ℕ, ∃ y, (((j : ℝ) + 1 + 1)⁻¹ < y ∧ y < ((j : ℝ) + 1)⁻¹) ∧
        g y = c (j + 1) := by
      intro j
      have hne : volume.restrict (Ioo ((j : ℝ) + 1 + 1)⁻¹ ((j : ℝ) + 1)⁻¹) ≠ 0 := by
        rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
        linarith [hlt j]
      have := ae_neBot.2 hne
      obtain ⟨y, hy, hfy⟩ := ((ae_restrict_mem measurableSet_Ioo).and
        (ae_restrict_of_ae_restrict_of_subset (hsub j) hfg)).exists
      exact ⟨y, hy, by
        rw [← hfy]
        exact congrArg c ((hfl j y (lt_trans (by positivity) hy.1)).2 ⟨hy.1, hy.2.le⟩)⟩
    choose y hy hgy using hpt
    have hmono : Monotone (fun i => OrderDual.toDual (y i)) := by
      apply monotone_nat_of_le_succ
      intro i
      have h1 := (hy (i + 1)).2
      have h2 := (hy i).1
      push_cast at h1
      exact OrderDual.toDual_le_toDual.2 (by linarith)
    have hvar : ∀ M, ∑ i ∈ Finset.range M, edist (g (y (i + 1))) (g (y i)) ≤
        eVariationOn g OMA.S_mo_167493.D := by
      intro M
      rw [← eVariationOn.comp_ofDual]
      exact eVariationOn.sum_le (f := g ∘ OrderDual.ofDual) hmono
        (fun i => hsub i (hy i))
    have key : ∀ i : ℕ, 1 / ((i : ℝ) + 1) ≤ |c (i + 1 + 1) - c (i + 1)| := by
      intro i
      have e : c (i + 1 + 1) - c (i + 1) = (-1) ^ i * (((i : ℝ) + 2)⁻¹ + ((i : ℝ) + 1)⁻¹) := by
        simp only [c]
        push_cast
        ring
      rw [one_div, e, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity)]
      have : (0 : ℝ) ≤ ((i : ℝ) + 2)⁻¹ := by positivity
      linarith
    have hsum : ∀ M, ENNReal.ofReal (∑ i ∈ Finset.range M, 1 / ((i : ℝ) + 1)) ≤
        eVariationOn g OMA.S_mo_167493.D := by
      intro M
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hvar M)
      rw [edist_dist, Real.dist_eq, hgy, hgy]
      exact ENNReal.ofReal_le_ofReal (key i)
    obtain ⟨M, hM⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
      (eVariationOn g OMA.S_mo_167493.D).toReal).exists
    have h2 := ENNReal.toReal_mono hbv (hsum M)
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => by positivity)] at h2
    linarith
  exact hnot ((hmain f (memLp_top_of_bound
    ((measurable_from_nat (f := c)).comp (Nat.measurable_floor.comp measurable_inv)).aestronglyMeasurable 1
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, hcc]
      exact Nat.cast_inv_le_one _))).1 hnice)
