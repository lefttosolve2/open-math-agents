import OMAStatements.S_mo_403768

open OMA.S_mo_403768
open scoped ContDiff

private theorem segment_coefficients {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (b : Set.Icc (0 : ℝ) 1 → Y) (hb : b ∈ segmentCurves Y n) :
    ∃ a : ℕ → Y, ∀ t : Set.Icc (0 : ℝ) 1,
      b t = ∑ i ∈ Finset.range (n + 1), t.val ^ i • a i := by
  induction n generalizing b with
  | zero =>
    obtain ⟨v, rfl⟩ := hb
    exact ⟨fun _ => v, fun t => by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, r, hr, rfl⟩ := hb
    obtain ⟨a, ha⟩ := ih l hl
    obtain ⟨b, hb⟩ := ih r hr
    refine ⟨fun i => (if i ≤ n then a i else 0) +
      (if i = 0 then 0 else b (i - 1) - a (i - 1)), ?_⟩
    intro t
    dsimp only
    rw [ha, hb]
    simp only [smul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i ∈ Finset.range (n + 2),
        t.val ^ i • (if i ≤ n then a i else 0)) =
        ∑ i ∈ Finset.range (n + 1), t.val ^ i • a i := by
      rw [Finset.sum_range_succ]
      simp only [Nat.not_succ_le_self, if_false, smul_zero, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    have hsecond : (∑ i ∈ Finset.range (n + 2),
        t.val ^ i • (if i = 0 then 0 else b (i - 1) - a (i - 1))) =
        t.val • ((∑ i ∈ Finset.range (n + 1), t.val ^ i • b i) -
          ∑ i ∈ Finset.range (n + 1), t.val ^ i • a i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel, smul_zero, add_zero,
        pow_succ', mul_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
    rw [hfirst, hsecond, sub_smul, one_smul, smul_sub]
    abel

private theorem deriv_sum_powers_at_zero {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : ℕ → Y) (n i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
    iteratedDeriv i (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), t ^ j • a j) 0 =
      (i.factorial : ℝ) • a i := by
  have hp (j : ℕ) : ContDiff ℝ (i : ℕ∞ω) (fun t : ℝ => t ^ j) := contDiff_id.pow j
  rw [iteratedDeriv_fun_sum (f := fun j (t : ℝ) => t ^ j • a j)
    (fun j _ => ((hp j).smul contDiff_const).contDiffAt)]
  calc
    _ = ∑ j ∈ Finset.range (n + 1), (if i = j then (j.factorial : ℝ) else 0) • a j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [iteratedDeriv_smul_const (hp j).contDiffAt (a j), iteratedDeriv_fun_pow_zero]
      by_cases h : i = j <;> simp [h]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]

theorem OMA.solution : type_of% @OMA.S_mo_403768.main := by
  intro X Y _ _ _ _ n f hf hsegment
  refine ⟨0, fun i => (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0, ?_⟩
  intro y
  let line : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight y
  let b : Set.Icc (0 : ℝ) 1 → X := fun t => line t.val
  have hb : b ∈ segmentCurves X 1 := by
    refine ⟨fun _ => 0, ⟨0, rfl⟩, fun _ => y, ⟨y, rfl⟩, ?_⟩
    funext t
    simp [b, line]
  obtain ⟨a, ha⟩ := segment_coefficients n (f ∘ b) (hsegment b hb)
  let p (t : ℝ) : Y := ∑ j ∈ Finset.range (n + 1), t ^ j • a j
  have heq : Set.EqOn (f ∘ line) p (Set.Icc 0 1) := fun t ht => ha ⟨t, ht⟩
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hpoly (i : ℕ) : ContDiff ℝ (i : ℕ∞ω) p := by
    apply ContDiff.sum
    intro j _
    exact (contDiff_id.pow j).smul contDiff_const
  have hvalue : f y = ∑ i ∈ Finset.range (n + 1), a i := by
    simpa [p, line] using heq (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [hvalue]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfi : ContDiff ℝ (i : ℕ∞ω) (f ∘ line) := (hf.of_le (by exact_mod_cast hin)).comp line.contDiff
  have hcoeff : iteratedDeriv i (f ∘ line) 0 = (i.factorial : ℝ) • a i := by
    calc
      _ = iteratedDerivWithin i (f ∘ line) (Set.Icc 0 1) 0 :=
        (iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one hfi.contDiffAt hzero).symm
      _ = iteratedDerivWithin i p (Set.Icc 0 1) 0 := iteratedDerivWithin_congr heq hzero
      _ = iteratedDeriv i p 0 :=
        iteratedDerivWithin_eq_iteratedDeriv uniqueDiffOn_Icc_zero_one (hpoly i).contDiffAt hzero
      _ = _ := deriv_sum_powers_at_zero a n i hi
  have hline : iteratedDeriv i (f ∘ line) 0 = iteratedFDeriv ℝ i f 0 (fun _ => y) := by
    rw [iteratedDeriv, line.iteratedFDeriv_comp_right hf 0 (by exact_mod_cast hin)]
    simp [line]
  simp only [sub_zero, smul_apply, ← hline, hcoeff, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_smul]
