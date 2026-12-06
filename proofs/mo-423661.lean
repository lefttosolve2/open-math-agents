import OMAStatements.S_mo_423661

namespace OMA.P423661

noncomputable def g (s : ℂ) (n : ℤ) : ℂ := if n = 0 then 0 else ((n : ℤ) : ℂ) ^ (-s)

lemma g_two (s : ℂ) (n : ℤ) (hn : 0 ≤ n) : g s (2 * n) = (2 : ℂ) ^ (-s) * g s n := by
  unfold g
  rcases eq_or_lt_of_le hn with h | h
  · subst h; simp
  · have h2 : (2 : ℤ) * n ≠ 0 := by positivity
    rw [if_neg h2, if_neg h.ne']
    have hn' : ((n : ℤ) : ℂ) = ((n : ℝ) : ℂ) := by simp
    have e : (((2 * n : ℤ)) : ℂ) = ((2 : ℝ) : ℂ) * ((n : ℝ) : ℂ) := by push_cast; ring
    rw [e, hn', Complex.mul_cpow_ofReal_nonneg (by norm_num) (by exact_mod_cast hn)]
    norm_num

lemma sq_add_sq_eq_zero (p : ℤ × ℤ) (c : ℤ) (hc : 0 < c) :
    c * p.1 ^ 2 + p.2 ^ 2 = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : p.1 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
      (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
  · rintro rfl; simp

lemma term_eq (s : ℂ) (c : ℤ) (hc : 0 < c) (p : ℤ × ℤ) :
    (if p = 0 then (0 : ℂ) else ((c * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s)) =
      g s (c * p.1 ^ 2 + p.2 ^ 2) := by
  unfold g
  by_cases hp : p = 0
  · rw [if_pos hp, if_pos ((sq_add_sq_eq_zero p c hc).mpr hp)]
  · rw [if_neg hp, if_neg (fun h => hp ((sq_add_sq_eq_zero p c hc).mp h))]

lemma summable_F (s : ℂ) (hs : 1 < s.re) :
    Summable (fun p : ℤ × ℤ => g s (p.1 ^ 2 + p.2 ^ 2)) := by
  have hk : 2 < 2 * s.re := by linarith
  have H := EisensteinSeries.summable_one_div_norm_rpow hk
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff] at H
  refine Summable.of_norm_bounded H (fun p => ?_)
  simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply]
  rw [EisensteinSeries.norm_eq_max_natAbs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold g
  by_cases hp : p.1 ^ 2 + p.2 ^ 2 = 0
  · rw [if_pos hp, norm_zero]; positivity
  · rw [if_neg hp]
    have hpos : (0 : ℤ) < p.1 ^ 2 + p.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    have hposR : (0 : ℝ) < ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hpos
    rw [show (((p.1 ^ 2 + p.2 ^ 2 : ℤ)) : ℂ) = (((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hposR, Complex.neg_re]
    set m : ℕ := max p.1.natAbs p.2.natAbs with hm
    have hmsq : ((m : ℤ)) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      rcases le_total p.1.natAbs p.2.natAbs with h | h
      · rw [hm, max_eq_right h]; nlinarith [Int.natAbs_sq p.2, sq_nonneg p.1]
      · rw [hm, max_eq_left h]; nlinarith [Int.natAbs_sq p.1, sq_nonneg p.2]
    have hmpos : 0 < m := by
      by_contra h0
      have : m = 0 := by omega
      rw [this] at hmsq
      have h1 : p.1 = 0 := by
        have : p.1.natAbs = 0 := by omega
        omega
      have h2 : p.2 = 0 := by
        have : p.2.natAbs = 0 := by omega
        omega
      apply hp; rw [h1, h2]; ring
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hmsqR : (m : ℝ) ^ 2 ≤ ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) := by exact_mod_cast hmsq
    calc ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℝ) ^ (-s.re) ≤ ((m : ℝ) ^ 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hmsqR (by linarith)
      _ = (m : ℝ) ^ (-(2 * s.re)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmR.le]; congr 1; push_cast; ring

/-- reindexing a sum over a sublattice given as the range of an injective map -/
lemma tsum_indicator_eq (F : ℤ × ℤ → ℂ) (A : Set (ℤ × ℤ)) (e : ℤ × ℤ → ℤ × ℤ)
    (he : Function.Injective e) (h1 : ∀ q, e q ∈ A) (h2 : ∀ p ∈ A, ∃ q, e q = p) :
    ∑' p, A.indicator F p = ∑' q, F (e q) := by
  rw [← he.tsum_eq]
  · exact tsum_congr fun q => Set.indicator_of_mem (h1 q) F
  · intro p hp
    obtain ⟨q, hq⟩ := h2 p (Set.support_indicator_subset hp)
    exact ⟨q, hq⟩

end OMA.P423661

open OMA.P423661 in
theorem OMA.solution : type_of% @OMA.S_mo_423661.main := by
  intro s hs
  set F : ℤ × ℤ → ℂ := fun p => g s (p.1 ^ 2 + p.2 ^ 2) with hF
  have hS : ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = ∑' p, F p := by
    refine tsum_congr fun p => ?_
    have := term_eq s 1 one_pos p
    simp only [one_mul] at this
    exact this
  have hT : ∑' p : ℤ × ℤ, (if p = 0 then (0 : ℂ) else ((4 * p.1 ^ 2 + p.2 ^ 2 : ℤ) : ℂ) ^ (-s))
      = ∑' p : ℤ × ℤ, g s (4 * p.1 ^ 2 + p.2 ^ 2) :=
    tsum_congr fun p => term_eq s 4 (by norm_num) p
  rw [hS, hT]
  set S := ∑' p, F p with hSdef
  set T := ∑' p : ℤ × ℤ, g s (4 * p.1 ^ 2 + p.2 ^ 2) with hTdef
  set a : ℂ := (2 : ℂ) ^ (-s) with ha
  have hsum := summable_F s hs
  let A : Set (ℤ × ℤ) := {p | Even p.1}
  let B : Set (ℤ × ℤ) := {p | Even p.2}
  let C : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)}
  let D : Set (ℤ × ℤ) := {p | Even p.1 ∧ Even p.2}
  have hA : ∑' p, A.indicator F p = T := by
    rw [tsum_indicator_eq F A (fun q => (2 * q.1, q.2))]
    · refine tsum_congr fun q => ?_
      simp only [hF]; congr 1; ring
    · intro q r h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.2
    · intro q; exact ⟨q.1, by ring⟩
    · rintro ⟨x, y⟩ ⟨r, hr⟩
      have hr' : x = r + r := hr
      exact ⟨(r, y), Prod.ext (show 2 * r = x by omega) rfl⟩
  have hB : ∑' p, B.indicator F p = T := by
    rw [tsum_indicator_eq F B (fun q => (q.2, 2 * q.1))]
    · refine tsum_congr fun q => ?_
      simp only [hF]; congr 1; ring
    · intro q r h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) h.1
    · intro q; exact ⟨q.1, by ring⟩
    · rintro ⟨x, y⟩ ⟨r, hr⟩
      have hr' : y = r + r := hr
      exact ⟨(r, x), Prod.ext rfl (show 2 * r = y by omega)⟩
  have hC : ∑' p, C.indicator F p = a * S := by
    rw [tsum_indicator_eq F C (fun q => (q.1 + q.2, q.1 - q.2)), hSdef, ← tsum_mul_left]
    · refine tsum_congr fun q => ?_
      simp only [hF]
      rw [ha, ← g_two s _ (by positivity)]; congr 1; ring
    · intro q r h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro q; exact ⟨q.1, by ring⟩
    · rintro ⟨x, y⟩ ⟨r, hr⟩
      have hr' : x + y = r + r := hr
      exact ⟨(r, r - y), by simp only [Prod.mk.injEq]; constructor <;> omega⟩
  have hD : ∑' p, D.indicator F p = a * (a * S) := by
    rw [tsum_indicator_eq F D (fun q => (2 * q.1, 2 * q.2)), hSdef, ← tsum_mul_left,
      ← tsum_mul_left]
    · refine tsum_congr fun q => ?_
      simp only [hF]
      rw [ha, ← g_two s _ (by positivity), ← g_two s _ (by positivity)]; congr 1; ring
    · intro q r h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    · intro q; exact ⟨⟨q.1, by ring⟩, ⟨q.2, by ring⟩⟩
    · rintro ⟨x, y⟩ ⟨⟨r, hr⟩, ⟨t, ht⟩⟩
      have hr' : x = r + r := hr
      have ht' : y = t + t := ht
      exact ⟨(r, t), by simp only [Prod.mk.injEq]; constructor <;> omega⟩
  have hpt : ∀ p, A.indicator F p + B.indicator F p + C.indicator F p
      = F p + 2 * D.indicator F p := by
    intro p
    simp only [Set.indicator_apply, A, B, C, D, Set.mem_ofPred_eq]
    rcases Int.even_or_odd p.1 with h1 | h1 <;> rcases Int.even_or_odd p.2 with h2 | h2
    · simp [h1, h2, Even.add h1 h2]; ring
    · have h2' : ¬ Even p.2 := Int.not_even_iff_odd.mpr h2
      have h3 : ¬ Even (p.1 + p.2) := Int.not_even_iff_odd.mpr (Even.add_odd h1 h2)
      simp [h1, h2', h3]
    · have h1' : ¬ Even p.1 := Int.not_even_iff_odd.mpr h1
      have h3 : ¬ Even (p.1 + p.2) := Int.not_even_iff_odd.mpr (Odd.add_even h1 h2)
      simp [h1', h2, h3]
    · have h1' : ¬ Even p.1 := Int.not_even_iff_odd.mpr h1
      have h2' : ¬ Even p.2 := Int.not_even_iff_odd.mpr h2
      simp [h1', h2', Odd.add_odd h1 h2]
  have key0 : ∑' p, A.indicator F p + ∑' p, B.indicator F p + ∑' p, C.indicator F p
      = ∑' p, F p + 2 * ∑' p, D.indicator F p := by
    rw [← (hsum.indicator A).tsum_add (hsum.indicator B),
      ← ((hsum.indicator A).add (hsum.indicator B)).tsum_add (hsum.indicator C),
      ← tsum_mul_left, ← hsum.tsum_add ((hsum.indicator D).mul_left 2)]
    exact tsum_congr hpt
  have key : T + T + a * S = S + 2 * (a * (a * S)) := by
    rw [hA, hB, hC, hD, ← hSdef] at key0
    exact key0
  have h2pow : (2 : ℂ) ^ (1 - 2 * s) = 2 * (a * a) := by
    rw [ha, show (1 : ℂ) - 2 * s = 1 + (-s + -s) by ring,
      Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  rw [h2pow]
  linear_combination key / 2

