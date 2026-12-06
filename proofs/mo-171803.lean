import OMAStatements.S_mo_171803

private lemma abs_coord_lt_one {i : Fin 3} {b : Bool} {y : OMA.S_mo_171803.Point}
    (hc : OMA.S_mo_171803.cone i b y) (j : Fin 3) : |y j| < 1 := by
  rcases hc with ⟨hpos, hlt, hsum⟩
  have hi_abs : |y i| = OMA.S_mo_171803.height i b y := by
    dsimp [OMA.S_mo_171803.height] at hpos hlt ⊢
    cases b <;> simp at hpos hlt ⊢ <;> exact hpos.le
  have hi_lt1 : |y i| < 1 := hi_abs ▸ hlt
  by_cases hij : j = i
  · subst hij; exact hi_lt1
  · have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
    have hle : (y j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (y k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem
    have hsq_h : (OMA.S_mo_171803.height i b y) ^ 2 = (y i) ^ 2 := by
      dsimp [OMA.S_mo_171803.height]
      cases b <;> simp
    have hyj_sq : (y j) ^ 2 < 1 := by
      have hi_sq : (y i) ^ 2 < 1 := by nlinarith [abs_nonneg (y i), sq_abs (y i)]
      linarith
    nlinarith [sq_abs (y j)]

private lemma sq_other_lt {i : Fin 3} {b : Bool} {y : OMA.S_mo_171803.Point}
    (hc : OMA.S_mo_171803.cone i b y) {j : Fin 3} (hj : j ≠ i) : (y j) ^ 2 < (y i) ^ 2 := by
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
  have hle : (y j) ^ 2 ≤ ∑ k ∈ Finset.univ.erase i, (y k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (y k)) hmem
  have hsq_h : (OMA.S_mo_171803.height i b y) ^ 2 = (y i) ^ 2 := by
    dsimp [OMA.S_mo_171803.height]
    cases b <;> simp
  linarith [hc.2.2]

theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  refine ⟨?_, ?_⟩
  · intro c d hne x ⟨hc, hd⟩
    rcases c with ⟨c1, ci, cb⟩
    rcases d with ⟨d1, di, db⟩
    dsimp [OMA.S_mo_171803.translated] at hc hd
    have hcell : c1 = d1 := by
      funext j
      have hu : |x j - 2 * (c1 j : ℝ)| < 1 := abs_coord_lt_one hc j
      have hv : |x j - 2 * (d1 j : ℝ)| < 1 := abs_coord_lt_one hd j
      have hdiff : |(2 : ℝ) * ((d1 j : ℝ) - (c1 j : ℝ))| < 2 := by
        have heq : (2 : ℝ) * ((d1 j : ℝ) - (c1 j : ℝ)) =
            (x j - 2 * (c1 j : ℝ)) - (x j - 2 * (d1 j : ℝ)) := by ring
        rw [heq]
        calc |(x j - 2 * (c1 j : ℝ)) - (x j - 2 * (d1 j : ℝ))|
          _ ≤ |x j - 2 * (c1 j : ℝ)| + |x j - 2 * (d1 j : ℝ)| := abs_sub _ _
          _ < 1 + 1 := add_lt_add hu hv
          _ = 2 := by norm_num
      have hsub1 : |(d1 j - c1 j : ℤ)| < (1 : ℤ) := by
        have : |(d1 j : ℝ) - (c1 j : ℝ)| < 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdiff
          linarith
        exact_mod_cast (by simpa [Int.cast_abs] using this : ((|(d1 j - c1 j)| : ℤ) : ℝ) < (1 : ℤ))
      have h0 : d1 j - c1 j = 0 := by rw [abs_lt] at hsub1; omega
      omega
    subst hcell
    have hidx : ci = di := by
      by_contra hne_i
      have h1 := sq_other_lt hc (Ne.symm hne_i)
      have h2 := sq_other_lt hd hne_i
      linarith
    subst hidx
    have hbool : cb ≠ db := fun hb => hne (by subst hb; rfl)
    have hc1 := hc.1
    have hd1 := hd.1
    dsimp [OMA.S_mo_171803.height] at hc1 hd1
    cases cb <;> cases db <;> simp_all <;> linarith
  · have hint : ∫ t in (0 : ℝ)..1, t ^ 2 = 1 / 3 := by
      have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
        intro t _
        have h1 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
        simpa using h1
      have hintg : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume 0 1 :=
        (continuous_pow 2).intervalIntegrable 0 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hintg]
      norm_num
    rw [intervalIntegral.integral_const_mul, hint]
    ring
