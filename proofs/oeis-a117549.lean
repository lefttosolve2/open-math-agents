import OMAStatements.S_oeis_a117549

open Finset Nat List OMA.S_oeis_a117549

theorem OMA.solution : type_of% @OMA.S_oeis_a117549.main := by
  rintro r _ A ⟨hA1, hA2⟩
  have hlen : (glue A).length = 5 * A.length - 2 := by
    simp only [glue, length_append, length_replicate, length_map]; omega
  refine ⟨⟨fun x hx => ?_, fun k hk => ?_⟩, hlen⟩
  · simp only [glue, mem_append, mem_replicate, List.mem_map] at hx
    rcases hx with (((h | ⟨_, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, rfl⟩) | h
    · exact hA1 x h
    · omega
    · omega
    · omega
    · exact hA1 x h
  · rw [hlen] at hk
    obtain ⟨m, hm⟩ : ∃ m, A.length = m + 1 := ⟨A.length - 1, by omega⟩
    let s := 2 * m + 1
    let a : ℕ → ZMod 5 := fun j => (A.getD j 0 : ZMod 5)
    let b : ℕ → ZMod 5 := fun j => ((glue A).getD j 0 : ZMod 5)
    let sh : ℕ → ℕ → ZMod 5 := fun o j => if o ≤ j then a (j - o) else 0
    have ha0 : ∀ j, m + 1 ≤ j → a j = 0 := fun j hj => by
      simp [a, getD_eq_getElem?_getD, getElem?_eq_none (by omega : A.length ≤ j)]
    have hb0 : ∀ j, 5 * m + 3 ≤ j → b j = 0 := fun j hj => by
      simp [b, getD_eq_getElem?_getD, getElem?_eq_none (by omega : (glue A).length ≤ j)]
    have hZ0 : ∀ i, (replicate (A.length - 1) 0).getD i 0 = 0 := fun i => by
      simp [getD_eq_getElem?_getD]
    have hb : ∀ j, b j = sh 0 j + 3 * sh s j + sh (2 * s) j := fun j => by
      let Z := replicate (A.length - 1) 0
      let M := A.map (fun x => 3 * x % 5)
      have lZ : Z.length = m := by simp [Z, hm]
      have lM : M.length = m + 1 := by simp [M, hm]
      have l2 : (A ++ Z).length = s := by simp [s, hm, lZ]; omega
      have l3 : (A ++ Z ++ M).length = 3 * m + 2 := by simp [lM]; omega
      have l4 : (A ++ Z ++ M ++ Z).length = 2 * s := by simp [lZ, s]; omega
      change (((A ++ Z ++ M ++ Z ++ A).getD j 0 : ℕ) : ZMod 5) = _
      by_cases h1 : j < m + 1
      · rw [getD_append _ _ _ _ (by omega), getD_append _ _ _ _ (by omega),
          getD_append _ _ _ _ (by omega), getD_append _ _ _ _ (by omega)]
        simp only [sh, a, Nat.zero_le, if_true, Nat.sub_zero, show ¬s ≤ j by omega, show ¬2 * s ≤ j by omega, if_false, mul_zero, add_zero]
      · by_cases h2 : j < s
        · rw [getD_append _ _ _ _ (by omega), getD_append _ _ _ _ (by omega),
            getD_append _ _ _ _ (by omega), getD_append_right _ _ _ _ (by omega), hZ0]
          simp only [sh, Nat.zero_le, if_true, Nat.sub_zero, ha0 j (by omega), show ¬s ≤ j by omega, show ¬2 * s ≤ j by omega, if_false, mul_zero, add_zero, Nat.cast_zero]
        · by_cases h3 : j < 3 * m + 2
          · rw [getD_append _ _ _ _ (by omega), getD_append _ _ _ _ (by omega),
              getD_append_right _ _ _ _ (by omega), l2, getD_map (l := A) (d := 0), ZMod.natCast_mod]
            simp only [sh, a, Nat.zero_le, if_true, Nat.sub_zero, ha0 j (by omega), show s ≤ j by omega, show ¬2 * s ≤ j by omega, if_false, zero_add, add_zero, Nat.cast_mul, Nat.cast_ofNat]
          · by_cases h4 : j < 2 * s
            · rw [getD_append _ _ _ _ (by omega), getD_append_right _ _ _ _ (by omega), hZ0]
              simp only [sh, Nat.zero_le, if_true, Nat.sub_zero, ha0 j (by omega), show s ≤ j by omega, ha0 (j - s) (by omega), show ¬2 * s ≤ j by omega, if_false, mul_zero, add_zero, Nat.cast_zero]
            · rw [getD_append_right _ _ _ _ (by omega), l4]
              simp only [sh, a, Nat.zero_le, if_true, Nat.sub_zero, ha0 j (by omega), show s ≤ j by omega, ha0 (j - s) (by omega), show 2 * s ≤ j by omega, mul_zero, zero_add]
    have hT : ∀ p, p < m + 1 → ∑ j ∈ range (m + 1 - p), a j * a (j + p) = (r : ZMod 5) := fun p hp => by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).2 (hA2 p (by omega))
      simpa [corr, hm, a] using h
    have hpair : ∀ o1 o2, o1 ≤ 2 * s → ∑ i ∈ range (5 * m + 3), sh o1 i * sh o2 (i + k) =
        if o1 + k ≤ o2 + m ∧ o2 ≤ o1 + k + m then (r : ZMod 5) else 0 := fun o1 o2 ho1 => by
      rw [show 5 * m + 3 = o1 + (m + 1) + (5 * m + 3 - o1 - (m + 1)) by omega,
        sum_range_add, sum_range_add]
      have hz1 : ∑ i ∈ range o1, sh o1 i * sh o2 (i + k) = 0 := Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi; simp [sh, show ¬o1 ≤ i by omega]
      have hz2 : ∑ i ∈ range (5 * m + 3 - o1 - (m + 1)),
          sh o1 (o1 + (m + 1) + i) * sh o2 (o1 + (m + 1) + i + k) = 0 := Finset.sum_eq_zero fun i _ => by
        simp [sh, ha0 (o1 + (m + 1) + i - o1) (by omega)]
      rw [hz1, hz2, zero_add, add_zero]
      have hs1 : ∑ x ∈ range (m + 1), sh o1 (o1 + x) * sh o2 (o1 + x + k) =
          ∑ x ∈ range (m + 1), a x * sh o2 (o1 + x + k) :=
        sum_congr rfl fun x _ => by simp [sh]
      rw [hs1]
      rcases le_or_gt o2 (o1 + k) with hle | hlt
      · let p := o1 + k - o2
        have hrew : ∀ x, sh o2 (o1 + x + k) = a (x + p) := fun x => by
          dsimp only [sh]; rw [if_pos (by omega), show o1 + x + k - o2 = x + p by omega]
        simp_rw [hrew]
        by_cases hp : p ≤ m
        · rw [if_pos (by omega), show m + 1 = (m + 1 - p) + p by omega, sum_range_add]
          have hzt : ∑ x ∈ range p, a (m + 1 - p + x) * a (m + 1 - p + x + p) = 0 :=
            Finset.sum_eq_zero fun x _ => by rw [ha0 (m + 1 - p + x + p) (by omega), mul_zero]
          rw [hzt, add_zero, hT p (by omega)]
        · rw [if_neg (by omega)]; exact Finset.sum_eq_zero fun x _ => by rw [ha0 (x + p) (by omega), mul_zero]
      · let p := o2 - (o1 + k)
        by_cases hp : p ≤ m
        · rw [if_pos (by omega), show m + 1 = p + (m + 1 - p) by omega, sum_range_add]
          have hzh : ∑ x ∈ range p, a x * sh o2 (o1 + x + k) = 0 := Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_range] at hx; dsimp only [sh]; dsimp only [p] at hx; rw [if_neg (by omega), mul_zero]
          rw [hzh, zero_add, ← hT p (by omega)]
          exact sum_congr rfl fun y _ => by
            dsimp only [sh]; rw [if_pos (by omega), show o1 + (p + y) + k - o2 = y by omega, add_comm p y, mul_comm]
        · rw [if_neg (by omega)]; exact Finset.sum_eq_zero fun x hx => by
            rw [Finset.mem_range] at hx; dsimp only [sh]; dsimp only [p] at hp; rw [if_neg (by omega), mul_zero]
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcorr : ((corr (glue A) k : ℕ) : ZMod 5) = ∑ i ∈ range (5 * m + 3), b i * b (i + k) := by
      unfold corr; rw [hlen, hm, show 5 * (m + 1) - 2 - k = 5 * m + 3 - k by omega]
      simp only [cast_sum, cast_mul]; change ∑ i ∈ range (5 * m + 3 - k), b i * b (i + k) = _
      conv_rhs => rw [show 5 * m + 3 = (5 * m + 3 - k) + k by omega, sum_range_add]
      have hzt : ∑ i ∈ range k, b (5 * m + 3 - k + i) * b (5 * m + 3 - k + i + k) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hb0 (5 * m + 3 - k + i + k) (by omega), mul_zero]
      rw [hzt, add_zero]
    rw [hcorr]
    have hexp : ∑ i ∈ range (5 * m + 3), b i * b (i + k) =
        ∑ i ∈ range (5 * m + 3), sh 0 i * sh 0 (i + k) +
        3 * ∑ i ∈ range (5 * m + 3), sh 0 i * sh s (i + k) +
        ∑ i ∈ range (5 * m + 3), sh 0 i * sh (2 * s) (i + k) +
        3 * ∑ i ∈ range (5 * m + 3), sh s i * sh 0 (i + k) +
        9 * ∑ i ∈ range (5 * m + 3), sh s i * sh s (i + k) +
        3 * ∑ i ∈ range (5 * m + 3), sh s i * sh (2 * s) (i + k) +
        ∑ i ∈ range (5 * m + 3), sh (2 * s) i * sh 0 (i + k) +
        3 * ∑ i ∈ range (5 * m + 3), sh (2 * s) i * sh s (i + k) +
        ∑ i ∈ range (5 * m + 3), sh (2 * s) i * sh (2 * s) (i + k) := by
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [hb i, hb (i + k)]; ring
    rw [hexp, hpair 0 0 (by omega), hpair 0 s (by omega), hpair 0 (2 * s) (by omega),
      hpair s 0 (by omega), hpair s s (by omega), hpair s (2 * s) (by omega),
      hpair (2 * s) 0 (by omega), hpair (2 * s) s (by omega), hpair (2 * s) (2 * s) (by omega)]
    have h5 : (5 : ZMod 5) = 0 := by decide
    rcases lt_or_ge k (m + 1) with c1 | c1
    · simp (disch := omega) only [if_pos, if_neg]; linear_combination (2 * (r : ZMod 5)) * h5
    · rcases lt_or_ge k (3 * m + 2) with c2 | c2
      · simp (disch := omega) only [if_pos, if_neg]; linear_combination (r : ZMod 5) * h5
      · simp (disch := omega) only [if_pos, if_neg]; ring
