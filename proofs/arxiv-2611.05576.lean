import OMAStatements.S_arxiv_2611_05576

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05576.main := by
  intro p r hp hr
  let A := 4*p+2*p^2
  let B := p^4+2*p^3-p^2
  let D := A^2/4+A*p-B
  let s := Real.sqrt D
  let lo := p+A/2-s
  let hi := p+A/2+s
  change (0 ≤ A*r-B ∧ r-p ≤ Real.sqrt (A*r-B)) ↔
    if p < Real.sqrt 5 then B/A ≤ r ∧ r ≤ hi else lo ≤ r ∧ r ≤ hi
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : D = p^2*(4*p+9) := by dsimp [D,A,B]; ring
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg D
  have hs2 : s^2 = D := Real.sq_sqrt hD0
  have hp5 : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hhi : p < hi := by dsimp [hi]; linarith
  have hB : B-A*p = p^2*(p^2-5) := by dsimp [A,B]; ring
  have rad : 0 ≤ A*r-B ↔ B/A ≤ r := by
    rw [div_le_iff₀ hA]
    constructor <;> intro h <;> linarith
  have sq : (r-p)^2 ≤ A*r-B ↔ lo ≤ r ∧ r ≤ hi := by
    have e : (r - (p+A/2))^2 - s^2 = (r-p)^2 - (A*r-B) := by
      rw [hs2]
      dsimp [D]
      ring
    have H : (r-p)^2 ≤ A*r-B ↔ (r-(p+A/2))^2 ≤ s^2 := by
      constructor <;> intro h <;> linarith
    rw [H, sq_le_sq, abs_of_nonneg hs, abs_le]
    dsimp [lo,hi]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have nonnegCase (h : p ≤ r) :
      (0 ≤ A*r-B ∧ r-p ≤ Real.sqrt (A*r-B)) ↔ lo ≤ r ∧ r ≤ hi := by
    constructor
    · rintro ⟨h₀,h₁⟩
      exact sq.mp ((Real.le_sqrt (sub_nonneg.mpr h) h₀).mp h₁)
    · intro h₁
      have h₂ := sq.mpr h₁
      have h₀ := (sq_nonneg (r-p)).trans h₂
      exact ⟨h₀,(Real.le_sqrt (sub_nonneg.mpr h) h₀).mpr h₂⟩
  split_ifs with h
  · by_cases hpr : p ≤ r
    · constructor
      · intro H
        exact ⟨rad.mp H.1,((nonnegCase hpr).mp H).2⟩
      · rintro ⟨h₁,h₂⟩
        have hd : (A/2)^2 ≤ s^2 := by
          rw [hs2]
          dsimp only [D]
          have hpb : p^2 < 5 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt 5+p by positivity)]
          have hba := mul_neg_of_pos_of_neg (sq_pos_of_pos hp) (sub_neg.mpr hpb)
          nlinarith [hB]
        have hls : A/2 ≤ s := by nlinarith [mul_nonneg (div_nonneg hA.le (by norm_num : (0:ℝ) ≤ 2)) hs]
        exact (nonnegCase hpr).mpr ⟨by dsimp [lo]; linarith, h₂⟩
    · have he : r < p := lt_of_not_ge hpr
      constructor
      · exact fun H => ⟨rad.mp H.1,he.le.trans hhi.le⟩
      · exact fun H => ⟨rad.mpr H.1,(sub_nonpos.mpr he.le).trans (Real.sqrt_nonneg _)⟩
  · have hpb : 5 ≤ p^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (show 0 ≤ p+Real.sqrt 5 by positivity)]
    have hBp : A*p ≤ B := by
      rw [← sub_nonneg, hB]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hpb)
    constructor
    · intro H
      have he : A*p ≤ A*r := hBp.trans (by linarith [H.1])
      exact (nonnegCase (by
        by_contra! hn
        exact (mul_lt_mul_of_pos_left hn hA).not_ge he)).mp H
    · intro H
      have hzero := (sq_nonneg (r-p)).trans (sq.mpr H)
      have he : A*p ≤ A*r := hBp.trans (by linarith)
      exact (nonnegCase (by
        by_contra! hn
        exact (mul_lt_mul_of_pos_left hn hA).not_ge he)).mpr H
