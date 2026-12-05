import OMAStatements.S_arxiv_2304_06050

open OMA.S_arxiv_2304_06050

private theorem ellipse (a b : ℝ) (z : ℝ × ℝ) :
    z ∈ numericalRange a b ↔
      ∃ p q : ℝ, p^2 + q^2 ≤ 1 / 4 ∧ z = ((a+b)*p, (a-b)*q) := by
  constructor
  · rintro ⟨x, y, u, v, hn, rfl⟩
    refine ⟨x*u + y*v, x*v - y*u, ?_, rfl⟩
    have hprod : (x*u + y*v)^2 + (x*v - y*u)^2 =
        (x^2+y^2)*(u^2+v^2) := by ring
    rw [hprod]
    nlinarith [sq_nonneg (x^2+y^2-(u^2+v^2))]
  · rintro ⟨p, q, hp, rfl⟩
    let d := Real.sqrt (1 - 4*(p^2+q^2))
    have hd : 0 ≤ d := Real.sqrt_nonneg _
    have hd2 : d^2 = 1 - 4*(p^2+q^2) := Real.sq_sqrt (by linarith)
    let r := Real.sqrt ((1+d)/2)
    have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
    have hr2 : r^2 = (1+d)/2 := Real.sq_sqrt (by positivity)
    have hpoly : (r^2)^2 - r^2 + p^2+q^2 = 0 := by
      rw [hr2]
      nlinarith [hd2]
    refine ⟨r, 0, p/r, q/r, ?_, ?_⟩
    · field_simp
      nlinarith
    · have hp' : r*(p/r) = p := by field_simp
      have hq' : r*(q/r) = q := by field_simp
      simp [hp', hq']

private theorem shrink (a b u : ℝ) (h : |b| ≤ |a|) :
    ∃ v : ℝ, a*v = b*u ∧ v^2 ≤ u^2 := by
  by_cases ha : a = 0
  · have hb : b = 0 := abs_eq_zero.mp (le_antisymm (by simpa [ha] using h) (abs_nonneg b))
    exact ⟨0, by simp [ha, hb], by simpa using sq_nonneg u⟩
  · refine ⟨(b/a)*u, ?_, sq_le_sq.mpr ?_⟩
    · field_simp
    · rw [abs_mul, abs_div]
      calc
        |b| / |a| * |u| ≤ 1 * |u| :=
          mul_le_mul_of_nonneg_right ((div_le_one (abs_pos.mpr ha)).mpr h) (abs_nonneg _)
        _ = |u| := one_mul _

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_06050.main := by
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
  have ha : 0 ≤ a₁+a₂ := add_nonneg ha₁ ha₂
  have hb : 0 ≤ b₁+b₂ := add_nonneg hb₁ hb₂
  constructor
  · intro h
    have hx := (ellipse b₁ b₂ ((b₁+b₂)*(1/2), 0)).mpr
      ⟨1/2, 0, by norm_num, by simp⟩
    have hy := (ellipse b₁ b₂ (0, (b₁-b₂)*(1/2))).mpr
      ⟨0, 1/2, by norm_num, by simp⟩
    obtain ⟨px, qx, hxD, hxE⟩ := (ellipse a₁ a₂ _).mp (h hx)
    obtain ⟨py, qy, hyD, hyE⟩ := (ellipse a₁ a₂ _).mp (h hy)
    have hp : |px| ≤ 1/2 := by
      have hp' : px^2 ≤ (1/2 : ℝ)^2 := by nlinarith [sq_nonneg qx]
      simpa using sq_le_sq.mp hp'
    have hq : |qy| ≤ 1/2 := by
      have hq' : qy^2 ≤ (1/2 : ℝ)^2 := by nlinarith [sq_nonneg py]
      simpa using sq_le_sq.mp hq' 
    have hₓ := congrArg (fun z : ℝ × ℝ => |z.1|) hxE
    have hᵧ := congrArg (fun z : ℝ × ℝ => |z.2|) hyE
    dsimp at hₓ hᵧ
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at hₓ hᵧ
    rw [abs_of_nonneg ha, abs_of_nonneg hb] at hₓ
    constructor
    · have hle := mul_le_mul_of_nonneg_left hq (abs_nonneg (a₁-a₂))
      linarith
    · have hle := mul_le_mul_of_nonneg_left hp ha
      linarith
  · rintro ⟨hd, hs⟩ z hz
    obtain ⟨p, q, hD, rfl⟩ := (ellipse b₁ b₂ z).mp hz
    have hsum : |b₁+b₂| ≤ |a₁+a₂| := by simpa [abs_of_nonneg ha, abs_of_nonneg hb] using hs
    obtain ⟨x, hx, hx'⟩ := shrink _ _ p hsum
    obtain ⟨y, hy, hy'⟩ := shrink _ _ q hd
    exact (ellipse a₁ a₂ _).mpr ⟨x, y, by linarith, by rw [hx, hy]⟩
