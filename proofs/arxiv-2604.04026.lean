import OMAStatements.S_arxiv_2604_04026

namespace OMA.X_arxiv_2604_04026

open Real

noncomputable def areaSq (x y q : ℝ) : ℝ := (x + y + q) ^ 2 - 4 * x * y

lemma area_comm (x y q : ℝ) : areaSq x y q = areaSq y x q := by unfold areaSq; ring

lemma square_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 ≤ b ^ 2 :=
  (sq_le_sq₀ ha (ha.trans hab)).2 hab

lemma quadratic_le {x p a b M : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p)
    (h0 : b ≤ M) (hp : p ^ 2 + a * p + b ≤ M) :
    x ^ 2 + a * x + b ≤ M := by
  have hx2 : x ^ 2 ≤ p * x := by nlinarith only [mul_nonneg (sub_nonneg.mpr hxp) hx]
  by_cases h : 0 ≤ p + a
  · nlinarith only [hx2, hp, mul_le_mul_of_nonneg_right hxp h]
  · nlinarith only [hx2, h0, mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge h)]

lemma area_le_of_endpoints {x y q p M : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p)
    (h0 : areaSq 0 y q ≤ M) (hp : areaSq p y q ≤ M) : areaSq x y q ≤ M := by
  have heq (z : ℝ) : areaSq z y q = z ^ 2 + (2 * (q - y)) * z + (y + q) ^ 2 := by
    unfold areaSq
    ring
  rw [heq] at h0 hp ⊢
  exact quadratic_le hx hxp (by simpa using h0) hp

lemma area_box {x y p r q M : ℝ} (hx : 0 ≤ x) (hxp : x ≤ p) (hy : 0 ≤ y) (hyr : y ≤ r)
    (h00 : areaSq 0 0 q ≤ M) (hp0 : areaSq p 0 q ≤ M)
    (h0r : areaSq 0 r q ≤ M) (hpr : areaSq p r q ≤ M) :
    areaSq x y q ≤ M := by
  apply area_le_of_endpoints hx hxp
  · rw [area_comm]
    exact area_le_of_endpoints hy hyr h00 (by rwa [area_comm])
  · rw [area_comm]
    exact area_le_of_endpoints hy hyr (by rwa [area_comm]) (by rwa [area_comm])

lemma area_negative_shift {x y z B : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxB : x ≤ B) (hyB : y ≤ B) (hzB : z ≤ B) :
    areaSq x y (-z) ≤ B ^ 2 := by
  unfold areaSq
  by_cases h : z ≤ x + y
  · have h₁ := square_mono (sub_nonneg.mpr h) (show x + y + -z ≤ x + y by linarith)
    have h₂ : (x - y) ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith only [h₁, h₂]
  · have hsq : (x + y + -z) ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith) (by linarith)
    nlinarith only [hsq, mul_nonneg hx hy]

lemma bounded_square {s a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ s) (hb' : b ≤ s) :
    (a + b) ^ 2 ≤ 4 * s ^ 2 := by
  have h := square_mono (add_nonneg ha hb) (add_le_add ha' hb')
  nlinarith only [h]

lemma edge_plus_cap {s a₁ a b b' : ℝ} (hs : 0 ≤ s) (ha₁ : 0 ≤ a₁) (ha₁' : a₁ ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : 0 ≤ b') (hb's : b' ≤ s)
    (hnorm : a ^ 2 + b ^ 2 = s ^ 2) : (a₁ + a) ^ 2 + (b + b') ^ 2 ≤ 6 * s ^ 2 := by
  have hsum : a + b ≤ 3 * s / 2 := by
    apply (sq_le_sq₀ (add_nonneg ha hb) (by positivity)).mp
    nlinarith only [hnorm, sq_nonneg (a - b), sq_nonneg s]
  have h₁ := square_mono (add_nonneg ha₁ ha) (add_le_add_left ha₁' a)
  have h₂ := square_mono (add_nonneg hb hb') (add_le_add_right hb's b)
  have h₃ := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * s by positivity)
  nlinarith only [h₁, h₂, h₃, hnorm]

lemma diagonal_bound {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    (4 * s ^ 2 - u ^ 2) * (8 * s ^ 2 + 4 * s * u) ≤ 1024 * s ^ 4 / 27 := by
  have h : 0 ≤ 4 * s / 27 * (3 * u - 2 * s) ^ 2 * (3 * u + 10 * s) := by positivity
  nlinarith only [h]

lemma full_corner {s a₁ a₂ a₃ b₂ b₃ : ℝ} (hs : 0 ≤ s)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃)
    (ha₁' : a₁ ≤ s) (ha₂' : a₂ ≤ s) (ha₃' : a₃ ≤ s)
    (h₂ : a₂ ^ 2 + b₂ ^ 2 = s ^ 2) (h₃ : a₃ ^ 2 + b₃ ^ 2 = s ^ 2) :
    areaSq ((a₁ + a₂) ^ 2) ((a₁ + a₃) ^ 2) ((b₂ + b₃) ^ 2) ≤ 1024 * s ^ 4 / 27 := by
  let u := a₂ + a₃
  let v := a₂ - a₃
  let p := (a₁ + a₂) ^ 2
  let r := (a₁ + a₃) ^ 2
  let q := (b₂ + b₃) ^ 2
  let B := 8 * s ^ 2 + 4 * s * u
  have hu : 0 ≤ u := add_nonneg ha₂ ha₃
  have hQ : q ≤ 4 * s ^ 2 - u ^ 2 - v ^ 2 := by
    dsimp [q, u, v]
    nlinarith only [h₂, h₃, sq_nonneg (b₂ - b₃)]
  have hp : p ≤ (s + a₂) ^ 2 :=
    square_mono (add_nonneg ha₁ ha₂) (add_le_add_left ha₁' a₂)
  have hr : r ≤ (s + a₃) ^ 2 :=
    square_mono (add_nonneg ha₁ ha₃) (add_le_add_left ha₁' a₃)
  have hsum : 2 * (p + r) + q ≤ B := by
    dsimp [B, u, v] at hQ ⊢
    nlinarith only [hp, hr, hQ]
  have hsumSq : (2 * s + u) ^ 2 ≤ B := by
    have hUsq := bounded_square ha₂ ha₃ ha₂' ha₃'
    dsimp [B, u]
    nlinarith only [hUsq]
  have hdiff : (p - r) ^ 2 ≤ v ^ 2 * B := calc
    (p - r) ^ 2 = v ^ 2 * (2 * a₁ + u) ^ 2 := by dsimp [p, r, v, u]; ring
    _ ≤ v ^ 2 * (2 * s + u) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg v)
      apply square_mono (by positivity)
      linarith only [ha₁']
    _ ≤ v ^ 2 * B := mul_le_mul_of_nonneg_left hsumSq (sq_nonneg v)
  have hprod : q * (2 * (p + r) + q) ≤ (4 * s ^ 2 - u ^ 2 - v ^ 2) * B :=
    mul_le_mul hQ hsum (by dsimp [p, r, q]; positivity) ((sq_nonneg _).trans hQ)
  calc
    areaSq p r q = (p - r) ^ 2 + q * (2 * (p + r) + q) := by unfold areaSq; ring
    _ ≤ v ^ 2 * B + (4 * s ^ 2 - u ^ 2 - v ^ 2) * B := add_le_add hdiff hprod
    _ = (4 * s ^ 2 - u ^ 2) * B := by ring
    _ ≤ 1024 * s ^ 4 / 27 := diagonal_bound hs hu

lemma corner_axis {s p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hle : p + q ≤ 6 * s ^ 2) :
    areaSq p 0 q ≤ 1024 * s ^ 4 / 27 := by
  have h := square_mono (add_nonneg hp hq) hle
  unfold areaSq
  nlinarith only [h, sq_nonneg (s ^ 2)]

end OMA.X_arxiv_2604_04026

open Real OMA.X_arxiv_2604_04026

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_04026.main := by
  intro σ hσ a₁ a₂ a₃ k₁ k₂ k₃ h₁ h₂ h₃ hk₁ hk₂ hk₃
  let s := √σ
  let b₂ := √(σ - a₂ ^ 2)
  let b₃ := √(σ - a₃ ^ 2)
  let Q := (b₂ + b₃) ^ 2
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = σ := sq_sqrt hσ.le
  have hb₂ : 0 ≤ b₂ := sqrt_nonneg _
  have hb₃ : 0 ≤ b₃ := sqrt_nonneg _
  have hnorm₂ : a₂ ^ 2 + b₂ ^ 2 = s ^ 2 := by
    have h := square_mono h₂.1 h₂.2
    have h' : 0 ≤ σ - a₂ ^ 2 := by linarith only [h, hs2]
    change a₂ ^ 2 + (√(σ - a₂ ^ 2)) ^ 2 = s ^ 2
    rw [sq_sqrt h', hs2]
    ring
  have hnorm₃ : a₃ ^ 2 + b₃ ^ 2 = s ^ 2 := by
    have h := square_mono h₃.1 h₃.2
    have h' : 0 ≤ σ - a₃ ^ 2 := by linarith only [h, hs2]
    change a₃ ^ 2 + (√(σ - a₃ ^ 2)) ^ 2 = s ^ 2
    rw [sq_sqrt h', hs2]
    ring
  have hb₂' : b₂ ≤ s := (sq_le_sq₀ hb₂ hs).mp (by linarith only [hnorm₂, sq_nonneg a₂])
  have hb₃' : b₃ ≤ s := (sq_le_sq₀ hb₃ hs).mp (by linarith only [hnorm₃, sq_nonneg a₃])
  apply sub_nonneg.mpr
  rw [← hs2]
  have hgoal : areaSq k₁ k₂ (-k₃) ≤ 1024 * s ^ 4 / 27 := by
    by_cases hk₃' : 0 ≤ k₃
    · have hpos := area_negative_shift hk₁.1 hk₂.1 hk₃'
        (hk₁.2.trans (bounded_square h₁.1 h₂.1 h₁.2 h₂.2))
        (hk₂.2.trans (bounded_square h₁.1 h₃.1 h₁.2 h₃.2))
        (hk₃.2.trans (bounded_square h₂.1 h₃.1 h₂.2 h₃.2))
      nlinarith only [hpos, sq_nonneg (s ^ 2)]
    · have hQ : -k₃ ≤ Q := by linarith only [hk₃.1]
      have hshift : areaSq k₁ k₂ (-k₃) ≤ areaSq k₁ k₂ Q := by
        unfold areaSq
        exact sub_le_sub_right
          (square_mono (by linarith only [hk₁.1, hk₂.1, le_of_not_ge hk₃']) (by linarith only [hQ])) _
      have hP₂ : (a₁ + a₂) ^ 2 + Q ≤ 6 * s ^ 2 :=
        edge_plus_cap hs h₁.1 h₁.2 h₂.1 hb₂ hb₃ hb₃' hnorm₂
      have hP₃ : (a₁ + a₃) ^ 2 + Q ≤ 6 * s ^ 2 := by
        have h := edge_plus_cap hs h₁.1 h₁.2 h₃.1 hb₃ hb₂ hb₂' hnorm₃
        simpa [Q, add_comm b₂ b₃] using h
      refine hshift.trans (area_box hk₁.1 hk₁.2 hk₂.1 hk₂.2 ?_ ?_ ?_ ?_)
      · apply corner_axis le_rfl (sq_nonneg _)
        linarith only [hP₂, sq_nonneg (a₁ + a₂)]
      · exact corner_axis (sq_nonneg _) (sq_nonneg _) hP₂
      · rw [area_comm]
        exact corner_axis (sq_nonneg _) (sq_nonneg _) hP₃
      · exact full_corner hs h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2 hnorm₂ hnorm₃
  simpa [areaSq, sub_eq_add_neg, ← pow_mul] using hgoal
