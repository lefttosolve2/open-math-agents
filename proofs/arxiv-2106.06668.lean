import OMAStatements.S_arxiv_2106_06668

namespace OMA.Aux

lemma le43 (a s P : ℝ) (hs : 0 ≤ s) (h : (a^2+s)^2+P^2 = 16/9) : a^2+s ≤ 4/3 := by
  nlinarith [sq_nonneg P, sq_nonneg a]

lemma s_small (a b s P Q : ℝ) (hs : 0 ≤ s) (hA : (a^2+s)^2+P^2 = 16/9)
    (hB : (b^2+s)^2+Q^2 = 16/9) (hab : (b-a)^2 = 4) : s ≤ 1/3 := by
  have := le43 a s P hs hA
  have := le43 b s Q hs hB
  nlinarith [sq_nonneg (a+b)]

lemma core (a b s P Q : ℝ) (hs : 0 ≤ s) (hA : (a^2+s)^2+P^2 = 16/9)
    (hB : (b^2+s)^2+Q^2 = 16/9) (hab : (b-a)^2 = 4) (hPQ : 16/3 ≤ (P-Q)^2) : False := by
  have h1 : 2 + 2*s ≤ (a^2+s) + (b^2+s) := by nlinarith [sq_nonneg (a+b)]
  nlinarith [sq_nonneg (P+Q), sq_nonneg ((a^2+s) - (b^2+s))]

lemma dsq (j k : ℤ) (hjk : j ≠ k) (a b : ℝ) (ha : b - a = 2*((k:ℝ)-j))
    (hA : a^2 ≤ 4/3) (hB : b^2 ≤ 4/3) : ((k:ℝ)-j)^2 = 1 := by
  have h0 : (b-a)^2 = 4*((k:ℝ)-j)^2 := by rw [ha]; ring
  have h1 : ((k:ℝ)-j)^2 ≤ 4/3 := by nlinarith [sq_nonneg (a+b)]
  have h2 : (k - j)^2 ≤ 1 := by
    by_contra hc
    push Not at hc
    have : (2:ℤ) ≤ (k-j)^2 := hc
    have : (2:ℝ) ≤ ((k:ℝ)-j)^2 := by exact_mod_cast this
    linarith
  have h3 : (k - j)^2 ≠ 0 := by
    intro h; apply hjk; have := pow_eq_zero_iff (n:=2) (by norm_num) |>.mp h; omega
  have h4 : (k-j)^2 = 1 := by
    have := sq_nonneg (k-j); omega
  exact_mod_cast h4

lemma plusCase (r : ℝ) (hr : r^2 = 3) (hr0 : 0 < r) (j k : ℤ) (hjk : j ≠ k)
    (x y t u : ℝ) (hu : 0 ≤ u)
    (h1 : ((x + 2*(j:ℝ))^2 + y^2 + u)^2 + (t - 8*(j:ℝ)/r - 4*(j:ℝ)*y)^2 = 16/9)
    (h2 : ((x + 2*(k:ℝ))^2 + y^2 + u)^2 + (t - 8*(k:ℝ)/r - 4*(k:ℝ)*y)^2 = 16/9) : False := by
  have hs : 0 ≤ y^2 + u := by positivity
  have e1 : ((x + 2*(j:ℝ))^2 + (y^2+u))^2 + (t - 8*(j:ℝ)/r - 4*(j:ℝ)*y)^2 = 16/9 := by
    rw [← h1]; ring
  have e2 : ((x + 2*(k:ℝ))^2 + (y^2+u))^2 + (t - 8*(k:ℝ)/r - 4*(k:ℝ)*y)^2 = 16/9 := by
    rw [← h2]; ring
  have a1 := le43 _ _ _ hs e1
  have a2 := le43 _ _ _ hs e2
  have hd := dsq j k hjk (x + 2*(j:ℝ)) (x + 2*(k:ℝ)) (by ring) (by linarith [sq_nonneg y]) (by linarith [sq_nonneg y])
  have hab : ((x + 2*(k:ℝ)) - (x + 2*(j:ℝ)))^2 = 4 := by
    have : ((x + 2*(k:ℝ)) - (x + 2*(j:ℝ)))^2 = 4 * ((k:ℝ)-j)^2 := by ring
    rw [this, hd]; norm_num
  have hs3 := s_small _ _ _ _ _ hs e1 e2 hab
  have hy : (r*y)^2 ≤ 1 := by rw [mul_pow, hr]; linarith
  have hy' : -1 ≤ r*y := by nlinarith [sq_nonneg (r*y+1)]
  apply core _ _ _ _ _ hs e1 e2 hab
  have : (t - 8*(j:ℝ)/r - 4*(j:ℝ)*y) - (t - 8*(k:ℝ)/r - 4*(k:ℝ)*y)
      = ((k:ℝ)-j) * ((8 + 4*(r*y))/r) := by field_simp; ring
  rw [this, mul_pow, hd, one_mul, div_pow, hr, le_div_iff₀ (by norm_num)]
  have h4 : 4 ≤ 8 + 4*(r*y) := by linarith
  nlinarith [mul_le_mul h4 h4 (by norm_num) (by linarith)]

lemma minusCase (r : ℝ) (hr : r^2 = 3) (hr0 : 0 < r) (j k : ℤ) (hjk : j ≠ k)
    (x y t u : ℝ) (hu : 0 ≤ u)
    (h1 : ((x + 2*(j:ℝ))^2 + (y + 2/r)^2 + u)^2 + (t - 4*(j:ℝ)*y + 4*x/r)^2 = 16/9)
    (h2 : ((x + 2*(k:ℝ))^2 + (y + 2/r)^2 + u)^2 + (t - 4*(k:ℝ)*y + 4*x/r)^2 = 16/9) : False := by
  have hs : 0 ≤ (y + 2/r)^2 + u := by positivity
  have e1 : ((x + 2*(j:ℝ))^2 + ((y + 2/r)^2+u))^2 + (t - 4*(j:ℝ)*y + 4*x/r)^2 = 16/9 := by
    rw [← h1]; ring
  have e2 : ((x + 2*(k:ℝ))^2 + ((y + 2/r)^2+u))^2 + (t - 4*(k:ℝ)*y + 4*x/r)^2 = 16/9 := by
    rw [← h2]; ring
  have a1 := le43 _ _ _ hs e1
  have a2 := le43 _ _ _ hs e2
  have hd := dsq j k hjk (x + 2*(j:ℝ)) (x + 2*(k:ℝ)) (by ring) (by linarith [sq_nonneg (y+2/r)]) (by linarith [sq_nonneg (y+2/r)])
  have hab : ((x + 2*(k:ℝ)) - (x + 2*(j:ℝ)))^2 = 4 := by
    have : ((x + 2*(k:ℝ)) - (x + 2*(j:ℝ)))^2 = 4 * ((k:ℝ)-j)^2 := by ring
    rw [this, hd]; norm_num
  have hs3 := s_small _ _ _ _ _ hs e1 e2 hab
  have hw : (r*y + 2)^2 ≤ 1 := by
    have : (r*y+2)^2 = 3 * (y + 2/r)^2 := by
      rw [← hr]; field_simp
    rw [this]; linarith
  have hy1 : r*y ≤ -1 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (show 0 < r*y+1 by linarith) (show 0 < r*y+3 by linarith)]
  have hy : 1 ≤ (r*y)^2 := by
    have := mul_nonneg (show 0 ≤ -(r*y)-1 by linarith) (show 0 ≤ 1-(r*y) by linarith)
    nlinarith [this]
  apply core _ _ _ _ _ hs e1 e2 hab
  have : (t - 4*(j:ℝ)*y + 4*x/r) - (t - 4*(k:ℝ)*y + 4*x/r) = ((k:ℝ)-j) * (4*y) := by ring
  rw [this, mul_pow, hd, one_mul]
  have : (r*y)^2 = 3*y^2 := by rw [mul_pow, hr]
  linarith

end OMA.Aux

open OMA.S_arxiv_2106_06668 OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_06668.main := by
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := by positivity
  constructor
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, h1⟩ ⟨-, h2⟩
    exact plusCase _ hr hr0 j k hjk x y t u hu h1 h2
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro ⟨x, y, t, u⟩ ⟨hu, h1⟩ ⟨-, h2⟩
    exact minusCase _ hr hr0 j k hjk x y t u hu h1 h2
