import OMAReductions.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1

/-! The exponent equation for `m = 3^a * 5^b * 13^c` has no solution with `a, b, c > 0`.

Write `X = 3^(a+1)`, `Y = 5^(b+1)`, `Z = 13^(c+1)`. Over the integers the equation reads
`P*X*Y*Z + 195*(X*Y*u + X*Z*v + Y*Z*w + X*a' + Y*b' + Z*c' - 95) = 0`
with coefficients that are polynomials in `a, b, c`. When `u, v, w ≥ 0`, three divisibility steps
(by the product of all three powers, then of the two largest, then by the largest) bound the largest
power by a polynomial in the exponents, so all exponents are at most 66. The remaining cases are
closed by reducing the equation modulo `13^4` (for `a, b ≤ 66`) or modulo `125` (for `a = c = 1`). -/

namespace OMA.LeafThirteen245212

/-- A positive multiple-with-remainder that vanishes forces the modulus below the remainder. -/
theorem stage (T K R : ℤ) (hT : 0 < T) (hR : 0 < R) (h : T*K + R = 0) : T ≤ R := by
  have hK : K ≤ -1 := by
    by_contra hk
    have h0 : 0 ≤ K := by omega
    nlinarith [mul_nonneg hT.le h0]
  have := mul_le_mul_of_nonneg_left hK hT.le
  linarith

/-- The three divisibility steps for powers already sorted by size. -/
theorem sorted (x y z u v w a b c P M : ℤ) (hx : 9 ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (huM : u ≤ M) (hvM : v ≤ M) (hwM : w ≤ M)
    (ha : 96 ≤ a) (hb : 96 ≤ b) (hc : 96 ≤ c) (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M)
    (h : P*(x*y*z) + 195*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 95) = 0) :
    z ≤ 45944762500*M^4 := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hM0 : 0 ≤ M := by linarith
  have yz0 : 0 ≤ y*z := mul_nonneg hy0 hz0
  have xz0 : 0 ≤ x*z := mul_nonneg hx0 hz0
  have xy0 : 0 ≤ x*y := mul_nonneg hx0 hy0
  have xM0 : 0 ≤ x*M := mul_nonneg hx0 hM0
  have yM0 : 0 ≤ y*M := mul_nonneg hy0 hM0
  have f1 : 0 ≤ y*z*(M-u) := mul_nonneg yz0 (by linarith)
  have f2 : 0 ≤ y*u*(z-x) := mul_nonneg (mul_nonneg hy0 hu) (by linarith)
  have f3 : 0 ≤ y*z*(M-v) := mul_nonneg yz0 (by linarith)
  have f4 : 0 ≤ z*v*(y-x) := mul_nonneg (mul_nonneg hz0 hv) (by linarith)
  have f5 : 0 ≤ y*z*(M-w) := mul_nonneg yz0 (by linarith)
  have f6 : 0 ≤ z*(M-a) := mul_nonneg hz0 (by linarith)
  have f7 : 0 ≤ a*(z-x) := mul_nonneg (by linarith) (by linarith)
  have f8 : 0 ≤ z*(M-b) := mul_nonneg hz0 (by linarith)
  have f9 : 0 ≤ b*(z-y) := mul_nonneg (by linarith) (by linarith)
  have f10 : 0 ≤ z*(M-c) := mul_nonneg hz0 (by linarith)
  have g1 : 0 ≤ x*y*u := mul_nonneg xy0 hu
  have g2 : 0 ≤ x*z*v := mul_nonneg xz0 hv
  have g3 : 0 ≤ y*z*w := mul_nonneg yz0 hw
  have g4 : (9:ℤ)*96 ≤ x*a := mul_le_mul hx ha (by norm_num) hx0
  have g5 : 0 ≤ y*b := mul_nonneg hy0 (by linarith)
  have g6 : 0 ≤ z*c := mul_nonneg hz0 (by linarith)
  -- first step: the product of all three divides the rest
  have s1 : x*y*z ≤ 195*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 95) :=
    stage (x*y*z) P _ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith) (by linear_combination h)
  have b1 : x ≤ 650*M := by
    by_contra hcon
    have k1 : 0 ≤ y*z*(x - 650*M - 1) := mul_nonneg yz0 (by linarith)
    have k2 : 0 ≤ z*M*(y-9) := mul_nonneg (mul_nonneg hz0 hM0) (by linarith)
    linarith
  -- second step: the product of the two largest divides the rest
  have h1 : 0 ≤ x*z*(M-u) := mul_nonneg xz0 (by linarith)
  have h2 : 0 ≤ x*u*(z-y) := mul_nonneg (mul_nonneg hx0 hu) (by linarith)
  have h3 : 0 ≤ x*z*(M-v) := mul_nonneg xz0 (by linarith)
  have s2 : y*z ≤ 195*(x*y*u + x*z*v + x*a + y*b + z*c - 95) :=
    stage (y*z) (P*x + 195*w) _ (mul_pos (by linarith) (by linarith))
      (by linarith) (by linear_combination h)
  have b2 : y ≤ 455*M*x := by
    by_contra hcon
    have k1 : 0 ≤ z*(y - 455*M*x - 1) := mul_nonneg hz0 (by linarith)
    have k2 : 0 ≤ z*M*(x-9) := mul_nonneg (mul_nonneg hz0 hM0) (by linarith)
    linarith
  -- third step: the largest divides the rest
  have j1 : 0 ≤ x*y*(M-u) := mul_nonneg xy0 (by linarith)
  have j2 : 0 ≤ x*(M-a) := mul_nonneg hx0 (by linarith)
  have j3 : 0 ≤ y*(M-b) := mul_nonneg hy0 (by linarith)
  have s3 : z ≤ 195*(x*y*u + x*a + y*b - 95) :=
    stage z (P*x*y + 195*(x*v + y*w + c)) _ (by linarith)
      (by linarith) (by linear_combination h)
  have b3 : z ≤ 239*M*x*y := by
    have k1 : 0 ≤ y*M*(x-9) := mul_nonneg yM0 (by linarith)
    have k2 : 0 ≤ x*M*(y-9) := mul_nonneg xM0 (by linarith)
    linarith
  have e1 : 239*M*x*y ≤ 239*M*x*(455*M*x) :=
    mul_le_mul_of_nonneg_left b2 (mul_nonneg (mul_nonneg (by norm_num) hM0) hx0)
  have e2 : x*x ≤ 650*M*(650*M) := mul_le_mul b1 b1 hx0 (by linarith)
  have e3 : 108745*M^2*(x*x) ≤ 108745*M^2*(650*M*(650*M)) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  calc z ≤ 239*M*x*y := b3
    _ ≤ 239*M*x*(455*M*x) := e1
    _ = 108745*M^2*(x*x) := by ring
    _ ≤ 108745*M^2*(650*M*(650*M)) := e3
    _ = 45944762500*M^4 := by ring

/-- The same bound for all three powers, whatever their order. -/
theorem sym (x y z u v w a b c P M : ℤ) (hx : 9 ≤ x) (hy : 9 ≤ y) (hz : 9 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (huM : u ≤ M) (hvM : v ≤ M) (hwM : w ≤ M)
    (ha : 96 ≤ a) (hb : 96 ≤ b) (hc : 96 ≤ c) (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M)
    (h : P*(x*y*z) + 195*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 95) = 0) :
    x ≤ 45944762500*M^4 ∧ y ≤ 45944762500*M^4 ∧ z ≤ 45944762500*M^4 := by
  rcases le_total x y with h1 | h1
  · rcases le_total y z with h2 | h2
    · have := sorted x y z u v w a b c P M hx h1 h2 hu hv hw huM hvM hwM ha hb hc haM hbM hcM h
      exact ⟨by linarith, by linarith, this⟩
    · rcases le_total x z with h3 | h3
      · have := sorted x z y v u w a c b P M hx h3 h2 hv hu hw hvM huM hwM ha hc hb haM hcM hbM
          (by linear_combination h)
        exact ⟨by linarith, this, by linarith⟩
      · have := sorted z x y v w u c a b P M hz h3 h1 hv hw hu hvM hwM huM hc ha hb hcM haM hbM
          (by linear_combination h)
        exact ⟨by linarith, this, by linarith⟩
  · rcases le_total x z with h2 | h2
    · have := sorted y x z u w v b a c P M hy h1 h2 hu hw hv huM hwM hvM hb ha hc hbM haM hcM
        (by linear_combination h)
      exact ⟨by linarith, by linarith, this⟩
    · rcases le_total y z with h3 | h3
      · have := sorted y z x w u v b c a P M hy h3 h2 hw hu hv hwM huM hvM hb hc ha hbM hcM haM
          (by linear_combination h)
        exact ⟨this, by linarith, by linarith⟩
      · have := sorted z y x w v u c b a P M hz h3 h1 hw hv hu hwM hvM huM hc hb ha hcM hbM haM
          (by linear_combination h)
        exact ⟨this, by linarith, by linarith⟩

/-- An exponential beats the polynomial bound from 68 on. -/
theorem growth (m : ℕ) (hm : 68 ≤ m) : 45944762500*(48*m^2)^4 < 3^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 : 8*(m+1)^2 ≤ 9*m^2 := by nlinarith
    have h4 : (8*(m+1)^2)^4 ≤ (9*m^2)^4 := Nat.pow_le_pow_left h8 4
    calc 45944762500*(48*(m+1)^2)^4 = 45944762500*1296*(8*(m+1)^2)^4 := by ring
      _ ≤ 45944762500*1296*(9*m^2)^4 := Nat.mul_le_mul_left _ h4
      _ ≤ 3*(45944762500*(48*m^2)^4) := by nlinarith [Nat.zero_le (m^8)]
      _ < 3*3^m := by linarith
      _ = 3^(m+1) := by ring

/-- The equation in integer form bounds some power `T` that sits below one of `X, Y, Z`. -/
theorem core (X Y Z α β γ ν T : ℤ) (hX : 9 ≤ X) (hY : 9 ≤ Y) (hZ : 9 ≤ Z)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hαν : α ≤ ν) (hβν : β ≤ ν) (hγν : γ ≤ ν)
    (hT : T ≤ X ∨ T ≤ Y ∨ T ≤ Z)
    (hu : 96 ≤ (2*α+1)*(4*β+3)) (hv : 96 ≤ (2*α+1)*(12*γ+11))
    (h : 195*((X*(2*α+1)+1)*(Y*(4*β+3)+1)*(Z*(12*γ+11)+1) + 96*((X-1)*(Y-1)*(Z-1)))
      = 18432*(X*Y*Z*((α+1)*(β+1)*(γ+1)))) :
    T ≤ 45944762500*(48*(ν+1)^2)^4 := by
  have pab : α*β ≤ ν*ν := mul_le_mul hαν hβν (by linarith) (by linarith)
  have pac : α*γ ≤ ν*ν := mul_le_mul hαν hγν (by linarith) (by linarith)
  have pbc : β*γ ≤ ν*ν := mul_le_mul hβν hγν (by linarith) (by linarith)
  have qbc : (1:ℤ)*1 ≤ β*γ := mul_le_mul hβ hγ (by norm_num) (by linarith)
  have hνν : (1:ℤ)*1 ≤ ν*ν := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  obtain ⟨hx, hy, hz⟩ := sym X Y Z ((2*α+1)*(4*β+3)-96) ((2*α+1)*(12*γ+11)-96)
    ((4*β+3)*(12*γ+11)-96) (2*α+97) (4*β+99) (12*γ+107)
    (195*((2*α+1)*(4*β+3)*(12*γ+11)+96) - 18432*((α+1)*(β+1)*(γ+1))) (48*(ν+1)^2)
    hX hY hZ (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by linear_combination h)
  rcases hT with h1 | h1 | h1
  exacts [h1.trans hx, h1.trans hy, h1.trans hz]

/-- Reducing the equation modulo a divisor of the power `Z`. -/
theorem modl (G H C Z W N d : ℕ) (hZ : 1 ≤ Z) (hd : d ∣ Z)
    (h : 195*(G*(Z*C+1) + 96*(H*(Z-1))) = 18432*(W*Z*N)) :
    18720*H % d = 195*G % d := by
  obtain ⟨e, rfl⟩ := hd
  zify [hZ] at h
  have key : (18720*H) ≡ (195*G) [MOD d] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    exact ⟨e*(18432*(W*N) - 195*(G*C) - 18720*H), by push_cast; linear_combination h⟩
  exact key

/-- For `a, b ≤ 66` the reduced equation fails modulo `13^4`. -/
theorem box1 : ∀ a < 67, ∀ b < 67, 0 < a → 0 < b →
    18720*((3^(a+1)-1)*(5^(b+1)-1)) % 13^4
      ≠ 195*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)) % 13^4 := by
  decide +kernel

/-- For `a, b ≤ 66` and `c ≤ 2` the equation fails outright. -/
theorem box2 : ∀ a < 67, ∀ b < 67, 0 < a → 0 < b → ∀ c ∈ [1, 2],
    195*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(13^(c+1)*(12*c+11)+1)
      +96*((3^(a+1)-1)*(5^(b+1)-1)*(13^(c+1)-1)))
    ≠ 18432*(3^(a+1)*5^(b+1)*13^(c+1)*((a+1)*(b+1)*(c+1))) := by
  decide +kernel

theorem leaf (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 195*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(13^(c+1)*(12*c+11)+1)
      +96*((3^(a+1)-1)*(5^(b+1)-1)*(13^(c+1)-1)))
    = 18432*(3^(a+1)*5^(b+1)*13^(c+1)*((a+1)*(b+1)*(c+1)))) : False := by
  have hX1 : 1 ≤ 3^(a+1) := Nat.one_le_pow _ _ (by norm_num)
  have hY1 : 1 ≤ 5^(b+1) := Nat.one_le_pow _ _ (by norm_num)
  have hZ1 : 1 ≤ 13^(c+1) := Nat.one_le_pow _ _ (by norm_num)
  -- small `a, b`: every `c`
  by_cases hbox : a ≤ 66 ∧ b ≤ 66
  · obtain ⟨ha6, hb6⟩ := hbox
    by_cases hc5 : c < 3
    · have hmem : c ∈ [1, 2] := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        omega
      exact box2 a (by omega) b (by omega) ha hb c hmem h
    · have hd : 13^4 ∣ 13^(c+1) := pow_dvd_pow 13 (by omega)
      exact box1 a (by omega) b (by omega) ha hb (modl _ _ _ _ _ _ (13^4) hZ1 hd h)
  -- `a = c = 1`: every `b`
  by_cases hac : a = 1 ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hac
    have hd : 125 ∣ 5^(b+1) := by
      have : 5^3 ∣ 5^(b+1) := pow_dvd_pow 5 (by omega)
      exact this
    have h2 : 195*(((3^(1+1)*(2*1+1)+1)*(13^(1+1)*(12*1+11)+1))*(5^(b+1)*(4*b+3)+1)
        + 96*(((3^(1+1)-1)*(13^(1+1)-1))*(5^(b+1)-1)))
        = 18432*((3^(1+1)*13^(1+1))*5^(b+1)*((1+1)*(b+1)*(1+1))) :=
      Eq.trans (by ring) (h.trans (by ring))
    have key := modl _ _ _ _ _ _ 125 hY1 hd h2
    norm_num at key
  -- the general case: all exponents are at most 66
  obtain ⟨n, han, hbn, hcn, hn⟩ : ∃ n, a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ (a = n ∨ b = n ∨ c = n) :=
    ⟨max a (max b c), by omega, by omega, by omega, by omega⟩
  have hX9 : (9:ℤ) ≤ 3^(a+1) := by
    have : 9 ≤ 3^(a+1) :=
      calc 9 = 3^2 := by norm_num
        _ ≤ 3^(a+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hY9 : (9:ℤ) ≤ 5^(b+1) := by
    have : 9 ≤ 5^(b+1) :=
      calc 9 ≤ 5^2 := by norm_num
        _ ≤ 5^(b+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hZ9 : (9:ℤ) ≤ 13^(c+1) := by
    have : 9 ≤ 13^(c+1) :=
      calc 9 ≤ 13^2 := by norm_num
        _ ≤ 13^(c+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hT : (3:ℤ)^(n+1) ≤ 3^(a+1) ∨ (3:ℤ)^(n+1) ≤ 5^(b+1) ∨ (3:ℤ)^(n+1) ≤ 13^(c+1) := by
    rcases hn with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl (by exact_mod_cast Nat.pow_le_pow_left (show 3 ≤ 5 by norm_num) _))
    · exact Or.inr (Or.inr (by exact_mod_cast Nat.pow_le_pow_left (show 3 ≤ 13 by norm_num) _))
  have hu : (96:ℤ) ≤ (2*a+1)*(4*b+3) := by
    have : 96 ≤ (2*a+1)*(4*b+3) := by
      have h67 : 67 ≤ a ∨ 67 ≤ b := by omega
      rcases h67 with h67 | h67
      · calc 96 ≤ 135*7 := by norm_num
          _ ≤ (2*a+1)*(4*b+3) := Nat.mul_le_mul (by omega) (by omega)
      · calc 96 ≤ 3*271 := by norm_num
          _ ≤ (2*a+1)*(4*b+3) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  have hv : (96:ℤ) ≤ (2*a+1)*(12*c+11) := by
    have : 96 ≤ (2*a+1)*(12*c+11) := by
      have h2 : 2 ≤ a ∨ 2 ≤ c := by omega
      rcases h2 with h2 | h2
      · calc 96 ≤ 5*23 := by norm_num
          _ ≤ (2*a+1)*(12*c+11) := Nat.mul_le_mul (by omega) (by omega)
      · calc 96 ≤ 3*35 := by norm_num
          _ ≤ (2*a+1)*(12*c+11) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  zify [hX1, hY1, hZ1] at h
  have key := core (3^(a+1)) (5^(b+1)) (13^(c+1)) a b c n (3^(n+1)) hX9 hY9 hZ9
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT hu hv h
  by_cases hn68 : 68 ≤ n+1
  · have g := growth (n+1) hn68
    have g2 : (45944762500*(48*((n:ℤ)+1)^2)^4) < 3^(n+1) := by exact_mod_cast g
    linarith
  · exact hbox ⟨by omega, by omega⟩

end OMA.LeafThirteen245212

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1.H3
  intro cost fixed envelope poly cut length w budget threshold step two next small a b c ha hb hc _ h
  exact OMA.LeafThirteen245212.leaf a b c ha hb hc h
