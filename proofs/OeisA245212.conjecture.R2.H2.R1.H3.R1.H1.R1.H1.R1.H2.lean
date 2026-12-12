import OMAReductions.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1

/-! The exponent equation for `m = 3^a * 5^b * 11^c` has no solution with `a, b, c > 0`.

Write `X = 3^(a+1)`, `Y = 5^(b+1)`, `Z = 11^(c+1)`. Over the integers the equation reads
`P*X*Y*Z + 165*(X*Y*u + X*Z*v + Y*Z*w + X*a' + Y*b' + Z*c' - 79) = 0`
with coefficients that are polynomials in `a, b, c`. When `u, v, w ≥ 0`, three divisibility steps
(by the product of all three powers, then of the two largest, then by the largest) bound the largest
power by a polynomial in the exponents, so all exponents are at most 64. The remaining cases are
closed by reducing the equation modulo `11^6` (for `a, b ≤ 64`) or modulo `5^4` (for `a = c = 1`). -/

namespace OMA.LeafEleven245212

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
    (ha : 80 ≤ a) (hb : 80 ≤ b) (hc : 80 ≤ c) (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M)
    (h : P*(x*y*z) + 165*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 79) = 0) :
    z ≤ 23525425000*M^4 := by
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
  have g4 : (9:ℤ)*80 ≤ x*a := mul_le_mul hx ha (by norm_num) hx0
  have g5 : 0 ≤ y*b := mul_nonneg hy0 (by linarith)
  have g6 : 0 ≤ z*c := mul_nonneg hz0 (by linarith)
  -- first step: the product of all three divides the rest
  have s1 : x*y*z ≤ 165*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 79) :=
    stage (x*y*z) P _ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      (by linarith) (by linear_combination h)
  have b1 : x ≤ 550*M := by
    by_contra hcon
    have k1 : 0 ≤ y*z*(x - 550*M - 1) := mul_nonneg yz0 (by linarith)
    have k2 : 0 ≤ z*M*(y-9) := mul_nonneg (mul_nonneg hz0 hM0) (by linarith)
    linarith
  -- second step: the product of the two largest divides the rest
  have h1 : 0 ≤ x*z*(M-u) := mul_nonneg xz0 (by linarith)
  have h2 : 0 ≤ x*u*(z-y) := mul_nonneg (mul_nonneg hx0 hu) (by linarith)
  have h3 : 0 ≤ x*z*(M-v) := mul_nonneg xz0 (by linarith)
  have s2 : y*z ≤ 165*(x*y*u + x*z*v + x*a + y*b + z*c - 79) :=
    stage (y*z) (P*x + 165*w) _ (mul_pos (by linarith) (by linarith))
      (by linarith) (by linear_combination h)
  have b2 : y ≤ 385*M*x := by
    by_contra hcon
    have k1 : 0 ≤ z*(y - 385*M*x - 1) := mul_nonneg hz0 (by linarith)
    have k2 : 0 ≤ z*M*(x-9) := mul_nonneg (mul_nonneg hz0 hM0) (by linarith)
    linarith
  -- third step: the largest divides the rest
  have j1 : 0 ≤ x*y*(M-u) := mul_nonneg xy0 (by linarith)
  have j2 : 0 ≤ x*(M-a) := mul_nonneg hx0 (by linarith)
  have j3 : 0 ≤ y*(M-b) := mul_nonneg hy0 (by linarith)
  have s3 : z ≤ 165*(x*y*u + x*a + y*b - 79) :=
    stage z (P*x*y + 165*(x*v + y*w + c)) _ (by linarith)
      (by linarith) (by linear_combination h)
  have b3 : z ≤ 202*M*x*y := by
    have k1 : 0 ≤ y*M*(x-9) := mul_nonneg yM0 (by linarith)
    have k2 : 0 ≤ x*M*(y-9) := mul_nonneg xM0 (by linarith)
    linarith
  have e1 : 202*M*x*y ≤ 202*M*x*(385*M*x) :=
    mul_le_mul_of_nonneg_left b2 (mul_nonneg (mul_nonneg (by norm_num) hM0) hx0)
  have e2 : x*x ≤ 550*M*(550*M) := mul_le_mul b1 b1 hx0 (by linarith)
  have e3 : 77770*M^2*(x*x) ≤ 77770*M^2*(550*M*(550*M)) :=
    mul_le_mul_of_nonneg_left e2 (by positivity)
  calc z ≤ 202*M*x*y := b3
    _ ≤ 202*M*x*(385*M*x) := e1
    _ = 77770*M^2*(x*x) := by ring
    _ ≤ 77770*M^2*(550*M*(550*M)) := e3
    _ = 23525425000*M^4 := by ring

/-- The same bound for all three powers, whatever their order. -/
theorem sym (x y z u v w a b c P M : ℤ) (hx : 9 ≤ x) (hy : 9 ≤ y) (hz : 9 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (huM : u ≤ M) (hvM : v ≤ M) (hwM : w ≤ M)
    (ha : 80 ≤ a) (hb : 80 ≤ b) (hc : 80 ≤ c) (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M)
    (h : P*(x*y*z) + 165*(x*y*u + x*z*v + y*z*w + x*a + y*b + z*c - 79) = 0) :
    x ≤ 23525425000*M^4 ∧ y ≤ 23525425000*M^4 ∧ z ≤ 23525425000*M^4 := by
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

/-- An exponential beats the polynomial bound from 66 on. -/
theorem growth (m : ℕ) (hm : 66 ≤ m) : 23525425000*(40*m^2)^4 < 3^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h8 : 8*(m+1)^2 ≤ 9*m^2 := by nlinarith
    have h4 : (8*(m+1)^2)^4 ≤ (9*m^2)^4 := Nat.pow_le_pow_left h8 4
    calc 23525425000*(40*(m+1)^2)^4 = 23525425000*625*(8*(m+1)^2)^4 := by ring
      _ ≤ 23525425000*625*(9*m^2)^4 := Nat.mul_le_mul_left _ h4
      _ ≤ 3*(23525425000*(40*m^2)^4) := by nlinarith [Nat.zero_le (m^8)]
      _ < 3*3^m := by linarith
      _ = 3^(m+1) := by ring

/-- The equation in integer form bounds some power `T` that sits below one of `X, Y, Z`. -/
theorem core (X Y Z α β γ ν T : ℤ) (hX : 9 ≤ X) (hY : 9 ≤ Y) (hZ : 9 ≤ Z)
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hαν : α ≤ ν) (hβν : β ≤ ν) (hγν : γ ≤ ν)
    (hT : T ≤ X ∨ T ≤ Y ∨ T ≤ Z)
    (hu : 80 ≤ (2*α+1)*(4*β+3)) (hv : 80 ≤ (2*α+1)*(10*γ+9))
    (h : 165*((X*(2*α+1)+1)*(Y*(4*β+3)+1)*(Z*(10*γ+9)+1) + 80*((X-1)*(Y-1)*(Z-1)))
      = 12800*(X*Y*Z*((α+1)*(β+1)*(γ+1)))) :
    T ≤ 23525425000*(40*(ν+1)^2)^4 := by
  have pab : α*β ≤ ν*ν := mul_le_mul hαν hβν (by linarith) (by linarith)
  have pac : α*γ ≤ ν*ν := mul_le_mul hαν hγν (by linarith) (by linarith)
  have pbc : β*γ ≤ ν*ν := mul_le_mul hβν hγν (by linarith) (by linarith)
  have qbc : (1:ℤ)*1 ≤ β*γ := mul_le_mul hβ hγ (by norm_num) (by linarith)
  have hνν : (1:ℤ)*1 ≤ ν*ν := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  obtain ⟨hx, hy, hz⟩ := sym X Y Z ((2*α+1)*(4*β+3)-80) ((2*α+1)*(10*γ+9)-80)
    ((4*β+3)*(10*γ+9)-80) (2*α+81) (4*β+83) (10*γ+89)
    (165*((2*α+1)*(4*β+3)*(10*γ+9)+80) - 12800*((α+1)*(β+1)*(γ+1))) (40*(ν+1)^2)
    hX hY hZ (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
    (by linear_combination h)
  rcases hT with h1 | h1 | h1
  exacts [h1.trans hx, h1.trans hy, h1.trans hz]

/-- Reducing the equation modulo a divisor of the power `Z`. -/
theorem modl (G H C Z W N d : ℕ) (hZ : 1 ≤ Z) (hd : d ∣ Z)
    (h : 165*(G*(Z*C+1) + 80*(H*(Z-1))) = 12800*(W*Z*N)) :
    13200*H % d = 165*G % d := by
  obtain ⟨e, rfl⟩ := hd
  zify [hZ] at h
  have key : (13200*H) ≡ (165*G) [MOD d] := by
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    exact ⟨e*(12800*(W*N) - 165*(G*C) - 13200*H), by push_cast; linear_combination h⟩
  exact key

/-- For `a, b ≤ 64` the reduced equation fails modulo `11^6`. -/
theorem box1 : ∀ a < 65, ∀ b < 65, 0 < a → 0 < b →
    13200*((3^(a+1)-1)*(5^(b+1)-1)) % 11^6
      ≠ 165*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)) % 11^6 := by
  decide +kernel

/-- For `a, b ≤ 64` and `c ≤ 4` the equation fails outright. -/
theorem box2 : ∀ a < 65, ∀ b < 65, 0 < a → 0 < b → ∀ c ∈ [1, 2, 3, 4],
    165*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(11^(c+1)*(10*c+9)+1)
      +80*((3^(a+1)-1)*(5^(b+1)-1)*(11^(c+1)-1)))
    ≠ 12800*(3^(a+1)*5^(b+1)*11^(c+1)*((a+1)*(b+1)*(c+1))) := by
  decide +kernel

theorem leaf (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : 165*((3^(a+1)*(2*a+1)+1)*(5^(b+1)*(4*b+3)+1)*(11^(c+1)*(10*c+9)+1)
      +80*((3^(a+1)-1)*(5^(b+1)-1)*(11^(c+1)-1)))
    = 12800*(3^(a+1)*5^(b+1)*11^(c+1)*((a+1)*(b+1)*(c+1)))) : False := by
  have hX1 : 1 ≤ 3^(a+1) := Nat.one_le_pow _ _ (by norm_num)
  have hY1 : 1 ≤ 5^(b+1) := Nat.one_le_pow _ _ (by norm_num)
  have hZ1 : 1 ≤ 11^(c+1) := Nat.one_le_pow _ _ (by norm_num)
  -- small `a, b`: every `c`
  by_cases hbox : a ≤ 64 ∧ b ≤ 64
  · obtain ⟨ha6, hb6⟩ := hbox
    by_cases hc5 : c < 5
    · have hmem : c ∈ [1, 2, 3, 4] := by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        omega
      exact box2 a (by omega) b (by omega) ha hb c hmem h
    · have hd : 11^6 ∣ 11^(c+1) := pow_dvd_pow 11 (by omega)
      exact box1 a (by omega) b (by omega) ha hb (modl _ _ _ _ _ _ (11^6) hZ1 hd h)
  -- `a = c = 1`: every `b`
  by_cases hac : a = 1 ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hac
    have hd : 625 ∣ 5^(b+1) := by
      have : 5^4 ∣ 5^(b+1) := pow_dvd_pow 5 (by omega)
      exact this
    have h2 : 165*(((3^(1+1)*(2*1+1)+1)*(11^(1+1)*(10*1+9)+1))*(5^(b+1)*(4*b+3)+1)
        + 80*(((3^(1+1)-1)*(11^(1+1)-1))*(5^(b+1)-1)))
        = 12800*((3^(1+1)*11^(1+1))*5^(b+1)*((1+1)*(b+1)*(1+1))) :=
      Eq.trans (by ring) (h.trans (by ring))
    have key := modl _ _ _ _ _ _ 625 hY1 hd h2
    norm_num at key
  -- the general case: all exponents are at most 64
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
  have hZ9 : (9:ℤ) ≤ 11^(c+1) := by
    have : 9 ≤ 11^(c+1) :=
      calc 9 ≤ 11^2 := by norm_num
        _ ≤ 11^(c+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hT : (3:ℤ)^(n+1) ≤ 3^(a+1) ∨ (3:ℤ)^(n+1) ≤ 5^(b+1) ∨ (3:ℤ)^(n+1) ≤ 11^(c+1) := by
    rcases hn with rfl | rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl (by exact_mod_cast Nat.pow_le_pow_left (show 3 ≤ 5 by norm_num) _))
    · exact Or.inr (Or.inr (by exact_mod_cast Nat.pow_le_pow_left (show 3 ≤ 11 by norm_num) _))
  have hu : (80:ℤ) ≤ (2*a+1)*(4*b+3) := by
    have : 80 ≤ (2*a+1)*(4*b+3) := by
      have h65 : 65 ≤ a ∨ 65 ≤ b := by omega
      rcases h65 with h65 | h65
      · calc 80 ≤ 131*7 := by norm_num
          _ ≤ (2*a+1)*(4*b+3) := Nat.mul_le_mul (by omega) (by omega)
      · calc 80 ≤ 3*263 := by norm_num
          _ ≤ (2*a+1)*(4*b+3) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  have hv : (80:ℤ) ≤ (2*a+1)*(10*c+9) := by
    have : 80 ≤ (2*a+1)*(10*c+9) := by
      have h2 : 2 ≤ a ∨ 2 ≤ c := by omega
      rcases h2 with h2 | h2
      · calc 80 ≤ 5*19 := by norm_num
          _ ≤ (2*a+1)*(10*c+9) := Nat.mul_le_mul (by omega) (by omega)
      · calc 80 ≤ 3*29 := by norm_num
          _ ≤ (2*a+1)*(10*c+9) := Nat.mul_le_mul (by omega) (by omega)
    exact_mod_cast this
  zify [hX1, hY1, hZ1] at h
  have key := core (3^(a+1)) (5^(b+1)) (11^(c+1)) a b c n (3^(n+1)) hX9 hY9 hZ9
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hT hu hv h
  by_cases hn66 : 66 ≤ n+1
  · have g := growth (n+1) hn66
    have g2 : (23525425000*(40*((n:ℤ)+1)^2)^4) < 3^(n+1) := by exact_mod_cast g
    linarith
  · exact hbox ⟨by omega, by omega⟩

end OMA.LeafEleven245212

theorem OMA.solution : OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1_H1_R1.H2
  intro cost fixed envelope poly cut length w budget threshold step two next small a b c ha hb hc _ h
  exact OMA.LeafEleven245212.leaf a b c ha hb hc h
