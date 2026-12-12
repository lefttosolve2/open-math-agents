import OMAReductions.R_oeis_a045575_R1
-- Credit: @billylubanski

/- Separate the fixed small bases from a narrow large-base overshoot. The
   power comparison estimates below come from the merged finite case H1. -/
namespace OMA.R_oeis_a045575_R1_H3_R1


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045575.R1.H1.lean#L4-L32 (via LTS Wiki)
theorem oma_step_bound (a b : ℕ)
    (hab : a ≤ b) (hb : 0 < b) :
    (b + 1) ^ a ≤ 3 * b ^ a := by
  have hbR : (0 : ℝ) < (b : ℝ) := by
    exact_mod_cast hb
  have hbase : (1 : ℝ) ≤ 1 + (b : ℝ)⁻¹ := by
    have h : (0 : ℝ) ≤ (b : ℝ)⁻¹ := by positivity
    linarith
  have hp :
      (1 + (b : ℝ)⁻¹) ^ a ≤
        (1 + (b : ℝ)⁻¹) ^ b :=
    pow_le_pow_right₀ hbase hab
  have he :
      (1 + (b : ℝ)⁻¹) ^ b ≤ Real.exp 1 :=
    Real.one_add_inv_pow_le_exp
  have hthree : Real.exp 1 < 3 := by
    exact Real.exp_one_lt_three
  have ht : (1 + (b : ℝ)⁻¹) ^ a ≤ 3 :=
    hp.trans (he.trans hthree.le)
  have hm := mul_le_mul_of_nonneg_right ht
    (show (0 : ℝ) ≤ (b : ℝ) ^ a by positivity)
  have hh :
      (1 + (b : ℝ)⁻¹) * (b : ℝ) =
        (b : ℝ) + 1 := by
    field_simp [ne_of_gt hbR]
  rw [← mul_pow, hh] at hm
  exact_mod_cast hm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045575.R1.H1.lean#L34-L71 (via LTS Wiki)
theorem oma_ratio_three_aux
    (a : ℕ) (ha : 3 ≤ a) (k : ℕ) :
    5 * (a + 1 + k) ^ a ≤
      4 * a ^ (a + 1 + k) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    by_cases h : a = 3
    · subst a
      decide
    · have ha4 : 4 ≤ a := by omega
      have hs :=
        oma_step_bound a a le_rfl (by omega)
      rw [pow_succ a a]
      calc
        5 * (a + 1) ^ a
            ≤ 5 * (3 * a ^ a) :=
          Nat.mul_le_mul_left 5 hs
        _ = (5 * 3) * a ^ a := by ring
        _ ≤ (4 * a) * a ^ a :=
          Nat.mul_le_mul_right (a ^ a) (by omega)
        _ = 4 * (a ^ a * a) := by ring
  | succ k ih =>
    change
      5 * (a + 1 + k + 1) ^ a ≤
        4 * a ^ (a + 1 + k + 1)
    have hs :=
      oma_step_bound a (a + 1 + k)
        (by omega) (by omega)
    rw [pow_succ a (a + 1 + k)]
    calc
      5 * (a + 1 + k + 1) ^ a
          ≤ 5 * (3 * (a + 1 + k) ^ a) :=
        Nat.mul_le_mul_left 5 hs
      _ = 3 * (5 * (a + 1 + k) ^ a) := by ring
      _ ≤ a * (4 * a ^ (a + 1 + k)) :=
        Nat.mul_le_mul ha ih
      _ = 4 * (a ^ (a + 1 + k) * a) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045575.R1.H1.lean#L73-L79 (via LTS Wiki)
theorem oma_ratio_three
    (a b : ℕ) (ha : 3 ≤ a) (hab : a < b) :
    5 * b ^ a ≤ 4 * a ^ b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = a + 1 + k :=
    ⟨b - (a + 1), by omega⟩
  subst b
  exact oma_ratio_three_aux a ha k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045575.R1.H1.lean#L81-L101 (via LTS Wiki)
theorem oma_ratio_two_aux (k : ℕ) :
    5 * (5 + k) ^ 2 ≤ 4 * 2 ^ (5 + k) := by
  induction k with
  | zero =>
    decide
  | succ k ih =>
    change
      5 * (5 + k + 1) ^ 2 ≤
        4 * 2 ^ (5 + k + 1)
    have hs :
        (5 + k + 1) ^ 2 ≤ 2 * (5 + k) ^ 2 := by
      nlinarith [Nat.zero_le k, Nat.zero_le (k ^ 2)]
    rw [pow_succ (2 : ℕ) (5 + k)]
    calc
      5 * (5 + k + 1) ^ 2
          ≤ 5 * (2 * (5 + k) ^ 2) :=
        Nat.mul_le_mul_left 5 hs
      _ = 2 * (5 * (5 + k) ^ 2) := by ring
      _ ≤ 2 * (4 * 2 ^ (5 + k)) :=
        Nat.mul_le_mul_left 2 ih
      _ = 4 * (2 ^ (5 + k) * 2) := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/oeis-a045575.R1.H1.lean#L103-L109 (via LTS Wiki)
theorem oma_ratio_two
    (b : ℕ) (hb : 5 ≤ b) :
    5 * b ^ 2 ≤ 4 * 2 ^ b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, b = 5 + k :=
    ⟨b - 5, by omega⟩
  subst b
  exact oma_ratio_two_aux k

lemma growth (k n : ℕ) (hk : k ≤ n) (hn : 0 < n) (h : n^k ≤ 10^n) :
    ∀ m ≥ n, m^k ≤ 10^m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hnm ih =>
    have step := oma_step_bound k m (by omega) (by omega)
    rw [pow_succ (10 : ℕ)]
    omega

lemma exponent_large {x y : ℕ} (hx : 1 < x) (hy : 1 < y)
    (h : 10^30 ≤ x^y - y^x) : 14 ≤ y ∧ x < y := by
  have sm (a b : ℕ) (ha : a ≤ 13) (hb : b ≤ 13) : a^b < 10^30 :=
    lt_of_le_of_lt ((Nat.pow_le_pow_left ha b).trans (Nat.pow_le_pow_right (by decide : 0 < 13) hb))
      (by decide)
  have hlt : x < y := by
    by_contra hxy
    by_cases eq : x = y
    · subst x
      omega
    by_cases two : y = 2
    · subst y
      by_cases five : 5 ≤ x
      · have := oma_ratio_two x five
        omega
      · exact (sm x 2 (by omega) (by decide)).not_ge (h.trans (Nat.sub_le _ _))
    · have := oma_ratio_three y x (by omega) (by omega)
      omega
  refine ⟨?_, hlt⟩
  by_contra hu
  exact (sm x y (by omega) (by omega)).not_ge (h.trans (Nat.sub_le _ _))

set_option maxHeartbeats 800000 in
lemma large_cost {d x y : ℕ} (hx : 11 ≤ x) (hy : 14 ≤ y) (hd : 30 < d)
    (hlo : 10^(d-1) ≤ x^y - y^x) : 2*d^10 ≤ y^x := by
  have comp := growth 10 10 (by decide) (by decide) le_rfl x (by omega)
  have exp : (d-1)*10 ≤ x*y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).mp
    rw [pow_mul, pow_mul]
    exact (Nat.pow_le_pow_left (hlo.trans (Nat.sub_le _ _)) 10).trans
      (by rw [← pow_mul, mul_comm y, pow_mul]; exact Nat.pow_le_pow_left comp y)
  have scale : 10*d ≤ (x+1)*y := by rw [Nat.add_mul, one_mul]; omega
  have step (k : ℕ) (hk : 11 ≤ k) : 2*(k+1)^10 ≤ 10^10*y^(k-10) := by
    induction k, hk using Nat.le_induction with
    | base =>
      change 2*12^10 ≤ 10^10*y^1
      rw [pow_one]
      omega
    | succ k h ih =>
      have up := oma_step_bound 10 (k+1) (by omega) (by omega)
      rw [show k+1-10 = (k-10)+1 by omega, pow_succ y, ← mul_assoc]
      exact le_trans (by clear exp scale hlo comp; omega : 2*(k+1+1)^10 ≤ (10^10*y^(k-10))*14)
        (Nat.mul_le_mul_left _ hy)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10^10)
  calc
    10^10 * (2*d^10) = 2*(10*d)^10 := by rw [mul_pow]; ring
    _ ≤ 2*((x+1)*y)^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale _)
    _ = 2*(x+1)^10*y^10 := by rw [mul_pow, mul_assoc]
    _ ≤ 10^10*y^(x-10)*y^10 := Nat.mul_le_mul_right _ (step x hx)
    _ = 10^10*y^x := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : 10 ≤ x)]

lemma small_cost {d x y : ℕ} (hd : 30 < d) (hx : 1 < x) (hx' : x < 10)
    (hy : 14 ≤ y) (hi : x^y - y^x < 10^d) : y^x ≤ d^10 := by
  have ratio : 5*y^x ≤ 4*x^y := by
    by_cases h : x = 2
    · subst x
      exact oma_ratio_two y (by omega)
    exact oma_ratio_three x y (by omega) (by omega)
  have top : x^y < 5*10^d := by omega
  by_cases low : x ≤ 5
  · have size : y ≤ 5*d := by
      by_contra! big
      have bad : 5*10^d ≤ x^y := calc
        _ ≤ 2^d * 10^d := Nat.mul_le_mul_right _
          (le_trans (by decide : 5 ≤ 2^31) (Nat.pow_le_pow_right (by decide) hd))
        _ = (2*10)^d := (mul_pow _ _ _).symm
        _ ≤ (x^5)^d := Nat.pow_le_pow_left
          (le_trans (by decide : 2*10 ≤ 2^5) (Nat.pow_le_pow_left hx _)) _
        _ ≤ x^y := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) big.le
      exact top.not_ge bad
    calc
      _ ≤ y^5 := Nat.pow_le_pow_right (by omega) low
      _ ≤ (d^2)^5 := Nat.pow_le_pow_left (by rw [sq]; exact size.trans (Nat.mul_le_mul_right _ (by omega))) _
      _ = d^10 := by rw [← pow_mul]
  have size : 5*y ≤ 7*d := by
    by_contra! big
    have high : (5*10^d)^5 ≤ (x^y)^5 := calc
      _ = 5^5 * (10^5)^d := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d]
      _ ≤ 2^d * (10^5)^d := Nat.mul_le_mul_right _
        (le_trans (by decide : 5^5 ≤ 2^31) (Nat.pow_le_pow_right (by decide) hd))
      _ = (2*10^5)^d := (mul_pow _ _ _).symm
      _ ≤ (x^7)^d := Nat.pow_le_pow_left
        (le_trans (by decide : 2*10^5 ≤ 6^7) (Nat.pow_le_pow_left (by omega) _)) _
      _ ≤ (x^y)^5 := by
        rw [← pow_mul, ← pow_mul, mul_comm y]
        exact Nat.pow_le_pow_right (by omega) big.le
    exact top.not_ge ((Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp high)
  apply le_trans (Nat.pow_le_pow_right (by omega : 0 < y) (by omega : x ≤ 9))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^9)
  calc
    5^9*y^9 = (5*y)^9 := (mul_pow _ _ _).symm
    _ ≤ (7*d)^9 := Nat.pow_le_pow_left size _
    _ = 7^9*d^9 := mul_pow _ _ _
    _ ≤ (5^9*d)*d^9 := Nat.mul_le_mul_right _ (by omega)
    _ = 5^9*d^10 := by rw [mul_assoc, ← pow_succ']

lemma gap_sq {a b k : ℕ} (hk : 2 ≤ k) (hlt : a^k < b^k) :
    b^k ≤ (b^k-a^k)^2 := by
  have ab := (Nat.pow_lt_pow_iff_left (by omega : k ≠ 0)).mp hlt
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have h : a^(n+1) + b^n ≤ b^(n+1) := calc
    _ ≤ a*b^n + b^n := by
      rw [pow_succ']
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ab.le _)) _
    _ = (a+1)*b^n := by rw [add_mul, one_mul]
    _ ≤ b^(n+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ ab
  calc
    _ ≤ b^(n*2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (b^n)^2 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

lemma common_gap {x y d : ℕ} (hd : 30 < d) (hx : 1 < x) (hsmall : x < 10)
    (hg : ¬ Nat.Coprime y d) : x^y + d^10 ≤ 10^d ∨ 10^d + d^10 ≤ x^y := by
  have neq : x^y ≠ 10^d := by
    intro eq
    have div : 10 ∣ x^y := by rw [eq]; exact dvd_pow_self _ (by omega)
    have a := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) div)
    have b := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) div)
    omega
  have hk : 2 ≤ Nat.gcd y d := by
    have hp := Nat.gcd_pos_of_pos_right y (by omega : 0 < d)
    unfold Nat.Coprime at hg
    omega
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left y d
  obtain ⟨n, hn⟩ := Nat.gcd_dvd_right y d
  have f : (x^m)^(Nat.gcd y d) = x^y := by rw [← pow_mul, mul_comm, ← hm]
  have g : ((10:ℕ)^n)^(Nat.gcd y d) = 10^d := by rw [← pow_mul, mul_comm, ← hn]
  have big : (d^10)^2 ≤ 10^d := by
    rw [← pow_mul]
    exact growth 20 31 (by decide) (by decide) (by decide) d hd
  rcases lt_or_gt_of_ne neq with h | h
  · have z := gap_sq hk (show (x^m)^(Nat.gcd y d) < (10^n)^(Nat.gcd y d) by rwa [f,g])
    rw [f,g] at z
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (big.trans z)
    exact Or.inl (by omega)
  · have z := gap_sq hk (show (10^n)^(Nat.gcd y d) < (x^m)^(Nat.gcd y d) by rwa [f,g])
    rw [f,g] at z
    have := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ((big.trans h.le).trans z)
    exact Or.inr (by omega)

/-- A fixed-base separation problem with coprime exponents. -/
def H1 : Prop := ∀ d x y : ℕ, 30 < d → 2 ≤ x → x ≤ 9 → Nat.Coprime y d →
    x^y + d^10 ≤ 10^d ∨ 10^d + d^10 ≤ x^y

/-- Exclude the upper half of the crossing interval for the ten medium bases. -/
def H2 : Prop := ∀ d x y : ℕ, 30 < d → 11 ≤ x → x ≤ 20 → x < y →
    2*10^d + y^x < 2*x^y → 10^d + y^x ≤ x^y

/-- For larger bases, separate crossings in the upper half from the far
    endpoint by a polynomial in y, independently of the digit count. -/
def H3 : Prop := ∀ d x y : ℕ, 30 < d → 21 ≤ x → x < y →
    2*10^d + y^x < 2*x^y → x^y < 10^d + y^x → x^y + y^20 ≤ 10^d + y^x

theorem main : H1 → H2 → H3 → OMA.R_oeis_a045575_R1.H3 := by
  intro small mid big d x y hd hne hx hy _ lo hi
  have h30 : 10^30 ≤ x^y - y^x :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 30 ≤ d-1)).trans lo
  obtain ⟨hy14, hxy⟩ := exponent_large hx hy h30
  by_cases h : x < 10
  · have gap : x^y + d^10 ≤ 10^d ∨ 10^d + d^10 ≤ x^y := by
      by_cases co : Nat.Coprime y d
      · exact small d x y hd hx (by omega) co
      · exact common_gap hd hx h co
    have cost := small_cost hd hx h hy14 hi
    omega
  have hx11 : 11 ≤ x := by omega
  have cost := large_cost hx11 hy14 hd lo
  by_cases upper : 2*10^d + y^x < 2*x^y
  · by_cases hm : x ≤ 20
    · have := mid d x y hd hx11 hm hxy upper
      omega
    have gap := big d x y hd (by omega) hxy upper (by omega)
    have dy : d ≤ y^2 := by
      have hpow : 10^(d-1) < 10^(y^2) := calc
        _ < x^y := by
          have hp : 0 < y^x := pow_pos (by omega) _
          omega
        _ ≤ (10^y)^y := Nat.pow_le_pow_left
          (hxy.le.trans ((Nat.lt_two_pow_self (n := y)).le.trans (Nat.pow_le_pow_left (by decide) _))) _
        _ = 10^(y^2) := by rw [← pow_mul, sq]
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hpow
      omega
    have dd : d^10 ≤ y^20 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left dy 10
    omega
  · omega

end OMA.R_oeis_a045575_R1_H3_R1
