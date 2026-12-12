import OMAReductions.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-! The four-prime powerful core `p ^ (2 * a) * r ^ (2 * b) * q ^ n * s ^ e` with every prime at
least `7`. Write `ρ(x, k) = σ (x ^ k) / (x ^ k + 1)`. It increases with `k` and stays below
`x / (x - 1)`, and the equation says that the four ratios multiply to `10 / 7`. Only sizes are
used: the exponents at `p` and `r` are even and at least two, `n ≥ 15`, and the exponent at `s`
is at least `5`. The divisibility by `7` in the statement is not needed.

* Upper bounds `x / (x - 1)` pin down the primes: the smallest is `7`, the next is `11`, and the
  other two are `13` and a prime up to `37`, or `17` and `19`. The case tree walks through the
  primes `7, 11, 13, ...` in order and asks which of `p, r, q, s` equals the current one.
* Once all four primes are known, the lower bound with the least exponents is often already
  above `10 / 7`. Otherwise one exponent is split into its least value and a tail; the least
  value is used exactly, and the tail is squeezed between `ρ(x, k)` and `x / (x - 1)`.

Every leaf is an inequality between explicit numbers. -/

namespace OMA
open scoped ArithmeticFunction.sigma

/-- Closed form of the divisor sum of a prime power. -/
private theorem d63880_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p * p ^ a := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel]
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

/-- The ratio `ρ(p, a)` is at least `ρ(p, k)` when `k ≤ a`; here `T` stands for `σ (p ^ k)`. -/
private theorem d63880_lower {p : ℕ} (hp : p.Prime) {k a T : ℕ} (hk : k ≤ a)
    (hT : (p - 1) * T + 1 = p * p ^ k) : T * (p ^ a + 1) ≤ σ 1 (p ^ a) * (p ^ k + 1) := by
  have hS := d63880_geo hp a
  have htx : p ^ k ≤ p ^ a := Nat.pow_le_pow_right hp.pos hk
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at hS hT
  have hm : 0 < m := by
    have := hp.two_le
    omega
  generalize σ 1 ((m + 1) ^ a) = S at hS ⊢
  generalize (m + 1) ^ a = x at hS htx ⊢
  generalize (m + 1) ^ k = t at hT htx ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hm
  have e1 : m * (T * (x + 1)) + (x + 1) = (m + 1) * t * (x + 1) := by
    rw [← hT]
    ring
  have e2 : m * (S * (t + 1)) + (t + 1) = (m + 1) * x * (t + 1) := by
    rw [← hS]
    ring
  nlinarith [Nat.mul_le_mul_left m htx]

/-- The exact value of the ratio, as an upper bound. -/
private theorem d63880_exu {p : ℕ} (hp : p.Prime) (k : ℕ) {T : ℕ}
    (hT : (p - 1) * T + 1 = p * p ^ k) : (p ^ k + 1) * σ 1 (p ^ k) ≤ T * (p ^ k + 1) := by
  have h := d63880_geo hp k
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have hST : σ 1 (p ^ k) = T :=
    Nat.eq_of_mul_eq_mul_left hp1 (Nat.add_right_cancel (h.trans hT.symm))
  exact le_of_eq (by rw [hST, Nat.mul_comm])

/-- The ratio `ρ(p, a)` is below `(c + 1) / c` as soon as `c + 1 ≤ p`. -/
private theorem d63880_upc {p : ℕ} (hp : p.Prime) (a : ℕ) {c : ℕ} (hc : c + 1 ≤ p) :
    c * σ 1 (p ^ a) < (c + 1) * (p ^ a + 1) := by
  have h := d63880_geo hp a
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.pos).symm⟩
  rw [Nat.add_sub_cancel] at h
  have hm : 0 < m := by
    have := hp.two_le
    omega
  have hcm : c ≤ m := by omega
  generalize σ 1 ((m + 1) ^ a) = S at h ⊢
  generalize (m + 1) ^ a = x at h ⊢
  refine Nat.lt_of_mul_lt_mul_left (a := m) ?_
  have e1 : m * (c * S) + c = c * ((m + 1) * x) := by
    rw [← h]
    ring
  nlinarith [Nat.mul_le_mul_right x hcm]

/-- Four lower bounds on the ratios multiply to at most `10 / 7`. -/
private theorem d63880_lo {A B C D X Y Z W T U V S t u v w : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : T * (X + 1) ≤ A * t) (h2 : U * (Y + 1) ≤ B * u) (h3 : V * (Z + 1) ≤ C * v)
    (h4 : S * (W + 1) ≤ D * w) : 7 * (T * U * V * S) ≤ 10 * (t * u * v * w) := by
  have key : 7 * (T * U * V * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) ≤
      10 * (t * u * v * w) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 7 * (T * U * V * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = 7 * (T * (X + 1) * (U * (Y + 1)) * (V * (Z + 1)) * (S * (W + 1))) := by ring
      _ ≤ 7 * (A * t * (B * u) * (C * v) * (D * w)) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
      _ = 7 * (A * B * C * D) * (t * u * v * w) := by ring
      _ = 10 * (t * u * v * w) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by
        rw [h]
        ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _))

/-- Four upper bounds on the ratios multiply to at least `10 / 7`. -/
private theorem d63880_up {A B C D X Y Z W m n k l P Q R S : ℕ}
    (h : 7 * (A * B * C * D) = 10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)))
    (h1 : m * A ≤ P * (X + 1)) (h2 : n * B ≤ Q * (Y + 1)) (h3 : k * C ≤ R * (Z + 1))
    (h4 : l * D ≤ S * (W + 1)) : 10 * (m * n * k * l) ≤ 7 * (P * Q * R * S) := by
  have key : 10 * (m * n * k * l) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) ≤
      7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) :=
    calc 10 * (m * n * k * l) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))
        = m * n * k * l * (10 * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1))) := by ring
      _ = 7 * (m * A * (n * B) * (k * C) * (l * D)) := by
        rw [← h]
        ring
      _ ≤ 7 * (P * (X + 1) * (Q * (Y + 1)) * (R * (Z + 1)) * (S * (W + 1))) :=
        Nat.mul_le_mul_left _
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
      _ = 7 * (P * Q * R * S) * ((X + 1) * (Y + 1) * (Z + 1) * (W + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right key
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
      (Nat.succ_pos _))

private theorem d63880_s7 {x : ℕ} (hx : x.Prime) (h : 7 ≤ x) : x = 7 ∨ 11 ≤ x := by
  by_cases h' : 11 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 10 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s11 {x : ℕ} (hx : x.Prime) (h : 11 ≤ x) : x = 11 ∨ 13 ≤ x := by
  by_cases h' : 13 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 12 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s13 {x : ℕ} (hx : x.Prime) (h : 13 ≤ x) : x = 13 ∨ 17 ≤ x := by
  by_cases h' : 17 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 16 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s17 {x : ℕ} (hx : x.Prime) (h : 17 ≤ x) : x = 17 ∨ 19 ≤ x := by
  by_cases h' : 19 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 18 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s19 {x : ℕ} (hx : x.Prime) (h : 19 ≤ x) : x = 19 ∨ 23 ≤ x := by
  by_cases h' : 23 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 22 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s23 {x : ℕ} (hx : x.Prime) (h : 23 ≤ x) : x = 23 ∨ 29 ≤ x := by
  by_cases h' : 29 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 28 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s29 {x : ℕ} (hx : x.Prime) (h : 29 ≤ x) : x = 29 ∨ 31 ≤ x := by
  by_cases h' : 31 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 30 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s31 {x : ℕ} (hx : x.Prime) (h : 31 ≤ x) : x = 31 ∨ 37 ≤ x := by
  by_cases h' : 37 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 36 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

private theorem d63880_s37 {x : ℕ} (hx : x.Prime) (h : 37 ≤ x) : x = 37 ∨ 41 ≤ x := by
  by_cases h' : 41 ≤ x
  · exact Or.inr h'
  · have hx' : x ≤ 40 := by omega
    interval_cases x <;> first | exact Or.inl rfl | exact absurd hx (by norm_num)

/-- The four-prime core with the exponents written as `ea`, `eb` (even, at least two), `n ≥ 15`
and `e ≥ 5`; only `ea` and `eb` are ever split. In the case tree `U*` is the current upper bound
and `L*` the current lower bound for the ratio at that prime. -/
private theorem d63880_core {p r q s ea eb n e : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (hs : s.Prime) (h7p : 7 ≤ p) (hpr : p < r) (h7q : 7 ≤ q) (h7s : 7 ≤ s) (hqp : q ≠ p)
    (hqr : q ≠ r) (hsp : s ≠ p) (hsr : s ≠ r) (hsq : s ≠ q) (k2ea : 2 ≤ ea) (hea : ea % 2 = 0)
    (k2eb : 2 ≤ eb) (heb : eb % 2 = 0) (k15n : 15 ≤ n) (k5e : 5 ≤ e)
    (h : 7 * (σ 1 (p ^ ea) * σ 1 (r ^ eb) * σ 1 (q ^ n) * σ 1 (s ^ e)) =
      10 * ((p ^ ea + 1) * (r ^ eb + 1) * (q ^ n + 1) * (s ^ e + 1))) : False := by
  have h7r : 7 ≤ r := by omega
  rcases d63880_s7 hp h7p with rfl | h11p
  · have Up := (d63880_upc hp ea (c := 6) (by norm_num)).le
    have Lp := d63880_lower hp k2ea (T := 57) (by norm_num)
    have h11r : 11 ≤ r := (d63880_s7 hr h7r).resolve_left (by omega)
    have h11q : 11 ≤ q := (d63880_s7 hq h7q).resolve_left (by omega)
    have h11s : 11 ≤ s := (d63880_s7 hs h7s).resolve_left (by omega)
    rcases d63880_s11 hr h11r with rfl | h13r
    · have Ur := (d63880_upc hr eb (c := 10) (by norm_num)).le
      have Lr := d63880_lower hr k2eb (T := 133) (by norm_num)
      have h13q : 13 ≤ q := (d63880_s11 hq h11q).resolve_left (by omega)
      have h13s : 13 ≤ s := (d63880_s11 hs h11s).resolve_left (by omega)
      rcases d63880_s13 hq h13q with rfl | h17q
      · have Uq := (d63880_upc hq n (c := 12) (by norm_num)).le
        have Lq := d63880_lower hq k15n (T := 55451384098598320) (by norm_num)
        have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
        rcases d63880_s17 hs h17s with rfl | h19s
        · have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
          have h2 := d63880_lo h Lp Lr Lq Ls
          omega
        · rcases d63880_s19 hs h19s with rfl | h23s
          · have Us := (d63880_upc hs e (c := 18) (by norm_num)).le
            have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
            rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
            · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
              rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
              · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                have h1 := d63880_up h Up Ur Uq Us
                omega
              · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
            · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
          · rcases d63880_s23 hs h23s with rfl | h29s
            · have Us := (d63880_upc hs e (c := 22) (by norm_num)).le
              have Ls := d63880_lower hs k5e (T := 6728904) (by norm_num)
              rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
              · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                have h1 := d63880_up h Up Ur Uq Us
                omega
              · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
            · rcases d63880_s29 hs h29s with rfl | h31s
              · have Us := (d63880_upc hs e (c := 28) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 21243690) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                  · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
              · rcases d63880_s31 hs h31s with rfl | h37s
                · have Us := (d63880_upc hs e (c := 30) (by norm_num)).le
                  have Ls := d63880_lower hs k5e (T := 29583456) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                    · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                · rcases d63880_s37 hs h37s with rfl | h41s
                  · have Us := (d63880_upc hs e (c := 36) (by norm_num)).le
                    have Ls := d63880_lower hs k5e (T := 71270178) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                      · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                        rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                        · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                  · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 40) h41s).le
                    omega
      · rcases d63880_s13 hs h13s with rfl | h17s
        · have Us := (d63880_upc hs e (c := 12) (by norm_num)).le
          have Ls := d63880_lower hs k5e (T := 402234) (by norm_num)
          rcases d63880_s17 hq h17q with rfl | h19q
          · have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
            have h2 := d63880_lo h Lp Lr Lq Ls
            omega
          · rcases d63880_s19 hq h19q with rfl | h23q
            · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
              have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
              rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
              · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
            · rcases d63880_s23 hq h23q with rfl | h29q
              · have Uq := (d63880_upc hq n (c := 22) (by norm_num)).le
                have Lq := d63880_lower hq k15n (T := 278755018894590847680) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · rcases d63880_s29 hq h29q with rfl | h31q
                · have Uq := (d63880_upc hq n (c := 28) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 8937374060012405313840) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                    · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                · rcases d63880_s31 hq h31q with rfl | h37q
                  · have Uq := (d63880_upc hq n (c := 30) (by norm_num)).le
                    have Lq := d63880_lower hq k15n (T := 24247437391572842127616) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                      · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                  · rcases d63880_s37 hq h37q with rfl | h41q
                    · have Uq := (d63880_upc hq n (c := 36) (by norm_num)).le
                      have Lq := d63880_lower hq k15n (T := 342708664283810176729840) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                        · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                          rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                          · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                            have h2 := d63880_lo h Lp Lr Lq Ls
                            omega
                    · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 40) h41q).le Us
                      omega
        · rcases d63880_s17 hq h17q with rfl | h19q
          · have Uq := (d63880_upc hq n (c := 16) (by norm_num)).le
            have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
            have h19s : 19 ≤ s := (d63880_s17 hs h17s).resolve_left (by omega)
            rcases d63880_s19 hs h19s with rfl | h23s
            · have Us := (d63880_upc hs e (c := 18) (by norm_num)).le
              have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
              rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
              · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                have h1 := d63880_up h Up Ur Uq Us
                omega
              · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
            · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
              omega
          · rcases d63880_s17 hs h17s with rfl | h19s
            · have Us := (d63880_upc hs e (c := 16) (by norm_num)).le
              have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
              rcases d63880_s19 hq h19q with rfl | h23q
              · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
                have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                  · have Ur := d63880_exu hr 2 (T := 133) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lr := d63880_lower hr k4eb (T := 16105) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
              · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le Us
                omega
            · rcases d63880_s19 hq h19q with rfl | h23q
              · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
                have h23s : 23 ≤ s := (d63880_s19 hs h19s).resolve_left (by omega)
                have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
                omega
              · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le
                  (d63880_upc hs e (c := 18) h19s).le
                omega
    · rcases d63880_s11 hq h11q with rfl | h13q
      · have Uq := (d63880_upc hq n (c := 10) (by norm_num)).le
        have Lq := d63880_lower hq k15n (T := 4594972986357216) (by norm_num)
        have h13s : 13 ≤ s := (d63880_s11 hs h11s).resolve_left (by omega)
        rcases d63880_s13 hr h13r with rfl | h17r
        · have Ur := (d63880_upc hr eb (c := 12) (by norm_num)).le
          have Lr := d63880_lower hr k2eb (T := 183) (by norm_num)
          have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
          rcases d63880_s17 hs h17s with rfl | h19s
          · have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
            have h2 := d63880_lo h Lp Lr Lq Ls
            omega
          · rcases d63880_s19 hs h19s with rfl | h23s
            · have Us := (d63880_upc hs e (c := 18) (by norm_num)).le
              have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
              rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
              · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
            · rcases d63880_s23 hs h23s with rfl | h29s
              · have Us := (d63880_upc hs e (c := 22) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 6728904) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · rcases d63880_s29 hs h29s with rfl | h31s
                · have Us := (d63880_upc hs e (c := 28) (by norm_num)).le
                  have Ls := d63880_lower hs k5e (T := 21243690) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · rcases d63880_s31 hs h31s with rfl | h37s
                  · have Us := (d63880_upc hs e (c := 30) (by norm_num)).le
                    have Ls := d63880_lower hs k5e (T := 29583456) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                      · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                  · rcases d63880_s37 hs h37s with rfl | h41s
                    · have Us := (d63880_upc hs e (c := 36) (by norm_num)).le
                      have Ls := d63880_lower hs k5e (T := 71270178) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                        · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                          rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                          · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                            have h2 := d63880_lo h Lp Lr Lq Ls
                            omega
                    · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 40) h41s).le
                      omega
        · rcases d63880_s13 hs h13s with rfl | h17s
          · have Us := (d63880_upc hs e (c := 12) (by norm_num)).le
            have Ls := d63880_lower hs k5e (T := 402234) (by norm_num)
            rcases d63880_s17 hr h17r with rfl | h19r
            · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s19 hr h19r with rfl | h23r
              · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s23 hr h23r with rfl | h29r
                · have Ur := (d63880_upc hr eb (c := 22) (by norm_num)).le
                  have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · rcases d63880_s29 hr h29r with rfl | h31r
                  · have Ur := (d63880_upc hr eb (c := 28) (by norm_num)).le
                    have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · rcases d63880_s31 hr h31r with rfl | h37r
                    · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                      have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                    · rcases d63880_s37 hr h37r with rfl | h41r
                      · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                          · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                            rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                            · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                              have h1 := d63880_up h Up Ur Uq Us
                              omega
                            · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                              have h2 := d63880_lo h Lp Lr Lq Ls
                              omega
                      · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                        omega
          · rcases d63880_s17 hr h17r with rfl | h19r
            · have Ur := (d63880_upc hr eb (c := 16) (by norm_num)).le
              have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
              have h19s : 19 ≤ s := (d63880_s17 hs h17s).resolve_left (by omega)
              rcases d63880_s19 hs h19s with rfl | h23s
              · have Us := (d63880_upc hs e (c := 18) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
                omega
            · rcases d63880_s17 hs h17s with rfl | h19s
              · have Us := (d63880_upc hs e (c := 16) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
                rcases d63880_s19 hr h19r with rfl | h23r
                · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                  have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                  omega
              · rcases d63880_s19 hr h19r with rfl | h23r
                · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                  have h23s : 23 ≤ s := (d63880_s19 hs h19s).resolve_left (by omega)
                  have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
                  omega
                · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq
                    (d63880_upc hs e (c := 18) h19s).le
                  omega
      · rcases d63880_s11 hs h11s with rfl | h13s
        · have Us := (d63880_upc hs e (c := 10) (by norm_num)).le
          have Ls := d63880_lower hs k5e (T := 177156) (by norm_num)
          rcases d63880_s13 hr h13r with rfl | h17r
          · have Ur := (d63880_upc hr eb (c := 12) (by norm_num)).le
            have Lr := d63880_lower hr k2eb (T := 183) (by norm_num)
            have h17q : 17 ≤ q := (d63880_s13 hq h13q).resolve_left (by omega)
            rcases d63880_s17 hq h17q with rfl | h19q
            · have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s19 hq h19q with rfl | h23q
              · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
                have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                  rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                  · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · rcases d63880_s23 hq h23q with rfl | h29q
                · have Uq := (d63880_upc hq n (c := 22) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 278755018894590847680) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · rcases d63880_s29 hq h29q with rfl | h31q
                  · have Uq := (d63880_upc hq n (c := 28) (by norm_num)).le
                    have Lq := d63880_lower hq k15n (T := 8937374060012405313840) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · rcases d63880_s31 hq h31q with rfl | h37q
                    · have Uq := (d63880_upc hq n (c := 30) (by norm_num)).le
                      have Lq := d63880_lower hq k15n (T := 24247437391572842127616) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                        rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                        · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                    · rcases d63880_s37 hq h37q with rfl | h41q
                      · have Uq := (d63880_upc hq n (c := 36) (by norm_num)).le
                        have Lq := d63880_lower hq k15n (T := 342708664283810176729840)
                          (by norm_num)
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                          · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                            rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                            · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                              have h1 := d63880_up h Up Ur Uq Us
                              omega
                            · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                              have h2 := d63880_lo h Lp Lr Lq Ls
                              omega
                      · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 40) h41q).le Us
                        omega
          · rcases d63880_s13 hq h13q with rfl | h17q
            · have Uq := (d63880_upc hq n (c := 12) (by norm_num)).le
              have Lq := d63880_lower hq k15n (T := 55451384098598320) (by norm_num)
              rcases d63880_s17 hr h17r with rfl | h19r
              · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s19 hr h19r with rfl | h23r
                · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s23 hr h23r with rfl | h29r
                  · have Ur := (d63880_upc hr eb (c := 22) (by norm_num)).le
                    have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · rcases d63880_s29 hr h29r with rfl | h31r
                    · have Ur := (d63880_upc hr eb (c := 28) (by norm_num)).le
                      have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                    · rcases d63880_s31 hr h31r with rfl | h37r
                      · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                        have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                      · rcases d63880_s37 hr h37r with rfl | h41r
                        · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                          rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                          · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                            · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                              have h1 := d63880_up h Up Ur Uq Us
                              omega
                            · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                              rcases (show ea = 4 ∨ 6 ≤ ea by omega) with rfl | k6ea
                              · have Up := d63880_exu hp 4 (T := 2801) (by norm_num)
                                have h1 := d63880_up h Up Ur Uq Us
                                omega
                              · have Lp := d63880_lower hp k6ea (T := 137257) (by norm_num)
                                have h2 := d63880_lo h Lp Lr Lq Ls
                                omega
                        · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                          omega
            · rcases d63880_s17 hr h17r with rfl | h19r
              · have Ur := (d63880_upc hr eb (c := 16) (by norm_num)).le
                have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
                have h19q : 19 ≤ q := (d63880_s17 hq h17q).resolve_left (by omega)
                rcases d63880_s19 hq h19q with rfl | h23q
                · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le Us
                  omega
              · rcases d63880_s17 hq h17q with rfl | h19q
                · have Uq := (d63880_upc hq n (c := 16) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
                  rcases d63880_s19 hr h19r with rfl | h23r
                  · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                    have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 57) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 2801) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                    omega
                · rcases d63880_s19 hr h19r with rfl | h23r
                  · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                    have h23q : 23 ≤ q := (d63880_s19 hq h19q).resolve_left (by omega)
                    have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le Us
                    omega
                  · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le
                      (d63880_upc hq n (c := 18) h19q).le Us
                    omega
        · rcases d63880_s13 hr h13r with rfl | h17r
          · have Ur := (d63880_upc hr eb (c := 12) (by norm_num)).le
            have h17q : 17 ≤ q := (d63880_s13 hq h13q).resolve_left (by omega)
            have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
            have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 16) h17q).le
              (d63880_upc hs e (c := 16) h17s).le
            omega
          · rcases d63880_s13 hq h13q with rfl | h17q
            · have Uq := (d63880_upc hq n (c := 12) (by norm_num)).le
              have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
              have h1 := d63880_up h Up (d63880_upc hr eb (c := 16) h17r).le Uq
                (d63880_upc hs e (c := 16) h17s).le
              omega
            · have h1 := d63880_up h Up (d63880_upc hr eb (c := 16) h17r).le
                (d63880_upc hq n (c := 16) h17q).le (d63880_upc hs e (c := 12) h13s).le
              omega
  · have h11r : 11 ≤ r := (d63880_s7 hr h7r).resolve_left (by omega)
    rcases d63880_s7 hq h7q with rfl | h11q
    · have Uq := (d63880_upc hq n (c := 6) (by norm_num)).le
      have Lq := d63880_lower hq k15n (T := 5538821761600) (by norm_num)
      have h11s : 11 ≤ s := (d63880_s7 hs h7s).resolve_left (by omega)
      rcases d63880_s11 hp h11p with rfl | h13p
      · have Up := (d63880_upc hp ea (c := 10) (by norm_num)).le
        have Lp := d63880_lower hp k2ea (T := 133) (by norm_num)
        have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
        have h13s : 13 ≤ s := (d63880_s11 hs h11s).resolve_left (by omega)
        rcases d63880_s13 hr h13r with rfl | h17r
        · have Ur := (d63880_upc hr eb (c := 12) (by norm_num)).le
          have Lr := d63880_lower hr k2eb (T := 183) (by norm_num)
          have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
          rcases d63880_s17 hs h17s with rfl | h19s
          · have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
            have h2 := d63880_lo h Lp Lr Lq Ls
            omega
          · rcases d63880_s19 hs h19s with rfl | h23s
            · have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s23 hs h23s with rfl | h29s
              · have Ls := d63880_lower hs k5e (T := 6728904) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s29 hs h29s with rfl | h31s
                · have Us := (d63880_upc hs e (c := 28) (by norm_num)).le
                  have Ls := d63880_lower hs k5e (T := 21243690) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · rcases d63880_s31 hs h31s with rfl | h37s
                  · have Us := (d63880_upc hs e (c := 30) (by norm_num)).le
                    have Ls := d63880_lower hs k5e (T := 29583456) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                      rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                      · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                  · rcases d63880_s37 hs h37s with rfl | h41s
                    · have Us := (d63880_upc hs e (c := 36) (by norm_num)).le
                      have Ls := d63880_lower hs k5e (T := 71270178) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                        rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                        · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                    · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 40) h41s).le
                      omega
        · rcases d63880_s13 hs h13s with rfl | h17s
          · have Us := (d63880_upc hs e (c := 12) (by norm_num)).le
            have Ls := d63880_lower hs k5e (T := 402234) (by norm_num)
            rcases d63880_s17 hr h17r with rfl | h19r
            · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s19 hr h19r with rfl | h23r
              · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s23 hr h23r with rfl | h29r
                · have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s29 hr h29r with rfl | h31r
                  · have Ur := (d63880_upc hr eb (c := 28) (by norm_num)).le
                    have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · rcases d63880_s31 hr h31r with rfl | h37r
                    · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                      have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                    · rcases d63880_s37 hr h37r with rfl | h41r
                      · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                          rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                          · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                            have h2 := d63880_lo h Lp Lr Lq Ls
                            omega
                      · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                        omega
          · rcases d63880_s17 hr h17r with rfl | h19r
            · have Ur := (d63880_upc hr eb (c := 16) (by norm_num)).le
              have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
              have h19s : 19 ≤ s := (d63880_s17 hs h17s).resolve_left (by omega)
              rcases d63880_s19 hs h19s with rfl | h23s
              · have Us := (d63880_upc hs e (c := 18) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 2613660) (by norm_num)
                rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                  have h1 := d63880_up h Up Ur Uq Us
                  omega
                · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
              · have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
                omega
            · rcases d63880_s17 hs h17s with rfl | h19s
              · have Us := (d63880_upc hs e (c := 16) (by norm_num)).le
                have Ls := d63880_lower hs k5e (T := 1508598) (by norm_num)
                rcases d63880_s19 hr h19r with rfl | h23r
                · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                  have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                  omega
              · rcases d63880_s19 hr h19r with rfl | h23r
                · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                  have h23s : 23 ≤ s := (d63880_s19 hs h19s).resolve_left (by omega)
                  have h1 := d63880_up h Up Ur Uq (d63880_upc hs e (c := 22) h23s).le
                  omega
                · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq
                    (d63880_upc hs e (c := 18) h19s).le
                  omega
      · have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
        rcases d63880_s11 hs h11s with rfl | h13s
        · have Us := (d63880_upc hs e (c := 10) (by norm_num)).le
          have Ls := d63880_lower hs k5e (T := 177156) (by norm_num)
          rcases d63880_s13 hp h13p with rfl | h17p
          · have Up := (d63880_upc hp ea (c := 12) (by norm_num)).le
            have Lp := d63880_lower hp k2ea (T := 183) (by norm_num)
            have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
            rcases d63880_s17 hr h17r with rfl | h19r
            · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s19 hr h19r with rfl | h23r
              · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s23 hr h23r with rfl | h29r
                · have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s29 hr h29r with rfl | h31r
                  · have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                  · rcases d63880_s31 hr h31r with rfl | h37r
                    · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                      have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 183) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 30941) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                    · rcases d63880_s37 hr h37r with rfl | h41r
                      · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 30941) (by norm_num)
                          rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                          · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                            have h2 := d63880_lo h Lp Lr Lq Ls
                            omega
                      · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                        omega
          · have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
            rcases d63880_s17 hp h17p with rfl | h19p
            · have Up := (d63880_upc hp ea (c := 16) (by norm_num)).le
              have Lp := d63880_lower hp k2ea (T := 307) (by norm_num)
              have h19r : 19 ≤ r := (d63880_s17 hr h17r).resolve_left (by omega)
              rcases d63880_s19 hr h19r with rfl | h23r
              · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                omega
            · have h19r : 19 ≤ r := (d63880_s17 hr h17r).resolve_left (by omega)
              rcases d63880_s19 hp h19p with rfl | h23p
              · have Up := (d63880_upc hp ea (c := 18) (by norm_num)).le
                have h23r : 23 ≤ r := (d63880_s19 hr h19r).resolve_left (by omega)
                have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                omega
              · have h1 := d63880_up h (d63880_upc hp ea (c := 22) h23p).le
                  (d63880_upc hr eb (c := 18) h19r).le Uq Us
                omega
        · rcases d63880_s13 hp h13p with rfl | h17p
          · have Up := (d63880_upc hp ea (c := 12) (by norm_num)).le
            have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
            have h17s : 17 ≤ s := (d63880_s13 hs h13s).resolve_left (by omega)
            have h1 := d63880_up h Up (d63880_upc hr eb (c := 16) h17r).le Uq
              (d63880_upc hs e (c := 16) h17s).le
            omega
          · have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
            have h1 := d63880_up h (d63880_upc hp ea (c := 16) h17p).le
              (d63880_upc hr eb (c := 16) h17r).le Uq (d63880_upc hs e (c := 12) h13s).le
            omega
    · rcases d63880_s7 hs h7s with rfl | h11s
      · have Us := (d63880_upc hs e (c := 6) (by norm_num)).le
        have Ls := d63880_lower hs k5e (T := 19608) (by norm_num)
        rcases d63880_s11 hp h11p with rfl | h13p
        · have Up := (d63880_upc hp ea (c := 10) (by norm_num)).le
          have Lp := d63880_lower hp k2ea (T := 133) (by norm_num)
          have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
          have h13q : 13 ≤ q := (d63880_s11 hq h11q).resolve_left (by omega)
          rcases d63880_s13 hr h13r with rfl | h17r
          · have Ur := (d63880_upc hr eb (c := 12) (by norm_num)).le
            have Lr := d63880_lower hr k2eb (T := 183) (by norm_num)
            have h17q : 17 ≤ q := (d63880_s13 hq h13q).resolve_left (by omega)
            rcases d63880_s17 hq h17q with rfl | h19q
            · have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
              have h2 := d63880_lo h Lp Lr Lq Ls
              omega
            · rcases d63880_s19 hq h19q with rfl | h23q
              · have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s23 hq h23q with rfl | h29q
                · have Lq := d63880_lower hq k15n (T := 278755018894590847680) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s29 hq h29q with rfl | h31q
                  · have Uq := (d63880_upc hq n (c := 28) (by norm_num)).le
                    have Lq := d63880_lower hq k15n (T := 8937374060012405313840) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · rcases d63880_s31 hq h31q with rfl | h37q
                    · have Uq := (d63880_upc hq n (c := 30) (by norm_num)).le
                      have Lq := d63880_lower hq k15n (T := 24247437391572842127616) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                        rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                        · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                    · rcases d63880_s37 hq h37q with rfl | h41q
                      · have Uq := (d63880_upc hq n (c := 36) (by norm_num)).le
                        have Lq := d63880_lower hq k15n (T := 342708664283810176729840)
                          (by norm_num)
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                          rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                          · have Ur := d63880_exu hr 2 (T := 183) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lr := d63880_lower hr k4eb (T := 30941) (by norm_num)
                            have h2 := d63880_lo h Lp Lr Lq Ls
                            omega
                      · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 40) h41q).le Us
                        omega
          · rcases d63880_s13 hq h13q with rfl | h17q
            · have Uq := (d63880_upc hq n (c := 12) (by norm_num)).le
              have Lq := d63880_lower hq k15n (T := 55451384098598320) (by norm_num)
              rcases d63880_s17 hr h17r with rfl | h19r
              · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s19 hr h19r with rfl | h23r
                · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s23 hr h23r with rfl | h29r
                  · have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                  · rcases d63880_s29 hr h29r with rfl | h31r
                    · have Ur := (d63880_upc hr eb (c := 28) (by norm_num)).le
                      have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                      rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                      · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                        have h1 := d63880_up h Up Ur Uq Us
                        omega
                      · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                        have h2 := d63880_lo h Lp Lr Lq Ls
                        omega
                    · rcases d63880_s31 hr h31r with rfl | h37r
                      · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                        have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                      · rcases d63880_s37 hr h37r with rfl | h41r
                        · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                          rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                          · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                            rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                            · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                              have h1 := d63880_up h Up Ur Uq Us
                              omega
                            · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                              have h2 := d63880_lo h Lp Lr Lq Ls
                              omega
                        · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                          omega
            · rcases d63880_s17 hr h17r with rfl | h19r
              · have Ur := (d63880_upc hr eb (c := 16) (by norm_num)).le
                have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
                have h19q : 19 ≤ q := (d63880_s17 hq h17q).resolve_left (by omega)
                rcases d63880_s19 hq h19q with rfl | h23q
                · have Uq := (d63880_upc hq n (c := 18) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 16024522975978953760) (by norm_num)
                  rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                  · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                    have h1 := d63880_up h Up Ur Uq Us
                    omega
                  · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                · have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le Us
                  omega
              · rcases d63880_s17 hq h17q with rfl | h19q
                · have Uq := (d63880_upc hq n (c := 16) (by norm_num)).le
                  have Lq := d63880_lower hq k15n (T := 3041324492229179280) (by norm_num)
                  rcases d63880_s19 hr h19r with rfl | h23r
                  · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                    have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                    rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                    · have Up := d63880_exu hp 2 (T := 133) (by norm_num)
                      have h1 := d63880_up h Up Ur Uq Us
                      omega
                    · have Lp := d63880_lower hp k4ea (T := 16105) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                  · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                    omega
                · rcases d63880_s19 hr h19r with rfl | h23r
                  · have Ur := (d63880_upc hr eb (c := 18) (by norm_num)).le
                    have h23q : 23 ≤ q := (d63880_s19 hq h19q).resolve_left (by omega)
                    have h1 := d63880_up h Up Ur (d63880_upc hq n (c := 22) h23q).le Us
                    omega
                  · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le
                      (d63880_upc hq n (c := 18) h19q).le Us
                    omega
        · have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
          rcases d63880_s11 hq h11q with rfl | h13q
          · have Uq := (d63880_upc hq n (c := 10) (by norm_num)).le
            have Lq := d63880_lower hq k15n (T := 4594972986357216) (by norm_num)
            rcases d63880_s13 hp h13p with rfl | h17p
            · have Up := (d63880_upc hp ea (c := 12) (by norm_num)).le
              have Lp := d63880_lower hp k2ea (T := 183) (by norm_num)
              have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
              rcases d63880_s17 hr h17r with rfl | h19r
              · have Lr := d63880_lower hr k2eb (T := 307) (by norm_num)
                have h2 := d63880_lo h Lp Lr Lq Ls
                omega
              · rcases d63880_s19 hr h19r with rfl | h23r
                · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · rcases d63880_s23 hr h23r with rfl | h29r
                  · have Lr := d63880_lower hr k2eb (T := 553) (by norm_num)
                    have h2 := d63880_lo h Lp Lr Lq Ls
                    omega
                  · rcases d63880_s29 hr h29r with rfl | h31r
                    · have Lr := d63880_lower hr k2eb (T := 871) (by norm_num)
                      have h2 := d63880_lo h Lp Lr Lq Ls
                      omega
                    · rcases d63880_s31 hr h31r with rfl | h37r
                      · have Ur := (d63880_upc hr eb (c := 30) (by norm_num)).le
                        have Lr := d63880_lower hr k2eb (T := 993) (by norm_num)
                        rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                        · have Up := d63880_exu hp 2 (T := 183) (by norm_num)
                          have h1 := d63880_up h Up Ur Uq Us
                          omega
                        · have Lp := d63880_lower hp k4ea (T := 30941) (by norm_num)
                          have h2 := d63880_lo h Lp Lr Lq Ls
                          omega
                      · rcases d63880_s37 hr h37r with rfl | h41r
                        · have Ur := (d63880_upc hr eb (c := 36) (by norm_num)).le
                          rcases (show ea = 2 ∨ 4 ≤ ea by omega) with rfl | k4ea
                          · have Up := d63880_exu hp 2 (T := 183) (by norm_num)
                            have h1 := d63880_up h Up Ur Uq Us
                            omega
                          · have Lp := d63880_lower hp k4ea (T := 30941) (by norm_num)
                            rcases (show eb = 2 ∨ 4 ≤ eb by omega) with rfl | k4eb
                            · have Ur := d63880_exu hr 2 (T := 1407) (by norm_num)
                              have h1 := d63880_up h Up Ur Uq Us
                              omega
                            · have Lr := d63880_lower hr k4eb (T := 1926221) (by norm_num)
                              have h2 := d63880_lo h Lp Lr Lq Ls
                              omega
                        · have h1 := d63880_up h Up (d63880_upc hr eb (c := 40) h41r).le Uq Us
                          omega
            · have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
              rcases d63880_s17 hp h17p with rfl | h19p
              · have Up := (d63880_upc hp ea (c := 16) (by norm_num)).le
                have Lp := d63880_lower hp k2ea (T := 307) (by norm_num)
                have h19r : 19 ≤ r := (d63880_s17 hr h17r).resolve_left (by omega)
                rcases d63880_s19 hr h19r with rfl | h23r
                · have Lr := d63880_lower hr k2eb (T := 381) (by norm_num)
                  have h2 := d63880_lo h Lp Lr Lq Ls
                  omega
                · have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                  omega
              · have h19r : 19 ≤ r := (d63880_s17 hr h17r).resolve_left (by omega)
                rcases d63880_s19 hp h19p with rfl | h23p
                · have Up := (d63880_upc hp ea (c := 18) (by norm_num)).le
                  have h23r : 23 ≤ r := (d63880_s19 hr h19r).resolve_left (by omega)
                  have h1 := d63880_up h Up (d63880_upc hr eb (c := 22) h23r).le Uq Us
                  omega
                · have h1 := d63880_up h (d63880_upc hp ea (c := 22) h23p).le
                    (d63880_upc hr eb (c := 18) h19r).le Uq Us
                  omega
          · rcases d63880_s13 hp h13p with rfl | h17p
            · have Up := (d63880_upc hp ea (c := 12) (by norm_num)).le
              have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
              have h17q : 17 ≤ q := (d63880_s13 hq h13q).resolve_left (by omega)
              have h1 := d63880_up h Up (d63880_upc hr eb (c := 16) h17r).le
                (d63880_upc hq n (c := 16) h17q).le Us
              omega
            · have h17r : 17 ≤ r := (d63880_s13 hr h13r).resolve_left (by omega)
              have h1 := d63880_up h (d63880_upc hp ea (c := 16) h17p).le
                (d63880_upc hr eb (c := 16) h17r).le (d63880_upc hq n (c := 12) h13q).le Us
              omega
      · rcases d63880_s11 hp h11p with rfl | h13p
        · have Up := (d63880_upc hp ea (c := 10) (by norm_num)).le
          have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
          have h13q : 13 ≤ q := (d63880_s11 hq h11q).resolve_left (by omega)
          have h13s : 13 ≤ s := (d63880_s11 hs h11s).resolve_left (by omega)
          have h1 := d63880_up h Up (d63880_upc hr eb (c := 12) h13r).le
            (d63880_upc hq n (c := 12) h13q).le (d63880_upc hs e (c := 12) h13s).le
          omega
        · have h13r : 13 ≤ r := (d63880_s11 hr h11r).resolve_left (by omega)
          have h1 := d63880_up h (d63880_upc hp ea (c := 12) h13p).le
            (d63880_upc hr eb (c := 12) h13r).le (d63880_upc hq n (c := 10) h11q).le
            (d63880_upc hs e (c := 10) h11s).le
          omega

private theorem d63880_four_prime_core :
    R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro p r q s a b n e hp hr hq hs h7p hpr h7q h7s hqp hqr hsp hsr hsq ha hb hn he he1 _ h
  exact d63880_core hp hr hq hs h7p hpr h7q h7s hqp hqr hsp hsr hsq (ea := 2 * a) (eb := 2 * b)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h

end OMA

theorem OMA.solution : OMA.R_OeisA63880_mod_216_of_a_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.d63880_four_prime_core
