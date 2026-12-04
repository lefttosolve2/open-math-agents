import OMAStatements.S_mo_78233
open OMA.S_mo_78233

lemma oma_square_le_two_pow (m : ℕ) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · rw [pow_succ]
      have hstep : (m + 1) * (m + 1) ≤ (m * m) * 2 := by
        have hprod : 0 ≤ m * (m - 4) := Nat.zero_le _
        have hsplit : m - 4 + 4 = m := by omega
        have he : m * (m - 4) + m * 4 = m * m := by
          rw [← Nat.mul_add, hsplit]
        nlinarith
      exact hstep.trans (Nat.mul_le_mul_right 2 (ih h))
    · have he : m = 3 := by omega
      subst m
      decide

lemma oma_growth (k : ℕ) : ∃ N : ℕ, 1 ≤ N ∧
    ∀ n ≥ N, 4 * n ^ k < 2 ^ n := by
  let d := k + 1
  refine ⟨8 * d * d, by dsimp [d]; nlinarith, ?_⟩
  intro n hn
  let m := n / d
  have hd : 0 < d := by dsimp [d]; omega
  have hm : 8 * d ≤ m := by
    exact (Nat.le_div_iff_mul_le hd).2 hn
  have hm4 : 4 ≤ m := by omega
  have hmd : m * d ≤ n := Nat.div_mul_le_self n d
  have hrem : n % d < d := Nat.mod_lt n hd
  have hdecomp : n % d + d * m = n := Nat.mod_add_div n d
  have hnlt : n < d * (m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbig : 4 * n < 2 ^ m := by
    calc
      4 * n < 4 * (d * (m + 1)) := by omega
      _ ≤ 4 * (d * (m + m)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left d (by omega))
      _ = 8 * d * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m hm
      _ ≤ 2 ^ m := oma_square_le_two_pow m hm4
  have hnpos : 0 < n := by
    have hh : 0 < 8 * d * d := by positivity
    omega
  have hp : n ^ k ≤ (2 ^ m) ^ k := Nat.pow_le_pow_left (by omega) _
  calc
    4 * n ^ k < 2 ^ m * n ^ k := by
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hnpos _)
    _ ≤ 2 ^ m * (2 ^ m) ^ k := Nat.mul_le_mul_left _ hp
    _ = 2 ^ (m * d) := by rw [pow_mul]; simp [d, pow_succ, mul_comm]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmd

lemma oma_odd_near {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (k : ℕ) (hsmall : 4 * n ^ k < q) :
    ∃ b : ℕ, |(1 : ℚ) / n - (2 * b + 1 : ℕ) / (q : ℚ)| < 1 / (n : ℚ) ^ k ∧
      |(1 : ℚ) / n - (2 * b + 3 : ℕ) / (q : ℚ)| < 1 / (n : ℚ) ^ k := by
  have hnq : 0 < (n : ℚ) := by exact_mod_cast hn
  have hqq : 0 < (q : ℚ) := by exact_mod_cast hq
  let x : ℚ := (q : ℚ) / (2 * n)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let b := ⌊x⌋₊
  have hb : (b : ℚ) ≤ x := Nat.floor_le hx
  have hb' : x < (b : ℚ) + 1 := Nat.lt_floor_add_one x
  have hscale : 2 * x / (q : ℚ) = 1 / n := by
    dsimp [x]
    field_simp
  have hsmall' : (4 : ℚ) * (n : ℚ) ^ k < q := by exact_mod_cast hsmall
  have hbound : (4 : ℚ) / q < 1 / (n : ℚ) ^ k := by
    apply (div_lt_div_iff₀ hqq (pow_pos hnq _)).2
    simpa using hsmall'
  have aux (c : ℕ) (hc : 1 ≤ c) (hc' : c ≤ 3) :
      |(1 : ℚ) / n - (2 * b + c : ℕ) / (q : ℚ)| < 1 / (n : ℚ) ^ k := by
    have hcq : (1 : ℚ) ≤ c := by exact_mod_cast hc
    have hcq' : (c : ℚ) ≤ 3 := by exact_mod_cast hc'
    rw [← hscale, ← sub_div, abs_div, abs_of_pos hqq, Nat.cast_add, Nat.cast_mul]
    apply lt_trans (div_lt_div_of_pos_right _ hqq) hbound
    rw [abs_lt]
    push_cast
    constructor <;> linarith
  exact ⟨b, aux 1 (by decide) (by decide), aux 3 (by decide) (by decide)⟩

lemma oma_odd_coprime (b c n : ℕ) (hc : c = 1 ∨ c = 3) :
    (2 * b + c).Coprime (2 ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_two_right]
  rcases hc with rfl | rfl
  · exact ⟨b, by omega⟩
  · exact ⟨b + 1, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_78233.main := by
  intro k
  obtain ⟨N, hN, hgrowth⟩ := oma_growth k
  refine ⟨N, ?_⟩
  intro n hn
  have hnpos : 0 < n := by omega
  obtain ⟨b, hb, hb'⟩ := oma_odd_near hnpos (q := 2 ^ n) (by positivity) k (hgrowth n hn)
  refine ⟨fun _ => 1, fun _ => 2 * b + 1, fun _ => 2 * b + 3,
    fun _ => Nat.coprime_one_left n, ?_, ?_, ?_⟩
  · intro he
    have hh := congrFun he (⟨0, hnpos⟩ : Fin n)
    change 2 * b + 1 = 2 * b + 3 at hh
    omega
  · exact fun _ => ⟨oma_odd_coprime b 1 n (Or.inl rfl), hb⟩
  · exact fun _ => ⟨oma_odd_coprime b 3 n (Or.inr rfl), hb'⟩
