import OMAStatements.S_oeis_a265386

-- Credit: @kraigadams

/-! Short proof of Sykora's growth-rate conjecture for A265386. -/

open OMA.S_oeis_a265386

private def nxt (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  [0, 1].flatMap fun c =>
    let z := gray (gray p.2 + gray p.1 + c)
    [0, 1].map fun d => (z / 2, gray (gray z + gray p.2 + d) / 2)

private def step (l : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (l ++ l.flatMap nxt).eraseDups

private def S : List (ℕ × ℕ) := step^[9] [(510, 315)]

private lemma chk : ∀ p ∈ S,
    256 ≤ p.1 ∧ p.1 < 512 ∧ 256 ≤ p.2 ∧ p.2 < 512 ∧ ∀ q ∈ nxt p, q ∈ S := by
  decide +kernel

private lemma gray_div (x j : ℕ) : gray x / 2 ^ j = gray (x / 2 ^ j) := by
  unfold gray
  change (x ^^^ x / 2) / 2 ^ j = (x / 2 ^ j) ^^^ (x / 2 ^ j / 2)
  rw [Nat.xor_div_two_pow, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]

private lemma inv (j : ℕ) : (a (2 * j + 17) / 2 ^ j, a (2 * j + 18) / 2 ^ j) ∈ S := by
  have rec3 (m : ℕ) : a (m + 3) = gray (gray (a (m + 2)) + gray (a (m + 1))) := rfl
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hP : 0 < 2 ^ j := by positivity
    have e1 : a (2 * (j + 1) + 17) = gray (gray (a (2 * j + 18)) + gray (a (2 * j + 17))) := by
      rw [show 2 * (j + 1) + 17 = 2 * j + 16 + 3 by ring, rec3]
    have e2 : a (2 * (j + 1) + 18) =
        gray (gray (a (2 * (j + 1) + 17)) + gray (a (2 * j + 18))) := by
      rw [show 2 * (j + 1) + 18 = 2 * j + 17 + 3 by ring, rec3,
        show 2 * j + 17 + 2 = 2 * (j + 1) + 17 by ring]
    rw [e2, e1]
    generalize a (2 * j + 17) = x at ih
    generalize a (2 * j + 18) = y at ih
    let c1 := if 2 ^ j ≤ gray y % 2 ^ j + gray x % 2 ^ j then 1 else 0
    have hz : gray (gray y + gray x) / 2 ^ j =
        gray (gray (y / 2 ^ j) + gray (x / 2 ^ j) + c1) := by
      rw [gray_div, Nat.add_div hP, gray_div, gray_div]
    generalize gray (gray y + gray x) = z at hz ⊢
    let c2 := if 2 ^ j ≤ gray z % 2 ^ j + gray y % 2 ^ j then 1 else 0
    have hw : gray (gray z + gray y) / 2 ^ j =
        gray (gray (gray (gray (y / 2 ^ j) + gray (x / 2 ^ j) + c1)) +
          gray (y / 2 ^ j) + c2) := by
      rw [gray_div, Nat.add_div hP, gray_div, gray_div, hz]
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hz, hw]
    refine (chk _ ih).2.2.2.2 _ ?_
    simp only [nxt, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨c1, ?_, c2, ?_, rfl⟩ <;> dsimp [c1, c2] <;> split_ifs <;> simp

private lemma bnd (j : ℕ) :
    2 ^ (j + 8) ≤ a (2 * j + 17) ∧ a (2 * j + 17) ≤ 2 ^ (j + 9) ∧
    2 ^ (j + 8) ≤ a (2 * j + 18) ∧ a (2 * j + 18) ≤ 2 ^ (j + 9) := by
  have hP : 0 < 2 ^ j := by positivity
  obtain ⟨h1, h2, h3, h4, -⟩ := chk _ (inv j)
  rw [Nat.le_div_iff_mul_le hP] at h1 h3
  rw [Nat.div_lt_iff_lt_mul hP] at h2 h4
  have e8 : 2 ^ (j + 8) = 256 * 2 ^ j := by rw [pow_add]; ring
  have e9 : 2 ^ (j + 9) = 512 * 2 ^ j := by rw [pow_add]; ring
  rw [e8, e9]
  exact ⟨h1, h2.le, h3, h4.le⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a265386.main := by
  have hr : ∀ n : ℕ, 17 ≤ n →
      (2 : ℝ) ^ (((n : ℝ) - 2) / 2) ≤ a n ∧ (a n : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
    have lift : ∀ {m k : ℕ}, 2 ^ (k + 8) ≤ a m → a m ≤ 2 ^ (k + 9) →
        ((m : ℝ) - 2) / 2 ≤ (k + 8 : ℕ) → ((k + 9 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / 2 →
        (2 : ℝ) ^ (((m : ℝ) - 2) / 2) ≤ a m ∧ (a m : ℝ) ≤ (2 : ℝ) ^ (((m : ℝ) + 1) / 2) :=
      fun hm1 hm2 hl hu => ⟨
        ((Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hl).trans_eq
          (Real.rpow_natCast 2 _)).trans (by exact_mod_cast hm1),
        (by exact_mod_cast hm2 : (a _ : ℝ) ≤ _).trans
          ((Real.rpow_natCast 2 _).symm.trans_le
            (Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hu))⟩
    intro n hn
    obtain ⟨j, rfl | rfl⟩ : ∃ j, n = 2 * j + 17 ∨ n = 2 * j + 18 := ⟨(n - 17) / 2, by omega⟩ <;>
      obtain ⟨h1, h2, h3, h4⟩ := bnd j
    · exact lift h1 h2 (by push_cast; linarith) (by push_cast; linarith)
    · exact lift h3 h4 (by push_cast; linarith) (by push_cast; linarith)
  have hlim : ∀ c : ℝ,
      Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((1 : ℝ) / 2 + c / n)) Filter.atTop (nhds (Real.sqrt 2)) := by
    intro c
    rw [Real.sqrt_eq_rpow]
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / 2 + c / n) Filter.atTop (nhds (1 / 2)) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul c)
    exact (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 1 / 2) (by norm_num)).tendsto.comp h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (-3 / 2)) (hlim (3 / 2)) ?_ ?_ <;>
    filter_upwards [Filter.eventually_ge_atTop 17] with n hn <;>
    obtain ⟨hl, hu⟩ := hr n hn <;>
    obtain ⟨hl2, hu2⟩ := hr (2 * n) (by omega) <;>
    have ha0 : (0 : ℝ) < a n := lt_of_lt_of_le (by positivity) hl
  · have hq : (2 : ℝ) ^ (((n : ℝ) - 3) / 2) ≤ (a (2 * n) : ℝ) / a n := by
      calc (2 : ℝ) ^ (((n : ℝ) - 3) / 2)
          = (2 : ℝ) ^ ((2 * (n : ℝ) - 2) / 2) / (2 : ℝ) ^ (((n : ℝ) + 1) / 2) := by
            rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
        _ ≤ (a (2 * n) : ℝ) / a n := by push_cast at hl2; exact div_le_div₀ (by positivity) hl2 ha0 hu
    calc (2 : ℝ) ^ ((1 : ℝ) / 2 + (-3 / 2 : ℝ) / n)
        = ((2 : ℝ) ^ (((n : ℝ) - 3) / 2)) ^ ((1 : ℝ) / n) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp; ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hq (by positivity)
  · have hq : (a (2 * n) : ℝ) / a n ≤ (2 : ℝ) ^ (((n : ℝ) + 3) / 2) := by
      calc (a (2 * n) : ℝ) / a n
          ≤ (2 : ℝ) ^ ((2 * (n : ℝ) + 1) / 2) / (2 : ℝ) ^ (((n : ℝ) - 2) / 2) := by
            push_cast at hu2; exact div_le_div₀ (by positivity) hu2 (by positivity) hl
        _ = (2 : ℝ) ^ (((n : ℝ) + 3) / 2) := by rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
    calc ((a (2 * n) : ℝ) / a n) ^ ((1 : ℝ) / n)
        ≤ ((2 : ℝ) ^ (((n : ℝ) + 3) / 2)) ^ ((1 : ℝ) / n) :=
          Real.rpow_le_rpow (div_nonneg (le_trans (by positivity) hl2) ha0.le) hq (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / 2 + (3 / 2 : ℝ) / n) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; field_simp
