import OMAStatements.S_mo_477021

namespace OMA.Mo477021

lemma dist_int (y : ℝ) (j : ℤ) : min y (1 - y) ≤ |y - j| := by
  rcases le_or_gt j 0 with hj | hj
  · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    calc min y (1 - y) ≤ y := min_le_left _ _
      _ ≤ y - j := by linarith
      _ ≤ |y - j| := le_abs_self _
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show (1 : ℤ) ≤ j by omega)
    calc min y (1 - y) ≤ 1 - y := min_le_right _ _
      _ ≤ j - y := by linarith
      _ ≤ |y - j| := by rw [abs_sub_comm]; exact le_abs_self _

/-- Simultaneous approximation: arbitrarily large `L` with every `L * x k` near an integer. -/
lemma approx (n : ℕ) (x : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ L : ℕ, M < L ∧ ∀ k, ∃ m : ℤ, |(L : ℝ) * x k - m| < ε := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε < N := exists_nat_gt (1 / ε)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNε : 1 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN
    linarith
  let m0 : ℕ := M + 1
  let φ : ℕ → (Fin n → Fin N) := fun j k =>
    ⟨⌊(N : ℝ) * Int.fract ((j : ℝ) * m0 * x k)⌋₊, by
      rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
      exact mul_lt_of_lt_one_right hNpos (Int.fract_lt_one _)⟩
  have key : ∀ j1 j2 : ℕ, j1 < j2 → φ j1 = φ j2 →
      ∃ L : ℕ, M < L ∧ ∀ k, ∃ m : ℤ, |(L : ℝ) * x k - m| < ε := by
    intro j1 j2 hlt hφ
    refine ⟨(j2 - j1) * m0, ?_, fun k => ?_⟩
    · have h1 : 1 ≤ j2 - j1 := by omega
      calc M < M + 1 := Nat.lt_succ_self M
        _ = 1 * m0 := (one_mul _).symm
        _ ≤ (j2 - j1) * m0 := Nat.mul_le_mul_right _ h1
    · have hk : ⌊(N : ℝ) * Int.fract ((j1 : ℝ) * m0 * x k)⌋₊ =
          ⌊(N : ℝ) * Int.fract ((j2 : ℝ) * m0 * x k)⌋₊ := congrArg Fin.val (congrFun hφ k)
      set a := (j1 : ℝ) * m0 * x k with ha
      set b := (j2 : ℝ) * m0 * x k with hb
      refine ⟨⌊b⌋ - ⌊a⌋, ?_⟩
      have hL : (((j2 - j1) * m0 : ℕ) : ℝ) * x k = b - a := by
        rw [Nat.cast_mul, Nat.cast_sub hlt.le, ha, hb]
        ring
      rw [hL]
      have hfr : b - a - ((⌊b⌋ - ⌊a⌋ : ℤ) : ℝ) = Int.fract b - Int.fract a := by
        rw [Int.cast_sub]
        unfold Int.fract
        ring
      rw [hfr]
      have ha0 : 0 ≤ (N : ℝ) * Int.fract a := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
      have hb0 : 0 ≤ (N : ℝ) * Int.fract b := mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
      have h1 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract a)
      have h2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract b)
      have h3 := Nat.floor_le ha0
      have h4 := Nat.floor_le hb0
      rw [hk] at h1 h3
      have hdiff : |(N : ℝ) * Int.fract b - N * Int.fract a| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      have hlt1 : |Int.fract b - Int.fract a| < 1 / N := by
        rw [lt_div_iff₀ hNpos]
        calc |Int.fract b - Int.fract a| * N = |(N : ℝ) * Int.fract b - N * Int.fract a| := by
              rw [← mul_sub, abs_mul, abs_of_pos hNpos, mul_comm]
          _ < 1 := hdiff
      linarith
  obtain ⟨j1, j2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite φ
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j1 j2 h heq
  · exact key j2 j1 h heq.symm

end OMA.Mo477021

open OMA.Mo477021 in
theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  intro n x hx
  let d : Fin n → ℝ := fun k => if 0 < x k ∧ x k < 1 then min (x k) (1 - x k) else 1
  have hdpos : ∀ k, 0 < d k := by
    intro k
    simp only [d]
    split_ifs with h
    · exact lt_min h.1 (by linarith [h.2])
    · exact one_pos
  obtain ⟨δ, hδpos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, δ ≤ d k := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, fun k => isEmptyElim k⟩
    · obtain ⟨k0, hk0⟩ := Finite.exists_min d
      exact ⟨d k0, hdpos k0, hk0⟩
  refine ⟨min (δ / 2) 1, lt_min (by linarith) one_pos, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨L, hBL, hL⟩ := approx n x (δ / 2) (by linarith) B
  have hmem : L + 1 ∈ {L : ℕ | 0 < L ∧ ∀ k : Fin n, ∀ l ∈ Finset.Icc 1 (L - 1),
      min (δ / 2) 1 / (L : ℝ) ≤ |x k - (l : ℝ) / (L : ℝ)|} := by
    refine ⟨Nat.succ_pos L, fun k l hl => ?_⟩
    rw [Finset.mem_Icc] at hl
    have hLpos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
    have key : min (δ / 2) 1 ≤ |((L + 1 : ℕ) : ℝ) * x k - l| := by
      by_cases hint : 0 < x k ∧ x k < 1
      · obtain ⟨m, hm⟩ := hL k
        have hdk : δ ≤ min (x k) (1 - x k) := by
          have h' := hδ k
          simp only [d, if_pos hint] at h'
          exact h'
        have hd2 := dist_int (x k) ((l : ℤ) - m)
        have e : ((L + 1 : ℕ) : ℝ) * x k - l =
            (x k - (((l : ℤ) - m : ℤ) : ℝ)) + ((L : ℝ) * x k - m) := by
          push_cast
          ring
        rw [e]
        have htri := abs_sub_abs_le_abs_sub (x k - (((l : ℤ) - m : ℤ) : ℝ)) (-((L : ℝ) * x k - m))
        rw [abs_neg, sub_neg_eq_add] at htri
        have hmin : min (δ / 2) 1 ≤ δ / 2 := min_le_left _ _
        linarith
      · have hx01 : x k = 0 ∨ x k = 1 := by
          obtain ⟨h0, h1⟩ := hx k
          by_contra hc
          push_neg at hc
          exact hint ⟨lt_of_le_of_ne h0 (Ne.symm hc.1), lt_of_le_of_ne h1 hc.2⟩
        have hmin : min (δ / 2) 1 ≤ 1 := min_le_right _ _
        rcases hx01 with h0 | h1
        · rw [h0, mul_zero, zero_sub, abs_neg]
          have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
          rw [abs_of_pos (by linarith)]
          linarith
        · rw [h1, mul_one]
          have hlL : (l : ℝ) ≤ L := by exact_mod_cast (show l ≤ L by omega)
          push_cast
          rw [abs_of_pos (by linarith)]
          linarith
    have hne : ((L + 1 : ℕ) : ℝ) ≠ 0 := hLpos.ne'
    have e2 : x k - (l : ℝ) / ((L + 1 : ℕ) : ℝ) = (((L + 1 : ℕ) : ℝ) * x k - l) / ((L + 1 : ℕ) : ℝ) := by
      field_simp
    rw [e2, abs_div, abs_of_pos hLpos]
    exact div_le_div_of_nonneg_right key hLpos.le
  have hle := hB hmem
  omega
