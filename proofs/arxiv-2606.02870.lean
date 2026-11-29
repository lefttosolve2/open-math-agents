import OMAStatements.S_arxiv_2606_02870

/-!
# arXiv:2606.02870 — On maximal Dynkin friezes

Explicit Fibonacci constructions proving Theorems 3.1 and 3.3 of arXiv:2606.02870:
positive integral points of `Y_{B_n}` (`n ≥ 3`) with maximal coordinate
`x₂ = F_{n+1} F_{n+2} - 1`, and of `Y_{D_n}` (`n ≥ 4`) with maximal coordinate
`x₃ = F_n F_{n+1} - 1`.
-/

open OMA.S_arxiv_2606_02870

private lemma fib_add_four (k : ℕ) :
    Nat.fib (k + 4) + Nat.fib k = 3 * Nat.fib (k + 2) := by
  have h1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h3 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  omega

private lemma fib_cassini (k : ℕ) :
    Nat.fib (2 * k + 1) * Nat.fib (2 * k + 3) = Nat.fib (2 * k + 2) ^ 2 + 1 ∧
    Nat.fib (2 * k) * Nat.fib (2 * k + 2) + 1 = Nat.fib (2 * k + 1) ^ 2 := by
  induction k with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    have h1 : Nat.fib (2 * k + 3) = Nat.fib (2 * k + 1) + Nat.fib (2 * k + 2) := Nat.fib_add_two
    have h2 : Nat.fib (2 * k + 4) = Nat.fib (2 * k + 2) + Nat.fib (2 * k + 3) := Nat.fib_add_two
    have h3 : Nat.fib (2 * k + 5) = Nat.fib (2 * k + 3) + Nat.fib (2 * k + 4) := Nat.fib_add_two
    have heven : Nat.fib (2 * k + 2) * Nat.fib (2 * k + 4) + 1 = Nat.fib (2 * k + 3) ^ 2 := by
      nlinarith [ih.1, h1, h2]
    have hodd : Nat.fib (2 * k + 3) * Nat.fib (2 * k + 5) = Nat.fib (2 * k + 4) ^ 2 + 1 := by
      nlinarith [heven, h2, h3]
    refine ⟨?_, ?_⟩
    · simpa [show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
        show 2 * (k + 1) + 3 = 2 * k + 5 by omega,
        show 2 * (k + 1) + 2 = 2 * k + 4 by omega] using hodd
    · simpa [show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * (k + 1) + 2 = 2 * k + 4 by omega,
        show 2 * (k + 1) + 1 = 2 * k + 3 by omega] using heven

private lemma fib_id_even (r : ℕ) :
    Nat.fib (2 * r + 5) * Nat.fib (2 * r + 4) +
      Nat.fib (2 * r + 4) * Nat.fib (2 * r + 6) + 1 =
      Nat.fib (2 * r + 5) * Nat.fib (2 * r + 6) := by
  have hc : Nat.fib (2 * r + 3) * Nat.fib (2 * r + 5) = Nat.fib (2 * r + 4) ^ 2 + 1 := by
    simpa [show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
      show 2 * (r + 1) + 3 = 2 * r + 5 by omega,
      show 2 * (r + 1) + 2 = 2 * r + 4 by omega] using (fib_cassini (r + 1)).1
  have h1 : Nat.fib (2 * r + 5) = Nat.fib (2 * r + 3) + Nat.fib (2 * r + 4) := Nat.fib_add_two
  have h2 : Nat.fib (2 * r + 6) = Nat.fib (2 * r + 4) + Nat.fib (2 * r + 5) := Nat.fib_add_two
  nlinarith

private lemma fib_id_even_prev (r : ℕ) :
    Nat.fib (2 * r + 5) * Nat.fib (2 * r + 2) +
      Nat.fib (2 * r + 4) * Nat.fib (2 * r + 4) + 1 =
      Nat.fib (2 * r + 4) * Nat.fib (2 * r + 5) := by
  have hc : Nat.fib (2 * r + 3) * Nat.fib (2 * r + 5) = Nat.fib (2 * r + 4) ^ 2 + 1 := by
    simpa [show 2 * (r + 1) + 1 = 2 * r + 3 by omega,
      show 2 * (r + 1) + 3 = 2 * r + 5 by omega,
      show 2 * (r + 1) + 2 = 2 * r + 4 by omega] using (fib_cassini (r + 1)).1
  have h1 : Nat.fib (2 * r + 4) = Nat.fib (2 * r + 2) + Nat.fib (2 * r + 3) := Nat.fib_add_two
  nlinarith

private lemma fib_id_odd (r : ℕ) :
    Nat.fib (2 * r + 5) * Nat.fib (2 * r + 6) +
      Nat.fib (2 * r + 4) * Nat.fib (2 * r + 8) + 1 =
      Nat.fib (2 * r + 6) * Nat.fib (2 * r + 7) := by
  have hc : Nat.fib (2 * r + 5) * Nat.fib (2 * r + 7) = Nat.fib (2 * r + 6) ^ 2 + 1 := by
    simpa [show 2 * (r + 2) + 1 = 2 * r + 5 by omega,
      show 2 * (r + 2) + 3 = 2 * r + 7 by omega,
      show 2 * (r + 2) + 2 = 2 * r + 6 by omega] using (fib_cassini (r + 2)).1
  have h1 : Nat.fib (2 * r + 6) = Nat.fib (2 * r + 4) + Nat.fib (2 * r + 5) := Nat.fib_add_two
  have h2 : Nat.fib (2 * r + 7) = Nat.fib (2 * r + 5) + Nat.fib (2 * r + 6) := Nat.fib_add_two
  have h3 : Nat.fib (2 * r + 8) = Nat.fib (2 * r + 6) + Nat.fib (2 * r + 7) := Nat.fib_add_two
  nlinarith

private lemma bn_exists_three :
    ∃ x y : ℕ → ℕ, IsBnPoint 3 x y ∧
      x 2 = Nat.fib 4 * Nat.fib 5 - 1 ∧
      ∀ i, 1 ≤ i → i ≤ 3 → x i ≤ x 2 ∧ y i ≤ x 2 := by
  refine ⟨fun i => match i with | 1 => 3 | 2 => 14 | 3 => 5 | _ => 0,
    fun i => match i with | 1 => 5 | 2 => 1 | 3 => 3 | _ => 0, ?_, ?_, ?_⟩
  · refine ⟨?_, by decide, by decide, ?_, by decide⟩
    · intro i hi1 hi3
      interval_cases i <;> decide
    · intro i hi3 hi2
      omega
  · decide
  · intro i hi1 hi3
    interval_cases i <;> decide

private lemma bn_exists (n : ℕ) (hn : 3 ≤ n) :
    ∃ x y : ℕ → ℕ, IsBnPoint n x y ∧
      x 2 = Nat.fib (n + 1) * Nat.fib (n + 2) - 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → x i ≤ x 2 ∧ y i ≤ x 2 := by
  by_cases hn3 : n = 3
  · subst hn3
    exact bn_exists_three
  have hn4 : 4 ≤ n := by omega
  let m : ℕ := (n + 5) / 2
  let r : ℕ := n - m
  have hm4 : 4 ≤ m := by omega
  have hmn : m ≤ n := by omega
  have hr_eq : 2 * r + 4 = n ∨ 2 * r + 5 = n := by omega
  let x : ℕ → ℕ := fun i =>
    if i = 1 then Nat.fib (n + 1)
    else if 2 ≤ i ∧ i < m then
      Nat.fib (2 * r + 5) * Nat.fib (2 * (m - i)) +
        Nat.fib (2 * r + 4) * Nat.fib (2 * (m - i) + 2)
    else Nat.fib (2 * (n - i) + 4)
  let y : ℕ → ℕ := fun i =>
    if i = 1 then Nat.fib (n + 2)
    else if i = 2 then 1
    else if i = m then 5
    else 3
  have hx1 : x 1 = Nat.fib (n + 1) := by simp [x]
  have hy1 : y 1 = Nat.fib (n + 2) := by simp [y]
  have hy2 : y 2 = 1 := by simp [y]
  have hx_mid : ∀ i, 2 ≤ i → i < m →
      x i = Nat.fib (2 * r + 5) * Nat.fib (2 * (m - i)) +
        Nat.fib (2 * r + 4) * Nat.fib (2 * (m - i) + 2) := by
    intro i hi2 him
    simp [x, show i ≠ 1 by omega, hi2, him]
  have hx_hi : ∀ i, m ≤ i → x i = Nat.fib (2 * (n - i) + 4) := by
    intro i him
    simp [x, show i ≠ 1 by omega, show ¬(i < m) by omega]
  have hx2_succ : x 2 + 1 = Nat.fib (n + 1) * Nat.fib (n + 2) := by
    rw [hx_mid 2 le_rfl (by omega)]
    rcases hr_eq with he | ho
    · have hm_eq : m - 2 = r + 2 := by omega
      rw [hm_eq, show 2 * (r + 2) = 2 * r + 4 by omega,
        show 2 * r + 4 + 2 = 2 * r + 6 by omega,
        show n + 1 = 2 * r + 5 by omega,
        show n + 2 = 2 * r + 6 by omega]
      exact fib_id_even r
    · have hm_eq : m - 2 = r + 3 := by omega
      rw [hm_eq, show 2 * (r + 3) = 2 * r + 6 by omega,
        show 2 * r + 6 + 2 = 2 * r + 8 by omega,
        show n + 1 = 2 * r + 6 by omega,
        show n + 2 = 2 * r + 7 by omega]
      exact fib_id_odd r
  have hx3_succ : x 3 + 1 = Nat.fib n * Nat.fib (n + 1) := by
    rw [hx_mid 3 (by omega) (by omega)]
    rcases hr_eq with he | ho
    · have hm_eq : m - 3 = r + 1 := by omega
      rw [hm_eq, show 2 * (r + 1) = 2 * r + 2 by omega,
        show 2 * r + 2 + 2 = 2 * r + 4 by omega,
        show n = 2 * r + 4 by omega,
        show 2 * r + 4 + 1 = 2 * r + 5 by omega]
      exact fib_id_even_prev r
    · have hm_eq : m - 3 = r + 2 := by omega
      rw [hm_eq, show 2 * (r + 2) = 2 * r + 4 by omega,
        show 2 * r + 4 + 2 = 2 * r + 6 by omega,
        show n = 2 * r + 5 by omega,
        show 2 * r + 5 + 1 = 2 * r + 6 by omega]
      exact fib_id_even r
  have hx2_eq : x 2 = Nat.fib (n + 1) * Nat.fib (n + 2) - 1 := by omega
  have hfib_n1 : 5 ≤ Nat.fib (n + 1) := by
    calc 5 = Nat.fib 5 := by decide
      _ ≤ Nat.fib (n + 1) := Nat.fib_mono (by omega)
  have hfib_n2 : 8 ≤ Nat.fib (n + 2) := by
    calc 8 = Nat.fib 6 := by decide
      _ ≤ Nat.fib (n + 2) := Nat.fib_mono (by omega)
  refine ⟨x, y, ⟨?_, ?_, ?_, ?_, ?_⟩, hx2_eq, ?_⟩
  · -- Positivity
    intro i hi1 hin
    constructor
    · by_cases hi_one : i = 1
      · subst hi_one
        rw [hx1]
        omega
      · by_cases hi_lt : i < m
        · rw [hx_mid i (by omega) hi_lt]
          have h1 : 0 < Nat.fib (2 * r + 4) := Nat.fib_pos.mpr (by omega)
          have h2 : 0 < Nat.fib (2 * (m - i) + 2) := Nat.fib_pos.mpr (by omega)
          positivity
        · rw [hx_hi i (by omega)]
          exact Nat.fib_pos.mpr (by omega)
    · simp only [y]
      split_ifs <;> omega
  · -- x 1 * y 1 = x 2 + 1
    rw [hx1, hy1, hx2_succ]
  · -- x 2 * y 2 = x 1 ^ 2 + x 3
    rw [hx1, hy2, mul_one]
    have hfib_rec : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    have hmul : Nat.fib (n + 1) * Nat.fib (n + 2) =
        Nat.fib (n + 1) ^ 2 + Nat.fib n * Nat.fib (n + 1) := by
      rw [hfib_rec]; ring
    omega
  · -- x i * y i = x (i - 1) + x (i + 1) for 3 ≤ i ≤ n - 1
    intro i hi3 hin1
    by_cases him1 : i < m - 1
    · have hyi : y i = 3 := by
        simp [y, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ m by omega]
      rw [hyi, hx_mid i (by omega) (by omega),
        hx_mid (i - 1) (by omega) (by omega),
        hx_mid (i + 1) (by omega) (by omega)]
      set k := 2 * (m - (i + 1))
      have hk1 : 2 * (m - i) = k + 2 := by omega
      have hk2 : 2 * (m - (i - 1)) = k + 4 := by omega
      rw [hk1, hk2]
      have ha := fib_add_four k
      have hb := fib_add_four (k + 2)
      calc (Nat.fib (2 * r + 5) * Nat.fib (k + 2) +
              Nat.fib (2 * r + 4) * Nat.fib (k + 2 + 2)) * 3
          = Nat.fib (2 * r + 5) * (3 * Nat.fib (k + 2)) +
              Nat.fib (2 * r + 4) * (3 * Nat.fib (k + 2 + 2)) := by ring
        _ = Nat.fib (2 * r + 5) * (Nat.fib (k + 4) + Nat.fib k) +
              Nat.fib (2 * r + 4) * (Nat.fib (k + 2 + 4) + Nat.fib (k + 2)) := by
            rw [← ha, ← hb]
        _ = Nat.fib (2 * r + 5) * Nat.fib (k + 4) +
              Nat.fib (2 * r + 4) * Nat.fib (k + 4 + 2) +
            (Nat.fib (2 * r + 5) * Nat.fib k +
              Nat.fib (2 * r + 4) * Nat.fib (k + 2)) := by
            rw [show k + 4 + 2 = k + 2 + 4 by omega]; ring
    · by_cases him2 : i = m - 1
      · have hyi : y i = 3 := by
          simp [y, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ m by omega]
        rw [hyi, hx_mid i (by omega) (by omega),
          hx_mid (i - 1) (by omega) (by omega),
          hx_hi (i + 1) (by omega)]
        rw [show 2 * (m - i) = 2 by omega,
          show 2 * (m - (i - 1)) = 4 by omega,
          show 2 * (n - (i + 1)) + 4 = 2 * r + 4 by omega]
        have hf2 : Nat.fib 2 = 1 := by decide
        have hf4 : Nat.fib 4 = 3 := by decide
        have hf6 : Nat.fib 6 = 8 := by decide
        rw [show (2 : ℕ) + 2 = 4 by rfl, show (4 : ℕ) + 2 = 6 by rfl, hf2, hf4, hf6]
        ring
      · by_cases him3 : i = m
        · have hyi : y i = 5 := by
            simp [y, him3, show m ≠ 1 by omega, show m ≠ 2 by omega]
          rw [hyi, hx_hi i (by omega),
            hx_mid (i - 1) (by omega) (by omega),
            hx_hi (i + 1) (by omega)]
          rw [show 2 * (n - i) + 4 = 2 * r + 4 by omega,
            show 2 * (m - (i - 1)) = 2 by omega,
            show 2 * (n - (i + 1)) + 4 = 2 * r + 2 by omega]
          have hf2 : Nat.fib 2 = 1 := by decide
          have hf4 : Nat.fib 4 = 3 := by decide
          have hrec1 : Nat.fib (2 * r + 4) = Nat.fib (2 * r + 2) + Nat.fib (2 * r + 3) :=
            Nat.fib_add_two
          have hrec2 : Nat.fib (2 * r + 5) = Nat.fib (2 * r + 3) + Nat.fib (2 * r + 4) :=
            Nat.fib_add_two
          rw [show (2 : ℕ) + 2 = 4 by rfl, hf2, hf4]
          omega
        · have hyi : y i = 3 := by
            simp [y, show i ≠ 1 by omega, show i ≠ 2 by omega, show i ≠ m by omega]
          rw [hyi, hx_hi i (by omega),
            hx_hi (i - 1) (by omega),
            hx_hi (i + 1) (by omega)]
          set k := 2 * (n - (i + 1)) + 4
          have hk1 : 2 * (n - i) + 4 = k + 2 := by omega
          have hk2 : 2 * (n - (i - 1)) + 4 = k + 4 := by omega
          rw [hk1, hk2]
          have ha := fib_add_four k
          omega
  · -- x n * y n = x (n - 1) + 1
    rw [hx_hi n hmn, show 2 * (n - n) + 4 = 4 by omega]
    by_cases hmn_eq : n = m
    · have hr0 : r = 0 := by omega
      have hyn : y n = 5 := by simp [y, hmn_eq, show m ≠ 1 by omega, show m ≠ 2 by omega]
      rw [hyn, hx_mid (n - 1) (by omega) (by omega), hr0,
        show 2 * (m - (n - 1)) = 2 by omega]
      decide
    · have hyn : y n = 3 := by simp [y, show n ≠ 1 by omega, show n ≠ 2 by omega, hmn_eq]
      rw [hyn, hx_hi (n - 1) (by omega), show 2 * (n - (n - 1)) + 4 = 6 by omega]
      decide
  · -- Maximality: x i ≤ x 2 ∧ y i ≤ x 2
    intro i hi1 hin
    have hprod_ge : 40 ≤ Nat.fib (n + 1) * Nat.fib (n + 2) := Nat.mul_le_mul hfib_n1 hfib_n2
    have hx2_ge : 39 ≤ x 2 := by omega
    constructor
    · by_cases hi_one : i = 1
      · subst hi_one
        rw [hx1]
        have h1 : Nat.fib (n + 1) * 2 ≤ Nat.fib (n + 1) * Nat.fib (n + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · by_cases hi_lt : i < m
        · rw [hx_mid i (by omega) hi_lt, hx_mid 2 le_rfl (by omega)]
          have hm1 : Nat.fib (2 * (m - i)) ≤ Nat.fib (2 * (m - 2)) :=
            Nat.fib_mono (by omega)
          have hm2 : Nat.fib (2 * (m - i) + 2) ≤ Nat.fib (2 * (m - 2) + 2) :=
            Nat.fib_mono (by omega)
          gcongr
        · rw [hx_hi i (by omega), hx_mid 2 le_rfl (by omega)]
          have h1 : Nat.fib (2 * (n - i) + 4) ≤ Nat.fib (2 * r + 4) :=
            Nat.fib_mono (by omega)
          have h2 : 1 ≤ Nat.fib (2 * (m - 2) + 2) :=
            Nat.fib_pos.mpr (by omega)
          calc Nat.fib (2 * (n - i) + 4)
              ≤ Nat.fib (2 * r + 4) := h1
            _ = Nat.fib (2 * r + 4) * 1 := (mul_one _).symm
            _ ≤ Nat.fib (2 * r + 4) * Nat.fib (2 * (m - 2) + 2) := Nat.mul_le_mul_left _ h2
            _ ≤ _ := Nat.le_add_left _ _
    · by_cases hi_one : i = 1
      · subst hi_one
        rw [hy1]
        have h1 : 2 * Nat.fib (n + 2) ≤ Nat.fib (n + 1) * Nat.fib (n + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hy_le : y i ≤ 5 := by
          simp only [y, hi_one, ↓reduceIte]
          split_ifs <;> omega
        omega

private lemma dn_exists (n : ℕ) (hn : 4 ≤ n) :
    ∃ x y : ℕ → ℕ, IsDnPoint n x y ∧
      x 3 = Nat.fib n * Nat.fib (n + 1) - 1 ∧
      ∀ i, 1 ≤ i → i ≤ n → x i ≤ x 3 ∧ y i ≤ x 3 := by
  obtain ⟨x', y', ⟨hpos', h1', h2', hmid', hn'⟩, hx2', hmax'⟩ :=
    bn_exists (n - 1) (by omega)
  let x : ℕ → ℕ := fun i => if i = 1 ∨ i = 2 then x' 1 else x' (i - 1)
  let y : ℕ → ℕ := fun i => if i = 1 ∨ i = 2 then y' 1 else y' (i - 1)
  have hx3 : x 3 = x' 2 := by simp [x]
  refine ⟨x, y, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi1 hin
    by_cases h12 : i = 1 ∨ i = 2
    · simp only [x, y, h12, ↓reduceIte]
      exact hpos' 1 le_rfl (by omega)
    · simp only [x, y, h12, ↓reduceIte]
      exact hpos' (i - 1) (by omega) (by omega)
  · simp only [x, y, true_or, ↓reduceIte, show ¬(3 = 1 ∨ 3 = 2) by omega]
    exact h1'
  · simp only [x, y, or_true, ↓reduceIte, show ¬(3 = 1 ∨ 3 = 2) by omega]
    exact h1'
  · simp only [x, y, true_or, or_true, ↓reduceIte,
      show ¬(3 = 1 ∨ 3 = 2) by omega, show ¬(4 = 1 ∨ 4 = 2) by omega]
    simpa [sq] using h2'
  · intro i hi4 hin1
    have h1 : ¬(i = 1 ∨ i = 2) := by omega
    have h2 : ¬(i - 1 = 1 ∨ i - 1 = 2) := by omega
    have h3 : ¬(i + 1 = 1 ∨ i + 1 = 2) := by omega
    simp only [x, y, h1, h2, h3, ↓reduceIte]
    have h := hmid' (i - 1) (by omega) (by omega)
    simpa [show i - 1 + 1 = i by omega] using h
  · have h1 : ¬(n = 1 ∨ n = 2) := by omega
    have h2 : ¬(n - 1 = 1 ∨ n - 1 = 2) := by omega
    simp only [x, y, h1, h2, ↓reduceIte]
    exact hn'
  · rw [hx3, hx2', show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega]
  · intro i hi1 hin
    rw [hx3]
    by_cases h12 : i = 1 ∨ i = 2
    · simp only [x, y, h12, ↓reduceIte]
      exact hmax' 1 le_rfl (by omega)
    · simp only [x, y, h12, ↓reduceIte]
      exact hmax' (i - 1) (by omega) (by omega)

/-- Theorems 3.1 and 3.3 of arXiv:2606.02870. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02870.main :=
  ⟨bn_exists, dn_exists⟩
