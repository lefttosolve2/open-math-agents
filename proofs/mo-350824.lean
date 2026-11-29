import OMAStatements.S_mo_350824
import Mathlib

namespace MO350824Proof

open OMA.S_mo_350824 (f steps closedForm)

private lemma div_pow_succ_shift (n k : ℕ) :
    ((n + 1) / 2 + 2 ^ k - 1) / 2 ^ k = (n + 2 ^ (k + 1) - 1) / 2 ^ (k + 1) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : (n + 1) / 2 + 2 ^ k - 1 = (n + 1) / 2 + (2 ^ k - 1) := by omega
  rw [h2, ← Nat.add_mul_div_left (n + 1) (2 ^ k - 1) (by omega : 0 < 2)]
  have h3 : n + 1 + 2 * (2 ^ k - 1) = n + 2 ^ (k + 1) - 1 := by
    rw [pow_succ']
    omega
  rw [h3, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma div_pow_succ_shift2 (n k : ℕ) :
    ((n + 1) / 2 + 2 ^ k - 1) / 2 ^ (k + 1) = (n + 2 ^ (k + 1) - 1) / 2 ^ (k + 2) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 : (n + 1) / 2 + 2 ^ k - 1 = (n + 1) / 2 + (2 ^ k - 1) := by omega
  rw [h2, ← Nat.add_mul_div_left (n + 1) (2 ^ k - 1) (by omega : 0 < 2)]
  have h3 : n + 1 + 2 * (2 ^ k - 1) = n + 2 ^ (k + 1) - 1 := by
    rw [pow_succ']
    omega
  rw [h3, Nat.div_div_eq_div_mul, ← pow_succ']

private lemma steps_of_le (n : ℕ) (h : n ≤ 13) : steps n = 0 := by
  rw [steps]
  simp [h]

private lemma steps_of_ge (n : ℕ) (h : 14 ≤ n) : steps n = 1 + steps ((n + 1) / 2) := by
  rw [steps]
  have h' : ¬ n ≤ 13 := by omega
  simp [h']

private lemma top_ge_three (n : ℕ) (h : 3 ≤ n) :
    3 ≤ (n + 2 ^ steps n - 1) / 2 ^ steps n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h13 : n ≤ 13
    · rw [steps_of_le n h13]
      omega
    · have h14 : 14 ≤ n := by omega
      rw [steps_of_ge n h14, Nat.add_comm 1]
      rw [← div_pow_succ_shift n (steps ((n + 1) / 2))]
      exact ih ((n + 1) / 2) (by omega) (by omega)

private def D (n : ℕ) : ℕ :=
  let ℓ := steps n
  let m := (n + 2 ^ ℓ - 1) / 2 ^ ℓ
  6 * 4 ^ (m + ℓ - 3) * ∏ k ∈ Finset.range ℓ, ((n + 2 ^ k - 1) / 2 ^ (k + 1)).factorial

private lemma D_pos (n : ℕ) : 0 < D n := by
  unfold D
  exact Nat.mul_pos (Nat.mul_pos (by omega) (by positivity))
    (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

private lemma closedForm_eq_div_D (n : ℕ) :
    closedForm n = (n.factorial : ℚ) / (D n : ℚ) := by
  unfold closedForm D
  push_cast
  rfl

private lemma D_of_le (n : ℕ) (h : n ≤ 13) : D n = 6 * 4 ^ (n - 3) := by
  unfold D
  simp [steps_of_le n h]

private lemma D_of_ge (n : ℕ) (h : 14 ≤ n) :
    D n = 4 * (n / 2).factorial * D ((n + 1) / 2) := by
  unfold D
  dsimp only
  set a := (n + 1) / 2 with ha_def
  set ℓ := steps a with hℓ_def
  have hs : steps n = ℓ + 1 := by
    rw [steps_of_ge n h, Nat.add_comm]
  rw [hs]
  have hm_eq : (n + 2 ^ (ℓ + 1) - 1) / 2 ^ (ℓ + 1) = (a + 2 ^ ℓ - 1) / 2 ^ ℓ :=
    (div_pow_succ_shift n ℓ).symm
  rw [hm_eq]
  set m := (a + 2 ^ ℓ - 1) / 2 ^ ℓ
  have hm3 : 3 ≤ m := top_ge_three a (by omega)
  have hexp : m + (ℓ + 1) - 3 = (m + ℓ - 3) + 1 := by omega
  rw [hexp, pow_succ]
  rw [Finset.prod_range_succ']
  have hprod :
      ∏ k ∈ Finset.range ℓ, ((n + 2 ^ (k + 1) - 1) / 2 ^ (k + 2)).factorial =
        ∏ k ∈ Finset.range ℓ, ((a + 2 ^ k - 1) / 2 ^ (k + 1)).factorial := by
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [div_pow_succ_shift2 n k]
  rw [hprod]
  have h0 : (n + 2 ^ 0 - 1) / 2 ^ (0 + 1) = n / 2 := by omega
  rw [h0]
  ring

private lemma factorial_mul_le_shift (u y d : ℕ) (h : u ≤ y) :
    (u + d).factorial * y.factorial ≤ u.factorial * (y + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Nat.factorial_succ, ← add_assoc, Nat.factorial_succ]
    calc
      (u + d + 1) * (u + d).factorial * y.factorial
          = (u + d + 1) * ((u + d).factorial * y.factorial) := by ring
      _ ≤ (u + d + 1) * (u.factorial * (y + d).factorial) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ (y + d + 1) * (u.factorial * (y + d).factorial) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = u.factorial * ((y + d + 1) * (y + d).factorial) := by ring

private lemma factorial_mul_le_of_sum_eq {x y u v : ℕ}
    (hux : u ≤ x) (hxv : x ≤ v) (hsum : x + y = u + v) :
    x.factorial * y.factorial ≤ u.factorial * v.factorial := by
  set d := x - u
  have hx : x = u + d := by omega
  have hv : v = y + d := by omega
  have huy : u ≤ y := by omega
  rw [hx, hv]
  exact factorial_mul_le_shift u y d huy

private lemma pow_four_mul_factorial_le (m : ℕ) (hm : 7 ≤ m) :
    ∀ k < m, 4 ^ k * (m - k).factorial ≤ m.factorial := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro k hk
    interval_cases k <;> norm_num [Nat.factorial]
  | succ m hm ih =>
    intro k hk
    rcases k with _ | k
    · simp
    · have h1 := ih k (by omega)
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub, pow_succ']
      calc
        4 * 4 ^ k * (m - k).factorial = 4 * (4 ^ k * (m - k).factorial) := by ring
        _ ≤ 4 * m.factorial := Nat.mul_le_mul_left 4 h1
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul_right _ (by omega)
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm

private lemma factorial_le_pow_four_pred (k : ℕ) (h1 : 1 ≤ k) (h6 : k ≤ 6) :
    k.factorial ≤ 4 ^ (k - 1) := by
  interval_cases k <;> norm_num [Nat.factorial]

private lemma four_mul_factorial_le_pow_four (r : ℕ) (h1 : 1 ≤ r) (h6 : r ≤ 6) :
    4 * r.factorial ≤ 4 ^ r := by
  interval_cases r <;> norm_num [Nat.factorial]

private lemma D_mul_factorial_le (n : ℕ) (hn : 14 ≤ n) :
    ∀ a, (n + 1) / 2 ≤ a → a < n →
      D a * (n - a).factorial ≤ D ((n + 1) / 2) * (n - (n + 1) / 2).factorial := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a ha_lo ha_hi
    set a₀ := (n + 1) / 2 with ha₀_def
    by_cases ha13 : a ≤ 13
    · have ha₀13 : a₀ ≤ 13 := by omega
      rw [D_of_le a ha13, D_of_le a₀ ha₀13]
      have hpow : a - 3 = (a₀ - 3) + (a - a₀) := by omega
      have hsub : n - a = (n - a₀) - (a - a₀) := by omega
      have hbase := pow_four_mul_factorial_le (n - a₀) (by omega) (a - a₀) (by omega)
      rw [← hsub] at hbase
      rw [hpow, pow_add]
      calc
        6 * (4 ^ (a₀ - 3) * 4 ^ (a - a₀)) * (n - a).factorial
            = (6 * 4 ^ (a₀ - 3)) * (4 ^ (a - a₀) * (n - a).factorial) := by ring
        _ ≤ (6 * 4 ^ (a₀ - 3)) * (n - a₀).factorial := Nat.mul_le_mul_left _ hbase
    · have ha14 : 14 ≤ a := by omega
      rw [D_of_ge a ha14]
      set b := (a + 1) / 2 with hb_def
      by_cases hba₀ : b = a₀
      · have hna : n - a = 1 := by omega
        have hna₀ : n - a₀ = a₀ := by omega
        have ha2 : a / 2 = a₀ - 1 := by omega
        have hfac : a₀.factorial = a₀ * (a₀ - 1).factorial := by
          have h := Nat.factorial_succ (a₀ - 1)
          have heq : a₀ - 1 + 1 = a₀ := by omega
          rwa [heq] at h
        rw [hba₀, hna, hna₀, ha2, hfac]
        simp only [Nat.factorial_one, mul_one]
        calc
          4 * (a₀ - 1).factorial * D a₀
              = 4 * ((a₀ - 1).factorial * D a₀) := by ring
          _ ≤ a₀ * ((a₀ - 1).factorial * D a₀) := Nat.mul_le_mul_right _ (by omega)
          _ = D a₀ * (a₀ * (a₀ - 1).factorial) := by ring
      · have hb_lt : b < a₀ := by omega
        have h4D : 4 * (a₀ - b).factorial * D b ≤ D a₀ := by
          by_cases ha₀13 : a₀ ≤ 13
          · have hb13 : b ≤ 13 := by omega
            rw [D_of_le b hb13, D_of_le a₀ ha₀13]
            have h4f := four_mul_factorial_le_pow_four (a₀ - b) (by omega) (by omega)
            have hexp : a₀ - 3 = (a₀ - b) + (b - 3) := by omega
            rw [hexp, pow_add]
            calc
              4 * (a₀ - b).factorial * (6 * 4 ^ (b - 3))
                  ≤ 4 ^ (a₀ - b) * (6 * 4 ^ (b - 3)) := Nat.mul_le_mul_right _ h4f
              _ = 6 * (4 ^ (a₀ - b) * 4 ^ (b - 3)) := by ring
          · have ha₀14 : 14 ≤ a₀ := by omega
            have hih := ih a₀ (by omega) ha₀14 b (by omega) hb_lt
            rw [D_of_ge a₀ ha₀14]
            have hsub : a₀ - (a₀ + 1) / 2 = a₀ / 2 := by omega
            rw [hsub] at hih
            calc
              4 * (a₀ - b).factorial * D b
                  = 4 * (D b * (a₀ - b).factorial) := by ring
              _ ≤ 4 * (D ((a₀ + 1) / 2) * (a₀ / 2).factorial) := Nat.mul_le_mul_left 4 hih
              _ = 4 * (a₀ / 2).factorial * D ((a₀ + 1) / 2) := by ring
        have hfac :
            (a / 2).factorial * (n - a).factorial ≤
              (a₀ - b).factorial * (n - a₀).factorial :=
          factorial_mul_le_of_sum_eq (by omega) (by omega) (by omega)
        calc
          4 * (a / 2).factorial * D b * (n - a).factorial
              = 4 * ((a / 2).factorial * (n - a).factorial) * D b := by ring
          _ ≤ 4 * ((a₀ - b).factorial * (n - a₀).factorial) * D b :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hfac)
          _ = (4 * (a₀ - b).factorial * D b) * (n - a₀).factorial := by ring
          _ ≤ D a₀ * (n - a₀).factorial := Nat.mul_le_mul_right _ h4D

private lemma term_eq_div (n a : ℕ) (ha : a ≤ n) :
    (1 / 4 : ℚ) * (n.choose a : ℚ) * closedForm a =
      (n.factorial : ℚ) / ((4 * (D a * (n - a).factorial) : ℕ) : ℚ) := by
  rw [closedForm_eq_div_D a]
  have hch_nat := Nat.choose_mul_factorial_mul_factorial ha
  have hch : (n.choose a : ℚ) * (a.factorial : ℚ) * ((n - a).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hch_nat
  have ha_ne : (a.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hna_ne : ((n - a).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
  have hD_ne : (D a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (D_pos a))
  push_cast
  field_simp [ha_ne, hna_ne, hD_ne]
  linarith [hch]

private lemma f_of_lt_four (n : ℕ) (h : n < 4) : f n = 1 := by
  rw [f]
  exact dif_neg (by omega)

private lemma f_eq_closedForm : ∀ n : ℕ, 3 ≤ n → f n = closedForm n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn3
    by_cases hn4 : n < 4
    · have hn_eq : n = 3 := by omega
      subst hn_eq
      rw [f_of_lt_four 3 (by omega), closedForm_eq_div_D, D_of_le 3 (by omega)]
      norm_num [Nat.factorial]
    · have hn4' : 4 ≤ n := by omega
      by_cases hne4 : n = 4
      · subst hne4
        rw [f, dif_pos hn4']
        rw [closedForm_eq_div_D, D_of_le 4 (by omega)]
        have hcf4 : ((Nat.factorial 4 : ℕ) : ℚ) / ((6 * 4 ^ (4 - 3) : ℕ) : ℚ) = 1 := by
          norm_num [Nat.factorial]
        rw [hcf4]
        apply le_antisymm
        · have hmem : (⟨3, Finset.mem_Ico.mpr (by omega)⟩ : {x // x ∈ Finset.Ico ((4 + 1) / 2) 4}) ∈
              (Finset.Ico ((4 + 1) / 2) 4).attach := Finset.mem_attach _ _
          calc
            _ ≤ (1 / 4 : ℚ) * ((4 : ℕ).choose 3 : ℚ) * f 3 := Finset.inf'_le _ hmem
            _ = 1 := by
              rw [f_of_lt_four 3 (by omega)]
              norm_num [Nat.choose]
        · apply Finset.le_inf'
          rintro ⟨a, ha⟩ _
          have ha_bounds := Finset.mem_Ico.mp ha
          have ha_cases : a = 2 ∨ a = 3 := by omega
          rcases ha_cases with rfl | rfl
          · rw [f_of_lt_four 2 (by omega)]
            norm_num [Nat.choose]
          · rw [f_of_lt_four 3 (by omega)]
            norm_num [Nat.choose]
      · have hn5 : 5 ≤ n := by omega
        rw [f, dif_pos hn4']
        by_cases hn13 : n ≤ 13
        · apply le_antisymm
          · have hmem : (⟨n - 1, Finset.mem_Ico.mpr (by omega)⟩ :
                {x // x ∈ Finset.Ico ((n + 1) / 2) n}) ∈
                (Finset.Ico ((n + 1) / 2) n).attach := Finset.mem_attach _ _
            have hle := Finset.inf'_le
              (fun a : {x // x ∈ Finset.Ico ((n + 1) / 2) n} =>
                (1 / 4 : ℚ) * (n.choose a.1 : ℚ) * f a.1) hmem
            rw [ih (n - 1) (by omega) (by omega), term_eq_div n (n - 1) (by omega)] at hle
            rw [closedForm_eq_div_D n]
            have hDn : 4 * (D (n - 1) * (n - (n - 1)).factorial) = D n := by
              rw [D_of_le (n - 1) (by omega), D_of_le n hn13]
              have hsub1 : n - (n - 1) = 1 := by omega
              have hexp : n - 3 = (n - 1 - 3) + 1 := by omega
              rw [hsub1, Nat.factorial_one, hexp, pow_succ]
              ring
            rwa [hDn] at hle
          · apply Finset.le_inf'
            rintro ⟨a, ha⟩ _
            have ha_bounds := Finset.mem_Ico.mp ha
            rw [ih a ha_bounds.2 (by omega), term_eq_div n a (by omega), closedForm_eq_div_D n]
            have hle_nat : 4 * (D a * (n - a).factorial) ≤ D n := by
              rw [D_of_le a (by omega), D_of_le n hn13]
              have hfac := factorial_le_pow_four_pred (n - a) (by omega) (by omega)
              have hexp : n - 3 = (a - 3) + (n - a - 1) + 1 := by omega
              rw [hexp, pow_succ, pow_add]
              calc
                4 * (6 * 4 ^ (a - 3) * (n - a).factorial)
                    ≤ 4 * (6 * 4 ^ (a - 3) * 4 ^ (n - a - 1)) :=
                    Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hfac)
                _ = 6 * (4 ^ (a - 3) * 4 ^ (n - a - 1) * 4) := by ring
            have hpos_lhs : (0 : ℚ) < ((4 * (D a * (n - a).factorial) : ℕ) : ℚ) := by
              exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos (D_pos a) (Nat.factorial_pos _))
            exact div_le_div_of_nonneg_left (by positivity) hpos_lhs (by exact_mod_cast hle_nat)
        · have hn14 : 14 ≤ n := by omega
          set a₀ := (n + 1) / 2 with ha₀_def
          have hDn : 4 * (D a₀ * (n - a₀).factorial) = D n := by
            rw [D_of_ge n hn14]
            have hsub : n - a₀ = n / 2 := by omega
            rw [hsub]
            ring
          apply le_antisymm
          · have hmem : (⟨a₀, Finset.mem_Ico.mpr (by omega)⟩ :
                {x // x ∈ Finset.Ico ((n + 1) / 2) n}) ∈
                (Finset.Ico ((n + 1) / 2) n).attach := Finset.mem_attach _ _
            have hle := Finset.inf'_le
              (fun a : {x // x ∈ Finset.Ico ((n + 1) / 2) n} =>
                (1 / 4 : ℚ) * (n.choose a.1 : ℚ) * f a.1) hmem
            rw [ih a₀ (by omega) (by omega), term_eq_div n a₀ (by omega), hDn] at hle
            rwa [closedForm_eq_div_D n]
          · apply Finset.le_inf'
            rintro ⟨a, ha⟩ _
            have ha_bounds := Finset.mem_Ico.mp ha
            rw [ih a ha_bounds.2 (by omega), term_eq_div n a (by omega), closedForm_eq_div_D n]
            have hle_nat : 4 * (D a * (n - a).factorial) ≤ D n := by
              rw [← hDn]
              exact Nat.mul_le_mul_left 4 (D_mul_factorial_le n hn14 a ha_bounds.1 ha_bounds.2)
            have hpos_lhs : (0 : ℚ) < ((4 * (D a * (n - a).factorial) : ℕ) : ℚ) := by
              exact_mod_cast Nat.mul_pos (by omega) (Nat.mul_pos (D_pos a) (Nat.factorial_pos _))
            exact div_le_div_of_nonneg_left (by positivity) hpos_lhs (by exact_mod_cast hle_nat)

end MO350824Proof

theorem OMA.solution : type_of% @OMA.S_mo_350824.main :=
  MO350824Proof.f_eq_closedForm
