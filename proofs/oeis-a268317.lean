import OMAStatements.S_oeis_a268317
import Mathlib

namespace OMA.OeisA268317

open Finset

lemma fib_coprime (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.fib_add_two]
    dsimp [Nat.Coprime] at ih ⊢
    rw [Nat.gcd_add_self_right, Nat.gcd_comm]
    exact ih

lemma onDiagonal_iff {n i j : ℕ} (hn : 1 ≤ n) :
    OMA.S_oeis_a268317.OnDiagonal n i j ↔
      Nat.fib (n + 1) * i < Nat.fib n * (j + 1) ∧
      Nat.fib n * j < Nat.fib (n + 1) * (i + 1) := by
  have hp0 : 0 < Nat.fib n := Nat.fib_pos.mpr hn
  have hq0 : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
  have hpR : (0 : ℝ) < (Nat.fib n : ℝ) := by exact_mod_cast hp0
  have hqR : (0 : ℝ) < (Nat.fib (n + 1) : ℝ) := by exact_mod_cast hq0
  constructor
  · rintro ⟨x, y, hix, hxi, hjy, hyj, hxy⟩
    have h1 : (Nat.fib (n + 1) : ℝ) * i < (Nat.fib n : ℝ) * (j + 1) := by nlinarith
    have h2 : (Nat.fib n : ℝ) * j < (Nat.fib (n + 1) : ℝ) * (i + 1) := by nlinarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    have h1R : (Nat.fib (n + 1) : ℝ) * i < (Nat.fib n : ℝ) * (j + 1) := by exact_mod_cast h1
    have h2R : (Nat.fib n : ℝ) * j < (Nat.fib (n + 1) : ℝ) * (i + 1) := by exact_mod_cast h2
    let a : ℝ := max ((Nat.fib (n + 1) : ℝ) * i) ((Nat.fib n : ℝ) * j)
    let b : ℝ := min ((Nat.fib (n + 1) : ℝ) * (i + 1)) ((Nat.fib n : ℝ) * (j + 1))
    have hab : a < b := by
      refine lt_min (max_lt (by nlinarith) h2R) (max_lt h1R (by nlinarith))
    let t : ℝ := (a + b) / 2
    have hat : a < t := by dsimp [t]; linarith
    have htb : t < b := by dsimp [t]; linarith
    have ht1 : (Nat.fib (n + 1) : ℝ) * i < t := (le_max_left _ _).trans_lt hat
    have ht2 : t < (Nat.fib (n + 1) : ℝ) * (i + 1) := htb.trans_le (min_le_left _ _)
    have ht3 : (Nat.fib n : ℝ) * j < t := (le_max_right _ _).trans_lt hat
    have ht4 : t < (Nat.fib n : ℝ) * (j + 1) := htb.trans_le (min_le_right _ _)
    refine ⟨t / Nat.fib (n + 1), t / Nat.fib n, ?_, ?_, ?_, ?_, ?_⟩
    · exact (lt_div_iff₀ hqR).mpr (by linarith)
    · exact (div_lt_iff₀ hqR).mpr (by linarith)
    · exact (lt_div_iff₀ hpR).mpr (by linarith)
    · exact (div_lt_iff₀ hpR).mpr (by linarith)
    · field_simp

lemma sum_sub_telescope {f : ℕ → ℕ} (hmono : ∀ i, f i ≤ f (i + 1)) (m : ℕ) :
    ∑ i ∈ range m, (f (i + 1) - f i) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have h0m : f 0 ≤ f m := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk => exact ihk.trans (hmono k)
    have hmk := hmono m
    omega

lemma diag_count {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range (Nat.fib n), ∑ j ∈ range (Nat.fib (n + 1)), OMA.S_oeis_a268317.cell n i j =
      Nat.fib n + Nat.fib (n + 1) - 1 := by
  classical
  set p := Nat.fib n
  set q := Nat.fib (n + 1)
  have hp0 : 0 < p := Nat.fib_pos.mpr hn
  have hq0 : 0 < q := Nat.fib_pos.mpr (Nat.succ_pos n)
  have hcop : Nat.Coprime p q := fib_coprime n
  let f : ℕ → ℕ := fun k => (q * k) / p
  have hf_mono : ∀ k, f k ≤ f (k + 1) := fun k =>
    Nat.div_le_div_right (Nat.mul_le_mul_left q (Nat.le_succ k))
  have hf_zero : f 0 = 0 := by simp [f]
  have hf_p : f p = q := by simp [f, Nat.mul_div_left q hp0]
  have hcol : ∀ i ∈ range p,
      (∑ j ∈ range q, OMA.S_oeis_a268317.cell n i j) =
        if i + 1 < p then (f (i + 1) - f i) + 1 else f p - f (p - 1) := by
    intro i hi
    rw [mem_range] at hi
    have hsum_filt : (∑ j ∈ range q, OMA.S_oeis_a268317.cell n i j) =
        ((range q).filter (OMA.S_oeis_a268317.OnDiagonal n i)).card := by
      simp [OMA.S_oeis_a268317.cell, sum_boole]
    rw [hsum_filt]
    split_ifs with hip
    · have hflt : (range q).filter (OMA.S_oeis_a268317.OnDiagonal n i) = Icc (f i) (f (i + 1)) := by
        ext j
        simp only [mem_filter, mem_range, mem_Icc, onDiagonal_iff hn]
        constructor
        · rintro ⟨_, h1, h2⟩
          exact ⟨Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith)),
            Nat.le_div_iff_mul_le hp0 |>.mpr (le_of_lt (by linarith))⟩
        · rintro ⟨hj1, hj2⟩
          have hltq : j < q := by
            have hqm : q * (i + 1) < q * p := Nat.mul_lt_mul_of_pos_left hip hq0
            have hf_lt : f (i + 1) < q := Nat.div_lt_of_lt_mul (by linarith)
            omega
          have h1 : q * i < p * (j + 1) := by
            have hd := Nat.lt_mul_div_succ (q * i) hp0
            exact lt_of_lt_of_le hd (Nat.mul_le_mul_left p (Nat.succ_le_succ hj1))
          have h2 : p * j < q * (i + 1) := by
            have hle : p * j ≤ q * (i + 1) := by
              calc p * j ≤ p * f (i + 1) := Nat.mul_le_mul_left p hj2
              _ ≤ q * (i + 1) := Nat.mul_div_le (q * (i + 1)) p
            refine lt_of_le_of_ne hle fun heq => ?_
            have hdvd : p ∣ q * (i + 1) := ⟨j, heq.symm⟩
            have hdvd2 : p ∣ i + 1 := hcop.dvd_of_dvd_mul_left hdvd
            have hle_i : p ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hdvd2
            omega
          exact ⟨hltq, h1, h2⟩
      rw [hflt, Nat.card_Icc]
      have hm := hf_mono i
      omega
    · have hip_eq : i = p - 1 := by omega
      subst hip_eq
      have hflt : (range q).filter (OMA.S_oeis_a268317.OnDiagonal n (p - 1)) =
          Ico (f (p - 1)) (f p) := by
        ext j
        simp only [mem_filter, mem_range, mem_Ico, onDiagonal_iff hn, hf_p]
        constructor
        · rintro ⟨hjq, h1, _⟩
          exact ⟨Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith)), hjq⟩
        · rintro ⟨hj1, hjq⟩
          have h1 : q * (p - 1) < p * (j + 1) := by
            have hd := Nat.lt_mul_div_succ (q * (p - 1)) hp0
            exact lt_of_lt_of_le hd (Nat.mul_le_mul_left p (Nat.succ_le_succ hj1))
          have h2 : p * j < q * (p - 1 + 1) := by
            rw [Nat.sub_add_cancel hp0, Nat.mul_comm q p]
            exact Nat.mul_lt_mul_of_pos_left hjq hp0
          exact ⟨hjq, h1, h2⟩
      rw [hflt, Nat.card_Ico]
  rw [sum_congr rfl hcol]
  let g : ℕ → ℕ := fun i => if i + 1 < p then (f (i + 1) - f i) + 1 else f p - f (p - 1)
  change ∑ i ∈ range p, g i = p + q - 1
  have hsplit : ∑ i ∈ range p, g i = (∑ i ∈ range (p - 1), g i) + g (p - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hp0]
    exact sum_range_succ g (p - 1)
  have hsub1 : ∑ i ∈ range (p - 1), g i = ∑ i ∈ range (p - 1), ((f (i + 1) - f i) + 1) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    dsimp [g]
    rw [if_pos (by omega)]
  have hg_last : g (p - 1) = f p - f (p - 1) := by
    dsimp [g]
    rw [if_neg (by omega)]
  rw [hsplit, hsub1, hg_last, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one]
  have htel : ∑ i ∈ range (p - 1), (f (i + 1) - f i) + (f p - f (p - 1)) =
      ∑ i ∈ range p, (f (i + 1) - f i) := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp0).symm
    conv_rhs => rw [hp_eq, sum_range_succ]
    rw [← hp_eq]
  have htel2 := sum_sub_telescope hf_mono p
  rw [hf_zero, hf_p, Nat.sub_zero] at htel2
  omega

lemma voids_formula (n : ℕ) :
    OMA.S_oeis_a268317.voids n = (Nat.fib n - 1) * (Nat.fib (n + 1) - 1) := by
  classical
  cases n with
  | zero =>
    simp [OMA.S_oeis_a268317.voids]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    set p := Nat.fib (m + 1)
    set q := Nat.fib (m + 2)
    have hp0 : 0 < p := Nat.fib_pos.mpr hn
    have hq0 : 0 < q := Nat.fib_pos.mpr (Nat.succ_pos _)
    have hcell_le : ∀ i j, OMA.S_oeis_a268317.cell (m + 1) i j ≤ 1 := by
      intro i j; dsimp [OMA.S_oeis_a268317.cell]; split_ifs <;> omega
    have hadd : OMA.S_oeis_a268317.voids (m + 1) +
        ∑ i ∈ range p, ∑ j ∈ range q, OMA.S_oeis_a268317.cell (m + 1) i j = p * q := by
      dsimp [OMA.S_oeis_a268317.voids]
      rw [← sum_add_distrib]
      trans ∑ i ∈ range p, ∑ j ∈ range q, (1 : ℕ)
      · refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        have := hcell_le i j
        omega
      · simp [sum_const, smul_eq_mul]
    rw [diag_count hn] at hadd
    change OMA.S_oeis_a268317.voids (m + 1) + (p + q - 1) = p * q at hadd
    have hmul : (p - 1) * (q - 1) + (p + q - 1) = p * q := by
      zify [hp0, hq0, show 1 ≤ p + q by omega]
      ring
    omega

lemma T_sum_eq (n : ℕ) :
    ∑ k ∈ Icc 1 (Nat.fib n), OMA.S_oeis_a268317.T n k = OMA.S_oeis_a268317.A000071 (n + 2) := by
  cases n with
  | zero =>
    simp [OMA.S_oeis_a268317.A000071]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hrew : (∑ i ∈ range (Nat.fib (m + 1)), OMA.S_oeis_a268317.T (m + 1) (1 + i)) =
        ∑ i ∈ range (Nat.fib (m + 1)), ∑ j ∈ range (Nat.fib (m + 2)), OMA.S_oeis_a268317.cell (m + 1) i j := by
      refine sum_congr rfl fun i _ => ?_
      simp [OMA.S_oeis_a268317.T]
    rw [hrew, diag_count hn, OMA.S_oeis_a268317.A000071]
    rw [show m + 1 + 2 = (m + 1) + 2 from rfl, Nat.fib_add_two (n := m + 1)]

lemma R_sum_eq (n : ℕ) :
    ∑ k ∈ Icc 1 (Nat.fib (n + 1)), OMA.S_oeis_a268317.R n k = OMA.S_oeis_a268317.A000071 (n + 2) := by
  cases n with
  | zero =>
    simp [OMA.S_oeis_a268317.R, OMA.S_oeis_a268317.A000071]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    have hrew : (∑ j ∈ range (Nat.fib (m + 2)), OMA.S_oeis_a268317.R (m + 1) (1 + j)) =
        ∑ j ∈ range (Nat.fib (m + 2)), ∑ i ∈ range (Nat.fib (m + 1)), OMA.S_oeis_a268317.cell (m + 1) i j := by
      refine sum_congr rfl fun j _ => ?_
      simp [OMA.S_oeis_a268317.R]
    rw [hrew, sum_comm, diag_count hn, OMA.S_oeis_a268317.A000071]
    rw [show m + 1 + 2 = (m + 1) + 2 from rfl, Nat.fib_add_two (n := m + 1)]

lemma voids_diff_eq (n : ℕ) :
    (OMA.S_oeis_a268317.voids (n + 1) : ℚ) / 2 - (OMA.S_oeis_a268317.voids n : ℚ) / 2 =
      (OMA.S_oeis_a268317.A191797 (n + 1) : ℚ) := by
  rw [voids_formula n, voids_formula (n + 1), OMA.S_oeis_a268317.A191797, Nat.fib_add_two]
  cases n with
  | zero =>
    simp
  | succ m =>
    set p := Nat.fib (m + 1)
    set q := Nat.fib (m + 2)
    have hp0 : 1 ≤ p := Nat.fib_pos.mpr (Nat.succ_pos m)
    have hq0 : 1 ≤ q := Nat.fib_pos.mpr (Nat.succ_pos _)
    have h2c : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have hv_int : ((q - 1 : ℕ) : ℚ) * ((p + q - 1 : ℕ) : ℚ) -
        ((p - 1 : ℕ) : ℚ) * ((q - 1 : ℕ) : ℚ) = (q : ℚ) * ((q - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hp0, Nat.cast_sub hq0, Nat.cast_sub (by omega : 1 ≤ p + q), Nat.cast_add]
      ring
    have h2cQ : (2 : ℚ) * ((q.choose 2 : ℕ) : ℚ) = (q : ℚ) * ((q - 1 : ℕ) : ℚ) := by
      exact_mod_cast h2c
    push_cast
    linarith

end OMA.OeisA268317

theorem OMA.solution : type_of% @OMA.S_oeis_a268317.main :=
  ⟨OMA.OeisA268317.T_sum_eq, OMA.OeisA268317.R_sum_eq, OMA.OeisA268317.voids_diff_eq⟩
