import OMAStatements.S_mo_374999
import Mathlib

namespace OMA.S_mo_374999_Proof

open OMA.S_mo_374999

private noncomputable def pSeq (τ : ℝ) (n : ℕ) : ℤ := (convergent τ n).1
private noncomputable def qSeq (τ : ℝ) (n : ℕ) : ℕ := (convergent τ n).2
private noncomputable def aSeq (τ : ℝ) (n : ℕ) : ℕ := 1 + ⌈(qSeq τ (n + 1) : ℝ) ^ (τ - 2)⌉₊

private lemma pSeq_zero (τ : ℝ) : pSeq τ 0 = 0 := rfl
private lemma qSeq_zero (τ : ℝ) : qSeq τ 0 = 1 := rfl
private lemma pSeq_one (τ : ℝ) : pSeq τ 1 = 1 := rfl
private lemma qSeq_one (τ : ℝ) : qSeq τ 1 = 2 := rfl

private lemma pSeq_succ_succ (τ : ℝ) (n : ℕ) :
    pSeq τ (n + 2) = (aSeq τ n : ℤ) * pSeq τ (n + 1) + pSeq τ n := rfl

private lemma qSeq_succ_succ (τ : ℝ) (n : ℕ) :
    qSeq τ (n + 2) = aSeq τ n * qSeq τ (n + 1) + qSeq τ n := rfl

private lemma fraction_eq (τ : ℝ) (n : ℕ) :
    fraction τ n = (pSeq τ n : ℝ) / (qSeq τ n : ℝ) := rfl

private lemma aSeq_pos (τ : ℝ) (n : ℕ) : 1 ≤ aSeq τ n := by
  unfold aSeq
  omega

private lemma qSeq_pos (τ : ℝ) : ∀ n, 0 < qSeq τ n
  | 0 => by simp [qSeq_zero]
  | 1 => by simp [qSeq_one]
  | n + 2 => by
    rw [qSeq_succ_succ]
    have h1 := aSeq_pos τ n
    have h2 := qSeq_pos τ (n + 1)
    have h3 := qSeq_pos τ n
    nlinarith

private lemma qSeq_lt_succ (τ : ℝ) : ∀ n, qSeq τ n < qSeq τ (n + 1)
  | 0 => by simp [qSeq_zero, qSeq_one]
  | n + 1 => by
    rw [qSeq_succ_succ]
    have h1 := aSeq_pos τ n
    have h2 := qSeq_pos τ n
    have h3 := qSeq_pos τ (n + 1)
    nlinarith

private lemma lt_qSeq (τ : ℝ) : ∀ n, n < qSeq τ n
  | 0 => by simp [qSeq_zero]
  | n + 1 => lt_of_le_of_lt (lt_qSeq τ n) (qSeq_lt_succ τ n)

private lemma qSeq_pos_real (τ : ℝ) (n : ℕ) : (0 : ℝ) < (qSeq τ n : ℝ) :=
  Nat.cast_pos.mpr (qSeq_pos τ n)

private lemma qSeq_ne_zero_real (τ : ℝ) (n : ℕ) : (qSeq τ n : ℝ) ≠ 0 :=
  ne_of_gt (qSeq_pos_real τ n)

private lemma det_convergent (τ : ℝ) : ∀ n,
    pSeq τ (n + 1) * (qSeq τ n : ℤ) - pSeq τ n * (qSeq τ (n + 1) : ℤ) = (-1 : ℤ) ^ n
  | 0 => by simp [pSeq_zero, qSeq_zero, pSeq_one, qSeq_one]
  | n + 1 => by
    have ih := det_convergent τ n
    rw [pSeq_succ_succ, qSeq_succ_succ]
    push_cast
    calc ((aSeq τ n : ℤ) * pSeq τ (n + 1) + pSeq τ n) * (qSeq τ (n + 1) : ℤ) -
          pSeq τ (n + 1) * ((aSeq τ n : ℤ) * (qSeq τ (n + 1) : ℤ) + (qSeq τ n : ℤ))
        = -(pSeq τ (n + 1) * (qSeq τ n : ℤ) - pSeq τ n * (qSeq τ (n + 1) : ℤ)) := by ring
      _ = -((-1 : ℤ) ^ n) := by rw [ih]
      _ = (-1 : ℤ) ^ (n + 1) := by rw [pow_succ]; ring

private lemma fraction_sub_succ (τ : ℝ) (n : ℕ) :
    fraction τ (n + 1) - fraction τ n =
      ((-1 : ℝ) ^ n) / ((qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ)) := by
  rw [fraction_eq, fraction_eq]
  have hq0 := qSeq_ne_zero_real τ n
  have hq1 := qSeq_ne_zero_real τ (n + 1)
  have hdet : (pSeq τ (n + 1) : ℝ) * (qSeq τ n : ℝ) - (pSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ) =
      (-1 : ℝ) ^ n := by
    have hd := congrArg (Int.cast (R := ℝ)) (det_convergent τ n)
    simpa using hd
  field_simp [hq0, hq1]
  linarith

private lemma fraction_sub_two (τ : ℝ) (n : ℕ) :
    fraction τ (n + 2) - fraction τ n =
      ((-1 : ℝ) ^ n * (aSeq τ n : ℝ)) / ((qSeq τ n : ℝ) * (qSeq τ (n + 2) : ℝ)) := by
  have h1 := fraction_sub_succ τ (n + 1)
  have h2 := fraction_sub_succ τ n
  have hq0 := qSeq_ne_zero_real τ n
  have hq1 := qSeq_ne_zero_real τ (n + 1)
  have hq2 := qSeq_ne_zero_real τ (n + 2)
  have hrec : (qSeq τ (n + 2) : ℝ) = (aSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ) + (qSeq τ n : ℝ) := by
    exact_mod_cast qSeq_succ_succ τ n
  have hsum : fraction τ (n + 2) - fraction τ n =
      (fraction τ (n + 2) - fraction τ (n + 1)) + (fraction τ (n + 1) - fraction τ n) := by ring
  rw [hsum, h1, h2]
  field_simp [hq0, hq1, hq2]
  rw [pow_succ, hrec]
  ring

private lemma fraction_even_lt_odd (τ : ℝ) (k : ℕ) :
    fraction τ (2 * k) < fraction τ (2 * k + 1) := by
  have h := fraction_sub_succ τ (2 * k)
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  rw [hpow] at h
  have hpos : (0 : ℝ) < 1 / ((qSeq τ (2 * k) : ℝ) * (qSeq τ (2 * k + 1) : ℝ)) :=
    div_pos one_pos (mul_pos (qSeq_pos_real τ _) (qSeq_pos_real τ _))
  linarith

private lemma fraction_even_succ_lt_odd (τ : ℝ) (k : ℕ) :
    fraction τ (2 * k + 2) < fraction τ (2 * k + 1) := by
  have h := fraction_sub_succ τ (2 * k + 1)
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hpow] at h
  have hneg : (-1 : ℝ) / ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 2) : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (mul_pos (qSeq_pos_real τ _) (qSeq_pos_real τ _))
  linarith

private lemma fraction_even_strictMono (τ : ℝ) (k : ℕ) :
    fraction τ (2 * k) < fraction τ (2 * (k + 1)) := by
  have h := fraction_sub_two τ (2 * k)
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
  rw [hpow, one_mul] at h
  have ha : (0 : ℝ) < (aSeq τ (2 * k) : ℝ) := Nat.cast_pos.mpr (by have := aSeq_pos τ (2 * k); omega)
  have hpos : (0 : ℝ) < (aSeq τ (2 * k) : ℝ) / ((qSeq τ (2 * k) : ℝ) * (qSeq τ (2 * k + 2) : ℝ)) :=
    div_pos ha (mul_pos (qSeq_pos_real τ _) (qSeq_pos_real τ _))
  have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h2]
  linarith

private lemma fraction_odd_strictAnti (τ : ℝ) (k : ℕ) :
    fraction τ (2 * (k + 1) + 1) < fraction τ (2 * k + 1) := by
  have h := fraction_sub_two τ (2 * k + 1)
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
  rw [hpow] at h
  have ha : (0 : ℝ) < (aSeq τ (2 * k + 1) : ℝ) :=
    Nat.cast_pos.mpr (by have := aSeq_pos τ (2 * k + 1); omega)
  have hneg : (-1 * (aSeq τ (2 * k + 1) : ℝ)) /
      ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 3) : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (mul_pos (qSeq_pos_real τ _) (qSeq_pos_real τ _))
  have h2 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  rw [h2]
  linarith

private lemma fraction_even_mono (τ : ℝ) : Monotone (fun k => fraction τ (2 * k)) :=
  monotone_nat_of_le_succ fun k => le_of_lt (fraction_even_strictMono τ k)

private lemma fraction_odd_anti (τ : ℝ) : Antitone (fun k => fraction τ (2 * k + 1)) :=
  antitone_nat_of_succ_le fun k => le_of_lt (fraction_odd_strictAnti τ k)

private lemma fraction_even_lt_odd_all (τ : ℝ) (j k : ℕ) :
    fraction τ (2 * j) < fraction τ (2 * k + 1) := by
  let m := max j k
  have h1 : fraction τ (2 * j) ≤ fraction τ (2 * m) := fraction_even_mono τ (le_max_left j k)
  have h2 : fraction τ (2 * m) < fraction τ (2 * m + 1) := fraction_even_lt_odd τ m
  have h3 : fraction τ (2 * m + 1) ≤ fraction τ (2 * k + 1) := fraction_odd_anti τ (le_max_right j k)
  linarith

private lemma min_fraction_eq (τ : ℝ) (n : ℕ) :
    ∃ k : ℕ, min (fraction τ n) (fraction τ (n + 1)) = fraction τ (2 * k) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, ?_⟩
    have h2 : k + k = 2 * k := by omega
    rw [h2]
    exact min_eq_left (le_of_lt (fraction_even_lt_odd τ k))
  · refine ⟨k + 1, ?_⟩
    have h2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, h3]
    exact min_eq_right (le_of_lt (fraction_even_succ_lt_odd τ k))

private lemma fraction_even_lt_constructed (τ : ℝ) (k : ℕ) :
    fraction τ (2 * k) < constructed τ := by
  unfold constructed
  have hbdd : BddAbove (Set.range fun n => min (fraction τ n) (fraction τ (n + 1))) := by
    refine ⟨fraction τ 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases min_fraction_eq τ n with ⟨j, hj⟩
    rw [hj]
    exact le_of_lt (fraction_even_lt_odd_all τ j 0)
  have hmem : fraction τ (2 * (k + 1)) ∈
      Set.range fun n => min (fraction τ n) (fraction τ (n + 1)) := by
    refine ⟨2 * (k + 1), ?_⟩
    exact min_eq_left (le_of_lt (fraction_even_lt_odd τ (k + 1)))
  exact lt_of_lt_of_le (fraction_even_strictMono τ k) (le_csSup hbdd hmem)

private lemma constructed_lt_fraction_odd (τ : ℝ) (k : ℕ) :
    constructed τ < fraction τ (2 * k + 1) := by
  unfold constructed
  have hne : (Set.range fun n => min (fraction τ n) (fraction τ (n + 1))).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  have hle : sSup (Set.range fun n => min (fraction τ n) (fraction τ (n + 1))) ≤
      fraction τ (2 * (k + 1) + 1) := by
    apply csSup_le hne
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases min_fraction_eq τ n with ⟨j, hj⟩
    rw [hj]
    exact le_of_lt (fraction_even_lt_odd_all τ j (k + 1))
  exact lt_of_le_of_lt hle (fraction_odd_strictAnti τ k)

private lemma abs_constructed_sub_fraction_lt (τ : ℝ) (n : ℕ) :
    |constructed τ - fraction τ n| < 1 / ((qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ)) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by omega
    rw [h2]
    have hlo := fraction_even_lt_constructed τ k
    have hhi := constructed_lt_fraction_odd τ k
    have hdiff := fraction_sub_succ τ (2 * k)
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow] at hdiff
    rw [abs_of_pos (sub_pos.mpr hlo)]
    linarith
  · have hlo := fraction_even_lt_constructed τ (k + 1)
    have hhi := constructed_lt_fraction_odd τ k
    have hdiff := fraction_sub_succ τ (2 * k + 1)
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hpow] at hdiff
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2] at hlo
    rw [abs_of_neg (sub_neg.mpr hhi)]
    have : -(constructed τ - fraction τ (2 * k + 1)) = fraction τ (2 * k + 1) - constructed τ := by ring
    rw [this]
    have hneg : fraction τ (2 * k + 1) - fraction τ (2 * k + 2) =
        1 / ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 2) : ℝ)) := by
      have : (-1 : ℝ) / ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 2) : ℝ)) =
          -(1 / ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 2) : ℝ))) := by ring
      linarith
    linarith

private lemma abs_constructed_sub_fraction_gt (τ : ℝ) (n : ℕ) :
    1 / (2 * (qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ)) < |constructed τ - fraction τ n| := by
  have hstep : 1 / (2 * (qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ)) <
      (aSeq τ n : ℝ) / ((qSeq τ n : ℝ) * (qSeq τ (n + 2) : ℝ)) := by
    have hq0 := qSeq_pos_real τ n
    have hq1 := qSeq_pos_real τ (n + 1)
    have hq2 := qSeq_pos_real τ (n + 2)
    have ha : (1 : ℝ) ≤ (aSeq τ n : ℝ) := by exact_mod_cast aSeq_pos τ n
    have hlt : (qSeq τ n : ℝ) < (qSeq τ (n + 1) : ℝ) := by exact_mod_cast qSeq_lt_succ τ n
    have hrec : (qSeq τ (n + 2) : ℝ) = (aSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ) + (qSeq τ n : ℝ) := by
      exact_mod_cast qSeq_succ_succ τ n
    have hq2_lt : (qSeq τ (n + 2) : ℝ) < 2 * (aSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ) := by
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2 : k + k = 2 * k := by omega
    rw [h2]
    have hlo := fraction_even_lt_constructed τ (k + 1)
    have hmono := fraction_even_strictMono τ k
    have hdiff := fraction_sub_two τ (2 * k)
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
    rw [hpow, one_mul] at hdiff
    have h3 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h3] at hlo hmono
    rw [abs_of_pos (sub_pos.mpr (lt_trans hmono hlo))]
    have : fraction τ (2 * k + 2) - fraction τ (2 * k) < constructed τ - fraction τ (2 * k) := by
      linarith
    rw [hdiff] at this
    exact lt_trans (h2 ▸ hstep) this
  · have hhi := constructed_lt_fraction_odd τ (k + 1)
    have hanti := fraction_odd_strictAnti τ k
    have hdiff := fraction_sub_two τ (2 * k + 1)
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [hpow] at hdiff
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h3] at hhi hanti
    rw [abs_of_neg (sub_neg.mpr (lt_trans hhi hanti))]
    have h4 : -(constructed τ - fraction τ (2 * k + 1)) =
        fraction τ (2 * k + 1) - constructed τ := by ring
    rw [h4]
    have h5 : fraction τ (2 * k + 1) - fraction τ (2 * k + 3) =
        (aSeq τ (2 * k + 1) : ℝ) / ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 3) : ℝ)) := by
      have : (-1 * (aSeq τ (2 * k + 1) : ℝ)) /
          ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 3) : ℝ)) =
          -((aSeq τ (2 * k + 1) : ℝ) /
            ((qSeq τ (2 * k + 1) : ℝ) * (qSeq τ (2 * k + 3) : ℝ))) := by ring
      linarith
    have h6 : fraction τ (2 * k + 1) - fraction τ (2 * k + 3) <
        fraction τ (2 * k + 1) - constructed τ := by linarith
    rw [h5] at h6
    exact lt_trans hstep h6

private lemma qSeq_succ_gt_rpow (τ : ℝ) (hτ : 2 < τ) (m : ℕ) :
    (qSeq τ (m + 1) : ℝ) ^ (τ - 1) < (qSeq τ (m + 2) : ℝ) := by
  have hrec : (qSeq τ (m + 2) : ℝ) =
      (aSeq τ m : ℝ) * (qSeq τ (m + 1) : ℝ) + (qSeq τ m : ℝ) := by
    exact_mod_cast qSeq_succ_succ τ m
  have ha_ge : (qSeq τ (m + 1) : ℝ) ^ (τ - 2) ≤ (aSeq τ m : ℝ) := by
    unfold aSeq
    push_cast
    have hc : (qSeq τ (m + 1) : ℝ) ^ (τ - 2) ≤ (⌈(qSeq τ (m + 1) : ℝ) ^ (τ - 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    linarith
  have hq0 := qSeq_pos_real τ m
  have hq1 := qSeq_pos_real τ (m + 1)
  have hrpow : (qSeq τ (m + 1) : ℝ) ^ (τ - 1) =
      (qSeq τ (m + 1) : ℝ) ^ (τ - 2) * (qSeq τ (m + 1) : ℝ) := by
    have hexp : τ - 1 = (τ - 2) + 1 := by ring
    rw [hexp, Real.rpow_add_one (ne_of_gt hq1)]
  rw [hrpow, hrec]
  nlinarith

private lemma qSeq_succ_lt_four_rpow (τ : ℝ) (hτ : 2 < τ) : ∀ n : ℕ,
    (qSeq τ (n + 1) : ℝ) < 4 * (qSeq τ n : ℝ) ^ (τ - 1)
  | 0 => by
    rw [qSeq_zero, qSeq_one]
    norm_num
  | m + 1 => by
    have hrec : (qSeq τ (m + 2) : ℝ) =
        (aSeq τ m : ℝ) * (qSeq τ (m + 1) : ℝ) + (qSeq τ m : ℝ) := by
      exact_mod_cast qSeq_succ_succ τ m
    have hq1_ge1 : (1 : ℝ) ≤ (qSeq τ (m + 1) : ℝ) := by
      exact_mod_cast qSeq_pos τ (m + 1)
    have hq1_pos := qSeq_pos_real τ (m + 1)
    have hrpow_ge1 : (1 : ℝ) ≤ (qSeq τ (m + 1) : ℝ) ^ (τ - 2) :=
      Real.one_le_rpow hq1_ge1 (by linarith)
    have ha_lt : (aSeq τ m : ℝ) < (qSeq τ (m + 1) : ℝ) ^ (τ - 2) + 2 := by
      unfold aSeq
      push_cast
      have hc : (⌈(qSeq τ (m + 1) : ℝ) ^ (τ - 2)⌉₊ : ℝ) <
          (qSeq τ (m + 1) : ℝ) ^ (τ - 2) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      linarith
    have hqm_lt : (qSeq τ m : ℝ) < (qSeq τ (m + 1) : ℝ) := by
      exact_mod_cast qSeq_lt_succ τ m
    have hrpow : (qSeq τ (m + 1) : ℝ) ^ (τ - 1) =
        (qSeq τ (m + 1) : ℝ) ^ (τ - 2) * (qSeq τ (m + 1) : ℝ) := by
      have hexp : τ - 1 = (τ - 2) + 1 := by ring
      rw [hexp, Real.rpow_add_one (ne_of_gt hq1_pos)]
    have hq1_le : (qSeq τ (m + 1) : ℝ) ≤ (qSeq τ (m + 1) : ℝ) ^ (τ - 1) := by
      rw [hrpow]
      nlinarith
    rw [hrec]
    nlinarith

private lemma opp_signs_approx (τ : ℝ) (n : ℕ) :
    ((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)) *
      ((qSeq τ (n + 1) : ℝ) * constructed τ - (pSeq τ (n + 1) : ℝ)) < 0 := by
  have h1 : (qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ) =
      (qSeq τ n : ℝ) * (constructed τ - fraction τ n) := by
    rw [fraction_eq]; field_simp [qSeq_ne_zero_real τ n]
  have h2 : (qSeq τ (n + 1) : ℝ) * constructed τ - (pSeq τ (n + 1) : ℝ) =
      (qSeq τ (n + 1) : ℝ) * (constructed τ - fraction τ (n + 1)) := by
    rw [fraction_eq]; field_simp [qSeq_ne_zero_real τ (n + 1)]
  rw [h1, h2]
  have hq0 := qSeq_pos_real τ n
  have hq1 := qSeq_pos_real τ (n + 1)
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hq0 hq1 ⊢
    have hlo := fraction_even_lt_constructed τ k
    have hhi := constructed_lt_fraction_odd τ k
    have ha : 0 < (qSeq τ (2 * k) : ℝ) * (constructed τ - fraction τ (2 * k)) :=
      mul_pos hq0 (sub_pos.mpr hlo)
    have hb : (qSeq τ (2 * k + 1) : ℝ) * (constructed τ - fraction τ (2 * k + 1)) < 0 :=
      mul_neg_of_pos_of_neg hq1 (sub_neg.mpr hhi)
    exact mul_neg_of_pos_of_neg ha hb
  · have hlo := fraction_even_lt_constructed τ (k + 1)
    have hhi := constructed_lt_fraction_odd τ k
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k] at hlo
    have ha : (qSeq τ (2 * k + 1) : ℝ) * (constructed τ - fraction τ (2 * k + 1)) < 0 :=
      mul_neg_of_pos_of_neg hq0 (sub_neg.mpr hhi)
    have hb : 0 < (qSeq τ (2 * k + 2) : ℝ) * (constructed τ - fraction τ (2 * k + 2)) :=
      mul_pos hq1 (sub_pos.mpr hlo)
    exact mul_neg_of_neg_of_pos ha hb

private lemma best_approx_ge (τ : ℝ) (n : ℕ) (p : ℤ) (q : ℕ)
    (hq_pos : 0 < q) (hq_lt : q < qSeq τ (n + 1)) :
    |(qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)| ≤
      |(q : ℝ) * constructed τ - (p : ℝ)| := by
  set s : ℤ := (-1 : ℤ) ^ n
  have hs2 : s * s = 1 := by
    dsimp [s]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  set u : ℤ := s * ((q : ℤ) * pSeq τ (n + 1) - p * (qSeq τ (n + 1) : ℤ))
  set v : ℤ := s * (p * (qSeq τ n : ℤ) - (q : ℤ) * pSeq τ n)
  have hdet := det_convergent τ n
  have hup : u * pSeq τ n + v * pSeq τ (n + 1) = p := by
    calc u * pSeq τ n + v * pSeq τ (n + 1)
        = s * (pSeq τ (n + 1) * (qSeq τ n : ℤ) - pSeq τ n * (qSeq τ (n + 1) : ℤ)) * p := by
          dsimp [u, v]; ring
      _ = s * s * p := by rw [hdet]
      _ = p := by rw [hs2, one_mul]
  have huq : u * (qSeq τ n : ℤ) + v * (qSeq τ (n + 1) : ℤ) = (q : ℤ) := by
    calc u * (qSeq τ n : ℤ) + v * (qSeq τ (n + 1) : ℤ)
        = s * (pSeq τ (n + 1) * (qSeq τ n : ℤ) - pSeq τ n * (qSeq τ (n + 1) : ℤ)) * (q : ℤ) := by
          dsimp [u, v]; ring
      _ = s * s * (q : ℤ) := by rw [hdet]
      _ = (q : ℤ) := by rw [hs2, one_mul]
  have hcomb : (q : ℝ) * constructed τ - (p : ℝ) =
      (u : ℝ) * ((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)) +
      (v : ℝ) * ((qSeq τ (n + 1) : ℝ) * constructed τ - (pSeq τ (n + 1) : ℝ)) := by
    have hupR : (u : ℝ) * (pSeq τ n : ℝ) + (v : ℝ) * (pSeq τ (n + 1) : ℝ) = (p : ℝ) := by
      exact_mod_cast hup
    have huqR : (u : ℝ) * (qSeq τ n : ℝ) + (v : ℝ) * (qSeq τ (n + 1) : ℝ) = (q : ℝ) := by
      exact_mod_cast huq
    rw [← huqR, ← hupR]
    ring
  rw [hcomb]
  set A : ℝ := (u : ℝ) * ((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ))
  set B : ℝ := (v : ℝ) * ((qSeq τ (n + 1) : ℝ) * constructed τ - (pSeq τ (n + 1) : ℝ))
  have hqn_pos : (0 : ℤ) < (qSeq τ n : ℤ) := Nat.cast_pos.mpr (qSeq_pos τ n)
  have hq_posZ : (0 : ℤ) < (q : ℤ) := Nat.cast_pos.mpr hq_pos
  have hq_ltZ : (q : ℤ) < (qSeq τ (n + 1) : ℤ) := Int.ofNat_lt.mpr hq_lt
  by_cases hv : v = 0
  · have hu_pos : 1 ≤ u := by
      have : u * (qSeq τ n : ℤ) = (q : ℤ) := by rw [hv, zero_mul, add_zero] at huq; exact huq
      nlinarith
    have hB0 : B = 0 := by simp [B, hv]
    rw [hB0, add_zero]
    dsimp [A]
    rw [abs_mul]
    have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by
      have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
      rw [abs_of_pos (by linarith)]
      exact this
    nlinarith [abs_nonneg ((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ))]
  · have huv_neg : (u : ℝ) * (v : ℝ) < 0 ∧ (1 : ℝ) ≤ |(u : ℝ)| := by
      rcases lt_or_gt_of_ne hv with hv_lt | hv_gt
      · have hv_le : v ≤ -1 := by omega
        have hu_ge : 1 ≤ u := by nlinarith
        constructor
        · have : (v : ℝ) ≤ -1 := by exact_mod_cast hv_le
          have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
          nlinarith
        · have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_ge
          rw [abs_of_pos (by linarith)]
          exact this
      · have hv_ge : 1 ≤ v := by omega
        have hu_le : u ≤ -1 := by nlinarith
        constructor
        · have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge
          have : (u : ℝ) ≤ -1 := by exact_mod_cast hu_le
          nlinarith
        · have : (u : ℝ) ≤ -1 := by exact_mod_cast hu_le
          rw [abs_of_neg (by linarith)]
          linarith
    have hAB_pos : 0 < A * B := by
      have hmul : A * B = ((u : ℝ) * (v : ℝ)) *
          (((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)) *
            ((qSeq τ (n + 1) : ℝ) * constructed τ - (pSeq τ (n + 1) : ℝ))) := by
        dsimp [A, B]; ring
      rw [hmul]
      exact mul_pos_of_neg_of_neg huv_neg.1 (opp_signs_approx τ n)
    have hA_le_AB : |A| ≤ |A + B| := by
      have hsq : |A| ^ 2 ≤ |A + B| ^ 2 := by
        rw [sq_abs, sq_abs]
        nlinarith
      nlinarith [abs_nonneg A, abs_nonneg (A + B)]
    have hA_ge : |(qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)| ≤ |A| := by
      dsimp [A]
      rw [abs_mul]
      nlinarith [huv_neg.2, abs_nonneg ((qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ))]
    exact le_trans hA_ge hA_le_AB

private lemma main_proof (τ : ℝ) (hτ : 2 < τ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ N : ℕ, ∃ p q : ℤ, (N : ℤ) < q ∧
        |constructed τ - (p : ℝ) / (q : ℝ)| < C * (q : ℝ) ^ (-τ)) ∧
      (∀ p q : ℤ, q ≠ 0 →
        c * |(q : ℝ)| ^ (-τ) < |constructed τ - (p : ℝ) / (q : ℝ)|) := by
  refine ⟨1 / 8, 1, by norm_num, by norm_num, ?_, ?_⟩
  · intro N
    let n : ℕ := N + 1
    refine ⟨pSeq τ n, (qSeq τ n : ℤ), ?_, ?_⟩
    · have hlt := lt_qSeq τ n
      exact_mod_cast (by omega : N < qSeq τ n)
    · rw [one_mul]
      change |constructed τ - fraction τ n| < (qSeq τ n : ℝ) ^ (-τ)
      have hlt1 := abs_constructed_sub_fraction_lt τ n
      have hq1_gt : (qSeq τ n : ℝ) ^ (τ - 1) < (qSeq τ (n + 1) : ℝ) :=
        qSeq_succ_gt_rpow τ hτ N
      have hqn_pos := qSeq_pos_real τ n
      have hqn1_pos := qSeq_pos_real τ (n + 1)
      have hprod : (qSeq τ n : ℝ) ^ τ < (qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ) := by
        have hpow : (qSeq τ n : ℝ) ^ τ = (qSeq τ n : ℝ) * (qSeq τ n : ℝ) ^ (τ - 1) := by
          calc (qSeq τ n : ℝ) ^ τ = (qSeq τ n : ℝ) ^ (1 + (τ - 1)) := by congr 1; ring
            _ = (qSeq τ n : ℝ) * (qSeq τ n : ℝ) ^ (τ - 1) := by
                rw [Real.rpow_add hqn_pos, Real.rpow_one]
        rw [hpow]
        exact mul_lt_mul_of_pos_left hq1_gt hqn_pos
      have hlt2 : 1 / ((qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ)) < (qSeq τ n : ℝ) ^ (-τ) := by
        rw [Real.rpow_neg (le_of_lt hqn_pos), one_div]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos hqn_pos τ) hprod
      exact lt_trans hlt1 hlt2
  · intro p q hq0
    -- Reduce to positive natural denominator q'
    have hred : ∀ (p' : ℤ) (q' : ℕ), 0 < q' →
        (1 / 8 : ℝ) * (q' : ℝ) ^ (-τ) < |constructed τ - (p' : ℝ) / (q' : ℝ)| := by
      intro p' q' hq'pos
      have hex : ∃ m : ℕ, q' < qSeq τ (m + 1) := ⟨q', by have := lt_qSeq τ (q' + 1); omega⟩
      classical
      let n : ℕ := Nat.find hex
      have hn_lt : q' < qSeq τ (n + 1) := Nat.find_spec hex
      have hn_le : qSeq τ n ≤ q' := by
        cases hn : n with
        | zero =>
          rw [qSeq_zero]
          omega
        | succ k =>
          have hnot : ¬ q' < qSeq τ (k + 1) := Nat.find_min hex (by omega)
          omega
      have hbest := best_approx_ge τ n p' q' hq'pos hn_lt
      have hlow := abs_constructed_sub_fraction_gt τ n
      have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.mpr hq'pos
      have hqn_pos := qSeq_pos_real τ n
      have hqn1_pos := qSeq_pos_real τ (n + 1)
      have hnum : 1 / (2 * (qSeq τ (n + 1) : ℝ)) <
          |(qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)| := by
        have hmul : |(qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ)| =
            (qSeq τ n : ℝ) * |constructed τ - fraction τ n| := by
          rw [fraction_eq]
          have : (qSeq τ n : ℝ) * constructed τ - (pSeq τ n : ℝ) =
              (qSeq τ n : ℝ) * (constructed τ - (pSeq τ n : ℝ) / (qSeq τ n : ℝ)) := by
            field_simp [ne_of_gt hqn_pos]
          rw [this, abs_mul, abs_of_pos hqn_pos]
        rw [hmul]
        have h1 := mul_lt_mul_of_pos_left hlow hqn_pos
        have h2 : (qSeq τ n : ℝ) * (1 / (2 * (qSeq τ n : ℝ) * (qSeq τ (n + 1) : ℝ))) =
            1 / (2 * (qSeq τ (n + 1) : ℝ)) := by
          field_simp [ne_of_gt hqn_pos, ne_of_gt hqn1_pos]
        linarith
      have hdiv : |constructed τ - (p' : ℝ) / (q' : ℝ)| =
          |(q' : ℝ) * constructed τ - (p' : ℝ)| / (q' : ℝ) := by
        have : (q' : ℝ) * constructed τ - (p' : ℝ) =
            (q' : ℝ) * (constructed τ - (p' : ℝ) / (q' : ℝ)) := by
          field_simp [ne_of_gt hq'_pos]
        rw [this, abs_mul, abs_of_pos hq'_pos, mul_div_cancel_left₀ _ (ne_of_gt hq'_pos)]
      rw [hdiv]
      have hstep1 : 1 / (2 * (q' : ℝ) * (qSeq τ (n + 1) : ℝ)) <
          |(q' : ℝ) * constructed τ - (p' : ℝ)| / (q' : ℝ) := by
        have h1 : 1 / (2 * (qSeq τ (n + 1) : ℝ)) < |(q' : ℝ) * constructed τ - (p' : ℝ)| :=
          lt_of_lt_of_le hnum hbest
        have h2 := div_lt_div_of_pos_right h1 hq'_pos
        have h3 : 1 / (2 * (qSeq τ (n + 1) : ℝ)) / (q' : ℝ) =
            1 / (2 * (q' : ℝ) * (qSeq τ (n + 1) : ℝ)) := by
          field_simp [ne_of_gt hq'_pos, ne_of_gt hqn1_pos]
        linarith
      have hqn1_lt : (qSeq τ (n + 1) : ℝ) < 4 * (q' : ℝ) ^ (τ - 1) := by
        have h1 := qSeq_succ_lt_four_rpow τ hτ n
        have h2 : (qSeq τ n : ℝ) ^ (τ - 1) ≤ (q' : ℝ) ^ (τ - 1) :=
          Real.rpow_le_rpow (le_of_lt hqn_pos) (by exact_mod_cast hn_le) (by linarith)
        linarith
      have hstep2 : (1 / 8 : ℝ) * (q' : ℝ) ^ (-τ) < 1 / (2 * (q' : ℝ) * (qSeq τ (n + 1) : ℝ)) := by
        have hpow : (q' : ℝ) ^ τ = (q' : ℝ) * (q' : ℝ) ^ (τ - 1) := by
          conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
          rw [Real.rpow_add hq'_pos, Real.rpow_one]
        have hden : 2 * (q' : ℝ) * (qSeq τ (n + 1) : ℝ) < 8 * (q' : ℝ) ^ τ := by
          rw [hpow]
          nlinarith
        have hrew : (1 / 8 : ℝ) * (q' : ℝ) ^ (-τ) = 1 / (8 * (q' : ℝ) ^ τ) := by
          rw [Real.rpow_neg (le_of_lt hq'_pos)]
          ring
        rw [hrew]
        exact one_div_lt_one_div_of_lt (by positivity) hden
      exact lt_trans hstep2 hstep1
    rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · let q' : ℕ := (-q).toNat
      have hq'_cast : (q' : ℤ) = -q := Int.toNat_of_nonneg (by omega)
      have hq'_pos : 0 < q' := by omega
      have hqR : (q : ℝ) = -(q' : ℝ) := by
        have : (q' : ℝ) = -(q : ℝ) := by exact_mod_cast hq'_cast
        linarith
      have habs : |(q : ℝ)| = (q' : ℝ) := by
        rw [hqR, abs_neg, abs_of_pos (Nat.cast_pos.mpr hq'_pos)]
      have hfrac : (p : ℝ) / (q : ℝ) = ((-p : ℤ) : ℝ) / (q' : ℝ) := by
        rw [hqR, Int.cast_neg]
        ring
      rw [habs, hfrac]
      exact hred (-p) q' hq'_pos
    · let q' : ℕ := q.toNat
      have hq'_cast : (q' : ℤ) = q := Int.toNat_of_nonneg (by omega)
      have hq'_pos : 0 < q' := by omega
      have hqR : (q : ℝ) = (q' : ℝ) := by exact_mod_cast hq'_cast.symm
      have habs : |(q : ℝ)| = (q' : ℝ) := by
        rw [hqR, abs_of_pos (Nat.cast_pos.mpr hq'_pos)]
      rw [habs, hqR]
      exact hred p q' hq'_pos

end OMA.S_mo_374999_Proof

theorem OMA.solution : type_of% @OMA.S_mo_374999.main :=
  OMA.S_mo_374999_Proof.main_proof
