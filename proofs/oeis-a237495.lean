import OMAStatements.S_oeis_a237495
import Mathlib

namespace OMA.P_oeis_a237495

open OMA.S_oeis_a237495

private def aFn (p : Fin 5 × Bool) : ℤ := (2 : ℤ) ^ (p.1 : ℕ)

private def bFn (p : Fin 5 × Bool) : ℤ :=
  if p.2 then (2 : ℤ) ^ (p.1 : ℕ) + 1 else (2 : ℤ) ^ (p.1 : ℕ) - 1

private lemma form_eq_false (n : ℕ) (i : Fin 5) :
    aFn (i, false) * (n : ℤ) + bFn (i, false) = (chainTerm n i : ℤ) := by
  simp only [aFn, bFn, Bool.false_eq_true, ↓reduceIte, chainTerm]
  have hge : 1 ≤ 2 ^ (i : ℕ) * (n + 1) :=
    Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)
  rw [Nat.cast_sub hge]
  push_cast
  ring

private lemma form_eq_true (n : ℕ) (i : Fin 5) :
    aFn (i, true) * (n : ℤ) + bFn (i, true) = ((chainTerm n i + 2 : ℕ) : ℤ) := by
  simp only [aFn, bFn, ↓reduceIte, chainTerm]
  have hge : 1 ≤ 2 ^ (i : ℕ) * (n + 1) :=
    Nat.mul_pos (pow_pos (by decide) _) (Nat.succ_pos _)
  have hsub : 2 ^ (i : ℕ) * (n + 1) - 1 + 2 = 2 ^ (i : ℕ) * (n + 1) + 1 := by omega
  rw [hsub]
  push_cast
  ring

private lemma admissible_small {q : ℕ} (hq : q.Prime) (hq_lt : q < 13) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : Fin 5 × Bool, ¬ (q : ℤ) ∣ aFn p * (n : ℤ) + bFn p := by
  have hdvd2310 : (q : ℤ) ∣ 2310 := by
    have hq_nat : q ∣ 2310 := by
      interval_cases q <;> first | exact absurd hq (by decide) | decide
    exact_mod_cast hq_nat
  refine ⟨2309, by decide, fun p hdiv => ?_⟩
  rcases p with ⟨i, b⟩
  cases b
  · have heq : aFn (i, false) * ((2309 : ℕ) : ℤ) + bFn (i, false) =
        (2 : ℤ) ^ (i : ℕ) * 2310 - 1 := by
      simp only [aFn, bFn, Bool.false_eq_true, ↓reduceIte]
      norm_num
      ring
    rw [heq] at hdiv
    have hmul : (q : ℤ) ∣ (2 : ℤ) ^ (i : ℕ) * 2310 := dvd_mul_of_dvd_right hdvd2310 _
    have h1 : (q : ℤ) ∣ 1 := (dvd_sub_right hmul).mp hdiv
    have hle : q ≤ 1 := by exact_mod_cast Int.le_of_dvd (by decide) h1
    exact absurd hle (not_le.mpr hq.one_lt)
  · have heq : aFn (i, true) * ((2309 : ℕ) : ℤ) + bFn (i, true) =
        (2 : ℤ) ^ (i : ℕ) * 2310 + 1 := by
      simp only [aFn, bFn, ↓reduceIte]
      norm_num
      ring
    rw [heq] at hdiv
    have hmul : (q : ℤ) ∣ (2 : ℤ) ^ (i : ℕ) * 2310 := dvd_mul_of_dvd_right hdvd2310 _
    have h1 : (q : ℤ) ∣ 1 := (dvd_add_right hmul).mp hdiv
    have hle : q ≤ 1 := by exact_mod_cast Int.le_of_dvd (by decide) h1
    exact absurd hle (not_le.mpr hq.one_lt)

private lemma admissible_large {q : ℕ} (hq : q.Prime) (hq_ge : 13 ≤ q) :
    ∃ n : ℕ, 0 < n ∧ ∀ p : Fin 5 × Bool, ¬ (q : ℤ) ∣ aFn p * (n : ℤ) + bFn p := by
  classical
  let S : Finset ℕ := Finset.Icc 1 11
  let badFor (p : Fin 5 × Bool) : Finset ℕ :=
    S.filter fun n => (q : ℤ) ∣ aFn p * (n : ℤ) + bFn p
  let bad : Finset ℕ := Finset.univ.biUnion badFor
  have hcard_le_one : ∀ p : Fin 5 × Bool, (badFor p).card ≤ 1 := by
    intro p
    rw [Finset.card_le_one]
    intro n1 hn1 n2 hn2
    simp only [badFor, S, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
    have hdiff : (q : ℤ) ∣ aFn p * ((n1 : ℤ) - (n2 : ℤ)) := by
      have heq : aFn p * ((n1 : ℤ) - (n2 : ℤ)) =
          (aFn p * (n1 : ℤ) + bFn p) - (aFn p * (n2 : ℤ) + bFn p) := by ring
      rw [heq]
      exact dvd_sub hn1.2 hn2.2
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hndvd_a : ¬ (q : ℤ) ∣ aFn p := by
      intro hd
      unfold aFn at hd
      have hpow : q ∣ 2 ^ (p.1 : ℕ) := by exact_mod_cast hd
      have hd2 : q ∣ 2 := hq.dvd_of_dvd_pow hpow
      have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega
    have hnd : (q : ℤ) ∣ (n1 : ℤ) - (n2 : ℤ) :=
      (hq_int_prime.dvd_or_dvd hdiff).resolve_left hndvd_a
    rcases hnd with ⟨t, ht⟩
    have hbd : |(n1 : ℤ) - (n2 : ℤ)| < (q : ℤ) := by
      rw [abs_lt]
      omega
    rw [ht, abs_mul, abs_of_pos (by exact_mod_cast hq.pos)] at hbd
    have ht0 : t = 0 := by nlinarith [abs_nonneg t]
    rw [ht0, mul_zero] at ht
    omega
  have hbad_card : bad.card ≤ 10 := by
    calc
      bad.card ≤ ∑ p : Fin 5 × Bool, (badFor p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin 5 × Bool, 1 := Finset.sum_le_sum fun p _ => hcard_le_one p
      _ = 10 := by decide
  have hS_card : S.card = 11 := by decide
  have hsdiff_pos : 0 < (S \ bad).card := by
    have hle := Finset.card_sdiff_add_card_inter S bad
    have hinter : (S ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hsdiff_pos
  rw [Finset.mem_sdiff] at hn
  refine ⟨n, (Finset.mem_Icc.mp hn.1).1, fun p hp => ?_⟩
  apply hn.2
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_filter.mpr ⟨hn.1, hp⟩⟩

theorem main_proof : type_of% @OMA.S_oeis_a237495.main := by
  intro hdickson
  have ha_pos : ∀ p : Fin 5 × Bool, 0 < aFn p := fun p => by
    unfold aFn
    positivity
  have hadm : ∀ q : ℕ, q.Prime →
      ∃ n : ℕ, 0 < n ∧ ∀ p : Fin 5 × Bool, ¬ (q : ℤ) ∣ aFn p * (n : ℤ) + bFn p := by
    intro q hq
    by_cases hlt : q < 13
    · exact admissible_small hq hlt
    · exact admissible_large hq (not_lt.mp hlt)
  have hinf := hdickson (Fin 5 × Bool) aFn bFn ha_pos hadm
  refine hinf.mono ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn ⊢
  intro i
  have hf := hn.2 (i, false)
  have ht := hn.2 (i, true)
  rw [form_eq_false, Int.toNat_natCast] at hf
  rw [form_eq_true, Int.toNat_natCast] at ht
  exact ⟨hf, ht⟩

end OMA.P_oeis_a237495

theorem OMA.solution : type_of% @OMA.S_oeis_a237495.main :=
  OMA.P_oeis_a237495.main_proof
