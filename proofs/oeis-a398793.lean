import OMAStatements.S_oeis_a398793
import Mathlib

namespace OMAa398793

open OMA.S_oeis_a398793

lemma trace_shift (c : ℤ) (n : ℕ) : ∀ (x t : ℤ),
    trace c n (x + 2 ^ n * t) =
      ((trace c n x).1 + 3 ^ (trace c n x).2 * t, (trace c n x).2) := by
  induction n with
  | zero => intro x t; simp [trace]
  | succ n ih =>
    intro x t
    have hpar : (x + 2 ^ (n + 1) * t) % 2 = x % 2 := by
      rw [show x + 2 ^ (n + 1) * t = x + 2 * (2 ^ n * t) by ring, Int.add_mul_emod_self_left]
    have hodd : odd (x + 2 ^ (n + 1) * t) = odd x := by simp only [odd, hpar]
    have hstep : step c (x + 2 ^ (n + 1) * t) =
        step c x + 2 ^ n * (if x % 2 = 0 then t else 3 * t) := by
      unfold step
      rw [hpar]
      split_ifs
      · rw [show x + 2 ^ (n + 1) * t = x + 2 * (2 ^ n * t) by ring,
          Int.add_mul_ediv_left _ _ (by norm_num)]
      · rw [show 3 * (x + 2 ^ (n + 1) * t) + c = (3 * x + c) + 2 * (2 ^ n * (3 * t)) by ring,
          Int.add_mul_ediv_left _ _ (by norm_num)]
    simp only [trace]
    rw [hstep, ih, hodd]
    by_cases h : x % 2 = 0
    · simp only [odd, h, if_true, add_zero]
    · simp only [odd, h, if_false]
      refine Prod.ext ?_ rfl
      simp only
      ring

lemma trace_neg (n : ℕ) : ∀ x : ℤ,
    trace (-1) n (-x) = (-(trace 1 n x).1, (trace 1 n x).2) := by
  induction n with
  | zero => intro x; simp [trace]
  | succ n ih =>
    intro x
    have hpar : (-x) % 2 = x % 2 := Int.neg_emod_two x
    have hodd : odd (-x) = odd x := by simp only [odd, hpar]
    have hstep : step (-1) (-x) = -(step 1 x) := by
      unfold step
      rw [hpar]
      split_ifs with h
      · exact Int.neg_ediv_of_dvd (Int.dvd_of_emod_eq_zero h)
      · rw [show 3 * -x + -1 = -(3 * x + 1) by ring]
        exact Int.neg_ediv_of_dvd (Int.dvd_of_emod_eq_zero (by omega))
    simp only [trace]
    rw [hstep, ih, hodd]

lemma merged_neg (n : ℕ) (r : ℤ) : merged (-1) n r ↔ merged 1 n (-r - 1) := by
  unfold merged
  have h1 : trace (-1) n r = (-(trace 1 n (-r)).1, (trace 1 n (-r)).2) := by
    have := trace_neg n (-r); rwa [neg_neg] at this
  have h2 : trace (-1) n (r + 1) = (-(trace 1 n (-r - 1)).1, (trace 1 n (-r - 1)).2) := by
    have := trace_neg n (-r - 1); rwa [show -(-r - 1) = r + 1 by ring] at this
  rw [h1, h2, show -r - 1 + 1 = -r by ring]
  constructor
  · intro h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    simp only [neg_inj] at ha hb
    exact Prod.ext ha.symm hb.symm
  · intro h
    rw [h]

lemma merged_shift (c : ℤ) (n : ℕ) (r t : ℤ) : merged c n (r + 2 ^ n * t) ↔ merged c n r := by
  unfold merged
  rw [show r + 2 ^ n * t + 1 = (r + 1) + 2 ^ n * t by ring, trace_shift, trace_shift]
  constructor
  · intro h
    have hb := congrArg Prod.snd h
    have ha := congrArg Prod.fst h
    simp only at ha hb
    rw [hb] at ha
    exact Prod.ext (by linarith) hb
  · intro h
    rw [h]

lemma key (n : ℕ) (r : Fin (2 ^ (n + 1))) :
    (merged 1 (n + 1) (r.val : ℤ) ∧ ¬ merged 1 n ((r.val % 2 ^ n : ℕ) : ℤ)) ↔
    (merged (-1) (n + 1) ((Fin.rev r).val : ℤ) ∧
      ¬ merged (-1) n (((Fin.rev r).val % 2 ^ n : ℕ) : ℤ)) := by
  have hr := r.isLt
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hP : 0 < 2 ^ n := by positivity
  have hrev : (Fin.rev r).val = 2 ^ (n + 1) - (r.val + 1) := Fin.val_rev r
  have hmod : (Fin.rev r).val % 2 ^ n + r.val % 2 ^ n = 2 ^ n - 1 := by
    rw [hrev]
    rcases lt_or_ge r.val (2 ^ n) with h | h
    · rw [Nat.mod_eq_of_lt h,
        show 2 ^ (n + 1) - (r.val + 1) = (2 ^ n - (r.val + 1)) + 2 ^ n * 1 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have e1 : -((Fin.rev r).val : ℤ) - 1 = (r.val : ℤ) + 2 ^ (n + 1) * (-1) := by
    have : ((2 ^ (n + 1) : ℕ) : ℤ) = (2 : ℤ) ^ (n + 1) := by push_cast; ring
    rw [← this]
    omega
  have e2 : -(((Fin.rev r).val % 2 ^ n : ℕ) : ℤ) - 1 = ((r.val % 2 ^ n : ℕ) : ℤ) + 2 ^ n * (-1) := by
    have : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; ring
    rw [← this]
    omega
  rw [merged_neg, merged_neg, e1, e2, merged_shift, merged_shift]

end OMAa398793

open OMAa398793 in
theorem OMA.solution : type_of% @OMA.S_oeis_a398793.main := by
  intro n _
  unfold OMA.S_oeis_a398793.newClasses
  apply Finset.card_nbij' Fin.rev Fin.rev
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
    exact (key n r).mp hr
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hr ⊢
    have := (key n (Fin.rev r)).mpr
    rw [Fin.rev_rev] at this
    exact this hr
  · intro r _; exact Fin.rev_rev r
  · intro r _; exact Fin.rev_rev r
