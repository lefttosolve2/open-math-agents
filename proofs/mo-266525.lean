import OMAStatements.S_mo_266525
import Mathlib

open OMA.S_mo_266525

namespace OMA.P266525

lemma rec (n : ℕ) (hn : 1 ≤ n) :
    4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.Gamma ((n : ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hn'.ne'
  have h2 : Real.Gamma ((n : ℝ) + 1 / 2 + 1) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) :=
    Real.Gamma_add_one (by positivity)
  have hg : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold a
  push_cast
  have e1 : ((n : ℝ) + 1 + 1 / 2) = (n : ℝ) + 1 / 2 + 1 := by ring
  rw [e1, h1, h2]
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  field_simp
  ring

lemma sum_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, a i = 4 * (n : ℝ) ^ 2 * a n - 8 / Real.pi := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hG : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
      have := Real.Gamma_add_one (s := (1 : ℝ) / 2) (by norm_num)
      rw [show (1 : ℝ) / 2 + 1 = 1 + 1 / 2 by ring] at this
      rw [this, Real.Gamma_one_half_eq]; ring
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
    simp only [Finset.Icc_self, Finset.sum_singleton]
    unfold a
    push_cast
    rw [hG, Real.Gamma_one]
    field_simp
    rw [hs]
    ring
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have := rec n hn
    push_cast
    linarith

end OMA.P266525

theorem OMA.solution : type_of% @OMA.S_mo_266525.main :=
  ⟨fun n hn => OMA.P266525.rec n hn, fun n hn => OMA.P266525.sum_eq n hn⟩
