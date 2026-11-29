import OMAReductions.R_Erdos675_erdos_675_parts_ii_R1

-- Credit: @Oceanswave
/-! Boolean prime coloring, `Nat.log 2 x ≤ 2 * Real.log x`, and `primeFactors` bridge
(`Erdos675.erdos_675.parts.ii.R1.H1`). -/

open Asymptotics Filter
open scoped Classical

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : (Real.exp (1 / 2)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos (1 / 2)]

private lemma isBigO_of_nat_log_bound {S : Set ℕ} {P_pred : ℕ → Prop} [DecidablePred P_pred]
    (hS : ∀ x : ℕ, S ∩ Set.Iic x = (((Finset.Icc 1 x).filter P_pred) : Set ℕ))
    {C N₀ : ℕ} (hbound : ∀ x : ℕ, N₀ ≤ x →
      x ≤ C * Nat.log 2 x * ((Finset.Icc 1 x).filter P_pred).card) :
    (fun x : ℕ => (x : ℝ) / Real.log x) =O[atTop] (fun x : ℕ => ((S ∩ Set.Iic x).ncard : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (C : ℝ), ?_⟩
  rw [eventually_atTop]
  refine ⟨max N₀ 2, fun x hx => ?_⟩
  have hxN : N₀ ≤ x := (le_max_left N₀ 2).trans hx
  have hx2 : 2 ≤ x := (le_max_right N₀ 2).trans hx
  have hcard_eq : (S ∩ Set.Iic x).ncard = ((Finset.Icc 1 x).filter P_pred).card := by
    rw [hS x, Set.ncard_coe_finset]
  rw [hcard_eq]
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hpow2 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hlog_nat : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow2
    rwa [Real.log_pow] at h
  have hnat_le : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have hhalf := half_lt_log_two
    have hnn : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := by positivity
    nlinarith
  have hbx : (x : ℝ) ≤ (C : ℝ) * (Nat.log 2 x : ℝ) * (((Finset.Icc 1 x).filter P_pred).card : ℝ) := by
    exact_mod_cast hbound x hxN
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := by positivity
  have hcard_nn : (0 : ℝ) ≤ (((Finset.Icc 1 x).filter P_pred).card : ℝ) := by positivity
  have hmul : (x : ℝ) ≤ 2 * (C : ℝ) * (((Finset.Icc 1 x).filter P_pred).card : ℝ) * Real.log (x : ℝ) := by
    have h1 : (C : ℝ) * (Nat.log 2 x : ℝ) ≤ (C : ℝ) * (2 * Real.log (x : ℝ)) :=
      mul_le_mul_of_nonneg_left hnat_le hC_nn
    nlinarith [mul_le_mul_of_nonneg_right h1 hcard_nn]
  rw [Real.norm_of_nonneg (div_nonneg (by positivity) hlog_pos.le),
    Real.norm_of_nonneg hcard_nn, div_le_iff₀ hlog_pos]
  linarith

theorem OMA.solution : OMA.R_Erdos675_erdos_675_parts_ii_R1.H1 := by
  rintro ⟨col, C, N₀, _, hcnt, htrans⟩
  let P : Set ℕ := {p : ℕ | p.Prime ∧ col p = true}
  refine ⟨P, fun _ hp => hp.1, ?_, ?_, ?_⟩
  · refine isBigO_of_nat_log_bound (C := C) (N₀ := N₀) ?_ (fun x hx => (hcnt x hx).1)
    intro x
    ext p
    simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iic, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hp, hc⟩, hpx⟩
      exact ⟨⟨hp.one_le, hpx⟩, hp, hc⟩
    · rintro ⟨⟨_, hpx⟩, hp, hc⟩
      exact ⟨⟨hp, hc⟩, hpx⟩
  · refine isBigO_of_nat_log_bound (C := C) (N₀ := N₀) ?_ (fun x hx => (hcnt x hx).2)
    intro x
    ext p
    simp only [P, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Iic, Finset.mem_coe,
      Finset.mem_filter, Finset.mem_Icc, Bool.eq_false_iff]
    constructor
    · rintro ⟨⟨hp, hnot⟩, hpx⟩
      refine ⟨⟨hp.one_le, hpx⟩, hp, fun htrue => hnot ⟨hp, htrue⟩⟩
    · rintro ⟨⟨_, hpx⟩, hp, hne⟩
      exact ⟨⟨hp, fun h => hne h.2⟩, hpx⟩
  · intro n
    obtain ⟨t, ht1, ht⟩ := htrans n
    refine ⟨t, ht1, fun a ha1 han => ?_⟩
    have hiff : ∀ m : ℕ, 0 < m →
        (m ∈ Erdos675.composedOf P ↔ ∀ p ∈ m.primeFactors, col p = true) := by
      intro m hm
      simp only [Erdos675.composedOf, P, Set.mem_ofPred_eq, Nat.mem_primeFactors, ne_eq,
        hm.ne', not_false_eq_true, and_true]
      constructor
      · intro ⟨_, h⟩ p ⟨hp, hpm⟩
        exact (h p hp hpm).2
      · intro h
        exact ⟨hm, fun p hp hpm => ⟨hp, h p ⟨hp, hpm⟩⟩⟩
    rw [hiff a (by omega), hiff (a + t) (by omega)]
    exact ht a ha1 han
