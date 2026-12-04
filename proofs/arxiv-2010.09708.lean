import OMAStatements.S_arxiv_2010_09708

-- Problem: Planar Kinematics: Cyclic Fixed Points, Mirror Superpotential, k-Dimensional Catalan Numbers, and Root Polytopes
-- Upstream: formal-conjectures statements/arxiv-2010.09708.lean:0 (declaration OMA.S_arxiv_2010_09708.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_09708.main := by
  intro n _ q hq A m hm hA
  have hqn : q ^ n = 1 := (hq.pow_eq_one_iff_dvd n).mpr dvd_rfl
  -- q ^ (k % n) = q ^ k since q ^ n = 1
  have hmod : ∀ k : ℕ, q ^ (k % n) = q ^ k := by
    intro k
    conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hqn, one_pow, one_mul]
  -- q ^ m.val ≠ 1 since 1 ≤ m.val < n
  have hmval_ne : q ^ m.val ≠ 1 := by
    intro h
    have hdvd : n ∣ m.val := (hq.pow_eq_one_iff_dvd m.val).mp h
    have hpos : 0 < m.val :=
      Nat.pos_of_ne_zero (fun h0 => hm ((ZMod.val_eq_zero m).mp h0))
    have hlt : m.val < n := ZMod.val_lt m
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  -- reindexing by a ↦ a + m permutes A
  have hsum : ∑ a ∈ A, q ^ (a + m).val = ∑ a ∈ A, q ^ a.val := by
    apply Finset.sum_nbij' (fun a => a + m) (fun a => a - m)
    · intro a ha
      exact (hA a).mpr ha
    · intro a ha
      exact (hA (a - m)).mp (by rw [sub_add_cancel]; exact ha)
    · intro a _
      exact add_sub_cancel_right a m
    · intro a _
      exact sub_add_cancel a m
    · intro a _
      rfl
  -- each term factors
  have hterm : ∀ a : ZMod n, q ^ (a + m).val = q ^ a.val * q ^ m.val := by
    intro a
    rw [ZMod.val_add, hmod, pow_add]
  -- hence S = q ^ m.val * S
  have hS : ∑ a ∈ A, q ^ a.val = q ^ m.val * ∑ a ∈ A, q ^ a.val := by
    rw [Finset.mul_sum, ← hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hterm a, mul_comm]
  -- conclude from (1 - q ^ m.val) * S = 0
  have h1 : (1 - q ^ m.val) * ∑ a ∈ A, q ^ a.val = 0 := by
    rw [sub_mul, one_mul, ← hS, sub_self]
  have hne : (1 : ℂ) - q ^ m.val ≠ 0 := sub_ne_zero.mpr (Ne.symm hmval_ne)
  exact (mul_eq_zero.mp h1).resolve_left hne
