import FormalConjectures.ErdosProblems.«291»

/-!
First Lean proof by @MakisChristou, GuillaumeBAUD-coder/open-math-agents PR #271.
For n = 2 * 3^k, only the terms with denominators 3^k and 2 * 3^k
can be nonzero modulo 3, and together they cancel.
-/

open Erdos291 Finset

theorem OMA.solution : type_of% @Erdos291.erdos_291.parts.ii := by
  refine Set.infinite_of_forall_exists_gt fun b => ?_
  let q := 3 ^ (b + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have divL {k} (hk : k ∈ Icc 1 (2 * q)) : k ∣ L (2 * q) := dvd_lcm (f := id) hk
  have htop := divL (k := 2 * q) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hbase : q ∣ 2 * q := dvd_mul_left _ _
  have ha : 3 ∣ a (2 * q) := by
    unfold a
    rw [← sum_sdiff (show {q, 2 * q} ⊆ Icc 1 (2 * q) by simp [subset_iff]; omega),
      sum_pair (by omega), ← Nat.div_mul_div htop hbase, Nat.mul_div_cancel _ hq]
    apply dvd_add (dvd_sum fun k hk => ?_) (by omega)
    have hi := (mem_sdiff.mp hk).1
    by_contra h
    obtain ⟨j, hj⟩ := ((Nat.prime_three.coprime_iff_not_dvd.2 h).pow_left (b + 1)).dvd_mul_right.1
      (by rw [Nat.mul_div_cancel' (divL hi)]; exact hbase.trans htop)
    simp only [mem_sdiff, mem_Icc, mem_insert, mem_singleton, not_or] at hk
    change k = q * j at hj
    subst k
    have : j ≤ 2 := by nlinarith [hk.1.2]
    interval_cases j <;> simp_all [Nat.mul_comm]
  have hpos : 0 < L (2 * q) := Nat.pos_of_ne_zero <|
    lcm_ne_zero_iff.mpr fun k hk => ((mem_Icc.mp hk).1.trans_lt' Nat.zero_lt_one).ne'
  refine ⟨2 * q, (by decide : 1 < 3).trans_le
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos) (Nat.dvd_gcd ha ((dvd_pow_self 3 (by omega)).trans (hbase.trans htop)))), ?_⟩
  have hpow : b + 1 < q := Nat.lt_pow_self (by decide)
  omega
