import OMAReductions.R_oeis_a377175_R1

-- Step oeis-a377175.R1.H2: hypothesis H2 of reduction oeis-a377175.R1
-- Credit: @para1lel
-- Small-order part of the reduction by @William7743.

open Finset Filter
namespace SmallOrder

-- From @chenran818's proof with credit to @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a055940.R1.H1.lean#L643-L648 (via LTS Wiki)
private lemma card_primeFactors_le_log (A : ℕ) (hA : A ≠ 0) : A.primeFactors.card ≤ Nat.log 2 A := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ A.primeFactors.card ≤ ∏ p ∈ A.primeFactors, p :=
        pow_card_le_prod A.primeFactors (fun p => p) 2
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA) (Nat.prod_primeFactors_dvd A)

-- Squaring in ZMod p removes the sign. Each index now contributes fewer
-- than 5k distinct prime factors, since 0 < 25^k - 4^k < 2^(5k).
private def factors (k : ℕ) := (25^k - 4^k : ℕ).primeFactors

private lemma mem_factors {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (he : (-5 : ZMod p)^k = 2^k) : p ∈ factors k := by
  have hlt := Nat.pow_lt_pow_left (by decide : 4 < 25) hk.ne'
  refine Nat.mem_primeFactors.mpr ⟨hp, ?_, (Nat.sub_pos_of_lt hlt).ne'⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hlt.le, sub_eq_zero]
  have hs := congrArg (fun x : ZMod p => x ^ 2) he
  rw [pow_right_comm, pow_right_comm (2 : ZMod p)] at hs
  norm_num at hs ⊢
  exact hs

private lemma count (N t : ℕ) :
    {p : ℕ | p ≤ N ∧ p.Prime ∧ ∃ k : ℕ, 0 < k ∧ k ≤ t ∧ (-5 : ZMod p)^k = 2^k}.ncard
      ≤ 5 * (t * t) := by
  let s := (Icc 1 t).biUnion factors
  calc
    _ ≤ (s : Set ℕ).ncard := by
      refine Set.ncard_le_ncard ?_ s.finite_toSet
      rintro p ⟨_,hp,k,hk,ht,he⟩
      exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk,ht⟩, mem_factors hp hk he⟩
    _ = s.card := Set.ncard_coe_finset s
    _ ≤ ∑ k ∈ Icc 1 t, (factors k).card := card_biUnion_le
    _ ≤ (Icc 1 t).card • (5 * t) := by
      apply sum_le_card_nsmul
      intro k hk
      obtain ⟨h,ht⟩ := mem_Icc.mp hk
      have hn : k ≠ 0 := by omega
      have hd := (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide : 4 < 25) hn)).ne'
      apply (card_primeFactors_le_log _ hd).trans
      refine (Nat.log_lt_of_lt_pow hd ?_).le
      rw [pow_mul]
      exact (Nat.sub_le _ _).trans_lt ((Nat.pow_lt_pow_left (by decide : 25 < 2^5) hn).trans_le
        (Nat.pow_le_pow_right (by decide) ht))
    _ = 5 * (t * t) := by rw [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring

end SmallOrder

theorem OMA.solution : OMA.R_oeis_a377175_R1.H2 := by
  have grow : Tendsto (fun n : ℕ => n.primeCounting.sqrt) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop (b * b))] with n hn
    exact Nat.le_sqrt.mpr hn
  have lim : Tendsto (fun n : ℕ => 5 / (n.primeCounting.sqrt : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ lim
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with n hn
  have hs : 0 < n.primeCounting.sqrt := hn
  have hp := Nat.sqrt_pos.mp hs
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ ((SmallOrder.count n n.primeCounting.sqrt.sqrt).trans
    (Nat.mul_le_mul_left 5 (Nat.sqrt_le n.primeCounting.sqrt)))).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 5 (Nat.sqrt_le n.primeCounting))

