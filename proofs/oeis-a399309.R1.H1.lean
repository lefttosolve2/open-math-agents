import OMAReductions.R_oeis_a399309_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A399309
open Filter Topology
noncomputable section
namespace Prime399

def size (k : ℕ) := ((List.range k).flatMap fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).reverse).length

private def bits (k : ℕ) := (Nat.digits 2 (Nat.nth Nat.Prime k)).length

private theorem size_step (k : ℕ) : size (k+1) = size k + bits k := by
  simp [size, bits, List.range_succ, List.flatMap_append]

private theorem bit_pos (k : ℕ) : 0 < bits k := by
  have h := Nat.add_two_le_nth_prime k
  exact (Nat.lt_digits_length_iff (by decide : 1 < 2) _).mpr (by simpa using
    (show 1 ≤ Nat.nth Nat.Prime k by omega))

private theorem bit_step (k : ℕ) : bits (k+1) ≤ bits k + 1 := by
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    (Nat.nth Nat.Prime k) (Nat.prime_nth_prime k).ne_zero
  have hn : Nat.nth Nat.Prime (k+1) ≤ p := by
    by_contra! ht
    exact (Nat.not_le_of_gt hl) (Nat.le_nth_of_lt_nth_succ ht hp)
  have h : Nat.nth Nat.Prime k < 2 ^ bits k :=
    Nat.lt_base_pow_length_digits (by decide : 1 < 2)
  apply (Nat.digits_length_le_iff (by decide : 1 < 2) _).mpr
  rw [pow_succ]
  omega

-- The digit count grows by at most one per prime. Hence the length
-- accumulated before the current prime controls its squared digit count.
private theorem bit_sq (k : ℕ) : bits k ^ 2 ≤ 4 * size k + 4 := by
  induction k with
  | zero =>
    rw [bits, Nat.nth_prime_zero_eq_two]
    decide
  | succ k ih =>
    rw [size_step]
    have h := Nat.pow_le_pow_left (bit_step k) 2
    have hp := bit_pos k
    nlinarith

theorem prime_mesh : StrictMono size ∧
    Tendsto (fun k : ℕ => (size (k+1) : ℝ) / size k) atTop (𝓝 1) := by
  have hs : StrictMono size := strictMono_nat_of_lt_succ fun k => by
    rw [size_step]
    exact Nat.lt_add_of_pos_right (bit_pos k)
  refine ⟨hs, ?_⟩
  have hbits : Tendsto bits atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2^b : ℕ)] with k hk
    have h := Nat.add_two_le_nth_prime k
    exact le_of_lt ((Nat.lt_digits_length_iff (by decide : 1 < 2) _).mpr
      (show 2^b ≤ Nat.nth Nat.Prime k by omega))
  have hdiv : Tendsto (fun k => (8 : ℝ) / bits k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hbits)
  have hp : ∀ k : ℕ, 1 ≤ k → 0 < (size k : ℝ) := fun k hk => by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le (size 0)) (hs (show 0 < k from hk)))
  have hzero : Tendsto (fun k => (bits k : ℝ) / size k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos : 0 < (bits k : ℝ) := by exact_mod_cast bit_pos k
    apply (div_le_div_iff₀ (hp k hk) hpos).mpr
    have b := bit_sq k
    have p := hs (show 0 < k from hk)
    exact_mod_cast (show bits k * bits k ≤ 8 * size k by nlinarith)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).add hzero
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [size_step, Nat.cast_add, add_div, div_self (hp k hk).ne']

end Prime399
end

theorem OMA.solution : OMA.R_oeis_a399309_R1.H1 := Prime399.prime_mesh
