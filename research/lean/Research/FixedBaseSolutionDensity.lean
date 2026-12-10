import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Normed.Group.Tannery
import Research.FixedBaseQuadraticObstruction
import Research.IdonealSieveDensity
import Mathlib.Tactic

/-!
# Zero upper Banach density of the fixed-base solutions to A327468

The forbidden prime class `−1 mod 4k(k−1)` has divergent reciprocal sum.
A finite subset of its primes leaves an arbitrarily small fraction of the
residues in a complete Chinese-remainder block, uniformly in its starting point.
The divergence proof uses the real L-series lower bound from Mathlib and
dominated convergence.
-/

open Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt

namespace A327468

/-- The reciprocals of primes in any reduced arithmetic progression have divergent sum. -/
theorem prime_reciprocals_in_progression {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1:ℝ)/n else 0) := by
  classical
  intro hs
  let g (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod q) = a then 1/n else 0
  let h (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n
  let f (t : ℝ) (n : ℕ) : ℝ := t * (residueClass a n / (n:ℝ)^(t+1))
  have hg : Summable g := hs
  have hh : Summable h := summable_residueClass_non_primes_div a
  have small : Tendsto (fun t : ℝ => ∑' n, f t n) (𝓝[>] 0) (𝓝 0) := by
    have pointwise (n : ℕ) : Tendsto (fun t => f t n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f]
      have hnpos : 0 < (n:ℝ) := by exact_mod_cast hn
      have nonzero (x : ℝ) : (n:ℝ)^(x+1) ≠ 0 := (Real.rpow_pos_of_pos hnpos _).ne'
      have hc : Continuous (fun t : ℝ => f t n) := by dsimp [f]; fun_prop (disch := first | assumption | positivity)
      simpa [f] using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
    have bound : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n, ‖f t n‖ ≤ g n + h n := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1 n
      change 0 < t at ht
      have hr := residueClass_nonneg a n
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f t n by dsimp [f]; positivity)]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp [f,g,h]
      have hp : 0 < (n:ℝ) := by exact_mod_cast hn
      have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      by_cases prime : n.Prime
      · by_cases mem : (n:ZMod q) = a
        · have le := Real.log_le_rpow_div (Nat.cast_nonneg n) ht
          have val : residueClass a n = Real.log n := by
            simp [residueClass, mem, vonMangoldt_apply_prime prime]
          simp only [f,g,h,prime,mem,and_self,if_true,zero_div,add_zero,val]
          rw [Real.rpow_add_one hp.ne', mul_div_assoc', div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hp _) hp) hp]
          nlinarith [((le_div_iff₀ ht).mp le)]
        · simp [f,g,h,prime,mem,residueClass]
      · simp only [g,h,prime,false_and,if_false,zero_add]
        dsimp [f]
        calc
          _ ≤ residueClass a n / (n:ℝ)^(t+1) :=
            mul_le_of_le_one_left (by positivity) ht1.le
          _ ≤ _ := div_le_div_of_nonneg_left hr hp
            (Real.self_le_rpow_of_one_le one (by linarith))
    simpa using tendsto_tsum_of_dominated_convergence (hg.add hh) pointwise bound
  obtain ⟨C,hC⟩ := LSeries_residueClass_lower_bound ha
  have lower : ∀ᶠ t in 𝓝[>] (0:ℝ), (q.totient:ℝ)⁻¹ - t*C ≤ ∑' n, f t n := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with t ht ht1
    change 0 < t at ht
    have hbound := hC (x := t+1) ⟨by linarith, by linarith⟩
    have hscale := mul_le_mul_of_nonneg_left hbound ht.le
    simp only [add_sub_cancel_right, mul_sub, mul_div_cancel₀ _ ht.ne'] at hscale
    simpa [f,tsum_mul_left, mul_comm] using hscale
  have lowlim : Tendsto (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) (𝓝[>] 0) (𝓝 (q.totient:ℝ)⁻¹) := by
    have hc : Continuous (fun t : ℝ => (q.totient:ℝ)⁻¹ - t*C) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (s := Set.Ioi 0) (x := (0:ℝ))
  have contradiction := le_of_tendsto_of_tendsto lowlim small lower
  exact (inv_pos.mpr (show (0:ℝ) < q.totient by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))).not_ge contradiction

open Finset UniformBlockDensity
open scoped Function

/-- For any fixed base, the positive solutions have zero upper Banach density. -/
theorem fixed_base_zero_density (k : ℕ) (hk : 2 ≤ k) :
    ZeroDensity {m : ℕ | 0 < m ∧ m ∣ k^m+k-1} := by
  classical
  let F : Set ℕ := {m | 0 < m ∧ m ∣ k^m+k-1}
  let Q := 4*(k*(k-1))
  have hQ : 1 < Q := by dsimp [Q]; have := Nat.mul_pos (show 0<k by omega) (show 0<k-1 by omega); omega
  let : NeZero Q := ⟨by omega⟩
  let a : ZMod Q := (Q-1 : ℕ)
  have cop : (Q-1).Coprime Q := by
    simpa [show Q-1+1 = Q by omega] using (Nat.coprime_self_add_right (m:=Q-1) (n:=1)).mpr (Nat.coprime_one_right _)
  have notsum := prime_reciprocals_in_progression a ((ZMod.isUnit_iff_coprime _ _).mpr cop)
  intro ε hε
  have enough : ∃ N : ℕ, -Real.log (ε/2) < ∑ n ∈ range N,
      if n.Prime ∧ (n:ZMod Q)=a then (1:ℝ)/n else 0 := by
    by_contra! bounded
    apply notsum
    exact summable_of_sum_range_le (fun n => by split_ifs <;> positivity) bounded
  obtain ⟨N, hN⟩ := enough
  let S : Finset ℕ := (range N).filter fun n : ℕ => n.Prime ∧ (n:ZMod Q)=a
  let q (i : S) : ℕ := i.val
  have spec (i : S) : (q i).Prime ∧ ((q i):ZMod Q)=a := (mem_filter.mp i.property).2
  let (i : S) : NeZero (q i) := ⟨(spec i).1.ne_zero⟩
  have tot : -Real.log (ε/2) < ∑ i : S, (1:ℝ)/(q i) := by
    change -Real.log (ε/2) < ∑ i : S, (fun n : ℕ => (1:ℝ)/n) i
    rw [Finset.sum_coe_sort S (fun n : ℕ => (1:ℝ)/n)]
    simpa only [S, Finset.sum_filter] using hN
  let L := ∏ i, q i
  let C := ∏ i, (q i-1)
  have hL : 0 < L := Finset.prod_pos fun i _ => (spec i).1.pos
  have ratio : (C : ℝ)/L ≤ Real.exp (-(∑ i : S, (1:ℝ)/(q i))) := by
    dsimp [C,L]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i _
      have hqi := (spec i).1.pos
      have hqr : (0:ℝ) < q i := by exact_mod_cast hqi
      have he := Real.add_one_le_exp (-(1/(q i:ℝ)))
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self hqr.ne']
      linarith
  have small : (C:ℝ)/L < ε/2 := ratio.trans_lt <| by
    rw [← Real.exp_log (show 0 < ε/2 by positivity)]
    exact Real.exp_lt_exp.mpr (by linarith)
  have pair : Pairwise (Nat.Coprime on q) := by
    intro i j h
    exact (Nat.coprime_primes (spec i).1 (spec j).1).mpr (fun e => h (Subtype.ext e))
  let good (i : S) : Finset (ZMod (q i)) := univ.erase 0
  have block (b : ℕ) : count F b L ≤ C := by
    have countBound := IdonealSquare.crt_block_bound q pair good F b (by
      intro m hm _ i
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff m (q i)).mp hz
      have heq := (ZMod.natCast_eq_natCast_iff' (q i) (Q-1) Q).mp (spec i).2
      exact fixed_divisor_avoid_last hk hm.1 hm.2 hd (heq.trans (Nat.mod_eq_of_lt (by omega))))
    simpa [C,L,good,Finset.card_erase_of_mem] using countBound
  refine ⟨L, fun b M hM => (from_one_block hL block b M hM).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith

end A327468
