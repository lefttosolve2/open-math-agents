import OMAReductions.R_Erdos51_erdos_51_R1_H2_R1

-- Step Erdos51.erdos_51.R1.H2.R1.H1: for every K there is a squarefree d with K φ(d) ≤ d.
-- Take d = product of a finite set S of primes with Σ_{p∈S} 1/p ≥ K (the prime reciprocal
-- series diverges). By induction over S, d is squarefree and (1 + Σ 1/p) φ(d) ≤ d.

open scoped BigOperators Nat
open Finset

namespace OMA.E51

lemma primes_with_large_sum (K : ℕ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime) ∧ (K : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / p := by
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) n := fun n =>
    Set.indicator_nonneg (fun _ _ => by positivity) n
  have ht : Filter.Tendsto
      (fun n => ∑ i ∈ range n, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ ↦ (1 : ℝ) / n) i)
      Filter.atTop Filter.atTop := by
    by_contra hc
    exact not_summable_one_div_on_primes ((summable_iff_not_tendsto_nat_atTop_of_nonneg hnn).2 hc)
  obtain ⟨N, hN⟩ := (ht.eventually_ge_atTop (K : ℝ)).exists
  refine ⟨(range N).filter Nat.Prime, fun p hp => (mem_filter.1 hp).2, ?_⟩
  rw [sum_filter]
  refine le_of_le_of_eq hN (sum_congr rfl fun i _ => ?_)
  simp [Set.indicator_apply]

lemma product_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧
      (1 + ∑ p ∈ S, (1 : ℝ) / p) * (φ (∏ p ∈ S, p) : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hp : a.Prime := hS a (mem_insert_self a S)
    obtain ⟨hsq, hle⟩ := ih (fun p hp' => hS p (mem_insert_of_mem hp'))
    have hcop : Nat.Coprime a (∏ p ∈ S, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hS q (mem_insert_of_mem hq))).2 (fun h => ha (h ▸ hq))
    rw [prod_insert ha, sum_insert ha]
    refine ⟨Nat.squarefree_mul_iff.2 ⟨hcop, hp.squarefree, hsq⟩, ?_⟩
    have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast hp.two_le
    have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le]; simp
    rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul, hsub]
    set T := ∑ p ∈ S, (1 : ℝ) / p with hT
    set F : ℝ := (φ (∏ p ∈ S, p) : ℝ) with hFdef
    set M : ℝ := ((∏ p ∈ S, p : ℕ) : ℝ) with hM
    have hT0 : 0 ≤ T := sum_nonneg fun _ _ => by positivity
    have hF : 0 ≤ F := Nat.cast_nonneg _
    have h1a : 1 / (a : ℝ) * ((a : ℝ) - 1) ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
    calc (1 + (1 / (a : ℝ) + T)) * (((a : ℝ) - 1) * F)
        = (1 + T) * ((a : ℝ) - 1) * F + (1 / (a : ℝ) * ((a : ℝ) - 1)) * F := by ring
      _ ≤ (1 + T) * ((a : ℝ) - 1) * F + 1 * F := by
          linarith [mul_le_mul_of_nonneg_right h1a hF]
      _ ≤ (1 + T) * ((a : ℝ) - 1) * F + (1 + T) * F := by
          linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + T by linarith) hF]
      _ = (a : ℝ) * ((1 + T) * F) := by ring
      _ ≤ (a : ℝ) * M := mul_le_mul_of_nonneg_left hle (by linarith)

end OMA.E51

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos51_erdos_51_R1_H2_R1.H1
  intro K
  obtain ⟨S, hS, hK⟩ := OMA.E51.primes_with_large_sum K
  obtain ⟨hsq, hle⟩ := OMA.E51.product_bound S hS
  refine ⟨∏ p ∈ S, p, hsq, ?_⟩
  have hF : (0 : ℝ) ≤ φ (∏ p ∈ S, p) := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ ∑ p ∈ S, (1 : ℝ) / p := sum_nonneg fun _ _ => by positivity
  have h : (K : ℝ) * φ (∏ p ∈ S, p) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    have : (K : ℝ) ≤ 1 + ∑ p ∈ S, (1 : ℝ) / p := by linarith
    exact (mul_le_mul_of_nonneg_right this hF).trans hle
  exact_mod_cast h
