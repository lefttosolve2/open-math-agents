import OMAStatements.S_oeis_a191996

open scoped BigOperators Topology
open Filter

namespace OMA

abbrev OddPrime191996 := {p : ℕ // Nat.Prime p ∧ 2 < p}

lemma oddNth191996 (n : ℕ) : Nat.Prime (Nat.nth Nat.Prime (n + 1)) ∧
    2 < Nat.nth Nat.Prime (n + 1) := by
  refine ⟨Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, ?_⟩
  rw [← Nat.nth_prime_zero_eq_two]
  exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.zero_lt_succ n)

lemma oddNthBij191996 : Function.Bijective
    (fun n : ℕ => (⟨Nat.nth Nat.Prime (n + 1), oddNth191996 n⟩ : OddPrime191996)) := by
  constructor
  · intro a b h
    have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective (congrArg Subtype.val h)
    omega
  · intro p
    have hp : p.val ∈ Set.range (Nat.nth Nat.Prime) := by
      rw [Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
      exact p.property.1
    obtain ⟨k, hk⟩ := hp
    cases k with
    | zero =>
      rw [Nat.nth_prime_zero_eq_two] at hk
      exact (p.property.2.ne hk).elim
    | succ k =>
      exact ⟨k, Subtype.ext hk⟩

lemma oddPrimeProd191996 : Multipliable (fun p : OddPrime191996 =>
    1 - 1 / ((p.val : ℝ) - 1) ^ 2) := by
  have hinj : Function.Injective (fun p : OddPrime191996 => p.val - 1) := by
    intro p q hpq
    apply Subtype.ext
    have hp := p.property.2
    have hq := q.property.2
    change p.val - 1 = q.val - 1 at hpq
    omega
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective hinj
  have ht : Summable (fun p : OddPrime191996 => 1 / ((p.val : ℝ) - 1) ^ 2) := by
    refine hs.congr (fun p => ?_)
    have hp : 1 ≤ p.val := le_trans (by decide : 1 ≤ (2 : ℕ)) p.property.2.le
    simp [Nat.cast_sub hp]
  simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable ht.neg

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a191996.main := by
  let e : ℕ ≃ OMA.OddPrime191996 := Equiv.ofBijective _ OMA.oddNthBij191996
  have h := ((e.hasProd_iff).2 OMA.oddPrimeProd191996.hasProd).tendsto_prod_nat
  have h₂ := (tendsto_const_nhds (x := (2 : ℝ))).mul h
  change Tendsto (fun n : ℕ => ((OMA.S_oeis_a191996.r (n + 1)) : ℝ)) atTop
    (𝓝 OMA.S_oeis_a191996.hardyLittlewoodConstant)
  refine h₂.congr (fun n => ?_)
  rw [OMA.S_oeis_a191996.r]
  push_cast
  congr 1
  refine Finset.prod_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Ico.mpr (by omega)
  · intro i hi j hj hij
    omega
  · intro j hj
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Ico.mp hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl
