import OMAStatements.S_mo_263680
import Mathlib

/-!
The specialization counts symmetric matrices by their total entry sum, first by
the diagonal and strict upper triangle and then by the terminal shape of the
symmetric growth diagram. Interlacing chains at a fixed shape give a determinant
whose factors are the hook-content product. Polynomial interpolation extends
the specialization to rational weights, and the even-cycle factor gives the
two-variable identity.
-/

namespace HookContent

open scoped BigOperators
open Equiv Finset

private def nontrivialParts {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  p.parts.filter fun i => 2 ≤ i

/-- Restore fixed points from the nontrivial cycle sizes and the total size. -/
private lemma parts_split {n : ℕ} (p : Nat.Partition n) :
    p.parts = nontrivialParts p +
      Multiset.replicate (n - (nontrivialParts p).sum) 1 := by
  let small := p.parts.filter fun i => ¬ 2 ≤ i
  have hparts : nontrivialParts p + small = p.parts :=
    Multiset.filter_add_not _ _
  have hall : ∀ a ∈ small, a = 1 := by
    intro a ha
    have ha' := Multiset.mem_filter.mp ha
    have hp := p.parts_pos ha'.1
    omega
  have hs : small = Multiset.replicate small.card 1 := Multiset.eq_replicate_of_mem hall
  have hcount : (nontrivialParts p).sum + small.card = n := by
    have he := congrArg Multiset.sum hparts
    rw [Multiset.sum_add, p.parts_sum, hs, Multiset.sum_replicate] at he
    simpa [nsmul_eq_mul] using he
  calc
    p.parts = nontrivialParts p + small := hparts.symm
    _ = nontrivialParts p + Multiset.replicate (n - (nontrivialParts p).sum) 1 := by
      congr 1
      rw [← show small.card = n - (nontrivialParts p).sum by omega]
      exact hs

private lemma partition_eq_iff {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Perm α) (p : (Fintype.card α).Partition) :
    σ.partition = p ↔ σ.cycleType = nontrivialParts p := by
  constructor
  · rintro rfl
    exact Equiv.Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    apply Nat.Partition.ext
    rw [Equiv.Perm.parts_partition, ← Equiv.Perm.sum_cycleType, h]
    exact (parts_split p).symm

/-- Size of the centralizer of a permutation with the indicated partition. -/
private def denominator {n : ℕ} (p : Nat.Partition n) : ℕ :=
  let m := nontrivialParts p
  (n - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial

private lemma denominator_eq {n : ℕ} (p : Nat.Partition n) :
    denominator p = p.parts.prod *
      ∏ a ∈ p.parts.toFinset, (p.parts.count a).factorial := by
  let m := nontrivialParts p
  let c := n - m.sum
  let f := m + Multiset.replicate c 1
  have hp : p.parts = f := parts_split p
  have hnot : 1 ∉ m := by
    intro h
    have h' := (Multiset.mem_filter.mp h).2
    omega
  have hsub : f.toFinset ⊆ insert 1 m.toFinset := by
    intro a ha
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ha) with hm | hc
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hm)
    · simp [Multiset.eq_of_mem_replicate hc]
  have hfac : (∏ a ∈ f.toFinset, (f.count a).factorial) =
      c.factorial * ∏ a ∈ m.toFinset, (m.count a).factorial := by
    calc
      _ = ∏ a ∈ insert 1 m.toFinset, (f.count a).factorial := by
        apply Finset.prod_subset hsub
        intro a _ h
        rw [Multiset.count_eq_zero_of_notMem (fun i => h (Multiset.mem_toFinset.mpr i))]
        rfl
      _ = _ := by
        rw [Finset.prod_insert (fun h => hnot (Multiset.mem_toFinset.mp h))]
        congr 1
        · change (Multiset.count 1 (m + Multiset.replicate c 1)).factorial = _
          rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot,
            Multiset.count_replicate_self, zero_add]
        · apply Finset.prod_congr rfl
          intro a ha
          have ha1 : 1 ≠ a := fun he => hnot (he ▸ Multiset.mem_toFinset.mp ha)
          change (Multiset.count a (m + Multiset.replicate c 1)).factorial = _
          rw [Multiset.count_add, Multiset.count_replicate, if_neg ha1, add_zero]
  rw [hp, hfac]
  change c.factorial * m.prod * _ = (m + Multiset.replicate c 1).prod * (c.factorial * _)
  simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one]
  ring

private lemma denominator_pos {n : ℕ} (p : Nat.Partition n) :
    0 < denominator p := by
  unfold denominator
  dsimp
  have hp : 0 < (nontrivialParts p).prod :=
    Multiset.prod_pos fun i hi => p.parts_pos (Multiset.mem_filter.mp hi).1
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hp)
    (Finset.prod_pos fun i _ => Nat.factorial_pos _)

private lemma fiber_card_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : (Fintype.card α).Partition) :
    ((univ : Finset (Perm α)).filter (fun σ => σ.partition = p)).card *
      denominator p = (Fintype.card α).factorial := by
  have hm : (nontrivialParts p).sum ≤ Fintype.card α := by
    have h := congrArg Multiset.sum (parts_split p)
    rw [Multiset.sum_add, p.parts_sum] at h
    omega
  have hmin : ∀ a ∈ nontrivialParts p, 2 ≤ a := by
    intro a ha
    exact (Multiset.mem_filter.mp ha).2
  have hc : (nontrivialParts p).sum ≤ Fintype.card α ∧
      ∀ a ∈ nontrivialParts p, 2 ≤ a := ⟨hm, hmin⟩
  simpa only [partition_eq_iff, denominator, if_pos hc] using
    (Equiv.Perm.card_of_cycleType_mul_eq α (nontrivialParts p))

/-- Group a weighted permutation average by its cycle partition, including fixed points. -/
theorem weighted_average_by_partition {α : Type*} [Fintype α] [DecidableEq α]
    (weight : (Fintype.card α).Partition → ℚ) :
    (∑ σ : Perm α, weight σ.partition) / ((Fintype.card α).factorial : ℚ) =
      ∑ p : (Fintype.card α).Partition, weight p / (denominator p : ℚ) := by
  classical
  have hf : (((Fintype.card α).factorial : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (Fintype.card α)
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun σ : Perm α => σ.partition)
    (s := univ) (t := univ) (fun _ _ => mem_univ _) weight, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hcard : (((univ : Finset (Perm α)).filter (fun σ => σ.partition = p)).card : ℚ) *
      (denominator p : ℚ) = ((Fintype.card α).factorial : ℚ) := by
    exact_mod_cast fiber_card_mul p
  have hden : ((denominator p : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (denominator_pos p).ne'
  simp only [Finset.sum_const, nsmul_eq_mul]
  field_simp
  linear_combination weight p * hcard

/-- Each length contributes its weight divided by its length and the multiplicity factorial. -/
def localWeight (w : ℕ → ℚ) (size count : ℕ) : ℚ :=
  (w size / (size : ℚ)) ^ count / (count.factorial : ℚ)

private lemma weight_div_denominator {n : ℕ} (w : ℕ → ℚ) (p : Nat.Partition n) :
    (p.parts.map w).prod / (denominator p : ℚ) = p.parts.toFinsupp.prod (localWeight w) := by
  classical
  simp only [denominator_eq, Nat.cast_mul, Nat.cast_prod, Finsupp.prod,
    Multiset.toFinsupp_support, Multiset.toFinsupp_apply, localWeight, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_div,
    Finset.prod_multiset_map_count]
  congr 1
  have hm : (p.parts.prod : ℚ) = ∏ a ∈ p.parts.toFinset, (a : ℚ) ^ p.parts.count a := by
    rw [Finset.prod_multiset_count]
    simp [Nat.cast_prod]
  rw [hm]

def cycleAverage (w : ℕ → ℚ) (n : ℕ) : ℚ :=
  (∑ σ : Perm (Fin n), (σ.partition.parts.map w).prod) / (n.factorial : ℚ)

open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

/-- Euler product for a permutation weighted multiplicatively over all its cycles. -/
theorem cycle_average_hasProd (w : ℕ → ℚ) :
    HasProd (fun i : ℕ =>
      (1 : ℚ⟦X⟧) + ∑' j, localWeight w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1)))
      (PowerSeries.mk (cycleAverage w)) := by
  have heq : Nat.Partition.genFun (localWeight w) = PowerSeries.mk (cycleAverage w) := by
    ext n
    rw [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk]
    simp_rw [← weight_div_denominator]
    let e : (Fintype.card (Fin n)).Partition ≃ n.Partition :=
      { toFun := fun p => ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin n)⟩
        invFun := fun p => ⟨p.parts, p.parts_pos, p.parts_sum.trans (Fintype.card_fin n).symm⟩
        left_inv := fun _ => Nat.Partition.ext rfl
        right_inv := fun _ => Nat.Partition.ext rfl }
    calc
      _ = ∑ p : (Fintype.card (Fin n)).Partition,
          (p.parts.map w).prod / (denominator p : ℚ) := by
        symm
        apply Fintype.sum_equiv e
        intro p
        rw [denominator_eq, denominator_eq]
        rfl
      _ = cycleAverage w n := by
        unfold cycleAverage
        rw [← weighted_average_by_partition (α := Fin n) (fun p => (p.parts.map w).prod)]
        exact congrArg (fun d : ℕ =>
          (∑ σ : Perm (Fin n), (σ.partition.parts.map w).prod) / (d.factorial : ℚ))
          (Fintype.card_fin n)
  rw [← heq]
  exact Nat.Partition.hasProd_genFun (localWeight w)

private noncomputable def cycleFactor (i : ℕ) (a : ℚ) : ℚ⟦X⟧ :=
  expand (i + 1) (Nat.succ_ne_zero i) (rescale (a / (i + 1 : ℕ)) (exp ℚ))

private lemma cycleFactor_eq (w : ℕ → ℚ) (i : ℕ) :
    (1 : ℚ⟦X⟧) + (∑' j, localWeight w (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) =
      cycleFactor i (w (i + 1)) := by
  ext n
  rw [map_add, (Nat.Partition.summable_genFun_term (localWeight w) i).map_tsum _
    (WithPiTopology.continuous_coeff _ _)]
  simp only [map_smul, coeff_X_pow, coeff_one, smul_eq_mul]
  by_cases hd : (i + 1) ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [cycleFactor, coeff_expand_mul, coeff_rescale, coeff_exp, Algebra.algebraMap_self_apply]
    cases m with
    | zero =>
      simp
    | succ m =>
      have hh : (i + 1) * (m + 1) ≠ 0 := by positivity
      rw [if_neg hh, zero_add, tsum_eq_single m]
      · simp [localWeight, div_eq_mul_inv]
      · intro j hj
        have he : (i + 1) * (m + 1) ≠ (i + 1) * (j + 1) := by
          intro he
          have := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) he
          omega
        simp [he]
  · have hn : n ≠ 0 := fun hz => hd (hz ▸ dvd_zero _)
    rw [cycleFactor, coeff_expand_of_not_dvd _ _ _ hd, if_neg hn, zero_add]
    have he (j : ℕ) : n ≠ (i + 1) * (j + 1) := fun h => hd ⟨j + 1, h⟩
    simp [he]

private lemma cycleFactor_add (i : ℕ) (a b : ℚ) :
    cycleFactor i (a + b) = cycleFactor i a * cycleFactor i b := by
  unfold cycleFactor
  rw [← map_mul, exp_mul_exp_eq_exp_add, add_div]

private theorem cycle_average_product (u : ℕ → ℚ) :
    HasProd (fun i => cycleFactor i (u (i + 1))) (PowerSeries.mk (cycleAverage u)) :=
  (cycle_average_hasProd u).congr_fun fun i => (cycleFactor_eq u i).symm

/-- Adding the weight of each possible cycle length convolves the normalized averages. -/
theorem cycle_average_add (w v : ℕ → ℚ) :
    PowerSeries.mk (cycleAverage (w + v)) =
      PowerSeries.mk (cycleAverage w) * PowerSeries.mk (cycleAverage v) := by
  apply (cycle_average_product (w + v)).unique
  exact ((cycle_average_product w).mul (cycle_average_product v)).congr_fun
    fun i => cycleFactor_add i _ _

theorem cycle_average_convolution (w v : ℕ → ℚ) (n : ℕ) :
    cycleAverage (w + v) n =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, cycleAverage w ab.1 * cycleAverage v ab.2 := by
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_mul] using
    congrArg (PowerSeries.coeff n) (cycle_average_add w v)

def parityWeight (t q : ℚ) (i : ℕ) : ℚ := if Odd i then t else q

def evenWeight (r : ℚ) (i : ℕ) : ℚ := if Odd i then 0 else r

private theorem multiset_parityWeight (s : Multiset ℕ) (t q : ℚ) :
    (s.map (parityWeight t q)).prod =
      t ^ (s.filter Odd).card * q ^ (s.filter Even).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    by_cases hi : Odd i
    · have he : ¬ Even i := Nat.not_even_iff_odd.mpr hi
      simp [parityWeight, hi, he, ih, pow_succ, mul_left_comm, mul_comm]
    · have he : Even i := Nat.not_odd_iff_even.mp hi
      simp [parityWeight, hi, he, ih, pow_succ, mul_assoc, mul_comm]

theorem cycle_average_parity (n : ℕ) (t q : ℚ) :
    cycleAverage (parityWeight t q) n =
      (∑ σ : Perm (Fin n),
        t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
        (n.factorial : ℚ) := by
  simp only [cycleAverage, multiset_parityWeight]

/-- Reduce the exact odd/even permutation average to the specialization q = q₀
and a series containing only even cycle lengths. -/
theorem odd_even_convolution_from (n : ℕ) (t q₀ q : ℚ) :
    (∑ σ : Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
      (n.factorial : ℚ) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n,
        cycleAverage (parityWeight t q₀) ab.1 *
          cycleAverage (evenWeight (q - q₀)) ab.2 := by
  have hw : parityWeight t q₀ + evenWeight (q - q₀) = parityWeight t q := by
    funext i
    by_cases h : Odd i <;> simp [parityWeight, evenWeight, h]
  rw [← cycle_average_convolution, hw, cycleAverage]
  simp only [multiset_parityWeight]

private theorem cycle_average_one (n : ℕ) : cycleAverage (fun _ => 1) n = 1 := by
  simp [cycleAverage, Multiset.map_const', Fintype.card_perm, Nat.factorial_ne_zero]

private theorem cycle_average_positive_nat (d : ℕ) :
    PowerSeries.mk (cycleAverage (fun _ => ((d + 1 : ℕ) : ℚ))) =
      (PowerSeries.mk 1 : ℚ⟦X⟧) ^ (d + 1) := by
  have hone : PowerSeries.mk (cycleAverage (fun _ => 1)) = (PowerSeries.mk 1 : ℚ⟦X⟧) := by
    ext n
    simp [cycle_average_one]
  induction d with
  | zero => simpa using hone
  | succ d ih =>
    have hweights : (fun _ : ℕ => ((d + 1 + 1 : ℕ) : ℚ)) =
        (fun _ => ((d + 1 : ℕ) : ℚ)) + (fun _ => 1) := by
      funext _
      simp
    rw [show d.succ + 1 = d + 1 + 1 by rfl, hweights, cycle_average_add, ih, hone]
    exact (pow_succ (PowerSeries.mk 1 : ℚ⟦X⟧) (d + 1)).symm

/-- The degree-n coefficient for uniform cycle weight is a rising factorial. -/
theorem cycle_average_constant (a : ℚ) (n : ℕ) :
    cycleAverage (fun _ => a) n = (ascPochhammer ℚ n).eval a / (n.factorial : ℚ) := by
  let p : Polynomial ℚ := ∑ σ : Perm (Fin n), Polynomial.X ^ σ.partition.parts.card
  have hp (b : ℚ) : p.eval b =
      ∑ σ : Perm (Fin n), (σ.partition.parts.map (fun _ => b)).prod := by
    simp [p, Polynomial.eval_finsetSum, Multiset.map_const', Multiset.prod_replicate]
  have hnat (d : ℕ) : p.eval ((d + 1 : ℕ) : ℚ) = (ascPochhammer ℚ n).eval ((d + 1 : ℕ) : ℚ) := by
    have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hseries := cycle_average_positive_nat d
    rw [PowerSeries.mk_one_pow_eq_mk_choose_add] at hseries
    have h := congrArg (PowerSeries.coeff n) hseries
    simp only [PowerSeries.coeff_mk] at h
    rw [cycleAverage] at h
    rw [hp, ← Nat.cast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    rw [div_eq_iff hf, Nat.choose_symm_add, mul_comm] at h
    exact h
  have heq : p = ascPochhammer ℚ n := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun d : ℕ => ((d + 1 : ℕ) : ℚ)) := by
      intro x y h
      change ((x + 1 : ℕ) : ℚ) = ((y + 1 : ℕ) : ℚ) at h
      have hxy : x + 1 = y + 1 := by exact_mod_cast h
      omega
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨d, rfl⟩
      exact hnat d)
  rw [cycleAverage, ← hp, heq]

private theorem continuous_expand_two :
    Continuous (expand 2 (by decide) (R := ℚ) : ℚ⟦X⟧ → ℚ⟦X⟧) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto (expand 2 (by decide) (R := ℚ)) (𝓝 p) (𝓝 (expand 2 (by decide) p))
  rw [WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n
  by_cases hn : 2 ∣ n
  · simpa only [PowerSeries.coeff_expand, if_pos hn] using
      (WithPiTopology.continuous_coeff ℚ (n / 2)).tendsto p
  · simp only [PowerSeries.coeff_expand, if_neg hn]
    exact tendsto_const_nhds

private theorem cycleFactor_zero (i : ℕ) : cycleFactor i 0 = 1 := by
  simp [cycleFactor, constantCoeff_exp]

/-- Restricting to even cycles amounts to doubling all lengths and halving the weight. -/
theorem even_cycle_average_expand (a : ℚ) :
    PowerSeries.mk (cycleAverage (evenWeight a)) =
      expand 2 (by decide) (PowerSeries.mk (cycleAverage (fun _ => a / 2))) := by
  let g : ℕ → ℕ := fun i => 2 * i + 1
  have hginj : Function.Injective g := by
    intro i j hij
    dsimp [g] at hij
    omega
  have houtside (j : ℕ) (hj : j ∉ Set.range g) :
      cycleFactor j (evenWeight a (j + 1)) = 1 := by
    have hodd : Odd (j + 1) := by
      rw [Nat.odd_iff]
      by_contra! h
      exact hj ⟨j / 2, by dsimp [g]; omega⟩
    simp [evenWeight, hodd, cycleFactor_zero]
  apply (cycle_average_product (evenWeight a)).unique
  apply (hginj.hasProd_iff houtside).mp
  have h := (cycle_average_product (fun _ => a / 2)).map
    (expand 2 (by decide) (R := ℚ)) continuous_expand_two
  apply h.congr_fun
  intro i
  change cycleFactor (g i) (evenWeight a (g i + 1)) =
    expand 2 (by decide) (cycleFactor i (a / 2))
  have hlen : g i + 1 = 2 * (i + 1) := by dsimp [g]; omega
  have hnot : ¬ Odd (g i + 1) := by rw [Nat.odd_iff, hlen]; omega
  have hscale : a / ((g i + 1 : ℕ) : ℚ) = (a / 2) / ((i + 1 : ℕ) : ℚ) := by
    rw [hlen, div_div]
    push_cast
    rfl
  simp only [evenWeight, if_neg hnot, cycleFactor, hscale]
  rw [← PowerSeries.expand_mul 2 (by decide) (i + 1) (Nat.succ_ne_zero i)]
  simp only [hlen]

/-- The even-cycle factor is the binomial series in X² with exponent minus a/2. -/
theorem even_cycle_average_coefficient (a : ℚ) (n : ℕ) :
    cycleAverage (evenWeight a) n =
      if 2 ∣ n then (ascPochhammer ℚ (n / 2)).eval (a / 2) / ((n / 2).factorial : ℚ) else 0 := by
  have h := congrArg (PowerSeries.coeff n) (even_cycle_average_expand a)
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_expand, cycle_average_constant] using h

/-- Express the original two-weight cycle average using only the univariate
hook-content specialization and generalized binomial coefficients. -/
theorem odd_even_binomial_from (n : ℕ) (t q₀ q : ℚ) :
    (∑ σ : Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
      (n.factorial : ℚ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((ascPochhammer ℚ r).eval ((q - q₀) / 2) / (r.factorial : ℚ)) *
          cycleAverage (parityWeight t q₀) (n - 2 * r) := by
  rw [odd_even_convolution_from n t q₀ q]
  simp_rw [even_cycle_average_coefficient]
  let A : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n
  let B := A.filter fun ab => 2 ∣ ab.2
  let binom (r : ℕ) := (ascPochhammer ℚ r).eval ((q - q₀) / 2) / (r.factorial : ℚ)
  let avg := cycleAverage (parityWeight t q₀)
  calc
    _ = ∑ ab ∈ B, avg ab.1 * binom (ab.2 / 2) := by
      dsimp only [B]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ab _
      by_cases h : 2 ∣ ab.2 <;> simp [h, binom, avg]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun r _ => (n - 2 * r, 2 * r)) ?_ ?_ ?_ ?_
      · intro r hr
        have hlt := Finset.mem_range.mp hr
        apply Finset.mem_filter.mpr
        refine ⟨?_, ⟨r, rfl⟩⟩
        change (n - 2 * r, 2 * r) ∈ Finset.HasAntidiagonal.antidiagonal n
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        dsimp
        omega
      · intro r hr s hs h
        have hh := congrArg Prod.snd h
        dsimp at hh
        omega
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hab
        change (a, b) ∈ Finset.HasAntidiagonal.antidiagonal n at ha
        have hn : a + b = n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        obtain ⟨r, rfl⟩ := hb
        refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
        exact Prod.ext (by dsimp; omega) rfl
      · intro r _
        change binom r * avg (n - 2 * r) =
          avg (n - 2 * r) * binom (2 * r / 2)
        rw [show 2 * r / 2 = r by omega, mul_comm]


/-- The convolution around the hook-content specialization. -/
theorem odd_even_binomial (n : ℕ) (t q : ℚ) :
    (∑ σ : Perm (Fin n),
      t ^ (σ.partition.parts.filter Odd).card * q ^ (σ.partition.parts.filter Even).card) /
      (n.factorial : ℚ) =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((ascPochhammer ℚ r).eval ((q - t ^ 2) / 2) / (r.factorial : ℚ)) *
          cycleAverage (parityWeight t (t ^ 2)) (n - 2 * r) :=
  odd_even_binomial_from n t (t ^ 2) q

/-- A closed expression in rising factorials for every two-weight cycle average. -/
theorem cycle_average_parity_rising (n : ℕ) (t q : ℚ) :
    cycleAverage (parityWeight t q) n =
      ∑ r ∈ Finset.range (n / 2 + 1),
        ((ascPochhammer ℚ r).eval ((q - t) / 2) / (r.factorial : ℚ)) *
          ((ascPochhammer ℚ (n - 2 * r)).eval t / ((n - 2 * r).factorial : ℚ)) := by
  have hw : parityWeight t t = fun _ : ℕ => t := by
    funext i
    simp [parityWeight]
  rw [cycle_average_parity, odd_even_binomial_from n t t q, hw]
  simp only [cycle_average_constant]

end HookContent

namespace HookContent

open OMA.S_mo_263680

/-- The Part I identity, with the exact hook lengths and contents used in the root statement. -/
def Specialization : Prop :=
  ∀ n : ℕ, ∀ t : ℚ, cycleAverage (parityWeight t (t ^ 2)) n = hookContentSum n t

/-- The merged two-weight statement is equivalent to the single-weight specialization. -/
theorem exact_reduction : (type_of% @OMA.S_mo_263680.main) ↔ Specialization := by
  constructor
  · intro h n t
    rw [cycle_average_parity, h n t (t ^ 2)]
    simp only [sub_self, zero_div]
    rw [Finset.sum_eq_single 0]
    · simp [binomialCoefficient]
    · intro r _ hr
      have hzero : (ascPochhammer ℚ r).eval 0 = 0 := by
        simp [hr]
      simp [binomialCoefficient, hzero]
    · simp
  · intro h n t q
    rw [odd_even_binomial]
    unfold Specialization at h
    simp only [binomialCoefficient, h]

end HookContent

namespace HookContent

open OMA.S_mo_263680

/-- Polynomial interpolation reduces the specialization to positive integer alphabet sizes. -/
theorem specialization_positive_iff :
    Specialization ↔ ∀ n d : ℕ,
      cycleAverage (parityWeight ((d + 1 : ℕ) : ℚ) (((d + 1 : ℕ) : ℚ) ^ 2)) n =
        hookContentSum n ((d + 1 : ℕ) : ℚ) := by
  constructor
  · intro h n d
    exact h n _
  · intro h n t
    let C : Polynomial ℚ :=
      (∑ σ : Equiv.Perm (Fin n), Polynomial.X ^
        ((σ.partition.parts.filter Odd).card + 2 * (σ.partition.parts.filter Even).card)) *
        Polynomial.C ((n.factorial : ℚ)⁻¹)
    let H : Polynomial ℚ :=
      ∑ p : Nat.Partition n, ∏ c ∈ (diagram p).cells,
        (Polynomial.X + Polynomial.C ((c.2 : ℚ) - (c.1 : ℚ))) *
          Polynomial.C ((hookLength (diagram p) c : ℚ)⁻¹)
    have hC (b : ℚ) : C.eval b = cycleAverage (parityWeight b (b ^ 2)) n := by
      rw [cycle_average_parity]
      simp [C, Polynomial.eval_finsetSum, pow_add, pow_mul, div_eq_mul_inv]
    have hH (b : ℚ) : H.eval b = hookContentSum n b := by
      simp [H, hookContentSum, Polynomial.eval_finsetSum, Polynomial.eval_prod,
        div_eq_mul_inv, add_sub_assoc]
    have heq : C = H := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinj : Function.Injective (fun d : ℕ => ((d + 1 : ℕ) : ℚ)) := by
        intro a b hab
        change ((a + 1 : ℕ) : ℚ) = ((b + 1 : ℕ) : ℚ) at hab
        have he : a + 1 = b + 1 := by exact_mod_cast hab
        omega
      exact (Set.infinite_range_of_injective hinj).mono (by
        rintro _ ⟨d, rfl⟩
        change C.eval ((d + 1 : ℕ) : ℚ) = H.eval ((d + 1 : ℕ) : ℚ)
        rw [hC, hH]
        exact h n d)
    rw [← hC, ← hH, heq]

/-- The only remaining claim is a hook-content sum at positive integer alphabet
sizes. Its left-hand side uses no permutations or formal power series. -/
theorem exact_positive_reduction :
    (type_of% @OMA.S_mo_263680.main) ↔
      ∀ n d : ℕ,
        let t := ((d + 1 : ℕ) : ℚ)
        (∑ r ∈ Finset.range (n / 2 + 1),
          binomialCoefficient ((t ^ 2 - t) / 2) r * binomialCoefficient t (n - 2 * r)) =
            hookContentSum n t := by
  rw [exact_reduction, specialization_positive_iff]
  simp only [cycle_average_parity_rising, binomialCoefficient]

end HookContent

namespace HookContent
namespace GrowthRule

open scoped BigOperators

/-- A partition written as a weakly decreasing sequence with zero tail. -/
structure Shape where
  row : ℕ → ℕ
  descending : ∀ i, row (i + 1) ≤ row i
  finite : ∃ b : ℕ, ∀ i, b ≤ i → row i = 0

instance : CoeFun Shape (fun _ => ℕ → ℕ) := ⟨Shape.row⟩

theorem Shape.ext {p q : Shape} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  exact funext h

/-- The larger shape is obtained by adding a horizontal strip to the smaller one. -/
def Horizontal (inner outer : Shape) : Prop :=
  ∀ i, outer (i + 1) ≤ inner i ∧ inner i ≤ outer i

private def lower (μ ν : Shape) (i : ℕ) : ℕ := max (μ (i + 1)) (ν (i + 1))

private def upper (μ ν : Shape) (i : ℕ) : ℕ := min (μ i) (ν i)

private def growRow (ρ μ ν : Shape) (a : ℕ) : ℕ → ℕ
  | 0 => max (μ 0) (ν 0) + a
  | i + 1 => lower μ ν i + upper μ ν i - ρ i

private def shrinkRow (μ ν out : Shape) (i : ℕ) : ℕ :=
  lower μ ν i + upper μ ν i - out (i + 1)

private theorem northwest_bounds {ρ μ ν : Shape} (hμ : Horizontal ρ μ)
    (hν : Horizontal ρ ν) (i : ℕ) :
    lower μ ν i ≤ ρ i ∧ ρ i ≤ upper μ ν i :=
  ⟨max_le (hμ i).1 (hν i).1, le_min (hμ i).2 (hν i).2⟩

private theorem southeast_bounds {μ ν out : Shape} (hμ : Horizontal μ out)
    (hν : Horizontal ν out) (i : ℕ) :
    lower μ ν i ≤ out (i + 1) ∧ out (i + 1) ≤ upper μ ν i :=
  ⟨max_le (hμ (i + 1)).2 (hν (i + 1)).2, le_min (hμ i).1 (hν i).1⟩

private theorem grow_succ_bounds {ρ μ ν : Shape} (hμ : Horizontal ρ μ)
    (hν : Horizontal ρ ν) (a i : ℕ) :
    lower μ ν i ≤ growRow ρ μ ν a (i + 1) ∧
      growRow ρ μ ν a (i + 1) ≤ upper μ ν i := by
  obtain ⟨hl, hu⟩ := northwest_bounds hμ hν i
  change lower μ ν i ≤ lower μ ν i + upper μ ν i - ρ i ∧
    lower μ ν i + upper μ ν i - ρ i ≤ upper μ ν i
  omega

private theorem grow_row_lower {ρ μ ν : Shape} (hμ : Horizontal ρ μ)
    (hν : Horizontal ρ ν) (a i : ℕ) :
    max (μ i) (ν i) ≤ growRow ρ μ ν a i := by
  cases i with
  | zero =>
    change max (μ 0) (ν 0) ≤ max (μ 0) (ν 0) + a
    omega
  | succ i => exact (grow_succ_bounds hμ hν a i).1

private theorem shrink_bounds {μ ν out : Shape} (hμ : Horizontal μ out)
    (hν : Horizontal ν out) (i : ℕ) :
    lower μ ν i ≤ shrinkRow μ ν out i ∧ shrinkRow μ ν out i ≤ upper μ ν i := by
  obtain ⟨hl, hu⟩ := southeast_bounds hμ hν i
  unfold shrinkRow
  omega

/-- Fomin's forward local rule for one entry of a nonnegative integer matrix. -/
def grow (ρ μ ν : Shape) (hμ : Horizontal ρ μ) (hν : Horizontal ρ ν) (a : ℕ) : Shape where
  row := growRow ρ μ ν a
  descending i := (grow_succ_bounds hμ hν a i).2.trans
    ((min_le_left _ _).trans ((le_max_left _ _).trans (grow_row_lower hμ hν a i)))
  finite := by
    obtain ⟨bm, hm⟩ := μ.finite
    obtain ⟨bn, hn⟩ := ν.finite
    refine ⟨max bm bn + 1, ?_⟩
    intro i hi
    cases i with
    | zero => omega
    | succ j =>
      have hmj : bm ≤ j := (le_max_left bm bn).trans (by omega)
      have hnj : bn ≤ j := (le_max_right bm bn).trans (by omega)
      change growRow ρ μ ν a (j + 1) = 0
      simp [growRow, lower, upper, hm j hmj, hn j hnj,
        hm (j + 1) (by omega), hn (j + 1) (by omega)]

theorem horizontal_grow_left {ρ μ ν : Shape} (hμ : Horizontal ρ μ)
    (hν : Horizontal ρ ν) (a : ℕ) :
    Horizontal μ (grow ρ μ ν hμ hν a) := fun i =>
  ⟨(grow_succ_bounds hμ hν a i).2.trans (min_le_left _ _),
    (le_max_left _ _).trans (grow_row_lower hμ hν a i)⟩

theorem horizontal_grow_right {ρ μ ν : Shape} (hμ : Horizontal ρ μ)
    (hν : Horizontal ρ ν) (a : ℕ) :
    Horizontal ν (grow ρ μ ν hμ hν a) := fun i =>
  ⟨(grow_succ_bounds hμ hν a i).2.trans (min_le_right _ _),
    (le_max_right _ _).trans (grow_row_lower hμ hν a i)⟩

/-- Recover the northwest shape from the other three corners. -/
def shrink (μ ν out : Shape) (hμ : Horizontal μ out) (hν : Horizontal ν out) : Shape where
  row := shrinkRow μ ν out
  descending i := (shrink_bounds hμ hν (i + 1)).2.trans
    ((min_le_left _ _).trans ((le_max_left _ _).trans (shrink_bounds hμ hν i).1))
  finite := by
    obtain ⟨bm, hm⟩ := μ.finite
    obtain ⟨bn, hn⟩ := ν.finite
    refine ⟨max bm bn, ?_⟩
    intro i hi
    have hmi : bm ≤ i := (le_max_left _ _).trans hi
    have hni : bn ≤ i := (le_max_right _ _).trans hi
    simp [shrinkRow, lower, upper, hm i hmi, hn i hni,
      hm (i + 1) (by omega), hn (i + 1) (by omega)]

theorem horizontal_shrink_left {μ ν out : Shape} (hμ : Horizontal μ out)
    (hν : Horizontal ν out) : Horizontal (shrink μ ν out hμ hν) μ := fun i =>
  ⟨(le_max_left _ _).trans (shrink_bounds hμ hν i).1,
    (shrink_bounds hμ hν i).2.trans (min_le_left _ _)⟩

theorem horizontal_shrink_right {μ ν out : Shape} (hμ : Horizontal μ out)
    (hν : Horizontal ν out) : Horizontal (shrink μ ν out hμ hν) ν := fun i =>
  ⟨(le_max_right _ _).trans (shrink_bounds hμ hν i).1,
    (shrink_bounds hμ hν i).2.trans (min_le_right _ _)⟩

/-- Recover the scalar entry from the first parts of the northeast and side shapes. -/
def entry (μ ν out : Shape) : ℕ := out 0 - max (μ 0) (ν 0)

theorem grow_comm (ρ μ ν : Shape) (hμ : Horizontal ρ μ) (hν : Horizontal ρ ν)
    (a : ℕ) : grow ρ μ ν hμ hν a = grow ρ ν μ hν hμ a := by
  apply Shape.ext
  intro i
  cases i with
  | zero => change max (μ 0) (ν 0) + a = max (ν 0) (μ 0) + a
            rw [max_comm]
  | succ i =>
    change lower μ ν i + upper μ ν i - ρ i = lower ν μ i + upper ν μ i - ρ i
    simp [lower, upper, max_comm, min_comm]

theorem shrink_grow (ρ μ ν : Shape) (hμ : Horizontal ρ μ) (hν : Horizontal ρ ν)
    (a : ℕ) :
    shrink μ ν (grow ρ μ ν hμ hν a)
      (horizontal_grow_left hμ hν a) (horizontal_grow_right hμ hν a) = ρ := by
  apply Shape.ext
  intro i
  change lower μ ν i + upper μ ν i - (lower μ ν i + upper μ ν i - ρ i) = ρ i
  have hu := (northwest_bounds hμ hν i).2
  omega

theorem entry_grow (ρ μ ν : Shape) (hμ : Horizontal ρ μ) (hν : Horizontal ρ ν)
    (a : ℕ) : entry μ ν (grow ρ μ ν hμ hν a) = a := by
  change max (μ 0) (ν 0) + a - max (μ 0) (ν 0) = a
  omega

theorem grow_shrink (μ ν out : Shape) (hμ : Horizontal μ out) (hν : Horizontal ν out) :
    grow (shrink μ ν out hμ hν) μ ν (horizontal_shrink_left hμ hν)
      (horizontal_shrink_right hμ hν) (entry μ ν out) = out := by
  apply Shape.ext
  intro i
  cases i with
  | zero =>
    change max (μ 0) (ν 0) + (out 0 - max (μ 0) (ν 0)) = out 0
    have h0 : max (μ 0) (ν 0) ≤ out 0 := max_le (hμ 0).2 (hν 0).2
    omega
  | succ i =>
    change lower μ ν i + upper μ ν i -
      (lower μ ν i + upper μ ν i - out (i + 1)) = out (i + 1)
    have hu := (southeast_bounds hμ hν i).2
    omega

/-- A matrix entry and its two smaller strips are equivalent to the two larger strips. -/
def cellEquiv (μ ν : Shape) :
    ({ρ : Shape // Horizontal ρ μ ∧ Horizontal ρ ν} × ℕ) ≃
      {out : Shape // Horizontal μ out ∧ Horizontal ν out} where
  toFun p := ⟨grow p.1.1 μ ν p.1.2.1 p.1.2.2 p.2,
    horizontal_grow_left p.1.2.1 p.1.2.2 p.2, horizontal_grow_right p.1.2.1 p.1.2.2 p.2⟩
  invFun q := (⟨shrink μ ν q.1 q.2.1 q.2.2,
    horizontal_shrink_left q.2.1 q.2.2, horizontal_shrink_right q.2.1 q.2.2⟩, entry μ ν q.1)
  left_inv p := Prod.ext (Subtype.ext (shrink_grow p.1.1 μ ν p.1.2.1 p.1.2.2 p.2))
    (entry_grow p.1.1 μ ν p.1.2.1 p.1.2.2 p.2)
  right_inv q := Subtype.ext (grow_shrink μ ν q.1 q.2.1 q.2.2)

noncomputable def Shape.weight (p : Shape) : ℕ := by
  classical
  exact ∑ i ∈ Finset.range (Nat.find p.finite), p i

theorem Shape.weight_eq (p : Shape) {b : ℕ} (hb : ∀ i, b ≤ i → p i = 0) :
    p.weight = ∑ i ∈ Finset.range b, p i := by
  classical
  unfold Shape.weight
  apply Finset.sum_subset (Finset.range_mono (Nat.find_min' p.finite hb))
  intro i _ hi
  have h : Nat.find p.finite ≤ i :=
    Nat.le_of_not_gt fun hlt => hi (Finset.mem_range.mpr hlt)
  exact Nat.find_spec p.finite i h

/-- The local rule adds exactly the cell entry to the inclusion-exclusion weight. -/
theorem grow_weight (ρ μ ν : Shape) (hμ : Horizontal ρ μ) (hν : Horizontal ρ ν) (a : ℕ) :
    (grow ρ μ ν hμ hν a).weight + ρ.weight = μ.weight + ν.weight + a := by
  obtain ⟨bm, hm⟩ := μ.finite
  obtain ⟨bn, hn⟩ := ν.finite
  obtain ⟨br, hr⟩ := ρ.finite
  let b := max (max bm bn) br
  have hbμ (i : ℕ) (hi : b ≤ i) : μ i = 0 :=
    hm i (((le_max_left bm bn).trans (le_max_left _ _)).trans hi)
  have hbν (i : ℕ) (hi : b ≤ i) : ν i = 0 :=
    hn i (((le_max_right bm bn).trans (le_max_left _ _)).trans hi)
  have hbρ (i : ℕ) (hi : b ≤ i) : ρ i = 0 := hr i ((le_max_right _ _).trans hi)
  let out := grow ρ μ ν hμ hν a
  have hbOut (i : ℕ) (hi : b + 1 ≤ i) : out i = 0 := by
    cases i with
    | zero => omega
    | succ i =>
      change lower μ ν i + upper μ ν i - ρ i = 0
      simp [lower, upper, hbμ i (by omega), hbν i (by omega),
        hbμ (i + 1) (by omega), hbν (i + 1) (by omega)]
  have hshiftSum :
      (∑ i ∈ Finset.range b, out (i + 1)) + (∑ i ∈ Finset.range b, ρ i) =
        (∑ i ∈ Finset.range b, max (μ (i + 1)) (ν (i + 1))) +
          (∑ i ∈ Finset.range b, min (μ i) (ν i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change lower μ ν i + upper μ ν i - ρ i + ρ i = lower μ ν i + upper μ ν i
    have hu := (northwest_bounds hμ hν i).2
    omega
  have hshiftMax :
      (∑ i ∈ Finset.range b, max (μ i) (ν i)) =
        (∑ i ∈ Finset.range b, max (μ (i + 1)) (ν (i + 1))) + max (μ 0) (ν 0) := by
    calc
      _ = ∑ i ∈ Finset.range (b + 1), max (μ i) (ν i) := by
        rw [Finset.sum_range_succ, hbμ b le_rfl, hbν b le_rfl]
        simp
      _ = _ := Finset.sum_range_succ' (fun i => max (μ i) (ν i)) b
  have hsum :
      (∑ i ∈ Finset.range b, max (μ i) (ν i)) + (∑ i ∈ Finset.range b, min (μ i) (ν i)) =
        (∑ i ∈ Finset.range b, μ i) + (∑ i ∈ Finset.range b, ν i) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by omega)
  have h0 : out 0 = max (μ 0) (ν 0) + a := rfl
  change out.weight + ρ.weight = μ.weight + ν.weight + a
  rw [Shape.weight_eq out hbOut, Shape.weight_eq ρ hbρ, Shape.weight_eq μ hbμ,
    Shape.weight_eq ν hbν, Finset.sum_range_succ' _ b, h0]
  omega

end GrowthRule
end HookContent

namespace HookContent.GrowthRule

open scoped BigOperators

/-- The empty partition at each vertex on the two initial edges. -/
def empty : Shape where
  row := 0
  descending _ := le_rfl
  finite := ⟨0, fun _ _ => rfl⟩

@[simp]
theorem empty_row (i : ℕ) : empty i = 0 := rfl

@[simp]
theorem empty_weight : empty.weight = 0 := by
  rw [Shape.weight_eq empty (b := 0) (fun _ _ => rfl)]
  simp

private theorem horizontal_empty_empty : Horizontal empty empty :=
  fun _ => ⟨le_rfl, le_rfl⟩

/-- A horizontal boundary beginning with the empty partition. -/
structure Row where
  shape : ℕ → Shape
  start : shape 0 = empty
  step : ∀ j : ℕ, Horizontal (shape j) (shape (j + 1))

private def zeroRow : Row where
  shape _ := empty
  start := rfl
  step _ := horizontal_empty_empty

private def nextShape (prev : Row) (entries : ℕ → ℕ) :
    (j : ℕ) → {p : Shape // Horizontal (prev.shape j) p}
  | 0 => ⟨empty, by rw [prev.start]; exact horizontal_empty_empty⟩
  | j + 1 =>
    let west := nextShape prev entries j
    ⟨grow (prev.shape j) (prev.shape (j + 1)) west.1 (prev.step j) west.2 (entries j),
      horizontal_grow_left (prev.step j) west.2 (entries j)⟩

private def nextRow (prev : Row) (entries : ℕ → ℕ) : Row where
  shape j := (nextShape prev entries j).1
  start := rfl
  step j := horizontal_grow_right (prev.step j) (nextShape prev entries j).2 (entries j)

private def rows (A : ℕ → ℕ → ℕ) : ℕ → Row
  | 0 => zeroRow
  | i + 1 => nextRow (rows A i) (A i)

/-- The forward diagram, evaluated on successive rows of the input matrix. -/
def grid (A : ℕ → ℕ → ℕ) (i j : ℕ) : Shape := (rows A i).shape j

@[simp]
theorem grid_zero_left (A : ℕ → ℕ → ℕ) (j : ℕ) : grid A 0 j = empty := rfl

@[simp]
theorem grid_zero_right (A : ℕ → ℕ → ℕ) (i : ℕ) : grid A i 0 = empty :=
  (rows A i).start

theorem grid_horizontal (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    Horizontal (grid A i j) (grid A i (j + 1)) :=
  (rows A i).step j

theorem grid_vertical (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    Horizontal (grid A i j) (grid A (i + 1) j) :=
  (nextShape (rows A i) (A i) j).2

theorem grid_cell (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    grid A (i + 1) (j + 1) =
      grow (grid A i j) (grid A i (j + 1)) (grid A (i + 1) j)
        (grid_horizontal A i j) (grid_vertical A i j) (A i j) :=
  rfl

theorem grow_congr {ρ μ ν ρ' μ' ν' : Shape}
    {hμ : Horizontal ρ μ} {hν : Horizontal ρ ν}
    {hμ' : Horizontal ρ' μ'} {hν' : Horizontal ρ' ν'}
    (hρ : ρ = ρ') (hm : μ = μ') (hn : ν = ν') (a : ℕ) :
    grow ρ μ ν hμ hν a = grow ρ' μ' ν' hμ' hν' a := by
  subst ρ'
  subst μ'
  subst ν'
  rfl

/-- Transposing the input transposes the entire forward diagram. -/
theorem grid_transpose (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    grid (fun x y => A y x) i j = grid A j i := by
  induction i generalizing j with
  | zero => simp
  | succ i hi =>
    induction j with
    | zero => simp
    | succ j hj =>
      rw [grid_cell, grid_cell]
      calc
        _ = grow (grid A j i) (grid A (j + 1) i) (grid A j (i + 1))
          (grid_vertical A j i) (grid_horizontal A j i) (A j i) :=
          grow_congr (hi j) (hi (j + 1)) hj (A j i)
        _ = _ := grow_comm _ _ _ _ _ _

/-- Total of the rectangle with i rows and j columns. -/
def rectangleWeight (A : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ x ∈ Finset.range i, ∑ y ∈ Finset.range j, A x y

private theorem rectangleWeight_step (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    rectangleWeight A (i + 1) (j + 1) + rectangleWeight A i j =
      rectangleWeight A i (j + 1) + rectangleWeight A (i + 1) j + A i j := by
  unfold rectangleWeight
  conv_lhs =>
    rw [Finset.sum_range_succ (fun x => ∑ y ∈ Finset.range (j + 1), A x y) i]
    rw [Finset.sum_range_succ (A i) j]
  conv_rhs =>
    rw [Finset.sum_range_succ (fun x => ∑ y ∈ Finset.range j, A x y) i]
  omega

/-- The partition at a vertex has the same weight as its input rectangle. -/
theorem grid_weight (A : ℕ → ℕ → ℕ) (i j : ℕ) :
    (grid A i j).weight = rectangleWeight A i j := by
  induction i generalizing j with
  | zero => simp [rectangleWeight]
  | succ i hi =>
    induction j with
    | zero => simp [rectangleWeight]
    | succ j hj =>
      have h := grow_weight (grid A i j) (grid A i (j + 1)) (grid A (i + 1) j)
        (grid_horizontal A i j) (grid_vertical A i j) (A i j)
      rw [← grid_cell A i j, hi j, hi (j + 1), hj] at h
      have hrect := rectangleWeight_step A i j
      omega

end HookContent.GrowthRule

namespace HookContent.GrowthRule

/-- A sequence of strips read backwards from the last shape. -/
structure ReverseRow where
  shape : ℕ → Shape
  step : ∀ j : ℕ, Horizontal (shape (j + 1)) (shape j)

private theorem horizontal_refl (p : Shape) : Horizontal p p :=
  fun i => ⟨p.descending i, le_rfl⟩

private theorem horizontal_empty {p : Shape} (h : Horizontal p empty) : p = empty := by
  apply Shape.ext
  intro i
  have hi := (h i).2
  simpa using (show p i = 0 from Nat.eq_zero_of_le_zero hi)

private def previousShape (below : ReverseRow) (right : Shape)
    (h : Horizontal right (below.shape 0)) :
    (j : ℕ) → {p : Shape // Horizontal p (below.shape j)}
  | 0 => ⟨right, h⟩
  | j + 1 =>
    let east := previousShape below right h j
    ⟨shrink east.1 (below.shape (j + 1)) (below.shape j) east.2 (below.step j),
      horizontal_shrink_right east.2 (below.step j)⟩

private def previousRow (below : ReverseRow) (right : Shape)
    (h : Horizontal right (below.shape 0)) : ReverseRow where
  shape j := (previousShape below right h j).1
  step j := horizontal_shrink_left (previousShape below right h j).2 (below.step j)

private def reverseRows (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0) :
    (i : ℕ) → {r : ReverseRow // r.shape 0 = right.shape i}
  | 0 => ⟨bottom, same⟩
  | i + 1 =>
    let below := reverseRows bottom right same i
    let h : Horizontal (right.shape (i + 1)) (below.1.shape 0) :=
      below.2.symm ▸ right.step i
    ⟨previousRow below.1 (right.shape (i + 1)) h, rfl⟩

/-- Recover all vertex shapes from the last row and column, with indices
measured backwards from their intersection. -/
def reverseGrid (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i j : ℕ) : Shape :=
  (reverseRows bottom right same i).1.shape j

@[simp]
theorem reverse_zero_left (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (j : ℕ) : reverseGrid bottom right same 0 j = bottom.shape j := rfl

@[simp]
theorem reverse_zero_right (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i : ℕ) : reverseGrid bottom right same i 0 = right.shape i :=
  (reverseRows bottom right same i).2

theorem reverse_horizontal (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i j : ℕ) : Horizontal (reverseGrid bottom right same i (j + 1))
      (reverseGrid bottom right same i j) :=
  (reverseRows bottom right same i).1.step j

theorem reverse_vertical (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i j : ℕ) : Horizontal (reverseGrid bottom right same (i + 1) j)
      (reverseGrid bottom right same i j) :=
  (previousShape (reverseRows bottom right same i).1 (right.shape (i + 1))
    ((reverseRows bottom right same i).2.symm ▸ right.step i) j).2

theorem reverse_cell (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i j : ℕ) : reverseGrid bottom right same (i + 1) (j + 1) =
      shrink (reverseGrid bottom right same (i + 1) j)
        (reverseGrid bottom right same i (j + 1)) (reverseGrid bottom right same i j)
        (reverse_vertical bottom right same i j) (reverse_horizontal bottom right same i j) :=
  rfl

private theorem shrink_congr {μ ν out μ' ν' out' : Shape}
    {hμ : Horizontal μ out} {hν : Horizontal ν out}
    {hμ' : Horizontal μ' out'} {hν' : Horizontal ν' out'}
    (hm : μ = μ') (hn : ν = ν') (ho : out = out') :
    shrink μ ν out hμ hν = shrink μ' ν' out' hμ' hν' := by
  subst μ'
  subst ν'
  subst out'
  rfl

/-- The last row of a forward rectangle, in reverse order. -/
def bottomOf (A : ℕ → ℕ → ℕ) (m n : ℕ) : ReverseRow where
  shape j := grid A m (n - j)
  step j := by
    by_cases h : j < n
    · have hs : n - j = n - (j + 1) + 1 := by omega
      rw [hs]
      exact grid_horizontal A m (n - (j + 1))
    · rw [show n - j = 0 by omega, show n - (j + 1) = 0 by omega]
      exact horizontal_refl _

/-- The last column of a forward rectangle, in reverse order. -/
def rightOf (A : ℕ → ℕ → ℕ) (m n : ℕ) : ReverseRow where
  shape i := grid A (m - i) n
  step i := by
    by_cases h : i < m
    · have hs : m - i = m - (i + 1) + 1 := by omega
      rw [hs]
      exact grid_vertical A (m - (i + 1)) n
    · rw [show m - i = 0 by omega, show m - (i + 1) = 0 by omega]
      exact horizontal_refl _

theorem sameOf (A : ℕ → ℕ → ℕ) (m n : ℕ) :
    (bottomOf A m n).shape 0 = (rightOf A m n).shape 0 := rfl

/-- Reading the boundary of a forward rectangle backwards recovers every vertex. -/
theorem backward_forward (A : ℕ → ℕ → ℕ) (m n i j : ℕ) (hi : i ≤ m) (hj : j ≤ n) :
    reverseGrid (bottomOf A m n) (rightOf A m n) (sameOf A m n) i j =
      grid A (m - i) (n - j) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    induction j with
    | zero => rw [reverse_zero_right]; rfl
    | succ j ihj =>
      let x := m - (i + 1)
      let y := n - (j + 1)
      have hx : m - i = x + 1 := by dsimp [x]; omega
      have hy : n - j = y + 1 := by dsimp [y]; omega
      have hm : reverseGrid (bottomOf A m n) (rightOf A m n) (sameOf A m n) (i + 1) j =
          grid A x (y + 1) := by
        rw [ihj (by omega), hy]
      have hn : reverseGrid (bottomOf A m n) (rightOf A m n) (sameOf A m n) i (j + 1) =
          grid A (x + 1) y := by
        rw [ih (j + 1) (by omega) hj, hx]
      have ho : reverseGrid (bottomOf A m n) (rightOf A m n) (sameOf A m n) i j =
          grow (grid A x y) (grid A x (y + 1)) (grid A (x + 1) y)
            (grid_horizontal A x y) (grid_vertical A x y) (A x y) := by
        rw [ih j (by omega) (by omega), hx, hy, grid_cell]
      rw [reverse_cell]
      calc
        _ = shrink _ _ _ (horizontal_grow_left (grid_horizontal A x y)
            (grid_vertical A x y) (A x y)) (horizontal_grow_right
              (grid_horizontal A x y) (grid_vertical A x y) (A x y)) :=
          shrink_congr hm hn ho
        _ = _ := shrink_grow _ _ _ _ _ _

/-- A backwards row with empty starting shape has every shape empty. -/
theorem reverse_row_empty (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i : ℕ) (h : right.shape i = empty) (j : ℕ) :
    reverseGrid bottom right same i j = empty := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply horizontal_empty
    simpa only [ih] using reverse_horizontal bottom right same i j

/-- A backwards column with empty starting shape has every shape empty. -/
theorem reverse_col_empty (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (j : ℕ) (h : bottom.shape j = empty) (i : ℕ) :
    reverseGrid bottom right same i j = empty := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    apply horizontal_empty
    simpa only [ih] using reverse_vertical bottom right same i j

/-- The matrix entry read off the backwards diagram, in forward coordinates. -/
def recoveredMatrix (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (m n x y : ℕ) : ℕ :=
  let i := m - (x + 1)
  let j := n - (y + 1)
  entry (reverseGrid bottom right same (i + 1) j) (reverseGrid bottom right same i (j + 1))
    (reverseGrid bottom right same i j)

/-- Reading a forward boundary recovers the matrix on the whole original rectangle. -/
theorem recoveredMatrix_eq (A : ℕ → ℕ → ℕ) (m n x y : ℕ) (hx : x < m) (hy : y < n) :
    recoveredMatrix (bottomOf A m n) (rightOf A m n) (sameOf A m n) m n x y = A x y := by
  let i := m - (x + 1)
  let j := n - (y + 1)
  have hi : i + 1 ≤ m := by dsimp [i]; omega
  have hj : j + 1 ≤ n := by dsimp [j]; omega
  have h1 : m - (i + 1) = x := by dsimp [i]; omega
  have h2 : m - i = x + 1 := by dsimp [i]; omega
  have h3 : n - (j + 1) = y := by dsimp [j]; omega
  have h4 : n - j = y + 1 := by dsimp [j]; omega
  change entry (reverseGrid _ _ _ (i + 1) j) (reverseGrid _ _ _ i (j + 1))
    (reverseGrid _ _ _ i j) = A x y
  rw [backward_forward A m n (i + 1) j hi (by omega),
    backward_forward A m n i (j + 1) (by omega) hj,
    backward_forward A m n i j (by omega) (by omega),
    h1, h2, h3, h4, grid_cell, entry_grow]

/-- For boundaries that end at empty, the recovered entries reconstruct the whole diagram. -/
theorem forward_backward (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (m n : ℕ) (hb : bottom.shape n = empty) (hr : right.shape m = empty)
    (x y : ℕ) (hx : x ≤ m) (hy : y ≤ n) :
    grid (recoveredMatrix bottom right same m n) x y =
      reverseGrid bottom right same (m - x) (n - y) := by
  let A := recoveredMatrix bottom right same m n
  change grid A x y = _
  induction x generalizing y with
  | zero =>
    rw [grid_zero_left, Nat.sub_zero, reverse_row_empty bottom right same m hr]
  | succ x ih =>
    induction y with
    | zero =>
      rw [grid_zero_right, Nat.sub_zero, reverse_col_empty bottom right same n hb]
    | succ y ihy =>
      let i := m - (x + 1)
      let j := n - (y + 1)
      have hxi : m - x = i + 1 := by dsimp [i]; omega
      have hyj : n - y = j + 1 := by dsimp [j]; omega
      have hm : grid A x (y + 1) = reverseGrid bottom right same (i + 1) j := by
        rw [ih (y + 1) (by omega) hy, hxi]
      have hn : grid A (x + 1) y = reverseGrid bottom right same i (j + 1) := by
        rw [ihy (by omega), hyj]
      have hρ : grid A x y = shrink (reverseGrid bottom right same (i + 1) j)
          (reverseGrid bottom right same i (j + 1)) (reverseGrid bottom right same i j)
          (reverse_vertical bottom right same i j) (reverse_horizontal bottom right same i j) := by
        rw [ih y (by omega) (by omega), hxi, hyj, reverse_cell]
      rw [grid_cell]
      calc
        _ = grow
          (shrink (reverseGrid bottom right same (i + 1) j)
            (reverseGrid bottom right same i (j + 1)) (reverseGrid bottom right same i j)
            (reverse_vertical bottom right same i j) (reverse_horizontal bottom right same i j))
          (reverseGrid bottom right same (i + 1) j)
          (reverseGrid bottom right same i (j + 1))
          (horizontal_shrink_left (reverse_vertical bottom right same i j)
            (reverse_horizontal bottom right same i j))
          (horizontal_shrink_right (reverse_vertical bottom right same i j)
            (reverse_horizontal bottom right same i j)) (A x y) :=
          grow_congr hρ hm hn _
        _ = _ := grow_shrink _ _ _ _ _

private theorem shrink_comm (μ ν out : Shape) (hμ : Horizontal μ out) (hν : Horizontal ν out) :
    shrink μ ν out hμ hν = shrink ν μ out hν hμ := by
  apply Shape.ext
  intro i
  change max (μ (i + 1)) (ν (i + 1)) + min (μ i) (ν i) - out (i + 1) =
    max (ν (i + 1)) (μ (i + 1)) + min (ν i) (μ i) - out (i + 1)
  simp [max_comm, min_comm]

/-- Transposing the terminal boundaries transposes the backwards diagram. -/
theorem reverse_transpose (bottom right : ReverseRow) (same : bottom.shape 0 = right.shape 0)
    (i j : ℕ) : reverseGrid right bottom same.symm i j = reverseGrid bottom right same j i := by
  induction i generalizing j with
  | zero => simp
  | succ i hi =>
    induction j with
    | zero => simp
    | succ j hj =>
      rw [reverse_cell, reverse_cell]
      calc
        _ = shrink (reverseGrid bottom right same j (i + 1))
          (reverseGrid bottom right same (j + 1) i) (reverseGrid bottom right same j i)
          (reverse_horizontal bottom right same j i) (reverse_vertical bottom right same j i) :=
          shrink_congr hj (hi (j + 1)) (hi j)
        _ = _ := shrink_comm _ _ _ _ _

/-- Equal terminal row and column on a square recover a symmetric input. -/
theorem recoveredMatrix_symmetric (boundary : ReverseRow) (m x y : ℕ) :
    recoveredMatrix boundary boundary rfl m m x y =
      recoveredMatrix boundary boundary rfl m m y x := by
  let i := m - (x + 1)
  let j := m - (y + 1)
  change entry (reverseGrid boundary boundary rfl (i + 1) j)
      (reverseGrid boundary boundary rfl i (j + 1)) (reverseGrid boundary boundary rfl i j) =
    entry (reverseGrid boundary boundary rfl (j + 1) i)
      (reverseGrid boundary boundary rfl j (i + 1)) (reverseGrid boundary boundary rfl j i)
  rw [reverse_transpose boundary boundary rfl (i + 1) j,
    reverse_transpose boundary boundary rfl i (j + 1),
    reverse_transpose boundary boundary rfl i j]
  simp [entry, max_comm]

end HookContent.GrowthRule

namespace HookContent.GrowthRule

/-- A symmetric square matrix with entries in the nonnegative integers. -/
def SymmetricMatrix (n : ℕ) : Type :=
  {A : Fin n → Fin n → ℕ // ∀ i j, A i j = A j i}

/-- A chain of n horizontal strips read backwards, ending in the empty partition. -/
def Chain (n : ℕ) : Type := {B : ReverseRow // B.shape n = empty}

theorem ReverseRow.ext {B C : ReverseRow} (h : ∀ i : ℕ, B.shape i = C.shape i) : B = C := by
  cases B
  cases C
  congr
  exact funext h

private theorem shape_empty_of_ge (B : ReverseRow) {n j : ℕ} (he : B.shape n = empty)
    (hj : n ≤ j) : B.shape j = empty := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => simpa using he
  | succ k ih =>
    apply Shape.ext
    intro i
    have h := (B.step (n + k) i).2
    rw [ih (by omega)] at h
    exact Nat.eq_zero_of_le_zero h

/-- View a finite matrix as the corresponding matrix with zero entries outside its square. -/
def SymmetricMatrix.extend {n : ℕ} (A : SymmetricMatrix n) (i j : ℕ) : ℕ :=
  if hi : i < n then
    if hj : j < n then A.1 ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

private theorem extend_swap {n : ℕ} (A : SymmetricMatrix n) (i j : ℕ) :
    A.extend j i = A.extend i j := by
  by_cases hi : i < n <;> by_cases hj : j < n <;>
    simp [SymmetricMatrix.extend, hi, hj, A.2]

private theorem symmetric_boundaries {n : ℕ} (A : SymmetricMatrix n) :
    rightOf A.extend n n = bottomOf A.extend n n := by
  apply ReverseRow.ext
  intro j
  change grid A.extend (n - j) n = grid A.extend n (n - j)
  have h : (fun i j => A.extend j i) = A.extend := by
    funext i j
    exact extend_swap A i j
  rw [← grid_transpose A.extend (n - j) n, h]

private def forwardChain {n : ℕ} (A : SymmetricMatrix n) : Chain n :=
  ⟨bottomOf A.extend n n, by change grid A.extend n (n - n) = empty; simp⟩

private def backwardMatrix {n : ℕ} (B : Chain n) : SymmetricMatrix n :=
  ⟨fun i j => recoveredMatrix B.1 B.1 rfl n n i.val j.val,
    fun i j => recoveredMatrix_symmetric B.1 n i.val j.val⟩

private theorem recovered_congr_right {B C D : ReverseRow}
    {hC : B.shape 0 = C.shape 0} {hD : B.shape 0 = D.shape 0}
    (h : C = D) (m n x y : ℕ) :
    recoveredMatrix B C hC m n x y = recoveredMatrix B D hD m n x y := by
  subst D
  rfl

private theorem backward_forward_chain {n : ℕ} (A : SymmetricMatrix n) :
    backwardMatrix (forwardChain A) = A := by
  apply Subtype.ext
  funext i j
  change recoveredMatrix (bottomOf A.extend n n) (bottomOf A.extend n n) rfl n n i.val j.val =
    A.1 i j
  rw [recovered_congr_right (hD := sameOf A.extend n n) (symmetric_boundaries A).symm,
    recoveredMatrix_eq A.extend n n i.val j.val i.isLt j.isLt]
  simp [SymmetricMatrix.extend, i.isLt, j.isLt]

private theorem grid_congr_on (A B : ℕ → ℕ → ℕ) (m n : ℕ)
    (h : ∀ i j : ℕ, i < m → j < n → A i j = B i j) : grid A m n = grid B m n := by
  induction m generalizing n with
  | zero => simp
  | succ m hm =>
    induction n with
    | zero => simp
    | succ n hn =>
      rw [grid_cell, grid_cell, h m n (by omega) (by omega)]
      have h₁ := hm n (fun i j hi hj => h i j (by omega) (by omega))
      have h₂ := hm (n + 1) (fun i j hi hj => h i j (by omega) hj)
      have h₃ := hn (fun i j hi hj => h i j hi (by omega))
      exact grow_congr h₁ h₂ h₃ _

private theorem forward_backward_matrix {n : ℕ} (B : Chain n) :
    forwardChain (backwardMatrix B) = B := by
  apply Subtype.ext
  apply ReverseRow.ext
  intro j
  change grid (backwardMatrix B).extend n (n - j) = B.1.shape j
  by_cases hj : j ≤ n
  · let R := recoveredMatrix B.1 B.1 rfl n n
    have h : grid (backwardMatrix B).extend n (n - j) = grid R n (n - j) := by
      apply grid_congr_on
      intro x y hx hy
      have hy' : y < n := by omega
      simp [SymmetricMatrix.extend, backwardMatrix, R, hx, hy']
    rw [h, forward_backward B.1 B.1 rfl n n B.2 B.2 n (n - j) le_rfl (by omega),
      Nat.sub_self, reverse_zero_left]
    congr 1
    omega
  · rw [show n - j = 0 by omega, grid_zero_right, shape_empty_of_ge B.1 B.2 (by omega)]

/-- Symmetric RSK in growth-diagram form, with the single boundary chain as output. -/
def symmetricMatrixEquiv (n : ℕ) : SymmetricMatrix n ≃ Chain n where
  toFun := forwardChain
  invFun := backwardMatrix
  left_inv := backward_forward_chain
  right_inv := forward_backward_matrix

/-- The terminal partition weight equals the sum of the matrix entries. -/
theorem symmetricMatrixEquiv_weight (n : ℕ) (A : SymmetricMatrix n) :
    ((symmetricMatrixEquiv n A).1.shape 0).weight = rectangleWeight A.extend n n := by
  change (grid A.extend n (n - 0)).weight = _
  simpa only [Nat.sub_zero] using grid_weight A.extend n n

/-- Restrict the bijection to a prescribed total weight on both sides. -/
noncomputable def symmetricMatrixWeightEquiv (n k : ℕ) :
    {A : SymmetricMatrix n // rectangleWeight A.extend n n = k} ≃
      {B : Chain n // (B.1.shape 0).weight = k} :=
  (symmetricMatrixEquiv n).subtypeEquiv (fun A => by rw [symmetricMatrixEquiv_weight])

end HookContent.GrowthRule

namespace HookContent

open scoped BigOperators

/-- The matrix of binomial polynomials at integer row parameters. -/
def binomialMatrix {n : ℕ} (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => ((x i).choose j.val : ℚ)

/-- The factorial-scaled binomial determinant is the Vandermonde product. -/
theorem binomial_det_scaled {n : ℕ} (x : Fin n → ℕ) :
    (binomialMatrix x).det * (∏ j : Fin n, (j.val.factorial : ℚ)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((x j : ℚ) - (x i : ℚ)) := by
  let f : Fin n → Polynomial ℚ := fun j => descPochhammer ℚ j.val
  have hscale : binomialMatrix x * Matrix.diagonal (fun j : Fin n => (j.val.factorial : ℚ)) =
      Matrix.of (fun i j => (f j).eval (x i : ℚ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    change ((x i).choose j.val : ℚ) * (j.val.factorial : ℚ) =
      (descPochhammer ℚ j.val).eval (x i : ℚ)
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, mul_comm]
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, hscale]
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun i => (x i : ℚ)) f (fun i => descPochhammer_natDegree ℚ i.val)
    (fun i => monic_descPochhammer ℚ i.val), Matrix.det_vandermonde]

private theorem sum_range_choose_fixed (n k : ℕ) :
    (∑ i ∈ Finset.range n, (i.choose k : ℚ)) = (n.choose (k + 1) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add]
    ac_rfl

private theorem sum_Ico_choose_fixed (l h k : ℕ) (hle : l ≤ h) :
    (∑ i ∈ Finset.Ico l h, (i.choose k : ℚ)) =
      (h.choose (k + 1) : ℚ) - (l.choose (k + 1) : ℚ) := by
  have hs := Finset.sum_range_add_sum_Ico (fun i => (i.choose k : ℚ)) hle
  rw [sum_range_choose_fixed, sum_range_choose_fixed] at hs
  rw [← hs, add_comm, add_sub_cancel_right]

/-- Sum the binomial determinant over independent row intervals by summing
each row first and applying the hockey-stick identity. -/
theorem sum_binomial_det_Ico {n : ℕ} (l h : Fin n → ℕ) (hle : ∀ i, l i ≤ h i) :
    ∑ x ∈ Fintype.piFinset (fun i => Finset.Ico (l i) (h i)), (binomialMatrix x).det =
      (Matrix.of (fun i j : Fin n =>
        ((h i).choose (j.val + 1) : ℚ) - ((l i).choose (j.val + 1) : ℚ))).det := by
  classical
  let g (i : Fin n) (b : ℕ) (j : Fin n) : ℚ := (b.choose j.val : ℚ)
  have hm := (Matrix.detRowAlternating (n := Fin n) (R := ℚ)).toMultilinearMap.map_sum_finset
    g (fun i => Finset.Ico (l i) (h i))
  have hr : (fun i : Fin n => ∑ b ∈ Finset.Ico (l i) (h i), g i b) =
      (Matrix.of (fun i j : Fin n =>
        ((h i).choose (j.val + 1) : ℚ) - ((l i).choose (j.val + 1) : ℚ))) := by
    funext i j
    simp only [Finset.sum_apply, g, Matrix.of_apply]
    exact sum_Ico_choose_fixed (l i) (h i) j.val (hle i)
  rw [hr] at hm
  exact hm.symm

private def previousRowMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

private theorem previousRow_zero {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (j : Fin (n + 1)) : (previousRowMatrix n * M) 0 j = 0 := by
  simp [Matrix.mul_apply, previousRowMatrix]

private theorem previousRow_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (i : Fin n) (j : Fin (n + 1)) : (previousRowMatrix n * M) i.succ j = M i.castSucc j := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single i.castSucc]
  · simp [previousRowMatrix]
  · intro k _ hk
    have hval : i.val ≠ k.val := by
      intro he
      exact hk (Fin.ext he.symm)
    simp [previousRowMatrix, hval]
  · simp

/-- Removing the constant column and taking adjacent row differences leaves
the determinant of the full binomial matrix. -/
theorem binomial_det_row_differences {n : ℕ} (x : Fin (n + 1) → ℕ) :
    (Matrix.of (fun i j : Fin n =>
      ((x i.succ).choose (j.val + 1) : ℚ) -
        ((x i.castSucc).choose (j.val + 1) : ℚ))).det = (binomialMatrix x).det := by
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := 1 - previousRowMatrix n
  let M := binomialMatrix x
  have hD : D.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular D]
    · simp [D, previousRowMatrix]
    · intro i j hij
      have hne : i ≠ j := ne_of_lt hij
      have hlt : i.val < j.val := hij
      have he : i.val ≠ j.val + 1 := by omega
      simp [D, previousRowMatrix, Matrix.one_apply_ne hne, he]
  have hmul : (D * M).det = M.det := by rw [Matrix.det_mul, hD, one_mul]
  have hdiff : D * M = M - previousRowMatrix n * M := by simp [D, Matrix.sub_mul]
  have h0 : (D * M) 0 0 = 1 := by
    rw [hdiff]
    simp [previousRow_zero, M, binomialMatrix]
  have hs (i : Fin n) : (D * M) i.succ 0 = 0 := by
    rw [hdiff]
    simp [previousRow_succ, M, binomialMatrix]
  have hminor : (D * M).submatrix (0 : Fin (n + 1)).succAbove Fin.succ =
      Matrix.of (fun i j : Fin n =>
        ((x i.succ).choose (j.val + 1) : ℚ) -
          ((x i.castSucc).choose (j.val + 1) : ℚ)) := by
    ext i j
    rw [hdiff]
    simp [Matrix.submatrix, previousRow_succ, M, binomialMatrix]
  rw [← hmul, Matrix.det_succ_column_zero, Fin.sum_univ_succ, h0, hminor]
  simp [hs]

/-- The determinant recurrence underlying the count of interlacing rows. -/
theorem sum_adjacent_binomial_det {n : ℕ} (x : Fin (n + 1) → ℕ) (hx : Monotone x) :
    ∑ y ∈ Fintype.piFinset (fun i : Fin n => Finset.Ico (x i.castSucc) (x i.succ)),
      (binomialMatrix y).det = (binomialMatrix x).det := by
  rw [sum_binomial_det_Ico _ _ (fun i => hx (by exact Nat.le_succ i.val))]
  exact binomial_det_row_differences x

end HookContent

namespace HookContent

open scoped BigOperators

/-- The independent half-open intervals for the row below a shifted row. -/
def interlacingChoices {n : ℕ} (x : Fin (n + 1) → ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun i => Finset.Ico (x i.castSucc) (x i.succ)

theorem mem_interlacingChoices {n : ℕ} {x : Fin (n + 1) → ℕ} {y : Fin n → ℕ} :
    y ∈ interlacingChoices x ↔ ∀ i, x i.castSucc ≤ y i ∧ y i < x i.succ := by
  simp only [interlacingChoices, Fintype.mem_piFinset, Finset.mem_Ico]

theorem interlacingChoices_strictMono {n : ℕ} {x : Fin (n + 1) → ℕ} {y : Fin n → ℕ}
    (h : y ∈ interlacingChoices x) : StrictMono y := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hlo := (mem_interlacingChoices.mp h i.succ).1
    have hhi := (mem_interlacingChoices.mp h i.castSucc).2
    have he : i.castSucc.succ = i.succ.castSucc := by apply Fin.ext; rfl
    rw [he] at hhi
    exact hhi.trans_le hlo

/-- A shifted interlacing pattern is obtained by repeatedly choosing the shorter row. -/
def InterlacingPattern : (n : ℕ) → (Fin n → ℕ) → Type
  | 0, _ => PUnit
  | n + 1, x => Σ y : interlacingChoices x, InterlacingPattern n y.1

noncomputable def interlacingPatternFintype :
    (n : ℕ) → (x : Fin n → ℕ) → Fintype (InterlacingPattern n x)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | n + 1, x => by
    letI (y : interlacingChoices x) := interlacingPatternFintype n y.1
    exact inferInstanceAs (Fintype (Σ y : interlacingChoices x, InterlacingPattern n y.1))

noncomputable instance (n : ℕ) (x : Fin n → ℕ) : Fintype (InterlacingPattern n x) :=
  interlacingPatternFintype n x

/-- The binomial determinant counts all the patterns below a strictly increasing row. -/
theorem interlacingPattern_card (n : ℕ) (x : Fin n → ℕ) (hx : StrictMono x) :
    (Fintype.card (InterlacingPattern n x) : ℚ) = (binomialMatrix x).det := by
  induction n with
  | zero =>
    change (Fintype.card PUnit : ℚ) = (binomialMatrix x).det
    simp
  | succ n ih =>
    have hcard : Fintype.card (InterlacingPattern (n + 1) x) =
        ∑ y : interlacingChoices x, Fintype.card (InterlacingPattern n y.1) := by
      change Fintype.card (Σ y : interlacingChoices x, InterlacingPattern n y.1) = _
      exact Fintype.card_sigma
    rw [hcard, Nat.cast_sum]
    calc
      _ = ∑ y : interlacingChoices x, (binomialMatrix y.1).det := by
        apply Finset.sum_congr rfl
        intro y _
        exact ih y.1 (interlacingChoices_strictMono y.2)
      _ = ∑ y ∈ interlacingChoices x, (binomialMatrix y).det := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach (interlacingChoices x) (fun y => (binomialMatrix y).det)
      _ = _ := sum_adjacent_binomial_det x hx.monotone

end HookContent

namespace HookContent.GrowthRule

/-- A shape whose parts at and beyond n vanish. -/
def BoundedShape (n : ℕ) : Type := {p : Shape // p n = 0}

theorem Shape.row_eq_zero_of_ge (p : Shape) {a b : ℕ} (ha : p a = 0) (hab : a ≤ b) : p b = 0 :=
  Nat.eq_zero_of_le_zero (ha ▸ antitone_nat_of_succ_le p.descending hab)

private theorem shifted_sub_mono {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x) :
    Monotone (fun i => x i - i.val) := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := Fin.strictMono_iff_lt_succ.mp hx i
    change x i.castSucc - i.val ≤ x i.succ - (i.val + 1)
    omega

private theorem shifted_ge_index {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x) (i : Fin n) :
    i.val ≤ x i := by
  match n with
  | 0 => exact Fin.elim0 i
  | n + 1 =>
    have h (k : ℕ) (hk : k < n + 1) : k ≤ x ⟨k, hk⟩ := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk' : k < n + 1 := by omega
        have hklt : (⟨k, hk'⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩ := by
          exact Nat.lt_succ_self k
        have hi := hx hklt
        have hbase := ih hk'
        omega
    exact h i.val i.isLt

/-- Reverse the rows and add the increasing staircase. -/
def encodeShape {n : ℕ} (p : Shape) (i : Fin n) : ℕ := p i.rev.val + i.val

theorem encodeShape_strictMono {n : ℕ} (p : Shape) : StrictMono (encodeShape (n := n) p) := by
  intro i j hij
  have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij.le
  have hrow := antitone_nat_of_succ_le p.descending hrev
  change p i.rev.val + i.val < p j.rev.val + j.val
  have hval : i.val < j.val := hij
  omega

private def decodeRow {n : ℕ} (x : Fin n → ℕ) (j : ℕ) : ℕ :=
  if hj : j < n then
    let i : Fin n := (⟨j, hj⟩ : Fin n).rev
    x i - i.val
  else 0

/-- Remove the staircase, reverse the rows, and extend by zero. -/
def decodeShape {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x) : Shape where
  row := decodeRow x
  descending j := by
    by_cases hj : j + 1 < n
    · have hi : j < n := by omega
      rw [decodeRow, dif_pos hj, decodeRow, dif_pos hi]
      exact shifted_sub_mono x hx (Fin.rev_le_rev.mpr (show
        (⟨j, hi⟩ : Fin n) ≤ ⟨j + 1, hj⟩ from Nat.le_succ j))
    · rw [decodeRow, dif_neg hj]
      exact Nat.zero_le _
  finite := ⟨n, fun i hi => dif_neg (Nat.not_lt.mpr hi)⟩

theorem decodeShape_bound {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x) :
    decodeShape x hx n = 0 :=
  dif_neg (Nat.lt_irrefl n)

theorem decodeShape_encodeShape {n : ℕ} (p : Shape) (hp : p n = 0) :
    decodeShape (encodeShape (n := n) p) (encodeShape_strictMono p) = p := by
  apply Shape.ext
  intro j
  change decodeRow (encodeShape p) j = p j
  by_cases hj : j < n
  · simp [decodeRow, hj, encodeShape]
  · rw [decodeRow, dif_neg hj, p.row_eq_zero_of_ge hp (Nat.le_of_not_gt hj)]

theorem encodeShape_decodeShape {n : ℕ} (x : Fin n → ℕ) (hx : StrictMono x) :
    encodeShape (decodeShape x hx) = x := by
  funext i
  have hir : i.rev.val < n := i.rev.isLt
  have hi : i.val ≤ x i := shifted_ge_index x hx i
  change decodeRow x i.rev.val + i.val = x i
  have he : (⟨i.rev.val, hir⟩ : Fin n) = i.rev := Fin.ext rfl
  simp only [decodeRow, dif_pos hir, he, Fin.rev_rev]
  omega

/-- Bounded shapes are exactly strict shifted rows of the same size. -/
def shiftedShapeEquiv (n : ℕ) : BoundedShape n ≃ {x : Fin n → ℕ // StrictMono x} where
  toFun p := ⟨encodeShape p.1, encodeShape_strictMono p.1⟩
  invFun x := ⟨decodeShape x.1 x.2, decodeShape_bound x.1 x.2⟩
  left_inv p := Subtype.ext (decodeShape_encodeShape p.1 p.2)
  right_inv x := Subtype.ext (encodeShape_decodeShape x.1 x.2)

/-- A shorter row with a horizontal strip to the specified larger shape. -/
def Below (n : ℕ) (p : Shape) : Type :=
  {q : Shape // q n = 0 ∧ Horizontal q p}

private theorem encode_castSucc {n : ℕ} (p : Shape) (i : Fin n) :
    encodeShape p i.castSucc = p (i.rev.val + 1) + i.val := by
  simp [encodeShape, Fin.rev_castSucc]

private theorem encode_succ {n : ℕ} (p : Shape) (i : Fin n) :
    encodeShape p i.succ = p i.rev.val + (i.val + 1) := by
  simp [encodeShape, Fin.rev_succ]

theorem encode_interlacing_iff {n : ℕ} (p q : Shape) (hp : p (n + 1) = 0) (hq : q n = 0) :
    encodeShape (n := n) q ∈ interlacingChoices (encodeShape p) ↔ Horizontal q p := by
  rw [mem_interlacingChoices]
  constructor
  · intro h j
    by_cases hj : j < n
    · let i : Fin n := (⟨j, hj⟩ : Fin n).rev
      obtain ⟨hl, hh⟩ := h i
      rw [encode_castSucc] at hl
      rw [encode_succ] at hh
      change p (i.rev.val + 1) + i.val ≤ q i.rev.val + i.val at hl
      change q i.rev.val + i.val < p i.rev.val + (i.val + 1) at hh
      have hi : i.rev.val = j := by simp [i]
      rw [hi] at hl hh
      exact ⟨by omega, by omega⟩
    · have hqj := q.row_eq_zero_of_ge hq (show n ≤ j by omega)
      have hpj := p.row_eq_zero_of_ge hp (show n + 1 ≤ j + 1 by omega)
      rw [hqj, hpj]
      exact ⟨le_rfl, Nat.zero_le _⟩
  · intro h i
    rw [encode_castSucc, encode_succ]
    change p (i.rev.val + 1) + i.val ≤ q i.rev.val + i.val ∧
      q i.rev.val + i.val < p i.rev.val + (i.val + 1)
    obtain ⟨hl, hh⟩ := h i.rev.val
    omega

/-- Horizontal strips correspond to independent choices in the shifted row intervals. -/
def belowEquiv (n : ℕ) (p : Shape) (hp : p (n + 1) = 0) :
    Below n p ≃ interlacingChoices (n := n) (encodeShape p) where
  toFun q := ⟨encodeShape q.1, (encode_interlacing_iff p q.1 hp q.2.1).mpr q.2.2⟩
  invFun y :=
    let hy := interlacingChoices_strictMono y.2
    let q := decodeShape y.1 hy
    let hq := decodeShape_bound y.1 hy
    ⟨q, hq, (encode_interlacing_iff p q hp hq).mp ((encodeShape_decodeShape y.1 hy).symm ▸ y.2)⟩
  left_inv q := Subtype.ext (decodeShape_encodeShape q.1 q.2.1)
  right_inv y := Subtype.ext (encodeShape_decodeShape y.1 (interlacingChoices_strictMono y.2))

end HookContent.GrowthRule

namespace HookContent.GrowthRule

/-- Chains of n horizontal strips with a prescribed terminal partition. -/
def TopChain (n : ℕ) (p : Shape) : Type := {B : Chain n // B.1.shape 0 = p}

private def emptyReverseRow : ReverseRow where
  shape _ := empty
  step _ i := ⟨le_rfl, show empty i ≤ empty i from le_rfl⟩

private theorem shape_eq_empty_of_top_empty (B : ReverseRow) (h : B.shape 0 = empty)
    (j : ℕ) : B.shape j = empty := by
  induction j with
  | zero => exact h
  | succ j hj =>
    apply Shape.ext
    intro i
    have hi := (B.step j i).2
    rw [hj] at hi
    exact Nat.eq_zero_of_le_zero hi

private def emptyChainEquiv : TopChain 0 empty ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨⟨emptyReverseRow, rfl⟩, rfl⟩
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    apply ReverseRow.ext
    intro j
    exact (shape_eq_empty_of_top_empty B.1.1 B.2 j).symm
  right_inv a := by cases a; rfl

private theorem chain_length_bound (B : ReverseRow) (i d : ℕ) (h : B.shape (i + d) = empty) :
    B.shape i d = 0 := by
  induction d generalizing i with
  | zero => simpa using congrArg (fun p : Shape => p 0) h
  | succ d hd =>
    have he : B.shape (i + 1 + d) = empty := by
      rw [show i + 1 + d = i + (d + 1) by omega]
      exact h
    have hz := hd (i + 1) he
    exact Nat.eq_zero_of_le_zero (hz ▸ (B.step i d).1)

theorem topChain_length_bound {n : ℕ} {p : Shape} (B : TopChain n p) : p n = 0 := by
  rw [← B.2]
  exact chain_length_bound B.1.1 0 n (by simpa using B.1.2)

private def secondShape {n : ℕ} {p : Shape} (B : TopChain (n + 1) p) : Below n p :=
  ⟨B.1.1.shape 1, chain_length_bound B.1.1 1 n (by simpa [Nat.add_comm] using B.1.2),
    by simpa only [B.2] using B.1.1.step 0⟩

private def tailChain {n : ℕ} {p : Shape} (B : TopChain (n + 1) p) :
    TopChain n (secondShape B).1 :=
  ⟨⟨{ shape := fun j => B.1.1.shape (j + 1), step := fun j => B.1.1.step (j + 1) },
    B.1.2⟩, rfl⟩

private def prependRow (p : Shape) (B : ReverseRow) (h : Horizontal (B.shape 0) p) : ReverseRow where
  shape
    | 0 => p
    | j + 1 => B.shape j
  step
    | 0 => h
    | j + 1 => B.step j

private def prependChain {n : ℕ} {p : Shape} (q : Below n p) (T : TopChain n q.1) :
    TopChain (n + 1) p :=
  ⟨⟨prependRow p T.1.1 (T.2.symm ▸ q.2.2), T.1.2⟩, rfl⟩

/-- Separate the first strip from the remaining chain. -/
def topChainStepEquiv (n : ℕ) (p : Shape) :
    TopChain (n + 1) p ≃ Σ q : Below n p, TopChain n q.1 where
  toFun B := ⟨secondShape B, tailChain B⟩
  invFun C := prependChain C.1 C.2
  left_inv B := by
    apply Subtype.ext
    apply Subtype.ext
    apply ReverseRow.ext
    intro j
    cases j with
    | zero => exact B.2.symm
    | succ j => rfl
  right_inv C := by
    rcases C with ⟨⟨q, hq⟩, ⟨B, hB⟩⟩
    change B.1.shape 0 = q at hB
    subst q
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      apply Subtype.ext
      apply ReverseRow.ext
      intro j
      rfl

/-- Passing to shifted coordinates identifies chains with finite interlacing patterns. -/
def topChainPatternEquiv :
    (n : ℕ) → (p : Shape) → p n = 0 → TopChain n p ≃ InterlacingPattern n (encodeShape p)
  | 0, p, hp => by
    have he : p = empty := by
      apply Shape.ext
      intro j
      exact p.row_eq_zero_of_ge hp (Nat.zero_le j)
    subst p
    exact emptyChainEquiv
  | n + 1, p, hp =>
    (topChainStepEquiv n p).trans (Equiv.sigmaCongr (belowEquiv n p hp)
      (fun q => topChainPatternEquiv n q.1 q.2.1))

/-- The number of chains ending at p is the binomial determinant of its shifted rows. -/
theorem topChain_card (n : ℕ) (p : Shape) (hp : p n = 0) :
    (Nat.card (TopChain n p) : ℚ) = (binomialMatrix (encodeShape p : Fin n → ℕ)).det := by
  rw [Nat.card_congr (topChainPatternEquiv n p hp), Nat.card_eq_fintype_card]
  exact interlacingPattern_card n (encodeShape p) (encodeShape_strictMono p)

end HookContent.GrowthRule

namespace HookContent

open scoped BigOperators

/-- The hook length written in row-length and column-length coordinates. -/
def diagramHook (d : YoungDiagram) (i j : ℕ) : ℕ :=
  (d.rowLen i - (j + 1)) + (d.colLen j - (i + 1)) + 1

/-- A row length shifted by its position in the padded list of rows. -/
def betaNumber (d : YoungDiagram) (m i : ℕ) : ℕ :=
  d.rowLen i + (m - 1 - i)

private def columnGap (d : YoungDiagram) (m j : ℕ) : ℕ :=
  j + (m - d.colLen j)

theorem betaNumber_lt {d : YoungDiagram} {m i k : ℕ} (hi : i < k) (hk : k < m) :
    betaNumber d m k < betaNumber d m i := by
  have hrow := d.rowLen_anti i k hi.le
  unfold betaNumber
  omega

private theorem gap_lt {d : YoungDiagram} {m j k : ℕ} (h : j < k) :
    columnGap d m j < columnGap d m k := by
  have hcol := d.colLen_anti j k h.le
  unfold columnGap
  omega

private theorem gap_ne_beta (d : YoungDiagram) {m k : ℕ} (hm : d.colLen 0 ≤ m)
    (hk : k < m) (j : ℕ) : columnGap d m j ≠ betaNumber d m k := by
  have hc : d.colLen j ≤ m := (d.colLen_anti 0 j (Nat.zero_le j)).trans hm
  by_cases h : j < d.rowLen k
  · have hkc : k < d.colLen j :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    unfold columnGap betaNumber
    omega
  · have hkc : ¬ k < d.colLen j := fun hc' =>
      h (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc'))
    unfold columnGap betaNumber
    omega

private theorem hook_eq_beta_sub_gap (d : YoungDiagram) {m i j : ℕ}
    (hm : d.colLen 0 ≤ m) (hj : j < d.rowLen i) :
    diagramHook d i j = betaNumber d m i - columnGap d m j := by
  have hic : i < d.colLen j :=
    YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  have hc : d.colLen j ≤ m := (d.colLen_anti 0 j (Nat.zero_le j)).trans hm
  unfold diagramHook betaNumber columnGap
  omega

private theorem gap_lt_beta (d : YoungDiagram) {m i j : ℕ}
    (hm : d.colLen 0 ≤ m) (hj : j < d.rowLen i) :
    columnGap d m j < betaNumber d m i := by
  have he := hook_eq_beta_sub_gap d hm hj
  unfold diagramHook at he
  omega

private theorem prod_range_sub (n : ℕ) :
    (∏ a ∈ Finset.range n, (n - a)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Finset.prod_range_succ', Nat.factorial_succ]
    simp only [Nat.add_sub_add_right, Nat.sub_zero, hn, mul_comm]

/-- The shifted row length factorial splits into its hook lengths and the
differences to later shifted row lengths. -/
theorem hook_row_factorization (d : YoungDiagram) {m i : ℕ} (hm : d.colLen 0 ≤ m)
    (hi : i < m) :
    (∏ j ∈ Finset.range (d.rowLen i), diagramHook d i j) *
      (∏ k ∈ Finset.Ico (i + 1) m, (betaNumber d m i - betaNumber d m k)) =
        (betaNumber d m i).factorial := by
  let cells := Finset.range (d.rowLen i)
  let rows := Finset.Ico (i + 1) m
  let A := cells.image (columnGap d m)
  let B := rows.image (betaNumber d m)
  have hgap : Set.InjOn (columnGap d m) cells := by
    intro j _ k _ h
    rcases lt_trichotomy j k with hjk | he | hkj
    · exact False.elim ((gap_lt (d := d) (m := m) hjk).ne h)
    · exact he
    · exact False.elim ((gap_lt (d := d) (m := m) hkj).ne h.symm)
  have hbeta : Set.InjOn (betaNumber d m) rows := by
    intro j hj k hk h
    have hbJ := (Finset.mem_Ico.mp hj).2
    have hbK := (Finset.mem_Ico.mp hk).2
    rcases lt_trichotomy j k with hjk | he | hkj
    · exact False.elim ((betaNumber_lt (d := d) hjk hbK).ne h.symm)
    · exact he
    · exact False.elim ((betaNumber_lt (d := d) hkj hbJ).ne h)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvA
    obtain ⟨k, hk, hh⟩ := Finset.mem_image.mp hvB
    exact gap_ne_beta d hm (Finset.mem_Ico.mp hk).2 j (hj.trans hh.symm)
  have hunion : A ∪ B = Finset.range (betaNumber d m i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_range.mpr (gap_lt_beta d hm (Finset.mem_range.mp hj))
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hk
        exact Finset.mem_range.mpr (betaNumber_lt (d := d) (by omega) hh)
    · change (Finset.range (betaNumber d m i)).card ≤
        ((cells.image (columnGap d m)) ∪ (rows.image (betaNumber d m))).card
      rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hgap,
        Finset.card_image_of_injOn hbeta]
      simp [cells, rows, betaNumber, Nat.card_Ico] <;> omega
  symm
  calc
    _ = ∏ v ∈ A ∪ B, (betaNumber d m i - v) := by
      rw [hunion, prod_range_sub]
    _ = (∏ j ∈ cells, (betaNumber d m i - columnGap d m j)) *
        (∏ k ∈ rows, (betaNumber d m i - betaNumber d m k)) := by
      rw [Finset.prod_union hdis]
      congr 1
      · exact Finset.prod_image hgap
      · exact Finset.prod_image hbeta
    _ = _ := by
      congr 1
      exact Finset.prod_congr rfl fun j hj => (hook_eq_beta_sub_gap d hm (Finset.mem_range.mp hj)).symm

end HookContent

namespace HookContent

open GrowthRule
open scoped BigOperators

/-- View a Young diagram as its sequence of row lengths padded by zeros. -/
def diagramShape (d : YoungDiagram) : Shape where
  row := d.rowLen
  descending i := d.rowLen_anti i (i + 1) (Nat.le_succ i)
  finite := ⟨d.colLen 0, fun i hi => by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact (Nat.not_lt_of_ge hi)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))⟩

private theorem diagramShape_bound (d : YoungDiagram) (m : ℕ) (hm : d.colLen 0 ≤ m) :
    diagramShape d m = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  exact (Nat.not_lt_of_ge hm)
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))

private theorem prod_diagram_rows {R : Type*} [CommMonoid R] (d : YoungDiagram) {m : ℕ}
    (hm : d.colLen 0 ≤ m) (f : ℕ → ℕ → R) :
    (∏ c ∈ d.cells, f c.1 c.2) = ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range (d.rowLen i), f i j := by
  have hr (c : ℕ × ℕ) (hc : c ∈ d.cells) : c.1 ∈ Finset.range m := by
    have ht : c.1 < d.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp ((d.mem_cells c).mp hc)
    exact Finset.mem_range.mpr (ht.trans_le ((d.colLen_anti 0 c.2 (Nat.zero_le _)).trans hm))
  rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) hr]
  apply Finset.prod_congr rfl
  intro i _
  change (∏ c ∈ d.row i, f c.1 c.2) = _
  rw [YoungDiagram.row_eq_prod, Finset.prod_product]
  simp

private theorem row_numerator_factorization (d : YoungDiagram) {m i : ℕ} (hi : i < m) :
    (∏ j ∈ Finset.range (d.rowLen i), ((m : ℚ) + j - i)) * ((m - 1 - i).factorial : ℚ) =
      ((betaNumber d m i).factorial : ℚ) := by
  let s := m - 1 - i
  have hs : m = s + i + 1 := by dsimp [s]; omega
  have ht (j : ℕ) : (m : ℚ) + j - i = ((s + j + 1 : ℕ) : ℚ) := by
    have hcast : (m : ℚ) = (s : ℚ) + i + 1 := by exact_mod_cast hs
    push_cast
    rw [hcast]
    ring
  simp_rw [ht]
  change (∏ j ∈ Finset.range (d.rowLen i), ((s + j + 1 : ℕ) : ℚ)) * (s.factorial : ℚ) =
    ((betaNumber d m i).factorial : ℚ)
  have he : betaNumber d m i = s + d.rowLen i := by simp [betaNumber, s, Nat.add_comm]
  rw [he, ← Finset.prod_range_add_one_eq_factorial (s + d.rowLen i), Nat.cast_prod,
    Finset.prod_range_add]
  have hsmall : (∏ j ∈ Finset.range s, ((j + 1 : ℕ) : ℚ)) = (s.factorial : ℚ) := by
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  rw [hsmall, mul_comm]

private theorem reversed_factorials (m : ℕ) :
    (∏ i ∈ Finset.range m, ((m - 1 - i).factorial : ℚ)) =
      ∏ i : Fin m, (i.val.factorial : ℚ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun i => ((m - 1 - i).factorial : ℚ)) m]
  have hr (i : Fin m) : m - 1 - i.val = i.rev.val := by simp [Fin.val_rev, Nat.sub_sub, Nat.add_comm]
  simp_rw [hr]
  exact Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin m)) (fun i => (i.val.factorial : ℚ))

private theorem betaRange_to_fin (d : YoungDiagram) (m : ℕ) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, ((betaNumber d m i.val - betaNumber d m j.val : ℕ) : ℚ)) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico (i + 1) m,
        ((betaNumber d m i - betaNumber d m j : ℕ) : ℚ) := by
  rw [← Fin.prod_univ_eq_prod_range
    (fun i => ∏ j ∈ Finset.Ico (i + 1) m, ((betaNumber d m i - betaNumber d m j : ℕ) : ℚ)) m]
  apply Finset.prod_congr rfl
  intro i _
  refine Finset.prod_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have hlt : i < j := Finset.mem_Ioi.mp hj
    have hval : i.val < j.val := hlt
    exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hval, j.isLt⟩
  · intro j _ k _ he
    exact Fin.ext he
  · intro j hj
    obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hj
    exact ⟨⟨j, hh⟩, Finset.mem_Ioi.mpr (Nat.lt_of_succ_le hl), rfl⟩
  · intros; rfl

private theorem reverse_pair_product {R : Type*} [CommMonoid R] {m : ℕ}
    (f : Fin m → Fin m → R) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f j.rev i.rev) =
      ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j := by
  let s := (Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Ioi i)
  have h : (∏ a ∈ s, f a.2.rev a.1.rev) = ∏ a ∈ s, f a.1 a.2 := by
    refine Finset.prod_bij'
      (fun a _ => ⟨a.2.rev, a.1.rev⟩) (fun a _ => ⟨a.2.rev, a.1.rev⟩) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      have hl : a.1 < a.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp ha).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr hl)⟩
    · intro a ha
      have hl : a.1 < a.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp ha).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr (Fin.rev_lt_rev.mpr hl)⟩
    · intro a _
      simp
    · intro a _
      simp
    · intros; rfl
  simpa only [s, Finset.prod_sigma] using h

private theorem shifted_det_scaled (d : YoungDiagram) (m : ℕ) :
    (binomialMatrix (encodeShape (n := m) (diagramShape d))).det *
        (∏ i : Fin m, (i.val.factorial : ℚ)) =
      ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico (i + 1) m,
        ((betaNumber d m i - betaNumber d m j : ℕ) : ℚ) := by
  have henc (i : Fin m) : encodeShape (diagramShape d) i = betaNumber d m i.rev.val := by
    change d.rowLen i.rev.val + i.val = d.rowLen i.rev.val + (m - 1 - i.rev.val)
    have hi := i.isLt
    simp only [Fin.val_rev]
    omega
  rw [binomial_det_scaled]
  simp_rw [henc]
  rw [reverse_pair_product (fun i j => (betaNumber d m i.val : ℚ) - (betaNumber d m j.val : ℚ))]
  rw [← betaRange_to_fin]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j hj
  have hlt : i < j := Finset.mem_Ioi.mp hj
  have hv : i.val < j.val := hlt
  exact (Nat.cast_sub (betaNumber_lt (d := d) hv j.isLt).le).symm

/-- The hook-content product counts horizontal-strip chains when the diagram fits the alphabet. -/
theorem hook_content_topChain (d : YoungDiagram) (m : ℕ) (hm : d.colLen 0 ≤ m) :
    (Nat.card (TopChain m (diagramShape d)) : ℚ) =
      ∏ c ∈ d.cells, (((m : ℚ) + c.2 - c.1) / (diagramHook d c.1 c.2 : ℚ)) := by
  let K := ∏ i : Fin m, (i.val.factorial : ℚ)
  let V := ∏ i ∈ Finset.range m, ∏ j ∈ Finset.Ico (i + 1) m,
        ((betaNumber d m i - betaNumber d m j : ℕ) : ℚ)
  let F := ∏ i ∈ Finset.range m, ((betaNumber d m i).factorial : ℚ)
  let N := ∏ c ∈ d.cells, ((m : ℚ) + c.2 - c.1)
  let D := ∏ c ∈ d.cells, (diagramHook d c.1 c.2 : ℚ)
  have hK : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    exact_mod_cast Nat.factorial_ne_zero i.val
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => by
    unfold diagramHook
    exact_mod_cast Nat.succ_ne_zero ((d.rowLen c.1 - (c.2 + 1)) + (d.colLen c.2 - (c.1 + 1)))
  have hN : N * K = F := by
    dsimp only [N, K, F]
    rw [← reversed_factorials m, prod_diagram_rows d hm (fun i j => (m : ℚ) + j - i),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact row_numerator_factorization d (Finset.mem_range.mp hi)
  have hDV : D * V = F := by
    dsimp only [D, V, F]
    rw [prod_diagram_rows d hm (fun i j => (diagramHook d i j : ℚ)),
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    exact_mod_cast hook_row_factorization d hm (Finset.mem_range.mp hi)
  have hDet : (binomialMatrix (encodeShape (n := m) (diagramShape d))).det * K = V :=
    shifted_det_scaled d m
  rw [topChain_card _ _ (diagramShape_bound d m hm), Finset.prod_div_distrib]
  change _ = N / D
  apply (eq_div_iff hD).mpr
  apply mul_right_cancel₀ hK
  rw [mul_right_comm, hDet, hN, mul_comm V D, hDV]

/-- The same count is zero when the first column is longer than the alphabet. -/
theorem hook_content_topChain_all (d : YoungDiagram) (m : ℕ) :
    (Nat.card (TopChain m (diagramShape d)) : ℚ) =
      ∏ c ∈ d.cells, (((m : ℚ) + c.2 - c.1) / (diagramHook d c.1 c.2 : ℚ)) := by
  by_cases hm : d.colLen 0 ≤ m
  · exact hook_content_topChain d m hm
  have hc : (m, 0) ∈ d :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hm)
  let : IsEmpty (TopChain m (diagramShape d)) := ⟨fun B => by
    have hrow : 0 < d.rowLen m := YoungDiagram.mem_iff_lt_rowLen.mp hc
    exact (Nat.ne_of_gt hrow) (topChain_length_bound B)⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero]
  symm
  apply Finset.prod_eq_zero ((d.mem_cells (m, 0)).mpr hc)
  simp

end HookContent

namespace HookContent.GrowthRule

/-- One index for each position strictly above the diagonal. -/
abbrev StrictUpper (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}

theorem strictUpper_card (m : ℕ) : Fintype.card (StrictUpper m) = m.choose 2 := by
  let s : Finset (Fin m × Fin m) :=
    ((Finset.univ : Finset (Fin m)) ×ˢ Finset.univ).filter fun p => p.1 < p.2
  let e : StrictUpper m ≃ s := Equiv.subtypeEquivRight (fun p => by simp [s])
  rw [Fintype.card_congr e, Fintype.card_coe]
  simpa [s] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin m))))

private def pairDecomp (m : ℕ) :
    (Fin m ⊕ (StrictUpper m ⊕ StrictUpper m)) ≃ (Fin m × Fin m) where
  toFun
    | .inl i => (i, i)
    | .inr (.inl p) => p.1
    | .inr (.inr p) => p.1.swap
  invFun p :=
    if h : p.1 < p.2 then .inr (.inl ⟨p, h⟩)
    else if h' : p.2 < p.1 then .inr (.inr ⟨p.swap, h'⟩)
    else .inl p.1
  left_inv := by
    rintro (i | p | p)
    · simp
    · simp [p.2]
    · simp [p.2, not_lt_of_gt p.2]
  right_inv := by
    rintro ⟨i, j⟩
    by_cases hij : i < j
    · simp [hij]
    by_cases hji : j < i
    · simp [hij, hji]
    have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
    simp [h]

/-- Diagonal and strict upper-triangle entries determine a symmetric matrix. -/
def independentEntries (m : ℕ) :
    SymmetricMatrix m ≃ (Fin m → ℕ) × (StrictUpper m → ℕ) where
  toFun A := (fun i => A.1 i i, fun p => A.1 p.1.1 p.1.2)
  invFun entries :=
    ⟨fun i j =>
      if h : i < j then entries.2 ⟨(i, j), h⟩
      else if h' : j < i then entries.2 ⟨(j, i), h'⟩
      else entries.1 i, by
      intro i j
      by_cases hij : i < j
      · simp [hij, not_lt_of_gt hij]
      by_cases hji : j < i
      · simp [hji, hij]
      have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      rfl⟩
  left_inv A := by
    apply Subtype.ext
    funext i j
    by_cases hij : i < j
    · simp [hij]
    by_cases hji : j < i
    · simp [hij, hji, A.2]
    have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
    subst j
    simp
  right_inv entries := by
    apply Prod.ext
    · funext i
      simp
    · funext p
      simp [p.2]

theorem independentEntries_weight (m : ℕ) (A : SymmetricMatrix m) :
    rectangleWeight A.extend m m =
      (∑ i, (independentEntries m A).1 i) + 2 * ∑ p, (independentEntries m A).2 p := by
  have hrect : rectangleWeight A.extend m m = ∑ p : Fin m × Fin m, A.1 p.1 p.2 := by
    rw [rectangleWeight, Fintype.sum_prod_type,
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range m, A.extend i j)]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun j => A.extend _ j)]
    simp [SymmetricMatrix.extend]
  rw [hrect, ← Equiv.sum_comp (pairDecomp m) (fun p => A.1 p.1 p.2)]
  simp only [Fintype.sum_sum_type, pairDecomp, Equiv.coe_fn_mk, Prod.swap,
    independentEntries]
  rw [two_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro p _
  exact A.2 _ _

private def WithSum (α : Type) [Fintype α] (n : ℕ) := {f : α → ℕ // ∑ i, f i = n}

private noncomputable def withSumEquiv (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    WithSum α n ≃ Sym α n := (Sym.equivNatSumOfFintype α n).symm

private noncomputable instance (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    Fintype (WithSum α n) := Fintype.ofEquiv (Sym α n) (withSumEquiv α n).symm

private theorem withSum_card (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    Nat.card (WithSum α n) = (Fintype.card α).multichoose n := by
  rw [Nat.card_congr (withSumEquiv α n), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose]

private def groupEntrySums (m n : ℕ) :
    {p : (Fin m → ℕ) × (StrictUpper m → ℕ) // (∑ i, p.1 i) + 2 * ∑ j, p.2 j = n} ≃
      Σ r : Fin (n / 2 + 1), WithSum (Fin m) (n - 2 * r.val) × WithSum (StrictUpper m) r.val where
  toFun p :=
    ⟨⟨∑ j, p.1.2 j, by have h := p.2; omega⟩,
      ⟨p.1.1, by
        change (∑ i, p.1.1 i) = n - 2 * (∑ j, p.1.2 j)
        have h := p.2
        omega⟩, ⟨p.1.2, rfl⟩⟩
  invFun p := ⟨(p.2.1.1, p.2.2.1), by
    have hl := p.2.1.2
    have hu := p.2.2.2
    have hr := p.1.isLt
    change (∑ i, p.2.1.1 i) + 2 * ∑ j, p.2.2.1 j = n
    omega⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨r, hr⟩, ⟨d, u⟩⟩
    obtain ⟨f, hf⟩ := u
    change ∑ j, f j = r at hf
    subst r
    rfl

/-- Count weight-n symmetric matrices by the total in their strict upper triangle. -/
theorem symmetricMatrixWeight_card (m n : ℕ) :
    Nat.card {A : SymmetricMatrix m // rectangleWeight A.extend m m = n} =
      ∑ r ∈ Finset.range (n / 2 + 1),
        (m.choose 2).multichoose r * m.multichoose (n - 2 * r) := by
  let e :
      {A : SymmetricMatrix m // rectangleWeight A.extend m m = n} ≃
        {p : (Fin m → ℕ) × (StrictUpper m → ℕ) // (∑ i, p.1 i) + 2 * ∑ j, p.2 j = n} :=
    (independentEntries m).subtypeEquiv (fun A => by rw [independentEntries_weight])
  rw [Nat.card_congr (e.trans (groupEntrySums m n)), Nat.card_sigma]
  simp_rw [Nat.card_prod, withSum_card, strictUpper_card, Fintype.card_fin]
  simpa [mul_comm] using
    (Fin.sum_univ_eq_sum_range
      (fun r => (m.choose 2).multichoose r * m.multichoose (n - 2 * r)) (n / 2 + 1))

end HookContent.GrowthRule

namespace HookContent

open GrowthRule
open OMA.S_mo_263680

private theorem shapeRows_sorted (p : Shape) (b : ℕ) :
    ((List.range b).map p.row).SortedGE := by
  apply List.Pairwise.sortedGE
  exact List.pairwise_le_range.map p.row (fun _ _ h => antitone_nat_of_succ_le p.descending h)

/-- Build the diagram of a padded row sequence from any complete prefix of its rows. -/
private noncomputable def shapeDiagram (p : Shape) : YoungDiagram := by
  classical
  exact YoungDiagram.ofRowLens _ (shapeRows_sorted p (Nat.find p.finite))

private theorem diagramShape_shapeDiagram (p : Shape) : diagramShape (shapeDiagram p) = p := by
  classical
  apply Shape.ext
  intro i
  let b := Nat.find p.finite
  let w := (List.range b).map p.row
  change (YoungDiagram.ofRowLens w (shapeRows_sorted p b)).rowLen i = p i
  by_cases hi : i < b
  · have hw : i < w.length := by simpa [w] using hi
    rw [YoungDiagram.rowLen_ofRowLens (hw := shapeRows_sorted p b) ⟨i, hw⟩]
    simp
  · have hz : p i = 0 := Nat.find_spec p.finite i (Nat.le_of_not_gt hi)
    rw [hz]
    apply Nat.eq_zero_of_not_pos
    intro h
    obtain ⟨hh, _⟩ := YoungDiagram.mem_ofRowLens.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    exact hi (by simpa [w] using hh)

private theorem diagramShape_injective : Function.Injective diagramShape := by
  intro d e h
  apply SetLike.ext
  rintro ⟨i, j⟩
  change (i, j) ∈ d ↔ (i, j) ∈ e
  simp only [YoungDiagram.mem_iff_lt_rowLen]
  exact iff_of_eq (congrArg (fun p : Shape => j < p i) h)

private theorem diagramShape_weight (d : YoungDiagram) :
    (diagramShape d).weight = d.rowLens.sum := by
  have hz (i : ℕ) (hi : d.colLen 0 ≤ i) : diagramShape d i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    exact (Nat.not_lt_of_ge hi)
      (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  have hw : d.rowLens = List.ofFn (fun i : Fin (d.colLen 0) => d.rowLen i.val) := by
    apply List.ext_get
    · simp
    · intro i hi hj
      simp
  rw [Shape.weight_eq _ hz, hw, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
  rfl

private def diagramPartition (n : ℕ) (d : YoungDiagram) (h : d.rowLens.sum = n) :
    Nat.Partition n :=
  ⟨d.rowLens, fun hi => d.pos_of_mem_rowLens _ hi, by simpa using h⟩

private theorem rowLens_diagram {n : ℕ} (p : Nat.Partition n) :
    (diagram p).rowLens = p.parts.sort (· ≥ ·) := by
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro i hi
  exact p.parts_pos ((Multiset.mem_sort _).mp hi)

private theorem diagram_diagramPartition (n : ℕ) (d : YoungDiagram) (h : d.rowLens.sum = n) :
    diagram (diagramPartition n d h) = d := by
  apply YoungDiagram.equivListRowLens.injective
  apply Subtype.ext
  change (diagram (diagramPartition n d h)).rowLens = d.rowLens
  rw [rowLens_diagram]
  change (d.rowLens : Multiset ℕ).sort (· ≥ ·) = d.rowLens
  rw [Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (YoungDiagram.rowLens_sorted d).pairwise

private theorem diagramShape_partition_weight {n : ℕ} (p : Nat.Partition n) :
    (diagramShape (diagram p)).weight = n := by
  rw [diagramShape_weight, rowLens_diagram, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]

/-- Terminal shapes of a given weight are indexed by the partitions in the statement. -/
private noncomputable def partitionShapeEquiv (n : ℕ) :
    Nat.Partition n ≃ {p : Shape // p.weight = n} where
  toFun p := ⟨diagramShape (diagram p), diagramShape_partition_weight p⟩
  invFun q := diagramPartition n (shapeDiagram q.1) (by
    rw [← diagramShape_weight, diagramShape_shapeDiagram, q.2])
  left_inv p := by
    have hd : shapeDiagram (diagramShape (diagram p)) = diagram p :=
      diagramShape_injective (diagramShape_shapeDiagram _)
    apply Nat.Partition.ext
    change ((shapeDiagram (diagramShape (diagram p))).rowLens : Multiset ℕ) = p.parts
    rw [hd, rowLens_diagram, Multiset.sort_eq]
  right_inv q := by
    apply Subtype.ext
    dsimp only
    rw [diagram_diagramPartition, diagramShape_shapeDiagram]

private theorem topChain_finite (m : ℕ) (p : Shape) : Finite (TopChain m p) := by
  by_cases hp : p m = 0
  · exact Finite.of_equiv _ (topChainPatternEquiv m p hp).symm
  · let : IsEmpty (TopChain m p) := ⟨fun B => hp (topChain_length_bound B)⟩
    infer_instance

/-- Group the chains of weight n by their terminal partition, then sum their hook-content counts. -/
theorem weightedChain_card (m n : ℕ) :
    (Nat.card {B : Chain m // (B.1.shape 0).weight = n} : ℚ) = hookContentSum n (m : ℚ) := by
  let terminal (B : {B : Chain m // (B.1.shape 0).weight = n}) :
      {p : Shape // p.weight = n} := ⟨B.1.1.shape 0, B.2⟩
  let pt := (partitionShapeEquiv n).symm.toFun ∘ terminal
  let e (p : Nat.Partition n) : {B // pt B = p} ≃ TopChain m (diagramShape (diagram p)) := by
    have he (B : {B : Chain m // (B.1.shape 0).weight = n}) :
        pt B = p ↔ B.1.1.shape 0 = diagramShape (diagram p) := by
      change (partitionShapeEquiv n).symm (terminal B) = p ↔ _
      rw [Equiv.symm_apply_eq]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    exact {
      toFun B := ⟨B.1.1, (he B.1).mp B.2⟩
      invFun B := ⟨⟨B.1, by rw [B.2, diagramShape_partition_weight p]⟩, (he _).mpr B.2⟩
      left_inv B := Subtype.ext (Subtype.ext rfl)
      right_inv B := Subtype.ext rfl }
  let eqv := (Equiv.sigmaFiberEquiv pt).symm.trans (Equiv.sigmaCongrRight e)
  let _ (p : Nat.Partition n) : Finite (TopChain m (diagramShape (diagram p))) :=
    topChain_finite m _
  rw [Nat.card_congr eqv, Nat.card_sigma, Nat.cast_sum, hookContentSum]
  apply Finset.sum_congr rfl
  intro p _
  exact hook_content_topChain_all (diagram p) m

end HookContent

namespace HookContent

open GrowthRule
open OMA.S_mo_263680

private theorem binomialCoefficient_nat (m r : ℕ) :
    binomialCoefficient (m : ℚ) r = (m.multichoose r : ℚ) := by
  rw [binomialCoefficient, ascPochhammer_nat_eq_natCast_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, Nat.multichoose_eq]
  have hn : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  exact (div_eq_iff hn).mpr (mul_comm _ _)

private theorem choose_two_cast (d : ℕ) :
    ((((d + 1 : ℕ) : ℚ) ^ 2 - ((d + 1 : ℕ) : ℚ)) / 2) = ((d + 1).choose 2 : ℚ) := by
  have hn : d * (d + 1) = 2 * (d + 1).choose 2 := by
    simpa [Nat.descFactorial_succ] using Nat.descFactorial_eq_factorial_mul_choose (d + 1) 2
  have hq : (d : ℚ) * (d + 1) = 2 * ((d + 1).choose 2 : ℚ) := by exact_mod_cast hn
  push_cast
  rw [div_eq_iff (by norm_num : (2 : ℚ) ≠ 0)]
  calc
    ((d : ℚ) + 1) ^ 2 - ((d : ℚ) + 1) = (d : ℚ) * (d + 1) := by ring
    _ = _ := hq.trans (mul_comm _ _)

/-- The weight-preserving growth-diagram bijection identifies the two counts. -/
theorem hook_content_symmetric_matrix_sum (m n : ℕ) :
    (∑ r ∈ Finset.range (n / 2 + 1),
      ((m.choose 2).multichoose r : ℚ) * (m.multichoose (n - 2 * r) : ℚ)) =
        hookContentSum n (m : ℚ) := by
  calc
    _ = (Nat.card {A : SymmetricMatrix m // rectangleWeight A.extend m m = n} : ℚ) := by
      rw [symmetricMatrixWeight_card, Nat.cast_sum]
      simp only [Nat.cast_mul]
    _ = _ := by
      rw [Nat.card_congr (symmetricMatrixWeightEquiv m n), weightedChain_card]

end HookContent

theorem OMA.solution : type_of% @OMA.S_mo_263680.main := by
  apply HookContent.exact_positive_reduction.mpr
  intro n d
  dsimp only
  rw [HookContent.choose_two_cast]
  simp only [HookContent.binomialCoefficient_nat]
  exact HookContent.hook_content_symmetric_matrix_sum (d + 1) n
