import OMAStatements.S_oeis_a215962

-- Reduction oeis-a215962.R1 of A215962.
-- Credit: @para1lel

namespace OMA.R_oeis_a215962_R1

open Filter
open OMA.S_oeis_a215962 (a Li)

/-- The exponent is positive, so an odd base greater than one produces an even composite. -/
theorem even_base_of_prime {b : ℕ} (hb : 1 < b) (hp : (1 + b ^ 16384).Prime) : 2 ∣ b := by
  have hpow : b ≤ b ^ 16384 := by
    calc
      b = b ^ 1 := by simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  obtain h | h := hp.eq_two_or_odd
  · omega
  · have hm : b ^ 16384 % 2 = 0 := by omega
    exact Nat.prime_two.dvd_of_dvd_pow (Nat.dvd_iff_mod_eq_zero.mpr hm)

/-- Reparametrizing the contributing bases by halving is a bijection. -/
theorem even_base_count (n : ℕ) : a n =
    ((Finset.Ioo 0 (10 ^ n / 2)).filter fun b => (1 + (2 * b) ^ 16384).Prime).card := by
  cases n with
  | zero => simp [a]
  | succ n =>
    have heven : 2 ∣ (10 : ℕ) ^ (n + 1) := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_right (by decide : 2 ∣ 10) _
    have hdiv : 10 ^ (n + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp heven
    unfold a
    refine Finset.card_bij (fun b _ => b / 2) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hb
      obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hb
      have hmod := Nat.dvd_iff_mod_eq_zero.mp (even_base_of_prime hl hp)
      have heq : 2 * (b / 2) = b := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by rwa [heq]⟩
    · intro b hb c hc heq
      obtain ⟨hb, hpb⟩ := Finset.mem_filter.mp hb
      obtain ⟨hc, hpc⟩ := Finset.mem_filter.mp hc
      have hmodb := Nat.dvd_iff_mod_eq_zero.mp (even_base_of_prime (Finset.mem_Ioo.mp hb).1 hpb)
      have hmodc := Nat.dvd_iff_mod_eq_zero.mp (even_base_of_prime (Finset.mem_Ioo.mp hc).1 hpc)
      omega
    · intro b hb
      obtain ⟨hb, hp⟩ := Finset.mem_filter.mp hb
      obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hb
      exact ⟨2 * b, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hp⟩, by omega⟩

/-- The odd-prime roots are exactly the elements of multiplicative order 32768. -/
theorem root_iff_order {p : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (x : ZMod p) :
    x ^ 16384 + 1 = 0 ↔ orderOf x = 32768 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hpodd.symm⟩
  rw [← eq_neg_iff_add_eq_zero]
  constructor
  · intro hx
    change x ^ (2 ^ 14) = -1 at hx
    change orderOf x = 2 ^ (14 + 1)
    apply orderOf_eq_prime_pow
    · rw [hx]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hx, neg_one_sq]
  · intro hx
    have hsq : (x ^ 16384) ^ 2 = 1 := by
      rw [← pow_mul, show 16384 * 2 = 32768 by decide, ← hx, pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp hsq with hone | hneg
    · have hd := orderOf_dvd_of_pow_eq_one hone
      rw [hx] at hd
      norm_num at hd
    · exact hneg

/-- Consequently, each odd prime factor belongs to one residue class modulo 32768. -/
theorem divisor_progression {p b : ℕ} (hp : p.Prime) (hpodd : p ≠ 2)
    (hd : p ∣ 1 + b ^ 16384) : 32768 ∣ p - 1 := by
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt (n := 14) hp hpodd (by simpa [add_comm] using hd)
  exact ⟨k, by omega⟩

private theorem primitive_root_count {p : ℕ} [Fact p.Prime] :
    (primitiveRoots 32768 (ZMod p)).card = if 32768 ∣ p - 1 then 16384 else 0 := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  by_cases hd : 32768 ∣ p - 1
  · obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := (ZMod p)ˣ)).mp inferInstance
    rw [hcard] at hg
    have hd' : 32768 ∣ orderOf g := hg ▸ hd
    have h0 : orderOf g ≠ 0 := by rw [hg]; have := hp.two_le; omega
    have hord : orderOf ((g ^ (orderOf g / 32768) : (ZMod p)ˣ) : ZMod p) = 32768 := by
      rw [orderOf_units, orderOf_pow_orderOf_div h0 hd']
    let x : ZMod p := (g ^ (orderOf g / 32768) : (ZMod p)ˣ)
    have hprim : IsPrimitiveRoot x 32768 := by
      rw [← show orderOf x = 32768 from hord]
      exact IsPrimitiveRoot.orderOf x
    rw [if_pos hd, hprim.card_primitiveRoots]
    exact Nat.totient_prime_pow_succ Nat.prime_two 14
  · rw [if_neg hd]
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun x hx => by
      have hprim := (mem_primitiveRoots (by decide : 0 < 32768)).mp hx
      have hx0 := hprim.ne_zero (by decide)
      apply hd
      rw [hprim.eq_orderOf]
      exact ZMod.orderOf_dvd_card_sub_one hx0

/-- Exactly 16384 residue classes are roots at the primes congruent to 1 modulo 32768. -/
theorem local_root_count {p : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) :
    ((Finset.range p).filter (fun x => p ∣ 1 + x ^ 16384)).card =
      if 32768 ∣ p - 1 then 16384 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← primitive_root_count (p := p)]
  have hroot (x : ℕ) : p ∣ 1 + x ^ 16384 ↔ (x : ZMod p) ∈ primitiveRoots 32768 (ZMod p) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_comm,
      root_iff_order hp hpodd, mem_primitiveRoots (by decide : 0 < 32768)]
    constructor
    · intro h
      rw [← h]
      exact IsPrimitiveRoot.orderOf _
    · exact fun h => h.eq_orderOf.symm
  refine Finset.card_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_
  · exact fun x hx => (hroot x).mp (Finset.mem_filter.mp hx).2
  · intro x hx y hy hxy
    have hxl := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hyl := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    simpa only [ZMod.val_natCast_of_lt hxl, ZMod.val_natCast_of_lt hyl] using congrArg ZMod.val hxy
  · intro x hx
    have hx' : (x.val : ZMod p) ∈ primitiveRoots 32768 (ZMod p) := by simpa using hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt, (hroot x.val).mpr hx'⟩,
      ZMod.natCast_zmod_val x⟩

/-- The root count at two is one, so its Euler factor is one. -/
theorem local_factor_two :
    (1 - (((Finset.range 2).filter (fun x => 2 ∣ 1 + x ^ 16384)).card : ℝ) / 2) /
      (1 - 1 / (2 : ℝ)) = 1 := by
  have h : (Finset.range 2).filter (fun x => 2 ∣ 1 + x ^ 16384) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · intro ⟨hx, hd⟩
      interval_cases x
      · simp at hd
      · rfl
    · rintro rfl
      norm_num
  norm_num [h]

open scoped Topology

/-- Bateman–Horn for the degree-16384 polynomial, with its local factors. -/
def H1 : Prop := ∃ c : ℝ,
  Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ≠ 2),
    (1 - (((Finset.range p).filter (fun x => p ∣ 1 + x ^ 16384)).card : ℝ) / p) /
      (1 - 1 / (p : ℝ))) atTop (𝓝 c) ∧
  Asymptotics.IsEquivalent atTop
    (fun n : ℕ => (((Finset.Ioo 0 (10 ^ n / 2)).filter fun b => (1 + (2 * b) ^ 16384).Prime).card : ℝ))
    (fun n : ℕ => (c / 16384) * Li ((10 : ℝ) ^ n))

/-- The explicit product has its normalized limit in the stated decimal interval. -/
def H2 : Prop := ∀ c : ℝ,
  Tendsto (fun N : ℕ => ∏ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ≠ 2),
    (1 - (if 32768 ∣ p - 1 then 16384 else 0 : ℝ) / p) / (1 - 1 / (p : ℝ))) atTop (𝓝 c) →
  |c / 16384 - 0.000488872| ≤ 1 / 10 ^ 9

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a215962.main := by
  intro h₁ h₂
  obtain ⟨c, hlim, hasym⟩ := h₁
  have hproducts (N : ℕ) :
      (∏ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ≠ 2),
        (1 - (((Finset.range p).filter (fun x => p ∣ 1 + x ^ 16384)).card : ℝ) / p) /
          (1 - 1 / (p : ℝ))) =
      (∏ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ≠ 2),
        (1 - (if 32768 ∣ p - 1 then 16384 else 0 : ℝ) / p) / (1 - 1 / (p : ℝ))) := by
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨_, hprime, hodd⟩ := Finset.mem_filter.mp hp
    rw [local_root_count hprime hodd]
    split <;> norm_num
  refine ⟨c / 16384, h₂ c ?_, ?_⟩
  · simpa only [hproducts] using hlim
  · simpa only [← even_base_count] using hasym

end OMA.R_oeis_a215962_R1
