import OMAStatements.S_oeis_a300002

namespace OMA.R_oeis_a300002_R1

open OMA.S_oeis_a300002 Polynomial

private theorem lex_injective {a : ℕ → ℕ} (ha : IsLexEarliest a) : Function.Injective a := by
  intro i j heq
  by_contra hne
  exact ha.2.1 0 (C (a i : ℚ)) {i, j} (by simp) (by simp [hne]) (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp
    · simp [heq])

private theorem lex_zero {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 0 = 1 := by
  have hp := ha.1 0
  by_contra hne
  obtain ⟨k, P, S, _, hc, hlt, _, _⟩ := ha.2.2 0 1 (by decide) (by omega)
  have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ Nat.not_lt_zero i (hlt i hi)
  simp [hS] at hc

private theorem eventually_gt {a : ℕ → ℕ} (ha : Function.Injective a) (y : ℕ) :
    ∃ N : ℕ, ∀ i : ℕ, N ≤ i → y < a i := by
  classical
  have hfinite : ({i : ℕ | a i ≤ y} : Set ℕ).Finite := (Set.finite_Iic y).preimage ha.injOn
  let S := hfinite.toFinset
  refine ⟨S.sup id + 1, fun i hi ↦ ?_⟩
  by_contra! hle
  have hm : i ∈ S := hfinite.mem_toFinset.mpr hle
  have hs : i ≤ S.sup id := Finset.le_sup (f := id) hm
  omega

private theorem cleared_extrapolation {a : ℕ → ℕ} {n y k : ℕ} {P : ℚ[X]}
    {S : Finset ℕ} (hdeg : P.natDegree ≤ k) (hcard : S.card = k + 1)
    (hP : ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)) (hy : P.eval (n : ℚ) = (y : ℚ)) :
    let d (i : ℕ) := ∏ j ∈ S.erase i, ((i : ℤ) - j)
    (∑ i ∈ S, (a i : ℤ) * (∏ j ∈ S.erase i, ((n : ℤ) - j)) *
      (∏ j ∈ S.erase i, d j)) = (y : ℤ) * ∏ j ∈ S, d j := by
  have hdg : P.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt P.degree_le_natDegree ?_
    exact_mod_cast (show P.natDegree < S.card by omega)
  have hcast : Set.InjOn (fun i : ℕ ↦ (i : ℚ)) S := by
    intro i _ j _ hij
    change (i : ℚ) = (j : ℚ) at hij
    exact_mod_cast hij
  have hpoly := Lagrange.eq_interpolate_of_eval_eq (fun i ↦ (a i : ℚ)) hcast hdg hP
  rw [hpoly, Lagrange.interpolate_apply] at hy
  simp only [eval_finsetSum, eval_mul, eval_C, Lagrange.basis, Lagrange.basisDivisor, eval_prod,
    eval_sub, eval_X] at hy
  let d (i : ℕ) := ∏ j ∈ S.erase i, ((i : ℚ) - j)
  let u (i : ℕ) := ∏ j ∈ S.erase i, ((n : ℚ) - j)
  have hd (i : ℕ) : d i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (by exact_mod_cast h.symm)
  have hy' : (∑ i ∈ S, (a i : ℚ) * ((d i)⁻¹ * u i)) = y := by
    simpa only [d, u, Finset.prod_mul_distrib, Finset.prod_inv_distrib] using hy
  have hclear : (∑ i ∈ S, (a i : ℚ) * u i * (∏ j ∈ S.erase i, d j)) =
      (y : ℚ) * ∏ j ∈ S, d j := by
    rw [← hy', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.mul_prod_erase S d hi]
    calc
      (a i : ℚ) * u i * (∏ j ∈ S.erase i, d j) =
          (a i : ℚ) * u i * (∏ j ∈ S.erase i, d j) * ((d i)⁻¹ * d i) := by
        rw [inv_mul_cancel₀ (hd i), mul_one]
      _ = _ := by ring
  dsimp only [d, u] at hclear
  dsimp only
  exact_mod_cast hclear

private theorem extrapolation_omits_zero {a : ℕ → ℕ} {p y k : ℕ} {P : ℚ[X]}
    {S : Finset ℕ} (hp : p.Prime) (ha0 : a 0 = 1) (hy : 1 < y) (hyp : y < p)
    (hdeg : P.natDegree ≤ k) (hcard : S.card = k + 1) (hlt : ∀ i ∈ S, i < p)
    (hP : ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)) (hey : P.eval (p : ℚ) = (y : ℚ)) :
    0 ∉ S := by
  intro hzero
  have : Fact p.Prime := ⟨hp⟩
  let d (i : ℕ) := ∏ j ∈ S.erase i, ((i : ZMod p) - j)
  have hcast {i j : ℕ} (hi : i < p) (hj : j < p) (h : (i : ZMod p) = j) : i = j := by
    simpa only [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using
      (ZMod.natCast_eq_natCast_iff' i j p).mp h
  have hd (i : ℕ) (hi : i ∈ S) : d i ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr fun h ↦ hne (hcast (hlt i hi) (hlt j hjS) h).symm
  have hden : (∏ j ∈ S, d j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hd
  have hInt := cleared_extrapolation hdeg hcard hP hey
  dsimp only at hInt
  have hz := congrArg (Int.castRingHom (ZMod p)) hInt
  simp only [map_sum, map_prod, map_mul, map_sub, Int.coe_castRingHom, Int.cast_natCast,
    ZMod.natCast_self, zero_sub] at hz
  change (∑ i ∈ S, (a i : ZMod p) * (∏ j ∈ S.erase i, -(j : ZMod p)) *
    (∏ j ∈ S.erase i, d j)) = (y : ZMod p) * ∏ j ∈ S, d j at hz
  rw [← Finset.sum_erase_add _ _ hzero] at hz
  have hz0 : (∑ i ∈ S.erase 0, (a i : ZMod p) * (∏ j ∈ S.erase i, -(j : ZMod p)) *
      (∏ j ∈ S.erase i, d j)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hmem : 0 ∈ S.erase i := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hzero⟩
    have hprod : (∏ j ∈ S.erase i, -(j : ZMod p)) = 0 :=
      Finset.prod_eq_zero hmem (by simp)
    rw [hprod, mul_zero, zero_mul]
  rw [hz0, zero_add, ha0, Nat.cast_one, one_mul] at hz
  have hprod : (∏ j ∈ S.erase 0, -(j : ZMod p)) = d 0 := by simp [d]
  rw [hprod, Finset.mul_prod_erase S d hzero] at hz
  have hz' : (1 : ZMod p) * (∏ j ∈ S, d j) = (y : ZMod p) * ∏ j ∈ S, d j := by
    simpa only [one_mul] using hz
  have heq : (1 : ZMod p) = y := mul_right_cancel₀ hden hz'
  have hn : 1 = y := hcast (by omega : 1 < p) hyp (by simpa only [Nat.cast_one] using heq)
  omega

private theorem obstruction_card_ge_two {a : ℕ → ℕ} {n y k : ℕ} {P : ℚ[X]}
    {S : Finset ℕ} (hy : ∀ i, a i ≠ y) (hdeg : P.natDegree ≤ k) (hcard : S.card = k + 1)
    (hP : ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)) (hey : P.eval (n : ℚ) = (y : ℚ)) : 2 ≤ S.card := by
  by_contra! hsmall
  have hc : S.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
  have hdeg0 : P.natDegree = 0 := by omega
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hPi := hP i (Finset.mem_singleton_self i)
  rw [hconst, eval_C] at hPi hey
  exact hy i (by exact_mod_cast hPi.symm.trans hey)

-- Sparse supports eventually cannot extrapolate an omitted value at a prime index.
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (y : ℕ), IsLexEarliest a → 1 < y → (∀ i, a i ≠ y) →
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → p.Prime →
      ∀ S ⊆ Finset.Ico 1 p, 2 ≤ S.card → S.card ≤ p / 2 →
        let d (i : ℕ) := ∏ j ∈ S.erase i, ((i : ℤ) - j)
        (∑ i ∈ S, (a i : ℤ) * (∏ j ∈ S.erase i, ((p : ℤ) - j)) *
          (∏ j ∈ S.erase i, d j)) ≠ (y : ℤ) * ∏ j ∈ S, d j

-- Dense supports cannot extrapolate the omitted value along an unbounded set of primes.
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (y : ℕ), IsLexEarliest a → 1 < y → (∀ i, a i ≠ y) →
    ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧
      ∀ S ⊆ Finset.Ico 1 p, p / 2 < S.card →
        let d (i : ℕ) := ∏ j ∈ S.erase i, ((i : ℤ) - j)
        (∑ i ∈ S, (a i : ℤ) * (∏ j ∈ S.erase i, ((p : ℤ) - j)) *
          (∏ j ∈ S.erase i, d j)) ≠ (y : ℤ) * ∏ j ∈ S, d j

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300002.main := by
  intro h1 h2 a ha
  have hinj := lex_injective ha
  refine ⟨hinj, fun y hy ↦ ?_⟩
  by_contra! hmiss
  have ha0 := lex_zero ha
  have hy1 : 1 < y := by
    have hne := hmiss 0
    omega
  obtain ⟨N, hN⟩ := eventually_gt hinj y
  obtain ⟨M, hM⟩ := h1 a y ha hy1 hmiss
  obtain ⟨p, hp, hprime, hdense⟩ := h2 a y ha hy1 hmiss (max (max N M) (y + 1))
  have hpN : N ≤ p := by omega
  have hpM : M ≤ p := by omega
  have hyp : y < p := by omega
  obtain ⟨k, P, S, hdeg, hc, hlt, hey, hP⟩ := ha.2.2 p y hy (hN p hpN)
  have hzero := extrapolation_omits_zero hprime ha0 hy1 hyp hdeg hc hlt hP hey
  have hsubset : S ⊆ Finset.Ico 1 p := by
    intro i hi
    exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun heq ↦ hzero (heq ▸ hi)), hlt i hi⟩
  have hmin := obstruction_card_ge_two hmiss hdeg hc hP hey
  have heq := cleared_extrapolation hdeg hc hP hey
  by_cases hs : S.card ≤ p / 2
  · exact hM p hpM hprime S hsubset hmin hs heq
  · exact hdense S hsubset (Nat.lt_of_not_ge hs) heq

end OMA.R_oeis_a300002_R1
