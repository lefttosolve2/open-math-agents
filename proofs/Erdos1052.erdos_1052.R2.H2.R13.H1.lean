import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R13

/-!
Estimates for the repeated and simple odd prime factors in reduction 100431.
The odd-square tail telescopes. For the finite valuation budget, only six primes
have a factor above the common cutoff 62/61.
-/

-- Step Erdos1052.erdos_1052.R2.H2.R13.H1
-- Credit: @Rexarrior
-- Reuses the author's independently checked bound on the identical R13.H1 type.
namespace OddComponentEstimates

private theorem odd_square_tail (R : Finset ℕ) : ∀ (t : ℕ), 5 ≤ t →
    (∀ q ∈ R, q.Prime ∧ t ≤ q) →
    ∏ q ∈ R, (1 + 1 / (q : ℚ)^2) ≤ 1 + 1 / (2*(t:ℚ)-3) := by
  induction R using Finset.induction_on_min with
  | empty =>
    intro t ht _
    simp only [Finset.prod_empty, le_add_iff_nonneg_right]
    have h : (5:ℚ) ≤ t := by exact_mod_cast ht
    exact div_nonneg (by decide) (by linarith)
  | insert p S hmin ih =>
    intro t ht hs
    have hp := hs p (Finset.mem_insert_self p S)
    have hp5 : 5 ≤ p := ht.trans hp.2
    have hodd := Nat.odd_iff.mp (hp.1.odd_of_ne_two (by omega))
    have hrest : ∀ q ∈ S, q.Prime ∧ p+2 ≤ q := by
      intro q hq
      have hq' := hs q (Finset.mem_insert_of_mem hq)
      have hgt := hmin q hq
      have hodd' := Nat.odd_iff.mp (hq'.1.odd_of_ne_two (by omega))
      exact ⟨hq'.1, by omega⟩
    have hpt : (t : ℚ) ≤ p := by exact_mod_cast hp.2
    have ht' : (5 : ℚ) ≤ t := by exact_mod_cast ht
    have htail := ih (p+2) (by omega) hrest
    rw [Finset.prod_insert (fun h => (lt_irrefl p) (hmin p h))]
    calc
      _ ≤ (1 + 1/(p:ℚ)^2) * (1 + 1 / (2*((p+2:ℕ):ℚ)-3)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 1 + 1/(2*(p:ℚ)-3) := by
        push_cast
        have h₁ : 0 < (2*(p:ℚ)-3) := by linarith
        have h₂ : 0 < (2*((p:ℚ)+2)-3) := by linarith
        have h₃ : (0 : ℚ) < p := by linarith
        have h₄ : 0 < (p:ℚ)*2-3 := by linarith
        field_simp
        nlinarith
      _ ≤ 1 + 1/(2*(t:ℚ)-3) := by
        gcongr
        linarith

private theorem valuation_pos {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    1 ≤ (1+p).factorization 2 := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)

private def small : Finset ℕ := {7,13,19,31,37,43}

private def factor (p : ℕ) : ℚ := 1 + 1/(p:ℚ)

private theorem fixed_budget (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1) (hc : S.card ≤ 15) :
    ∏ p ∈ S, factor p < 7056/4225 := by
  let U := S.filter (· ∈ small)
  let w := fun p => factor p / (62/61)
  have normed (p : ℕ) (hp : p ∈ S) :
      factor p ≤ (62/61) * (if p ∈ small then w p else 1) := by
    split_ifs with h
    · dsimp [w]; linarith
    · have hlarge : 61 ≤ p := by
        by_contra! hlt
        have tab : ∀ i : Fin 61, i.val.Prime → 7 ≤ i.val → i.val % 6 = 1 → i.val ∈ small := by decide
        exact h (tab ⟨p,hlt⟩ (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2)
      have hp' : (61:ℚ) ≤ p := by exact_mod_cast hlarge
      unfold factor
      have denom := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<61) hp'
      linarith
  have hu : U ⊆ small := fun p hp => (Finset.mem_filter.mp hp).2
  have hw : ∀ p ∈ small, 1 ≤ w p := by
    intro p hp
    have h61 : p ≤ 61 := by
      simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    have h7 : 7 ≤ p := by
      simp only [small, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
    have hpos : (0:ℚ)<p := by exact_mod_cast (show 0 < p by omega)
    have hp' : (p:ℚ) ≤ 61 := by exact_mod_cast h61
    have d := one_div_le_one_div_of_le hpos hp'
    dsimp [w, factor]
    linarith
  have hcprod : (∏ p ∈ U, w p) ≤ ∏ p ∈ small, w p :=
    Finset.prod_le_prod_of_subset_of_one_le hu (fun p hp => (hw p (hu hp)).trans' zero_le_one)
      (fun p hp _ => hw p hp)
  calc
    _ ≤ ∏ p ∈ S, ((62/61) * (if p ∈ small then w p else 1)) :=
      Finset.prod_le_prod (fun p _ => by unfold factor; positivity) normed
    _ = (62/61:ℚ)^S.card * ∏ p ∈ U, w p := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Finset.prod_filter]
    _ ≤ (62/61:ℚ)^15 * ∏ p ∈ small, w p :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) hc) hcprod
        (Finset.prod_nonneg fun p hp => (hw p (hu hp)).trans' zero_le_one) (by positivity)
    _ < 7056 / 4225 := by norm_num [small, w, factor, Finset.prod_insert]

end OddComponentEstimates

open OddComponentEstimates in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R13.H1 := by
  constructor
  · intro R e hs
    calc
      _ ≤ ∏ q ∈ R, (1 + 1/(q:ℚ)^2) := by
        apply Finset.prod_le_prod (fun q _ => by positivity)
        intro q hq
        have h := hs q hq
        have hpow := Nat.pow_le_pow_right (n := q) (by omega : 0 < q) h.2.2
        apply add_le_add_right
        apply one_div_le_one_div_of_le
        · have hqpos : (0:ℚ)<q := by exact_mod_cast h.1.pos
          positivity
        · exact_mod_cast hpow
      _ ≤ 1 + 1/(2*(5:ℚ)-3) := odd_square_tail R 5 (by decide) (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩)
      _ ≤ 520/441 := by norm_num
  · intro S hs
    constructor
    · rw [← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro p hp
      obtain ⟨hprime,h7,hmod⟩ := hs p hp
      by_cases h : p = 7
      · subst p
        have hval : (1+7 : ℕ).factorization 2 = 3 := Nat.factorization_pow_self (n := 3) Nat.prime_two
        rw [hval]
        norm_num
      have h13 : 13 ≤ p := by omega
      have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<13) (show (13:ℚ) ≤ p by exact_mod_cast h13)
      calc
        1 + 1/(p:ℚ) ≤ 14/13 := by linarith
        _ = (14/13:ℚ)^1 := by rw [pow_one]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (valuation_pos hprime h7)
    · intro hbudget
      apply fixed_budget S hs
      calc
        S.card = ∑ _p ∈ S, 1 := by simp
        _ ≤ _ := (Finset.sum_le_sum fun p hp => valuation_pos (hs p hp).1 (hs p hp).2.1).trans hbudget
