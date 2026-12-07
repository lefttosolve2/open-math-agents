import OMAReductions.R_oeis_a359795_R1_H2_R4
import Mathlib

-- Credit: @sunidhiashtekar. The insertion identity is also used by @jknollm in R1.H2.R1.

namespace OddDirichlet

def weight (b : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ j ∈ I, 2 ^ (j + 1)

def cap (k b : ℕ) : ℚ :=
  match k with
  | 0 => 1
  | k + 1 => cap k b / 2 ^ (k + 1) + b * cap k (b + 1)

def mass (S : Finset ℕ) : ℕ := ∑ j ∈ S, (j+1)

theorem insert_weight (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
    weight b (insert i S) = weight b S + b * 2 ^ (i+1) * weight (b+1) S := by
  unfold weight
  rw [Finset.sum_powerset_insert hi]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have h : i ∉ I := fun hit => hi (Finset.mem_powerset.mp hI hit)
  rw [Finset.card_insert_of_notMem h, Finset.prod_insert h,
    Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

theorem cap_nonneg (k b : ℕ) : 0 ≤ cap k b := by
  induction k generalizing b with
  | zero => simp [cap]
  | succ k ih =>
    simp only [cap]
    exact add_nonneg (div_nonneg (ih b) (by positivity))
      (mul_nonneg (Nat.cast_nonneg b) (ih _))

theorem cap_upper (S : Finset ℕ) (b : ℕ) :
    (weight b S : ℚ) ≤ cap S.card b * 2 ^ mass S := by
  induction S using Finset.induction_on_max generalizing b with
  | empty => simp [weight, cap, mass]
  | insert i S hi ih =>
    have hnot : i ∉ S := fun h => lt_irrefl _ (hi i h)
    have hcard : S.card ≤ i := by
      simpa using Finset.card_le_card (show S ⊆ Finset.range i from
        fun j hj => Finset.mem_range.mpr (hi j hj))
    have hpow : (2:ℚ) ^ (S.card+1) ≤ 2 ^ (i+1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hboost : cap S.card b ≤ cap S.card b / 2 ^ (S.card+1) * 2 ^ (i+1) := by
      calc
        _ = cap S.card b / 2 ^ (S.card+1) * 2 ^ (S.card+1) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow (div_nonneg (cap_nonneg ..) (by positivity))
    rw [insert_weight b i S hnot, Finset.card_insert_of_notMem hnot, cap,
      show mass (insert i S) = i + 1 + mass S by simp [mass, hnot], pow_add (2:ℚ) (i+1) (mass S)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ cap S.card b * 2 ^ mass S + b * (2:ℚ) ^ (i+1) *
            (cap S.card (b+1) * 2 ^ mass S) :=
        add_le_add (ih b) (mul_le_mul_of_nonneg_left (ih (b+1)) (by positivity))
      _ ≤ (cap S.card b / 2 ^ (S.card+1) * 2 ^ (i+1)) * 2 ^ mass S +
          b * (2:ℚ) ^ (i+1) * (cap S.card (b+1) * 2 ^ mass S) :=
        add_le_add (mul_le_mul_of_nonneg_right hboost (show (0:ℚ) ≤ 2 ^ mass S by positivity)) (le_refl _)
      _ = _ := by ring

theorem leading_lower (S : Finset ℕ) (b : ℕ) :
    b.ascFactorial S.card * 2 ^ mass S ≤ weight b S := by
  have h := Finset.single_le_sum
    (f := fun I : Finset ℕ => b.ascFactorial I.card * ∏ j ∈ I, 2 ^ (j+1))
    (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr (Finset.Subset.refl S))
  simpa [weight, mass, Finset.prod_pow_eq_pow_sum] using h

theorem range_attains (k b : ℕ) :
    (weight b (Finset.range k) : ℚ) = cap k b * 2 ^ mass (Finset.range k) := by
  induction k generalizing b with
  | zero => simp [weight, cap, mass]
  | succ k ih =>
    rw [Finset.range_add_one, insert_weight _ _ _ (Finset.notMem_range_self),
      show mass (insert k (Finset.range k)) = k+1 + mass (Finset.range k) by simp [mass],
      pow_add (2:ℚ) (k+1) (mass (Finset.range k)), cap]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [ih b, ih (b+1)]
    field_simp

/-- A strict gap between adjacent dyadic scales excludes all supports of
the given cardinalities, without any bound on their prime indices. -/
theorem gap_excludes (S T : Finset ℕ) (d : ℕ)
    (hl : cap S.card 1 * 2 ^ d < ((3:ℕ).ascFactorial T.card : ℚ))
    (hr : cap T.card 3 < ((1:ℕ).ascFactorial S.card : ℚ) * 2 ^ (d+1)) :
    weight 1 S ≠ weight 3 T := by
  intro he
  have ls : (((1:ℕ).ascFactorial S.card : ℚ) * 2 ^ mass S) ≤ weight 1 S := by
    exact_mod_cast leading_lower S 1
  have lt : (((3:ℕ).ascFactorial T.card : ℚ) * 2 ^ mass T) ≤ weight 3 T := by
    exact_mod_cast leading_lower T 3
  have us := cap_upper S 1
  have ut := cap_upper T 3
  by_cases h : mass S ≤ mass T + d
  · have hp : (2:ℚ)^mass S ≤ 2^d * 2^mass T := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have htop := mul_le_mul_of_nonneg_left hp (cap_nonneg S.card 1)
    have hsep := mul_lt_mul_of_pos_right hl (show (0:ℚ) < 2^mass T by positivity)
    rw [← he] at lt
    linarith only [us, lt, htop, hsep]
  · have hp : (2:ℚ)^(d+1) * 2^mass T ≤ 2^mass S := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hbot := mul_le_mul_of_nonneg_left hp
      (show (0:ℚ) ≤ ((1:ℕ).ascFactorial S.card : ℚ) by positivity)
    have hsep := mul_lt_mul_of_pos_right hr (show (0:ℚ) < 2^mass T by positivity)
    rw [he] at ls
    linarith only [ut, ls, hbot, hsep]

theorem five_by_five (S T : Finset ℕ) (hs : S.card = 5) (ht : T.card = 5) :
    weight 1 S ≠ weight 3 T := by
  apply gap_excludes S T 4 <;> rw [hs, ht] <;> decide +kernel

end OddDirichlet

theorem OMA.solution : OMA.R_oeis_a359795_R1_H2_R4.H1 := by
  intro b S
  refine ⟨OddDirichlet.leading_lower S b, ?_⟩
  change OddDirichlet.weight b S * 2 ^ OddDirichlet.mass (Finset.range S.card) ≤
    OddDirichlet.weight b (Finset.range S.card) * 2 ^ OddDirichlet.mass S
  have hu := OddDirichlet.cap_upper S b
  have he := OddDirichlet.range_attains S.card b
  have hh := mul_le_mul_of_nonneg_right hu
    (show (0:ℚ) ≤ 2 ^ OddDirichlet.mass (Finset.range S.card) by positivity)
  have hq : (OddDirichlet.weight b S : ℚ) * 2 ^ OddDirichlet.mass (Finset.range S.card) ≤
      (OddDirichlet.weight b (Finset.range S.card) : ℚ) * 2 ^ OddDirichlet.mass S := by
    rw [he]
    simpa only [mul_right_comm (OddDirichlet.cap S.card b)] using hh
  exact_mod_cast hq
