import OMAStatements.S_oeis_a235354

/-!
Rereading in decimal never decreases a numeral written in a smaller base.
Thus sufficiently late prime rereadings below base ten pass every fixed
finite prime-divisor sieve. A uniform sieve estimate gives the arithmetic
mean and also forces base ten to occur infinitely often.
-/

namespace OMA.R_oeis_a235354_R1

open Finset Filter
open OMA.S_oeis_a235354 (a reread)

private noncomputable def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

private theorem primeAt_prime (n : ℕ) : (primeAt n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)

private theorem primeAt_ge (n : ℕ) : n - 1 ≤ primeAt n :=
  Nat.le_nth (fun h => (Nat.infinite_setOfPred_prime h).elim)

private theorem reread_ge {b : ℕ} (hb : b ≤ 10) (m : ℕ) : m ≤ reread b m := by
  have h (digits : List ℕ) : Nat.ofDigits b digits ≤ Nat.ofDigits 10 digits := by
    induction digits with
    | nil => simp only [Nat.ofDigits_nil, le_rfl]
    | cons d ds ih =>
      simp only [Nat.ofDigits_cons]
      gcongr
  simpa only [reread, Nat.ofDigits_digits] using h (Nat.digits b m)

private theorem least_spec (n : ℕ) : 2 ≤ a n ∧ (reread (a n) (primeAt n)).Prime ∧ a n ≤ 10 := by
  let S := {k : ℕ | 2 ≤ k ∧ (reread k (primeAt n)).Prime}
  have hten : 10 ∈ S := ⟨by decide, by simpa only [reread, Nat.ofDigits_digits] using primeAt_prime n⟩
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨10, hten⟩
  exact ⟨hmin.1, hmin.2, Nat.sInf_le hten⟩

private def Survives (B n : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ b ≤ 9 ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ reread b (primeAt n)

private noncomputable def sifted (B n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (Survives B)

private noncomputable def smallBases (n : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun i => a i < 10)

private theorem survives_of_late {B n : ℕ} (hn : B + 1 < n) (hsmall : a n < 10) : Survives B n := by
  obtain ⟨ha2, hp, ha10⟩ := least_spec n
  refine ⟨a n, ha2, by omega, fun q hq hqB hdiv => ?_⟩
  have hge := (primeAt_ge n).trans (reread_ge ha10 (primeAt n))
  have hq2 := hq.two_le
  rcases hp.eq_one_or_self_of_dvd q hdiv with h | h <;> omega

/-- For any cutoff, all but the first cutoff-plus-one exceptional indices pass the sieve. -/
theorem count_le_sifted (B n : ℕ) : (smallBases n).card ≤ B + 1 + (sifted B n).card := by
  classical
  have hsub : smallBases n ⊆ (Icc 1 (B + 1)) ∪ sifted B n := by
    intro i hi
    obtain ⟨hmem, hai⟩ := mem_filter.mp hi
    by_cases h : i ≤ B + 1
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hmem).1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hmem, survives_of_late (lt_of_not_ge h) hai⟩)
  calc
    _ ≤ ((Icc 1 (B + 1)) ∪ sifted B n).card := card_le_card hsub
    _ ≤ (Icc 1 (B + 1)).card + (sifted B n).card := card_union_le _ _
    _ = _ := by simp

private noncomputable def proportion (n : ℕ) : ℝ := ((smallBases n).card : ℝ) / n

private theorem proportion_zero
    (hs : ∀ ε : ℝ, 0 < ε → ∃ B N : ℕ, ∀ n ≥ N, ((sifted B n).card : ℝ) ≤ ε * n) :
    Tendsto proportion atTop (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro z hz
    exact Eventually.of_forall fun n => hz.trans_le (by unfold proportion; positivity)
  · intro z hz
    obtain ⟨B, N, hN⟩ := hs (z / 2) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((B : ℝ) + 1) / z)
    refine eventually_atTop.2 ⟨max (max N K) 1, fun n hn => ?_⟩
    have hnN : N ≤ n := by omega
    have hnK : (K : ℝ) ≤ n := by exact_mod_cast (show K ≤ n by omega)
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h := (div_lt_iff₀ hz).mp (hK.trans_le hnK)
    have hcount : ((smallBases n).card : ℝ) ≤ (B : ℝ) + 1 + (sifted B n).card := by
      exact_mod_cast count_le_sifted B n
    unfold proportion
    apply (div_lt_iff₀ hn0).mpr
    linarith only [h, hcount, hN n hnN]

private theorem loss_bound (n : ℕ) :
    0 ≤ (∑ i ∈ Icc 1 n, ((10 : ℝ) - a i)) ∧
    (∑ i ∈ Icc 1 n, ((10 : ℝ) - a i)) ≤ 8 * ((smallBases n).card : ℝ) := by
  classical
  have hle (i : ℕ) : (a i : ℝ) ≤ 10 := by exact_mod_cast (least_spec i).2.2
  have hge (i : ℕ) : (2 : ℝ) ≤ a i := by exact_mod_cast (least_spec i).1
  refine ⟨sum_nonneg (fun i _ => sub_nonneg.mpr (hle i)), ?_⟩
  have h : (∑ i ∈ Icc 1 n, ((10 : ℝ) - a i)) ≤
      ∑ i ∈ Icc 1 n, if a i < 10 then (8 : ℝ) else 0 := by
    apply sum_le_sum
    intro i _
    split_ifs with hi
    · linarith only [hge i]
    · have he : a i = 10 := by have := (least_spec i).2.2; omega
      simp [he]
  exact h.trans (by rw [← sum_filter]; simp [smallBases, mul_comm])

private theorem base_ten_infinite (h0 : Tendsto proportion atTop (nhds 0)) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 10} := by
  classical
  by_contra h
  have hf : {n : ℕ | 1 ≤ n ∧ a n = 10}.Finite := by simpa using h
  let K := hf.toFinset.card
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h0).2 (1 / 2) (by norm_num))
  let n := max N (2 * K + 1)
  have hn : 0 < n := by dsimp [n]; omega
  have hNn : N ≤ n := le_max_left _ _
  have hKn : 2 * K < n := by dsimp [n]; omega
  have hsize : ((Icc 1 n).filter (fun i => ¬ a i < 10)).card ≤ K := by
    apply card_le_card
    intro i hi
    obtain ⟨hi, hai⟩ := mem_filter.mp hi
    apply hf.mem_toFinset.mpr
    exact ⟨(mem_Icc.mp hi).1, by have := (least_spec i).2.2; omega⟩
  have hsum : (smallBases n).card + ((Icc 1 n).filter (fun i => ¬ a i < 10)).card = n := by
    simpa [smallBases] using card_filter_add_card_filter_not (s := Icc 1 n) (p := fun i => a i < 10)
  have hbad : n ≤ (smallBases n).card + K := by omega
  have hbadR : (n : ℝ) ≤ ((smallBases n).card : ℝ) + (K : ℝ) := by exact_mod_cast hbad
  have hKnR : (2 : ℝ) * (K : ℝ) < n := by exact_mod_cast hKn
  have hnk : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsmall := (div_lt_iff₀ hnk).mp (hN n hNn)
  linarith only [hbadR, hKnR, hsmall]

private theorem mean_ten (h0 : Tendsto proportion atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (∑ i ∈ Icc 1 n, (a i : ℝ)) / n) atTop (nhds 10) := by
  let loss (n : ℕ) : ℝ := (∑ i ∈ Icc 1 n, ((10 : ℝ) - a i)) / n
  have hl : Tendsto loss atTop (nhds 0) := by
    apply squeeze_zero' (g := fun n => 8 * proportion n)
    · exact Eventually.of_forall fun n => div_nonneg (loss_bound n).1 (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun n => by
        dsimp [loss, proportion]
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (loss_bound n).2 (Nat.cast_nonneg _)
    · simpa only [mul_zero] using (tendsto_const_nhds (x := (8 : ℝ))).mul h0
  have hlim : Tendsto (fun n => 10 - loss n) atTop (nhds 10) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (10 : ℝ))).sub hl
  refine hlim.congr' (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  dsimp [loss]
  simp only [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp
  <;> ring

/-- Infinite occurrences for the bases below ten. -/
def H1 : Prop := ∀ b : ℕ, 2 ≤ b → b < 10 → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = b}

/-- Finite prime-divisor sieves remove all but arbitrarily small upper proportions. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ B N : ℕ, ∀ n ≥ N, ((sifted B n).card : ℝ) ≤ ε * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235354.main := by
  intro h1 h2
  have h0 := proportion_zero h2
  refine ⟨fun b hb htop => ?_, mean_ten h0⟩
  rcases eq_or_lt_of_le htop with rfl | hlt
  · exact base_ten_infinite h0
  · exact h1 b hb hlt

end OMA.R_oeis_a235354_R1
