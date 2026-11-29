import OMAStatements.S_mo_17632

/-!
A larger first term eventually dominates the entire power sum of a sequence
with a smaller first term. After identifying the first terms, remove their
contribution from every power sum and apply the same argument to the tails.
This is the recovery argument described in the accepted MathOverflow answer.
-/

namespace MO17632

private theorem power_le (c : ℕ → ℝ) (hn : ∀ i, 0 ≤ c i) (ha : Antitone c)
    (t i : ℕ) : c i ^ (t + 2) ≤ c 0 ^ t * c i ^ 2 := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn i) (ha (Nat.zero_le i)) t)
    (sq_nonneg (c i))

private theorem power_summable (c : ℕ → ℝ) (hn : ∀ i, 0 ≤ c i) (ha : Antitone c)
    (hs : Summable (fun i => c i ^ 2)) (p : ℕ) (hp : 2 ≤ p) :
    Summable (fun i => c i ^ p) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 2 t]
  exact Summable.of_nonneg_of_le (fun i => pow_nonneg (hn i) _)
    (power_le c hn ha t) (hs.mul_left (c 0 ^ t))

private theorem head_le (c d : ℕ → ℝ) (hcn : ∀ i, 0 ≤ c i) (hdn : ∀ i, 0 ≤ d i)
    (hca : Antitone c) (hda : Antitone d)
    (hcs : Summable (fun i => c i ^ 2)) (hds : Summable (fun i => d i ^ 2))
    (he : ∀ p : ℕ, 2 ≤ p → ∑' i, c i ^ p = ∑' i, d i ^ p) :
    c 0 ≤ d 0 := by
  by_contra! h
  have ha : 0 < c 0 := (hdn 0).trans_lt h
  let D := (∑' i, d i ^ 2) + 1
  have hD : 0 < D :=
    add_pos_of_nonneg_of_pos (tsum_nonneg fun i => sq_nonneg (d i)) zero_lt_one
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (div_pos (pow_pos ha 2) hD) ((div_lt_one ha).2 h)
  have hsmall : (d 0 / c 0) ^ t * D < c 0 ^ 2 := (lt_div_iff₀ hD).mp ht
  have hct := power_summable c hcn hca hcs (t + 2) (by omega)
  have hdt := power_summable d hdn hda hds (t + 2) (by omega)
  have hlow : c 0 ^ (t + 2) ≤ ∑' i, c i ^ (t + 2) :=
    hct.le_tsum 0 (fun i _ => pow_nonneg (hcn i) _)
  have hupper : (∑' i, d i ^ (t + 2)) ≤ d 0 ^ t * (∑' i, d i ^ 2) := by
    rw [← tsum_mul_left]
    exact hdt.tsum_le_tsum (power_le d hdn hda t) (hds.mul_left (d 0 ^ t))
  rw [he (t + 2) (by omega), pow_add] at hlow
  have hlarge : c 0 ^ t * c 0 ^ 2 ≤ d 0 ^ t * D :=
    hlow.trans (hupper.trans (mul_le_mul_of_nonneg_left (by dsimp [D]; linarith)
      (pow_nonneg (hdn 0) _)))
  have hcancel : c 0 ^ t * ((d 0 / c 0) ^ t * D) = d 0 ^ t * D := by
    rw [div_pow, ← mul_assoc, mul_comm (c 0 ^ t), div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  have hstrict := mul_lt_mul_of_pos_left hsmall (pow_pos ha t)
  rw [hcancel] at hstrict
  exact (not_lt_of_ge hlarge) hstrict

private theorem coeff_eq (n : ℕ) (c d : ℕ → ℝ)
    (hcn : ∀ i, 0 ≤ c i) (hdn : ∀ i, 0 ≤ d i) (hca : Antitone c) (hda : Antitone d)
    (hcs : Summable (fun i => c i ^ 2)) (hds : Summable (fun i => d i ^ 2))
    (he : ∀ p : ℕ, 2 ≤ p → ∑' i, c i ^ p = ∑' i, d i ^ p) :
    c n = d n := by
  have hzero : c 0 = d 0 :=
    (head_le c d hcn hdn hca hda hcs hds he).antisymm
      (head_le d c hdn hcn hda hca hds hcs (fun p hp => (he p hp).symm))
  cases n with
  | zero => exact hzero
  | succ n =>
      have htail (p : ℕ) (hp : 2 ≤ p) :
          ∑' i, c (i + 1) ^ p = ∑' i, d (i + 1) ^ p := by
        have hcp := power_summable c hcn hca hcs p hp
        have hdp := power_summable d hdn hda hds p hp
        have hs := he p hp
        rw [hcp.tsum_eq_zero_add, hdp.tsum_eq_zero_add, hzero] at hs
        exact add_left_cancel hs
      have hinj : Function.Injective (fun i : ℕ => i + 1) := fun _ _ h => Nat.add_right_cancel h
      exact coeff_eq n (fun i => c (i + 1)) (fun i => d (i + 1))
        (fun i => hcn (i + 1)) (fun i => hdn (i + 1))
        (fun _ _ h => hca (Nat.add_le_add_right h 1))
        (fun _ _ h => hda (Nat.add_le_add_right h 1))
        (hcs.comp_injective hinj) (hds.comp_injective hinj) htail

theorem unique_of_power_sums (c d : ℕ → ℝ)
    (hcn : ∀ i, 0 ≤ c i) (hdn : ∀ i, 0 ≤ d i) (hca : Antitone c) (hda : Antitone d)
    (hcs : Summable (fun i => c i ^ 2)) (hds : Summable (fun i => d i ^ 2))
    (he : ∀ p : ℕ, 2 ≤ p → ∑' i, c i ^ p = ∑' i, d i ^ p) :
    c = d :=
  funext fun n => coeff_eq n c d hcn hdn hca hda hcs hds he

end MO17632

theorem OMA.solution : type_of% @OMA.S_mo_17632.main :=
  MO17632.unique_of_power_sums
