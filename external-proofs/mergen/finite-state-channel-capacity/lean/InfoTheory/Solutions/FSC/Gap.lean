import InfoTheory.Solutions.FSC.Deficit
import InfoTheory.Solutions.FSC.Markov
import InfoTheory.Solutions.FSC.Nonrecurrence
import InfoTheory.Bridge.Coding

/-!
A common finite recurrence for return-word probabilities separates every possible
incoming hidden-state law from a reference with a nonrecurrent return law. The
separation holds on one finite block. Pinsker's inequality turns it into a
uniform lower bound for the divergence on that block.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.FSC.Gap

variable {Ω S : Type*} [Fintype Ω] [Fintype S]

/-- A reset, `k` zeros, and a reset. -/
def returnWord (k : ℕ) : List Bool := true :: (List.replicate k false ++ [true])

@[simp] theorem length_returnWord (k : ℕ) : (returnWord k).length = k + 2 := by
  simp [returnWord]

theorem event_difference (P R : ProbDist Ω) (E : Ω → Prop) :
    |eventMass R E - eventMass P E| ≤ 2 * tvDistance P R := by
  classical
  have heq : eventMass R E - eventMass P E = ∑ w : Ω, if E w then R.pmf w - P.pmf w else 0 := by
    unfold eventMass
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : E w <;> simp [hw]
  rw [heq]
  calc
    _ ≤ ∑ w : Ω, |if E w then R.pmf w - P.pmf w else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Ω, |P.pmf w - R.pmf w| := by
      apply Finset.sum_le_sum
      intro w _
      by_cases hw : E w
      · simp [hw, abs_sub_comm]
      · simp [hw]
    _ = 2 * tvDistance P R := by unfold tvDistance; ring

/-- Difference of any signed finite linear combination of event masses. -/
theorem moment_difference {m : ℕ} (P R : ProbDist Ω) (u : Fin m → ℝ) (E : Fin m → Ω → Prop) :
    |(∑ i, u i * eventMass R (E i)) - (∑ i, u i * eventMass P (E i))| ≤
      (∑ i, |u i|) * (2 * tvDistance P R) := by
  have heq : (∑ i, u i * eventMass R (E i)) - (∑ i, u i * eventMass P (E i)) =
      ∑ i, u i * (eventMass R (E i) - eventMass P (E i)) := by
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
  rw [heq]
  calc
    _ ≤ ∑ i, |u i * (eventMass R (E i) - eventMass P (E i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |u i| * (2 * tvDistance P R) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (event_difference P R (E i)) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- The probability-law gap forced by a particular nonzero return moment. -/
noncomputable def variationGap {m : ℕ} (b s : ℝ) (u : Fin m → ℝ) : ℝ :=
  b * |s| / (2 * (1 + ∑ i, |u i|))

theorem variationGap_pos {m : ℕ} {b s : ℝ} (hb : 0 < b) (hs : s ≠ 0) (u : Fin m → ℝ) :
    0 < variationGap b s u := by
  unfold variationGap
  have : 0 < |s| := abs_pos.mpr hs
  positivity

/-- A law whose tested moment vanishes is a fixed positive KL distance from a
reference having that moment `r*s`, provided `r` has a common positive lower bound. -/
theorem uniformKL {m : ℕ} (P R : ProbDist Ω) (u : Fin m → ℝ) (E : Fin m → Ω → Prop)
    {b r s : ℝ} (hb : 0 < b) (hr : b ≤ r) (hs : s ≠ 0) (hac : AbsCont P R)
    (hP : ∑ i, u i * eventMass P (E i) = 0)
    (hR : ∑ i, u i * eventMass R (E i) = r * s) :
    2 * (variationGap b s u) ^ 2 / Real.log 2 ≤ klDivergence P R := by
  have htv := moment_difference P R u E
  have hr0 : 0 ≤ r := hb.le.trans hr
  rw [hR, hP, sub_zero, abs_mul, abs_of_nonneg hr0] at htv
  have hsum : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hden : 0 < 2 * (1 + ∑ i, |u i|) := by linarith
  have htv0 : 0 ≤ tvDistance P R := by unfold tvDistance; positivity
  have hgap : variationGap b s u ≤ tvDistance P R := by
    apply (div_le_iff₀ hden).mpr
    calc
      b * |s| ≤ r * |s| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ ≤ _ := htv
      _ ≤ tvDistance P R * (2 * (1 + ∑ i, |u i|)) := by nlinarith
  have hsq := pow_le_pow_left₀ (variationGap_pos hb hs u).le hgap 2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hlog).mpr
  rw [mul_comm (klDivergence P R)]
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num)).trans (Bridge.pinsker_inequality P R hac)

/-- A recurrence holding at every hidden state also holds for each mixture of
initial hidden states, including a conditional law after an observed prefix. -/
theorem annihilates_mixture {m : ℕ} (u : Fin m → ℝ) (g : Fin m → S → ℝ) (α : S → ℝ)
    (h : ∀ z, ∑ i, u i * g i z = 0) :
    ∑ i, u i * (∑ z, α z * g i z) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  calc
    _ = α z * ∑ i, u i * g i z := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = 0 := by rw [h, mul_zero]

/-- One finite testing length and one positive bit divergence work for all
incoming mixtures and all reference states with the same return law. -/
theorem fixedBlockGap (F : S → List Bool → ℝ) (q : ℕ → ℝ) {b : ℝ} (hb : 0 < b)
    (hrec : ∃ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) ∧
      ∀ n z, ∑ i, u i * F z (returnWord (n + i.val)) = 0)
    (hnonrec : ∀ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) → ∃ n, ∑ i, u i * q (n + i.val) ≠ 0) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ (P R : ProbDist (Fin L → Bool)) (α : S → ℝ) (r : ℝ),
      b ≤ r → AbsCont P R →
      (∀ k, k + 2 ≤ L → eventMass P (prefixEvent (returnWord k)) = ∑ z, α z * F z (returnWord k)) →
      (∀ k, k + 2 ≤ L → eventMass R (prefixEvent (returnWord k)) = r * q k) →
      δ ≤ klDivergence P R := by
  obtain ⟨m, u, hu, hann⟩ := hrec
  obtain ⟨n, hn⟩ := hnonrec m u hu
  let s := ∑ i, u i * q (n + i.val)
  let L := n + m + 2
  have hlen (i : Fin m) : n + i.val + 2 ≤ L := by dsimp [L]; omega
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos := variationGap_pos hb hn u
  refine ⟨L, by dsimp [L]; omega, 2 * (variationGap b s u)^2 / Real.log 2, ?_, ?_⟩
  · exact div_pos (mul_pos (by norm_num) (pow_pos hpos 2)) hlog
  intro P R α r hr hac hP hR
  let E : Fin m → (Fin L → Bool) → Prop := fun i => prefixEvent (returnWord (n + i.val))
  apply uniformKL P R u E hb hr hn hac
  · calc
      _ = ∑ i, u i * (∑ z, α z * F z (returnWord (n + i.val))) := by
        exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (hP _ (hlen i))
      _ = 0 := annihilates_mixture u _ α (hann n)
  · calc
      _ = ∑ i, u i * (r * q (n + i.val)) := by
        exact Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (hR _ (hlen i))
      _ = r * s := by dsimp [s]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring

private theorem end_zeros (k : ℕ) :
    wordEnd Renewal.next 1 (List.replicate k false) = (1 / 2 : ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', wordEnd_append, ih]
    simp [Renewal.next, pow_succ, div_eq_mul_inv]

private theorem weight_zeros (k : ℕ) :
    wordWeight Renewal.prob Renewal.next 1 (List.replicate k false) =
      ∏ i ∈ Finset.range k, Renewal.prob ((1 / 2 : ℝ)^i) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ', wordWeight_append, ih, end_zeros, Finset.prod_range_succ]
    simp

/-- The probability of a reset, `k` zeros and another reset given the incoming
posterior equals the first reset probability times the fixed return law. -/
theorem optimalLaw_return {L k : ℕ} (hk : k + 2 ≤ L) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    eventMass (optimalLaw L x hx) (prefixEvent (returnWord k)) = Renewal.prob x true * Renewal.q k := by
  rw [optimalLaw_prefix_mass L x hx (returnWord k) (by simpa using hk)]
  have ht : Renewal.next x true = 1 := rfl
  rw [returnWord, wordWeight_cons, ht, wordWeight_append, weight_zeros, end_zeros,
    wordWeight_cons, wordWeight_nil, mul_one, Renewal.firstReturn_product]

open InfoTheory.Problems.FiniteStateChannelCapacity in
/-- Uniform finite-block divergence for every distribution of the current
Markov input window and every incoming physical-state posterior. -/
theorem markovBlockGap {kX M : ℕ} (Q : MarkovInput kX M) (proj : Fin kX → Bool) :
    ∃ L : ℕ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (μ : ProbDist (Fin M → Fin kX))
        (P : ProbDist (Fin L → Bool)),
        (∀ v, P.pmf v = ∑ z, μ.pmf z * controlValue Q proj (List.ofFn v) z) →
        δ ≤ klDivergence P (optimalLaw L x hx) := by
  let F (z : Fin M → Fin kX) (u : List Bool) := controlValue Q proj u z
  have hrec : ∃ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) ∧
      ∀ n z, ∑ i, u i * F z (returnWord (n + i.val)) = 0 := exists_returnWord_annihilator Q proj
  have hnonrec : ∀ (m : ℕ) (u : Fin m → ℝ), (∃ i, u i ≠ 0) → ∃ n, ∑ i, u i * Renewal.q (n + i.val) ≠ 0 := by
    intro m u ⟨i, hi⟩
    by_contra! h
    apply hi
    exact nonrecurrence (mul_pos Renewal.b_pos (Real.exp_pos Renewal.c)) Renewal.a_pos Renewal.c_pos u 0 (fun n _ => h n) i
  obtain ⟨L, hL, δ, hδ, h⟩ := fixedBlockGap F Renewal.q Renewal.b_pos hrec hnonrec
  refine ⟨L, hL, δ, hδ, ?_⟩
  intro x hx μ P hP
  apply h P (optimalLaw L x hx) μ.pmf (Renewal.prob x true) (Renewal.b_le_prob_true hx) (absCont_optimalLaw P x hx)
  · intro k hk
    exact prefix_mass_of_mixture P μ.pmf F (fun z u => controlValue_consistent Q proj z u) hP _ (by simpa using hk)
  · intro k hk
    exact optimalLaw_return hk x hx

end InfoTheory.Solutions.FSC.Gap
