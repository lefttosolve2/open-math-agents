import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1

-- Step TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H1.R1.H1: hypothesis H1 of reduction TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed.R1.H1.R1
-- Credit: @Greenwoodyy

/-! The symmetric Lovász Local Lemma (conditional form). With x = 1/(d+1) (x = 1/2 when d = 0),
strong induction on S shows P(no event of S) > 0 and P(A_i ∩ no event of S) ≤ x·P(no event of S):
split S into the events A_i depends on (at most d, each costing a factor 1 - x) and the rest
(controlled by the hypothesis), and use (1 + 1/d)^d ≤ e. Only subadditivity of μ is used,
so the events need not be measurable. -/

open MeasureTheory ENNReal

namespace WBLLL

variable {Ω : Type} {ι : Type} (A : ι → Set Ω)

/-- The event that none of the events indexed by `S` occurs. -/
def C (S : Finset ι) : Set Ω := ⋂ j ∈ S, (A j)ᶜ

lemma C_insert [DecidableEq ι] (S : Finset ι) (i : ι) : C A (insert i S) = C A S ∩ (A i)ᶜ := by
  ext ω
  simp only [C, Set.mem_iInter, Set.mem_inter_iff, Finset.mem_insert, Set.mem_compl_iff]
  constructor
  · intro h; exact ⟨fun j hj => h j (Or.inr hj), h i (Or.inl rfl)⟩
  · rintro ⟨h, hi⟩ j (rfl | hj)
    · exact hi
    · exact h j hj

lemma C_anti {S T : Finset ι} (h : S ⊆ T) : C A T ⊆ C A S := by
  intro ω hω
  simp only [C, Set.mem_iInter] at *
  exact fun j hj => hω j (h hj)

lemma C_empty : C A (∅ : Finset ι) = Set.univ := by
  ext ω; simp [C]

variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [DecidableEq ι]

lemma step (S : Finset ι) (i : ι) :
    μ.real (C A S) - μ.real (A i ∩ C A S) ≤ μ.real (C A (insert i S)) := by
  rw [C_insert]
  have hsub : C A S ⊆ (A i ∩ C A S) ∪ (C A S ∩ (A i)ᶜ) := by
    intro ω h
    by_cases hA : ω ∈ A i
    · exact Or.inl ⟨hA, h⟩
    · exact Or.inr ⟨h, hA⟩
  have h1 : μ.real (C A S) ≤ μ.real ((A i ∩ C A S) ∪ (C A S ∩ (A i)ᶜ)) :=
    measureReal_mono hsub
  have h2 := measureReal_union_le (μ := μ) (A i ∩ C A S) (C A S ∩ (A i)ᶜ)
  linarith

theorem claim (D : ι → ι → Prop) [DecidableRel D] (q x : ℝ) (d : ℕ)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hq : q * 1 ≤ x * (1 - x) ^ d)
    (hdeg : ∀ i (S : Finset ι), (S.filter (D i ·)).card ≤ d)
    (hcond : ∀ i (S : Finset ι), (∀ j ∈ S, ¬ D i j) →
      μ.real (A i ∩ C A S) ≤ q * μ.real (C A S)) :
    ∀ S : Finset ι, 0 < μ.real (C A S) ∧ ∀ i, μ.real (A i ∩ C A S) ≤ x * μ.real (C A S) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  have hpos : 0 < μ.real (C A S) := by
    rcases S.eq_empty_or_nonempty with hS | ⟨j, hj⟩
    · subst hS; rw [C_empty]; simp
    · have hT : S.erase j ⊂ S := Finset.erase_ssubset hj
      obtain ⟨hp, hb⟩ := ih _ hT
      have hst := step A μ (S.erase j) j
      rw [Finset.insert_erase hj] at hst
      have := hb j
      nlinarith
  refine ⟨hpos, fun i => ?_⟩
  set S1 := S.filter (D i ·)
  set S2 := S.filter (fun j => ¬ D i j)
  have hS2S : S2 ⊆ S := Finset.filter_subset _ _
  -- growing from S2 to S2 ∪ T for T ⊆ S1
  have grow : ∀ T ⊆ S1, (1 - x) ^ T.card * μ.real (C A S2) ≤ μ.real (C A (S2 ∪ T)) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hjT ihT =>
      have hTS1 : T ⊆ S1 := fun y hy => hT (Finset.mem_insert_of_mem hy)
      have hjS1 : j ∈ S1 := hT (Finset.mem_insert_self _ _)
      have hjS : j ∈ S := (Finset.mem_filter.mp hjS1).1
      have hjD : D i j := (Finset.mem_filter.mp hjS1).2
      have hj2 : j ∉ S2 ∪ T := by
        rw [Finset.mem_union, not_or]
        exact ⟨fun h => (Finset.mem_filter.mp h).2 hjD, hjT⟩
      have hsub : S2 ∪ T ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, hjS, hj2⟩
        · exact Finset.union_subset hS2S (hTS1.trans (Finset.filter_subset _ _))
      obtain ⟨hp, hb⟩ := ih _ hsub
      have hst := step A μ (S2 ∪ T) j
      have heq : S2 ∪ insert j T = insert j (S2 ∪ T) := by
        rw [Finset.union_insert]
      rw [heq, Finset.card_insert_of_notMem hjT, pow_succ]
      have h1 := ihT hTS1
      have h2 := hb j
      have hx' : 0 ≤ 1 - x := by linarith
      have h3 : (1 - x) * ((1 - x) ^ T.card * μ.real (C A S2)) ≤ (1 - x) * μ.real (C A (S2 ∪ T)) :=
        mul_le_mul_of_nonneg_left h1 hx'
      nlinarith
  have hU : S2 ∪ S1 = S := by
    ext y; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]; tauto
  have hg := grow S1 le_rfl
  rw [hU] at hg
  have hcard : S1.card ≤ d := hdeg i S
  have hx' : 0 ≤ 1 - x := by linarith
  have hpow : (1 - x) ^ d ≤ (1 - x) ^ S1.card :=
    pow_le_pow_of_le_one hx' (by linarith) hcard
  have hC2 : 0 ≤ μ.real (C A S2) := measureReal_nonneg
  have h1 : μ.real (A i ∩ C A S) ≤ μ.real (A i ∩ C A S2) :=
    measureReal_mono (Set.inter_subset_inter_right _ (C_anti A hS2S))
  have h2 : μ.real (A i ∩ C A S2) ≤ q * μ.real (C A S2) :=
    hcond i S2 (fun j hj => (Finset.mem_filter.mp hj).2)
  have h3 : q * μ.real (C A S2) ≤ x * ((1 - x) ^ d * μ.real (C A S2)) := by
    have := mul_le_mul_of_nonneg_right hq hC2
    nlinarith
  have h4 : (1 - x) ^ d * μ.real (C A S2) ≤ μ.real (C A S) :=
    le_trans (mul_le_mul_of_nonneg_right hpow hC2) hg
  have h5 : x * ((1 - x) ^ d * μ.real (C A S2)) ≤ x * μ.real (C A S) :=
    mul_le_mul_of_nonneg_left h4 hx0
  linarith

/-- `1 / (e (d+1)) ≤ x (1-x)^d` for `x = 1/(d+1)`, `d ≥ 1`. -/
lemma key_ineq (d : ℕ) (hd : 1 ≤ d) :
    1 ≤ Real.exp 1 * ((d : ℝ) + 1) * ((1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hy : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 / (d : ℝ))
    have h' : (1 + 1 / (d : ℝ)) ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) d
    rw [← Real.exp_nat_mul] at h'
    have : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp
    rw [this] at h'
    exact h'
  have hprod : (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 + 1 / (d : ℝ)) ^ d = 1 := by
    rw [← mul_pow]
    have : (1 - 1 / ((d : ℝ) + 1)) * (1 + 1 / (d : ℝ)) = 1 := by
      field_simp
      ring
    rw [this, one_pow]
  have hz : 0 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d := by
    apply pow_nonneg
    have : 1 / ((d : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hd1 : ((d : ℝ) + 1) * (1 / ((d : ℝ) + 1)) = 1 := by field_simp
  calc (1 : ℝ) = (1 - 1 / ((d : ℝ) + 1)) ^ d * (1 + 1 / (d : ℝ)) ^ d := hprod.symm
    _ ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d * Real.exp 1 := mul_le_mul_of_nonneg_left hy hz
    _ = Real.exp 1 * ((d : ℝ) + 1) * ((1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d) := by
      rw [show Real.exp 1 * ((d : ℝ) + 1) * ((1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d)
        = Real.exp 1 * (((d : ℝ) + 1) * (1 / ((d : ℝ) + 1))) * (1 - 1 / ((d : ℝ) + 1)) ^ d by ring,
        hd1]
      ring

theorem lll :
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ),
    ∀ (ι : Type) [Fintype ι] (A : ι → Set Ω) (D : ι → ι → Prop) (p : ℝ≥0∞) (d : ℕ),
      (∀ i, μ (A i) ≤ p) →
      (∀ i, {j : ι | D i j}.ncard ≤ d) →
      (∀ i (S : Finset ι), (∀ j ∈ S, ¬ D i j) →
          μ (A i ∩ ⋂ j ∈ S, (A j)ᶜ) ≤ p * μ (⋂ j ∈ S, (A j)ᶜ)) →
      (ENNReal.ofReal (Real.exp 1)) * ((d + 1 : ℕ) : ℝ≥0∞) * p ≤ 1 →
      0 < μ (⋂ i, (A i)ᶜ) := by
  intro Ω _ μ _ ι _ A D p d _ hD hcond he
  classical
  have hpinf : p ≠ ∞ := by
    intro hp
    rw [hp] at he
    have h1 : ENNReal.ofReal (Real.exp 1) * ((d + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
      apply mul_ne_zero
      · simp [Real.exp_pos]
      · simp
    rw [ENNReal.mul_top h1] at he
    simp at he
  set q := p.toReal with hqdef
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have heR : Real.exp 1 * ((d : ℝ) + 1) * q ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top he
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos 1).le,
      ENNReal.toReal_natCast] at h
    simpa [hqdef] using h
  have hcondR : ∀ i (S : Finset ι), (∀ j ∈ S, ¬ D i j) →
      μ.real (A i ∩ C A S) ≤ q * μ.real (C A S) := by
    intro i S hS
    have h := hcond i S hS
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top hpinf (measure_ne_top μ _)) h
    rw [ENNReal.toReal_mul] at h'
    exact h'
  have hdeg : ∀ i (S : Finset ι), (S.filter (D i ·)).card ≤ d := by
    intro i S
    have hsub : ((S.filter (D i ·) : Finset ι) : Set ι) ⊆ {j : ι | D i j} := by
      intro j hj
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at this
    exact this.trans (hD i)
  have hpos : 0 < μ.real (C A (Finset.univ : Finset ι)) := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd1
    · -- no dependencies: take x = 1/2
      subst hd0
      have hq : q * 1 ≤ (1 / 2 : ℝ) * (1 - 1 / 2) ^ 0 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        simp only [CharP.cast_eq_zero, zero_add, mul_one] at heR
        simp only [pow_zero, mul_one]
        nlinarith
      exact (claim A μ D q (1 / 2) 0 (by norm_num) (by norm_num) hq hdeg hcondR _).1
    · have hq : q * 1 ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
        have hk := key_ineq d hd1
        have hz : 0 ≤ (1 / ((d : ℝ) + 1)) * (1 - 1 / ((d : ℝ) + 1)) ^ d := by
          apply mul_nonneg (by positivity)
          apply pow_nonneg
          have : 1 / ((d : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        have hE : 0 < Real.exp 1 * ((d : ℝ) + 1) := by positivity
        nlinarith
      have hx1 : 1 / ((d : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        linarith
      exact (claim A μ D q (1 / ((d : ℝ) + 1)) d (by positivity) hx1 hq hdeg hcondR _).1
  have hset : C A (Finset.univ : Finset ι) = ⋂ i, (A i)ᶜ := by
    ext ω; simp [C]
  rw [hset] at hpos
  exact (ENNReal.toReal_pos_iff.mp hpos).1

end WBLLL

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R1_H1_R1.H1 :=
  WBLLL.lll
