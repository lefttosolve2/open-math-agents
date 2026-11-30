import OMAStatements.S_mo_209995

open MeasureTheory OMA.S_mo_209995
open scoped ENNReal BigOperators

private noncomputable def count {Ω ι : Type*} (s : Finset ι) (A : ι → Set Ω) (x : Ω) :
    ℝ≥0∞ :=
  ∑ i ∈ s, (A i).indicator (fun _ => 1) x

private lemma count_eq {Ω ι : Type*} (s : Finset ι) (A : ι → Set Ω) (x : Ω) :
    letI := Classical.propDecidable
    count s A x = ((s.filter fun i => x ∈ A i).card : ℝ≥0∞) := by
  classical
  simp only [count, Finset.card_filter, Set.indicator_apply, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

private lemma integral_count_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    (S : Set Ω) (hS : MeasurableSet S) (w : ℝ≥0∞)
    (h : ∀ x ∈ S, w ≤ count s A x) :
    w * μ S ≤ ∑ i ∈ s, μ (A i) := by
  rw [← lintegral_indicator_const hS]
  calc
    (∫⁻ x, S.indicator (fun _ => w) x ∂μ) ≤ ∫⁻ x, count s A x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simpa [hx] using h x hx
      · simp [hx]
    _ = _ := by
      unfold count
      rw [lintegral_finsetSum s (fun i _ => measurable_const.indicator (hA i))]
      simp [hA]

theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  let _ := Classical.propDecidable
  intro Ω _ μ _ n k A hA α hα hpair
  let S : Set Ω := {x | k ≤ (hits A x).card}
  have hcount (x : Ω) : count Finset.univ A x = ((hits A x).card : ℝ≥0∞) :=
    by simpa only [hits] using count_eq Finset.univ A x
  have hS : MeasurableSet S := by
    have hm : Measurable (count Finset.univ A) :=
      Finset.measurable_sum _ (fun i _ => measurable_const.indicator (hA i))
    have heq : S = {x | (k : ℝ≥0∞) ≤ count Finset.univ A x} := by
      ext x
      simp [S, hcount]
    rw [heq]
    exact measurableSet_le measurable_const hm
  constructor
  · calc
      (k : ℝ≥0∞) * μ S ≤ ∑ i : Fin n, μ (A i) := by
        apply integral_count_bound μ _ _ hA S hS
        intro x hx
        rw [hcount]
        exact_mod_cast (show k ≤ (hits A x).card from hx)
      _ ≤ (n : ℝ≥0∞) * α := by
        simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hα i)
  · intro _
    let s := (Finset.univ : Finset (Fin n)).offDiag
    let B (q : Fin n × Fin n) := A q.1 ∩ A q.2
    have hnat (a : ℕ) : a * a - a = a * (a - 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have hcard (x : Ω) :
        count s B x = (((hits A x).card * ((hits A x).card - 1) : ℕ) : ℝ≥0∞) := by
      have heq : s.filter (fun q => x ∈ B q) = (hits A x).offDiag := by
        ext q
        simp [s, B, hits, Finset.mem_offDiag]
        tauto
      calc
        count s B x = ((s.filter fun q => x ∈ B q).card : ℝ≥0∞) := count_eq s B x
        _ = _ := by rw [heq, Finset.offDiag_card, hnat]
    calc
      ((k * (k - 1) : ℕ) : ℝ≥0∞) * μ S ≤ ∑ q ∈ s, μ (B q) := by
        apply integral_count_bound μ s B (fun q => (hA q.1).inter (hA q.2)) S hS
        intro x hx
        rw [hcard]
        exact_mod_cast Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
      _ ≤ ∑ q ∈ s, α ^ 2 :=
        Finset.sum_le_sum fun q hq => hpair q.1 q.2 (Finset.mem_offDiag.mp hq).2.2
      _ = _ := by
        simp [s, Finset.offDiag_card, hnat, nsmul_eq_mul]
