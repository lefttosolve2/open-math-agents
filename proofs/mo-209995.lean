import OMAStatements.S_mo_209995
import Mathlib

open MeasureTheory OMA.S_mo_209995
open scoped ENNReal BigOperators

private lemma bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (t : Finset ι)
    (B : ι → Set Ω) (hB : ∀ i ∈ t, MeasurableSet (B i)) (a : ℝ≥0∞)
    (ha : ∀ i ∈ t, μ (B i) ≤ a) (S : Set Ω) (q : ℕ)
    (hq : ∀ x ∈ S, (q : ℝ≥0∞) ≤
      ∑ i ∈ t, (B i).indicator (fun _ => (1 : ℝ≥0∞)) x) :
    (q : ℝ≥0∞) * μ S ≤ (t.card : ℝ≥0∞) * a := by
  classical
  let f := fun i => (B i).indicator (fun _ => (1 : ℝ≥0∞))
  have hm : ∀ i ∈ t, Measurable (f i) := fun i hi => measurable_const.indicator (hB i hi)
  calc
    _ ≤ (q : ℝ≥0∞) * μ {x | (q : ℝ≥0∞) ≤ ∑ i ∈ t, f i x} := by
      exact mul_le_mul_right (measure_mono (fun x hx => hq x hx)) _
    _ ≤ ∫⁻ x, ∑ i ∈ t, f i x ∂μ := mul_meas_ge_le_lintegral (Finset.measurable_fun_sum t hm) _
    _ = ∑ i ∈ t, ∫⁻ x, f i x ∂μ := lintegral_finsetSum t hm
    _ ≤ ∑ _i ∈ t, a := Finset.sum_le_sum fun i hi => by
      simpa [f, lintegral_indicator (hB i hi)] using ha i hi
    _ = _ := by simp [nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  classical
  intro Ω m μ hp n k A hA α h1 h2 S
  constructor
  · simpa using (bound μ Finset.univ A (fun i _ => hA i) α (fun i _ => h1 i) S k (by
      intro x hx
      simp only [Set.indicator_apply, Finset.sum_boole]
      change k ≤ (hits A x).card at hx
      exact_mod_cast hx))
  · intro hk
    let t := (Finset.univ : Finset (Fin n)).offDiag
    let B := fun p : Fin n × Fin n => A p.1 ∩ A p.2
    have ht : t.card = n * (n - 1) := by simp [t, Finset.offDiag_card, Nat.mul_sub]
    rw [← ht]
    apply bound μ t B (fun p _ => (hA p.1).inter (hA p.2)) (α ^ 2)
      (fun p hp => h2 _ _ (Finset.mem_offDiag.mp hp).2.2) S (k * (k - 1))
    intro x hx
    have he : (t.filter fun p => x ∈ B p) = (hits A x).offDiag := by
      ext p
      simp [t, B, hits, Finset.mem_offDiag, and_left_comm, and_comm]
    simp only [Set.indicator_apply]
    rw [Finset.sum_boole (fun p => x ∈ B p) t, he, Finset.offDiag_card]
    change k ≤ (hits A x).card at hx
    have hh : k * (k - 1) ≤ (hits A x).card * (hits A x).card - (hits A x).card := by
      simpa only [Nat.mul_sub, Nat.mul_one] using Nat.mul_le_mul hx (Nat.sub_le_sub_right hx 1)
    exact_mod_cast hh
