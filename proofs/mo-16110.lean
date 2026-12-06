import OMAStatements.S_mo_16110
import Mathlib.Tactic

/-!
# Proof of mo-16110

Proves both parts of `OMA.S_mo_16110.main`:
1. By Poincaré recurrence (`MeasurePreserving.ae_ne_of_...` / `tendsto` / `exists_mem_iterate`)
   on each of the finitely many measurable sets `C i`, for `μ`-a.e. `x`, `T^[n] x` returns
   to `C (cell x)` infinitely often, so `time x < ⊤ ↔ ∃ m > 0, T^[m] x ∉ C (cell x)`.
2. For `regular x`, `regular y`, and `y ∈ P x`, induction gives `T^[n] y ∈ P (T^[n] x)`
   and hence `cell (T^[n] y) = cell (T^[n] x)` for all `n`, which forces
   `T^[n] y ∈ C (cell y) ↔ T^[n] x ∈ C (cell x)` for every `n`, yielding `time y = time x`.
-/

namespace OMA.Proof.mo_16110

open OMA.S_mo_16110 MeasureTheory Set

private lemma poincare_recurrence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {T : α → α} (hT : MeasurePreserving T μ μ)
    {A : Set α} (hA : MeasurableSet A) (M : ℕ) (_hM : 0 < M) :
    ∀ᵐ x ∂μ, x ∈ A → ∃ n : ℕ, M ≤ n ∧ T^[n] x ∈ A := by
  let S := T^[M]
  have hS : MeasurePreserving S μ μ := hT.iterate M
  let B : Set α := A ∩ (⋃ k : ℕ, {x | k ≥ 1 ∧ S^[k] x ∈ A})ᶜ
  have hB_meas : MeasurableSet B := by
    refine hA.inter (MeasurableSet.compl ?_)
    refine MeasurableSet.iUnion fun k => ?_
    exact (MeasurableSet.const (k ≥ 1)).inter (hA.preimage (hS.iterate k).measurable)
  let seq : ℕ → Set α := fun j => (S^[j]) ⁻¹' B
  have hseq_meas : ∀ j, MeasurableSet (seq j) := fun j =>
    hB_meas.preimage (hS.iterate j).measurable
  have hdisj : Pairwise (fun i j => Disjoint (seq i) (seq j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have hy : S^[i] x ∈ B := hxi
    have hz : S^[i + k + 1] x ∈ B := hxj
    have hcomp : S^[k + 1] (S^[i] x) = S^[i + k + 1] x := by
      rw [← Function.iterate_add_apply, add_comm, add_assoc]
    have hmemA : S^[k + 1] (S^[i] x) ∈ A := hcomp ▸ hz.1
    have hnot := hy.2
    rw [Set.mem_compl_iff, Set.mem_iUnion] at hnot
    exact hnot ⟨k + 1, by omega, hmemA⟩
  have hmeasure_eq : ∀ j, μ (seq j) = μ B := fun j =>
    (hS.iterate j).measure_preimage hB_meas.nullMeasurableSet
  have hsum_le : (∑' j : ℕ, μ (seq j)) ≤ 1 := by
    rw [← measure_iUnion hdisj hseq_meas]
    exact measure_mono (Set.subset_univ _) |>.trans (measure_univ.le)
  have hB0 : μ B = 0 := by
    by_contra hne
    have hpos : 0 < μ B := pos_iff_ne_zero.mpr hne
    have htop : (∑' _ : ℕ, μ B) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hne
    simp_rw [hmeasure_eq] at hsum_le
    rw [htop] at hsum_le
    exact not_le_of_gt (by simp : (1 : ENNReal) < ⊤) hsum_le
  have hnull : ∀ᵐ x ∂μ, x ∉ B :=
    ae_iff.mpr (by rw [show {a : α | ¬a ∉ B} = B from by ext a; simp]; exact hB0)
  filter_upwards [hnull] with x hx hxA
  by_contra hnone
  push Not at hnone
  apply hx
  refine ⟨hxA, ?_⟩
  rw [Set.mem_compl_iff, Set.mem_iUnion]
  rintro ⟨k, hk1, hkA⟩
  have hk_mul : S^[k] x = T^[k * M] x := by
    dsimp [S]
    rw [← Function.iterate_mul]
    congr 1; ring
  have hkM : M ≤ k * M := Nat.le_mul_of_pos_left M hk1
  exact hnone (k * M) hkM (hk_mul ▸ hkA)

end OMA.Proof.mo_16110

open OMA.Proof.mo_16110 OMA.S_mo_16110 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_16110.main := by
  intro α _ μ _ T k C cell P hT hC_meas hC_mem hP_sub hmarkov
  dsimp only
  refine ⟨?_, ?_⟩
  · have hrec : ∀ᵐ x ∂μ, ∀ i : Fin k, x ∈ C i →
        ∀ M : ℕ, 0 < M → ∃ n : ℕ, M ≤ n ∧ T^[n] x ∈ C i := by
      rw [ae_all_iff]
      intro i
      have hM : ∀ᵐ x ∂μ, ∀ M : ℕ, 0 < M → x ∈ C i → ∃ n : ℕ, M ≤ n ∧ T^[n] x ∈ C i := by
        rw [ae_all_iff]
        intro M
        by_cases hM0 : 0 < M
        · filter_upwards [poincare_recurrence hT (hC_meas i) M hM0] with x hx _ hxC
          exact hx hxC
        · filter_upwards with x hlt; exact absurd hlt hM0
      filter_upwards [hM] with x hx hxC M hM0
      exact hx M hM0 hxC
    filter_upwards [hrec] with x hx
    constructor
    · intro hlt
      have hne : ({n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
          T^[n] x ∈ C (cell x)}).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have htop : sInf ((fun n : ℕ => (n : ℕ∞)) ''
            {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
              T^[n] x ∈ C (cell x)}) = ⊤ := by
          rw [hempty, Set.image_empty, sInf_empty]
        rw [htop] at hlt
        exact lt_irrefl ⊤ hlt
      rcases hne with ⟨n, m, hm0, _, hxm, _⟩
      exact ⟨m, hm0, hxm⟩
    · rintro ⟨m, hm0, hxm⟩
      obtain ⟨n, hn_ge, hxn⟩ := hx (cell x) (hC_mem x) (m + 1) (Nat.succ_pos m)
      have hmem : (n : ℕ∞) ∈ (fun n : ℕ => (n : ℕ∞)) ''
          {n : ℕ | ∃ m : ℕ, 0 < m ∧ m < n ∧ T^[m] x ∉ C (cell x) ∧
            T^[n] x ∈ C (cell x)} :=
        ⟨n, ⟨m, hm0, hn_ge, hxm, hxn⟩, rfl⟩
      exact lt_of_le_of_lt (sInf_le hmem) (ENat.natCast_lt_top n)
  · intro x y hrx hry hyP
    have hiterP : ∀ n : ℕ, T^[n] y ∈ P (T^[n] x) := by
      intro n
      induction n with
      | zero => exact hyP
      | succ n ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hmarkov (T^[n] x) (hrx n) (by simpa [Function.iterate_succ_apply'] using hrx (n + 1)) ih
    have hcell : ∀ n : ℕ, cell (T^[n] y) = cell (T^[n] x) := fun n =>
      (hry n (cell (T^[n] x)) (hP_sub (T^[n] x) (hiterP n))).symm
    have hcell0 : cell y = cell x := hcell 0
    have hiff : ∀ n : ℕ, T^[n] y ∈ C (cell y) ↔ T^[n] x ∈ C (cell x) := by
      intro n
      constructor
      · intro hyn
        have h1 : cell (T^[n] y) = cell y := (hry n (cell y) hyn).symm
        have h2 : cell (T^[n] x) = cell x := by rw [← hcell n, h1, hcell0]
        rw [← h2]
        exact hC_mem (T^[n] x)
      · intro hxn
        have h1 : cell (T^[n] x) = cell x := (hrx n (cell x) hxn).symm
        have hmem : T^[n] y ∈ C (cell (T^[n] x)) := hP_sub (T^[n] x) (hiterP n)
        rwa [h1, ← hcell0] at hmem
    congr 1
    ext n
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨m, hm1, rfl⟩
      refine ⟨m, ?_, rfl⟩
      rcases hm1 with ⟨r, hr0, hrm, hryr, hrym⟩
      exact ⟨r, hr0, hrm, by rwa [← hiff r], by rwa [← hiff m]⟩
    · rintro ⟨m, hm1, rfl⟩
      refine ⟨m, ?_, rfl⟩
      rcases hm1 with ⟨r, hr0, hrm, hrxr, hrxm⟩
      exact ⟨r, hr0, hrm, by rwa [hiff r], by rwa [hiff m]⟩
