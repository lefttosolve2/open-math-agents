import OMAStatements.S_mo_353437
import Mathlib.Tactic

open OMA.S_mo_353437
namespace AdversarialTransport

variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

private lemma entry (σ : Perm n) (i j : Fin n) :
    σ.permMatrix ℝ i j = if σ i = j then 1 else 0 := by
  simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

private lemma expand {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    ∃ w : Perm n → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      ∀ i j, (∑ σ, w σ * σ.permMatrix ℝ i j) = M i j := by
  obtain ⟨w, hw, hs, hm⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
  refine ⟨w, hw, hs, fun i j => ?_⟩
  simpa [Matrix.sum_apply, Matrix.smul_apply] using congrArg (fun A : Matrix _ _ ℝ => A i j) hm

private lemma assignment {M : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ doublyStochastic ℝ (Fin n))
    (D : Fin n → Fin n → ℝ) :
    ∃ τ : Perm n, (∑ i, D i (τ i)) ≤ ∑ i, ∑ k, M i k * D i k := by
  classical
  obtain ⟨w, hw, hs, hm⟩ := expand hM
  obtain ⟨τ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun τ : Perm n => ∑ i, D i (τ i)) Finset.univ_nonempty
  refine ⟨τ, ?_⟩
  calc
    _ = ∑ s, w s * (∑ i, D i (τ i)) := by rw [← Finset.sum_mul, hs, one_mul]
    _ ≤ ∑ s, w s * (∑ i, D i (s i)) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hmin s (Finset.mem_univ s)) (hw s)
    _ = ∑ i, ∑ k, M i k * D i k := by
      simp_rw [← hm, Finset.sum_mul]
      conv_rhs => enter [2, i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [entry, mul_ite, ite_mul]

private lemma fromPure {σ : Perm n} {T : Plan n} (h : Feasible (σ.permMatrix ℝ) T)
    (C : Plan n) : ∃ τ : Perm n, (∑ i, C i (σ i) (τ i)) ≤ cost C T := by
  classical
  obtain ⟨hn, hr, hc⟩ := h
  have off (i j k : Fin n) (hj : j ≠ σ i) : T i j k = 0 := by
    have hl : T i j k ≤ ∑ l, T i j l :=
      Finset.single_le_sum (fun l _ => hn i j l) (Finset.mem_univ k)
    rw [hr, entry, if_neg (Ne.symm hj)] at hl
    exact le_antisymm hl (hn i j k)
  let M : Matrix (Fin n) (Fin n) ℝ := fun i k => T i (σ i) k
  have hM : M ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i k => hn _ _ _, fun i => ?_, fun k => ?_⟩
    · simpa [M, entry] using hr i (σ i)
    · rw [← hc k]
      apply Finset.sum_congr rfl
      intro i _
      exact (Finset.sum_eq_single (σ i) (fun j _ hj => off i j k hj) (by simp)).symm
  obtain ⟨τ, hτ⟩ := assignment hM (fun i k => C i (σ i) k)
  refine ⟨τ, hτ.trans_eq ?_⟩
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  apply Eq.symm
  apply Finset.sum_eq_single (σ i)
  · intro j _ hj
    simp [off i j _ hj]
  · simp

private def purePlan (σ τ : Perm n) : Plan n :=
  fun i j k => (σ.permMatrix ℝ i j) * (τ.permMatrix ℝ i k)

private lemma pureFeasible (σ τ : Perm n) : Feasible (σ.permMatrix ℝ) (purePlan σ τ) := by
  constructor
  · intro i j k
    exact mul_nonneg (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
      (nonneg_of_mem_doublyStochastic permMatrix_mem_doublyStochastic)
  constructor
  · intro i j
    simp only [purePlan, ← Finset.mul_sum, sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic, mul_one]
  · intro k
    simp only [purePlan, ← Finset.sum_mul, sum_row_of_mem_doublyStochastic permMatrix_mem_doublyStochastic, one_mul]
    exact sum_col_of_mem_doublyStochastic permMatrix_mem_doublyStochastic _

private lemma pureCost (C : Plan n) (σ τ : Perm n) :
    cost C (purePlan σ τ) = ∑ i, C i (σ i) (τ i) := by
  classical
  simp [cost, purePlan, entry, ite_mul, mul_ite, Finset.sum_ite_irrel]

private lemma mixCost (C : Plan n) (T : Perm n → Plan n) (w : Perm n → ℝ) :
    cost C (fun i j k => ∑ s, w s * T s i j k) = ∑ s, w s * cost C (T s) := by
  unfold cost
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end AdversarialTransport
open AdversarialTransport

theorem OMA.solution : type_of% @OMA.S_mo_353437.main := by
  classical
  intro n _ C b
  constructor
  · intro h σ
    obtain ⟨T, hf, hb⟩ := h _ (permMatrix_mem_doublyStochastic (σ := σ))
    obtain ⟨τ, ht⟩ := fromPure hf C
    exact ⟨τ, ht.trans hb⟩
  · intro h M hM
    choose τ ht using h
    obtain ⟨w, hw, hs, hm⟩ := expand hM
    let T (s : Perm n) := purePlan s (τ s)
    have hf (s : Perm n) := pureFeasible s (τ s)
    refine ⟨fun i j k => ∑ s, w s * T s i j k, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun i j k => Finset.sum_nonneg fun s _ => mul_nonneg (hw s) ((hf s).1 i j k)
    · intro i j
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, T, (hf _).2.1] using hm i j
    · intro k
      conv_lhs => enter [2, i]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, T, (hf _).2.2, mul_one] using hs
    · rw [mixCost]
      calc
        _ ≤ ∑ s, w s * b := Finset.sum_le_sum fun s _ =>
          mul_le_mul_of_nonneg_left (by simpa [T, pureCost] using ht s) (hw s)
        _ = b := by rw [← Finset.sum_mul, hs, one_mul]
