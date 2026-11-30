import OMAStatements.S_mo_478074
import Mathlib

/-! Chu Thắng's adaptive walk (MO 478074). On a path with no further successes,
the parameter only increases, so that the conditional probability of each next
failure stays bounded below one. Each eventually zero path is therefore null. -/
open OMA.S_mo_478074 MeasureTheory Filter
open scoped Topology
namespace MO478074
private theorem null_path (σ : ℝ → ℝ) (hm : Monotone σ) (hp : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (law : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (x : Path) (N : ℕ) (hN : ∀ i ≥ N, x i = false) : μ {x} = 0 := by
  let r := 1 - σ (theta σ x N)
  have hr : 0 ≤ r := by dsimp [r]; linarith [(hp (theta σ x N)).2]
  have hr' : r < 1 := by dsimp [r]; linarith [(hp (theta σ x N)).1]
  have inc (k : ℕ) : theta σ x N ≤ theta σ x (N+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, theta, hN _ (Nat.le_add_right N k)]
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      linarith [(hp (theta σ x (N+k))).1]
  have bound (k : ℕ) : μ.real (cylinder x (N+k)) ≤ r ^ k := by
    induction k with
    | zero => simpa using (measureReal_le_one (μ := μ) (s := cylinder x N))
    | succ k ih =>
      rw [Nat.add_succ, law, hN _ (Nat.le_add_right N k), pow_succ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      calc
        _ ≤ μ.real (cylinder x (N+k)) * r := by
          apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
          exact sub_le_sub_left (hm (inc k)) 1
        _ ≤ _ := mul_le_mul_of_nonneg_right ih hr
  have b (k : ℕ) : μ.real {x} ≤ r^k :=
    (measureReal_mono (show ({x} : Set Path) ⊆ cylinder x (N+k) by
      rintro _ rfl; intro _ _; rfl)).trans (bound k)
  apply (measureReal_eq_zero_iff).1
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr') b) measureReal_nonneg

private theorem total_mono (x : Path) : Monotone (total x) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold total
  rw [Finset.sum_range_succ]
  exact Nat.le_add_right _ _
end MO478074

open MO478074 in
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  classical
  intro σ hm hp μ hμ law
  let path (s : Finset ℕ) : Path := fun n => decide (n ∈ s)
  have hnull (s : Finset ℕ) : μ {path s} = 0 := by
    apply null_path σ hm hp μ law _ (s.sup id + 1)
    intro i hi
    have hn : i ∉ s := by
      intro h
      have h' : i ≤ s.sup id := Finset.le_sup (f := id) h
      omega
    simp [path, hn]
  have good : ∀ᵐ x ∂μ, ∀ s : Finset ℕ, x ≠ path s := by
    apply ae_all_iff.2
    intro s
    apply ae_iff.2
    simpa using hnull s
  filter_upwards [good] with x hx
  have later (N : ℕ) : ∃ i ≥ N, x i = true := by
    by_contra! h
    apply hx ((Finset.range N).filter (fun i => x i = true))
    funext i
    by_cases hi : i < N
    · cases e : x i <;> simp [path, hi, e]
    · have he := h i (Nat.le_of_not_gt hi)
      cases e : x i <;> simp_all [path]
  apply tendsto_atTop.2
  intro b
  have grow (a : ℕ) : ∃ n, a ≤ total x n := by
    induction a with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ a ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, he⟩ := later n
      have h := (total_mono x) hi
      refine ⟨i+1, ?_⟩
      have hs : total x (i+1) = total x i + 1 := by
        unfold total
        rw [Finset.sum_range_succ, he]
        rfl
      rw [hs]
      exact Nat.succ_le_succ (hn.trans h)
  obtain ⟨n, hn⟩ := grow b
  exact eventually_atTop.2 ⟨n, fun m hm' => hn.trans (total_mono x hm')⟩
