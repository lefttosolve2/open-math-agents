import OMAStatements.S_arxiv_2004_01679
import Mathlib

open OMA.S_arxiv_2004_01679

namespace OMA.P_arxiv_2004_01679

open Finset

/-- Discrete Abel summation inequality: if `b` is monotone and bounded below by `c`, and all
tail sums of `a` are nonnegative, then `c * ∑ a ≤ ∑ a * b`. -/
theorem abel : ∀ (K : ℕ) (a b : Fin K → ℝ) (c : ℝ), Monotone b → (∀ k, c ≤ b k) →
    (∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Ici k, a ℓ) → c * ∑ ℓ, a ℓ ≤ ∑ ℓ, a ℓ * b ℓ := by
  intro K
  induction K with
  | zero => intro a b c _ _ _; simp
  | succ K ih =>
    intro a b c hb hc ht
    have htail : ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Ici k, a (Fin.succ ℓ) := by
      intro k
      have := ht k.succ
      rw [← Fin.map_succEmb_Ici, Finset.sum_map] at this
      simpa using this
    have h1 := ih (fun i => a i.succ) (fun i => b i.succ) (b 0)
      (fun i j hij => hb (Fin.succ_le_succ_iff.mpr hij))
      (fun i => hb (Fin.zero_le _)) htail
    have hT : 0 ≤ ∑ ℓ, a ℓ := by
      have := ht 0
      simpa using this
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ] at hT
    have h2 : c * (a 0 + ∑ i : Fin K, a i.succ) ≤ b 0 * (a 0 + ∑ i : Fin K, a i.succ) :=
      mul_le_mul_of_nonneg_right (hc 0) hT
    nlinarith [h1, h2]

theorem part1 (K D : ℕ) :
    UbarDual K D = {x | ∀ k : Fin K, 0 ≤ ∑ ℓ ∈ Ici k, x ℓ} := by
  ext x
  simp only [UbarDual, Set.mem_ofPred_eq]
  constructor
  · intro hx k d
    let v : Fin K → Fin D → ℝ := fun ℓ d' => if k ≤ ℓ ∧ d' = d then 1 else 0
    have hv : v ∈ Ubar K D := by
      refine ⟨fun ℓ d' => ?_, fun ℓ₁ ℓ₂ h d' => ?_⟩
      · simp only [v, Pi.zero_apply]; split_ifs <;> norm_num
      · simp only [v]
        split_ifs with h1 h2 <;> try norm_num
        exact h2 ⟨le_trans h1.1 h, h1.2⟩
    have := hx v hv
    simp only [dot, v, mul_ite, mul_one, mul_zero, ite_and] at this
    have e : ∀ ℓ, (∑ d' : Fin D, if k ≤ ℓ then (if d' = d then x ℓ d' else 0) else 0) =
        if k ≤ ℓ then x ℓ d else 0 := by
      intro ℓ; split_ifs <;> simp
    simp only [e] at this
    rw [← Finset.sum_filter, Finset.filter_le_eq_Ici] at this
    rw [Pi.zero_apply, Finset.sum_apply]
    exact this
  · intro hx v hv
    unfold dot
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg (fun d _ => ?_)
    have := abel K (fun k => x k d) (fun k => v k d) 0 (fun i j hij => hv.2 hij d)
      (fun k => hv.1 k d) (fun k => by
        have := hx k d
        simpa [Finset.sum_apply] using this)
    simpa using this

theorem part2 (K D : ℕ) :
    Ubar K D = {v | ∀ x ∈ UbarDual K D, 0 ≤ dot x v} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hv x hx
    exact hx v hv
  · intro hv
    rw [part1] at hv
    simp only [Set.mem_ofPred_eq] at hv
    refine ⟨fun k d => ?_, fun k l hkl d => ?_⟩
    · let x : Fin K → Fin D → ℝ := fun ℓ d' => if ℓ = k ∧ d' = d then 1 else 0
      have hx : ∀ j : Fin K, 0 ≤ ∑ ℓ ∈ Ici j, x ℓ := by
        intro j d'
        rw [Pi.zero_apply, Finset.sum_apply]
        refine Finset.sum_nonneg (fun ℓ _ => ?_)
        simp only [x]; split_ifs <;> norm_num
      have := hv x hx
      simpa [dot, x, ite_and] using this
    · let x : Fin K → Fin D → ℝ := fun ℓ d' =>
        (if ℓ = l ∧ d' = d then 1 else 0) - (if ℓ = k ∧ d' = d then 1 else 0)
      have hx : ∀ j : Fin K, 0 ≤ ∑ ℓ ∈ Ici j, x ℓ := by
        intro j d'
        rw [Pi.zero_apply, Finset.sum_apply]
        simp only [x, Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_Ici]
        by_cases hd : d' = d
        · simp only [hd, if_true]
          split_ifs with h1 h2 <;> norm_num
          exact h1 (le_trans ‹j ≤ k› hkl)
        · simp [hd]
      have := hv x hx
      simp only [dot, x, sub_mul, ite_and, Finset.sum_sub_distrib] at this
      simp at this
      simpa using this

end OMA.P_arxiv_2004_01679

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01679.main := by
  intro K D
  exact ⟨OMA.P_arxiv_2004_01679.part1 K D, OMA.P_arxiv_2004_01679.part2 K D⟩
