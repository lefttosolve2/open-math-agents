import OMAStatements.S_arxiv_1902_07301
import Mathlib

-- Credit: @Oceanswave

open scoped BigOperators Function
open OMA.S_arxiv_1902_07301 (row enter leave downDegree ToggleCDE)

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ hCDE I k hk hper
  rcases k with _ | m
  · omega
  have hiff : ∀ (J : LowerSet P) (p : P), Maximal (· ∈ row J) p ↔ Minimal (· ∉ J) p := by
    intro J p
    constructor
    · intro hp
      obtain ⟨a, ha, hpa⟩ := mem_lowerClosure.mp hp.1
      have hap : a ≤ p := hp.2 (mem_lowerClosure.mpr ⟨a, ha, le_rfl⟩) hpa
      rwa [le_antisymm hpa hap]
    · intro hp
      refine ⟨mem_lowerClosure.mpr ⟨p, hp, le_rfl⟩, fun q hq hpq => ?_⟩
      obtain ⟨a, ha, hqa⟩ := mem_lowerClosure.mp hq
      exact hqa.trans (ha.2 hp.1 (hpq.trans hqa))
  have hstep : ∀ (J : LowerSet P) (p : P), leave p (row J) = enter p J := by
    intro J p
    unfold leave enter
    by_cases h : Minimal (· ∉ J) p
    · rw [if_pos ((hiff J p).mpr h), if_pos h]
    · rw [if_neg (fun hm => h ((hiff J p).mp hm)), if_neg h]
  let ind : LowerSet P → LowerSet P → ℝ := fun A B =>
    open Classical in if A = B then 1 else 0
  have hind_self : ∀ A, ind A A = 1 := fun A => if_pos rfl
  have hind_ne : ∀ A B, A ≠ B → ind A B = 0 := fun A B h => if_neg h
  have hind_nonneg : ∀ A B, 0 ≤ ind A B := fun A B => by
    dsimp only [ind]
    split_ifs <;> norm_num
  let w : LowerSet P → ℝ := fun J => ∑ i ∈ Finset.range (m + 1), ind ((row^[i]) I) J
  have hw_nonneg : ∀ J, 0 ≤ w J := fun J =>
    Finset.sum_nonneg fun i _ => hind_nonneg _ _
  have hsum : ∀ f : LowerSet P → ℝ,
      (∑ J : LowerSet P, w J * f J) = ∑ i ∈ Finset.range (m + 1), f ((row^[i]) I) := by
    intro f
    calc (∑ J : LowerSet P, w J * f J)
      _ = ∑ J : LowerSet P, ∑ i ∈ Finset.range (m + 1), ind ((row^[i]) I) J * f J := by
          refine Finset.sum_congr rfl fun J _ => ?_
          exact Finset.sum_mul (Finset.range (m + 1)) (fun i => ind ((row^[i]) I) J) (f J)
      _ = ∑ i ∈ Finset.range (m + 1), ∑ J : LowerSet P, ind ((row^[i]) I) J * f J :=
          Finset.sum_comm
      _ = ∑ i ∈ Finset.range (m + 1), f ((row^[i]) I) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_eq_single ((row^[i]) I)]
          · rw [hind_self, one_mul]
          · intro J hJ
            rw [hind_ne _ _ (Ne.symm hJ), zero_mul]
  have hw_bal : ∀ p, (∑ J, w J * enter p J) = ∑ J, w J * leave p J := by
    intro p
    rw [hsum (enter p), hsum (leave p)]
    have hconv : (∑ i ∈ Finset.range (m + 1), enter p ((row^[i]) I)) =
        ∑ i ∈ Finset.range (m + 1), leave p ((row^[i + 1]) I) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.iterate_succ_apply', hstep]
    rw [hconv, Finset.sum_range_succ (fun i => leave p ((row^[i + 1]) I)) m,
      Finset.sum_range_succ' (fun i => leave p ((row^[i]) I)) m,
      Function.iterate_zero_apply, hper]
  have h := hCDE w hw_nonneg hw_bal
  have htot : (∑ J : LowerSet P, w J) = ((m + 1 : ℕ) : ℝ) := by
    have h1 := hsum (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    exact h1
  rw [hsum downDegree, htot, mul_comm] at h
  exact h
