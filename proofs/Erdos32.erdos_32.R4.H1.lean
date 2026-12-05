import OMAReductions.R_Erdos32_erdos_32_R4
import Mathlib

/-!
# Proof of Erdos32.erdos_32.R4.H1

Proves the shifted-repair and parity-doubling counting bound:
for any `A₀, E : Set ℕ` with `|A₀ ∩ [1, N]| = o((log N)^2)` and `|E ∩ [1, N]| = o((log N)^2)`,
the repaired set `A₁ = A₀ ∪ {k | k + 2 ∈ E}` and its parity lift `A₁ ∪ Nat.succ '' A₁`
satisfy `|(A₁ ∪ Nat.succ '' A₁) ∩ [1, N]| ≤ 1 + 2 * |A₀ ∩ [1, N]| + 2 * |E ∩ [1, N + 2]|`,
which is `o((log N)^2)` since `(log (N + 2))^2 ≤ 4 * (log N)^2` for `N ≥ 2`.
-/

open Filter Asymptotics
open scoped Classical

namespace OMA.P_Erdos32_erdos_32_R4_H1

private lemma card_succ_le (S : Set ℕ) (N : ℕ) :
    ((Finset.Icc 1 N).filter (· ∈ Nat.succ '' S)).card ≤
      1 + ((Finset.Icc 1 N).filter (· ∈ S)).card := by
  let F := (Finset.Icc 1 N).filter (· ∈ Nat.succ '' S)
  have hsub : F.image (fun x => x - 1) ⊆ insert 0 ((Finset.Icc 1 N).filter (· ∈ S)) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxI, a, haS, hax⟩ := Finset.mem_filter.mp hx
    have hxa : x - 1 = a := by omega
    rw [hxa]
    by_cases ha0 : a = 0
    · simp [ha0]
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter, Finset.mem_Icc]
      have := Finset.mem_Icc.mp hxI
      exact ⟨⟨by omega, by omega⟩, haS⟩
  have hinj : Set.InjOn (fun x : ℕ => x - 1) (F : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1).1
    have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1).1
    omega
  have h1 : F.card = (F.image (fun x => x - 1)).card := (Finset.card_image_of_injOn hinj).symm
  have h2 : (F.image (fun x => x - 1)).card ≤ (insert 0 ((Finset.Icc 1 N).filter (· ∈ S))).card :=
    Finset.card_le_card hsub
  have h3 : (insert 0 ((Finset.Icc 1 N).filter (· ∈ S))).card ≤
      1 + ((Finset.Icc 1 N).filter (· ∈ S)).card := by
    have := Finset.card_insert_le 0 ((Finset.Icc 1 N).filter (· ∈ S))
    omega
  exact h1.le.trans (h2.trans h3)

private lemma card_shift2_le (E : Set ℕ) (N : ℕ) :
    ((Finset.Icc 1 N).filter (· ∈ {k : ℕ | k + 2 ∈ E})).card ≤
      ((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card := by
  let F := (Finset.Icc 1 N).filter (· ∈ {k : ℕ | k + 2 ∈ E})
  have hsub : F.image (fun k => k + 2) ⊆ (Finset.Icc 1 (N + 2)).filter (· ∈ E) := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hkI, hkE⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    have := Finset.mem_Icc.mp hkI
    exact ⟨⟨by omega, by omega⟩, hkE⟩
  have hinj : Function.Injective (fun k : ℕ => k + 2) := fun _ _ h => Nat.add_right_cancel h
  calc F.card = (F.image (fun k => k + 2)).card := (Finset.card_image_of_injective F hinj).symm
    _ ≤ ((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card := Finset.card_le_card hsub

private lemma log_sq_add_two_isBigO :
    (fun N : ℕ => (Real.log ((N + 2 : ℕ) : ℝ)) ^ 2) =O[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, Filter.eventually_atTop.mpr ⟨2, fun N hN => ?_⟩⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hle_sq : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : N + 2 ≤ N * N := by nlinarith
    have hcast : ((N + 2 : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq, Nat.cast_mul] using hcast
  have hlog_le : Real.log ((N + 2 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have h1 : Real.log ((N + 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hle_sq
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hlog2_nn : 0 ≤ Real.log ((N + 2 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + 2))
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma one_isLittleO_log_sq :
    (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (Real.sqrt (1 / c)))
  refine Filter.eventually_atTop.mpr ⟨max M 2, fun N hN => ?_⟩
  have hNM : M ≤ N := (le_max_left M 2).trans hN
  have hN2 : 2 ≤ N := (le_max_right M 2).trans hN
  have hN_gt : Real.exp (Real.sqrt (1 / c)) < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hNM)
  have hlog_gt : Real.sqrt (1 / c) < Real.log (N : ℝ) := by
    rw [← Real.log_exp (Real.sqrt (1 / c))]
    exact Real.log_lt_log (Real.exp_pos _) hN_gt
  have hsq_gt : 1 / c < (Real.log (N : ℝ)) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt (1 / c) := Real.sqrt_nonneg _
    have := mul_self_lt_mul_self hnn hlog_gt
    rw [Real.mul_self_sqrt (by positivity)] at this
    simpa [sq] using this
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 1 < c * (Real.log (N : ℝ)) ^ 2 := by
    have := (div_lt_iff₀ hc).mp hsq_gt
    linarith
  linarith

end OMA.P_Erdos32_erdos_32_R4_H1

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R4.H1 := by
  intro A₀ E hA₀ hE
  dsimp only
  let A₁ : Set ℕ := A₀ ∪ {k : ℕ | k + 2 ∈ E}
  let A : Set ℕ := A₁ ∪ Nat.succ '' A₁
  have hE_shift : (fun N : ℕ => (((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card : ℝ)) =o[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) := by
    have htend : Tendsto (fun N : ℕ => N + 2) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hcomp : ((fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ E)).card : ℝ)) ∘ (fun N : ℕ => N + 2)) =o[atTop]
        ((fun N : ℕ => (Real.log (N : ℝ)) ^ 2) ∘ (fun N : ℕ => N + 2)) :=
      hE.comp_tendsto htend
    exact hcomp.trans_isBigO OMA.P_Erdos32_erdos_32_R4_H1.log_sq_add_two_isBigO
  have hrhs : (fun N : ℕ => (1 : ℝ) +
      2 * (((Finset.Icc 1 N).filter (· ∈ A₀)).card : ℝ) +
      2 * (((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card : ℝ)) =o[atTop]
      (fun N : ℕ => (Real.log (N : ℝ)) ^ 2) :=
    (OMA.P_Erdos32_erdos_32_R4_H1.one_isLittleO_log_sq.add (hA₀.const_mul_left 2)).add
      (hE_shift.const_mul_left 2)
  have hbound : (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop]
      (fun N : ℕ => (1 : ℝ) +
        2 * (((Finset.Icc 1 N).filter (· ∈ A₀)).card : ℝ) +
        2 * (((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.Eventually.of_forall fun N => ?_⟩
    have hA_sub : (Finset.Icc 1 N).filter (· ∈ A) ⊆
        (Finset.Icc 1 N).filter (· ∈ A₁) ∪ (Finset.Icc 1 N).filter (· ∈ Nat.succ '' A₁) := by
      intro x hx
      obtain ⟨hxI, hxA⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hxA with h1 | h2
      · exact Or.inl ⟨hxI, h1⟩
      · exact Or.inr ⟨hxI, h2⟩
    have hA1_sub : (Finset.Icc 1 N).filter (· ∈ A₁) ⊆
        (Finset.Icc 1 N).filter (· ∈ A₀) ∪ (Finset.Icc 1 N).filter (· ∈ {k : ℕ | k + 2 ∈ E}) := by
      intro x hx
      obtain ⟨hxI, hxA1⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hxA1 with h1 | h2
      · exact Or.inl ⟨hxI, h1⟩
      · exact Or.inr ⟨hxI, h2⟩
    have hcardA : ((Finset.Icc 1 N).filter (· ∈ A)).card ≤
        1 + 2 * ((Finset.Icc 1 N).filter (· ∈ A₀)).card +
        2 * ((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card := by
      have c1 := (Finset.card_le_card hA_sub).trans (Finset.card_union_le _ _)
      have c2 : ((Finset.Icc 1 N).filter (· ∈ Nat.succ '' A₁)).card ≤
          1 + ((Finset.Icc 1 N).filter (· ∈ A₁)).card := by
        convert OMA.P_Erdos32_erdos_32_R4_H1.card_succ_le A₁ N
      have c3 := (Finset.card_le_card hA1_sub).trans (Finset.card_union_le _ _)
      have c4 : ((Finset.Icc 1 N).filter (· ∈ {k : ℕ | k + 2 ∈ E})).card ≤
          ((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card := by
        convert OMA.P_Erdos32_erdos_32_R4_H1.card_shift2_le E N
      omega
    have hcardR : (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ) ≤
        1 + 2 * (((Finset.Icc 1 N).filter (· ∈ A₀)).card : ℝ) +
        2 * (((Finset.Icc 1 (N + 2)).filter (· ∈ E)).card : ℝ) := by
      exact_mod_cast hcardA
    rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hcardR
  exact hbound.trans_isLittleO hrhs
