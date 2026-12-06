import OMAStatements.S_mo_98876
import Mathlib

namespace OMA.P_mo_98876
open OMA.S_mo_98876

def hist {t : ℕ} (x : Fin t → ℕ) : ℕ → ℚ :=
  fun r => ((Finset.univ.filter fun i => x i = r).card : ℚ)

theorem hist_const (t s : ℕ) : hist (fun _ : Fin t => s) = fun r => if s = r then (t : ℚ) else 0 := by
  funext r
  unfold hist
  by_cases h : s = r
  · simp [h]
  · simp [h]

theorem active_card {t : ℕ} (x : Fin t → ℕ) : (((active x).card : ℕ) : ℚ) = (t : ℚ) - hist x 0 := by
  unfold active hist
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (fun i => 0 < x i)
  have e : (Finset.univ.filter fun i => ¬ 0 < x i) = Finset.univ.filter fun i => x i = 0 := by
    apply Finset.filter_congr
    intro i _
    omega
  rw [e, Finset.card_univ, Fintype.card_fin] at h
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

theorem hist_eq_sum {t : ℕ} (x : Fin t → ℕ) (j : ℕ) :
    hist x j = ∑ i, (if x i = j then (1 : ℚ) else 0) := by
  unfold hist
  rw [Finset.card_filter]
  push_cast
  rfl

theorem hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (hi : 0 < x i) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  funext j
  unfold move
  rw [hist_eq_sum, hist_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hs : ∑ i' ∈ Finset.univ.erase i,
      (if Function.update x i (x i - 1) i' = j then (1 : ℚ) else 0)
      = ∑ i' ∈ Finset.univ.erase i, (if x i' = j then (1 : ℚ) else 0) := by
    apply Finset.sum_congr rfl
    intro i' hi'
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]
  rw [hs, Function.update_self]
  split_ifs <;> ring

theorem key (t s : ℕ) (payoff : ℚ → ℚ) :
    ∀ k (x : Fin t → ℕ), (∀ i, x i ≤ s) → labeled payoff k x = bySize t s payoff k (hist x) := by
  intro k
  induction k with
  | zero =>
    intro x _
    rw [labeled, bySize, active_card]
  | succ k ih =>
    intro x hx
    rw [labeled, bySize, active_card]
    congr 1
    have h1 : ∀ i ∈ active x, labeled payoff k (Function.update x i (x i - 1))
        = bySize t s payoff k (move (hist x) (x i)) := by
      intro i hi
      have hi' : 0 < x i := by simpa [active] using hi
      rw [ih _ ?_, hist_update x i hi']
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; have := hx j; omega
      · rw [Function.update_of_ne hj]; exact hx j
    rw [Finset.sum_congr rfl h1]
    have hmaps : ∀ i ∈ active x, x i ∈ Finset.Icc 1 s := by
      intro i hi
      have hi' : 0 < x i := by simpa [active] using hi
      have := hx i
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hf : (active x).filter (fun i => x i = r) = Finset.univ.filter fun i => x i = r := by
      ext i
      simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [hf]
    have hc : ∀ i ∈ Finset.univ.filter (fun i => x i = r),
        bySize t s payoff k (move (hist x) (x i)) = bySize t s payoff k (move (hist x) r) := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rfl

end OMA.P_mo_98876

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [OMA.P_mo_98876.key t s payoff k _ (fun _ => le_refl s), OMA.P_mo_98876.hist_const]
