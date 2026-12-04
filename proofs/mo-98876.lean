import OMAStatements.S_mo_98876
import Mathlib

namespace OMA.P_mo_98876

open OMA.S_mo_98876

def hist {t : ℕ} (x : Fin t → ℕ) : ℕ → ℚ :=
  fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)

lemma factA {t : ℕ} (x : Fin t → ℕ) : ((active x).card : ℚ) = (t : ℚ) - hist x 0 := by
  have h : (active x).card + (Finset.univ.filter (fun i => x i = 0)).card = t := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t))) (fun i => x i = 0)
    have h2 : (Finset.univ.filter (fun i => ¬ x i = 0)) = active x := by
      unfold active
      apply Finset.filter_congr
      intro i _
      omega
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    omega
  unfold hist
  rw [eq_sub_iff_add_eq]
  exact_mod_cast h

lemma count_sep {t : ℕ} (y : Fin t → ℕ) (i : Fin t) (j : ℕ) :
    (Finset.univ.filter (fun l => y l = j)).card
      = (if y i = j then 1 else 0)
        + ((Finset.univ.erase i).filter (fun l => y l = j)).card := by
  rw [Finset.card_filter, Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]

lemma hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  funext j
  simp only [hist, move]
  rw [count_sep (Function.update x i (x i - 1)) i j, count_sep x i j]
  have hc : ((Finset.univ.erase i).filter (fun l => Function.update x i (x i - 1) l = j))
      = ((Finset.univ.erase i).filter (fun l => x l = j)) := by
    apply Finset.filter_congr
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hc, Function.update_self]
  push_cast
  ring

lemma regroup {t : ℕ} (s : ℕ) (x : Fin t → ℕ) (hx : ∀ i, x i ≤ s) (G : ℕ → ℚ) :
    ∑ i ∈ active x, G (x i) = ∑ r ∈ Finset.Icc 1 s, hist x r * G r := by
  have hmaps : ∀ i ∈ active x, x i ∈ Finset.Icc 1 s := by
    intro i hi
    unfold active at hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    exact ⟨hi.2, hx i⟩
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps G]
  apply Finset.sum_congr rfl
  intro r hr
  have hf : (active x).filter (fun i => x i = r) = Finset.univ.filter (fun i => x i = r) := by
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_Icc] at hr
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega, h⟩
  rw [hf, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma key {t : ℕ} (s : ℕ) (payoff : ℚ → ℚ) :
    ∀ (k : ℕ) (x : Fin t → ℕ), (∀ i, x i ≤ s) → k < ∑ i, x i →
      labeled payoff k x = bySize t s payoff k (hist x) := by
  intro k
  induction k with
  | zero =>
    intro x hx hk
    simp only [labeled, bySize]
    rw [factA]
  | succ k ih =>
    intro x hx hk
    simp only [labeled, bySize]
    rw [factA]
    congr 1
    have hr := regroup s x hx (fun r => bySize t s payoff k (move (hist x) r))
    rw [← hr]
    apply Finset.sum_congr rfl
    intro i hi
    have hi1 : 1 ≤ x i := by
      unfold active at hi
      rw [Finset.mem_filter] at hi
      exact hi.2
    have hle : ∀ j, Function.update x i (x i - 1) j ≤ s := by
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have := hx j
        omega
      · rw [Function.update_of_ne hj]
        exact hx j
    have hsum : k < ∑ j, Function.update x i (x i - 1) j := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
      have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) x
      omega
    rw [ih (Function.update x i (x i - 1)) hle hsum, hist_update x i]

end OMA.P_mo_98876

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k hk payoff
  have h := OMA.P_mo_98876.key (t := t) s payoff k (fun _ => s) (fun _ => le_refl s) (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
    exact hk)
  rw [h]
  congr 1
  funext r
  unfold OMA.P_mo_98876.hist
  by_cases hsr : s = r
  · subst hsr
    simp
  · simp [hsr]
