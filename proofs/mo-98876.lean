import OMAStatements.S_mo_98876
import Mathlib

open scoped BigOperators
open OMA.S_mo_98876

private def hist {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ∑ i : Fin t, if x i = r then 1 else 0

private theorem hist_eq_card {t : ℕ} (x : Fin t → ℕ) (r : ℕ) :
    hist x r = ((Finset.univ.filter fun i => x i = r).card : ℚ) := by
  simp [hist]

private theorem active_eq {t : ℕ} (x : Fin t → ℕ) :
    ((active x).card : ℚ) = (t : ℚ) - hist x 0 := by
  rw [hist_eq_card, eq_sub_iff_add_eq]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin t))) (p := fun i => 0 < x i)
  have hzero (i : Fin t) : (¬ 0 < x i) ↔ x i = 0 := by omega
  simp only [hzero, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

private theorem hist_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    hist (Function.update x i (x i - 1)) = move (hist x) (x i) := by
  funext r
  unfold hist move
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i,
      (if Function.update x i (x i - 1) j = r then 1 else 0 : ℚ)) =
    ∑ j ∈ Finset.univ.erase i, (if x j = r then 1 else 0 : ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  ring

private theorem recurrence {t s : ℕ} (payoff : ℚ → ℚ) (k : ℕ)
    (x : Fin t → ℕ) (hx : ∀ i, x i ≤ s) :
    labeled payoff k x = bySize t s payoff k (hist x) := by
  induction k generalizing x with
  | zero => simp only [labeled, bySize, active_eq]
  | succ k ih =>
    simp only [labeled, bySize, active_eq]
    congr 1
    calc
      _ = ∑ i ∈ active x, bySize t s payoff k (move (hist x) (x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih _ (by
          intro j
          by_cases hj : j = i
          · subst j
            simpa using (Nat.sub_le (x i) 1).trans (hx i)
          · simpa [Function.update_of_ne hj] using hx j), hist_update]
      _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.Icc 1 s) (by
          intro i hi
          exact Finset.mem_Icc.mpr ⟨by exact (Finset.mem_filter.mp hi).2, hx i⟩)]
        apply Finset.sum_congr rfl
        intro r hr
        have hrpos := (Finset.mem_Icc.mp hr).1
        have hfilter : (active x).filter (fun i => x i = r) =
            Finset.univ.filter (fun i => x i = r) := by
          ext i
          simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨And.right, fun h => ⟨by omega, h⟩⟩
        rw [hfilter, hist_eq_card]
        have hterm (i : Fin t) (hi : i ∈ Finset.univ.filter (fun i => x i = r)) :
            bySize t s payoff k (move (hist x) (x i)) =
              bySize t s payoff k (move (hist x) r) := by
          rw [(Finset.mem_filter.mp hi).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [recurrence payoff k _ (fun _ => le_rfl)]
  congr 1
  funext r
  simp [hist]
