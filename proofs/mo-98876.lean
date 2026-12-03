import OMAStatements.S_mo_98876

open Finset OMA.S_mo_98876

namespace OMA.X_mo_98876

def histogram {t : ℕ} (x : Fin t → ℕ) (r : ℕ) : ℚ :=
  ((univ.filter fun i => x i = r).card : ℚ)

private lemma histogram_sum {t : ℕ} (x : Fin t → ℕ) (r : ℕ) :
    histogram x r = ∑ i, if x i = r then (1 : ℚ) else 0 :=
  natCast_card_filter _ _

private lemma active_card {t : ℕ} (x : Fin t → ℕ) :
    ((active x).card : ℚ) = t - histogram x 0 := by
  have hh : (univ.filter fun i => x i = 0).card + (active x).card = t := by
    simpa [active, Nat.pos_iff_ne_zero] using
      (card_filter_add_card_filter_not (s := univ) (fun i : Fin t => x i = 0))
  have he : ((univ.filter fun i => x i = 0).card : ℚ) + ((active x).card : ℚ) = t := by exact_mod_cast hh
  linarith [show histogram x 0 = ((univ.filter fun i => x i = 0).card : ℚ) from rfl]

private lemma histogram_update {t : ℕ} (x : Fin t → ℕ) (i : Fin t) :
    histogram (Function.update x i (x i - 1)) = move (histogram x) (x i) := by
  funext r
  rw [move, histogram_sum, histogram_sum]
  let f : Fin t → ℚ := fun j => if Function.update x i (x i - 1) j = r then 1 else 0
  let g : Fin t → ℚ := fun j => if x j = r then 1 else 0
  have hh : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j := by
    refine sum_congr rfl fun j hj => ?_
    simp [f, g, Function.update_of_ne (mem_erase.mp hj).1]
  change ∑ j, f j = (∑ j, g j) + (if x i - 1 = r then 1 else 0) - (if x i = r then 1 else 0)
  rw [← univ.sum_erase_add f (mem_univ i), ← univ.sum_erase_add g (mem_univ i), hh]
  simp [f, g]
  ring

private lemma rec_eq {t s : ℕ} (payoff : ℚ → ℚ) (k : ℕ) (x : Fin t → ℕ)
    (hx : ∀ i, x i ≤ s) :
    labeled payoff k x = bySize t s payoff k (histogram x) := by
  induction k generalizing x with
  | zero => simp only [labeled, bySize, active_card]
  | succ k ih =>
    simp only [labeled, bySize, active_card]
    congr 1
    have hmaps (i : Fin t) (hi : i ∈ active x) : x i ∈ Icc 1 s :=
      mem_Icc.mpr ⟨(mem_filter.mp hi).2, hx i⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun r hr => ?_
    have hfilter : (active x).filter (fun i => x i = r) = univ.filter (fun i => x i = r) := by
      ext i
      simp only [active, mem_filter, mem_univ, true_and]
      exact ⟨And.right, fun h => ⟨h ▸ (mem_Icc.mp hr).1, h⟩⟩
    calc
      _ = ∑ i ∈ (active x).filter (fun i => x i = r),
          bySize t s payoff k (move (histogram x) r) := by
        refine sum_congr rfl fun i hi => ?_
        have he : x i = r := (mem_filter.mp hi).2
        rw [ih, histogram_update, he]
        intro j
        by_cases hj : j = i
        · subst j
          simpa using (Nat.sub_le (x i) 1).trans (hx i)
        · simpa [Function.update_of_ne hj] using hx j
      _ = _ := by rw [sum_const, nsmul_eq_mul, hfilter]; rfl

end OMA.X_mo_98876

open OMA.X_mo_98876

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  have hh : histogram (fun _ : Fin t => s) = fun r => if s = r then (t : ℚ) else 0 := by
    funext r
    by_cases hs : s = r <;> simp [histogram, hs]
  rw [← hh]
  exact rec_eq payoff k _ (fun _ => le_rfl)
