import OMAStatements.S_mo_347257
import Mathlib

open OMA.S_mo_347257 in
theorem OMA.freq_cons {r t : ℕ} (i : Fin r) (w : Fin t → Fin r) (j : Fin r) :
    frequency (Fin.cons i w : Fin (t+1) → Fin r) j = (if j = i then 1 else 0) + frequency w j := by
  simp only [frequency, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

open OMA.S_mo_347257 in
theorem OMA.key (r k m : ℕ) : ∀ (t : ℕ) (counts : Fin r → ℕ),
    (Finset.univ.filter (fun w : Fin t → Fin r =>
      reached k m (fun i => counts i + frequency w i))).card = successfulWords k m t counts := by
  intro t
  induction t with
  | zero =>
    intro counts
    have h : ∀ w : Fin 0 → Fin r, (fun i => counts i + frequency w i) = counts := by
      intro w; funext i; simp [frequency]
    simp only [h, successfulWords]
    rw [Finset.card_filter]
    simp
  | succ t ih =>
    intro counts
    rw [Finset.card_filter, ← (Fin.consEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type]
    simp only [successfulWords]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih (update counts i), Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h : (fun j => counts j + frequency ((Fin.consEquiv fun _ => Fin r) (i, w)) j)
        = (fun j => update counts i j + frequency w j) := by
      funext j
      rw [show (Fin.consEquiv fun _ => Fin r) (i, w) = (Fin.cons i w : Fin (t+1) → Fin r) from rfl, OMA.freq_cons]
      simp only [update]
      omega
    rw [h]

open OMA.S_mo_347257 in
theorem OMA.solution : type_of% @OMA.S_mo_347257.main := by
  intro r k m t _ _
  congr 2
  have := OMA.key r k m t 0
  simp only [Pi.zero_apply, zero_add] at this
  exact_mod_cast this
