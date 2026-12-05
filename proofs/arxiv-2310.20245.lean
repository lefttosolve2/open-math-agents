import OMAStatements.S_arxiv_2310_20245
import Mathlib

/-!
Forward direction: the degree equalities of the witnesses turn the star sum into the degree sum.
Backward direction: each block degree is at most b v, hence at most t, so the star at v can be
taken as the first (block degree) elements of Fin t; outside the block both sides are zero
because incident edges only touch vertices inside the block.
-/

open OMA.S_arxiv_2310_20245 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, h1, h2⟩
    choose F hFne _ hFeq using h2
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [← h1 v]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hFeq k v
  · rintro ⟨d, F, hFne, h⟩
    have hle : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      calc degree (incident k) (F k) v ≤ ∑ k', degree (incident k') (F k') v :=
            Finset.single_le_sum (f := fun k' => degree (incident k') (F k') v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        _ ≤ degree residual d v + ∑ k', degree (incident k') (F k') v := Nat.le_add_left _ _
        _ = b v := h v
    have hst : ∀ k v, starDegree (inside k)
        (fun w : {v // inside k v = true} => (Finset.univ : Finset (Fin t)).filter
          (fun x : Fin t => (x : ℕ) < degree (incident k) (F k) w.1)) v =
        degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with hv
      · exact Fin.card_filter_val_lt.trans (min_eq_right ((hle k v).trans (bounded v)))
      · exact (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
          fun e _ he => hv (supported k e v he))).symm
    refine ⟨d, fun k w => (Finset.univ : Finset (Fin t)).filter
      (fun x : Fin t => (x : ℕ) < degree (incident k) (F k) w.1), fun v => ?_,
      fun k => ⟨F k, hFne k, hle k, fun v => (hst k v).symm⟩⟩
    rw [← h v]
    congr 1
    exact Finset.sum_congr rfl fun k _ => hst k v
