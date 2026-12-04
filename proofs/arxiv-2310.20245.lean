import OMAStatements.S_arxiv_2310_20245
import Mathlib

namespace OMA.P_arxiv_2310_20245

lemma card_star (t c : ℕ) (h : c ≤ t) :
    ((Finset.univ : Finset (Fin t)).filter (fun x : Fin t => x.val < c)).card = c := by
  rw [Fin.card_filter_val_lt]
  exact Nat.min_eq_right h

end OMA.P_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hF⟩
    choose F hFne hFle hFeq using hF
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [Finset.sum_congr rfl (fun k _ => hFeq k v)]
    exact hsum v
  · rintro ⟨d, F, hFne, hsum⟩
    have hle : ∀ k v, OMA.S_arxiv_2310_20245.degree (incident k) (F k) v ≤ b v := by
      intro k v
      have h1 : OMA.S_arxiv_2310_20245.degree (incident k) (F k) v ≤
          ∑ k, OMA.S_arxiv_2310_20245.degree (incident k) (F k) v :=
        Finset.single_le_sum
          (f := fun k => OMA.S_arxiv_2310_20245.degree (incident k) (F k) v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h2 := hsum v
      omega
    let star : (k : K) → {v : V // inside k v = true} → Finset (Fin t) := fun k w =>
      (Finset.univ : Finset (Fin t)).filter
        (fun x : Fin t => x.val < OMA.S_arxiv_2310_20245.degree (incident k) (F k) w.1)
    have hstar : ∀ k v, OMA.S_arxiv_2310_20245.starDegree (inside k) (star k) v =
        OMA.S_arxiv_2310_20245.degree (incident k) (F k) v := by
      intro k v
      unfold OMA.S_arxiv_2310_20245.starDegree
      split_ifs with h
      · exact OMA.P_arxiv_2310_20245.card_star t _ ((hle k v).trans (bounded v))
      · symm
        unfold OMA.S_arxiv_2310_20245.degree
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        exact h (supported k e v he)
    refine ⟨d, star, fun v => ?_,
      fun k => ⟨F k, hFne k, fun v => hle k v, fun v => (hstar k v).symm⟩⟩
    rw [Finset.sum_congr rfl (fun k _ => hstar k v)]
    exact hsum v
