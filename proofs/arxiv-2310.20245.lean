import OMAStatements.S_arxiv_2310_20245
import Mathlib

open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hsum, hF⟩
    choose F hFne hFb hFeq using hF
    refine ⟨d, F, hFne, fun v => ?_⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hFeq k v)
  · rintro ⟨d, F, hFne, hsum⟩
    have hle : ∀ k v, degree (incident k) (F k) v ≤ b v := fun k v => by
      have h1 := hsum v
      have h2 : degree (incident k) (F k) v ≤ ∑ k, degree (incident k) (F k) v :=
        Finset.single_le_sum (f := fun k => degree (incident k) (F k) v)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    have hex : ∀ k (v : {v // inside k v = true}), ∃ S : Finset (Fin t),
        S.card = degree (incident k) (F k) v.1 := fun k v => by
      obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin t)))
        (n := degree (incident k) (F k) v.1)
        (by simpa using (hle k v.1).trans (bounded v.1))
      exact ⟨B, hB⟩
    choose star hstar using hex
    have hsd : ∀ k v, starDegree (inside k) (star k) v = degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with h
      · exact hstar k ⟨v, h⟩
      · symm
        unfold degree
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ he
        exact h (supported k e v he)
    refine ⟨d, star, fun v => ?_, fun k => ⟨F k, hFne k, fun v => hle k v, fun v => (hsd k v).symm⟩⟩
    rw [← hsum v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => hsd k v)
