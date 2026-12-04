import OMAStatements.S_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  classical
  intro V D K E instK instE t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hdegree, hvalid⟩
    choose F hproper hbound hstar using hvalid
    refine ⟨d, F, hproper, fun v => ?_⟩
    simpa only [hstar] using hdegree v
  · rintro ⟨d, F, hproper, hdegree⟩
    have hblock (k : K) (v : V) : degree (incident k) (F k) v ≤ b v := by
      calc
        degree (incident k) (F k) v ≤ ∑ j, degree (incident j) (F j) v :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (degree (incident j) (F j) v))
            (Finset.mem_univ k)
        _ ≤ degree residual d v + ∑ j, degree (incident j) (F j) v := by omega
        _ = b v := hdegree v
    let star (k : K) (v : {v : V // inside k v = true}) : Finset (Fin t) :=
      Finset.univ.filter fun i => i.val < degree (incident k) (F k) v.val
    have hstar (k : K) (v : V) :
        degree (incident k) (F k) v = starDegree (inside k) (star k) v := by
      by_cases hv : inside k v = true
      · rw [starDegree, dif_pos hv]
        change degree (incident k) (F k) v =
          (Finset.univ.filter fun i : Fin t => i.val < degree (incident k) (F k) v).card
        rw [Fin.card_filter_val_lt, min_eq_right ((hblock k v).trans (bounded v))]
      · rw [starDegree, dif_neg hv, degree, Finset.card_filter_eq_zero_iff]
        exact fun e _ he => hv (supported k e v he)
    refine ⟨d, star, ?_, fun k => ⟨F k, hproper k, hblock k, hstar k⟩⟩
    intro v
    simpa only [hstar] using hdegree v
