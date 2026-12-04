import OMAStatements.S_arxiv_2310_20245

namespace OMA.X_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

theorem solve : type_of% @OMA.S_arxiv_2310_20245.main := by
  classical
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, hstar, hlocal⟩
    choose F hproper _ hdegree using hlocal
    refine ⟨d, F, hproper, fun v => ?_⟩
    simpa only [hdegree] using hstar v
  · rintro ⟨d, F, hproper, htotal⟩
    have hdegree (k : K) (v : V) : degree (incident k) (F k) v ≤ b v := by
      calc
        _ ≤ ∑ j, degree (incident j) (F j) v :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        _ ≤ _ := by rw [← htotal]; omega
    let star (k : K) (v : {v : V // inside k v = true}) : Finset (Fin t) :=
      Finset.univ.map (Fin.castLEEmb ((hdegree k v).trans (bounded v)))
    have hmatch (k : K) (v : V) : starDegree (inside k) (star k) v = degree (incident k) (F k) v := by
      by_cases h : inside k v = true
      · simp [starDegree, h, star]
      · have hzero : (F k).filter (fun e => incident k e v) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          exact fun e _ he => h (supported k e v he)
        simp [starDegree, h, degree, hzero]
    refine ⟨d, star, ?_, fun k => ⟨F k, hproper k, hdegree k, fun v => (hmatch k v).symm⟩⟩
    intro v
    simpa only [hmatch] using htotal v

end OMA.X_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main :=
  OMA.X_arxiv_2310_20245.solve
