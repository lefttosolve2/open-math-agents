import OMAStatements.S_oeis_a281900

open OMA.S_oeis_a281900

private theorem ones_have_runs : HasRunProperty (fun _ => 1) := by
  refine ⟨fun _ => Nat.zero_lt_one, ?_⟩
  intro n
  refine ⟨Nat.zero_lt_one, (1 : ℤ), ?_, ?_⟩
  · intro i hi
    simp [Nat.lt_one_iff.mp hi]
  · norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281900.main) := by
  rintro ⟨a, ⟨⟨hpos, _⟩, hleast⟩, hvalues⟩
  obtain ⟨i, hi⟩ := hvalues 2 (by decide)
  rcases hleast (fun _ => 1) ones_have_runs with heq | ⟨j, hj, _⟩
  · rw [← heq] at hi
    norm_num at hi
  · exact (Nat.not_lt_of_ge (hpos j)) hj
