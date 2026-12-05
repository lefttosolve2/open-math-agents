import OMAStatements.S_oeis_a226237

open OMA.S_oeis_a226237

private theorem pos_of_ordered_pair {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hsum : p + q = 2 * n) : 0 < a n := by
  unfold a
  apply Finset.sum_pos_iff.mpr
  refine ⟨(p, q), ?_, Nat.add_pos_left hp.pos q⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hle, hp, hq, hsum⟩
  · exact Finset.mem_range.mpr (by omega)
  · exact Finset.mem_range.mpr (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a226237.main := by
  constructor
  · intro goldbach n hn
    obtain ⟨p, q, hp, hq, _, _, hsum⟩ :=
      goldbach (2 * n) (by omega) ⟨n, by omega⟩
    rcases le_total p q with hle | hle
    · exact pos_of_ordered_pair hp hq hle hsum
    · exact pos_of_ordered_pair hq hp hle ((Nat.add_comm q p).trans hsum)
  · rintro positive m hm ⟨n, rfl⟩
    have hpos := positive n (by omega)
    unfold a at hpos
    obtain ⟨⟨p, q⟩, hmem, _⟩ := Finset.sum_pos_iff.mp hpos
    obtain ⟨_, hp, hq, hsum⟩ := (Finset.mem_filter.mp hmem).2
    have hp_cases := hp.eq_two_or_odd
    have hq_cases := hq.eq_two_or_odd
    exact ⟨p, q, hp, hq, hp.odd_of_ne_two (by omega), hq.odd_of_ne_two (by omega), by omega⟩
