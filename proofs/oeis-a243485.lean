import OMAStatements.S_oeis_a243485

open OMA.S_oeis_a243485

private theorem b {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (hn : n = p + q) : 0 < a n := by
  have c : p ∈ Finset.Icc 1 (n / 2) :=
    Finset.mem_Icc.mpr ⟨hp.pos, by omega⟩
  have d : n - p = q := by omega
  have e : (if p.Prime ∧ (n - p).Prime then p * (n - p) else 0) ≤ a n := by
    unfold a
    exact Finset.single_le_sum
      (f := fun i => if i.Prime ∧ (n - i).Prime then i * (n - i) else 0)
      (fun _ _ => Nat.zero_le _) c
  calc
    0 < p * q := Nat.mul_pos hp.pos hq.pos
    _ ≤ a n := by simpa [d, hp, hq] using e

theorem OMA.solution : type_of% @OMA.S_oeis_a243485.main := by
  intro goldbach n hn heven
  obtain ⟨p, q, hp, hq, hsum⟩ := goldbach n hn heven
  rcases le_total p q with hpq | hqp
  · exact b hp hq hpq hsum
  · exact b hq hp hqp (hsum.trans (Nat.add_comm p q))
