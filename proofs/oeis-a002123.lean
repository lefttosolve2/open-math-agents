import OMAStatements.S_oeis_a002123

/-!
The recurrence gives a(n) from the earlier values a(n - q) with q at least 3, so strong
recursion defines a solution, and strong induction shows that two solutions are equal.
-/

open OMA.S_oeis_a002123

theorem OMA.solution : type_of% @OMA.S_oeis_a002123.main := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ n, f n =
      if 2 < n then
        (if Nat.Prime n then (n : ℤ) else 0) -
          ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), f (n - q)
      else 0 := by
    refine ⟨WellFounded.fix (C := fun _ => ℤ) Nat.lt_wfRel.wf (fun n ih =>
      if 2 < n then
        (if Nat.Prime n then (n : ℤ) else 0) -
          ∑ q ∈ ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q)).attach,
            if h : 0 < q.1 ∧ 0 < n then ih (n - q.1) (Nat.sub_lt h.2 h.1) else 0
      else 0), fun n => ?_⟩
    rw [WellFounded.fix_eq]
    by_cases hn : 2 < n
    · rw [if_pos hn, if_pos hn]
      congr 1
      rw [← Finset.sum_attach ((Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q))
        (fun q => WellFounded.fix (C := fun _ => ℤ) Nat.lt_wfRel.wf _ (n - q))]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq := (Finset.mem_filter.1 q.2).2.2
      rw [dif_pos ⟨by omega, by omega⟩]
    · rw [if_neg hn, if_neg hn]
  have hprop : IsA002123 f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf, if_neg (by norm_num)]
    · rw [hf, if_neg (by norm_num)]
    · rw [hf, if_neg (by norm_num)]
    · intro n hn
      rw [hf n, if_pos hn]
      push_cast
      ring
  refine ⟨f, hprop, ?_⟩
  rintro b ⟨b0, b1, b2, hrec⟩
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge 2 n with hn | hn
    · have h1 := hrec n hn
      have h2 := hprop.2.2.2 n hn
      have hs : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q)
          = ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), f (n - q) :=
        Finset.sum_congr rfl fun q hq =>
          ih (n - q) (by have := (Finset.mem_filter.1 hq).2.2; omega)
      linarith
    · have h0 := hprop.1
      have h1 := hprop.2.1
      have h2 := hprop.2.2.1
      interval_cases n
      · rw [b0, h0]
      · rw [b1, h1]
      · rw [b2, h2]
