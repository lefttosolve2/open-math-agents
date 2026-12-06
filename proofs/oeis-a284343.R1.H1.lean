import OMAReductions.R_oeis_a284343_R1

namespace OMA.P_oeis_a284343_R1_H1

private def checkOne (c n : ℕ) : Bool :=
  (List.range 13).any fun x =>
    (List.range 13).any fun y =>
      (List.range 13).any fun z =>
        decide (y ≤ z) &&
        decide (x ^ 2 + y ^ 2 + z ^ 2 ≤ n) &&
        (let rem := n - (x ^ 2 + y ^ 2 + z ^ 2)
         (List.range 13).any fun w =>
           decide (w ^ 2 = rem)) &&
        (let val : ℤ := (c : ℤ) * (2 * (x : ℤ) + (y : ℤ) - (z : ℤ))
         decide (val = 0) || (List.range 4).any (fun j => decide (val = (8 : ℤ) ^ j)))

private def checkC (c : ℕ) : Bool :=
  (List.range 151).all (fun n => checkOne c n)

set_option maxRecDepth 4000 in
private lemma check1 : checkC 1 = true := by rfl

set_option maxRecDepth 4000 in
private lemma check2 : checkC 2 = true := by rfl

set_option maxRecDepth 4000 in
private lemma check4 : checkC 4 = true := by rfl

private lemma solve_of_check {c n : ℕ} (hle : n ≤ 150) (hc : checkC c = true) :
    ∃ x y z w : ℕ, y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ∧
      ((c : ℤ) * (2 * x + y - z) = 0 ∨ ∃ j : ℕ, (c : ℤ) * (2 * x + y - z) = 8 ^ j) := by
  unfold checkC at hc
  rw [List.all_eq_true] at hc
  have h := hc n (List.mem_range.mpr (by omega))
  unfold checkOne at h
  simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, _, y, _, z, _, ⟨⟨⟨hyz, hsum_le⟩, ⟨w, _, hw_sq⟩⟩, hcond⟩⟩ := h
  refine ⟨x, y, z, w, hyz, by omega, ?_⟩
  rcases hcond with h0 | ⟨j, _, hj⟩
  · left; exact h0
  · right; exact ⟨j, hj⟩

end OMA.P_oeis_a284343_R1_H1

theorem OMA.solution : OMA.R_oeis_a284343_R1.H1 := by
  intro c hc n hle
  rcases hc with rfl | rfl | rfl
  · exact OMA.P_oeis_a284343_R1_H1.solve_of_check hle OMA.P_oeis_a284343_R1_H1.check1
  · exact OMA.P_oeis_a284343_R1_H1.solve_of_check hle OMA.P_oeis_a284343_R1_H1.check2
  · exact OMA.P_oeis_a284343_R1_H1.solve_of_check hle OMA.P_oeis_a284343_R1_H1.check4
