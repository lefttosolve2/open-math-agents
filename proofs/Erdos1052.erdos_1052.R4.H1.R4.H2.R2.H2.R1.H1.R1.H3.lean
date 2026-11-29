import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R1_H1_R1.H3 := by
  intro P A bound l members
  have single (x : ℕ) (hx : 0 < x) (hp : P x) :
      ∀ i ≤ 0, P (1 + 2 ^ i * (x - 1)) := by
    intro i hi
    have : i = 0 := by omega
    simpa [this, show 1 + (x - 1) = x by omega] using hp
  have runs (t : List ℕ) (x k : ℕ) (hx : 0 < x)
      (ht : ∀ p ∈ t, 0 < p ∧ P p)
      (run : ∀ i ≤ k, P (1 + 2 ^ i * (x - 1))) :
      t.length + (k + 1) ≤
        ((((x :: t).zip t).filter (fun e => e.1 + 1 ≠ 2 * e.2)).length + 1) * A := by
    induction t generalizing x k with
    | nil =>
      simpa using bound (x - 1) (k + 1) (fun i hi => run i (by omega))
    | cons y ys ih =>
      obtain ⟨hy, hPy⟩ := ht y (by simp)
      have hys : ∀ p ∈ ys, 0 < p ∧ P p := fun p hp => ht p (by simp [hp])
      by_cases edge : x + 1 = 2 * y
      · have extended : ∀ i ≤ k + 1, P (1 + 2 ^ i * (y - 1)) := by
          intro i hi
          cases i with
          | zero => exact single y hy hPy 0 (by decide)
          | succ i =>
            have shift : x - 1 = 2 * (y - 1) := by omega
            simpa [shift, pow_succ, Nat.mul_assoc] using run i (by omega)
        have h := ih y (k + 1) hy hys extended
        simpa [List.zip_cons_cons, edge, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
      · have headBound := bound (x - 1) (k + 1) (fun i hi => run i (by omega))
        have rest := ih y 0 hy hys (single y hy hPy)
        simp [List.zip_cons_cons, edge] at rest ⊢
        simp only [Nat.succ_mul] at rest ⊢
        omega
  cases l with
  | nil => simp
  | cons x t =>
    obtain ⟨hx, hp⟩ := members x (by simp)
    exact runs t x 0 hx (fun p h => members p (by simp [h])) (single x hx hp)
