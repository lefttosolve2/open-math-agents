import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1

namespace OMASol396Tail

abbrev cnt (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ h => if 0<h then 1 else 0)
    (fun _ f c h => let z := (p+1-c)/2; z*f 0 h+(p-z)*f 1 (h-1))

lemma cnt_zero (p R c : ℕ) : cnt p R c 0 = 0 := by
  induction R generalizing c with
  | zero => rfl
  | succ R ih => change _ * cnt p R 0 0 + _ * cnt p R 1 0 = 0; simp [ih]

lemma cnt_bound (p R c h : ℕ) (hp : 11 ≤ p) :
    22^R * cnt p R c h ≤ 2^h * (17*p)^R := by
  induction R generalizing c h with
  | zero =>
    by_cases pos : 0<h
    · simpa [cnt,pos] using (Nat.one_le_pow h 2 (by decide))
    · simp [cnt,pos]
  | succ R ih =>
    cases h with
    | zero => rw [cnt_zero]; simp
    | succ h =>
      let z := (p+1-c)/2
      have hz : z ≤ p := by dsimp [z]; omega
      have weighted : 22*z + 11*(p-z) ≤ 17*p := by dsimp [z] at *; omega
      change 22^(R+1)*(z*cnt p R 0 (h+1)+(p-z)*cnt p R 1 h) ≤ _
      calc
        _ = 22*z*(22^R*cnt p R 0 (h+1)) + 22*(p-z)*(22^R*cnt p R 1 h) := by ring
        _ ≤ 22*z*(2^(h+1)*(17*p)^R) + 22*(p-z)*(2^h*(17*p)^R) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih 0 (h+1))) (Nat.mul_le_mul_left _ (ih 1 h))
        _ = (22*z+11*(p-z))*(2^(h+1)*(17*p)^R) := by ring
        _ ≤ (17*p)*(2^(h+1)*(17*p)^R) := Nat.mul_le_mul_right _ weighted
        _ = _ := by ring

end OMASol396Tail

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro p R c h hp
  change 22^R * OMASol396Tail.cnt p R c h ≤ 2^h * (17*p)^R
  exact OMASol396Tail.cnt_bound p R c h hp
