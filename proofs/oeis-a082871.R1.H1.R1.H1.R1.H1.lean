import OMAReductions.R_oeis_a082871_R1_H1_R1_H1_R1

/-! Kernel computation rules out divisibility below 563 and checks the integer square root at 563. -/

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem wilsonWindow : ∀ p : Fin 563, 13 < p.val →
    ¬ p.val ^ 2 ∣ 1 + Nat.factorial (p.val - 1) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
private theorem wilson563 :
    let q := (1 + Nat.factorial 562) / 563 ^ 2
    Nat.sqrt q * Nat.sqrt q ≠ q := by
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a082871_R1_H1_R1_H1_R1.H1 := by
  intro p hp hp' _ hdiv
  by_cases h : p = 563
  · subst p
    intro hsq
    apply wilson563
    exact (Nat.exists_mul_self _).mp (by obtain ⟨k, hk⟩ := hsq; exact ⟨k, hk.symm⟩)
  · exact (wilsonWindow ⟨p, lt_of_le_of_ne hp' h⟩ hp hdiv).elim
