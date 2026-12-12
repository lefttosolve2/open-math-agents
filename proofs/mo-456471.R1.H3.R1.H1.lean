import OMAReductions.R_mo_456471_R1_H3_R1

/-!
For each length l the bounds determine at most one multiplier.
Use a fixed-point approximation to propose it, then verify the two
integer inequalities for each l. For odd candidates outside the
allowed list check all possible positions of the remaining true bits.
-/

namespace ShortItinerary

private def cand (l : ℕ) : ℕ :=
  163754743014928255235102403085959256615014864942486474123643707201513509564970 / 2^(256-l/2)

private def test (l : ℕ) : Prop := ¬ 2 ∣ l →
    let x := cand l
    x^2 ≤ 2^l ∧ 2^l < (x+1)^2 ∧
    (x%2=1 → x ≠ 5 → x ≠ 181 → ∀ i : Fin l, 0 < i.val → (x + 2^i.val) % (2^l - x^2) ≠ 0)

private instance (l : ℕ) : Decidable (test l) := by
  unfold test
  dsimp only
  infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem cert : ∀ l : Fin 513, test l.val := by decide +kernel

end ShortItinerary

open ShortItinerary

theorem OMA.solution : OMA.R_mo_456471_R1_H3_R1.H1 := by
  intro x l i hx hl nd low high hi hi' hd
  obtain ⟨a,b,h⟩ := cert ⟨l,by omega⟩ nd
  change (cand l)^2 ≤ 2^l at a
  change 2^l < (cand l + 1)^2 at b
  have eq : cand l = x := by
    rcases lt_trichotomy (cand l) x with u|u|u
    · have p := Nat.pow_le_pow_left (show cand l + 1 ≤ x by omega) 2
      omega
    · exact u
    have p := Nat.pow_le_pow_left (show x + 1 ≤ cand l by omega) 2
    omega
  simp only [eq] at h
  by_cases a : x = 5
  · exact Or.inl a
  by_cases b : x = 181
  · exact Or.inr b
  have z := h (Nat.odd_iff.mp hx) a b ⟨i,hi'⟩ hi
  exact False.elim (z (Nat.mod_eq_zero_of_dvd hd))
