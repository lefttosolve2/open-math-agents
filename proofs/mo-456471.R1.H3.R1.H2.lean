import OMAReductions.R_mo_456471_R1_H3_R1

/-!
For each length l the bounds determine at most one multiplier.
Use a fixed-point approximation to propose it, then verify the two
integer inequalities for each l. For odd candidates outside the
allowed list check all possible positions of the remaining true bits.
-/

namespace ShortItinerary

private def cand (l : ℕ) : ℕ :=
  (if l%3 = 1 then 5411319704 else 6817835603) / 2^(32-l/3)

private def test (l : ℕ) : Prop := ¬ 3 ∣ l →
    let x := cand l
    x^3 ≤ 2^l ∧ 2^l < (x+1)^3 ∧
    (x%2=1 → x ≠ 5 → ∀ i j : Fin l, 0 < i.val → i.val < j.val → (x^2 + 2^i.val*x + 2^j.val) % (2^l - x^3) ≠ 0)

private instance (l : ℕ) : Decidable (test l) := by
  unfold test
  dsimp only
  infer_instance

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem cert : ∀ l : Fin 97, test l.val := by decide +kernel

end ShortItinerary

open ShortItinerary

theorem OMA.solution : OMA.R_mo_456471_R1_H3_R1.H2 := by
  intro x l i j hx hl nd low high hi hi' hj hd
  obtain ⟨a,b,h⟩ := cert ⟨l,by omega⟩ nd
  change (cand l)^3 ≤ 2^l at a
  change 2^l < (cand l + 1)^3 at b
  have eq : cand l = x := by
    rcases lt_trichotomy (cand l) x with u|u|u
    · have p := Nat.pow_le_pow_left (show cand l + 1 ≤ x by omega) 3
      omega
    · exact u
    have p := Nat.pow_le_pow_left (show x + 1 ≤ cand l by omega) 3
    omega
  simp only [eq] at h
  by_contra a
  have z := h (Nat.odd_iff.mp hx) a ⟨i,hi'.trans hj⟩ ⟨j,hj⟩ hi hi'
  exact False.elim (z (Nat.mod_eq_zero_of_dvd hd))
