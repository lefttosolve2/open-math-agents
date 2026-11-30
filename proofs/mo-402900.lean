import OMAStatements.S_mo_402900

-- Problem: prime offsets determine residues (MathOverflow 402900)
-- Upstream: formal-conjectures statements/mo-402900.lean (declaration OMA.S_mo_402900.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- A prime m + s ≥ 8 has no divisor p ∈ {2, 3, 5, 7}; these forty non-divisibilities
-- leave only m ≡ 0, 1, 3, 1 modulo 2, 3, 5, 7, which omega checks.

namespace OMA.P402900

open OMA.S_mo_402900

theorem nd (m s p : ℕ) (hp : Nat.Prime (m + s)) (hm : 7 ≤ m) (hs : 1 ≤ s) (h2 : 2 ≤ p)
    (h7 : p ≤ 7) : ¬ p ∣ m + s := by
  intro hd
  rcases hp.eq_one_or_self_of_dvd p hd with h | h <;> omega

theorem four (m s : ℕ) (hp : Nat.Prime (m + s)) (hm : 7 ≤ m) (hs : 1 ≤ s) :
    ¬ 2 ∣ m + s ∧ ¬ 3 ∣ m + s ∧ ¬ 5 ∣ m + s ∧ ¬ 7 ∣ m + s :=
  ⟨nd m s 2 hp hm hs (by omega) (by omega), nd m s 3 hp hm hs (by omega) (by omega),
    nd m s 5 hp hm hs (by omega) (by omega), nd m s 7 hp hm hs (by omega) (by omega)⟩

end OMA.P402900

open OMA.S_mo_402900 OMA.P402900 in
theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have pos : ∀ s ∈ offsets, 1 ≤ s := by decide
  have q : ∀ s ∈ offsets, ∀ p, 2 ≤ p → p ≤ 7 → ¬ p ∣ m + s := fun s hs p h2 h7 =>
    nd m s p (h s hs) hm (pos s hs) h2 h7
  have e2_1 := q 1 (by decide) 2 (by omega) (by omega)
  have e3_1 := q 1 (by decide) 3 (by omega) (by omega)
  have e3_33 := q 33 (by decide) 3 (by omega) (by omega)
  have e5_1 := q 1 (by decide) 5 (by omega) (by omega)
  have e5_33 := q 33 (by decide) 5 (by omega) (by omega)
  have e5_39 := q 39 (by decide) 5 (by omega) (by omega)
  have e5_235 := q 235 (by decide) 5 (by omega) (by omega)
  have e7_1 := q 1 (by decide) 7 (by omega) (by omega)
  have e7_31 := q 31 (by decide) 7 (by omega) (by omega)
  have e7_33 := q 33 (by decide) 7 (by omega) (by omega)
  have e7_39 := q 39 (by decide) 7 (by omega) (by omega)
  have e7_63 := q 63 (by decide) 7 (by omega) (by omega)
  have e7_219 := q 219 (by decide) 7 (by omega) (by omega)
  clear q h pos
  simp only [Nat.dvd_iff_mod_eq_zero] at *
  refine ⟨by omega, by omega, by omega, by omega⟩
