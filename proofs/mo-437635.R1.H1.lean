import OMAReductions.R_mo_437635_R1

-- Credit: @eltociear
-- Thue's lemma by pigeonhole: the (⌊√q⌋+1)² > q pairs (u, v) with 0 ≤ u, v ≤ ⌊√q⌋ cannot have pairwise
-- distinct residues u - a·v mod q, so two distinct pairs agree; their difference (x, y) is nonzero,
-- has |x|, |y| ≤ ⌊√q⌋ (so x², y² ≤ q), and q ∣ x - a·y.

namespace EltQ_mo_437635_R1

theorem key : ∀ q a : ℕ, 0 < q → ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 ≤ q ∧ y ^ 2 ≤ q ∧
    (q : ℤ) ∣ x - a * y := by
  intro q a hq
  set s := Nat.sqrt q with hs
  have hsq : s * s ≤ q := Nat.sqrt_le q
  have hlt : q < (s + 1) * (s + 1) := Nat.lt_succ_sqrt q
  let S := (Finset.range (s + 1)) ×ˢ (Finset.range (s + 1))
  let f : ℕ × ℕ → ℕ := fun p => ((((p.1 : ℤ) - a * p.2) % q).toNat)
  have hmaps : ∀ p ∈ S, f p ∈ Finset.range q := by
    intro p _
    rw [Finset.mem_range]
    show ((((p.1 : ℤ) - a * p.2) % q).toNat) < q
    have h1 := Int.emod_nonneg ((p.1 : ℤ) - a * p.2) (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ((p.1 : ℤ) - a * p.2) (by exact_mod_cast hq : (0 : ℤ) < q)
    omega
  have hcard : (Finset.range q).card < S.card := by
    simp [S, Finset.card_product]; exact hlt
  obtain ⟨p1, hp1, p2, hp2, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  simp only [S, Finset.mem_product, Finset.mem_range] at hp1 hp2
  have hmod : ((p1.1 : ℤ) - a * p1.2) % q = ((p2.1 : ℤ) - a * p2.2) % q := by
    have h1 := Int.emod_nonneg ((p1.1 : ℤ) - a * p1.2) (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
    have h2 := Int.emod_nonneg ((p2.1 : ℤ) - a * p2.2) (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)
    simp only [f] at heq
    omega
  refine ⟨(p1.1 : ℤ) - p2.1, (p1.2 : ℤ) - p2.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hne (Prod.ext (by omega) (by omega))
  · have : ((p1.1 : ℤ) - p2.1) ^ 2 ≤ (s : ℤ) * s := by nlinarith
    have : ((s : ℤ) * s) ≤ q := by exact_mod_cast hsq
    linarith
  · have : ((p1.2 : ℤ) - p2.2) ^ 2 ≤ (s : ℤ) * s := by nlinarith
    have : ((s : ℤ) * s) ≤ q := by exact_mod_cast hsq
    linarith
  · have := Int.ModEq.dvd hmod.symm
    have e : ((p1.1 : ℤ) - a * p1.2) - ((p2.1 : ℤ) - a * p2.2) = ((p1.1 : ℤ) - p2.1) - a * ((p1.2 : ℤ) - p2.2) := by ring
    rw [← e]; exact this

end EltQ_mo_437635_R1

theorem OMA.solution : OMA.R_mo_437635_R1.H1 := EltQ_mo_437635_R1.key
