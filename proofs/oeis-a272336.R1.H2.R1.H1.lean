import OMAReductions.R_oeis_a272336_R1_H2_R1

/-! Quadratic reciprocity makes the Jacobi symbol of -6 periodic modulo 24.
The Chinese remainder isomorphism assembles the prime roots for a squarefree modulus. -/

-- Credit: @deepqntm
namespace A272336Local

private theorem prime_root {p : ℕ} (hp : p.Prime) (hr : p % 24 < 12) :
    IsSquare (-6 : ZMod p) := by
  rcases hp.eq_two_or_odd' with rfl | ho
  · exact ⟨0, by decide⟩
  by_cases hp3 : p = 3
  · subst p
    exact ⟨0, by decide⟩
  have h3 : p % 3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have table : ∀ i : Fin 24, i.val < 12 → i.val % 2 = 1 → i.val % 3 ≠ 0 →
      i.val = 1 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 11 := by decide
  have classes : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 :=
    table ⟨p % 24, Nat.mod_lt _ (by decide)⟩ hr
      (by simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24)] using Nat.odd_iff.mp ho)
      (by simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24)] using h3)
  let : Fact p.Prime := ⟨hp⟩
  have hj : jacobiSym (-6) p = 1 := by
    have period : jacobiSym (-6) p = jacobiSym (-6) (p % 24) := jacobiSym.mod_right (-6) ho
    rw [period]
    rcases classes with h | h | h | h <;> rw [h] <;> norm_num
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hj

theorem squarefree_root (n : ℕ) (hn : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p % 24 < 12) : IsSquare (-6 : ZMod n) := by
  classical
  let e := ZMod.equivPi n hn.ne_zero
  have local_root (p : n.primeFactors) :
      IsSquare (-6 : ZMod (p.val ^ n.factorization p.val)) := by
    have hp := Nat.prime_of_mem_primeFactors p.property
    rw [Nat.factorization_eq_one_of_squarefree hn hp (Nat.dvd_of_mem_primeFactors p.property),
      pow_one]
    exact prime_root hp (h p.val p.property)
  choose r hr using fun p => (local_root p).exists_mul_self
  refine ⟨e.symm r, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply, map_neg, map_ofNat]
  exact funext hr

end A272336Local

theorem OMA.solution : OMA.R_oeis_a272336_R1_H2_R1.H1 :=
  A272336Local.squarefree_root
