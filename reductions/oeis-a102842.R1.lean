import OMAStatements.S_oeis_a102842

-- Reduction oeis-a102842.R1 of A102842: Insipid numbers: n is defined to be insipid if "G is a primitive subgroup of the symmetric group Sn" implies that "G=An or G=S_n".
-- Credit: @jwiedeman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split into a group-theoretic half and a number-theoretic half.
-- H1 (group theory, unconditional): whenever `2^a - 3` is prime (a ≥ 4), the five consecutive
--   degrees `2^a-3, 2^a-2, 2^a-1, 2^a, 2^a+1` are all non-insipid
--   (C_p on p points; PSL(2,p) on p+1 points; PSL(a,2) on PG(a-1,2); AGL(1,2^a); PSL(2,2^a)).
-- H2 (number theory): there are infinitely many primes of the form `2^a - 3`.

namespace OMA.R_oeis_a102842_R1

open OMA.S_oeis_a102842 in
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → (2 ^ a - 3).Prime → ∀ j : Fin 5, NonInsipid (2 ^ a - 3 + j.val)

def H2 : Prop := {a : ℕ | (2 ^ a - 3).Prime}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a102842.main := by
  intro h1 h
  have h' : {a : ℕ | (2 ^ a - 3).Prime ∧ 4 ≤ a}.Infinite := by
    have : {a : ℕ | (2 ^ a - 3).Prime ∧ 4 ≤ a} = {a : ℕ | (2 ^ a - 3).Prime} \ Set.Iio 4 := by
      ext a; simp
    rw [this]
    exact h.sdiff (Set.finite_Iio 4)
  have hinj : Set.InjOn (fun a : ℕ => 2 ^ a - 3) {a : ℕ | (2 ^ a - 3).Prime ∧ 4 ≤ a} := by
    intro x hx y hy hxy
    have hxy' : 2 ^ x - 3 = 2 ^ y - 3 := hxy
    have h1 : 16 ≤ 2 ^ x := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx.2
    have h2 : 16 ≤ 2 ^ y := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hy.2
    exact Nat.pow_right_injective le_rfl (show 2 ^ x = 2 ^ y by omega)
  refine (h'.image hinj).mono ?_
  rintro _ ⟨a, ⟨hp, ha⟩, rfl⟩
  have h16 : 16 ≤ 2 ^ a := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  exact ⟨show 0 < 2 ^ a - 3 by omega, h1 a ha hp⟩

end OMA.R_oeis_a102842_R1
