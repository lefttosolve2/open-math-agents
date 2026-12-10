import OMAStatements.S_oeis_a397621
import Mathlib.Algebra.CharP.Lemmas

open Polynomial

theorem OMA.solution : type_of% @OMA.S_oeis_a397621.main := fun n hn => by
  let Base : (ZMod 2)[X] := 1 + X
  have bdeg (m : ℕ) : (Base ^ m).natDegree ≤ m := by
    have hbase : Base.natDegree ≤ 1 := (natDegree_add_le (1 : (ZMod 2)[X]) X).trans (by simp)
    simpa using natDegree_pow_le_of_le m hbase
  have bc (m : ℕ) : (Base ^ m).coeff 0 = 1 := by induction m with | zero => simp | succ m ih => simp [pow_succ, mul_coeff_zero, ih, Base]
  have bp2 (k : ℕ) : Base ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa only [one_pow] using add_pow_char_pow (1 : (ZMod 2)[X]) (X : (ZMod 2)[X]) 2 k
  let M : ℕ := 2 ^ n.log2
  have hM : M ≤ n := Nat.log2_self_le hn.ne'
  have hd : 2 ^ (n.log2 + 1) = 2 * M := by rw [pow_succ, Nat.mul_comm]
  have hu : n < 2 * M := hd ▸ Nat.lt_log2_self
  rw [hd]; let L0 := 2 * M - n
  change IsLeast {L : ℕ | OMA.S_oeis_a397621.RecurrenceOrder n L} L0
  refine ⟨⟨Base ^ L0, bc _, bdeg _, fun j hjlo hjhi => ?_⟩, fun L ⟨Q, hQ0, hQd, hQ⟩ => by_contra fun h => ?_⟩
  · change (Base ^ L0 * Base ^ n).coeff j = 0
    rw [← pow_add, show L0 + n = 2 * M by dsimp [L0]; omega, ← hd, bp2, hd]
    simp [coeff_one, coeff_X_pow, show j ≠ 0 by dsimp [L0] at hjlo; omega, show j ≠ 2 * M by omega]
  · have hLs : L < L0 := lt_of_not_ge h
    let r := n - M; let F := Q * Base ^ r
    have hdeg : F.natDegree < M := by have hFdeg : F.natDegree ≤ L + r := (natDegree_mul_le).trans (Nat.add_le_add hQd (bdeg _)); dsimp [L0, r] at hLs hFdeg; omega
    have hF0 : F.coeff 0 = 1 := by simp [F, mul_coeff_zero, hQ0, bc]
    have hp : Q * Base ^ n = F + X ^ M * F := by rw [show n = M + r by dsimp [r]; omega, pow_add, bp2 n.log2]; dsimp [F]; ring
    have hz := hQ M (by dsimp [L0] at hLs; omega) hM
    change (Q * Base ^ n).coeff M = 0 at hz
    have hshift : (X ^ M * F).coeff M = 1 := by simpa using (coeff_X_pow_mul F M 0).trans hF0
    rw [hp, coeff_add, coeff_eq_zero_of_natDegree_lt hdeg, hshift, zero_add] at hz
    exact one_ne_zero hz
