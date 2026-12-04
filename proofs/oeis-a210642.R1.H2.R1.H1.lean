import OMAReductions.R_oeis_a210642_R1_H2_R1

-- Step oeis-a210642.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a210642.R1.H2.R1
-- Credit: @walterreade

namespace OeisA210642R1H2R1H1

private def mTab : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 31, 0, 0, 0, 31, 0, 31, 0, 0, 0, 0, 0, 41, 0, 59, 0, 0, 0, 43, 0, 0, 0, 0, 0, 53, 0, 0, 0, 67, 0, 61, 0, 0, 0, 59, 0, 67, 0, 0, 0, 0, 0, 79, 0, 79, 0, 0, 0, 79, 0, 0, 0, 0, 0, 83, 0, 83, 0, 0, 0, 89, 0, 0, 0, 97, 0, 101, 0, 0, 0, 97, 0, 97, 0, 139, 0, 0, 0, 113, 0, 0, 0, 0, 0, 109, 0, 0, 0, 0, 0, 131, 0, 0, 0, 127, 0, 137, 0, 131, 0, 157, 0, 157, 0, 131, 0, 0, 0, 137, 0, 0, 0, 137, 0, 139, 0, 0, 0, 0, 0, 167, 0, 149, 0, 167, 0, 157, 0, 0, 0, 0, 0, 157, 0, 179, 0, 0, 0, 163, 0, 173, 0, 0, 0, 181, 0, 0, 0, 193, 0, 181, 0, 0, 0, 179, 0, 199, 0, 0, 0, 0, 0, 197, 0, 191, 0, 199, 0, 193, 0, 0, 0, 0, 0, 211, 0, 0, 0, 0, 0, 229, 0, 211, 0, 211, 0, 211, 0, 229, 0, 0, 0, 227, 0, 229, 0, 223, 0, 227, 0, 227, 0, 0, 0, 233, 0, 0, 0, 0, 0, 239, 0, 0, 0, 257, 0, 241, 0, 0, 0, 0, 0, 257, 0, 269, 0, 251, 0, 271, 0, 0, 0, 257, 0, 281, 0, 0, 0, 271, 0, 271, 0, 0, 0, 269, 0, 271, 0, 0, 0, 0, 0, 277, 0, 307, 0, 0, 0, 293, 0, 0, 0, 0, 0, 313, 0, 311, 0, 293, 0, 313, 0, 0, 0, 307, 0, 353, 0, 311, 0, 307]

private def factMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => ((k + 1) * factMod m k) % m

private lemma factMod_eq (m : ℕ) : ∀ k, factMod m k = k.factorial % m
  | 0 => rfl
  | k + 1 => by
    rw [factMod, factMod_eq m k, Nat.factorial_succ, Nat.mul_mod_mod]

private def checkNoHit (m fn : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | k, cur, fuel + 1 =>
      let nxt := ((k + 1) * cur) % m
      (nxt != fn) && checkNoHit m fn (k + 1) nxt fuel

private lemma checkNoHit_spec (m fn : ℕ) :
    ∀ fuel k cur, cur = k.factorial % m → checkNoHit m fn k cur fuel = true →
      ∀ j, k < j → j ≤ k + fuel → j.factorial % m ≠ fn
  | 0, k, _, _, _, j, hj1, hj2 => by omega
  | fuel + 1, k, cur, hcur, h, j, hj1, hj2 => by
    simp only [checkNoHit, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have hnxt : ((k + 1) * cur) % m = (k + 1).factorial % m := by
      rw [hcur, Nat.factorial_succ, Nat.mul_mod_mod]
    by_cases hj : j = k + 1
    · subst hj; rw [← hnxt]; exact h.1
    · exact checkNoHit_spec m fn fuel (k + 1) (((k + 1) * cur) % m) hnxt h.2 j (by omega) (by omega)

private def checkOne (n : ℕ) : Bool :=
  let m := mTab.getD n 0
  if m == 0 then true else
  (1 < m) && (m < 2 * n) && checkNoHit m (factMod m n) 0 (1 % m) (n - 1)

private lemma mTab_pos : ∀ n < 302, 7 ≤ n → n % 2 = 1 → ¬ n.Prime → mTab.getD n 0 ≠ 0 := by
  decide +kernel

private lemma checkAll : (List.range 302).all checkOne = true := by
  decide +kernel

end OeisA210642R1H2R1H1

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R1.H1 := by
  intro n h7 hle hodd hnp
  have hmne : OeisA210642R1H2R1H1.mTab.getD n 0 ≠ 0 :=
    OeisA210642R1H2R1H1.mTab_pos n (by omega) h7 (Nat.odd_iff.mp hodd) hnp
  have h1 := List.all_eq_true.mp OeisA210642R1H2R1H1.checkAll n (List.mem_range.mpr (by omega))
  simp only [OeisA210642R1H2R1H1.checkOne, show (OeisA210642R1H2R1H1.mTab.getD n 0 == 0) = false from
    beq_false_of_ne hmne, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h1
  set m := OeisA210642R1H2R1H1.mTab.getD n 0
  refine ⟨m, h1.1.1, h1.1.2, ?_⟩
  intro k hk0 hkn hmod
  have hneq := OeisA210642R1H2R1H1.checkNoHit_spec m (OeisA210642R1H2R1H1.factMod m n) (n - 1) 0 (1 % m) rfl h1.2 k hk0 (by omega)
  rw [OeisA210642R1H2R1H1.factMod_eq] at hneq
  exact hneq hmod
