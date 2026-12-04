import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1

-- Proof of EulerBrick.four_dim_euler_brick_existence.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `EulerBrick.four_dim_euler_brick_existence.R1.H1`

Proves:
1. Mod-4 parity obstruction: if `IsSquare (x ^ 2 + y ^ 2)` in `ℕ`, then `¬ (Odd x ∧ Odd y)`
   (since `(2k+1)² + (2l+1)² ≡ 2 (mod 4)`, while every square is `0` or `1 (mod 4)`).
2. Exact `ℕ`-to-`Fin 4 → ℕ+` bridge constructing `IsEulerHyperBrick 4 sides` from six pairwise
   Pythagorean pairs.
-/

namespace OMA.P_EulerBrick_four_dim_euler_brick_existence_R1_H1

open EulerBrick

lemma not_both_odd_of_isSquare_add_sq (x y : ℕ) (hsq : IsSquare (x ^ 2 + y ^ 2)) :
    ¬ (Odd x ∧ Odd y) := by
  rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
  obtain ⟨z, hz⟩ := hsq
  have hmod : (z * z) % 4 = 0 ∨ (z * z) % 4 = 1 := by
    have h4 : z % 4 < 4 := Nat.mod_lt z (by omega)
    have hdiv : z = 4 * (z / 4) + z % 4 := (Nat.div_add_mod z 4).symm
    interval_cases r : z % 4
    · left
      have hzz : z * z = 4 * (4 * (z / 4) * (z / 4)) := by nlinarith
      omega
    · right
      have hzz : z * z = 4 * (4 * (z / 4) * (z / 4) + 2 * (z / 4)) + 1 := by nlinarith
      omega
    · left
      have hzz : z * z = 4 * (4 * (z / 4) * (z / 4) + 4 * (z / 4) + 1) := by nlinarith
      omega
    · right
      have hzz : z * z = 4 * (4 * (z / 4) * (z / 4) + 6 * (z / 4) + 2) + 1 := by nlinarith
      omega
  have hlhs : (2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + k + l ^ 2 + l) + 2 := by ring
  omega

lemma pnat_isSquare_of_nat {u v : ℕ+} (h : IsSquare ((u : ℕ) ^ 2 + (v : ℕ) ^ 2)) :
    IsSquare (u ^ 2 + v ^ 2) := by
  obtain ⟨z, hz⟩ := h
  have hz_pos : 0 < z := by
    by_contra hz0
    have : z = 0 := by omega
    subst this
    have hu : 0 < (u : ℕ) := u.pos
    nlinarith
  refine ⟨⟨z, hz_pos⟩, ?_⟩
  apply Subtype.ext
  change (u : ℕ) ^ 2 + (v : ℕ) ^ 2 = z * z
  exact hz

lemma nat_to_hyperbrick (a b c d : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : IsSquare (a ^ 2 + b ^ 2)) (hac : IsSquare (a ^ 2 + c ^ 2))
    (had : IsSquare (a ^ 2 + d ^ 2)) (hbc : IsSquare (b ^ 2 + c ^ 2))
    (hbd : IsSquare (b ^ 2 + d ^ 2)) (hcd : IsSquare (c ^ 2 + d ^ 2)) :
    ∃ sides : Fin 4 → ℕ+, IsEulerHyperBrick 4 sides := by
  let s : Fin 4 → ℕ+ := ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩]
  refine ⟨s, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [s]
  · exact pnat_isSquare_of_nat hab
  · exact pnat_isSquare_of_nat hac
  · exact pnat_isSquare_of_nat had
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact hab)
  · exact pnat_isSquare_of_nat hbc
  · exact pnat_isSquare_of_nat hbd
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact hac)
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact hbc)
  · exact pnat_isSquare_of_nat hcd
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact had)
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact hbd)
  · exact pnat_isSquare_of_nat (by rw [add_comm]; exact hcd)

end OMA.P_EulerBrick_four_dim_euler_brick_existence_R1_H1

theorem OMA.solution : OMA.R_EulerBrick_four_dim_euler_brick_existence_R1.H1 :=
  ⟨OMA.P_EulerBrick_four_dim_euler_brick_existence_R1_H1.not_both_odd_of_isSquare_add_sq,
   OMA.P_EulerBrick_four_dim_euler_brick_existence_R1_H1.nat_to_hyperbrick⟩
