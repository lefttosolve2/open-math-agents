import OMAStatements.S_mo_416266
import Mathlib

/-!
# Proof for mo-416266: Order lower bound for groups containing E8 and B8

By Lagrange's theorem, `|G|` is divisible by both `|H| = 696729600` and
`|K| = 10321920`, hence by `Nat.lcm 696729600 10321920 = 1393459200`.
Since `G` is finite and nonempty, `|G| > 0`, so `1393459200 ≤ |G|`.
-/

/-- Proof of `OMA.S_mo_416266.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_416266.main := by
  intro G _ _ H K hH hK
  have hdvdH : 696729600 ∣ Nat.card G := by
    rw [← hH]
    exact Subgroup.card_subgroup_dvd_card H
  have hdvdK : 10321920 ∣ Nat.card G := by
    rw [← hK]
    exact Subgroup.card_subgroup_dvd_card K
  have hdvdLcm : Nat.lcm 696729600 10321920 ∣ Nat.card G :=
    Nat.lcm_dvd hdvdH hdvdK
  have hgcd : Nat.gcd 696729600 10321920 = 5160960 := by
    have h1 : (696729600 : ℕ) = 135 * 5160960 := by norm_num
    have h2 : (10321920 : ℕ) = 2 * 5160960 := by norm_num
    have hcop : Nat.gcd 135 2 = 1 := by decide
    rw [h1, h2, Nat.gcd_mul_right, hcop, one_mul]
  have hlcm : Nat.lcm 696729600 10321920 = 1393459200 := by
    have h := Nat.gcd_mul_lcm 696729600 10321920
    rw [hgcd] at h
    omega
  rw [hlcm] at hdvdLcm
  exact Nat.le_of_dvd Nat.card_pos hdvdLcm
