import OMAStatements.S_mo_202128
import Mathlib

/-!
mo-202128: one reduction step for modular tetration
(https://mathoverflow.net/questions/202128).

The tower of height `h + 1` is `a ^ t` with `t` the tower of height `h`. Writing
`t = φ(m) * (t / φ(m)) + t % φ(m)` gives `a ^ t = (a ^ φ(m)) ^ (t / φ(m)) * a ^ (t % φ(m))`,
and `a ^ φ(m) ≡ 1 (mod m)` by Euler's theorem since `a` is coprime to `m`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202128.main := by
  intro a m h hm ha tower
  have key : ∀ t : ℕ, a ^ t ≡ a ^ (t % m.totient) [MOD m] := by
    intro t
    calc a ^ t = a ^ (m.totient * (t / m.totient) + t % m.totient) := by
          rw [Nat.div_add_mod]
      _ = (a ^ m.totient) ^ (t / m.totient) * a ^ (t % m.totient) := by
          rw [pow_add, pow_mul]
      _ ≡ 1 ^ (t / m.totient) * a ^ (t % m.totient) [MOD m] :=
          ((Nat.ModEq.pow_totient ha).pow _).mul_right _
      _ = a ^ (t % m.totient) := by simp
  show a ^ (tower h) % m = a ^ (tower h % m.totient) % m
  exact key (tower h)
