import OMAStatements.S_mo_320049
import Mathlib

/-!
Put `p = x + τ x`, `m = x - τ x` (fixed and negated by `τ`), and `q`, `n` likewise for `y`. Then
`(x + x) (y + y) - (y + y) (x + x) = [p + m, q + n]`. If the eigenspaces supercommute, `p` and `q` are central
and `n m = -(m n)`, so this is `m n + m n`; cancelling one doubling gives the identity. Conversely the identity
with `τ x = x` gives `2 [x, y] = 0`, and with `τ x = -x`, `τ y = -y` it gives `2 [x, y] = 4 x y`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_320049.main := by
  intro R _ τ hτ hinj
  constructor
  · rintro ⟨hA, hB⟩ x y
    obtain ⟨p, hp⟩ : ∃ p, p = x + τ x := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = x - τ x := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = y + τ y := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = y - τ y := ⟨_, rfl⟩
    have cp : ∀ z, p * z = z * p := fun z => hA p z (by rw [hp, map_add, hτ, add_comm])
    have cq : ∀ z, q * z = z * q := fun z => hA q z (by rw [hq, map_add, hτ, add_comm])
    have am : τ m = -m := by rw [hm, map_sub, hτ, neg_sub]
    have an : τ n = -n := by rw [hn, map_sub, hτ, neg_sub]
    have hmn : n * m = -(m * n) := by rw [hB m n am an, neg_neg]
    have ex : x + x = p + m := by rw [hp, hm]; abel
    have ey : y + y = q + n := by rw [hq, hn]; abel
    rw [← hm, ← hn]
    apply hinj
    show (x * y - y * x + (x * y - y * x)) + (x * y - y * x + (x * y - y * x)) = m * n + m * n
    calc (x * y - y * x + (x * y - y * x)) + (x * y - y * x + (x * y - y * x))
        = (x + x) * (y + y) - (y + y) * (x + x) := by noncomm_ring
      _ = (p + m) * (q + n) - (q + n) * (p + m) := by rw [ex, ey]
      _ = (p * q - q * p) + (p * n - n * p) + (m * q - q * m) + (m * n - n * m) := by noncomm_ring
      _ = m * n + m * n := by
          rw [cp q, cp n, cq m, sub_self, sub_self, sub_self, zero_add, zero_add, zero_add, hmn, sub_neg_eq_add]
  · intro h
    constructor
    · intro x y hx
      have e := h x y
      rw [hx, sub_self, zero_mul] at e
      have := hinj (a₁ := x * y - y * x) (a₂ := 0) (by show x * y - y * x + (x * y - y * x) = 0 + 0; rw [e, add_zero])
      exact sub_eq_zero.1 this
    · intro x y hx hy
      have e := h x y
      rw [hx, hy, sub_neg_eq_add, sub_neg_eq_add] at e
      have e' : x * y - y * x = x * y + x * y :=
        hinj (a₁ := x * y - y * x) (a₂ := x * y + x * y)
          (by show x * y - y * x + (x * y - y * x) = x * y + x * y + (x * y + x * y); rw [e]; noncomm_ring)
      have e2 : x * y + y * x = 0 := by
        calc x * y + y * x = (x * y + x * y) - (x * y - y * x) := by abel
          _ = (x * y + x * y) - (x * y + x * y) := by rw [e']
          _ = 0 := sub_self _
      exact eq_neg_of_add_eq_zero_left e2
