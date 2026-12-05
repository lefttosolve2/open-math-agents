import OMAStatements.S_mo_320840
import Mathlib

/-!
The simple reflection `s` with the same index `i` as the orbit is an involution preserving the
orbit, with `(s x) i = - x i` and `(s x) j = x j - x i * A i j`. Reindexing the sum of
`x i * x j` by `s` gives `S₁ = - S₁ + A i j * S₂`, and `S₂ ≥ 1` thanks to the starting point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A hA O hO i j
  let s := OMA.S_mo_320840.simpleReflection A i
  have ha : ∀ x, s x i = - x i := by
    intro x
    change x i - x i * A i i = - x i
    rw [hA i]
    ring
  have hb : ∀ x, s (s x) = x := by
    intro x
    funext k
    change s x k - s x i * A i k = x k
    rw [ha x]
    change x k - x i * A i k - (- x i) * A i k = x k
    ring
  have hmem : ∀ x, x ∈ O i ↔ x ∈ OMA.S_mo_320840.orbit A i := by
    intro x
    rw [← Finset.mem_coe, hO i]
  have hc : ∀ x ∈ O i, s x ∈ O i := by
    intro x hx
    rw [hmem] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have he : (Pi.single i 1 : Fin n → ℚ) ∈ O i := by
    rw [hmem]
    exact Relation.ReflTransGen.refl
  have h1 : ∑ x ∈ O i, s x i * s x j = ∑ x ∈ O i, x i * x j :=
    Finset.sum_nbij' s s hc hc (fun x _ => hb x) (fun x _ => hb x) (fun x _ => rfl)
  have h2 : ∑ x ∈ O i, s x i * s x j
      = - ∑ x ∈ O i, x i * x j + A i j * ∑ x ∈ O i, (x i)^2 := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ha x]
    change - x i * (x j - x i * A i j) = _
    ring
  have h3 : (1 : ℚ) ≤ ∑ x ∈ O i, (x i)^2 := by
    have := Finset.single_le_sum (f := fun x : Fin n → ℚ => (x i)^2)
      (fun x _ => sq_nonneg (x i)) he
    simpa using this
  have hS : ∑ x ∈ O i, (x i)^2 ≠ 0 := by linarith
  rw [eq_div_iff hS]
  linarith
