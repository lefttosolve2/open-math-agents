import OMAStatements.S_mo_376294
import Mathlib

/-!
Put `m • l = br m (f l) * l`. The first axiom gives `f (m • l) = m * f l * m⁻¹`. Writing
`x * m = m * (m⁻¹ * x * m)` in the fourth axiom gives
`br (x * m) y = br x (m * y * m⁻¹) * br m y`, which says `(m * m') • l = m • (m' • l)`, and the
fourth axiom at `1, 1` gives `br 1 c = 1`, so `1 • l = l`. With antisymmetry the fourth axiom also
expands `br a (b * c)`, and comparing the two expansions of `br (f l * m) (f l')` shows that
`l ↦ m • l` is multiplicative. Hence every `m` acts by an automorphism, with inverse `m⁻¹`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_376294.main := by
  intro L M _ _ f br h1 h2 h3 h4
  have hf : ∀ m l, f (br m (f l) * l) = m * f l * m⁻¹ := by
    intro m l
    rw [map_mul, h1]
    group
  have h5 : ∀ x m y, br (x * m) y = br x (m * y * m⁻¹) * br m y := by
    intro x m y
    have e := h4 m (m⁻¹ * x * m) y
    rw [show m * (m⁻¹ * x * m) = x * m by group, show x * m * m⁻¹ = x by group] at e
    exact e
  have h6 : ∀ a b c, br a (b * c) = br a b * br (b * a * b⁻¹) (b * c * b⁻¹) := by
    intro a b c
    rw [h3 (b * c) a, h4 b c a, mul_inv_rev, ← h3 b a, ← h3 (b * c * b⁻¹) (b * a * b⁻¹)]
  have h7 : ∀ c, br 1 c = 1 := by
    intro c
    have e := h4 1 1 c
    simp at e
    exact e
  have hmul : ∀ m l l',
      br m (f (l * l')) * (l * l') = br m (f l) * l * (br m (f l') * l') := by
    intro m l l'
    have e1 := h4 (f l) m (f l')
    rw [h5 (f l) m (f l'), ← hf m l', h2 l (br m (f l') * l'), h2 l l'] at e1
    rw [map_mul, h6, eq_mul_inv_of_mul_eq e1.symm]
    group
  have hcomp : ∀ m m' l,
      br (m * m') (f l) * l = br m (f (br m' (f l) * l)) * (br m' (f l) * l) := by
    intro m m' l
    rw [hf, h5, mul_assoc]
  have hone : ∀ l, br 1 (f l) * l = l := by
    intro l
    rw [h7, one_mul]
  refine ⟨{ toFun := fun m =>
              { toFun := fun l => br m (f l) * l
                invFun := fun l => br m⁻¹ (f l) * l
                left_inv := fun l => by
                  show br m⁻¹ (f (br m (f l) * l)) * (br m (f l) * l) = l
                  rw [← hcomp, inv_mul_cancel, hone]
                right_inv := fun l => by
                  show br m (f (br m⁻¹ (f l) * l)) * (br m⁻¹ (f l) * l) = l
                  rw [← hcomp, mul_inv_cancel, hone]
                map_mul' := fun l l' => hmul m l l' }
            map_one' := by
              ext l
              exact hone l
            map_mul' := fun m m' => by
              ext l
              exact hcomp m m' l }, fun m l => rfl, fun m l => hf m l, fun l l' => ?_⟩
  show br (f l) (f l') * l' = l * l' * l⁻¹
  rw [h2]
  group
