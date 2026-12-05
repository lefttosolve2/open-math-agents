import OMAStatements.S_mo_127241
import Mathlib

/-!
Formalized second incompleteness argument. From the fixed point `g ↔ (□g → ⊥)`: necessitation and
distribution give `□g → □(□g → ⊥)` and then `□g → (□□g → □⊥)`; with `□g → □□g` this is `□g → □⊥`. If
`□⊥ → ⊥` is provable then `□g → ⊥` is, hence `g`, hence `□g`, hence `⊥`. The converse is ex falso.
-/

theorem OMA.solution : type_of% @OMA.S_mo_127241.main := by
  intro F P arr bot box mp k s efq nec dist four hg
  obtain ⟨g, h1, h2⟩ := hg
  have comp : ∀ a b c, P (arr a b) → P (arr b c) → P (arr a c) := fun a b c hab hbc =>
    mp _ _ (mp _ _ (s a b c) (mp _ _ (k (arr b c) a) hbc)) hab
  constructor
  · intro hcon
    have A : P (arr (box g) (box (arr (box g) bot))) :=
      mp _ _ (dist g (arr (box g) bot)) (nec _ h1)
    have B : P (arr (box g) (arr (box (box g)) (box bot))) := comp _ _ _ A (dist (box g) bot)
    have Cc : P (arr (box g) (box bot)) :=
      mp _ _ (mp _ _ (s (box g) (box (box g)) (box bot)) B) (four g)
    have Dd : P (arr (box g) bot) := comp _ _ _ Cc hcon
    have hG : P g := mp _ _ h2 Dd
    exact mp _ _ Dd (nec _ hG)
  · intro hbot
    exact mp _ _ (efq (arr (box bot) bot)) hbot
