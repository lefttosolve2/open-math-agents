import Mathlib

/-!
# Index of the Fredholm operator

Source: https://mathoverflow.net/questions/350950
Credit: @marcusbuffett

For a lift preserving the first summand, the index changes by the index
of the induced operator on the quotient. This includes off-diagonal
coupling and applies to spaces of sections without requiring the spaces
themselves to be finite dimensional.
-/

namespace OMA.S_mo_350950

open LinearMap

def liftMap {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] X) (b : Y →ₗ[k] X)
    (g : Y →ₗ[k] Y) : (X × Y) →ₗ[k] (X × Y) :=
  (f.comp (fst k X Y) + b.comp (snd k X Y)).prod (g.comp (snd k X Y))

noncomputable def index {k X : Type*} [Field k] [AddCommGroup X] [Module k X]
    (f : X →ₗ[k] X) : ℤ := Module.finrank k f.ker - (Module.finrank k (X ⧸ f.range) : ℤ)

theorem main :
    ∀ (k X Y : Type) [Field k] [AddCommGroup X] [Module k X]
      [AddCommGroup Y] [Module k Y] (f : X →ₗ[k] X) (b : Y →ₗ[k] X) (g : Y →ₗ[k] Y),
      let d := liftMap f b g
      ∀ [Module.Finite k f.ker] [Module.Finite k (X ⧸ f.range)]
        [Module.Finite k d.ker] [Module.Finite k ((X × Y) ⧸ d.range)],
        Module.Finite k g.ker ∧ Module.Finite k (Y ⧸ g.range) ∧
          index d = index f + index g := by
  sorry

end OMA.S_mo_350950
