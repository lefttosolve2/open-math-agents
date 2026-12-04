import OMAStatements.S_mo_188717
import Mathlib

/-!
Proof of MathOverflow 188717. Wolfram's axiom is the mirror image of the McCune-Veroff single axiom
Sh-2. The two equational legs Sh-2 => Sh-1 and Sh-1 => Sheffer basis are transcriptions of the
Otter proofs published by McCune, Veroff, Fitelson, Harris, Feist and Wos (Short single axioms for
Boolean algebra, 2002), each Otter step checked here as an explicit rewriting chain. From the
Sheffer basis we derive Huntington's postulates and build a Mathlib `BooleanAlgebra`.
-/

namespace OMA.MO188717


/-- Mirror of Wolfram's axiom (McCune-Veroff Sh-2) implies Sh-1. -/
theorem sh2_sh1 {α : Type} (f : α → α → α)
    (A3 : ∀ x y z : α, f (f (f x (f y x)) x) (f y (f z x)) = y) :
    (∀ x y : α, f x y = f y x) ∧
      (∀ x y z : α, f (f x (f (f y x) x)) (f y (f z x)) = y) := by
  have A5 : ∀ x y z u : α, (f (f (f (f x (f y z)) x) (f x (f y z))) (f (f (f z (f x z)) z) (f u (f x (f y z))))) = (f (f z (f x z)) z) := fun x y z u => ((congrArg (fun q => (f (f (f (f x (f y z)) q) (f x (f y z))) (f (f (f z (f x z)) z) (f u (f x (f y z)))))) ((A3 z x y)).symm)).trans (A3 (f x (f y z)) (f (f z (f x z)) z) u)
  have A7 : ∀ x y z : α, (f (f x (f (f y (f x y)) y)) (f x (f z (f (f y (f x y)) y)))) = x := fun x y z => ((congrArg (fun q => (f (f q (f (f y (f x y)) y)) (f x (f z (f (f y (f x y)) y))))) ((A3 y x (f y (f x y)))).symm)).trans (A3 (f (f y (f x y)) y) x z)
  have A9 : ∀ x y z u : α, (f (f (f (f x (f y z)) (f u (f x (f y z)))) (f x (f y z))) (f u x)) = u := fun x y z u => ((congrArg (fun q => (f (f (f (f x (f y z)) (f u (f x (f y z)))) (f x (f y z))) (f u q))) ((A3 z x y)).symm)).trans (A3 (f x (f y z)) u (f (f z (f x z)) z))
  have A11 : ∀ x y z : α, (f (f (f (f x y) (f (f (f y (f z y)) y) (f x y))) (f x y)) z) = (f (f y (f z y)) y) := fun x y z => ((congrArg (fun q => (f (f (f (f x y) (f (f (f y (f z y)) y) (f x y))) (f x y)) q)) ((A3 y z x)).symm)).trans (A3 (f x y) (f (f y (f z y)) y) z)
  have A13 : ∀ x y z : α, (f (f x (f x (f x (f (f y (f x y)) y)))) (f x (f z (f x (f x (f (f y (f x y)) y)))))) = x := fun x y z => (((congrArg (fun q => (f (f x (f x (f x (f (f y (f x y)) y)))) (f x (f z (f q (f x (f (f y (f x y)) y))))))) ((A7 x y x)).symm)).trans (congrArg (fun q => (f (f x (f q (f x (f (f y (f x y)) y)))) (f x (f z (f (f (f x (f (f y (f x y)) y)) (f x (f x (f (f y (f x y)) y)))) (f x (f (f y (f x y)) y))))))) ((A7 x y x)).symm)).trans (A7 x (f x (f (f y (f x y)) y)) z)
  have A19 : ∀ x y : α, (f (f (f (f x (f y x)) x) (f (f x (f (f (f x (f y x)) x) x)) x)) y) = (f (f x (f y x)) x) := fun x y => ((congrArg (fun q => (f (f (f (f x (f y x)) x) (f (f x (f (f (f x (f y x)) x) x)) x)) q)) ((A3 x y (f x (f (f (f x (f y x)) x) x)))).symm)).trans (A7 (f (f x (f y x)) x) x y)
  have A21 : ∀ x y z : α, (f (f (f (f x y) (f z (f x y))) (f x y)) (f z x)) = z := fun x y z => ((((congrArg (fun q => (f (f (f (f x y) (f z (f x y))) (f x q)) (f z x))) ((A9 x x x y)).symm)).trans (congrArg (fun q => (f (f (f (f x y) (f z (f x q))) (f x (f (f (f (f x (f x x)) (f y (f x (f x x)))) (f x (f x x))) (f y x)))) (f z x))) ((A9 x x x y)).symm)).trans (congrArg (fun q => (f (f (f (f x q) (f z (f x (f (f (f (f x (f x x)) (f y (f x (f x x)))) (f x (f x x))) (f y x))))) (f x (f (f (f (f x (f x x)) (f y (f x (f x x)))) (f x (f x x))) (f y x)))) (f z x))) ((A9 x x x y)).symm)).trans (A9 x (f (f (f x (f x x)) (f y (f x (f x x)))) (f x (f x x))) (f y x) z)
  have A25 : ∀ x y z : α, (f (f (f x (f y x)) x) (f y (f x (f (f z (f x z)) z)))) = y := fun x y z => ((((congrArg (fun q => (f (f (f x (f y x)) q) (f y (f x (f (f z (f x z)) z))))) ((A7 x z x)).symm)).trans (congrArg (fun q => (f (f (f x (f y q)) (f (f x (f (f z (f x z)) z)) (f x (f x (f (f z (f x z)) z))))) (f y (f x (f (f z (f x z)) z))))) ((A7 x z x)).symm)).trans (congrArg (fun q => (f (f (f q (f y (f (f x (f (f z (f x z)) z)) (f x (f x (f (f z (f x z)) z)))))) (f (f x (f (f z (f x z)) z)) (f x (f x (f (f z (f x z)) z))))) (f y (f x (f (f z (f x z)) z))))) ((A7 x z x)).symm)).trans (A9 (f x (f (f z (f x z)) z)) x (f x (f (f z (f x z)) z)) y)
  have A27 : ∀ x y z : α, (f (f (f x (f y x)) x) (f y (f (f z (f x z)) z))) = y := fun x y z => ((((congrArg (fun q => (f (f (f x (f y x)) q) (f y (f (f z (f x z)) z)))) ((A3 z x x)).symm)).trans (congrArg (fun q => (f (f (f x (f y q)) (f (f (f z (f x z)) z) (f x (f x z)))) (f y (f (f z (f x z)) z)))) ((A3 z x x)).symm)).trans (congrArg (fun q => (f (f (f q (f y (f (f (f z (f x z)) z) (f x (f x z))))) (f (f (f z (f x z)) z) (f x (f x z)))) (f y (f (f z (f x z)) z)))) ((A3 z x x)).symm)).trans (A9 (f (f z (f x z)) z) x (f x z) y)
  have A31 : ∀ x y z : α, (f (f (f (f x (f y z)) x) (f x (f y z))) (f (f (f z (f x z)) z) x)) = (f (f z (f x z)) z) := fun x y z => ((congrArg (fun q => (f (f (f (f x (f y z)) q) (f x (f y z))) (f (f (f z (f x z)) z) x))) ((A3 z x y)).symm)).trans (A9 x y z (f (f z (f x z)) z))
  have A33 : ∀ x y : α, (f (f x (f x (f (f y (f x y)) y))) (f x x)) = x := fun x y => ((congrArg (fun q => (f (f q (f x (f (f y (f x y)) y))) (f x x))) ((A7 x y x)).symm)).trans (A9 x (f y (f x y)) y x)
  have A39 : ∀ x y : α, (f (f x (f x (f x (f (f y (f x y)) y)))) (f x x)) = x := fun x y => ((congrArg (fun q => (f (f x (f x (f q (f (f y (f x y)) y)))) (f x x))) ((A3 y x (f y (f x y)))).symm)).trans (A33 x (f (f y (f x y)) y))
  have A41 : ∀ x y : α, (f (f (f x (f (f x (f x (f (f y (f x y)) y))) x)) x) x) = (f x (f x (f (f y (f x y)) y))) := fun x y => ((congrArg (fun q => (f (f (f x (f (f x (f x (f (f y (f x y)) y))) x)) x) q)) ((A33 x y)).symm)).trans (A3 x (f x (f x (f (f y (f x y)) y))) x)
  have A47 : ∀ x y : α, (f x (f (f (f x (f x x)) x) (f y (f x (f x x))))) = (f (f x (f x x)) x) := fun x y => ((congrArg (fun q => (f q (f (f (f x (f x x)) x) (f y (f x (f x x)))))) ((A3 x x x)).symm)).trans (A5 x x x y)
  have A51 : ∀ x y z u : α, (f (f (f (f (f x (f y x)) x) (f z (f (f x (f y x)) x))) (f (f x (f y x)) x)) (f z (f (f (f y (f u x)) y) (f y (f u x))))) = z := fun x y z u => ((((congrArg (fun q => (f (f (f (f (f x (f y x)) x) (f z (f (f x (f y x)) x))) q) (f z (f (f (f y (f u x)) y) (f y (f u x)))))) ((A5 y u x x)).symm)).trans (congrArg (fun q => (f (f (f (f (f x (f y x)) x) (f z q)) (f (f (f (f y (f u x)) y) (f y (f u x))) (f (f (f x (f y x)) x) (f x (f y (f u x)))))) (f z (f (f (f y (f u x)) y) (f y (f u x)))))) ((A5 y u x x)).symm)).trans (congrArg (fun q => (f (f (f q (f z (f (f (f (f y (f u x)) y) (f y (f u x))) (f (f (f x (f y x)) x) (f x (f y (f u x))))))) (f (f (f (f y (f u x)) y) (f y (f u x))) (f (f (f x (f y x)) x) (f x (f y (f u x)))))) (f z (f (f (f y (f u x)) y) (f y (f u x)))))) ((A5 y u x x)).symm)).trans (A21 (f (f (f y (f u x)) y) (f y (f u x))) (f (f (f x (f y x)) x) (f x (f y (f u x)))) z)
  have A53 : ∀ x y : α, (f (f (f (f x x) x) (f x x)) (f (f x (f x (f (f y (f x y)) y))) x)) = (f x (f x (f (f y (f x y)) y))) := fun x y => ((congrArg (fun q => (f (f (f (f x x) q) (f x x)) (f (f x (f x (f (f y (f x y)) y))) x))) ((A33 x y)).symm)).trans (A21 x x (f x (f x (f (f y (f x y)) y))))
  have A59 : ∀ x y : α, (f (f x (f (f y (f x y)) y)) (f x (f y (f x y)))) = x := fun x y => ((congrArg (fun q => (f (f q (f (f y (f x y)) y)) (f x (f y (f x y))))) ((A3 y x (f y (f x y)))).symm)).trans (A21 (f y (f x y)) y x)
  have A67 : ∀ x y z u : α, (f (f (f (f x y) x) (f x y)) (f (f (f (f y z) (f x (f y z))) (f y z)) (f u (f x y)))) = (f (f (f y z) (f x (f y z))) (f y z)) := fun x y z u => ((((congrArg (fun q => (f (f (f (f x y) x) (f x q)) (f (f (f (f y z) (f x (f y z))) (f y z)) (f u (f x y))))) ((A21 z x y)).symm)).trans (congrArg (fun q => (f (f (f (f x q) x) (f x (f (f (f (f z x) (f y (f z x))) (f z x)) (f y z)))) (f (f (f (f y z) (f x (f y z))) (f y z)) (f u (f x y))))) ((A21 z x y)).symm)).trans (congrArg (fun q => (f (f (f (f x (f (f (f (f z x) (f y (f z x))) (f z x)) (f y z))) x) (f x (f (f (f (f z x) (f y (f z x))) (f z x)) (f y z)))) (f (f (f (f y z) (f x (f y z))) (f y z)) (f u (f x q))))) ((A21 z x y)).symm)).trans (A5 x (f (f (f z x) (f y (f z x))) (f z x)) (f y z) u)
  have A69 : ∀ x y z : α, (f (f (f x (f (f (f (f x y) (f z (f x y))) (f x y)) x)) x) z) = (f (f (f x y) (f z (f x y))) (f x y)) := fun x y z => ((congrArg (fun q => (f (f (f x (f (f (f (f x y) (f z (f x y))) (f x y)) x)) x) q)) ((A21 x y z)).symm)).trans (A3 x (f (f (f x y) (f z (f x y))) (f x y)) z)
  have A81 : ∀ x y z : α, (f (f x (f (f y (f x y)) y)) (f x (f (f z (f (f (f y (f x y)) y) z)) z))) = x := fun x y z => ((congrArg (fun q => (f (f q (f (f y (f x y)) y)) (f x (f (f z (f (f (f y (f x y)) y) z)) z)))) ((A3 y x (f y (f x y)))).symm)).trans (A27 (f (f y (f x y)) y) x z)
  have A93 : ∀ x y : α, (f (f x (f x (f x (f x (f x (f (f y (f x y)) y)))))) (f x x)) = x := fun x y => ((congrArg (fun q => (f (f x (f x (f x (f q (f x (f (f y (f x y)) y)))))) (f x x))) ((A7 x y x)).symm)).trans (A39 x (f x (f (f y (f x y)) y)))
  have A109 : ∀ x y : α, (f (f (f (f x (f y x)) (f (f y (f (f x (f y x)) x)) (f x (f y x)))) (f x (f y x))) y) = (f y (f (f x (f y x)) x)) := fun x y => ((congrArg (fun q => (f (f (f (f x (f y x)) (f (f y (f (f x (f y x)) x)) (f x (f y x)))) (f x (f y x))) q)) ((A59 y x)).symm)).trans (A3 (f x (f y x)) (f y (f (f x (f y x)) x)) y)
  have A127 : ∀ x y : α, (f (f (f x (f (f x (f (f y (f x y)) y)) x)) x) x) = (f x (f (f y (f x y)) y)) := fun x y => ((congrArg (fun q => (f (f (f x (f (f x (f (f y (f x y)) y)) x)) x) q)) ((A7 x y (f (f (f y (f x y)) y) (f x (f (f y (f x y)) y))))).symm)).trans (A25 x (f x (f (f y (f x y)) y)) (f (f y (f x y)) y))
  have A129 : ∀ x y : α, (f (f (f x (f (f (f y (f x y)) y) x)) x) x) = (f (f y (f x y)) y) := fun x y => ((congrArg (fun q => (f (f (f x (f (f (f y (f x y)) y) x)) x) q)) ((A3 y x (f y (f x y)))).symm)).trans (A25 x (f (f y (f x y)) y) y)
  have A157 : ∀ x y z : α, (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))))) = y := fun x y z => ((((congrArg (fun q => (f (f (f x (f y q)) x) (f y (f x (f x (f x (f x (f x (f (f z (f x z)) z))))))))) ((A93 x z)).symm)).trans (congrArg (fun q => (f (f (f q (f y (f (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))) (f x x)))) x) (f y (f x (f x (f x (f x (f x (f (f z (f x z)) z))))))))) ((A93 x z)).symm)).trans (congrArg (fun q => (f (f (f (f (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))) (f x x)) (f y (f (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))) (f x x)))) q) (f y (f x (f x (f x (f x (f x (f (f z (f x z)) z))))))))) ((A93 x z)).symm)).trans (A21 (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))) (f x x) y)
  have A191 : ∀ x : α, (f x (f (f (f x (f x x)) x) x)) = (f (f x (f x x)) x) := fun x => ((congrArg (fun q => (f x (f (f (f x (f x x)) x) q))) ((A21 (f x x) x x)).symm)).trans (A47 x (f (f (f (f x x) x) (f x (f (f x x) x))) (f (f x x) x)))
  have A193 : ∀ x : α, (f (f x (f (f x (f x x)) x)) (f (f x (f x x)) x)) = x := fun x => (((congrArg (fun q => (f (f q (f (f x (f x x)) x)) (f (f x (f x x)) x))) ((A3 x x (f x (f x x)))).symm)).trans (congrArg (fun q => (f (f (f (f (f x (f x x)) x) (f x (f (f x (f x x)) x))) (f (f x (f x x)) x)) q)) ((A47 x (f (f x (f x x)) (f (f (f x (f x x)) x) (f x (f x x)))))).symm)).trans (A25 (f (f x (f x x)) x) x (f x (f x x)))
  have A197 : ∀ x y : α, (f (f (f (f (f x (f x x)) x) (f y (f (f x (f x x)) x))) (f (f x (f x x)) x)) (f y x)) = y := fun x y => ((((congrArg (fun q => (f (f (f (f (f x (f x x)) x) (f y q)) (f (f x (f x x)) x)) (f y x))) ((A47 x x)).symm)).trans (congrArg (fun q => (f (f (f q (f y (f x (f (f (f x (f x x)) x) (f x (f x (f x x))))))) (f (f x (f x x)) x)) (f y x))) ((A47 x x)).symm)).trans (congrArg (fun q => (f (f (f (f x (f (f (f x (f x x)) x) (f x (f x (f x x))))) (f y (f x (f (f (f x (f x x)) x) (f x (f x (f x x))))))) q) (f y x))) ((A47 x x)).symm)).trans (A21 x (f (f (f x (f x x)) x) (f x (f x (f x x)))) y)
  have A203 : ∀ x : α, (f (f (f (f x (f x x)) x) x) x) = (f (f x (f x x)) x) := fun x => ((congrArg (fun q => (f (f q x) x)) ((A191 x)).symm)).trans (A129 x x)
  have A235 : ∀ x : α, (f (f (f x (f x x)) x) (f (f x (f x x)) x)) = x := fun x => ((congrArg (fun q => (f (f (f x (f x x)) x) q)) ((A191 x)).symm)).trans (A3 x x (f (f x (f x x)) x))
  have A243 : ∀ x y : α, (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) x)) (f x (f (f y (f (f (f (f x (f x x)) x) x) y)) y))) = x := fun x y => ((congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) q) (f (f (f x (f x x)) x) x)) (f x (f (f y (f (f (f (f x (f x x)) x) x) y)) y)))) ((A191 x)).symm)).trans (A27 (f (f (f x (f x x)) x) x) x y)
  have A245 : ∀ x y : α, (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) x)) (f x (f y (f (f (f x (f x x)) x) x)))) = x := fun x y => ((congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) q) (f (f (f x (f x x)) x) x)) (f x (f y (f (f (f x (f x x)) x) x))))) ((A191 x)).symm)).trans (A3 (f (f (f x (f x x)) x) x) x y)
  have A257 : ∀ x : α, (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) x) = (f (f x (f x x)) x) := fun x => (((congrArg (fun q => (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) q)) ((A3 x x x)).symm)).trans (congrArg (fun q => (f (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f x x))))) ((A235 x)).symm)).trans (A21 (f x (f x x)) x (f (f x (f x x)) x))
  have A259 : ∀ x : α, (f (f x (f (f x (f x x)) x)) (f x x)) = x := fun x => ((congrArg (fun q => (f (f x (f (f x (f x x)) x)) (f x q))) ((A235 x)).symm)).trans (A7 x x (f (f x (f x x)) x))
  have A263 : ∀ x y : α, (f (f (f x (f (f x (f x x)) x)) x) (f (f (f (f x (f x x)) x) x) (f y x))) = (f (f (f x (f x x)) x) x) := fun x y => ((((((congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) x) (f (f q x) (f y x)))) ((A191 x)).symm)).trans (congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) q) (f (f (f x (f (f (f x (f x x)) x) x)) x) (f y x)))) ((A235 x)).symm)).trans (congrArg (fun q => (f (f (f q (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f (f x (f x x)) x))) (f (f (f x (f (f (f x (f x x)) x) x)) x) (f y x)))) ((A235 x)).symm)).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) (f (f x (f x x)) x)) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f (f x (f x x)) x))) (f (f (f x (f (f (f x (f x x)) x) x)) x) (f y q)))) ((A235 x)).symm)).trans (A5 (f (f x (f x x)) x) (f x (f x x)) x y)).trans (congrArg (fun q => (f q x)) (A191 x))
  have A275 : ∀ x : α, (f (f (f (f x x) x) (f x x)) (f (f x (f (f x (f x x)) x)) x)) = (f x (f (f x (f x x)) x)) := fun x => ((congrArg (fun q => (f (f (f (f x x) q) (f x x)) (f (f x (f (f x (f x x)) x)) x))) ((A259 x)).symm)).trans (A21 x x (f x (f (f x (f x x)) x)))
  have A299 : ∀ x y : α, (f (f (f (f x y) (f (f (f y (f (f y (f y y)) y)) y) (f x y))) (f x y)) (f (f (f y (f y y)) y) y)) = (f (f y (f (f y (f y y)) y)) y) := fun x y => (((congrArg (fun q => (f (f (f (f x y) (f (f (f y q) y) (f x y))) (f x y)) (f (f (f y (f y y)) y) y))) ((A203 y)).symm)).trans (A11 x y (f (f (f y (f y y)) y) y))).trans (congrArg (fun q => (f (f y q) y)) (A203 y))
  have A319 : ∀ x : α, (f (f (f x (f (f x (f x x)) x)) (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x))) x) = (f x (f (f x (f x x)) x)) := fun x => (((((congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x))) x)) ((A193 x)).symm)).trans (congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) (f (f (f (f x (f x x)) x) (f (f q (f (f x (f x x)) x)) (f (f x (f x x)) x))) (f (f x (f x x)) x))) x)) ((A3 x x (f x (f x x)))).symm)).trans (congrArg (fun q => (f (f (f q (f (f x (f x x)) x)) (f (f (f (f x (f x x)) x) (f (f (f (f (f x (f x x)) x) (f x (f (f x (f x x)) x))) (f (f x (f x x)) x)) (f (f x (f x x)) x))) (f (f x (f x x)) x))) x)) ((A27 x x x)).symm)).trans (A19 (f (f x (f x x)) x) x)).trans (congrArg (fun q => (f q (f (f x (f x x)) x))) (A3 x x (f x (f x x))))
  have A345 : ∀ x y z : α, (f (f x (f (f (f y z) (f x (f y z))) (f y z))) (f x (f (f (f x y) x) (f x y)))) = x := fun x y z => ((congrArg (fun q => (f (f x (f (f (f y z) (f x (f y z))) (f y z))) (f x (f (f (f x y) q) (f x y))))) ((A21 y z x)).symm)).trans (A81 x (f y z) (f x y))
  have A377 : ∀ x : α, (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) x)) = (f (f x (f x x)) x) := fun x => (((congrArg (fun q => (f (f (f (f (f x (f x x)) x) x) q) (f (f (f x (f x x)) x) x))) ((A191 x)).symm)).trans (congrArg (fun q => (f (f (f q x) (f x (f (f (f x (f x x)) x) x))) (f (f (f x (f x x)) x) x))) ((A191 x)).symm)).trans (A31 x (f (f x (f x x)) x) x)
  have A381 : ∀ x y : α, (f (f (f x (f x x)) x) (f x (f y (f (f (f x (f x x)) x) x)))) = x := fun x y => ((congrArg (fun q => (f q (f x (f y (f (f (f x (f x x)) x) x))))) ((A377 x)).symm)).trans (A245 x y)
  have A383 : ∀ x y : α, (f (f (f x (f x x)) x) (f x (f (f y (f (f (f (f x (f x x)) x) x) y)) y))) = x := fun x y => ((congrArg (fun q => (f q (f x (f (f y (f (f (f (f x (f x x)) x) x) y)) y)))) ((A377 x)).symm)).trans (A243 x y)
  have A387 : ∀ x y : α, (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f y (f (f (f (f x (f x x)) x) x) y)) y)))) = x := fun x y => ((congrArg (fun q => (f (f (f x (f x x)) x) (f x q))) ((A127 (f (f (f x (f x x)) x) x) y)).symm)).trans (A381 x (f (f (f (f (f x (f x x)) x) x) (f (f (f (f (f x (f x x)) x) x) (f (f y (f (f (f (f x (f x x)) x) x) y)) y)) (f (f (f x (f x x)) x) x))) (f (f (f x (f x x)) x) x)))
  have A395 : ∀ x y z : α, (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x (f x (f x (f x (f x (f (f z (f x z)) z)))))))))))) = y := fun x y z => ((congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x (f q (f x (f x (f x (f (f z (f x z)) z))))))))))))) ((A13 x z x)).symm)).trans (A157 x y (f x (f x (f x (f (f z (f x z)) z)))))
  have A425 : ∀ x y : α, (f (f x (f (f (f (f x x) y) (f x (f (f x x) y))) (f (f x x) y))) (f x x)) = x := fun x y => ((congrArg (fun q => (f (f x (f (f (f (f x x) y) (f x (f (f x x) y))) (f (f x x) y))) (f x q))) ((A3 x x x)).symm)).trans (A345 x (f x x) y)
  have A433 : ∀ x y : α, (f (f (f (f x (f x x)) x) (f (f (f x y) (f (f (f x (f x x)) x) (f x y))) (f x y))) x) = (f (f x (f x x)) x) := fun x y => (((((congrArg (fun q => (f (f (f (f x (f x x)) x) (f (f (f x y) (f (f (f x (f x x)) x) (f x y))) (f x y))) q)) ((A235 x)).symm)).trans (congrArg (fun q => (f (f (f (f x (f x x)) x) (f (f (f x y) (f (f (f x (f x x)) x) (f x y))) (f q y))) (f (f (f x (f x x)) x) (f (f x (f x x)) x)))) ((A235 x)).symm)).trans (congrArg (fun q => (f (f (f (f x (f x x)) x) (f (f (f x y) (f (f (f x (f x x)) x) (f q y))) (f (f (f (f x (f x x)) x) (f (f x (f x x)) x)) y))) (f (f (f x (f x x)) x) (f (f x (f x x)) x)))) ((A235 x)).symm)).trans (congrArg (fun q => (f (f (f (f x (f x x)) x) (f (f (f q y) (f (f (f x (f x x)) x) (f (f (f (f x (f x x)) x) (f (f x (f x x)) x)) y))) (f (f (f (f x (f x x)) x) (f (f x (f x x)) x)) y))) (f (f (f x (f x x)) x) (f (f x (f x x)) x)))) ((A235 x)).symm)).trans (A425 (f (f x (f x x)) x) y)
  have A465 : ∀ x : α, (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f x (f (f x (f x x)) x)) x)) = (f x (f (f x (f x x)) x)) := fun x => ((congrArg (fun q => (f (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x)) (f (f x (f (f x (f x x)) x)) x))) ((A193 x)).symm)).trans (A197 x (f x (f (f x (f x x)) x)))
  have A469 : ∀ x : α, (f (f (f x (f (f (f (f x x) x) (f x x)) x)) x) (f x (f (f x (f x x)) x))) = (f (f (f x x) x) (f x x)) := fun x => ((congrArg (fun q => (f (f (f x (f (f (f (f x x) x) (f x x)) x)) x) q)) ((A275 x)).symm)).trans (A3 x (f (f (f x x) x) (f x x)) (f x (f (f x (f x x)) x)))
  have A497 : ∀ x y : α, (f (f (f x (f (f y (f x y)) y)) x) (f (f y (f x y)) y)) = (f (f (f x y) (f (f (f y (f x y)) y) (f x y))) (f x y)) := fun x y => ((congrArg (fun q => (f (f (f x q) x) (f (f y (f x y)) y))) ((A11 x y x)).symm)).trans (A69 x y (f (f y (f x y)) y))
  have A523 : ∀ x : α, (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))) = x := fun x => ((congrArg (fun q => (f (f (f x (f x x)) x) (f x (f q (f (f x (f (f x (f x x)) x)) x))))) ((A263 x (f x (f (f x (f x x)) x)))).symm)).trans (A383 x (f (f x (f (f x (f x x)) x)) x))
  have A531 : ∀ x : α, (f (f (f x x) (f (f (f x (f x x)) x) (f x x))) (f x x)) = (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) := fun x => (((((((A497 x x)).symm).trans (congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) q) (f (f x (f x x)) x))) ((A3 x x x)).symm)).trans (congrArg (fun q => (f (f (f q (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f x x)))) (f (f x (f x x)) x))) ((A3 x x x)).symm)).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) (f x (f x x))) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f x x)))) q)) ((A51 x x (f (f x (f x x)) x) x)).symm)).trans (A67 (f (f x (f x x)) x) (f x (f x x)) x (f (f x (f x x)) x))).trans (congrArg (fun q => (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x))) (A235 x))
  have A541 : ∀ x : α, (f (f (f (f x (f (f x (f x x)) x)) x) (f x (f (f x (f x x)) x))) (f (f (f x (f x x)) x) (f (f (f x x) x) (f x x)))) = (f (f x (f x x)) x) := fun x => ((congrArg (fun q => (f (f (f (f x (f (f x (f x x)) x)) x) (f x (f (f x (f x x)) x))) (f (f (f x (f x x)) x) q))) ((A469 x)).symm)).trans (A5 x (f x (f x x)) x (f (f x (f (f (f (f x x) x) (f x x)) x)) x))
  have A543 : ∀ x : α, (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x))))) = x := fun x => ((congrArg (fun q => (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f q (f (f x (f (f x (f x x)) x)) x)))))) ((A263 x (f x (f (f x (f x x)) x)))).symm)).trans (A387 x (f (f x (f (f x (f x x)) x)) x))
  have A549 : ∀ x : α, (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) = x := fun x => ((((((((((congrArg (fun q => (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x))) ((A235 x)).symm)).trans ((A433 (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x))))).symm).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) (f (f (f x (f x x)) x) (f (f x (f x x)) x))) (f (f x (f x x)) x)) (f (f q (f (f (f (f (f x (f x x)) x) (f (f (f x (f x x)) x) (f (f x (f x x)) x))) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f x (f x x)) x))) (A523 x))).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x)) (f (f x (f (f (f (f (f x (f x x)) x) (f (f (f x (f x x)) x) (f (f x (f x x)) x))) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f x (f x x)) x))) (A235 x))).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f x (f (f (f (f (f x (f x x)) x) q) (f (f x (f x x)) x)) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f x (f x x)) x))) (A235 x))).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f x (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) q)) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f x (f x x)) x))) (A523 x))).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f x q) (f (f (f x (f x x)) x) (f x (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) (f (f x (f x x)) x))) (A257 x))).trans (congrArg (fun q => (f (f (f (f (f (f x (f x x)) x) x) (f (f x (f x x)) x)) (f (f x (f (f x (f x x)) x)) q)) (f (f x (f x x)) x))) (A523 x))).trans (congrArg (fun q => (f q (f (f x (f x x)) x))) (A465 x))).trans (A193 x)
  have A567 : ∀ x : α, (f (f (f x x) (f (f (f x (f x x)) x) (f x x))) (f x x)) = x := fun x => ((A531 x)).trans (A549 x)
  have A575 : ∀ x : α, (f (f (f x (f (f x (f x x)) x)) x) x) = (f x (f (f x (f x x)) x)) := fun x => ((congrArg (fun q => (f (f (f x (f (f x (f x x)) x)) q) x)) ((A549 x)).symm)).trans (A319 x)
  have A583 : ∀ x : α, (f (f x (f x x)) x) = (f x x) := fun x => (((A257 x)).symm).trans (congrArg (fun q => (f q x)) (A549 x))
  have A595 : ∀ x : α, (f (f x x) x) = (f x (f x x)) := fun x => ((((congrArg (fun q => (f q x)) ((A583 x)).symm)).trans (congrArg (fun q => (f (f (f x q) x) x)) ((A583 x)).symm)).trans (A575 x)).trans (congrArg (fun q => (f x q)) (A583 x))
  have A599 : ∀ x : α, (f (f x x) (f x x)) = x := fun x => ((((A583 (f x x))).symm).trans (congrArg (fun q => (f (f (f x x) (f q (f x x))) (f x x))) ((A583 x)).symm)).trans (A567 x)
  have A611 : ∀ x : α, (f (f x (f x x)) (f x x)) = x := fun x => ((((congrArg (fun q => (f (f x (f x x)) q)) ((A583 x)).symm)).trans (congrArg (fun q => (f q (f (f x (f x x)) x))) ((A595 x)).symm)).trans (congrArg (fun q => (f (f q x) (f (f x (f x x)) x))) ((A583 x)).symm)).trans (A549 x)
  have A613 : ∀ x : α, (f (f x x) (f x (f x x))) = x := fun x => ((((((((((congrArg (fun q => (f (f x x) (f x q))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f x (f x x)) q)))) ((A611 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f x (f x x)) (f (f x (f x x)) q))))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f x (f x x)) (f (f x (f x x)) (f (f x q) x)))))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f x (f x x)) (f q (f (f x (f (f x (f x x)) x)) x)))))) ((A595 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f x (f x x)) (f (f q x) (f (f x (f (f x (f x x)) x)) x)))))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f q (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) ((A595 x)).symm)).trans (congrArg (fun q => (f (f x x) (f x (f (f q x) (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) ((A583 x)).symm)).trans (congrArg (fun q => (f q (f x (f (f (f (f x (f x x)) x) x) (f (f (f (f x (f x x)) x) x) (f (f x (f (f x (f x x)) x)) x)))))) ((A583 x)).symm)).trans (A543 x)
  have A615 : ∀ x : α, (f x (f x (f x x))) = (f x x) := fun x => ((((((((((congrArg (fun q => (f x q)) ((A595 x)).symm)).trans (congrArg (fun q => (f x (f (f x x) q))) ((A611 x)).symm)).trans (congrArg (fun q => (f x (f (f x x) (f q (f x x))))) ((A595 x)).symm)).trans (congrArg (fun q => (f x (f q (f (f (f x x) x) (f x x))))) ((A583 x)).symm)).trans (congrArg (fun q => (f q (f (f (f x (f x x)) x) (f (f (f x x) x) (f x x))))) ((A613 x)).symm)).trans (congrArg (fun q => (f (f (f x x) (f x q)) (f (f (f x (f x x)) x) (f (f (f x x) x) (f x x))))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f q (f x (f (f x (f x x)) x))) (f (f (f x (f x x)) x) (f (f (f x x) x) (f x x))))) ((A583 x)).symm)).trans (congrArg (fun q => (f (f (f (f x q) x) (f x (f (f x (f x x)) x))) (f (f (f x (f x x)) x) (f (f (f x x) x) (f x x))))) ((A583 x)).symm)).trans (A541 x)).trans (A583 x)
  have A665 : ∀ x y : α, (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) (f y (f y y))) = (f y y) := fun x y => (((((((congrArg (fun q => (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) q)) ((A595 y)).symm)).trans (congrArg (fun q => (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) (f q y))) ((A583 y)).symm)).trans (congrArg (fun q => (f (f (f (f x y) (f q (f x y))) (f x y)) (f (f (f y (f y y)) y) y))) ((A583 y)).symm)).trans (congrArg (fun q => (f (f (f (f x y) (f (f (f y q) y) (f x y))) (f x y)) (f (f (f y (f y y)) y) y))) ((A583 y)).symm)).trans (A299 x y)).trans (congrArg (fun q => (f (f y q) y)) (A583 y))).trans (A583 y)
  have A743 : ∀ x y : α, (f x (f (f x (f x (f (f y (f x y)) y))) x)) = (f x (f x (f (f y (f x y)) y))) := fun x y => (((congrArg (fun q => (f q (f (f x (f x (f (f y (f x y)) y))) x))) ((A611 x)).symm)).trans (congrArg (fun q => (f (f q (f x x)) (f (f x (f x (f (f y (f x y)) y))) x))) ((A595 x)).symm)).trans (A53 x y)
  have A751 : ∀ x y : α, (f (f (f x (f x (f (f y (f x y)) y))) x) x) = (f x (f x (f (f y (f x y)) y))) := fun x y => ((congrArg (fun q => (f (f q x) x)) ((A743 x y)).symm)).trans (A41 x y)
  have A839 : ∀ x y : α, (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) y) = (f y y) := fun x y => (((congrArg (fun q => (f (f (f (f x y) (f q (f x y))) (f x y)) y)) ((A583 y)).symm)).trans (A11 x y y)).trans (A583 y)
  have A865 : ∀ x y : α, (f (f (f x (f y x)) x) (f y (f x (f x x)))) = y := fun x y => ((((((congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x q)))) ((A615 x)).symm)).trans (congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x (f x (f x q)))))) ((A615 x)).symm)).trans (congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x q)))))))) ((A615 x)).symm)).trans (congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x (f x (f x q)))))))))) ((A615 x)).symm)).trans (congrArg (fun q => (f (f (f x (f y x)) x) (f y (f x (f x (f x (f x (f x (f x (f x (f x (f x q)))))))))))) ((A583 x)).symm)).trans (A395 x y x)
  have A891 : ∀ x y : α, (f (f x x) (f x (f (f y (f x y)) y))) = x := fun x y => ((congrArg (fun q => (f q (f x (f (f y (f x y)) y)))) ((A583 x)).symm)).trans (A27 x x y)
  have A893 : ∀ x y : α, (f (f x x) (f x (f y x))) = x := fun x y => ((congrArg (fun q => (f q (f x (f y x)))) ((A583 x)).symm)).trans (A3 x x y)
  have A1053 : ∀ x y : α, (f (f (f x (f (f y (f x y)) y)) (f x (f (f y (f x y)) y))) x) = (f x (f (f y (f x y)) y)) := fun x y => ((congrArg (fun q => (f (f (f x (f (f y (f x y)) y)) (f x (f (f y (f x y)) y))) q)) ((A7 x y x)).symm)).trans (A893 (f x (f (f y (f x y)) y)) x)
  have A1673 : ∀ x y : α, (f (f (f x y) (f (f y y) (f x y))) (f x y)) = y := fun x y => ((((((A865 y (f (f (f x y) (f (f y y) (f x y))) (f x y)))).symm).trans (congrArg (fun q => (f (f (f y q) y) (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) (f y (f y y))))) (A839 x y))).trans (congrArg (fun q => (f q (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) (f y (f y y))))) (A583 y))).trans (congrArg (fun q => (f (f y y) q)) (A665 x y))).trans (A599 y)
  have A1679 : ∀ x y : α, (f (f x (f x (f (f y (f x y)) y))) x) = (f x (f (f y (f x y)) y)) := fun x y => (((((congrArg (fun q => (f (f x (f x (f (f y (f x y)) y))) q)) ((A891 x y)).symm)).trans (congrArg (fun q => (f (f x q) (f (f x x) (f x (f (f y (f x y)) y))))) ((A1053 x y)).symm)).trans (congrArg (fun q => (f (f x (f (f (f x (f (f y (f x y)) y)) (f x (f (f y (f x y)) y))) q)) (f (f x x) (f x (f (f y (f x y)) y))))) ((A891 x y)).symm)).trans (congrArg (fun q => (f (f q (f (f (f x (f (f y (f x y)) y)) (f x (f (f y (f x y)) y))) (f (f x x) (f x (f (f y (f x y)) y))))) (f (f x x) (f x (f (f y (f x y)) y))))) ((A891 x y)).symm)).trans (A1673 (f x x) (f x (f (f y (f x y)) y)))
  have A1727 : ∀ x y : α, (f (f x (f (f y (f x y)) y)) x) = (f x (f x (f (f y (f x y)) y))) := fun x y => ((congrArg (fun q => (f q x)) ((A1679 x y)).symm)).trans (A751 x y)
  have A1847 : ∀ x y : α, (f (f (f x (f y x)) x) (f y y)) = y := fun x y => (((congrArg (fun q => (f (f (f x (f q x)) x) (f y y))) ((A1673 x y)).symm)).trans (A69 x y (f y y))).trans (A1673 x y)
  have A1849 : ∀ x y : α, (f x (f (f x x) y)) = (f x x) := fun x y => ((congrArg (fun q => (f q (f (f x x) y))) ((A1673 y x)).symm)).trans (A21 y x (f x x))
  have A1935 : ∀ x y : α, (f (f x x) (f x y)) = x := fun x y => (((congrArg (fun q => (f (f x x) (f q y))) ((A599 x)).symm)).trans (A1849 (f x x) y)).trans (A599 x)
  have A2037 : ∀ x y : α, (f (f (f x (f (f (f (f x y) x) (f x y)) x)) x) (f x x)) = (f (f (f x y) x) (f x y)) := fun x y => (((congrArg (fun q => (f (f (f x (f (f (f (f x y) q) (f x y)) x)) x) (f x x))) ((A1935 x y)).symm)).trans (A69 x y (f x x))).trans (congrArg (fun q => (f (f (f x y) q) (f x y))) (A1935 x y))
  have A2097 : ∀ x y : α, (f (f (f (f x y) x) (f x y)) x) = (f x x) := fun x y => (((congrArg (fun q => (f (f (f (f x y) x) (f x y)) q)) ((A1935 x x)).symm)).trans (congrArg (fun q => (f (f (f (f x y) q) (f x y)) (f (f x x) (f x x)))) ((A1935 x y)).symm)).trans (A1847 (f x y) (f x x))
  have A2121 : ∀ x y : α, (f (f (f x y) x) (f x y)) = x := fun x y => (((((A2037 x y)).symm).trans (congrArg (fun q => (f (f (f x q) x) (f x x))) (A2097 x y))).trans (congrArg (fun q => (f q (f x x))) (A583 x))).trans (A1935 x x)
  have A2207 : ∀ x y : α, (f x (f x (f (f y (f x y)) y))) = (f (f y (f x y)) y) := fun x y => (((((A1727 x y)).symm).trans (congrArg (fun q => (f (f x (f (f y (f x y)) y)) q)) ((A1847 y x)).symm)).trans (congrArg (fun q => (f (f q (f (f y (f x y)) y)) (f (f (f y (f x y)) y) (f x x)))) ((A1847 y x)).symm)).trans (A2121 (f (f y (f x y)) y) (f x x))
  have A2217 : ∀ x y : α, (f x (f (f x y) x)) = (f x y) := fun x y => ((congrArg (fun q => (f q (f (f x y) x))) ((A2121 x y)).symm)).trans (A2121 (f x y) x)
  have A2219 : ∀ x y : α, (f x (f (f y x) (f (f x x) (f y x)))) = (f y x) := fun x y => ((congrArg (fun q => (f q (f (f y x) (f (f x x) (f y x))))) ((A1673 y x)).symm)).trans (A2121 (f y x) (f (f x x) (f y x)))
  have A2221 : ∀ x y : α, (f (f x y) (f (f y y) (f x y))) = (f (f x y) y) := fun x y => (((((A2121 (f (f x y) (f (f y y) (f x y))) (f x y))).symm).trans (congrArg (fun q => (f (f (f (f (f x y) (f (f y y) (f x y))) (f x y)) (f (f x y) (f (f y y) (f x y)))) q)) (A1673 x y))).trans (congrArg (fun q => (f (f q (f (f x y) (f (f y y) (f x y)))) y)) (A1673 x y))).trans (congrArg (fun q => (f q y)) (A2219 y x))
  have A2243 : ∀ x y : α, (f (f x (f (f y (f x y)) y)) x) = (f (f y (f x y)) y) := fun x y => ((A1727 x y)).trans (A2207 x y)
  have A2281 : ∀ x y : α, (f x (f (f y x) x)) = (f y x) := fun x y => ((congrArg (fun q => (f x q)) ((A2221 y x)).symm)).trans (A2219 x y)
  have A2307 : ∀ x y : α, (f (f (f x y) y) (f x y)) = y := fun x y => ((congrArg (fun q => (f q (f x y))) ((A2221 x y)).symm)).trans (A1673 x y)
  have A2309 : ∀ x y : α, (f (f (f (f x (f y x)) x) (f (f (f x (f y x)) x) x)) y) = (f (f x (f y x)) x) := fun x y => ((congrArg (fun q => (f (f (f (f x (f y x)) x) (f q x)) y)) ((A2281 x (f x (f y x)))).symm)).trans (A19 x y)
  have A2358 : ∀ x y : α, (f (f (f x y) x) x) = (f x y) := fun x y => (((((((((((congrArg (fun q => (f (f (f x y) x) q)) ((A2121 x y)).symm)).trans (congrArg (fun q => (f (f (f x y) x) (f (f (f x y) q) (f x y)))) ((A2121 x y)).symm)).trans ((A109 (f x y) (f (f x y) x))).symm).trans (congrArg (fun q => (f (f (f (f (f x y) (f (f (f x y) x) (f x y))) (f (f (f (f x y) x) (f (f (f x y) (f (f (f x y) x) (f x y))) (f x y))) (f (f x y) (f (f (f x y) x) (f x y))))) (f (f x y) q)) (f (f x y) x))) (A2121 x y))).trans (congrArg (fun q => (f (f (f (f (f x y) q) (f (f (f (f x y) x) (f (f (f x y) (f (f (f x y) x) (f x y))) (f x y))) (f (f x y) (f (f (f x y) x) (f x y))))) (f (f x y) x)) (f (f x y) x))) (A2121 x y))).trans (congrArg (fun q => (f (f (f (f (f x y) x) (f (f (f (f x y) x) (f (f (f x y) q) (f x y))) (f (f x y) (f (f (f x y) x) (f x y))))) (f (f x y) x)) (f (f x y) x))) (A2121 x y))).trans (congrArg (fun q => (f (f (f (f (f x y) x) (f (f (f (f x y) x) q) (f (f x y) (f (f (f x y) x) (f x y))))) (f (f x y) x)) (f (f x y) x))) (A2121 x y))).trans (congrArg (fun q => (f (f (f (f (f x y) x) (f (f (f (f x y) x) x) (f (f x y) q))) (f (f x y) x)) (f (f x y) x))) (A2121 x y))).trans (congrArg (fun q => (f (f (f (f (f x y) x) q) (f (f x y) x)) (f (f x y) x))) (A2307 (f x y) x))).trans (congrArg (fun q => (f q (f (f x y) x))) (A2307 (f x y) x))).trans (A2217 x y)
  have A2384 : ∀ x y : α, (f (f x (f y x)) x) = (f x y) := fun x y => ((((A2309 x y)).symm).trans (congrArg (fun q => (f (f (f (f x (f y x)) x) q) y)) (A2358 x (f y x)))).trans (congrArg (fun q => (f q y)) (A2121 x (f y x)))
  have A2426 : ∀ x y : α, (f x y) = (f y x) := fun x y => (((((A2384 x y)).symm).trans (congrArg (fun q => (f (f x q) x)) ((A2384 y x)).symm)).trans (A2243 x y)).trans (A2384 y x)
  have A2556 : ∀ x y z : α, (f (f x y) (f y (f z x))) = y := fun x y z => (((congrArg (fun q => (f (f x y) (f y q))) ((A2384 z x)).symm)).trans (congrArg (fun q => (f q (f y (f (f z (f x z)) z)))) ((A2384 x y)).symm)).trans (A27 x y z)
  refine ⟨A2426, fun x y z => ?_⟩
  rw [A2281 x y, A2426 y x]
  exact A2556 x y z

/-- Sh-1 implies Sheffer's basis (McCune-Veroff Otter proof). -/
theorem sh1_sheffer {α : Type} (f : α → α → α)
    (B3 : ∀ x y z : α, f (f x (f (f y x) x)) (f y (f z x)) = y) :
    (∀ x y : α, f x y = f y x) ∧
      (∀ x : α, f (f x x) (f x x) = x) ∧
      (∀ x y : α, f x (f y (f y y)) = f x x) ∧
      (∀ x y z : α, f (f (f x x) y) (f (f z z) y) = f (f y (f x z)) (f y (f x z))) := by
  have B70 : ∀ x y z u : α, (f (f (f x (f y z)) (f x (f x (f y z)))) (f (f z (f (f x z) z)) (f u (f x (f y z))))) = (f z (f (f x z) z)) := fun x y z u => ((congrArg (fun q => (f (f (f x (f y z)) (f q (f x (f y z)))) (f (f z (f (f x z) z)) (f u (f x (f y z)))))) ((B3 z x y)).symm)).trans (B3 (f x (f y z)) (f z (f (f x z) z)) u)
  have B71 : ∀ x y z : α, (f (f (f x y) (f (f (f y (f (f z y) y)) (f x y)) (f x y))) z) = (f y (f (f z y) y)) := fun x y z => ((congrArg (fun q => (f (f (f x y) (f (f (f y (f (f z y) y)) (f x y)) (f x y))) q)) ((B3 y z x)).symm)).trans (B3 (f x y) (f y (f (f z y) y)) z)
  have B72 : ∀ x y z : α, (f (f x (f (f y x) x)) (f y (f z (f (f x z) z)))) = y := fun x y z => ((congrArg (fun q => (f (f x (f (f y x) x)) (f y q))) ((B71 x z x)).symm)).trans (B3 x y (f (f x z) (f (f (f z (f (f x z) z)) (f x z)) (f x z))))
  have B73 : ∀ x y : α, (f x (f (f x (f (f x x) x)) (f y (f x (f (f x x) x))))) = (f x (f (f x x) x)) := fun x y => ((congrArg (fun q => (f q (f (f x (f (f x x) x)) (f y (f x (f (f x x) x)))))) ((B72 x x x)).symm)).trans (B70 x (f x x) x y)
  have B74 : ∀ x : α, (f x (f (f x x) x)) = (f x x) := fun x => (((B73 x x)).symm).trans (congrArg (fun q => (f x q)) (B72 x x x))
  have B75 : ∀ x : α, (f (f x (f (f x x) x)) (f x x)) = x := fun x => ((congrArg (fun q => (f (f x (f (f x x) x)) q)) ((B74 x)).symm)).trans (B3 x x (f x x))
  have B76 : ∀ x y : α, (f (f x x) (f x (f y x))) = x := fun x y => ((congrArg (fun q => (f q (f x (f y x)))) ((B74 x)).symm)).trans (B3 x x y)
  have B77 : ∀ x y : α, (f (f x (f (f (f y y) x) x)) y) = (f y y) := fun x y => ((congrArg (fun q => (f (f x (f (f (f y y) x) x)) q)) ((B76 y (f x y))).symm)).trans (B72 x (f y y) y)
  have B78 : ∀ x y : α, (f (f (f x y) (f (f (f x y) (f x y)) (f x y))) (f (f x y) (f x y))) = (f y (f (f (f (f x y) (f x y)) y) y)) := fun x y => ((congrArg (fun q => (f (f (f x y) (f q (f x y))) (f (f x y) (f x y)))) ((B77 y (f x y))).symm)).trans (B71 x y (f (f x y) (f x y)))
  have B79 : ∀ x y : α, (f x (f (f (f (f y x) (f y x)) x) x)) = (f y x) := fun x y => (((B78 y x)).symm).trans (B75 (f y x))
  have B80 : ∀ x y : α, (f (f x x) (f y x)) = x := fun x y => ((congrArg (fun q => (f (f x x) q)) ((B79 x y)).symm)).trans (B76 x (f (f (f y x) (f y x)) x))
  have B83 : ∀ x y : α, (f x (f y (f x x))) = (f x x) := fun x y => ((congrArg (fun q => (f q (f y (f x x)))) ((B80 x x)).symm)).trans (B80 (f x x) y)
  have B84 : ∀ x y : α, (f (f (f x y) (f x y)) y) = (f x y) := fun x y => ((congrArg (fun q => (f (f (f x y) (f x y)) q)) ((B80 y x)).symm)).trans (B80 (f x y) (f y y))
  have B85 : ∀ x y : α, (f x (f (f y x) x)) = (f y x) := fun x y => ((congrArg (fun q => (f x (f q x))) ((B84 y x)).symm)).trans (B79 x y)
  have B86 : ∀ x y z : α, (f (f x y) (f x (f z y))) = x := fun x y z => ((congrArg (fun q => (f q (f x (f z y)))) ((B85 y x)).symm)).trans (B3 y x z)
  have B88 : ∀ x y z : α, (f (f x (f y z)) (f x z)) = x := fun x y z => ((congrArg (fun q => (f (f x (f y z)) (f x q))) ((B80 z y)).symm)).trans (B86 x (f y z) (f z z))
  have B89 : ∀ x y z : α, (f x (f (f x y) (f z y))) = (f x y) := fun x y z => ((congrArg (fun q => (f q (f (f x y) (f z y)))) ((B86 x y z)).symm)).trans (B88 (f x y) x (f z y))
  have B90 : ∀ x y z : α, (f (f (f x (f y z)) z) x) = (f x (f y z)) := fun x y z => ((congrArg (fun q => (f (f (f x (f y z)) z) q)) ((B88 x y z)).symm)).trans (B86 (f x (f y z)) z x)
  have B91 : ∀ x y : α, (f x (f (f y x) x)) = (f x y) := fun x y => (((B89 x (f (f y x) x) y)).symm).trans (congrArg (fun q => (f x q)) (B3 x y (f y x)))
  have B93 : ∀ x y : α, (f x y) = (f y x) := fun x y => (((B85 y x)).symm).trans (B91 y x)
  have B95 : ∀ x y : α, (f (f x y) (f x x)) = x := fun x y => ((congrArg (fun q => (f q (f x x))) ((B91 x y)).symm)).trans (B88 x (f y x) x)
  have B97 : ∀ x y z : α, (f (f x y) (f y (f z x))) = y := fun x y z => ((congrArg (fun q => (f q (f y (f z x)))) ((B91 x y)).symm)).trans (B3 x y z)
  have B101 : ∀ x y z : α, (f (f x (f y z)) (f z x)) = x := fun x y z => ((congrArg (fun q => (f (f x (f y z)) q)) ((B93 x z)).symm)).trans (B88 x y z)
  have B104 : ∀ x y z : α, (f (f x y) (f y (f x z))) = y := fun x y z => ((congrArg (fun q => (f (f x y) (f y q))) (B93 x z))).trans (B97 x y z)
  have B105 : ∀ x y z : α, (f (f x (f y z)) (f y x)) = x := fun x y z => ((congrArg (fun q => (f (f x q) (f y x))) (B93 y z))).trans (B101 x z y)
  have B106 : ∀ x y z : α, (f (f (f x y) (f x z)) z) = (f x z) := fun x y z => ((congrArg (fun q => (f (f (f x y) (f x z)) q)) ((B104 x z y)).symm)).trans (B97 (f x y) (f x z) z)
  have B108 : ∀ x y z : α, (f x (f y (f x (f y z)))) = (f x (f y z)) := fun x y z => ((congrArg (fun q => (f q (f y (f x (f y z))))) ((B105 x y z)).symm)).trans (B105 (f x (f y z)) y x)
  have B109 : ∀ x y z : α, (f (f x (f y (f x z))) y) = (f y (f x z)) := fun x y z => ((congrArg (fun q => (f (f x (f y (f x z))) q)) ((B105 y x z)).symm)).trans (B104 x (f y (f x z)) y)
  have B110 : ∀ x y z u : α, (f (f x (f y z)) (f x (f u (f y x)))) = (f (f x (f y z)) (f y x)) := fun x y z u => ((congrArg (fun q => (f (f x (f y z)) (f q (f u (f y x))))) ((B105 x y z)).symm)).trans (B89 (f x (f y z)) (f y x) u)
  have B114 : ∀ x y z : α, (f (f x (f y (f x z))) y) = (f y (f z x)) := fun x y z => ((B109 x y z)).trans (congrArg (fun q => (f y q)) ((B93 z x)).symm)
  have B115 : ∀ x y z u : α, (f (f x (f y z)) (f x (f u (f y x)))) = x := fun x y z u => ((B110 x y z u)).trans (B105 x y z)
  have B116 : ∀ x y : α, (f x (f y (f x y))) = (f x x) := fun x y => (((B114 (f x y) x y)).symm).trans (congrArg (fun q => (f q x)) (B86 x y (f x y)))
  have B117 : ∀ x y z : α, (f x (f y z)) = (f x (f z y)) := fun x y z => (((B109 y x z)).symm).trans (B114 y x z)
  have B118 : ∀ x y z : α, (f x (f y (f x (f z (f y x))))) = (f x x) := fun x y z => (((B90 x y (f x (f z (f y x))))).symm).trans (congrArg (fun q => (f q x)) (B115 x y (f x (f z (f y x))) z))
  have B119 : ∀ x y z : α, (f (f x (f y z)) (f (f y x) x)) = (f (f x (f y z)) (f x (f y z))) := fun x y z => ((congrArg (fun q => (f (f x (f y z)) (f (f y x) q))) ((B105 x y z)).symm)).trans (B116 (f x (f y z)) (f y x))
  have B120 : ∀ x y : α, (f (f x (f y x)) y) = (f y y) := fun x y => ((B93 (f x (f y x)) y)).trans (B116 y x)
  have B121 : ∀ x y z : α, (f (f x y) z) = (f z (f y x)) := fun x y z => ((B93 (f x y) z)).trans (B117 z x y)
  have B122 : ∀ x y z : α, (f x (f y (f z (f x y)))) = (f x (f y y)) := fun x y z => (((B108 x y (f z (f x y)))).symm).trans (congrArg (fun q => (f x q)) (B118 y x z))
  have B123 : ∀ x y z : α, (f (f (f x y) y) (f y (f z x))) = (f (f y (f z x)) (f y (f z x))) := fun x y z => ((congrArg (fun q => (f (f (f x y) q) (f y (f z x)))) ((B101 y z x)).symm)).trans (B120 (f x y) (f y (f z x)))
  have B125 : ∀ x y z u : α, (f (f x y) (f z u)) = (f (f u z) (f y x)) := fun x y z u => ((B117 (f x y) z u)).trans (B121 x y (f u z))
  have B126 : ∀ x y z : α, (f x (f y (f (f y x) z))) = (f x (f y y)) := fun x y z => ((congrArg (fun q => (f x (f y q))) (B121 y x z))).trans (B122 x y z)
  have B127 : ∀ x y : α, (f x (f y x)) = (f x (f y y)) := fun x y => ((congrArg (fun q => (f x (f y q))) ((B88 x x y)).symm)).trans (B122 x y (f x (f x y)))
  have B128 : ∀ x y : α, (f (f x y) y) = (f y (f x x)) := fun x y => ((B93 (f x y) y)).trans (B127 y x)
  have B130 : ∀ x y : α, (f x (f y y)) = (f x (f x y)) := fun x y => (((B127 x y)).symm).trans (B117 x y x)
  have B131 : ∀ x y z : α, (f (f x (f y y)) (f x (f z y))) = (f (f x (f z y)) (f x (f z y))) := fun x y z => ((congrArg (fun q => (f q (f x (f z y)))) ((B128 y x)).symm)).trans (B123 y x z)
  have B132 : ∀ x y z : α, (f (f x (f y z)) (f x (f y y))) = (f (f x (f y z)) (f x (f y z))) := fun x y z => ((congrArg (fun q => (f (f x (f y z)) q)) ((B128 y x)).symm)).trans (B119 x y z)
  have B133 : ∀ x y z : α, (f x (f (f y y) (f z (f x (f x y))))) = (f x (f (f y y) (f y y))) := fun x y z => ((congrArg (fun q => (f x (f (f y y) (f z q)))) ((B130 x y)).symm)).trans (B122 x (f y y) z)
  have B134 : ∀ x y z : α, (f (f (f x (f y z)) (f x (f y z))) (f y y)) = (f x (f y y)) := fun x y z => ((congrArg (fun q => (f q (f y y))) ((B132 x y z)).symm)).trans (B106 x (f y z) (f y y))
  have B135 : ∀ x y z : α, (f x (f (f y y) (f z (f x (f x y))))) = (f x y) := fun x y z => ((B133 x y z)).trans (congrArg (fun q => (f x q)) (B95 y y))
  have B136 : ∀ x y z : α, (f (f (f (f x y) (f x y)) (f (f z (f (f x y) z)) (f x y))) (f x x)) = (f (f z (f (f x y) z)) (f x x)) := fun x y z => ((congrArg (fun q => (f (f q (f (f z (f (f x y) z)) (f x y))) (f x x))) ((B120 z (f x y))).symm)).trans (B134 (f z (f (f x y) z)) x y)
  have B137 : ∀ x y z : α, (f (f x (f (f y z) x)) (f y y)) = (f (f y z) (f y y)) := fun x y z => (((B136 y z x)).symm).trans (congrArg (fun q => (f q (f y y))) (B80 (f y z) (f x (f (f y z) x))))
  have B138 : ∀ x y z : α, (f (f x (f (f y z) x)) (f y y)) = y := fun x y z => ((B137 x y z)).trans (B95 y z)
  have B141 : ∀ x y z : α, (f x (f (f y (f (f x z) y)) x)) = (f y (f (f x z) y)) := fun x y z => ((congrArg (fun q => (f q (f (f y (f (f x z) y)) x))) ((B138 y x z)).symm)).trans (B88 (f y (f (f x z) y)) x x)
  have B142 : ∀ x y z : α, (f x (f (f y (f y (f z x))) x)) = (f y (f (f x (f y (f x z))) y)) := fun x y z => ((congrArg (fun q => (f x (f (f y q) x))) ((B114 x y z)).symm)).trans (B141 x y (f y (f x z)))
  have B143 : ∀ x y z : α, (f x (f (f y (f y (f z x))) x)) = (f y (f y (f z x))) := fun x y z => ((B142 x y z)).trans (congrArg (fun q => (f y q)) (B114 x y z))
  have B144 : ∀ x y z u : α, (f x (f y (f z (f z (f u (f y x)))))) = (f x (f y y)) := fun x y z u => ((congrArg (fun q => (f x (f y q))) ((B143 (f y x) z u)).symm)).trans (B126 x y (f (f z (f z (f u (f y x)))) (f y x)))
  have B145 : ∀ x y z : α, (f x (f y (f y (f z (f x y))))) = (f x (f y (f x x))) := fun x y z => (((B108 x y (f y (f z (f x y))))).symm).trans (congrArg (fun q => (f x q)) (B144 y x y z))
  have B146 : ∀ x y z : α, (f x (f y (f y (f z (f x y))))) = (f x x) := fun x y z => ((B145 x y z)).trans (B83 x y)
  have B147 : ∀ x y : α, (f x (f y (f y y))) = (f x x) := fun x y => ((congrArg (fun q => (f x (f y (f y q)))) ((B105 y x x)).symm)).trans (B146 x y (f y (f x x)))
  have B149 : ∀ x y z : α, (f x (f (f (f y (f z x)) (f y (f z x))) (f z z))) = (f x (f y (f z x))) := fun x y z => ((congrArg (fun q => (f x (f (f (f y (f z x)) (f y (f z x))) q))) ((B146 z x y)).symm)).trans (B135 x (f y (f z x)) z)
  have B151 : ∀ x y z : α, (f x (f y (f z z))) = (f x (f y (f z x))) := fun x y z => ((congrArg (fun q => (f x q)) ((B134 y z x)).symm)).trans (B149 x y z)
  have B152 : ∀ x y z : α, (f x (f y (f (f z z) x))) = (f x (f y z)) := fun x y z => (((B151 x y (f z z))).symm).trans (congrArg (fun q => (f x (f y q))) (B95 z z))
  have B155 : ∀ x y z : α, (f (f x (f y y)) (f x (f z (f (f y y) x)))) = (f (f x (f z y)) (f x (f z y))) := fun x y z => ((congrArg (fun q => (f (f x (f y y)) q)) (B152 x z y))).trans (B131 x y z)
  have B156 : ∀ x y z : α, (f (f x (f y y)) (f x (f z (f x (f y y))))) = (f (f x (f z y)) (f x (f z y))) := fun x y z => ((congrArg (fun q => (f (f x (f y y)) (f x (f z q)))) ((B121 y y x)).symm)).trans (B155 x y z)
  have B157 : ∀ x y z : α, (f (f x (f y y)) (f x (f z z))) = (f (f x (f z y)) (f x (f z y))) := fun x y z => ((B151 (f x (f y y)) x z)).trans (B156 x y z)
  have B158 : ∀ x y z : α, (f (f (f x x) y) (f (f z z) y)) = (f (f y (f x z)) (f y (f x z))) := fun x y z => ((B125 (f x x) y (f z z) y)).trans (B157 y z x)
  exact ⟨B93, fun x => B95 x x, B147, B158⟩


theorem huntington {α : Type} (sup inf : α → α → α) (cpl : α → α) (top bot : α)
    (sc : ∀ a b, sup a b = sup b a) (ic : ∀ a b, inf a b = inf b a)
    (sid : ∀ a, sup a bot = a) (iid : ∀ a, inf a top = a)
    (sd : ∀ a b c, sup a (inf b c) = inf (sup a b) (sup a c))
    (idl : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c))
    (sk : ∀ a, sup a (cpl a) = top) (ik : ∀ a, inf a (cpl a) = bot) :
    ∃ B : BooleanAlgebra α, (∀ a b, (letI := B; a ⊓ b) = inf a b) ∧
      (∀ a, (letI := B; aᶜ) = cpl a) := by
  have sidem : ∀ a, sup a a = a := fun a => by
    calc sup a a = inf (sup a a) top := (iid _).symm
      _ = inf (sup a a) (sup a (cpl a)) := by rw [sk]
      _ = sup a (inf a (cpl a)) := (sd _ _ _).symm
      _ = a := by rw [ik, sid]
  have iidem : ∀ a, inf a a = a := fun a => by
    calc inf a a = sup (inf a a) bot := (sid _).symm
      _ = sup (inf a a) (inf a (cpl a)) := by rw [ik]
      _ = inf a (sup a (cpl a)) := (idl _ _ _).symm
      _ = a := by rw [sk, iid]
  have stop : ∀ a, sup a top = top := fun a => by
    calc sup a top = inf (sup a top) top := (iid _).symm
      _ = inf (sup a top) (sup a (cpl a)) := by rw [sk]
      _ = sup a (inf top (cpl a)) := (sd _ _ _).symm
      _ = top := by rw [ic, iid, sk]
  have ibot : ∀ a, inf a bot = bot := fun a => by
    calc inf a bot = sup (inf a bot) bot := (sid _).symm
      _ = sup (inf a bot) (inf a (cpl a)) := by rw [ik]
      _ = inf a (sup bot (cpl a)) := (idl _ _ _).symm
      _ = bot := by rw [sc, sid, ik]
  have sabs : ∀ a b, sup a (inf a b) = a := fun a b => by
    calc sup a (inf a b) = inf (sup a a) (sup a b) := sd _ _ _
      _ = inf a (sup a b) := by rw [sidem]
      _ = sup (inf a a) (inf a b) := idl _ _ _
      _ = sup a (inf a b) := by rw [iidem]
      _ = a := by
        calc sup a (inf a b) = sup (inf a top) (inf a b) := by rw [iid]
          _ = inf a (sup top b) := (idl _ _ _).symm
          _ = a := by rw [sc, stop, iid]
  have iabs : ∀ a b, inf a (sup a b) = a := fun a b => by
    calc inf a (sup a b) = sup (inf a a) (inf a b) := idl _ _ _
      _ = sup a (inf a b) := by rw [iidem]
      _ = a := sabs a b
  -- cancellation laws
  have icancel : ∀ a x y, inf a x = inf a y → inf (cpl a) x = inf (cpl a) y → x = y := by
    intro a x y h1 h2
    calc x = inf x top := (iid _).symm
      _ = inf x (sup a (cpl a)) := by rw [sk]
      _ = sup (inf x a) (inf x (cpl a)) := idl _ _ _
      _ = sup (inf a x) (inf (cpl a) x) := by rw [ic x a, ic x (cpl a)]
      _ = sup (inf a y) (inf (cpl a) y) := by rw [h1, h2]
      _ = sup (inf y a) (inf y (cpl a)) := by rw [ic y a, ic y (cpl a)]
      _ = inf y (sup a (cpl a)) := (idl _ _ _).symm
      _ = y := by rw [sk, iid]
  have scancel : ∀ a x y, sup a x = sup a y → sup (cpl a) x = sup (cpl a) y → x = y := by
    intro a x y h1 h2
    calc x = sup x bot := (sid _).symm
      _ = sup x (inf a (cpl a)) := by rw [ik]
      _ = inf (sup x a) (sup x (cpl a)) := sd _ _ _
      _ = inf (sup a x) (sup (cpl a) x) := by rw [sc x a, sc x (cpl a)]
      _ = inf (sup a y) (sup (cpl a) y) := by rw [h1, h2]
      _ = inf (sup y a) (sup y (cpl a)) := by rw [sc y a, sc y (cpl a)]
      _ = sup y (inf a (cpl a)) := (sd _ _ _).symm
      _ = y := by rw [ik, sid]
  have sassoc : ∀ a b c, sup (sup a b) c = sup a (sup b c) := by
    intro a b c
    apply icancel a
    · rw [idl, idl a a b, iidem, sabs, idl, iidem, sabs]
      first | exact (sabs _ _).symm | exact (iabs _ _).symm | exact sabs _ _ | exact iabs _ _
    · rw [idl, idl (cpl a) a b, ic (cpl a) a, ik, idl (cpl a) a (sup b c), ic (cpl a) a, ik,
        sc bot, sid, sc bot, sid, idl]
  have iassoc : ∀ a b c, inf (inf a b) c = inf a (inf b c) := by
    intro a b c
    apply scancel a
    · rw [sd, sd a a b, sidem, iabs, sd, sidem, iabs]
      first | exact (sabs _ _).symm | exact (iabs _ _).symm | exact sabs _ _ | exact iabs _ _
    · rw [sd, sd (cpl a) a b, sc (cpl a) a, sk, sd (cpl a) a (inf b c), sc (cpl a) a, sk,
        ic top, iid, ic top, iid, sd]
  letI : Max α := ⟨sup⟩
  letI : Min α := ⟨inf⟩
  letI L : Lattice α := Lattice.mk' sc sassoc ic iassoc sabs iabs
  letI D : DistribLattice α := DistribLattice.ofInfSupLe (fun a b c => le_of_eq (idl a b c))
  refine ⟨{ D with
    compl := cpl, top := top, bot := bot
    inf_compl_le_bot := fun x => le_of_eq (ik x)
    top_le_sup_compl := fun x => le_of_eq (sk x).symm
    le_top := fun a => sup_eq_right.mp (stop a)
    bot_le := fun a => sup_eq_right.mp ((sc bot a).trans (sid a))
    sdiff_eq := fun _ _ => rfl
    himp_eq := fun _ _ => rfl }, fun a b => rfl, fun a => rfl⟩

theorem ba_of_sheffer {α : Type} [Nonempty α] (f : α → α → α)
    (comm : ∀ x y, f x y = f y x) (s1 : ∀ x, f (f x x) (f x x) = x)
    (s2 : ∀ x y, f x (f y (f y y)) = f x x)
    (s3 : ∀ x y z, f (f x (f y z)) (f x (f y z)) = f (f (f y y) x) (f (f z z) x)) :
    ∃ B : BooleanAlgebra α, ∀ x y : α, f x y = (letI := B; (x ⊓ y)ᶜ) := by
  obtain ⟨c⟩ := ‹Nonempty α›
  have T : ∀ a b, f a (f a a) = f b (f b b) := by
    intro a b
    have h1 := s2 (f a (f a a)) b
    have h2 := s2 (f b (f b b)) a
    rw [comm (f b (f b b)), h1] at h2
    have h3 : f (f (f a (f a a)) (f a (f a a))) (f (f a (f a a)) (f a (f a a))) =
        f (f (f b (f b b)) (f b (f b b))) (f (f b (f b b)) (f b (f b b))) := by rw [h2]
    rwa [s1, s1] at h3
  obtain ⟨B, hinf, hcpl⟩ := huntington (fun a b => f (f a a) (f b b)) (fun a b => f (f a b) (f a b))
    (fun a => f a a) (f c (f c c)) (f (f c (f c c)) (f c (f c c)))
    (fun a b => comm _ _)
    (fun a b => show f (f a b) (f a b) = f (f b a) (f b a) by rw [comm a b])
    (fun a => show f (f a a) (f (f (f c (f c c)) (f c (f c c))) (f (f c (f c c)) (f c (f c c))))
        = a by rw [s1, s2, s1])
    (fun a => show f (f a (f c (f c c))) (f a (f c (f c c))) = a by rw [s2 a c, s1])
    (fun a b d => show f (f a a) (f (f (f b d) (f b d)) (f (f b d) (f b d))) =
        f (f (f (f a a) (f b b)) (f (f a a) (f d d))) (f (f (f a a) (f b b)) (f (f a a) (f d d))) by
      rw [s1, comm (f a a) (f b b), comm (f a a) (f d d), ← s3, s1])
    (fun a b d => show f (f a (f (f b b) (f d d))) (f a (f (f b b) (f d d))) =
        f (f (f (f a b) (f a b)) (f (f a b) (f a b))) (f (f (f a d) (f a d)) (f (f a d) (f a d))) by
      rw [s3, s1, s1, s1, s1, comm b a, comm d a])
    (fun a => T (f a a) c)
    (fun a => show f (f a (f a a)) (f a (f a a)) = f (f c (f c c)) (f c (f c c)) by rw [T a c])
  refine ⟨B, fun x y => ?_⟩
  calc f x y = f (f (f x y) (f x y)) (f (f x y) (f x y)) := (s1 (f x y)).symm
    _ = _ := by rw [← hinf x y, ← hcpl]

end OMA.MO188717

theorem OMA.solution : type_of% @OMA.S_mo_188717.main := by
  intro α f hW
  obtain ⟨hc, h1⟩ := OMA.MO188717.sh2_sh1 (fun x y => f y x) (fun x y z => hW x z y)
  obtain ⟨-, s1, s2, s3⟩ := OMA.MO188717.sh1_sheffer (fun x y => f y x) h1
  have comm : ∀ x y : α, f x y = f y x := fun x y => (hc y x)
  have s2' : ∀ x y : α, f x (f y (f y y)) = f x x := by
    intro x y
    have h : f (f (f y y) y) x = f x x := s2 x y
    rw [comm (f y y) y, comm (f y (f y y)) x] at h
    exact h
  have s3' : ∀ x y z : α, f (f x (f y z)) (f x (f y z)) = f (f (f y y) x) (f (f z z) x) := by
    intro x y z
    have h : f (f x (f y y)) (f x (f z z)) = f (f (f y z) x) (f (f y z) x) := s3 z x y
    rw [comm x (f y y), comm x (f z z), comm (f y z) x] at h
    exact h.symm
  refine ⟨comm, s1, s2', s3', fun hne => ?_⟩
  exact OMA.MO188717.ba_of_sheffer f comm s1 s2' s3'
