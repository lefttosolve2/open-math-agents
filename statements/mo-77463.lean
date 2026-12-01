import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Fourier inversion of ordinary and columnwise Kronecker products

Source: https://mathoverflow.net/questions/77463
Credit: @pq321

Rows index signal components and columns index frequencies. The full product
has two frequency coordinates; the columnwise product retains their diagonal.
All signals have common positive period N, with the counting-measure DFT.
-/

namespace OMA.S_mo_77463

variable {N : ℕ} [NeZero N]

noncomputable def spectrum {I : Type*} (a : Matrix I (ZMod N) ℂ) :
    Matrix I (ZMod N) ℂ := fun i => ZMod.dft (a i)

noncomputable def inversePair (F : ZMod N × ZMod N → ℂ) (s t : ZMod N) : ℂ :=
  ZMod.dft.symm (fun p => ZMod.dft.symm (fun q => F (p,q)) t) s

def columnwise {I J K : Type*} (A : Matrix I K ℂ) (B : Matrix J K ℂ) :
    Matrix (I × J) K ℂ := fun ij k => A ij.1 k * B ij.2 k

def circular (a b : ZMod N → ℂ) (t : ZMod N) : ℂ :=
  ∑ s, a s * b (t-s)

theorem main (I J : Type*) (a : Matrix I (ZMod N) ℂ) (b : Matrix J (ZMod N) ℂ) :
    (∀ i j s t, inversePair ((Matrix.kronecker (spectrum a) (spectrum b)) (i,j)) s t =
      a i s * b j t) ∧
    (∀ i j, ZMod.dft.symm ((columnwise (spectrum a) (spectrum b)) (i,j)) =
      circular (a i) (b j)) := by
  sorry

end OMA.S_mo_77463
