import OMAStatements.S_mo_59650
import Mathlib

/-!
Modulo 2 the form is the orthogonal sum of two copies of the `E8` form and three hyperbolic
planes, and the `E8` form is alternating and nondegenerate modulo 2. A symplectic basis of it
gives the change of basis on each `E8` block; the three hyperbolic planes are kept. Every matrix
is written as a list of rows, each row being the number whose binary digits are its entries. The
proof checks by computation that the matrix `P` has a left inverse, that the form times `P` is
the matrix `M`, and that the transpose of `P` times `M` is the sum of 11 hyperbolic planes.
-/

theorem OMA.solution : type_of% @OMA.S_mo_59650.main := by
  have key : ∀ F : List ℕ → Matrix (Fin 22) (Fin 22) (ZMod 2),
      F = (fun L => Matrix.of fun i j : Fin 22 =>
        if Nat.testBit (L.getD i.val 0) j.val then (1 : ZMod 2) else 0) →
      OMA.S_mo_59650.K3form.map (Int.cast : ℤ → ZMod 2) =
        F [4, 8, 9, 22, 40, 80, 160, 64, 1024, 2048, 2304, 5632, 10240, 20480, 40960, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] ∧
      OMA.S_mo_59650.elevenH.map (Int.cast : ℤ → ZMod 2) =
        F [2, 1, 8, 4, 32, 16, 128, 64, 512, 256, 2048, 1024, 8192, 4096, 32768, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] ∧
      F [9, 4, 18, 8, 80, 32, 64, 128, 2304, 1024, 4608, 2048, 20480, 8192, 16384, 32768,
          65536, 131072, 262144, 524288, 1048576, 2097152] *
        F [9, 84, 2, 8, 80, 32, 64, 128, 2304, 21504, 512, 2048, 20480, 8192, 16384, 32768,
          65536, 131072, 262144, 524288, 1048576, 2097152] = 1 ∧
      F [4, 8, 9, 22, 40, 80, 160, 64, 1024, 2048, 2304, 5632, 10240, 20480, 40960, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] *
        F [9, 84, 2, 8, 80, 32, 64, 128, 2304, 21504, 512, 2048, 20480, 8192, 16384, 32768,
          65536, 131072, 262144, 524288, 1048576, 2097152] =
        F [2, 8, 1, 6, 40, 16, 160, 64, 512, 2048, 256, 1536, 10240, 4096, 40960, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] ∧
      (F [9, 84, 2, 8, 80, 32, 64, 128, 2304, 21504, 512, 2048, 20480, 8192, 16384, 32768,
          65536, 131072, 262144, 524288, 1048576, 2097152]).transpose *
        F [2, 8, 1, 6, 40, 16, 160, 64, 512, 2048, 256, 1536, 10240, 4096, 40960, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] =
        F [2, 1, 8, 4, 32, 16, 128, 64, 512, 256, 2048, 1024, 8192, 4096, 32768, 16384,
          131072, 65536, 524288, 262144, 2097152, 1048576] := by
    intro F hF
    subst hF
    decide +kernel
  obtain ⟨hK, hE, hQ, hM, hT⟩ := key _ rfl
  refine ⟨_, Matrix.isUnit_det_of_left_inverse hQ, ?_⟩
  rw [hK, hE, Matrix.mul_assoc, hM, hT]
