import OMAStatements.S_mo_59650
import Mathlib

open OMA.S_mo_59650 in
theorem OMA.solution : type_of% @OMA.S_mo_59650.main := by
  refine ⟨Matrix.of fun i j => if Nat.testBit ([9, 84, 2, 8, 80, 32, 64, 128, 2304, 21504, 512, 2048,
    20480, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152].getD i.val 0) j.val
    then 1 else 0, ?_, ?_⟩
  · apply Matrix.isUnit_det_of_right_inverse (B := Matrix.of fun i j =>
      if Nat.testBit ([9, 4, 18, 8, 80, 32, 64, 128, 2304, 1024, 4608, 2048, 20480, 8192, 16384,
        32768, 65536, 131072, 262144, 524288, 1048576, 2097152].getD i.val 0) j.val then 1 else 0)
    decide +kernel
  · decide +kernel
