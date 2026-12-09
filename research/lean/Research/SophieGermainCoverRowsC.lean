import Research.SophieGermainCoverFoundation

namespace SophieCoveringHigher
set_option maxRecDepth 32768

private theorem gcdBatchC0 : ([57230, 59371, 61644, 63983] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC4 : ([66334, 68727, 71126, 73585] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC8 : ([76128, 78677, 81370, 84069] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC12 : ([86810, 89563, 92382, 95285] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC16 : ([98224, 101187, 104156, 107179] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC20 : ([110478, 113807, 117166, 120555] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC24 : ([123968, 127417, 130908, 134447] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchC28 : ([138040, 141663, 145424, 149203] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
theorem gcdBatchC : ([57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] : List ℕ).all (gcdRow offsets commonMultiple) = true := by
  calc _ = ([57230, 59371, 61644, 63983] ++ [66334, 68727, 71126, 73585] ++ [76128, 78677, 81370, 84069] ++ [86810, 89563, 92382, 95285] ++ [98224, 101187, 104156, 107179] ++ [110478, 113807, 117166, 120555] ++ [123968, 127417, 130908, 134447] ++ [138040, 141663, 145424, 149203] : List ℕ).all (gcdRow offsets commonMultiple) := congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple)) (by decide +kernel)
       _ = true := by simp only [List.all_append, gcdBatchC0, gcdBatchC4, gcdBatchC8, gcdBatchC12, gcdBatchC16, gcdBatchC20, gcdBatchC24, gcdBatchC28, Bool.true_and]

private theorem residueBatchC0 : ([271, 277] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC2 : ([281, 283] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC4 : ([293, 307] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC6 : ([311, 313] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC8 : ([317, 331] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC10 : ([337, 347] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC12 : ([349, 353] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC14 : ([359, 367] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC16 : ([373, 379] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC18 : ([389, 397] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC20 : ([401, 421] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC22 : ([431, 449] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC24 : ([457, 467] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC26 : ([479, 487] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC28 : ([509, 523] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC30 : ([541, 569] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC32 : ([577, 613] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC34 : ([617, 631] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC36 : ([641, 643] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC38 : ([659, 677] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC40 : ([691, 701] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC42 : ([719, 727] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC44 : ([751, 757] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC46 : ([797, 809] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchC48 : ([821, 839] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
theorem residueBatchC : ([271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] : List ℕ).all (checkPrime offsets) = true := by
  calc _ = ([271, 277] ++ [281, 283] ++ [293, 307] ++ [311, 313] ++ [317, 331] ++ [337, 347] ++ [349, 353] ++ [359, 367] ++ [373, 379] ++ [389, 397] ++ [401, 421] ++ [431, 449] ++ [457, 467] ++ [479, 487] ++ [509, 523] ++ [541, 569] ++ [577, 613] ++ [617, 631] ++ [641, 643] ++ [659, 677] ++ [691, 701] ++ [719, 727] ++ [751, 757] ++ [797, 809] ++ [821, 839] : List ℕ).all (checkPrime offsets) := congrArg (fun L : List ℕ => L.all (checkPrime offsets)) (by decide +kernel)
       _ = true := by simp only [List.all_append, residueBatchC0, residueBatchC2, residueBatchC4, residueBatchC6, residueBatchC8, residueBatchC10, residueBatchC12, residueBatchC14, residueBatchC16, residueBatchC18, residueBatchC20, residueBatchC22, residueBatchC24, residueBatchC26, residueBatchC28, residueBatchC30, residueBatchC32, residueBatchC34, residueBatchC36, residueBatchC38, residueBatchC40, residueBatchC42, residueBatchC44, residueBatchC46, residueBatchC48, Bool.true_and]

end SophieCoveringHigher
