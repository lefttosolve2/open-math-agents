import Research.SophieGermainCoverFoundation

namespace SophieCoveringHigher
set_option maxRecDepth 32768

private theorem gcdBatchA0 : ([2, 5, 10, 21] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA4 : ([44, 73, 114, 167] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA8 : ([250, 339, 452, 583] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA12 : ([756, 935, 1126, 1359] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA16 : ([1598, 1849, 2130, 2423] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA20 : ([2782, 3201, 3632, 4075] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA24 : ([4566, 5075, 5668, 6309] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchA28 : ([6962, 7621, 8304, 9023] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
theorem gcdBatchA : ([2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023] : List ℕ).all (gcdRow offsets commonMultiple) = true := by
  calc _ = ([2, 5, 10, 21] ++ [44, 73, 114, 167] ++ [250, 339, 452, 583] ++ [756, 935, 1126, 1359] ++ [1598, 1849, 2130, 2423] ++ [2782, 3201, 3632, 4075] ++ [4566, 5075, 5668, 6309] ++ [6962, 7621, 8304, 9023] : List ℕ).all (gcdRow offsets commonMultiple) := congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple)) (by decide +kernel)
       _ = true := by simp only [List.all_append, gcdBatchA0, gcdBatchA4, gcdBatchA8, gcdBatchA12, gcdBatchA16, gcdBatchA20, gcdBatchA24, gcdBatchA28, Bool.true_and]

private theorem residueBatchA0 : ([2, 2] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA12 : ([2, 3] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA14 : ([3, 3] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA22 : ([3, 5] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA24 : ([5, 5] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA26 : ([5, 7] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA28 : ([7, 7] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA30 : ([7, 11] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA32 : ([11, 11] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA34 : ([13, 13] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA36 : ([13, 17] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA38 : ([17, 19] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA40 : ([19, 23] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA42 : ([23, 23] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA44 : ([29, 29] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA46 : ([31, 31] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchA48 : ([37, 37] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
theorem residueBatchA : ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37] : List ℕ).all (checkPrime offsets) = true := by
  calc _ = ([2, 2] ++ [2, 2] ++ [2, 2] ++ [2, 2] ++ [2, 2] ++ [2, 2] ++ [2, 3] ++ [3, 3] ++ [3, 3] ++ [3, 3] ++ [3, 3] ++ [3, 5] ++ [5, 5] ++ [5, 7] ++ [7, 7] ++ [7, 11] ++ [11, 11] ++ [13, 13] ++ [13, 17] ++ [17, 19] ++ [19, 23] ++ [23, 23] ++ [29, 29] ++ [31, 31] ++ [37, 37] : List ℕ).all (checkPrime offsets) := congrArg (fun L : List ℕ => L.all (checkPrime offsets)) (by decide +kernel)
       _ = true := by simp only [List.all_append, residueBatchA0, residueBatchA12, residueBatchA14, residueBatchA22, residueBatchA24, residueBatchA26, residueBatchA28, residueBatchA30, residueBatchA32, residueBatchA34, residueBatchA36, residueBatchA38, residueBatchA40, residueBatchA42, residueBatchA44, residueBatchA46, residueBatchA48, Bool.true_and]

end SophieCoveringHigher
