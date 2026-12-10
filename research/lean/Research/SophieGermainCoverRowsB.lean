import Research.SophieGermainCoverFoundation

namespace SophieCoveringHigher
set_option maxRecDepth 32768

private theorem gcdBatchB0 : ([9766, 10527, 11336, 12247] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB4 : ([13200, 14213, 15232, 16263] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB8 : ([17312, 18415, 19638, 20867] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB12 : ([22156, 23565, 25004, 26455] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB16 : ([27936, 29435, 30946, 32505] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB20 : ([34088, 35689, 37422, 39233] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB24 : ([41122, 43023, 44954, 46927] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchB28 : ([48930, 50969, 53032, 55101] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
theorem gcdBatchB : ([9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101] : List ℕ).all (gcdRow offsets commonMultiple) = true := by
  calc _ = ([9766, 10527, 11336, 12247] ++ [13200, 14213, 15232, 16263] ++ [17312, 18415, 19638, 20867] ++ [22156, 23565, 25004, 26455] ++ [27936, 29435, 30946, 32505] ++ [34088, 35689, 37422, 39233] ++ [41122, 43023, 44954, 46927] ++ [48930, 50969, 53032, 55101] : List ℕ).all (gcdRow offsets commonMultiple) := congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple)) (by decide +kernel)
       _ = true := by simp only [List.all_append, gcdBatchB0, gcdBatchB4, gcdBatchB8, gcdBatchB12, gcdBatchB16, gcdBatchB20, gcdBatchB24, gcdBatchB28, Bool.true_and]

private theorem residueBatchB0 : ([41, 41] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB2 : ([43, 43] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB4 : ([47, 47] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB6 : ([53, 59] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB8 : ([59, 61] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB10 : ([67, 67] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB12 : ([71, 73] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB14 : ([79, 83] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB16 : ([89, 97] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB18 : ([101, 103] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB20 : ([107, 109] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB22 : ([113, 127] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB24 : ([131, 137] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB26 : ([139, 149] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB28 : ([151, 157] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB30 : ([163, 167] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB32 : ([173, 179] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB34 : ([181, 191] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB36 : ([193, 197] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB38 : ([199, 211] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB40 : ([223, 227] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB42 : ([229, 233] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB44 : ([239, 241] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB46 : ([251, 257] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchB48 : ([263, 269] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
theorem residueBatchB : ([41, 41, 43, 43, 47, 47, 53, 59, 59, 61, 67, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] : List ℕ).all (checkPrime offsets) = true := by
  calc _ = ([41, 41] ++ [43, 43] ++ [47, 47] ++ [53, 59] ++ [59, 61] ++ [67, 67] ++ [71, 73] ++ [79, 83] ++ [89, 97] ++ [101, 103] ++ [107, 109] ++ [113, 127] ++ [131, 137] ++ [139, 149] ++ [151, 157] ++ [163, 167] ++ [173, 179] ++ [181, 191] ++ [193, 197] ++ [199, 211] ++ [223, 227] ++ [229, 233] ++ [239, 241] ++ [251, 257] ++ [263, 269] : List ℕ).all (checkPrime offsets) := congrArg (fun L : List ℕ => L.all (checkPrime offsets)) (by decide +kernel)
       _ = true := by simp only [List.all_append, residueBatchB0, residueBatchB2, residueBatchB4, residueBatchB6, residueBatchB8, residueBatchB10, residueBatchB12, residueBatchB14, residueBatchB16, residueBatchB18, residueBatchB20, residueBatchB22, residueBatchB24, residueBatchB26, residueBatchB28, residueBatchB30, residueBatchB32, residueBatchB34, residueBatchB36, residueBatchB38, residueBatchB40, residueBatchB42, residueBatchB44, residueBatchB46, residueBatchB48, Bool.true_and]

end SophieCoveringHigher
