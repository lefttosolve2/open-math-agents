import Research.SophieGermainCoverFoundation

namespace SophieCoveringHigher
set_option maxRecDepth 32768

private theorem gcdBatchD0 : ([153006, 156827, 160678, 164541] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD4 : ([168452, 172471, 176544, 180755] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD8 : ([185026, 189375, 193748, 198139] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD12 : ([202548, 207029, 211762, 216555] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD16 : ([221426, 226345, 231288, 236291] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD20 : ([241330, 246381, 251462, 256633] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD24 : ([261864, 267143, 272446, 277779] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
private theorem gcdBatchD28 : ([283178, 288619, 294120, 299759] : List ℕ).all (gcdRow offsets commonMultiple) = true := by decide +kernel
theorem gcdBatchD : ([153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759] : List ℕ).all (gcdRow offsets commonMultiple) = true := by
  calc _ = ([153006, 156827, 160678, 164541] ++ [168452, 172471, 176544, 180755] ++ [185026, 189375, 193748, 198139] ++ [202548, 207029, 211762, 216555] ++ [221426, 226345, 231288, 236291] ++ [241330, 246381, 251462, 256633] ++ [261864, 267143, 272446, 277779] ++ [283178, 288619, 294120, 299759] : List ℕ).all (gcdRow offsets commonMultiple) := congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple)) (by decide +kernel)
       _ = true := by simp only [List.all_append, gcdBatchD0, gcdBatchD4, gcdBatchD8, gcdBatchD12, gcdBatchD16, gcdBatchD20, gcdBatchD24, gcdBatchD28, Bool.true_and]

private theorem residueBatchD0 : ([853, 857] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD2 : ([863, 881] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD4 : ([907, 919] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD6 : ([997, 1117] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD8 : ([1123, 1151] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD10 : ([1153, 1171] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD12 : ([1187, 1217] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD14 : ([1237, 1291] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD16 : ([1303, 1307] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD18 : ([1423, 1427] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD20 : ([1429, 1453] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD22 : ([1459, 1487] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD24 : ([1549, 1559] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD26 : ([1583, 1619] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD28 : ([1627, 1699] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD30 : ([1709, 1871] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD32 : ([2053, 2203] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD34 : ([2267, 2341] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD36 : ([2357, 2371] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD38 : ([2393, 2617] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD40 : ([2707, 2713] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD42 : ([2753, 3457] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD44 : ([3581, 3931] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD46 : ([4027, 4423] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
private theorem residueBatchD48 : ([6551, 6991] : List ℕ).all (checkPrime offsets) = true := by decide +kernel
theorem residueBatchD : ([853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991] : List ℕ).all (checkPrime offsets) = true := by
  calc _ = ([853, 857] ++ [863, 881] ++ [907, 919] ++ [997, 1117] ++ [1123, 1151] ++ [1153, 1171] ++ [1187, 1217] ++ [1237, 1291] ++ [1303, 1307] ++ [1423, 1427] ++ [1429, 1453] ++ [1459, 1487] ++ [1549, 1559] ++ [1583, 1619] ++ [1627, 1699] ++ [1709, 1871] ++ [2053, 2203] ++ [2267, 2341] ++ [2357, 2371] ++ [2393, 2617] ++ [2707, 2713] ++ [2753, 3457] ++ [3581, 3931] ++ [4027, 4423] ++ [6551, 6991] : List ℕ).all (checkPrime offsets) := congrArg (fun L : List ℕ => L.all (checkPrime offsets)) (by decide +kernel)
       _ = true := by simp only [List.all_append, residueBatchD0, residueBatchD2, residueBatchD4, residueBatchD6, residueBatchD8, residueBatchD10, residueBatchD12, residueBatchD14, residueBatchD16, residueBatchD18, residueBatchD20, residueBatchD22, residueBatchD24, residueBatchD26, residueBatchD28, residueBatchD30, residueBatchD32, residueBatchD34, residueBatchD36, residueBatchD38, residueBatchD40, residueBatchD42, residueBatchD44, residueBatchD46, residueBatchD48, Bool.true_and]

end SophieCoveringHigher
