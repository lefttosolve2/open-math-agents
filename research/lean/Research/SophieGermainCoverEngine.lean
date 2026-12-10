import Research.SophieGermainCoverRowsA
import Research.SophieGermainCoverRowsB
import Research.SophieGermainCoverRowsC
import Research.SophieGermainCoverRowsD

namespace SophieCoveringHigher

open Finset

set_option maxRecDepth 32768

private theorem product_ok : factors.prod = commonMultiple := by decide +kernel
private theorem primes_cons {a : ℕ} {L : List ℕ} (ha : a.Prime)
    (hL : ∀ p ∈ L, Nat.Prime p) : ∀ p ∈ a :: L, Nat.Prime p := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · simpa only [h] using ha
  · exact hL p h

private theorem isPrime2 : Nat.Prime 2 := by norm_num
private theorem isPrime3 : Nat.Prime 3 := by norm_num
private theorem isPrime5 : Nat.Prime 5 := by norm_num
private theorem isPrime7 : Nat.Prime 7 := by norm_num
private theorem isPrime11 : Nat.Prime 11 := by norm_num
private theorem isPrime13 : Nat.Prime 13 := by norm_num
private theorem isPrime17 : Nat.Prime 17 := by norm_num
private theorem isPrime19 : Nat.Prime 19 := by norm_num
private theorem isPrime23 : Nat.Prime 23 := by norm_num
private theorem isPrime29 : Nat.Prime 29 := by norm_num
private theorem isPrime31 : Nat.Prime 31 := by norm_num
private theorem isPrime37 : Nat.Prime 37 := by norm_num
private theorem isPrime41 : Nat.Prime 41 := by norm_num
private theorem isPrime43 : Nat.Prime 43 := by norm_num
private theorem isPrime47 : Nat.Prime 47 := by norm_num
private theorem isPrime53 : Nat.Prime 53 := by norm_num
private theorem isPrime59 : Nat.Prime 59 := by norm_num
private theorem isPrime61 : Nat.Prime 61 := by norm_num
private theorem isPrime67 : Nat.Prime 67 := by norm_num
private theorem isPrime71 : Nat.Prime 71 := by norm_num
private theorem isPrime73 : Nat.Prime 73 := by norm_num
private theorem isPrime79 : Nat.Prime 79 := by norm_num
private theorem isPrime83 : Nat.Prime 83 := by norm_num
private theorem isPrime89 : Nat.Prime 89 := by norm_num
private theorem isPrime97 : Nat.Prime 97 := by norm_num
private theorem isPrime101 : Nat.Prime 101 := by norm_num
private theorem isPrime103 : Nat.Prime 103 := by norm_num
private theorem isPrime107 : Nat.Prime 107 := by norm_num
private theorem isPrime109 : Nat.Prime 109 := by norm_num
private theorem isPrime113 : Nat.Prime 113 := by norm_num
private theorem isPrime127 : Nat.Prime 127 := by norm_num
private theorem isPrime131 : Nat.Prime 131 := by norm_num
private theorem isPrime137 : Nat.Prime 137 := by norm_num
private theorem isPrime139 : Nat.Prime 139 := by norm_num
private theorem isPrime149 : Nat.Prime 149 := by norm_num
private theorem isPrime151 : Nat.Prime 151 := by norm_num
private theorem isPrime157 : Nat.Prime 157 := by norm_num
private theorem isPrime163 : Nat.Prime 163 := by norm_num
private theorem isPrime167 : Nat.Prime 167 := by norm_num
private theorem isPrime173 : Nat.Prime 173 := by norm_num
private theorem isPrime179 : Nat.Prime 179 := by norm_num
private theorem isPrime181 : Nat.Prime 181 := by norm_num
private theorem isPrime191 : Nat.Prime 191 := by norm_num
private theorem isPrime193 : Nat.Prime 193 := by norm_num
private theorem isPrime197 : Nat.Prime 197 := by norm_num
private theorem isPrime199 : Nat.Prime 199 := by norm_num
private theorem isPrime211 : Nat.Prime 211 := by norm_num
private theorem isPrime223 : Nat.Prime 223 := by norm_num
private theorem isPrime227 : Nat.Prime 227 := by norm_num
private theorem isPrime229 : Nat.Prime 229 := by norm_num
private theorem isPrime233 : Nat.Prime 233 := by norm_num
private theorem isPrime239 : Nat.Prime 239 := by norm_num
private theorem isPrime241 : Nat.Prime 241 := by norm_num
private theorem isPrime251 : Nat.Prime 251 := by norm_num
private theorem isPrime257 : Nat.Prime 257 := by norm_num
private theorem isPrime263 : Nat.Prime 263 := by norm_num
private theorem isPrime269 : Nat.Prime 269 := by norm_num
private theorem isPrime271 : Nat.Prime 271 := by norm_num
private theorem isPrime277 : Nat.Prime 277 := by norm_num
private theorem isPrime281 : Nat.Prime 281 := by norm_num
private theorem isPrime283 : Nat.Prime 283 := by norm_num
private theorem isPrime293 : Nat.Prime 293 := by norm_num
private theorem isPrime307 : Nat.Prime 307 := by norm_num
private theorem isPrime311 : Nat.Prime 311 := by norm_num
private theorem isPrime313 : Nat.Prime 313 := by norm_num
private theorem isPrime317 : Nat.Prime 317 := by norm_num
private theorem isPrime331 : Nat.Prime 331 := by norm_num
private theorem isPrime337 : Nat.Prime 337 := by norm_num
private theorem isPrime347 : Nat.Prime 347 := by norm_num
private theorem isPrime349 : Nat.Prime 349 := by norm_num
private theorem isPrime353 : Nat.Prime 353 := by norm_num
private theorem isPrime359 : Nat.Prime 359 := by norm_num
private theorem isPrime367 : Nat.Prime 367 := by norm_num
private theorem isPrime373 : Nat.Prime 373 := by norm_num
private theorem isPrime379 : Nat.Prime 379 := by norm_num
private theorem isPrime389 : Nat.Prime 389 := by norm_num
private theorem isPrime397 : Nat.Prime 397 := by norm_num
private theorem isPrime401 : Nat.Prime 401 := by norm_num
private theorem isPrime421 : Nat.Prime 421 := by norm_num
private theorem isPrime431 : Nat.Prime 431 := by norm_num
private theorem isPrime449 : Nat.Prime 449 := by norm_num
private theorem isPrime457 : Nat.Prime 457 := by norm_num
private theorem isPrime467 : Nat.Prime 467 := by norm_num
private theorem isPrime479 : Nat.Prime 479 := by norm_num
private theorem isPrime487 : Nat.Prime 487 := by norm_num
private theorem isPrime509 : Nat.Prime 509 := by norm_num
private theorem isPrime523 : Nat.Prime 523 := by norm_num
private theorem isPrime541 : Nat.Prime 541 := by norm_num
private theorem isPrime569 : Nat.Prime 569 := by norm_num
private theorem isPrime577 : Nat.Prime 577 := by norm_num
private theorem isPrime613 : Nat.Prime 613 := by norm_num
private theorem isPrime617 : Nat.Prime 617 := by norm_num
private theorem isPrime631 : Nat.Prime 631 := by norm_num
private theorem isPrime641 : Nat.Prime 641 := by norm_num
private theorem isPrime643 : Nat.Prime 643 := by norm_num
private theorem isPrime659 : Nat.Prime 659 := by norm_num
private theorem isPrime677 : Nat.Prime 677 := by norm_num
private theorem isPrime691 : Nat.Prime 691 := by norm_num
private theorem isPrime701 : Nat.Prime 701 := by norm_num
private theorem isPrime719 : Nat.Prime 719 := by norm_num
private theorem isPrime727 : Nat.Prime 727 := by norm_num
private theorem isPrime751 : Nat.Prime 751 := by norm_num
private theorem isPrime757 : Nat.Prime 757 := by norm_num
private theorem isPrime797 : Nat.Prime 797 := by norm_num
private theorem isPrime809 : Nat.Prime 809 := by norm_num
private theorem isPrime821 : Nat.Prime 821 := by norm_num
private theorem isPrime839 : Nat.Prime 839 := by norm_num
private theorem isPrime853 : Nat.Prime 853 := by norm_num
private theorem isPrime857 : Nat.Prime 857 := by norm_num
private theorem isPrime863 : Nat.Prime 863 := by norm_num
private theorem isPrime881 : Nat.Prime 881 := by norm_num
private theorem isPrime907 : Nat.Prime 907 := by norm_num
private theorem isPrime919 : Nat.Prime 919 := by norm_num
private theorem isPrime997 : Nat.Prime 997 := by norm_num
private theorem isPrime1117 : Nat.Prime 1117 := by norm_num
private theorem isPrime1123 : Nat.Prime 1123 := by norm_num
private theorem isPrime1151 : Nat.Prime 1151 := by norm_num
private theorem isPrime1153 : Nat.Prime 1153 := by norm_num
private theorem isPrime1171 : Nat.Prime 1171 := by norm_num
private theorem isPrime1187 : Nat.Prime 1187 := by norm_num
private theorem isPrime1217 : Nat.Prime 1217 := by norm_num
private theorem isPrime1237 : Nat.Prime 1237 := by norm_num
private theorem isPrime1291 : Nat.Prime 1291 := by norm_num
private theorem isPrime1303 : Nat.Prime 1303 := by norm_num
private theorem isPrime1307 : Nat.Prime 1307 := by norm_num
private theorem isPrime1423 : Nat.Prime 1423 := by norm_num
private theorem isPrime1427 : Nat.Prime 1427 := by norm_num
private theorem isPrime1429 : Nat.Prime 1429 := by norm_num
private theorem isPrime1453 : Nat.Prime 1453 := by norm_num
private theorem isPrime1459 : Nat.Prime 1459 := by norm_num
private theorem isPrime1487 : Nat.Prime 1487 := by norm_num
private theorem isPrime1549 : Nat.Prime 1549 := by norm_num
private theorem isPrime1559 : Nat.Prime 1559 := by norm_num
private theorem isPrime1583 : Nat.Prime 1583 := by norm_num
private theorem isPrime1619 : Nat.Prime 1619 := by norm_num
private theorem isPrime1627 : Nat.Prime 1627 := by norm_num
private theorem isPrime1699 : Nat.Prime 1699 := by norm_num
private theorem isPrime1709 : Nat.Prime 1709 := by norm_num
private theorem isPrime1871 : Nat.Prime 1871 := by norm_num
private theorem isPrime2053 : Nat.Prime 2053 := by norm_num
private theorem isPrime2203 : Nat.Prime 2203 := by norm_num
private theorem isPrime2267 : Nat.Prime 2267 := by norm_num
private theorem isPrime2341 : Nat.Prime 2341 := by norm_num
private theorem isPrime2357 : Nat.Prime 2357 := by norm_num
private theorem isPrime2371 : Nat.Prime 2371 := by norm_num
private theorem isPrime2393 : Nat.Prime 2393 := by norm_num
private theorem isPrime2617 : Nat.Prime 2617 := by norm_num
private theorem isPrime2707 : Nat.Prime 2707 := by norm_num
private theorem isPrime2713 : Nat.Prime 2713 := by norm_num
private theorem isPrime2753 : Nat.Prime 2753 := by norm_num
private theorem isPrime3457 : Nat.Prime 3457 := by norm_num
private theorem isPrime3581 : Nat.Prime 3581 := by norm_num
private theorem isPrime3931 : Nat.Prime 3931 := by norm_num
private theorem isPrime4027 : Nat.Prime 4027 := by norm_num
private theorem isPrime4423 : Nat.Prime 4423 := by norm_num
private theorem isPrime6551 : Nat.Prime 6551 := by norm_num
private theorem isPrime6991 : Nat.Prime 6991 := by norm_num

private theorem primes_ok : ∀ p ∈ factors, Nat.Prime p :=
  (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime11 (primes_cons isPrime11 (primes_cons isPrime11 (primes_cons isPrime13 (primes_cons isPrime13 (primes_cons isPrime13 (primes_cons isPrime17 (primes_cons isPrime17 (primes_cons isPrime19 (primes_cons isPrime19 (primes_cons isPrime23 (primes_cons isPrime23 (primes_cons isPrime23 (primes_cons isPrime29 (primes_cons isPrime29 (primes_cons isPrime31 (primes_cons isPrime31 (primes_cons isPrime37 (primes_cons isPrime37 (primes_cons isPrime41 (primes_cons isPrime41 (primes_cons isPrime43 (primes_cons isPrime43 (primes_cons isPrime47 (primes_cons isPrime47 (primes_cons isPrime53 (primes_cons isPrime59 (primes_cons isPrime59 (primes_cons isPrime61 (primes_cons isPrime67 (primes_cons isPrime67 (primes_cons isPrime71 (primes_cons isPrime73 (primes_cons isPrime79 (primes_cons isPrime83 (primes_cons isPrime89 (primes_cons isPrime97 (primes_cons isPrime101 (primes_cons isPrime103 (primes_cons isPrime107 (primes_cons isPrime109 (primes_cons isPrime113 (primes_cons isPrime127 (primes_cons isPrime131 (primes_cons isPrime137 (primes_cons isPrime139 (primes_cons isPrime149 (primes_cons isPrime151 (primes_cons isPrime157 (primes_cons isPrime163 (primes_cons isPrime167 (primes_cons isPrime173 (primes_cons isPrime179 (primes_cons isPrime181 (primes_cons isPrime191 (primes_cons isPrime193 (primes_cons isPrime197 (primes_cons isPrime199 (primes_cons isPrime211 (primes_cons isPrime223 (primes_cons isPrime227 (primes_cons isPrime229 (primes_cons isPrime233 (primes_cons isPrime239 (primes_cons isPrime241 (primes_cons isPrime251 (primes_cons isPrime257 (primes_cons isPrime263 (primes_cons isPrime269 (primes_cons isPrime271 (primes_cons isPrime277 (primes_cons isPrime281 (primes_cons isPrime283 (primes_cons isPrime293 (primes_cons isPrime307 (primes_cons isPrime311 (primes_cons isPrime313 (primes_cons isPrime317 (primes_cons isPrime331 (primes_cons isPrime337 (primes_cons isPrime347 (primes_cons isPrime349 (primes_cons isPrime353 (primes_cons isPrime359 (primes_cons isPrime367 (primes_cons isPrime373 (primes_cons isPrime379 (primes_cons isPrime389 (primes_cons isPrime397 (primes_cons isPrime401 (primes_cons isPrime421 (primes_cons isPrime431 (primes_cons isPrime449 (primes_cons isPrime457 (primes_cons isPrime467 (primes_cons isPrime479 (primes_cons isPrime487 (primes_cons isPrime509 (primes_cons isPrime523 (primes_cons isPrime541 (primes_cons isPrime569 (primes_cons isPrime577 (primes_cons isPrime613 (primes_cons isPrime617 (primes_cons isPrime631 (primes_cons isPrime641 (primes_cons isPrime643 (primes_cons isPrime659 (primes_cons isPrime677 (primes_cons isPrime691 (primes_cons isPrime701 (primes_cons isPrime719 (primes_cons isPrime727 (primes_cons isPrime751 (primes_cons isPrime757 (primes_cons isPrime797 (primes_cons isPrime809 (primes_cons isPrime821 (primes_cons isPrime839 (primes_cons isPrime853 (primes_cons isPrime857 (primes_cons isPrime863 (primes_cons isPrime881 (primes_cons isPrime907 (primes_cons isPrime919 (primes_cons isPrime997 (primes_cons isPrime1117 (primes_cons isPrime1123 (primes_cons isPrime1151 (primes_cons isPrime1153 (primes_cons isPrime1171 (primes_cons isPrime1187 (primes_cons isPrime1217 (primes_cons isPrime1237 (primes_cons isPrime1291 (primes_cons isPrime1303 (primes_cons isPrime1307 (primes_cons isPrime1423 (primes_cons isPrime1427 (primes_cons isPrime1429 (primes_cons isPrime1453 (primes_cons isPrime1459 (primes_cons isPrime1487 (primes_cons isPrime1549 (primes_cons isPrime1559 (primes_cons isPrime1583 (primes_cons isPrime1619 (primes_cons isPrime1627 (primes_cons isPrime1699 (primes_cons isPrime1709 (primes_cons isPrime1871 (primes_cons isPrime2053 (primes_cons isPrime2203 (primes_cons isPrime2267 (primes_cons isPrime2341 (primes_cons isPrime2357 (primes_cons isPrime2371 (primes_cons isPrime2393 (primes_cons isPrime2617 (primes_cons isPrime2707 (primes_cons isPrime2713 (primes_cons isPrime2753 (primes_cons isPrime3457 (primes_cons isPrime3581 (primes_cons isPrime3931 (primes_cons isPrime4027 (primes_cons isPrime4423 (primes_cons isPrime6551 (primes_cons isPrime6991 (show ∀ p ∈ ([] : List ℕ), Nat.Prime p by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem append_ok (L K : List ℕ) (f : ℕ → Bool) (hl : L.all f = true) (hk : K.all f = true) :
    (L ++ K).all f = true := by simp only [List.all_append, hl, hk, Bool.true_and]

private theorem checkGcd : offsets.all (gcdRow offsets commonMultiple) = true := by
  have ident : offsets = ([2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023] ++ ([9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101] ++ ([57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] ++ [153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759]))) := by decide +kernel
  have parts : ([2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023] ++ ([9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101] ++ ([57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] ++ [153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759]))).all (gcdRow offsets commonMultiple) = true := (append_ok [2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023] ([9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101] ++ ([57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] ++ [153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759])) (gcdRow offsets commonMultiple) gcdBatchA (append_ok [9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101] ([57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] ++ [153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759]) (gcdRow offsets commonMultiple) gcdBatchB (append_ok [57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285, 98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203] [153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633, 261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759] (gcdRow offsets commonMultiple) gcdBatchC gcdBatchD)))
  exact (congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple) = true) ident).mpr parts

private theorem checkRows : factors.all (checkPrime offsets) = true := by
  have ident : factors = ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37] ++ ([41, 41, 43, 43, 47, 47, 53, 59, 59, 61, 67, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] ++ ([271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] ++ [853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991]))) := by decide +kernel
  have parts : ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37] ++ ([41, 41, 43, 43, 47, 47, 53, 59, 59, 61, 67, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] ++ ([271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] ++ [853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991]))).all (checkPrime offsets) = true := (append_ok [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37] ([41, 41, 43, 43, 47, 47, 53, 59, 59, 61, 67, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] ++ ([271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] ++ [853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991])) (checkPrime offsets) residueBatchA (append_ok [41, 41, 43, 43, 47, 47, 53, 59, 59, 61, 67, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269] ([271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] ++ [853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991]) (checkPrime offsets) residueBatchB (append_ok [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 389, 397, 401, 421, 431, 449, 457, 467, 479, 487, 509, 523, 541, 569, 577, 613, 617, 631, 641, 643, 659, 677, 691, 701, 719, 727, 751, 757, 797, 809, 821, 839] [853, 857, 863, 881, 907, 919, 997, 1117, 1123, 1151, 1153, 1171, 1187, 1217, 1237, 1291, 1303, 1307, 1423, 1427, 1429, 1453, 1459, 1487, 1549, 1559, 1583, 1619, 1627, 1699, 1709, 1871, 2053, 2203, 2267, 2341, 2357, 2371, 2393, 2617, 2707, 2713, 2753, 3457, 3581, 3931, 4027, 4423, 6551, 6991] (checkPrime offsets) residueBatchC residueBatchD)))
  exact (congrArg (fun L : List ℕ => L.all (checkPrime offsets) = true) ident).mpr parts

/-- Apply a checked finite certificate to an arbitrary translate and set of prime divisors. -/
theorem escape_from_certificate {K : ℕ} (ts : List States) (hk : K ≤ 128)
    (certified : audited buckets ts) (start : allowed ts (2^K-1) 1 = true)
    (root : points (2^K-1) = range K) (n : ℕ) (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ ts.length) :
    ∃ i < K, ∀ q ∈ P, ¬q ∣ n + A066818.longPrefixOffsets.getD i 0 :=
  escape_with_rows product_ok primes_ok checkGcd checkRows ts hk certified start root n P hp hr

end SophieCoveringHigher

#print axioms SophieCoveringHigher.escape_from_certificate
