import Research.SophieGermainTwelveRowsA
import Research.SophieGermainTwelveRowsB
import Research.SophieGermainTwelveRowsC
import Research.SophieGermainTwelveRowsD

namespace SophieCoveringTwelve
open SophieCoveringWindow
open SophieCoveringHigher (States allowed)
attribute [local instance] window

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
private theorem isPrime383 : Nat.Prime 383 := by norm_num
private theorem isPrime389 : Nat.Prime 389 := by norm_num
private theorem isPrime397 : Nat.Prime 397 := by norm_num
private theorem isPrime401 : Nat.Prime 401 := by norm_num
private theorem isPrime409 : Nat.Prime 409 := by norm_num
private theorem isPrime421 : Nat.Prime 421 := by norm_num
private theorem isPrime431 : Nat.Prime 431 := by norm_num
private theorem isPrime439 : Nat.Prime 439 := by norm_num
private theorem isPrime443 : Nat.Prime 443 := by norm_num
private theorem isPrime449 : Nat.Prime 449 := by norm_num
private theorem isPrime457 : Nat.Prime 457 := by norm_num
private theorem isPrime461 : Nat.Prime 461 := by norm_num
private theorem isPrime463 : Nat.Prime 463 := by norm_num
private theorem isPrime467 : Nat.Prime 467 := by norm_num
private theorem isPrime479 : Nat.Prime 479 := by norm_num
private theorem isPrime487 : Nat.Prime 487 := by norm_num
private theorem isPrime491 : Nat.Prime 491 := by norm_num
private theorem isPrime509 : Nat.Prime 509 := by norm_num
private theorem isPrime521 : Nat.Prime 521 := by norm_num
private theorem isPrime523 : Nat.Prime 523 := by norm_num
private theorem isPrime541 : Nat.Prime 541 := by norm_num
private theorem isPrime557 : Nat.Prime 557 := by norm_num
private theorem isPrime563 : Nat.Prime 563 := by norm_num
private theorem isPrime569 : Nat.Prime 569 := by norm_num
private theorem isPrime571 : Nat.Prime 571 := by norm_num
private theorem isPrime577 : Nat.Prime 577 := by norm_num
private theorem isPrime587 : Nat.Prime 587 := by norm_num
private theorem isPrime593 : Nat.Prime 593 := by norm_num
private theorem isPrime607 : Nat.Prime 607 := by norm_num
private theorem isPrime613 : Nat.Prime 613 := by norm_num
private theorem isPrime617 : Nat.Prime 617 := by norm_num
private theorem isPrime631 : Nat.Prime 631 := by norm_num
private theorem isPrime641 : Nat.Prime 641 := by norm_num
private theorem isPrime643 : Nat.Prime 643 := by norm_num
private theorem isPrime659 : Nat.Prime 659 := by norm_num
private theorem isPrime673 : Nat.Prime 673 := by norm_num
private theorem isPrime677 : Nat.Prime 677 := by norm_num
private theorem isPrime683 : Nat.Prime 683 := by norm_num
private theorem isPrime691 : Nat.Prime 691 := by norm_num
private theorem isPrime701 : Nat.Prime 701 := by norm_num
private theorem isPrime709 : Nat.Prime 709 := by norm_num
private theorem isPrime719 : Nat.Prime 719 := by norm_num
private theorem isPrime727 : Nat.Prime 727 := by norm_num
private theorem isPrime733 : Nat.Prime 733 := by norm_num
private theorem isPrime739 : Nat.Prime 739 := by norm_num
private theorem isPrime751 : Nat.Prime 751 := by norm_num
private theorem isPrime757 : Nat.Prime 757 := by norm_num
private theorem isPrime769 : Nat.Prime 769 := by norm_num
private theorem isPrime787 : Nat.Prime 787 := by norm_num
private theorem isPrime797 : Nat.Prime 797 := by norm_num
private theorem isPrime809 : Nat.Prime 809 := by norm_num
private theorem isPrime811 : Nat.Prime 811 := by norm_num
private theorem isPrime821 : Nat.Prime 821 := by norm_num
private theorem isPrime827 : Nat.Prime 827 := by norm_num
private theorem isPrime829 : Nat.Prime 829 := by norm_num
private theorem isPrime839 : Nat.Prime 839 := by norm_num
private theorem isPrime853 : Nat.Prime 853 := by norm_num
private theorem isPrime857 : Nat.Prime 857 := by norm_num
private theorem isPrime863 : Nat.Prime 863 := by norm_num
private theorem isPrime877 : Nat.Prime 877 := by norm_num
private theorem isPrime881 : Nat.Prime 881 := by norm_num
private theorem isPrime907 : Nat.Prime 907 := by norm_num
private theorem isPrime919 : Nat.Prime 919 := by norm_num
private theorem isPrime947 : Nat.Prime 947 := by norm_num
private theorem isPrime971 : Nat.Prime 971 := by norm_num
private theorem isPrime977 : Nat.Prime 977 := by norm_num
private theorem isPrime991 : Nat.Prime 991 := by norm_num
private theorem isPrime997 : Nat.Prime 997 := by norm_num
private theorem isPrime1021 : Nat.Prime 1021 := by norm_num
private theorem isPrime1031 : Nat.Prime 1031 := by norm_num
private theorem isPrime1039 : Nat.Prime 1039 := by norm_num
private theorem isPrime1051 : Nat.Prime 1051 := by norm_num
private theorem isPrime1103 : Nat.Prime 1103 := by norm_num
private theorem isPrime1117 : Nat.Prime 1117 := by norm_num
private theorem isPrime1123 : Nat.Prime 1123 := by norm_num
private theorem isPrime1151 : Nat.Prime 1151 := by norm_num
private theorem isPrime1153 : Nat.Prime 1153 := by norm_num
private theorem isPrime1163 : Nat.Prime 1163 := by norm_num
private theorem isPrime1171 : Nat.Prime 1171 := by norm_num
private theorem isPrime1187 : Nat.Prime 1187 := by norm_num
private theorem isPrime1201 : Nat.Prime 1201 := by norm_num
private theorem isPrime1217 : Nat.Prime 1217 := by norm_num
private theorem isPrime1237 : Nat.Prime 1237 := by norm_num
private theorem isPrime1291 : Nat.Prime 1291 := by norm_num
private theorem isPrime1303 : Nat.Prime 1303 := by norm_num
private theorem isPrime1307 : Nat.Prime 1307 := by norm_num
private theorem isPrime1319 : Nat.Prime 1319 := by norm_num
private theorem isPrime1423 : Nat.Prime 1423 := by norm_num
private theorem isPrime1427 : Nat.Prime 1427 := by norm_num
private theorem isPrime1429 : Nat.Prime 1429 := by norm_num
private theorem isPrime1453 : Nat.Prime 1453 := by norm_num
private theorem isPrime1459 : Nat.Prime 1459 := by norm_num
private theorem isPrime1487 : Nat.Prime 1487 := by norm_num
private theorem isPrime1523 : Nat.Prime 1523 := by norm_num
private theorem isPrime1549 : Nat.Prime 1549 := by norm_num
private theorem isPrime1559 : Nat.Prime 1559 := by norm_num
private theorem isPrime1583 : Nat.Prime 1583 := by norm_num
private theorem isPrime1609 : Nat.Prime 1609 := by norm_num
private theorem isPrime1619 : Nat.Prime 1619 := by norm_num
private theorem isPrime1627 : Nat.Prime 1627 := by norm_num
private theorem isPrime1637 : Nat.Prime 1637 := by norm_num
private theorem isPrime1667 : Nat.Prime 1667 := by norm_num
private theorem isPrime1699 : Nat.Prime 1699 := by norm_num
private theorem isPrime1709 : Nat.Prime 1709 := by norm_num
private theorem isPrime1759 : Nat.Prime 1759 := by norm_num
private theorem isPrime1871 : Nat.Prime 1871 := by norm_num
private theorem isPrime1901 : Nat.Prime 1901 := by norm_num
private theorem isPrime2053 : Nat.Prime 2053 := by norm_num
private theorem isPrime2083 : Nat.Prime 2083 := by norm_num
private theorem isPrime2137 : Nat.Prime 2137 := by norm_num
private theorem isPrime2203 : Nat.Prime 2203 := by norm_num
private theorem isPrime2213 : Nat.Prime 2213 := by norm_num
private theorem isPrime2267 : Nat.Prime 2267 := by norm_num
private theorem isPrime2273 : Nat.Prime 2273 := by norm_num
private theorem isPrime2341 : Nat.Prime 2341 := by norm_num
private theorem isPrime2357 : Nat.Prime 2357 := by norm_num
private theorem isPrime2371 : Nat.Prime 2371 := by norm_num
private theorem isPrime2381 : Nat.Prime 2381 := by norm_num
private theorem isPrime2393 : Nat.Prime 2393 := by norm_num
private theorem isPrime2423 : Nat.Prime 2423 := by norm_num
private theorem isPrime2617 : Nat.Prime 2617 := by norm_num
private theorem isPrime2647 : Nat.Prime 2647 := by norm_num
private theorem isPrime2657 : Nat.Prime 2657 := by norm_num
private theorem isPrime2707 : Nat.Prime 2707 := by norm_num
private theorem isPrime2713 : Nat.Prime 2713 := by norm_num
private theorem isPrime2753 : Nat.Prime 2753 := by norm_num
private theorem isPrime2957 : Nat.Prime 2957 := by norm_num
private theorem isPrime3079 : Nat.Prime 3079 := by norm_num
private theorem isPrime3217 : Nat.Prime 3217 := by norm_num
private theorem isPrime3253 : Nat.Prime 3253 := by norm_num
private theorem isPrime3457 : Nat.Prime 3457 := by norm_num
private theorem isPrime3581 : Nat.Prime 3581 := by norm_num
private theorem isPrime3931 : Nat.Prime 3931 := by norm_num
private theorem isPrime3943 : Nat.Prime 3943 := by norm_num
private theorem isPrime4027 : Nat.Prime 4027 := by norm_num
private theorem isPrime4423 : Nat.Prime 4423 := by norm_num
private theorem isPrime4507 : Nat.Prime 4507 := by norm_num
private theorem isPrime5261 : Nat.Prime 5261 := by norm_num
private theorem isPrime5669 : Nat.Prime 5669 := by norm_num
private theorem isPrime6173 : Nat.Prime 6173 := by norm_num
private theorem isPrime6551 : Nat.Prime 6551 := by norm_num
private theorem isPrime6991 : Nat.Prime 6991 := by norm_num
private theorem isPrime7151 : Nat.Prime 7151 := by norm_num
private theorem isPrime8081 : Nat.Prime 8081 := by norm_num
private theorem isPrime10009 : Nat.Prime 10009 := by norm_num
private theorem isPrime11083 : Nat.Prime 11083 := by norm_num
private theorem isPrime15583 : Nat.Prime 15583 := by norm_num

private theorem primes_ok : ∀ p ∈ factors, Nat.Prime p :=
  (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime2 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime3 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime5 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime7 (primes_cons isPrime11 (primes_cons isPrime11 (primes_cons isPrime11 (primes_cons isPrime13 (primes_cons isPrime13 (primes_cons isPrime13 (primes_cons isPrime17 (primes_cons isPrime17 (primes_cons isPrime17 (primes_cons isPrime19 (primes_cons isPrime19 (primes_cons isPrime23 (primes_cons isPrime23 (primes_cons isPrime23 (primes_cons isPrime29 (primes_cons isPrime29 (primes_cons isPrime31 (primes_cons isPrime31 (primes_cons isPrime37 (primes_cons isPrime37 (primes_cons isPrime41 (primes_cons isPrime41 (primes_cons isPrime43 (primes_cons isPrime43 (primes_cons isPrime47 (primes_cons isPrime47 (primes_cons isPrime53 (primes_cons isPrime53 (primes_cons isPrime59 (primes_cons isPrime59 (primes_cons isPrime61 (primes_cons isPrime67 (primes_cons isPrime67 (primes_cons isPrime71 (primes_cons isPrime71 (primes_cons isPrime73 (primes_cons isPrime79 (primes_cons isPrime83 (primes_cons isPrime89 (primes_cons isPrime97 (primes_cons isPrime101 (primes_cons isPrime103 (primes_cons isPrime107 (primes_cons isPrime109 (primes_cons isPrime113 (primes_cons isPrime127 (primes_cons isPrime131 (primes_cons isPrime137 (primes_cons isPrime139 (primes_cons isPrime149 (primes_cons isPrime151 (primes_cons isPrime157 (primes_cons isPrime163 (primes_cons isPrime167 (primes_cons isPrime173 (primes_cons isPrime179 (primes_cons isPrime181 (primes_cons isPrime191 (primes_cons isPrime193 (primes_cons isPrime197 (primes_cons isPrime199 (primes_cons isPrime211 (primes_cons isPrime223 (primes_cons isPrime227 (primes_cons isPrime229 (primes_cons isPrime233 (primes_cons isPrime239 (primes_cons isPrime241 (primes_cons isPrime251 (primes_cons isPrime257 (primes_cons isPrime263 (primes_cons isPrime269 (primes_cons isPrime271 (primes_cons isPrime277 (primes_cons isPrime281 (primes_cons isPrime283 (primes_cons isPrime293 (primes_cons isPrime307 (primes_cons isPrime311 (primes_cons isPrime313 (primes_cons isPrime317 (primes_cons isPrime331 (primes_cons isPrime337 (primes_cons isPrime347 (primes_cons isPrime349 (primes_cons isPrime353 (primes_cons isPrime359 (primes_cons isPrime367 (primes_cons isPrime373 (primes_cons isPrime379 (primes_cons isPrime383 (primes_cons isPrime389 (primes_cons isPrime397 (primes_cons isPrime401 (primes_cons isPrime409 (primes_cons isPrime421 (primes_cons isPrime431 (primes_cons isPrime439 (primes_cons isPrime443 (primes_cons isPrime449 (primes_cons isPrime457 (primes_cons isPrime461 (primes_cons isPrime463 (primes_cons isPrime467 (primes_cons isPrime479 (primes_cons isPrime487 (primes_cons isPrime491 (primes_cons isPrime509 (primes_cons isPrime521 (primes_cons isPrime523 (primes_cons isPrime541 (primes_cons isPrime557 (primes_cons isPrime563 (primes_cons isPrime569 (primes_cons isPrime571 (primes_cons isPrime577 (primes_cons isPrime587 (primes_cons isPrime593 (primes_cons isPrime607 (primes_cons isPrime613 (primes_cons isPrime617 (primes_cons isPrime631 (primes_cons isPrime641 (primes_cons isPrime643 (primes_cons isPrime659 (primes_cons isPrime673 (primes_cons isPrime677 (primes_cons isPrime683 (primes_cons isPrime691 (primes_cons isPrime701 (primes_cons isPrime709 (primes_cons isPrime719 (primes_cons isPrime727 (primes_cons isPrime733 (primes_cons isPrime739 (primes_cons isPrime751 (primes_cons isPrime757 (primes_cons isPrime769 (primes_cons isPrime787 (primes_cons isPrime797 (primes_cons isPrime809 (primes_cons isPrime811 (primes_cons isPrime821 (primes_cons isPrime827 (primes_cons isPrime829 (primes_cons isPrime839 (primes_cons isPrime853 (primes_cons isPrime857 (primes_cons isPrime863 (primes_cons isPrime877 (primes_cons isPrime881 (primes_cons isPrime907 (primes_cons isPrime919 (primes_cons isPrime947 (primes_cons isPrime971 (primes_cons isPrime977 (primes_cons isPrime991 (primes_cons isPrime997 (primes_cons isPrime1021 (primes_cons isPrime1031 (primes_cons isPrime1039 (primes_cons isPrime1051 (primes_cons isPrime1103 (primes_cons isPrime1117 (primes_cons isPrime1123 (primes_cons isPrime1151 (primes_cons isPrime1153 (primes_cons isPrime1163 (primes_cons isPrime1171 (primes_cons isPrime1187 (primes_cons isPrime1201 (primes_cons isPrime1217 (primes_cons isPrime1237 (primes_cons isPrime1291 (primes_cons isPrime1303 (primes_cons isPrime1307 (primes_cons isPrime1319 (primes_cons isPrime1423 (primes_cons isPrime1427 (primes_cons isPrime1429 (primes_cons isPrime1453 (primes_cons isPrime1459 (primes_cons isPrime1487 (primes_cons isPrime1523 (primes_cons isPrime1549 (primes_cons isPrime1559 (primes_cons isPrime1583 (primes_cons isPrime1609 (primes_cons isPrime1619 (primes_cons isPrime1627 (primes_cons isPrime1637 (primes_cons isPrime1667 (primes_cons isPrime1699 (primes_cons isPrime1709 (primes_cons isPrime1759 (primes_cons isPrime1871 (primes_cons isPrime1901 (primes_cons isPrime2053 (primes_cons isPrime2083 (primes_cons isPrime2137 (primes_cons isPrime2203 (primes_cons isPrime2213 (primes_cons isPrime2267 (primes_cons isPrime2273 (primes_cons isPrime2341 (primes_cons isPrime2357 (primes_cons isPrime2371 (primes_cons isPrime2381 (primes_cons isPrime2393 (primes_cons isPrime2423 (primes_cons isPrime2617 (primes_cons isPrime2647 (primes_cons isPrime2657 (primes_cons isPrime2707 (primes_cons isPrime2713 (primes_cons isPrime2753 (primes_cons isPrime2957 (primes_cons isPrime3079 (primes_cons isPrime3217 (primes_cons isPrime3253 (primes_cons isPrime3457 (primes_cons isPrime3581 (primes_cons isPrime3931 (primes_cons isPrime3943 (primes_cons isPrime4027 (primes_cons isPrime4423 (primes_cons isPrime4507 (primes_cons isPrime5261 (primes_cons isPrime5669 (primes_cons isPrime6173 (primes_cons isPrime6551 (primes_cons isPrime6991 (primes_cons isPrime7151 (primes_cons isPrime8081 (primes_cons isPrime10009 (primes_cons isPrime11083 (primes_cons isPrime15583 (show ∀ p ∈ ([] : List ℕ), Nat.Prime p by simp))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem gcd_ok : offsets.all (gcdRow offsets commonMultiple) = true := by
  have eqs : offsets = ([2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263] ++ ([17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101, 57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285] ++ ([98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633] ++ [261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963, 329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658, 398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742, 466863, 474014, 481207, 488418, 495767, 503200, 510741]))) := by decide +kernel
  have hparts : ([2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263] ++ ([17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101, 57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285] ++ ([98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633] ++ [261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963, 329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658, 398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742, 466863, 474014, 481207, 488418, 495767, 503200, 510741]))).all (gcdRow offsets commonMultiple) = true := (append_checks [2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263] ([17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101, 57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285] ++ ([98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633] ++ [261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963, 329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658, 398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742, 466863, 474014, 481207, 488418, 495767, 503200, 510741])) (gcdRow offsets commonMultiple) gcdBatchA (append_checks [17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946, 32505, 34088, 35689, 37422, 39233, 41122, 43023, 44954, 46927, 48930, 50969, 53032, 55101, 57230, 59371, 61644, 63983, 66334, 68727, 71126, 73585, 76128, 78677, 81370, 84069, 86810, 89563, 92382, 95285] ([98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633] ++ [261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963, 329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658, 398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742, 466863, 474014, 481207, 488418, 495767, 503200, 510741]) (gcdRow offsets commonMultiple) gcdBatchB (append_checks [98224, 101187, 104156, 107179, 110478, 113807, 117166, 120555, 123968, 127417, 130908, 134447, 138040, 141663, 145424, 149203, 153006, 156827, 160678, 164541, 168452, 172471, 176544, 180755, 185026, 189375, 193748, 198139, 202548, 207029, 211762, 216555, 221426, 226345, 231288, 236291, 241330, 246381, 251462, 256633] [261864, 267143, 272446, 277779, 283178, 288619, 294120, 299759, 305470, 311211, 317060, 322963, 329016, 335117, 341230, 347361, 353534, 359797, 366066, 372389, 378718, 385167, 391658, 398179, 404730, 411293, 417874, 424635, 431534, 438517, 445560, 452639, 459742, 466863, 474014, 481207, 488418, 495767, 503200, 510741] (gcdRow offsets commonMultiple) gcdBatchC gcdBatchD)))
  exact (congrArg (fun L : List ℕ => L.all (gcdRow offsets commonMultiple) = true) eqs).mpr hparts

private theorem primes_checked : factors.all (checkPrime offsets) = true := by
  have eqs : factors = ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37, 41, 41, 43, 43, 47, 47, 53, 53, 59, 59, 61, 67, 67, 71, 71] ++ ([73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 461] ++ ([463, 467, 479, 487, 491, 509, 521, 523, 541, 557, 563, 569, 571, 577, 587, 593, 607, 613, 617, 631, 641, 643, 659, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 757, 769, 787, 797, 809, 811, 821, 827, 829, 839, 853, 857, 863, 877, 881, 907, 919, 947, 971, 977, 991, 997, 1021, 1031, 1039, 1051, 1103, 1117, 1123, 1151, 1153, 1163, 1171] ++ [1187, 1201, 1217, 1237, 1291, 1303, 1307, 1319, 1423, 1427, 1429, 1453, 1459, 1487, 1523, 1549, 1559, 1583, 1609, 1619, 1627, 1637, 1667, 1699, 1709, 1759, 1871, 1901, 2053, 2083, 2137, 2203, 2213, 2267, 2273, 2341, 2357, 2371, 2381, 2393, 2423, 2617, 2647, 2657, 2707, 2713, 2753, 2957, 3079, 3217, 3253, 3457, 3581, 3931, 3943, 4027, 4423, 4507, 5261, 5669, 6173, 6551, 6991, 7151, 8081, 10009, 11083, 15583]))) := by decide +kernel
  have hparts : ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37, 41, 41, 43, 43, 47, 47, 53, 53, 59, 59, 61, 67, 67, 71, 71] ++ ([73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 461] ++ ([463, 467, 479, 487, 491, 509, 521, 523, 541, 557, 563, 569, 571, 577, 587, 593, 607, 613, 617, 631, 641, 643, 659, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 757, 769, 787, 797, 809, 811, 821, 827, 829, 839, 853, 857, 863, 877, 881, 907, 919, 947, 971, 977, 991, 997, 1021, 1031, 1039, 1051, 1103, 1117, 1123, 1151, 1153, 1163, 1171] ++ [1187, 1201, 1217, 1237, 1291, 1303, 1307, 1319, 1423, 1427, 1429, 1453, 1459, 1487, 1523, 1549, 1559, 1583, 1609, 1619, 1627, 1637, 1667, 1699, 1709, 1759, 1871, 1901, 2053, 2083, 2137, 2203, 2213, 2267, 2273, 2341, 2357, 2371, 2381, 2393, 2423, 2617, 2647, 2657, 2707, 2713, 2753, 2957, 3079, 3217, 3253, 3457, 3581, 3931, 3943, 4027, 4423, 4507, 5261, 5669, 6173, 6551, 6991, 7151, 8081, 10009, 11083, 15583]))).all (checkPrime offsets) = true := (append_checks [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 7, 7, 11, 11, 11, 13, 13, 13, 17, 17, 17, 19, 19, 23, 23, 23, 29, 29, 31, 31, 37, 37, 41, 41, 43, 43, 47, 47, 53, 53, 59, 59, 61, 67, 67, 71, 71] ([73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 461] ++ ([463, 467, 479, 487, 491, 509, 521, 523, 541, 557, 563, 569, 571, 577, 587, 593, 607, 613, 617, 631, 641, 643, 659, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 757, 769, 787, 797, 809, 811, 821, 827, 829, 839, 853, 857, 863, 877, 881, 907, 919, 947, 971, 977, 991, 997, 1021, 1031, 1039, 1051, 1103, 1117, 1123, 1151, 1153, 1163, 1171] ++ [1187, 1201, 1217, 1237, 1291, 1303, 1307, 1319, 1423, 1427, 1429, 1453, 1459, 1487, 1523, 1549, 1559, 1583, 1609, 1619, 1627, 1637, 1667, 1699, 1709, 1759, 1871, 1901, 2053, 2083, 2137, 2203, 2213, 2267, 2273, 2341, 2357, 2371, 2381, 2393, 2423, 2617, 2647, 2657, 2707, 2713, 2753, 2957, 3079, 3217, 3253, 3457, 3581, 3931, 3943, 4027, 4423, 4507, 5261, 5669, 6173, 6551, 6991, 7151, 8081, 10009, 11083, 15583])) (checkPrime offsets) primeBatchA (append_checks [73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 421, 431, 439, 443, 449, 457, 461] ([463, 467, 479, 487, 491, 509, 521, 523, 541, 557, 563, 569, 571, 577, 587, 593, 607, 613, 617, 631, 641, 643, 659, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 757, 769, 787, 797, 809, 811, 821, 827, 829, 839, 853, 857, 863, 877, 881, 907, 919, 947, 971, 977, 991, 997, 1021, 1031, 1039, 1051, 1103, 1117, 1123, 1151, 1153, 1163, 1171] ++ [1187, 1201, 1217, 1237, 1291, 1303, 1307, 1319, 1423, 1427, 1429, 1453, 1459, 1487, 1523, 1549, 1559, 1583, 1609, 1619, 1627, 1637, 1667, 1699, 1709, 1759, 1871, 1901, 2053, 2083, 2137, 2203, 2213, 2267, 2273, 2341, 2357, 2371, 2381, 2393, 2423, 2617, 2647, 2657, 2707, 2713, 2753, 2957, 3079, 3217, 3253, 3457, 3581, 3931, 3943, 4027, 4423, 4507, 5261, 5669, 6173, 6551, 6991, 7151, 8081, 10009, 11083, 15583]) (checkPrime offsets) primeBatchB (append_checks [463, 467, 479, 487, 491, 509, 521, 523, 541, 557, 563, 569, 571, 577, 587, 593, 607, 613, 617, 631, 641, 643, 659, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 751, 757, 769, 787, 797, 809, 811, 821, 827, 829, 839, 853, 857, 863, 877, 881, 907, 919, 947, 971, 977, 991, 997, 1021, 1031, 1039, 1051, 1103, 1117, 1123, 1151, 1153, 1163, 1171] [1187, 1201, 1217, 1237, 1291, 1303, 1307, 1319, 1423, 1427, 1429, 1453, 1459, 1487, 1523, 1549, 1559, 1583, 1609, 1619, 1627, 1637, 1667, 1699, 1709, 1759, 1871, 1901, 2053, 2083, 2137, 2203, 2213, 2267, 2273, 2341, 2357, 2371, 2381, 2393, 2423, 2617, 2647, 2657, 2707, 2713, 2753, 2957, 3079, 3217, 3253, 3457, 3581, 3931, 3943, 4027, 4423, 4507, 5261, 5669, 6173, 6551, 6991, 7151, 8081, 10009, 11083, 15583] (checkPrime offsets) primeBatchC primeBatchD)))
  exact (congrArg (fun L : List ℕ => L.all (checkPrime offsets) = true) eqs).mpr hparts

theorem escape_from_certificate (ts : List States)
    (h : audited buckets ts) (start : allowed ts (2^153-1) 1 = true)
    (root : points (2^153-1) = Finset.range 153) (n : ℕ) (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) (hr : P.card ≤ ts.length) :
    ∃ i < 153, ∀ q ∈ P, ¬q ∣ n + A066818.longPrefixOffsets.getD i 0 := by
  obtain ⟨i,hi,he⟩ := escape_with_rows window_size increasing product_ok primes_ok gcd_ok
    primes_checked ts h start root n P hp hr
  rw [long_prefix_eq i hi] at he
  exact ⟨i,hi,he⟩

end SophieCoveringTwelve

#print axioms SophieCoveringTwelve.escape_from_certificate
