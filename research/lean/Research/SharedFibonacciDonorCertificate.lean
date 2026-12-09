import Research.FibonacciDonorRanks

/-! Finite certificates for an odd factor of a shared Fibonacci cofactor that cannot
be supplied by a bounded donor or by primes congruent to one modulo 64. -/

namespace FibonacciDonorRanks
open FibonacciRecipientPacking FibonacciInertPayments

private def rankMultiples : List (ℕ × ℕ) :=
  [(41281, 20640), (41617, 20809), (41809, 20904), (42061, 701), (42157, 21079),
   (42337, 21169), (42349, 21174), (42397, 21199), (42457, 21229), (42649, 10662),
   (43177, 21589), (43669, 1213), (43717, 21859), (43777, 21889), (44089, 3674),
   (44257, 22129), (44449, 22224), (44497, 22249), (44917, 22459), (45061, 7510),
   (45541, 7590), (45697, 22849), (45757, 22879), (46021, 2301), (46381, 11595),
   (46549, 2586), (46957, 23479), (47017, 23509), (47137, 3367), (47161, 5895),
   (47221, 787), (47389, 23694), (47497, 23749), (47629, 7938), (47701, 23850),
   (47809, 2988), (47857, 23929), (47869, 11967), (48049, 429), (48541, 809),
   (48589, 12147), (48781, 2710), (48889, 12222), (49009, 24504), (49369, 748),
   (49477, 2249), (49789, 12447), (50077, 25039), (50581, 12645), (50821, 12705),
   (50989, 12747), (51001, 850), (51061, 25530), (51109, 8518), (51169, 25584),
   (51217, 25609), (51241, 25620), (51421, 12855), (51829, 3702), (52057, 26029),
   (52081, 5208), (52237, 26119), (52837, 26419), (52957, 26479), (53017, 26509),
   (53149, 8858), (53161, 4430), (53269, 26634), (53377, 26689), (53401, 5340),
   (53569, 3348), (53857, 26929), (53881, 1796), (54277, 27139), (54601, 350),
   (54721, 27360), (54949, 13737), (55009, 764), (55117, 3937), (55441, 27720),
   (55609, 27804), (55849, 4654), (56149, 14037), (56509, 9418), (57037, 28519),
   (57097, 28549), (57301, 9550), (57457, 28729), (57529, 14382), (57601, 14400),
   (57781, 14445), (57829, 14457), (58057, 29029), (58129, 4152), (58417, 29209),
   (58441, 7305), (58477, 4177), (58789, 29394), (58921, 7365), (59029, 29514),
   (59149, 4929), (59341, 14835), (59617, 29809), (59809, 29904), (60289, 30144),
   (60661, 3033), (60961, 15240), (61381, 30690), (61417, 749), (61561, 30780),
   (61609, 30804), (61717, 30859), (61729, 15432), (61909, 1407), (62869, 15717),
   (63241, 15810)]

private def primeIndices : List ℕ :=
  [701, 787, 809, 1213, 3989, 4049, 4177, 4679, 20809, 21169,
   21589, 21859, 22129, 23509, 23929, 25609, 26029, 26119, 26479, 28549,
   28729, 29209, 30859]

private def rankCheck (qr : ℕ × ℕ) : Bool :=
  decide (0 < qr.2) && decide (Nat.fastFib qr.2 % qr.1 = 0) &&
    qr.2.primeFactorsList.all fun p =>
      decide (p ≤ 5) || decide (Nat.fastFib (3*p) % qr.1 ≠ 0) || primeIndices.contains p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem rank_check : rankMultiples.all rankCheck = true := by decide +kernel

private theorem rank_list {q p : ℕ} (mem : q ∈ candidates) (pp : p.Prime) (gt : 5 < p)
    (rank : PrimitiveAt q p ∨ PrimitiveAt q (3*p)) : p ∈ primeIndices := by
  have columns : rankMultiples.map Prod.fst = candidates := by decide +kernel
  obtain ⟨⟨d, r⟩, row, rfl⟩ := List.mem_map.mp (columns.symm ▸ mem)
  have ck := List.all_eq_true.mp rank_check _ row
  simp only [rankCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.fastFib_eq,
    List.all_eq_true] at ck
  have dp : p ∣ r := by
    rcases rank with h | h
    · exact rank_dvd_index h (Nat.dvd_of_mod_eq_zero ck.1.2) ck.1.1
    · exact (dvd_mul_left p 3).trans (rank_dvd_index h (Nat.dvd_of_mod_eq_zero ck.1.2) ck.1.1)
  have div : d ∣ (3*p).fib := by
    rcases rank with h | h
    · exact h.2.1.trans (Nat.fib_dvd _ _ (dvd_mul_left p 3))
    · exact h.2.1
  have found := ck.2 p ((Nat.mem_primeFactorsList ck.1.1.ne').mpr ⟨pp, dp⟩)
  simpa [Nat.mod_eq_zero_of_dvd div, Nat.not_le.mpr gt] using found

/-- At the three indices supported by a donor at triple rank use the prime-index
Fibonacci number. At all other indices use the odd part of its triple-index quotient. -/
private def missingPart (p : ℕ) : ℕ :=
  if p ∈ [3989, 4049, 4679] then Nat.fastFib p else Nat.fastFib (3*p) / (2 * Nat.fastFib p)

private def missingCheck (p : ℕ) : Bool :=
  let w := missingPart p
  decide (0 < w) && decide (w % 2 = 1) && decide (w ∣ Nat.fastFib (3*p)) &&
    decide (w.Coprime candidates.prod) && decide (w % 64 ≠ 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem missing_check : primeIndices.all missingCheck = true := by decide +kernel

/-- If either the prime or its triple is the exact rank of a bounded donor,
the tripled Fibonacci number contains an odd factor coprime to every possible
bounded donor and different from one modulo 64. -/
theorem missing_fibonacci_factor {q p : ℕ} (mem : q ∈ candidates) (pp : p.Prime) (gt : 5 < p)
    (rank : PrimitiveAt q p ∨ PrimitiveAt q (3*p)) :
    ∃ w : ℕ, 0 < w ∧ w % 2 = 1 ∧ w ∣ (3*p).fib ∧ w.Coprime candidates.prod ∧ w % 64 ≠ 1 := by
  have ck := List.all_eq_true.mp missing_check p (rank_list mem pp gt rank)
  simp only [missingCheck, Bool.and_eq_true, decide_eq_true_eq, Nat.fastFib_eq] at ck
  exact ⟨missingPart p, ck.1.1.1.1, ck.1.1.1.2, ck.1.1.2, ck.1.2, ck.2⟩

end FibonacciDonorRanks
