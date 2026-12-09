import OMAReductions.R_oeis_a290012_R1

/-!
# A290012 and the preceding prime gap

A twin jump at index `n` requires a prime gap below its lower endpoint. If `r`
is any earlier prime and `u` is the next prime entering the square sum, its
width (measured to the upper endpoint) must pass `u² < (4n+2)·width²`.
The proof applies to arbitrary output increments. The surviving hypothesis
uses only ordinary primes and square sums and has no sequence-minimum operator.

Source: https://oeis.org/A290012. Catalog statement by @mradon1337 and parent reduction by @EN1AK.
-/
namespace OMA.R_oeis_a290012_R1_H2_R1

open OMA.S_oeis_a290012

private theorem output_spec (n : ℕ) : (a n).Prime ∧ sumSq n ≤ a n ^ 2 := by
  apply Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ sumSq n ≤ p^2})
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (sumSq n)
  exact ⟨p, prime, hp.trans (by nlinarith [prime.two_le])⟩

private theorem below_output {n r : ℕ} (hr : r.Prime) (lt : r < a n) : r^2 < sumSq n := by
  by_contra! h
  exact (not_le_of_gt lt) (Nat.sInf_le (s := {p : ℕ | p.Prime ∧ sumSq n ≤ p^2}) ⟨hr,h⟩)

private theorem square_sum_bound (n : ℕ) : sumSq n ≤ n * (Nat.nth Nat.Prime n)^2 := by
  unfold sumSq
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (Nat.nth Nat.Prime n)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Finset.mem_range.mp hi).le
      gcongr
    _ = _ := by simp

private theorem gap_algebra {n r u g : ℕ} (small : r^2 ≤ n*u^2)
    (cross : u^2 < 2*r*g+g^2) : u^2 < (4*n+2)*g^2 := by
  by_contra! bad
  have gu : g^2 ≤ u^2 := by nlinarith
  have pos : 0 < g := by by_contra! h; simp [show g=0 by omega] at cross
  have delta : u^2 - g^2 < 2*r*g := by omega
  have sq := Nat.pow_lt_pow_left delta (by decide : 2 ≠ 0)
  have sq_small := Nat.mul_le_mul_right (4*g^2) small
  have sq_bad := Nat.mul_le_mul_right (u^2) bad
  have sub := Nat.sub_add_cancel gu
  nlinarith only [sq, sq_small, sq_bad, congrArg (fun k : ℕ => k^2) sub,
    congrArg (fun k : ℕ => 2*k*g^2) sub, Nat.zero_le (g^4)]

/-- Every prime below the first ceiling gives a lower bound on its distance to the next ceiling. -/
theorem preceding_prime_gap {n r : ℕ} (prime : r.Prime) (hr : r < a n) :
    (Nat.nth Nat.Prime n)^2 < (4*n+2)*(a (n+1)-r)^2 := by
  let u := Nat.nth Nat.Prime n
  have lower := below_output prime hr
  have upper := (output_spec (n+1)).2
  have add : sumSq (n+1) = sumSq n + u^2 := by simp [sumSq,u,Finset.sum_range_succ]
  rw [add] at upper
  have rel : r ≤ a (n+1) := by nlinarith
  have whole := Nat.sub_add_cancel rel
  apply gap_algebra (lower.le.trans (square_sum_bound n))
  nlinarith only [lower,upper,congrArg (fun k : ℕ => k^2) whole]

private theorem index_le_prime (n : ℕ) : n+2 ≤ Nat.nth Nat.Prime n := by
  induction n with
  | zero => exact (Nat.prime_nth_prime 0).two_le
  | succ n ih =>
    have step : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self n)
    omega

/-- In particular a fixed preceding gap can occur at a twin jump at only bounded indices. -/
theorem index_bound_of_twin {n r : ℕ} (prime : r.Prime) (hr : r < a n)
    (jump : a (n+1) = a n+2) : n < 4 * (a n+2-r)^2 := by
  have gap := preceding_prime_gap prime hr
  rw [jump] at gap
  have hs := Nat.pow_le_pow_left (index_le_prime n) 2
  by_contra! bad
  have mul := Nat.mul_le_mul_left (4*n+2) bad
  nlinarith only [gap, hs, mul]

/-- Measured directly on the prime axis, the gap has at least cube-root order. -/
theorem cubic_gap {n r : ℕ} (prime : r.Prime) (hr : r < a n) :
    let g := a (n+1)-r
    a (n+1) < 8*g^3+g := by
  let u := Nat.nth Nat.Prime n
  let g := a (n+1)-r
  change a (n+1) < 8*g^3+g
  have lower := below_output prime hr
  have small : r^2 < n*u^2 := lower.trans_le (square_sum_bound n)
  have hu : n+2 ≤ u := index_le_prime n
  have hit : u^2 < (4*n+2)*g^2 := preceding_prime_gap prime hr
  have mult := Nat.mul_le_mul_right (g^2) (show 4*n+2 ≤ 4*u by omega)
  have u_bound : u < 4*g^2 := by
    by_contra! bad
    have contra := Nat.mul_le_mul_right u bad
    nlinarith only [hit,mult,contra]
  have r_small := Nat.mul_le_mul_right (u^2) (show n ≤ u by omega)
  have cube := Nat.pow_lt_pow_left u_bound (by decide : 3 ≠ 0)
  have r_bound : r < 8*g^3 := by
    by_contra! bad
    have contra := Nat.pow_le_pow_left bad 2
    nlinarith only [small,r_small,cube,contra]
  have upper := (output_spec (n+1)).2
  have add : sumSq (n+1) = sumSq n+u^2 := by simp [sumSq,u,Finset.sum_range_succ]
  rw [add] at upper
  have rle : r ≤ a (n+1) := by nlinarith only [small,lower,upper]
  have tot : g+r = a (n+1) := Nat.sub_add_cancel rle
  omega

/-- The finite prefix records the next input prime, the current square sum, and its prime ceiling. -/
private def row (n : ℕ) : ℕ × ℕ × ℕ := ([
    (2,0,2), (3,4,2), (5,13,5), (7,38,7), (11,87,11),
    (13,208,17), (17,377,23), (19,666,29), (23,1027,37), (29,1556,41),
    (31,2397,53), (37,3358,59), (41,4727,71), (43,6408,83), (47,8257,97),
    (53,10466,103), (59,13275,127), (61,16756,131), (67,20477,149), (71,24966,163),
    (73,30007,179), (79,35336,191), (83,41577,211), (89,48466,223), (97,56387,239),
    (101,65796,257), (103,75997,277), (107,86606,307), (109,98055,317), (113,109936,337),
    (127,122705,353), (131,138834,373), (137,155995,397), (139,174764,419), (149,194085,443),
    (151,216286,467), (157,239087,491), (163,263736,521), (167,290305,541), (173,318194,569),
    (179,348123,593), (181,380164,617), (191,412925,643), (193,449406,673), (197,486655,701),
    (199,525464,727), (211,565065,757), (223,609586,787), (227,659315,821), (229,710844,853),
    (233,763285,877), (239,817574,907), (241,874695,937), (251,932776,967), (257,995777,1009),
    (263,1061826,1031), (269,1130995,1069), (271,1203356,1097), (277,1276797,1151), (281,1353526,1171),
    (283,1432487,1201), (293,1512576,1231), (307,1598425,1277), (311,1692674,1303), (313,1789395,1361),
    (317,1887364,1381)] : List (ℕ × ℕ × ℕ)).getD n (0,0,0)

private def primeTest (n : ℕ) : Bool := decide (2 ≤ n) &&
  (List.range (n.sqrt+1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))

private theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨lo,check⟩
    exact ⟨lo,fun d dlo dhi => (check d (by omega)).resolve_left (by omega)⟩
  · rintro ⟨lo,check⟩
    refine ⟨lo, fun d dhi => ?_⟩
    by_cases small : d < 2
    · exact Or.inl small
    · exact Or.inr (check d (by omega) (by omega))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
private theorem row_check : ∀ i : Fin 66,
    let (u,s,p) := row i
    u.Prime ∧ Nat.count Nat.Prime u = i.val ∧
    p.Prime ∧ s ≤ p^2 ∧ (p ≤ 32 ∨ (p-32)^2 < s) ∧
    (∀ d : Fin 32, d.val < p → (p-d.val-1).Prime → (p-d.val-1)^2 < s) := by
  have checked : ∀ i : Fin 66,
      let (u,s,p) := row i
      primeTest u = true ∧ Nat.count (fun q => primeTest q = true) u = i.val ∧
      primeTest p = true ∧ s ≤ p^2 ∧ (p ≤ 32 ∨ (p-32)^2 < s) ∧
      (∀ d : Fin 32, d.val < p → primeTest (p-d.val-1) = true → (p-d.val-1)^2 < s) := by
    decide +kernel
  simpa only [primeTest_iff] using checked

private theorem other_checks :
    (row 0).2.1 = 0 ∧
    (∀ i : Fin 65, (row (i.val+1)).2.1 = (row i).2.1 + (row i).1^2) ∧
    (∀ i : Fin 65, 1 ≤ i.val → (row (i.val+1)).2.2 = (row i).2.2 + 2 → (row i).2.2 = 5) := by
  decide +kernel

private theorem sum_table (n : ℕ) (hn : n < 66) : sumSq n = (row n).2.1 := by
  induction n with
  | zero => simpa [sumSq] using other_checks.1.symm
  | succ n ih =>
    have h := row_check ⟨n,by omega⟩
    simp only at h
    have idx := Nat.nth_count h.1
    rw [h.2.1] at idx
    rw [show sumSq (n+1) = sumSq n + (Nat.nth Nat.Prime n)^2 by simp [sumSq,Finset.sum_range_succ]]
    rw [ih (by omega),idx]
    exact (other_checks.2.1 ⟨n,by omega⟩).symm

private theorem output_table (n : ℕ) (hn : n < 66) : a n = (row n).2.2 := by
  have h := row_check ⟨n,hn⟩
  simp only at h
  let p := (row n).2.2
  have hs := sum_table n hn
  have le : a n ≤ p := Nat.sInf_le (s := {q : ℕ | q.Prime ∧ sumSq n ≤ q^2})
    ⟨h.2.2.1, hs ▸ h.2.2.2.1⟩
  apply le_antisymm le
  by_contra! lt
  change a n < p at lt
  obtain ⟨prime,size⟩ := output_spec n
  rw [hs] at size
  have certified : (p ≤ 32 ∨ (p-32)^2 < (row n).2.1) ∧
      (∀ d : Fin 32, d.val < p → (p-d.val-1).Prime → (p-d.val-1)^2 < (row n).2.1) := h.2.2.2.2
  by_cases near : p ≤ a n + 32
  · let i : Fin 32 := ⟨p - a n - 1, by omega⟩
    have step : p-i.val-1 = a n := by dsimp [i]; omega
    have near_lt : i.val < p := by change p-a n-1 < p; omega
    have gap := certified.2 i near_lt (step ▸ prime)
    change (p-i.val-1)^2 < _ at gap
    rw [step] at gap
    exact (Nat.not_lt_of_ge size) gap
  · have far := certified.1.resolve_left (by omega)
    have le' := Nat.pow_le_pow_left (show a n ≤ p-32 by omega) 2
    exact (Nat.not_lt_of_ge size) (le'.trans_lt far)

/-- Consecutive output twins through input index 64. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 64 → a (n+1) = a n+2 → a n = 5

/-- Test ordinary twin primes straddling the square sums after excluding short gaps. -/
def H2 : Prop := ∀ n p : ℕ, 64 < n → p.Prime → (p+2).Prime →
    sumSq n ≤ p^2 → p^2 < sumSq (n+1) → sumSq (n+1) ≤ (p+2)^2 →
    (∀ r : ℕ, r.Prime → r < p → r^2 < sumSq n ∧
      (Nat.nth Nat.Prime n)^2 < (4*n+2)*(p+2-r)^2 ∧ p+2 < 8*(p+2-r)^3+(p+2-r)) → p = 5

theorem finite_twin_jumps : H1 := by
  intro n hn small jump
  rw [output_table (n+1) (by omega),output_table n (by omega)] at jump
  rw [output_table n (by omega)]
  exact other_checks.2.2 ⟨n,by omega⟩ hn jump

theorem main : H1 → H2 → OMA.R_oeis_a290012_R1.H2 := by
  intro finite wide n hn jump
  by_cases small : n ≤ 64
  · exact finite n hn small jump
  obtain ⟨prime,lower⟩ := output_spec n
  obtain ⟨next,upper⟩ := output_spec (n+1)
  rw [jump] at next upper
  apply wide n (a n) (by omega) prime next lower (below_output prime (by omega)) upper
  intro r hr lt
  refine ⟨below_output hr lt, ?_⟩
  constructor
  · simpa only [jump] using preceding_prime_gap hr lt
  · simpa only [jump] using cubic_gap hr lt

end OMA.R_oeis_a290012_R1_H2_R1
