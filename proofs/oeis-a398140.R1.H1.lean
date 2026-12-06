import OMAReductions.R_oeis_a398140_R1

/-!
Proof of `OMA.R_oeis_a398140_R1.H1`: for every `m` with `64 ≤ m ≤ 200`, the product
`m * (m + 1) * (m + 2) * (m + 3)` fails prime-completeness `PC`, witnessed by explicit prime pairs
`(p, q)` with `q < p`, `p ∣ N`, and `¬ q ∣ N`.
-/

open OMA.S_oeis_a398140

private def witsPrimes : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59, 67, 71, 79, 83, 89, 97, 101, 127, 197]

private lemma witsPrimes_prime : ∀ p ∈ witsPrimes, Nat.Prime p := by
  decide +kernel

private def wits398 : List (ℕ × ℕ) :=
  [(11, 7), (11, 7), (11, 5), (17, 11), (17, 11), (23, 11), (71, 11), (37, 5), (37, 7), (19, 7),
   (19, 13), (19, 17), (7, 5), (79, 17), (13, 7), (41, 7), (41, 7), (7, 5), (17, 11), (17, 11),
   (17, 11), (11, 7), (11, 5), (11, 7), (89, 17), (13, 11), (13, 11), (7, 5), (19, 7), (19, 7),
   (19, 7), (19, 11), (7, 5), (97, 13), (101, 13), (11, 7), (17, 7), (13, 5), (13, 11), (13, 11),
   (13, 11), (53, 11), (53, 5), (11, 7), (11, 7), (37, 13), (37, 13), (7, 5), (19, 11), (19, 7),
   (13, 7), (13, 7), (7, 5), (13, 11), (17, 13), (17, 13), (11, 7), (11, 5), (31, 7), (31, 11),
   (31, 11), (127, 11), (7, 5), (13, 7), (13, 7), (11, 7), (19, 17), (7, 5), (19, 13), (17, 11),
   (17, 7), (17, 7), (17, 5), (23, 11), (23, 11), (47, 11), (47, 17), (11, 5), (11, 7), (11, 7),
   (29, 11), (29, 11), (7, 5), (37, 11), (37, 7), (19, 7), (17, 7), (7, 5), (17, 13), (31, 19),
   (31, 17), (13, 7), (13, 5), (53, 7), (23, 11), (23, 11), (23, 11), (7, 5), (11, 7), (11, 7),
   (11, 7), (83, 13), (7, 5), (13, 11), (13, 11), (13, 7), (17, 7), (19, 5), (29, 11), (29, 13),
   (29, 13), (59, 13), (11, 5), (59, 7), (89, 7), (13, 11), (13, 11), (7, 5), (13, 11), (23, 7),
   (11, 7), (11, 7), (7, 5), (17, 13), (19, 11), (19, 11), (19, 7), (97, 5), (13, 7), (13, 11),
   (13, 11), (197, 17), (7, 5), (11, 7), (11, 7), (67, 7), (29, 11)]

private def check398Entry (k : ℕ) (pq : ℕ × ℕ) : Bool :=
  let m := k + 64
  let N := m * (m + 1) * (m + 2) * (m + 3)
  pq.1 ∈ witsPrimes && pq.2 ∈ witsPrimes && pq.2 < pq.1 && N % pq.1 == 0 && N % pq.2 != 0

private def check398All : Bool :=
  (List.range 137).all fun k =>
    match wits398[k]? with
    | some pq => check398Entry k pq
    | none => false

private lemma check398All_ok : check398All = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a398140_R1.H1 := by
  intro m hm200 _ hpc
  by_contra hm64
  have hge64 : 64 ≤ m := by omega
  let k := m - 64
  have hk_lt : k < 137 := by omega
  have hm_eq : k + 64 = m := by omega
  have hok := List.all_eq_true.mp check398All_ok k (List.mem_range.mpr hk_lt)
  cases hget : wits398[k]? with
  | none =>
      rw [hget] at hok
      contradiction
  | some pq =>
      rw [hget] at hok
      simp only [check398Entry, hm_eq, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, bne_iff_ne, ne_eq] at hok
      rcases hok with ⟨⟨⟨⟨hp_mem, hq_mem⟩, hqp⟩, hdvd⟩, hndvd⟩
      have hp_prime := witsPrimes_prime pq.1 hp_mem
      have hq_prime := witsPrimes_prime pq.2 hq_mem
      have hq_dvd := hpc pq.1 pq.2 hp_prime hq_prime hqp (Nat.dvd_of_mod_eq_zero hdvd)
      exact hndvd (Nat.mod_eq_zero_of_dvd hq_dvd)
