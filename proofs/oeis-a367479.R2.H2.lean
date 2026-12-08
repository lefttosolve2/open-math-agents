import OMAReductions.R_oeis_a367479_R2

/-!
# A367479, step R2.H2: every prime up to 1000 reaches 2

`step p` is `nextPrime (p + ceilSqrt p)` when `p % 6 = 5` and `prevPrime (ceilSqrt p)`
otherwise.  The orbits of the 168 primes up to `1000` visit 171 values (the largest is
`1051`), so the statement is a finite certificate.

* `table` lists one triple `(v, w, c)` for every visited value `v ≠ 2`, where `w = step v`
  and `c = ceilSqrt v`.  The entries are sorted by distance to `2`, so every `w` is `2` or
  the first coordinate of a later entry.
* `edgeB v w c` checks `(c - 1)^2 < v ≤ c^2`, that `w` is prime, and that no other prime
  lies in the interval searched by `nextPrime` (from `v + c` up to `w`) or by `prevPrime`
  (from `w` up to `c`).  Primality is trial division (`pB`), proved equal to `Nat.Prime`
  (`pB_iff`).  `edgeB_spec` turns a passing check into `step v = w`, using the
  characterisations of `ceilSqrt` (`ceilSqrt_eq`), of `nextPrime` as an infimum and of
  `prevPrime` as a supremum.
* The kernel evaluates `chainB table` (every edge passes and points to `2` or a later entry)
  and `coverB table 1001` (every prime below `1001` is `2` or a first coordinate).
  `chainB_spec` then gives an orbit to `2` for every listed value by induction on the list.
-/

namespace OMA.Q2_oeis_a367479_R2_H2

open OMA.S_oeis_a367479

/-- Trial division from `d` with fuel `f`: `true` means no divisor `m ≥ d` with `m * m ≤ n`. -/
def ndv (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | f + 1, d => decide (n < d * d) || (decide (n % d ≠ 0) && ndv n f (d + 1))

/-- Boolean primality test by trial division. -/
def pB (n : ℕ) : Bool := decide (2 ≤ n) && ndv n n 2

theorem ndv_sound (n : ℕ) :
    ∀ f d, ndv n f d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h m hdm hmn
    simp only [ndv, decide_eq_true_eq] at h
    have := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmn hdvd
    simp only [ndv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · have := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with heq | hlt
      · subst heq
        exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h2 m hlt hmn hdvd

theorem ndv_complete (n : ℕ) :
    ∀ f d, n < (d + f) * (d + f) → (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) →
      ndv n f d = true := by
  intro f
  induction f with
  | zero =>
    intro d hlt _
    simp only [ndv, decide_eq_true_eq]
    simpa using hlt
  | succ f ih =>
    intro d hlt hno
    simp only [ndv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hd : n < d * d
    · exact Or.inl hd
    · refine Or.inr ⟨?_, ?_⟩
      · intro h0
        exact hno d le_rfl (by omega) (Nat.dvd_of_mod_eq_zero h0)
      · apply ih (d + 1)
        · have e : d + 1 + f = d + (f + 1) := by omega
          rw [e]
          exact hlt
        · intro m hm hmn
          exact hno m (by omega) hmn

theorem pB_iff (n : ℕ) : pB n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [pB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hn⟩ := h
    have hno := ndv_sound n n 2 hn
    by_contra hnp
    have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    exact hno (Nat.minFac n) hmp.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)
  · intro hp
    simp only [pB, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hp.two_le, ndv_complete n n 2 ?_ ?_⟩
    · nlinarith
    · intro m hm hmn hdvd
      rcases hp.eq_one_or_self_of_dvd m hdvd with h | h
      · omega
      · rw [h] at hm hmn
        nlinarith

/-- `allNP a k`: none of `a, a + 1, …, a + k - 1` is prime. -/
def allNP : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => !pB a && allNP (a + 1) k

theorem allNP_spec : ∀ k a, allNP a k = true → ∀ q, a ≤ q → q < a + k → ¬ q.Prime := by
  intro k
  induction k with
  | zero =>
    intro a _ q h1 h2
    omega
  | succ k ih =>
    intro a h q h1 h2 hq
    simp only [allNP, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ha, hrest⟩ := h
    rcases Nat.eq_or_lt_of_le h1 with heq | hlt
    · subst heq
      have ht := (pB_iff a).2 hq
      rw [ha] at ht
      exact Bool.false_ne_true ht
    · exact ih (a + 1) hrest q hlt (by omega) hq

theorem ceilSqrt_eq {n c : ℕ} (hc : 1 ≤ c) (h1 : (c - 1) * (c - 1) < n) (h2 : n ≤ c * c) :
    ceilSqrt n = c := by
  unfold ceilSqrt
  apply le_antisymm
  · rw [Nat.ceil_le, Real.sqrt_le_left (by positivity), sq]
    exact_mod_cast h2
  · have hlt : c - 1 < ⌈Real.sqrt (n : ℝ)⌉₊ := by
      rw [Nat.lt_ceil, Real.lt_sqrt (by positivity), sq]
      exact_mod_cast h1
    omega

theorem nextPrime_eq {x p : ℕ} (hp : p.Prime) (hxp : x ≤ p)
    (hno : ∀ q, x ≤ q → q < p → ¬ q.Prime) : nextPrime x = p := by
  unfold nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hp, hxp⟩
  · refine le_csInf ⟨p, hp, hxp⟩ ?_
    rintro q ⟨hq, hxq⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hno q hxq hlt hq

theorem prevPrime_eq {x p : ℕ} (hp : p.Prime) (hpx : p ≤ x)
    (hno : ∀ q, p < q → q ≤ x → ¬ q.Prime) : prevPrime x = p := by
  unfold prevPrime
  apply le_antisymm
  · refine csSup_le ⟨p, hp, hpx⟩ ?_
    rintro q ⟨hq, hqx⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hno q hlt hqx hq
  · exact le_csSup ⟨x, fun q hq => hq.2⟩ ⟨hp, hpx⟩

/-- Certificate that `step v = w`, with `c = ceilSqrt v`. -/
def edgeB (v w c : ℕ) : Bool :=
  decide (1 ≤ c) && decide ((c - 1) * (c - 1) < v) && decide (v ≤ c * c) && pB w &&
    (if v % 6 = 5 then decide (v + c ≤ w) && allNP (v + c) (w - (v + c))
      else decide (w ≤ c) && allNP (w + 1) (c - w))

theorem edgeB_spec {v w c : ℕ} (h : edgeB v w c = true) : step v = w := by
  unfold edgeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hc, h1⟩, h2⟩, hw⟩, h3⟩ := h
  have hwp : w.Prime := (pB_iff w).1 hw
  rw [step, ceilSqrt_eq hc h1 h2]
  split_ifs at h3 ⊢ with hv
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    exact nextPrime_eq hwp h4 (fun q hq1 hq2 => allNP_spec _ _ h5 q hq1 (by omega))
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    obtain ⟨h4, h5⟩ := h3
    exact prevPrime_eq hwp h4 (fun q hq1 hq2 => allNP_spec _ _ h5 q (by omega) (by omega))

/-- Is `a` the first coordinate of some entry? -/
def memB (a : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | e :: rest => decide (e.1 = a) || memB a rest

theorem memB_spec (a : ℕ) : ∀ L, memB a L = true → ∃ e ∈ L, e.1 = a := by
  intro L
  induction L with
  | nil =>
    intro h
    simp [memB] at h
  | cons e rest ih =>
    intro h
    simp only [memB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨e', he', h'⟩ := ih h
      exact ⟨e', by simp [he'], h'⟩

/-- Every edge passes and points to `2` or to the first coordinate of a later entry. -/
def chainB : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | e :: rest =>
    edgeB e.1 e.2.1 e.2.2 && (decide (e.2.1 = 2) || memB e.2.1 rest) && chainB rest

theorem chainB_spec : ∀ L, chainB L = true → ∀ e ∈ L, ∃ r, step^[r] e.1 = 2 := by
  intro L
  induction L with
  | nil =>
    intro _ e he
    simp at he
  | cons e rest ih =>
    intro h e' he'
    simp only [chainB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hedge, hnext⟩, hrest⟩ := h
    rcases List.mem_cons.1 he' with heq | hmem
    · rw [heq]
      have hs : step e.1 = e.2.1 := edgeB_spec hedge
      rcases hnext with h2 | hm
      · exact ⟨1, by rw [Function.iterate_one, hs, h2]⟩
      · obtain ⟨e'', he'', heq''⟩ := memB_spec _ rest hm
        obtain ⟨r, hr⟩ := ih hrest e'' he''
        exact ⟨r + 1, by rw [Function.iterate_succ_apply, hs, ← heq'', hr]⟩
    · exact ih hrest e' hmem

/-- Every prime below `N` is `2` or a first coordinate. -/
def coverB (L : List (ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | n + 1 => (!pB n || decide (n = 2) || memB n L) && coverB L n

theorem coverB_spec (L : List (ℕ × ℕ × ℕ)) :
    ∀ N, coverB L N = true → ∀ p, p < N → p.Prime → p = 2 ∨ memB p L = true := by
  intro N
  induction N with
  | zero =>
    intro _ p hp
    exact absurd hp (Nat.not_lt_zero p)
  | succ N ih =>
    intro h p hp hprime
    simp only [coverB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨hN, hrest⟩ := h
    rcases Nat.lt_or_ge p N with hlt | hge
    · exact ih hrest p hlt hprime
    · have hpN : p = N := by omega
      subst hpN
      rcases hN with (h1 | h2) | h3
      · have ht := (pB_iff p).2 hprime
        rw [h1] at ht
        exact absurd ht Bool.false_ne_true
      · exact Or.inl h2
      · exact Or.inr h3

/-- The triples `(v, step v, ceilSqrt v)` for all values visited from primes `≤ 1000`. -/
def table : List (ℕ × ℕ × ℕ) :=
  [(227, 251, 16), (233, 251, 16), (761, 797, 28), (881, 911, 30), (251, 269, 16),
    (797, 827, 29), (911, 947, 31), (269, 293, 17), (827, 857, 29), (947, 983, 31),
    (293, 311, 18), (401, 431, 21), (857, 887, 30), (941, 977, 31), (983, 1019, 32),
    (89, 101, 10), (311, 331, 18), (317, 337, 18), (347, 367, 19), (353, 373, 19),
    (359, 379, 19), (383, 409, 20), (389, 409, 20), (419, 443, 21), (431, 457, 21),
    (863, 907, 30), (887, 919, 30), (929, 967, 31), (953, 991, 31), (971, 1009, 32),
    (977, 1009, 32), (1019, 1051, 32), (101, 113, 11), (331, 19, 19), (337, 19, 19),
    (349, 19, 19), (367, 19, 20), (373, 19, 20), (379, 19, 20), (397, 19, 20), (409, 19, 21),
    (421, 19, 21), (433, 19, 21), (439, 19, 21), (443, 467, 22), (457, 19, 22), (463, 19, 22),
    (907, 31, 31), (919, 31, 31), (937, 31, 31), (967, 31, 32), (991, 31, 32), (997, 31, 32),
    (1009, 31, 32), (1051, 31, 33), (19, 5, 5), (31, 5, 6), (107, 127, 11), (113, 127, 11),
    (239, 257, 16), (263, 281, 17), (449, 479, 22), (467, 491, 22), (653, 683, 26),
    (743, 773, 28), (5, 11, 3), (103, 11, 11), (109, 11, 11), (127, 11, 12), (139, 11, 12),
    (257, 277, 17), (281, 307, 17), (479, 503, 22), (491, 521, 23), (557, 587, 24),
    (563, 587, 24), (569, 593, 24), (683, 719, 27), (773, 809, 28), (11, 17, 4), (271, 17, 17),
    (277, 17, 17), (283, 17, 17), (307, 17, 18), (313, 17, 18), (461, 487, 22), (503, 541, 23),
    (509, 541, 23), (521, 547, 23), (587, 613, 25), (593, 619, 25), (599, 631, 25),
    (617, 643, 25), (641, 673, 26), (647, 673, 26), (659, 691, 26), (677, 709, 27),
    (701, 733, 27), (719, 751, 27), (809, 839, 29), (17, 23, 5), (487, 23, 23), (499, 23, 23),
    (523, 23, 23), (541, 23, 24), (547, 23, 24), (571, 23, 24), (577, 23, 25), (601, 23, 25),
    (607, 23, 25), (613, 23, 25), (619, 23, 25), (631, 23, 26), (643, 23, 26), (661, 23, 26),
    (673, 23, 26), (691, 23, 27), (709, 23, 27), (727, 23, 27), (733, 23, 28), (739, 23, 28),
    (751, 23, 28), (757, 23, 28), (769, 23, 28), (821, 853, 29), (839, 877, 29), (23, 29, 5),
    (41, 53, 7), (47, 59, 7), (71, 83, 9), (131, 149, 12), (137, 149, 12), (173, 191, 14),
    (787, 29, 29), (811, 29, 29), (823, 29, 29), (829, 29, 29), (853, 29, 30), (859, 29, 30),
    (877, 29, 30), (883, 29, 30), (29, 37, 6), (53, 61, 8), (59, 67, 8), (83, 97, 10),
    (149, 163, 13), (167, 181, 13), (179, 193, 14), (191, 211, 14), (197, 223, 15), (37, 7, 7),
    (43, 7, 7), (61, 7, 8), (67, 7, 9), (73, 7, 9), (79, 7, 9), (97, 7, 10), (151, 13, 13),
    (157, 13, 13), (163, 13, 13), (181, 13, 14), (193, 13, 14), (199, 13, 15), (211, 13, 15),
    (223, 13, 15), (229, 13, 16), (241, 13, 16), (7, 3, 3), (13, 3, 4), (3, 2, 2)]

theorem chain_ok : chainB table = true := by decide +kernel

theorem cover_ok : coverB table 1001 = true := by decide +kernel

theorem small_primes_reach_two : OMA.R_oeis_a367479_R2.H2 := by
  intro p hp hprime
  rcases coverB_spec table 1001 cover_ok p (by omega) hprime with h2 | hm
  · exact ⟨0, h2⟩
  · obtain ⟨e, he, rfl⟩ := memB_spec p table hm
    exact chainB_spec table chain_ok e he

end OMA.Q2_oeis_a367479_R2_H2

theorem OMA.solution : OMA.R_oeis_a367479_R2.H2 :=
  OMA.Q2_oeis_a367479_R2_H2.small_primes_reach_two
