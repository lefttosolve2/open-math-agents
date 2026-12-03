import OMAReductions.R_oeis_a235187_R1

-- Step oeis-a235187.R1.H1: hypothesis H1 of reduction oeis-a235187.R1
-- Credit: @zepedroc
-- H1 := ∀ n : ℕ, 2 < n → n ≤ 3000 → 0 < a n
--
-- Proof by a kernel-checked certificate.  `isP` is a Boolean trial-division primality test (by the
-- primes below 107, so exact below 107 ^ 2 = 11449), proved sound and complete.  `walk` validates a
-- table of pairs (p, prime(p)) by counting primes between consecutive entries (`Nat.nth_count`).
-- `allUpTo 3000` then searches, for every n, a table entry p with q = 2 n - p and
-- prime(p) + q - 1 both prime.

namespace OMA.A235187H1

open OMA.S_oeis_a235187

/-- The primes below 107. -/
def sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]

/-- `d` is not a proper divisor witness against `n`. -/
def okd (n d : ℕ) : Bool := Nat.ble n d || !(Nat.beq (n % d) 0)

/-- Boolean primality test, exact for `n < 11449` and `false` beyond. -/
def isP (n : ℕ) : Bool := Nat.ble 2 n && Nat.blt n 11449 && sp.all (okd n)

theorem okd_iff (n d : ℕ) : okd n d = true ↔ n ≤ d ∨ n % d ≠ 0 := by
  unfold okd
  rw [Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]

theorem sp_cover : ∀ m < 107, 2 ≤ m → ∃ d ∈ sp, d ≤ m ∧ m % d = 0 := by decide +kernel

theorem sp_two_le : ∀ d ∈ sp, 2 ≤ d := by decide +kernel

theorem isP_lt {n : ℕ} (h : isP n = true) : n < 11449 := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  exact h.1.2

theorem isP_sound {n : ℕ} (h : isP n = true) : Nat.Prime n := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnp
  have hm := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
  have hdvd := Nat.minFac_dvd n
  have hm2 := hm.two_le
  have hm107 : n.minFac < 107 := by nlinarith
  have hmn : n.minFac < n := by nlinarith
  obtain ⟨d, hd, hdm, hmod⟩ := sp_cover n.minFac hm107 hm2
  have hdn : d ∣ n := (Nat.dvd_of_mod_eq_zero hmod).trans hdvd
  rcases (okd_iff n d).mp (hall d hd) with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdn)

theorem isP_complete {n : ℕ} (hlt : n < 11449) (hp : Nat.Prime n) : isP n = true := by
  simp only [isP, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true]
  refine ⟨⟨hp.two_le, hlt⟩, fun d hd => (okd_iff n d).mpr ?_⟩
  by_cases hnd : n ≤ d
  · exact Or.inl hnd
  · right
    intro hmod
    have h2 := sp_two_le d hd
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

/-- The number of primes in `[a, a + k)`. -/
def cntR (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => cntR a k + (bif isP (a + k) then 1 else 0)

theorem cntR_eq (a : ℕ) : ∀ k, a + k ≤ 11449 →
    Nat.count Nat.Prime (a + k) = Nat.count Nat.Prime a + cntR a k := by
  intro k
  induction k with
  | zero => intro _; simp [cntR]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rw [← Nat.add_assoc, Nat.count_succ, h1, cntR, Nat.add_assoc]
    congr 2
    cases h : isP (a + k) with
    | true => simp [isP_sound h]
    | false =>
      have : ¬ Nat.Prime (a + k) := fun hp => by
        rw [isP_complete (by omega) hp] at h
        exact Bool.noConfusion h
      simp [this]

/-- Validates a table of pairs `(p, prime(p))`: `a` is the previous position and `c` the number of
primes below it. -/
def walk : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | a, c, e :: t =>
      Nat.ble a e.2 && isP e.2 && isP e.1 && Nat.beq (c + cntR a (e.2 - a)) (e.1 - 1) &&
        walk e.2 (e.1 - 1) t

theorem walk_sound : ∀ (t : List (ℕ × ℕ)) (a c : ℕ), Nat.count Nat.Prime a = c →
    walk a c t = true → ∀ e ∈ t, Nat.Prime e.1 ∧ pr e.1 = e.2 := by
  intro t
  induction t with
  | nil => intro a c _ _ e he; simp at he
  | cons e t ih =>
    intro a c hc hw e' he'
    simp only [walk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hw
    obtain ⟨⟨⟨⟨hle, hP⟩, hp⟩, hcnt⟩, hrest⟩ := hw
    have hPp := isP_sound hP
    have hlt := isP_lt hP
    have hcount : Nat.count Nat.Prime e.2 = e.1 - 1 := by
      have h1 := cntR_eq a (e.2 - a) (by omega)
      rw [Nat.add_sub_of_le hle, hc] at h1
      omega
    rcases List.mem_cons.mp he' with rfl | h
    · refine ⟨isP_sound hp, ?_⟩
      unfold pr
      rw [← hcount, Nat.nth_count hPp]
    · exact ih e.2 (e.1 - 1) hcount hrest e' h

/-- The pairs `(p, prime(p))` used as witnesses. -/
def T : List (ℕ × ℕ) := [(3, 5), (5, 11), (7, 17), (11, 31), (13, 41), (17, 59), (19, 67), (23, 83), (29, 109), (31, 127), (37, 157), (41, 179), (43, 191), (47, 211), (53, 241), (59, 277), (61, 283), (67, 331), (71, 353), (73, 367), (79, 401), (83, 431), (89, 461), (97, 509), (101, 547), (103, 563), (107, 587), (109, 599), (113, 617), (127, 709), (131, 739), (137, 773), (139, 797), (149, 859), (151, 877), (157, 919), (163, 967), (167, 991), (179, 1063), (181, 1087), (191, 1153), (193, 1171), (197, 1201), (199, 1217), (211, 1297), (223, 1409), (229, 1447), (233, 1471), (241, 1523), (251, 1597), (257, 1621), (263, 1669), (269, 1723), (271, 1741), (277, 1787), (283, 1847), (313, 2081), (331, 2221), (337, 2269), (347, 2341), (367, 2477), (379, 2609), (383, 2647), (389, 2683), (401, 2749), (421, 2909), (431, 3001), (439, 3067), (443, 3109), (449, 3169), (461, 3259), (491, 3517), (523, 3761), (587, 4273), (593, 4339), (613, 4517), (617, 4549), (641, 4759), (773, 5869), (863, 6691), (941, 7417), (1019, 8101)]

theorem walk_T : walk 0 0 T = true := by decide +kernel

theorem T_valid : ∀ e ∈ T, Nat.Prime e.1 ∧ pr e.1 = e.2 :=
  walk_sound T 0 0 (Nat.count_zero _) walk_T

/-- The entry `e = (p, prime(p))` is a witness for `n`. -/
def chkE (n : ℕ) (e : ℕ × ℕ) : Bool :=
  Nat.blt e.1 (2 * n) && isP (2 * n - e.1) && isP (e.2 + (2 * n - e.1) - 1)

/-- Some table entry is a witness for `n`. -/
def chk (n : ℕ) : Bool := T.any (chkE n)

/-- Every `n` with `2 < n ≤ N` has a witness. -/
def allUpTo : ℕ → Bool
  | 0 => true
  | n + 1 => (Nat.ble (n + 1) 2 || chk (n + 1)) && allUpTo n

theorem allUpTo_sound : ∀ N, allUpTo N = true → ∀ n, 2 < n → n ≤ N → chk n = true := by
  intro N
  induction N with
  | zero => intro _ n h2 hn; omega
  | succ N ih =>
    intro h n h2 hn
    simp only [allUpTo, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, hrest⟩ := h
    rcases Nat.lt_or_ge n (N + 1) with hlt | hge
    · exact ih hrest n h2 (by omega)
    · have hn' : n = N + 1 := by omega
      subst hn'
      rcases h1 with h1 | h1
      · omega
      · exact h1

theorem allUpTo_3000 : allUpTo 3000 = true := by decide +kernel

theorem pos_of_witness {n p q : ℕ} (h : P n p q) : 0 < a n := by
  unfold a
  have hfin : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply Set.Finite.subset ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n)))
    rintro ⟨x, y⟩ hxy
    have h1 : x + y = 2 * n := hxy.1
    simp only [Set.mem_prod, Set.mem_Iic]
    omega
  rw [Set.ncard_pos hfin]
  exact ⟨(p, q), h⟩

end OMA.A235187H1

open OMA.A235187H1 OMA.S_oeis_a235187 in
theorem OMA.solution : OMA.R_oeis_a235187_R1.H1 := by
  intro n h2 h3
  have hc := allUpTo_sound 3000 allUpTo_3000 n h2 h3
  simp only [chk, List.any_eq_true] at hc
  obtain ⟨e, he, hce⟩ := hc
  simp only [chkE, Bool.and_eq_true, Nat.blt_eq] at hce
  obtain ⟨⟨hlt, hq⟩, hr⟩ := hce
  obtain ⟨hp, hpr⟩ := T_valid e he
  refine pos_of_witness (p := e.1) (q := 2 * n - e.1) ⟨by omega, hp, isP_sound hq, ?_⟩
  rw [hpr]
  exact isP_sound hr
