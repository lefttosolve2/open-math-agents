import OMAReductions.R_oeis_a261301_R1

open OMA.S_oeis_a261301

private def nextVal (n v : ℕ) : ℕ := Int.natAbs ((v : ℤ) - (Nat.gcd v n : ℤ))

private theorem next_eq {n : ℕ} (hn : 0 < n) : a (n + 1) = nextVal n (a n) := by
  simp [a, Nat.ne_of_gt hn, nextVal]

-- If the index and the value sum to a prime, that sum stays fixed until the zero.
private theorem prime_run {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hs : a n + n = p)
    (i : ℕ) (hi : n ≤ i) : i ≤ p → a i + i = p := by
  induction i, hi using Nat.le_induction with
  | base => exact fun _ ↦ hs
  | succ i hi ih =>
    intro h
    have hip : i < p := by omega
    have hsum := ih hip.le
    have cop : Nat.Coprime (a i + i) i := hsum ▸ Nat.coprime_of_lt_prime (by omega) hip hp
    have hg : Nat.gcd (a i) i = 1 := Nat.coprime_add_self_left.mp cop
    rw [next_eq (by omega), nextVal, hg]
    omega

-- Each certified edge is one recurrence step or a whole descent to a prime index.
private def checkPath : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], n, _ => decide (3000 < n)
  | (j, w) :: rest, n, v =>
    (if j = n + 1 then decide (w = nextVal n v ∧ (v = 0 → 2 ≤ n ∧ n.minFac = n))
     else decide (j = v + n ∧ (2 ≤ j ∧ j.minFac = j) ∧ w = 0)) && checkPath rest j w

private theorem path_sound (path : List (ℕ × ℕ)) (n v : ℕ) (hn : 0 < n) (hv : a n = v)
    (hc : checkPath path n v = true) (i : ℕ) (hi : n ≤ i) (hb : i ≤ 3000) (hz : a i = 0) :
    i.Prime := by
  induction path generalizing n v with
  | nil =>
    simp only [checkPath, decide_eq_true_eq] at hc
    omega
  | cons head rest ih =>
    obtain ⟨j, w⟩ := head
    simp only [checkPath, Bool.and_eq_true] at hc
    obtain ⟨edge, tail⟩ := hc
    by_cases hj : j = n + 1
    · simp only [if_pos hj, decide_eq_true_eq, ← Nat.prime_def_minFac] at edge
      rcases hi.eq_or_lt with rfl | hlt
      · exact edge.2 (hv.symm.trans hz)
      · apply ih j w (by omega) _ tail (by omega)
        rw [hj, next_eq hn, hv, edge.1]
    · simp only [if_neg hj, decide_eq_true_eq, ← Nat.prime_def_minFac] at edge
      obtain ⟨rfl, hp, rfl⟩ := edge
      have run := prime_run hn hp (congrArg (· + n) hv)
      by_cases hlt : i < v + n
      · have hs := run i hi hlt.le
        omega
      · have hs := run (v + n) (by omega) (by omega)
        exact ih (v + n) 0 (by omega) (by omega) tail (by omega)

private def path : List (ℕ × ℕ) :=
  [(2, 0), (3, 2), (5, 0), (6, 5), (11, 0), (12, 11), (23, 0), (24, 23), (47, 0), (48, 47),
   (49, 46), (50, 45), (51, 40), (52, 39), (53, 26), (79, 0), (80, 79), (81, 78), (82, 75),
   (157, 0), (158, 157), (159, 156), (160, 153), (313, 0), (314, 313), (315, 312), (316, 309),
   (317, 308), (318, 307), (319, 306), (320, 305), (321, 300), (322, 297), (619, 0), (620, 619),
   (621, 618), (622, 615), (1237, 0), (1238, 1237), (1239, 1236), (1240, 1233), (2473, 0),
   (2474, 2473), (2475, 2472), (2476, 2469), (2477, 2468), (2478, 2467), (2479, 2466),
   (2480, 2465), (2481, 2460), (2482, 2457), (2483, 2456), (2484, 2455), (2485, 2454),
   (2486, 2453), (2487, 2442), (2488, 2439), (2489, 2438), (2490, 2437), (2491, 2436),
   (2492, 2435), (2493, 2434), (2494, 2433), (2495, 2432), (2496, 2431), (2497, 2418),
   (2498, 2417), (2499, 2416), (2500, 2415), (2501, 2410), (2502, 2409), (2503, 2406), (4909, 0)]

theorem OMA.solution : OMA.R_oeis_a261301_R1.H1 := by
  intro i hi hb hz
  exact path_sound path 1 1 (by decide) rfl (by decide +kernel) i hi hb hz
