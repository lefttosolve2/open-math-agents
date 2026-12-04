import OMAReductions.R_oeis_a237706_R1

-- Credit: @walterreade

namespace A237706H1

private def oddPrimes59 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]

private lemma oddPrimes59_sorted : oddPrimes59.Pairwise (· ≤ ·) := by decide

private lemma oddPrimes59_ge2 : ∀ d ∈ oddPrimes59, 2 ≤ d := by decide

set_option maxRecDepth 2000 in
private lemma oddPrimes59_complete :
    ∀ p : Fin 59, p.val.Prime → p.val ≠ 2 → p.val ∈ oddPrimes59 := by decide

private def noDivList (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds =>
    match Nat.ble (Nat.add n 1) (Nat.mul d d) with
    | true => true
    | false =>
      match Nat.beq (Nat.mod n d) 0 with
      | true => false
      | false => noDivList n ds

private lemma noDivList_true_sound :
    ∀ (L : List ℕ) (n : ℕ), L.Pairwise (· ≤ ·) → noDivList n L = true →
      ∀ d ∈ L, d * d ≤ n → ¬ (d ∣ n)
  | [], _, _, _, _, hd, _ => nomatch hd
  | a :: ds, n, hpw, h, d, hd, hsq => by
    dsimp only [noDivList] at h
    cases hle : Nat.ble (Nat.add n 1) (Nat.mul a a) <;> rw [hle] at h
    · dsimp only at h
      cases hmod : Nat.beq (Nat.mod n a) 0 <;> rw [hmod] at h
      · dsimp only at h
        rcases List.mem_cons.mp hd with rfl | hmem
        · intro hdvd
          have hm0 : Nat.mod n d = 0 := Nat.mod_eq_zero_of_dvd hdvd
          rw [hm0] at hmod; exact Bool.noConfusion hmod
        · exact noDivList_true_sound ds n (List.pairwise_cons.mp hpw).2 h d hmem hsq
      · dsimp only at h; exact Bool.noConfusion h
    · have hgt : n + 1 ≤ a * a := by
        have := Nat.le_of_ble_eq_true hle; simpa only [Nat.add_eq, Nat.mul_eq] using this
      have hae : a ≤ d := by
        rcases List.mem_cons.mp hd with rfl | hmem
        · exact le_rfl
        · exact (List.pairwise_cons.mp hpw).1 d hmem
      have : a * a ≤ d * d := Nat.mul_le_mul hae hae
      omega

private lemma noDivList_false_sound :
    ∀ (L : List ℕ) (n : ℕ), (∀ d ∈ L, 2 ≤ d) → noDivList n L = false → ¬ n.Prime
  | [], _, _, h => Bool.noConfusion h
  | a :: ds, n, hge, h => by
    dsimp only [noDivList] at h
    cases hle : Nat.ble (Nat.add n 1) (Nat.mul a a) <;> rw [hle] at h
    · dsimp only at h
      cases hmod : Nat.beq (Nat.mod n a) 0 <;> rw [hmod] at h
      · dsimp only at h
        exact noDivList_false_sound ds n (fun x hx => hge x (List.mem_cons_of_mem a hx)) h
      · have hsq : a * a ≤ n := by
          by_contra hc
          have hbl : Nat.ble (Nat.add n 1) (Nat.mul a a) = true := Nat.ble_eq.mpr (by simp only [Nat.add_eq, Nat.mul_eq]; omega)
          rw [hbl] at hle; exact Bool.noConfusion hle
        have ha2 : 2 ≤ a := hge a List.mem_cons_self
        have hdvd : a ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
        have halt : a < n := by nlinarith
        exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) halt
    · dsimp only at h; exact Bool.noConfusion h

private def isPrime59 (n : ℕ) : Bool :=
  match Nat.beq n 2 with
  | true => true
  | false =>
    match Nat.ble 3 n with
    | false => false
    | true =>
      match Nat.ble (Nat.add n 1) 3481 with
      | false => false
      | true =>
        match Nat.beq (Nat.mod n 2) 1 with
        | false => false
        | true => noDivList n oddPrimes59

private lemma isPrime59_sound {n : ℕ} (h : isPrime59 n = true) : n.Prime := by
  dsimp only [isPrime59] at h
  cases h2 : Nat.beq n 2 <;> rw [h2] at h
  · dsimp only at h
    cases h3 : Nat.ble 3 n <;> rw [h3] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hlt : Nat.ble (Nat.add n 1) 3481 <;> rw [hlt] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        cases hodd : Nat.beq (Nat.mod n 2) 1 <;> rw [hodd] at h
        · dsimp only at h; exact Bool.noConfusion h
        · dsimp only at h
          have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true h3
          have hnlt : n < 59 * 59 := by
            have := Nat.le_of_ble_eq_true hlt; simp only [Nat.add_eq] at this; omega
          have hmod1 : n % 2 = 1 := Nat.eq_of_beq_eq_true hodd
          by_contra hnp
          have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hsq : n.minFac * n.minFac ≤ n := by
            have := Nat.minFac_sq_le_self (by omega) hnp; simpa [sq] using this
          have hplt : n.minFac < 59 := by nlinarith
          have hne2 : n.minFac ≠ 2 := by intro heq; rw [heq] at hdvd; omega
          have hmem : n.minFac ∈ oddPrimes59 := oddPrimes59_complete ⟨n.minFac, hplt⟩ hp hne2
          exact noDivList_true_sound oddPrimes59 n oddPrimes59_sorted h n.minFac hmem hsq hdvd
  · rw [Nat.eq_of_beq_eq_true h2]; exact Nat.prime_two

private lemma isPrime59_false_sound {n : ℕ} (hle : n ≤ 3000) (h : isPrime59 n = false) : ¬ n.Prime := by
  dsimp only [isPrime59] at h
  cases h2 : Nat.beq n 2 <;> rw [h2] at h
  · dsimp only at h
    have hne2 : n ≠ 2 := fun he => by subst he; simp at h2
    cases h3 : Nat.ble 3 n <;> rw [h3] at h
    · have hnlt3 : n < 3 := by
        by_contra hc; have : Nat.ble 3 n = true := Nat.ble_eq.mpr (by omega); rw [this] at h3; exact Bool.noConfusion h3
      intro hp; have := hp.two_le; omega
    · dsimp only at h
      have hn3 : 3 ≤ n := Nat.le_of_ble_eq_true h3
      have hlt : Nat.ble (Nat.add n 1) 3481 = true := Nat.ble_eq.mpr (by simp only [Nat.add_eq]; omega)
      rw [hlt] at h; dsimp only at h
      cases hodd : Nat.beq (Nat.mod n 2) 1 <;> rw [hodd] at h
      · have hev : 2 ∣ n := by
          have : n % 2 ≠ 1 := fun h1 => by
            have : Nat.mod n 2 = 1 := h1
            rw [this] at hodd; exact Bool.noConfusion hodd
          omega
        exact Nat.not_prime_of_dvd_of_lt hev (by omega) (by omega)
      · dsimp only at h
        exact noDivList_false_sound oddPrimes59 n oddPrimes59_ge2 h
  · dsimp only at h; exact Bool.noConfusion h

private lemma primeCounting_step {x : ℕ} (hle : x + 1 ≤ 3000) :
    Nat.primeCounting (x + 1) = Nat.primeCounting x + (if isPrime59 (x + 1) = true then 1 else 0) := by
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  cases hp : isPrime59 (x + 1)
  · simp [isPrime59_false_sound hle hp]
  · simp [isPrime59_sound hp]

private abbrev GoodPi (d : ℕ) : Prop := IsSquare (Nat.primeCounting d)

private def checkGood (pi r : ℕ) : Bool := Nat.beq (Nat.mul r r) pi

private lemma checkGood_sound {d pi r : ℕ} (hpi : Nat.primeCounting d = pi)
    (h : checkGood pi r = true) : GoodPi d := by
  refine ⟨r, ?_⟩
  rw [hpi]
  exact (Nat.eq_of_beq_eq_true h).symm

private def scanPi (x pi : ℕ) : ℕ → List (ℕ × ℕ) → Option ℕ
  | 0, [] => some pi
  | 0, _ :: _ => none
  | cnt + 1, targets =>
    let pi' := match Nat.beq x 0 with
      | true => 0
      | false => match isPrime59 x with | true => Nat.add pi 1 | false => pi
    match targets with
    | (d, aux) :: rest =>
      match Nat.beq x d with
      | true =>
        match checkGood pi' aux with
        | false => none
        | true => scanPi (Nat.add x 1) pi' cnt rest
      | false => scanPi (Nat.add x 1) pi' cnt ((d, aux) :: rest)
    | [] => scanPi (Nat.add x 1) pi' cnt []

private lemma scanPi_sound :
    ∀ (cnt x pi endPi : ℕ) (targets : List (ℕ × ℕ)),
      x + cnt ≤ 3001 →
      (x = 0 → pi = 0) →
      (0 < x → Nat.primeCounting (x - 1) = pi) →
      scanPi x pi cnt targets = some endPi →
      Nat.primeCounting (x + cnt - 1) = endPi ∧
      ∀ p ∈ targets, GoodPi p.1
  | 0, x, pi, endPi, [], _, hx0, hxpos, h => by
    dsimp only [scanPi] at h
    injection h with he; subst he
    refine ⟨?_, fun _ hp => nomatch hp⟩
    by_cases hx : x = 0
    · subst hx; simp [hx0 rfl]
    · simpa using hxpos (by omega)
  | 0, _, _, _, _ :: _, _, _, _, h => by dsimp only [scanPi] at h; cases h
  | cnt + 1, x, pi, endPi, targets, hle, hx0, hxpos, h => by
    dsimp only [scanPi] at h
    have hpi' : Nat.primeCounting x =
        (match Nat.beq x 0 with
         | true => 0
         | false => match isPrime59 x with | true => Nat.add pi 1 | false => pi) := by
      cases x with
      | zero => rfl
      | succ x' =>
        have hstep := primeCounting_step (x := x') (by omega)
        have hprev := hxpos (by omega)
        simp only [Nat.add_sub_cancel] at hprev
        rw [hstep, hprev]
        have hne0 : Nat.beq (x' + 1) 0 = false := rfl
        rw [hne0]; cases isPrime59 (x' + 1) <;> simp [Nat.add_eq]
    set pi' := match Nat.beq x 0 with
      | true => 0
      | false => match isPrime59 x with | true => Nat.add pi 1 | false => pi
    cases targets with
    | nil =>
      dsimp only at h
      have ih := scanPi_sound cnt (x + 1) pi' endPi [] (by omega) (by omega)
        (fun _ => by simpa using hpi') (by simpa only [Nat.add_eq] using h)
      refine ⟨by simpa [show x + 1 + cnt - 1 = x + (cnt + 1) - 1 by omega] using ih.1,
        fun _ hp => nomatch hp⟩
    | cons head rest =>
      rcases head with ⟨d, aux⟩
      dsimp only at h
      cases hxd : Nat.beq x d <;> rw [hxd] at h
      · dsimp only at h
        have ih := scanPi_sound cnt (x + 1) pi' endPi ((d, aux) :: rest) (by omega) (by omega)
          (fun _ => by simpa using hpi') (by simpa only [Nat.add_eq] using h)
        exact ⟨by simpa [show x + 1 + cnt - 1 = x + (cnt + 1) - 1 by omega] using ih.1, ih.2⟩
      · dsimp only at h
        cases hcg : checkGood pi' aux <;> rw [hcg] at h
        · dsimp only at h; cases h
        · dsimp only at h
          have hxdeq : x = d := Nat.eq_of_beq_eq_true hxd
          subst hxdeq
          have ih := scanPi_sound cnt (x + 1) pi' endPi rest (by omega) (by omega)
            (fun _ => by simpa using hpi') (by simpa only [Nat.add_eq] using h)
          refine ⟨by simpa [show x + 1 + cnt - 1 = x + (cnt + 1) - 1 by omega] using ih.1, ?_⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact checkGood_sound hpi' hcg
          · exact ih.2 p hmem

private def scanPiBlocks (x pi : ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (cnt, midPi, ts) :: rest =>
    match scanPi x pi cnt ts with
    | none => false
    | some p' =>
      match Nat.beq p' midPi with
      | false => false
      | true => scanPiBlocks (Nat.add x cnt) midPi rest

private lemma scanPiBlocks_sound :
    ∀ (B : List (ℕ × ℕ × List (ℕ × ℕ))) (x pi : ℕ),
      x + (B.map (fun b => b.1)).sum ≤ 3001 →
      (x = 0 → pi = 0) →
      (0 < x → Nat.primeCounting (x - 1) = pi) →
      scanPiBlocks x pi B = true →
      ∀ b ∈ B, ∀ p ∈ b.2.2, GoodPi p.1
  | [], _, _, _, _, _, _, _, hb, _, _ => nomatch hb
  | (cnt, midPi, ts) :: rest, x, pi, hle, hx0, hxpos, h, b, hb, p, hp => by
    dsimp only [scanPiBlocks] at h
    cases hs : scanPi x pi cnt ts with
    | none => rw [hs] at h; exact Bool.noConfusion h
    | some p' =>
      rw [hs] at h; dsimp only at h
      cases heq : Nat.beq p' midPi <;> rw [heq] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hpeq : p' = midPi := Nat.eq_of_beq_eq_true heq
        subst hpeq
        simp only [List.map_cons, List.sum_cons] at hle
        have hstep := scanPi_sound cnt x pi p' ts (by omega) hx0 hxpos hs
        rcases List.mem_cons.mp hb with rfl | hmem
        · exact hstep.2 p hp
        · exact scanPiBlocks_sound rest (x + cnt) p' (by omega)
            (fun hxc => by
              have hcnt0 : cnt = 0 := by omega
              have hx0' : x = 0 := by omega
              subst hcnt0; subst hx0'
              have := hstep.1; simp at this; exact this.symm)
            (fun _ => hstep.1)
            (by simpa only [Nat.add_eq] using h) b hmem p hp

private def piBlocks : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (50, 15, [(1, 0), (2, 1), (7, 2), (8, 2), (9, 2), (10, 2), (23, 3), (24, 3), (25, 3), (26, 3), (27, 3), (28, 3)]),
  (50, 25, [(53, 4), (54, 4), (55, 4), (56, 4), (57, 4), (58, 4), (97, 5), (98, 5), (99, 5)]),
  (50, 35, [(100, 5)]),
  (50, 46, [(151, 6), (152, 6), (153, 6), (154, 6), (155, 6), (156, 6)]),
  (50, 53, [(227, 7), (228, 7)]),
  (50, 62, []),
  (50, 70, [(311, 8), (312, 8)]),
  (50, 78, []),
  (50, 87, [(419, 9), (420, 9)]),
  (50, 95, []),
  (50, 101, [(541, 10), (542, 10), (543, 10), (544, 10), (545, 10), (546, 10)]),
  (50, 109, []),
  (50, 118, []),
  (50, 125, [(661, 11), (662, 11), (663, 11), (664, 11), (665, 11), (666, 11), (667, 11), (668, 11)]),
  (50, 132, []),
  (50, 139, []),
  (50, 146, []),
  (50, 154, []),
  (50, 161, []),
  (50, 168, []),
  (13, 169, [(1011, 13), (1012, 13)])
]

private lemma piBlocks_ok : scanPiBlocks 0 0 piBlocks = true := rfl

private def offsetTable : List ℕ :=
  [1, 2, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 53, 54, 55, 56, 57, 58, 97, 98, 99, 100, 151, 152, 153, 154, 155, 156, 227, 228, 311, 312, 419, 420, 541, 542, 543, 544, 545, 546, 661, 662, 663, 664, 665, 666, 667, 668, 1011, 1012]

private lemma offsetTable_eq :
    offsetTable = (piBlocks.flatMap (fun b => b.2.2)).map Prod.fst := rfl

private lemma offsetTable_ok : ∀ d ∈ offsetTable, GoodPi d := by
  intro d hd
  rw [offsetTable_eq, List.mem_map] at hd
  rcases hd with ⟨p, hp, rfl⟩
  rw [List.mem_flatMap] at hp
  rcases hp with ⟨b, hb, hpb⟩
  exact scanPiBlocks_sound piBlocks 0 0 (by decide) (fun _ => rfl) (fun h => by omega) piBlocks_ok b hb p hpb

private def lookupD (i : ℕ) : List ℕ → Option ℕ
  | [] => none
  | x :: xs =>
    match i with
    | 0 => some x
    | j + 1 => lookupD j xs

private lemma lookupD_mem : ∀ (L : List ℕ) (i d : ℕ), lookupD i L = some d → d ∈ L
  | [], _, _, h => by simp [lookupD] at h
  | a :: xs, 0, d, h => by dsimp only [lookupD] at h; cases h; exact List.mem_cons_self
  | a :: xs, j + 1, d, h => by
    dsimp only [lookupD] at h; exact List.mem_cons_of_mem a (lookupD_mem xs j d h)

private def isExc (n : ℕ) : Bool :=
  ([3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149] : List ℕ).any (fun x => Nat.beq n x)

private lemma isExc_sound {n : ℕ} (h : isExc n = true) :
    n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ) := by
  have : ∀ x ∈ ([3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149] : List ℕ), x ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ) := by decide
  dsimp only [isExc] at h
  obtain ⟨x, hx, hbeq⟩ := List.any_eq_true.mp h
  rw [Nat.eq_of_beq_eq_true hbeq]
  exact this x hx

private lemma P_finite (n : ℕ) : ({t : ℕ | OMA.S_oeis_a237706.P n t}).Finite := by
  apply (Finset.range n).finite_toSet.subset
  intro p hp
  exact Finset.mem_range.mpr hp.2.1

private def checkPair (n i1 i2 : ℕ) : Bool :=
  match lookupD i1 offsetTable with
  | none => false
  | some d1 =>
    match Nat.ble 1 d1 && Nat.ble (Nat.add d1 1) n with
    | false => false
    | true =>
      match isPrime59 (Nat.sub n d1) with
      | false => false
      | true =>
        match isExc n with
        | true => true
        | false =>
          match lookupD i2 offsetTable with
          | none => false
          | some d2 =>
            match Nat.ble 1 d2 && Nat.ble (Nat.add d2 1) n with
            | false => false
            | true =>
              match Nat.beq d1 d2 with
              | true => false
              | false => isPrime59 (Nat.sub n d2)

private lemma checkPair_sound {n i1 i2 : ℕ} (h : checkPair n i1 i2 = true) :
    0 < OMA.S_oeis_a237706.a n ∧ (OMA.S_oeis_a237706.a n = 1 → n ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ)) := by
  dsimp only [checkPair] at h
  cases h1 : lookupD i1 offsetTable with
  | none => rw [h1] at h; exact Bool.noConfusion h
  | some d1 =>
    rw [h1] at h; dsimp only at h
    cases hlt1 : (Nat.ble 1 d1 && Nat.ble (Nat.add d1 1) n) <;> rw [hlt1] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hp1 : isPrime59 (Nat.sub n d1) <;> rw [hp1] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        simp only [Bool.and_eq_true] at hlt1
        have hd1pos : 1 ≤ d1 := Nat.le_of_ble_eq_true hlt1.1
        have hd1lt : d1 < n := by
          have := Nat.le_of_ble_eq_true hlt1.2; simp only [Nat.add_eq] at this; omega
        have hP1 : OMA.S_oeis_a237706.P n (n - d1) := by
          have hgp := offsetTable_ok d1 (lookupD_mem offsetTable i1 d1 h1)
          have hpr := isPrime59_sound hp1
          have hsub : n - (n - d1) = d1 := by omega
          exact ⟨hpr, by omega, by simpa only [hsub] using hgp⟩
        have hpos : 0 < OMA.S_oeis_a237706.a n := by
          exact (Set.ncard_pos (P_finite n)).mpr ⟨n - d1, hP1⟩
        refine ⟨hpos, ?_⟩
        cases he : isExc n <;> rw [he] at h
        · dsimp only at h
          cases h2 : lookupD i2 offsetTable with
          | none => rw [h2] at h; exact Bool.noConfusion h
          | some d2 =>
            rw [h2] at h; dsimp only at h
            cases hlt2 : (Nat.ble 1 d2 && Nat.ble (Nat.add d2 1) n) <;> rw [hlt2] at h
            · dsimp only at h; exact Bool.noConfusion h
            · dsimp only at h
              cases hne : Nat.beq d1 d2 <;> rw [hne] at h
              · dsimp only at h
                simp only [Bool.and_eq_true] at hlt2
                have hd2pos : 1 ≤ d2 := Nat.le_of_ble_eq_true hlt2.1
                have hd2lt : d2 < n := by
                  have := Nat.le_of_ble_eq_true hlt2.2; simp only [Nat.add_eq] at this; omega
                have hP2 : OMA.S_oeis_a237706.P n (n - d2) := by
                  have hgp := offsetTable_ok d2 (lookupD_mem offsetTable i2 d2 h2)
                  have hpr := isPrime59_sound h
                  have hsub : n - (n - d2) = d2 := by omega
                  exact ⟨hpr, by omega, by simpa only [hsub] using hgp⟩
                have hdiff : n - d1 ≠ n - d2 := by
                  intro heq
                  have hd : d1 = d2 := by omega
                  subst hd; simp at hne
                intro ha1
                exfalso
                have hsub : ({n - d1, n - d2} : Set ℕ) ⊆ {t : ℕ | OMA.S_oeis_a237706.P n t} := by
                  intro x hx; rcases hx with rfl | rfl; exact hP1; exact hP2
                have h2le : 2 ≤ OMA.S_oeis_a237706.a n := by
                  calc 2 = ({n - d1, n - d2} : Set ℕ).ncard := (Set.ncard_pair hdiff).symm
                    _ ≤ OMA.S_oeis_a237706.a n := Set.ncard_le_ncard hsub (P_finite n)
                omega
              · dsimp only at h; exact Bool.noConfusion h
        · intro _; exact isExc_sound he

private def checkRow (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (i1, i2) :: rest =>
    match checkPair n i1 i2 with
    | false => false
    | true => checkRow (Nat.add n 1) rest

private lemma checkRow_sound :
    ∀ (L : List (ℕ × ℕ)) (n : ℕ), checkRow n L = true →
      ∀ j, n ≤ j → j < n + L.length →
        0 < OMA.S_oeis_a237706.a j ∧ (OMA.S_oeis_a237706.a j = 1 → j ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ))
  | [], _, _, _, h1, h2 => by simp at h2; omega
  | (i1, i2) :: rest, n, h, j, hj1, hj2 => by
    dsimp only [checkRow] at h
    cases hp : checkPair n i1 i2 <;> rw [hp] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      by_cases hjn : j = n
      · subst hjn; exact checkPair_sound hp
      · simp only [List.length_cons] at hj2
        exact checkRow_sound rest (n + 1) (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def checkBlocks (n : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (cnt, L) :: rest =>
    match Nat.beq L.length cnt with
    | false => false
    | true =>
      match checkRow n L with
      | false => false
      | true => checkBlocks (Nat.add n cnt) rest

private lemma checkBlocks_sound :
    ∀ (B : List (ℕ × List (ℕ × ℕ))) (n tot : ℕ),
      (B.map (fun b => b.1)).sum = tot →
      checkBlocks n B = true →
      ∀ j, n ≤ j → j < n + tot →
        0 < OMA.S_oeis_a237706.a j ∧ (OMA.S_oeis_a237706.a j = 1 → j ∈ ({3, 5, 6, 7, 8, 16, 17, 22, 23, 148, 149} : Finset ℕ))
  | [], n, tot, htot, _, j, h1, h2 => by
    simp only [List.map_nil, List.sum_nil] at htot; omega
  | (cnt, L) :: rest, n, tot, htot, h, j, h1, h2 => by
    dsimp only [checkBlocks] at h
    cases hlen : Nat.beq L.length cnt <;> rw [hlen] at h
    · dsimp only at h; exact Bool.noConfusion h
    · dsimp only at h
      cases hrow : checkRow n L <;> rw [hrow] at h
      · dsimp only at h; exact Bool.noConfusion h
      · dsimp only at h
        have hL : L.length = cnt := Nat.eq_of_beq_eq_true hlen
        simp only [List.map_cons, List.sum_cons] at htot
        by_cases hj : j < n + cnt
        · exact checkRow_sound L n hrow j h1 (by omega)
        · exact checkBlocks_sound rest (n + cnt) (tot - cnt) (by omega)
            (by simpa only [Nat.add_eq] using h) j (by omega) (by omega)

private def witnessBlocks : List (ℕ × List (ℕ × ℕ)) := [
  (50, [(0, 0), (0, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 2), (2, 3), (3, 4), (0, 2), (1, 3), (0, 2), (1, 3), (4, 4), (5, 5), (0, 2), (1, 3), (0, 2), (1, 3), (4, 4), (5, 5), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (0, 2), (1, 3), (0, 4), (1, 5), (6, 10), (7, 11), (2, 6), (3, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 6), (1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6)]),
  (50, [(5, 7), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13), (0, 2), (1, 3), (0, 4), (1, 5), (6, 10), (7, 11), (2, 6), (3, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 6), (5, 7), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (4, 8), (5, 9), (6, 10), (7, 11), (2, 6), (3, 7), (0, 4), (1, 5), (10, 12), (11, 13), (0, 6)]),
  (50, [(1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 16), (5, 17), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (6, 8), (7, 9), (0, 8), (1, 9), (6, 10), (7, 11), (0, 6), (1, 7), (2, 8), (3, 9), (4, 6), (5, 7), (0, 2), (1, 3), (0, 4), (1, 5), (12, 20), (13, 21), (2, 14), (3, 15), (2, 4), (3, 5), (4, 4), (5, 5), (0, 6), (1, 7), (0, 8)]),
  (50, [(1, 9), (6, 10), (7, 11), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (0, 2), (1, 3), (4, 10), (5, 11), (0, 14), (1, 15), (2, 16), (3, 17), (4, 6), (5, 7), (0, 2), (1, 3), (4, 8), (5, 9), (10, 20), (11, 21), (0, 2), (1, 3), (0, 4), (1, 5), (10, 12), (11, 13), (2, 6), (3, 7), (2, 4), (3, 5), (4, 6), (5, 7), (0, 8), (1, 9), (0, 10), (1, 11), (6, 16), (7, 17), (0, 2), (1, 3), (0, 2), (1, 3), (4, 6)]),
  (50, [(5, 7), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (12, 18), (13, 19), (0, 14), (1, 15), (6, 16), (7, 17), (6, 8), (7, 9), (2, 8), (3, 9), (4, 6), (5, 7), (6, 8), (7, 9), (0, 8), (1, 9), (10, 12), (11, 13), (0, 14), (1, 15), (0, 2), (1, 3), (4, 12), (5, 13), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (0, 2), (1, 3), (0, 4), (1, 5), (12, 26), (13, 27), (2, 6), (3, 7), (2, 4), (3, 5), (4, 6), (5, 7), (0, 6)]),
  (50, [(1, 7), (8, 10), (9, 11), (6, 10), (7, 11), (0, 2), (1, 3), (4, 10), (5, 11), (6, 20), (7, 21), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (0, 2), (1, 3), (0, 4), (1, 5), (6, 28), (7, 29), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 6), (5, 7), (2, 8), (3, 9), (2, 4), (3, 5), (4, 6), (5, 7), (0, 6), (1, 7), (8, 10), (9, 11), (10, 16), (11, 17), (2, 6), (3, 7), (4, 8)]),
  (50, [(5, 9), (6, 10), (7, 11), (6, 8), (7, 9), (0, 8), (1, 9), (10, 12), (11, 13), (0, 14), (1, 15), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 12), (5, 13), (2, 12), (3, 13), (4, 14), (5, 15), (16, 20), (17, 21), (6, 12), (7, 13), (0, 8), (1, 9), (6, 10), (7, 11), (6, 8), (7, 9), (0, 2), (1, 3), (4, 6), (5, 7), (8, 22), (9, 23), (2, 10), (3, 11), (4, 12), (5, 13), (0, 14), (1, 15), (0, 16), (1, 17), (24, 26)]),
  (50, [(25, 27), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13), (2, 12), (3, 13), (0, 4), (1, 5), (6, 12), (7, 13), (6, 8), (7, 9), (0, 2), (1, 3), (4, 6), (5, 7), (8, 18), (9, 19), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (2, 10), (3, 11), (4, 16), (5, 17), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (2, 6), (3, 7), (0, 4), (1, 5), (10, 12), (11, 13), (0, 6)]),
  (50, [(1, 7), (2, 8), (3, 9), (4, 6), (5, 7), (2, 8), (3, 9), (0, 4), (1, 5), (6, 12), (7, 13), (8, 14), (9, 15), (2, 10), (3, 11), (4, 26), (5, 27), (0, 6), (1, 7), (0, 8), (1, 9), (6, 10), (7, 11), (2, 8), (3, 9), (2, 4), (3, 5), (4, 16), (5, 17), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (0, 2), (1, 3), (4, 6), (5, 7), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (4, 14)]),
  (50, [(5, 15), (6, 12), (7, 13), (2, 6), (3, 7), (0, 4), (1, 5), (10, 24), (11, 25), (0, 6), (1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (2, 8), (3, 9), (4, 10), (5, 11), (16, 20), (17, 21), (0, 6), (1, 7), (8, 20), (9, 21), (6, 10), (7, 11), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (2, 14), (3, 15), (0, 4), (1, 5), (6, 12)]),
  (50, [(7, 13), (0, 8), (1, 9), (2, 10), (3, 11), (4, 20), (5, 21), (0, 2), (1, 3), (4, 8), (5, 9), (6, 10), (7, 11), (2, 8), (3, 9), (4, 10), (5, 11), (12, 16), (13, 17), (0, 6), (1, 7), (0, 8), (1, 9), (6, 10), (7, 11), (2, 8), (3, 9), (2, 4), (3, 5), (4, 6), (5, 7), (8, 14), (9, 15), (10, 16), (11, 17), (20, 26), (21, 27), (12, 18), (13, 19), (0, 14), (1, 15), (6, 12), (7, 13), (6, 8), (7, 9), (0, 2), (1, 3), (4, 10), (5, 11), (12, 22)]),
  (50, [(13, 23), (2, 14), (3, 15), (4, 12), (5, 13), (0, 14), (1, 15), (16, 18), (17, 19), (12, 20), (13, 21), (0, 2), (1, 3), (4, 8), (5, 9), (10, 30), (11, 31), (0, 2), (1, 3), (0, 4), (1, 5), (10, 12), (11, 13), (2, 12), (3, 13), (0, 2), (1, 3), (4, 6), (5, 7), (8, 22), (9, 23), (2, 10), (3, 11), (4, 6), (5, 7), (0, 8), (1, 9), (10, 20), (11, 21), (6, 24), (7, 25), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (0, 2), (1, 3), (0, 4)]),
  (50, [(1, 5), (10, 16), (11, 17), (2, 18), (3, 19), (0, 2), (1, 3), (4, 6), (5, 7), (8, 14), (9, 15), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 6), (5, 7), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (6, 12), (7, 13), (0, 8), (1, 9), (10, 16), (11, 17), (6, 28), (7, 29), (2, 8), (3, 9), (4, 6), (5, 7), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (0, 2), (1, 3), (2, 4), (3, 5), (4, 12)]),
  (50, [(5, 13), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (0, 2), (1, 3), (0, 4), (1, 5), (6, 16), (7, 17), (2, 6), (3, 7), (2, 4), (3, 5), (4, 6), (5, 7), (8, 12), (9, 13), (0, 10), (1, 11), (6, 16), (7, 17), (0, 8), (1, 9), (2, 10), (3, 11), (4, 6), (5, 7), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (2, 18), (3, 19), (0, 4), (1, 5), (12, 24), (13, 25), (6, 12), (7, 13), (2, 8), (3, 9), (4, 6), (5, 7), (0, 8)]),
  (50, [(1, 9), (10, 16), (11, 17), (6, 12), (7, 13), (2, 8), (3, 9), (0, 4), (1, 5), (12, 20), (13, 21), (6, 12), (7, 13), (2, 8), (3, 9), (4, 10), (5, 11), (0, 22), (1, 23), (22, 24), (23, 25), (6, 24), (7, 25), (2, 8), (3, 9), (0, 4), (1, 5), (12, 16), (13, 17), (6, 14), (7, 15), (0, 2), (1, 3), (4, 10), (5, 11), (14, 18), (15, 19), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (2, 10), (3, 11), (4, 16), (5, 17), (2, 6), (3, 7), (0, 4)]),
  (50, [(1, 5), (10, 12), (11, 13), (6, 14), (7, 15), (0, 2), (1, 3), (4, 10), (5, 11), (0, 6), (1, 7), (2, 8), (3, 9), (4, 6), (5, 7), (2, 8), (3, 9), (0, 4), (1, 5), (12, 20), (13, 21), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (0, 10), (1, 11), (16, 20), (17, 21), (6, 12), (7, 13), (2, 8), (3, 9), (4, 6), (5, 7), (0, 8), (1, 9), (10, 16), (11, 17), (26, 30)]),
  (50, [(27, 31), (2, 12), (3, 13), (4, 14), (5, 15), (16, 20), (17, 21), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (2, 4), (3, 5), (4, 6), (5, 7), (0, 8), (1, 9), (0, 10), (1, 11), (12, 16), (13, 17), (0, 2), (1, 3), (0, 2), (1, 3), (4, 6), (5, 7), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (0, 12), (1, 13), (14, 20), (15, 21), (6, 16), (7, 17), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (6, 8)]),
  (50, [(7, 9), (0, 8), (1, 9), (10, 20), (11, 21), (0, 18), (1, 19), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 16), (5, 17), (2, 18), (3, 19), (4, 20), (5, 21), (12, 26), (13, 27), (6, 12), (7, 13), (0, 8), (1, 9), (6, 10), (7, 11), (0, 6), (1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 12), (5, 13), (2, 14), (3, 15), (4, 16), (5, 17), (26, 30), (27, 31), (6, 28), (7, 29), (8, 22)]),
  (50, [(9, 23), (6, 10), (7, 11), (6, 8), (7, 9), (0, 8), (1, 9), (6, 10), (7, 11), (0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (2, 14), (3, 15), (0, 4), (1, 5), (20, 24), (21, 25), (18, 22), (19, 23), (2, 18), (3, 19), (4, 20), (5, 21), (0, 6), (1, 7), (8, 14), (9, 15), (6, 10), (7, 11), (2, 8), (3, 9), (0, 4), (1, 5), (12, 16), (13, 17), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (4, 18), (5, 19), (6, 20)]),
  (50, [(7, 21), (0, 2), (1, 3), (4, 10), (5, 11), (20, 30), (21, 31), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 14), (9, 15), (0, 10), (1, 11), (6, 28), (7, 29), (0, 8), (1, 9), (2, 10), (3, 11), (4, 6), (5, 7), (0, 2), (1, 3), (4, 10), (5, 11), (12, 20), (13, 21), (0, 2), (1, 3), (4, 16), (5, 17), (28, 30), (29, 31), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (8, 14), (9, 15), (0, 2), (1, 3), (4, 6), (5, 7), (8, 14)]),
  (50, [(9, 15), (2, 10), (3, 11), (4, 6), (5, 7), (8, 14), (9, 15), (0, 10), (1, 11), (24, 26), (25, 27), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (0, 4), (1, 5), (10, 12), (11, 13), (2, 14), (3, 15), (2, 4), (3, 5), (4, 12), (5, 13), (0, 6), (1, 7), (0, 8), (1, 9), (6, 10), (7, 11), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (0, 12), (1, 13), (0, 14)]),
  (50, [(1, 15), (6, 16), (7, 17), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (18, 22), (19, 23), (20, 24), (21, 25), (6, 12), (7, 13), (6, 8), (7, 9), (0, 8), (1, 9), (10, 16), (11, 17), (0, 6), (1, 7), (0, 2), (1, 3), (4, 10), (5, 11), (0, 2), (1, 3), (2, 4), (3, 5), (4, 12)]),
  (50, [(5, 13), (0, 2), (1, 3), (4, 14), (5, 15), (16, 20), (17, 21), (0, 2), (1, 3), (4, 8), (5, 9), (6, 10), (7, 11), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (8, 12), (9, 13), (0, 2), (1, 3), (4, 6), (5, 7), (8, 18), (9, 19), (0, 2), (1, 3), (4, 6), (5, 7), (8, 22), (9, 23), (2, 10), (3, 11), (4, 20), (5, 21), (6, 12), (7, 13), (8, 14), (9, 15), (10, 12), (11, 13), (6, 12), (7, 13), (8, 14), (9, 15), (10, 12), (11, 13), (0, 6)]),
  (50, [(1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (2, 4), (3, 5), (4, 12), (5, 13), (0, 14), (1, 15), (16, 18), (17, 19), (20, 26), (21, 27), (2, 12), (3, 13), (0, 4), (1, 5), (6, 16), (7, 17), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (0, 12), (1, 13), (14, 18), (15, 19), (6, 16), (7, 17), (0, 2), (1, 3), (4, 10), (5, 11), (20, 24), (21, 25), (0, 2), (1, 3), (4, 8), (5, 9), (10, 28), (11, 29), (2, 18), (3, 19), (0, 4)]),
  (50, [(1, 5), (6, 12), (7, 13), (8, 12), (9, 13), (2, 10), (3, 11), (4, 6), (5, 7), (8, 22), (9, 23), (0, 10), (1, 11), (6, 12), (7, 13), (0, 8), (1, 9), (2, 10), (3, 11), (4, 20), (5, 21), (0, 2), (1, 3), (4, 8), (5, 9), (10, 16), (11, 17), (0, 2), (1, 3), (0, 4), (1, 5), (12, 36), (13, 37), (2, 6), (3, 7), (0, 2), (1, 3), (4, 6), (5, 7), (8, 14), (9, 15), (2, 10), (3, 11), (4, 6), (5, 7), (8, 14), (9, 15), (0, 10), (1, 11), (6, 20)]),
  (50, [(7, 21), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (0, 6), (1, 7), (8, 20), (9, 21), (10, 26), (11, 27), (2, 12), (3, 13), (4, 14), (5, 15), (12, 16), (13, 17), (6, 14), (7, 15), (8, 16), (9, 17), (10, 12), (11, 13), (0, 14), (1, 15), (0, 16), (1, 17), (6, 12), (7, 13), (0, 2), (1, 3), (2, 4), (3, 5), (4, 16), (5, 17), (0, 2), (1, 3), (0, 4), (1, 5), (16, 30), (17, 31), (2, 28), (3, 29), (0, 2), (1, 3), (4, 6), (5, 7), (0, 6)]),
  (50, [(1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (2, 6), (3, 7), (4, 8), (5, 9), (10, 26), (11, 27), (0, 6), (1, 7), (0, 8), (1, 9), (6, 10), (7, 11), (2, 6), (3, 7), (0, 2), (1, 3), (4, 6), (5, 7), (8, 12), (9, 13), (2, 10), (3, 11), (4, 12), (5, 13), (14, 22), (15, 23), (16, 24), (17, 25), (6, 12), (7, 13), (6, 8), (7, 9), (8, 10), (9, 11), (10, 16), (11, 17), (6, 12), (7, 13), (8, 14)]),
  (50, [(9, 15), (10, 12), (11, 13), (12, 14), (13, 15), (14, 16), (15, 17), (12, 16), (13, 17), (0, 14), (1, 15), (16, 22), (17, 23), (24, 32), (25, 33), (0, 2), (1, 3), (4, 24), (5, 25), (12, 26), (13, 27), (0, 2), (1, 3), (4, 14), (5, 15), (16, 20), (17, 21), (2, 12), (3, 13), (0, 4), (1, 5), (6, 16), (7, 17), (8, 18), (9, 19), (2, 10), (3, 11), (4, 6), (5, 7), (8, 26), (9, 27), (10, 18), (11, 19), (6, 20), (7, 21), (8, 18), (9, 19), (0, 10), (1, 11), (20, 24)]),
  (50, [(21, 25), (6, 18), (7, 19), (2, 8), (3, 9), (4, 10), (5, 11), (0, 22), (1, 23), (24, 40), (25, 41), (12, 26), (13, 27), (2, 14), (3, 15), (4, 16), (5, 17), (12, 20), (13, 21), (6, 14), (7, 15), (0, 8), (1, 9), (10, 12), (11, 13), (0, 14), (1, 15), (0, 2), (1, 3), (4, 6), (5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 16), (5, 17), (0, 2), (1, 3), (4, 22), (5, 23), (24, 26), (25, 27), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (0, 6)]),
  (50, [(1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (8, 14), (9, 15), (2, 10), (3, 11), (4, 32), (5, 33), (6, 18), (7, 19), (0, 8), (1, 9), (6, 10), (7, 11), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (0, 2), (1, 3), (0, 2), (1, 3), (4, 12), (5, 13), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (0, 2), (1, 3), (4, 14)]),
  (50, [(5, 15), (6, 12), (7, 13), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (0, 6), (1, 7), (8, 10), (9, 11), (6, 10), (7, 11), (2, 8), (3, 9), (4, 10), (5, 11), (6, 20), (7, 21), (0, 8), (1, 9), (10, 14), (11, 15), (16, 20), (17, 21), (2, 18), (3, 19), (0, 4), (1, 5), (6, 12), (7, 13), (8, 12), (9, 13), (2, 10), (3, 11), (4, 12), (5, 13), (12, 14), (13, 15), (0, 14), (1, 15), (6, 12), (7, 13), (8, 14), (9, 15), (0, 2), (1, 3), (4, 12)]),
  (50, [(5, 13), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (4, 24), (5, 25), (12, 26), (13, 27), (2, 6), (3, 7), (0, 4), (1, 5), (10, 20), (11, 21), (0, 6), (1, 7), (2, 8), (3, 9), (4, 6), (5, 7), (2, 8), (3, 9), (0, 4), (1, 5), (6, 20), (7, 21), (0, 8), (1, 9), (2, 10), (3, 11), (4, 16), (5, 17), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (0, 10), (1, 11), (16, 24), (17, 25), (0, 6)]),
  (50, [(1, 7), (2, 8), (3, 9), (4, 6), (5, 7), (0, 2), (1, 3), (0, 4), (1, 5), (12, 24), (13, 25), (0, 2), (1, 3), (2, 4), (3, 5), (4, 30), (5, 31), (0, 2), (1, 3), (0, 4), (1, 5), (6, 10), (7, 11), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (2, 8), (3, 9), (4, 6), (5, 7), (0, 8), (1, 9), (10, 16), (11, 17), (6, 20), (7, 21), (2, 6), (3, 7), (4, 8), (5, 9), (10, 20), (11, 21), (6, 12), (7, 13), (8, 14)]),
  (50, [(9, 15), (10, 12), (11, 13), (14, 18), (15, 19), (0, 16), (1, 17), (6, 12), (7, 13), (8, 12), (9, 13), (0, 2), (1, 3), (4, 12), (5, 13), (0, 14), (1, 15), (0, 2), (1, 3), (4, 12), (5, 13), (2, 12), (3, 13), (2, 4), (3, 5), (4, 16), (5, 17), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 17), (6, 26), (7, 27), (8, 46), (9, 47), (6, 10), (7, 11), (6, 8), (7, 9), (0, 8), (1, 9), (10, 20), (11, 21), (0, 18), (1, 19), (0, 2), (1, 3), (4, 24)]),
  (50, [(5, 25), (2, 18), (3, 19), (2, 4), (3, 5), (4, 20), (5, 21), (0, 12), (1, 13), (14, 20), (15, 21), (16, 26), (17, 27), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (0, 6), (1, 7), (0, 8), (1, 9), (10, 16), (11, 17), (2, 34), (3, 35), (2, 4), (3, 5), (4, 6), (5, 7), (0, 8), (1, 9), (10, 20), (11, 21), (26, 28), (27, 29), (2, 30), (3, 31), (0, 4), (1, 5), (6, 30), (7, 31), (6, 8), (7, 9), (0, 2), (1, 3), (4, 10), (5, 11), (12, 14)]),
  (50, [(13, 15), (0, 2), (1, 3), (4, 6), (5, 7), (8, 22), (9, 23), (0, 2), (1, 3), (4, 12), (5, 13), (6, 14), (7, 15), (2, 8), (3, 9), (4, 10), (5, 11), (6, 22), (7, 23), (8, 22), (9, 23), (10, 12), (11, 13), (6, 12), (7, 13), (0, 8), (1, 9), (10, 16), (11, 17), (6, 26), (7, 27), (0, 2), (1, 3), (4, 10), (5, 11), (0, 14), (1, 15), (0, 2), (1, 3), (4, 20), (5, 21), (2, 12), (3, 13), (2, 4), (3, 5), (4, 16), (5, 17), (6, 12), (7, 13), (0, 8)]),
  (50, [(1, 9), (10, 16), (11, 17), (6, 12), (7, 13), (2, 8), (3, 9), (4, 6), (5, 7), (0, 6), (1, 7), (8, 10), (9, 11), (10, 16), (11, 17), (2, 18), (3, 19), (4, 18), (5, 19), (20, 24), (21, 25), (0, 6), (1, 7), (8, 36), (9, 37), (10, 28), (11, 29), (2, 12), (3, 13), (0, 4), (1, 5), (6, 16), (7, 17), (8, 12), (9, 13), (2, 10), (3, 11), (4, 12), (5, 13), (12, 14), (13, 15), (14, 16), (15, 17), (6, 16), (7, 17), (0, 8), (1, 9), (10, 18), (11, 19), (20, 24)]),
  (50, [(21, 25), (2, 6), (3, 7), (4, 8), (5, 9), (10, 16), (11, 17), (22, 30), (23, 31), (0, 24), (1, 25), (12, 26), (13, 27), (14, 32), (15, 33), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 12), (5, 13), (0, 2), (1, 3), (0, 2), (1, 3), (4, 20), (5, 21), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (0, 6), (1, 7), (8, 22), (9, 23), (6, 10), (7, 11), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (0, 6)]),
  (50, [(1, 7), (8, 10), (9, 11), (10, 24), (11, 25), (0, 2), (1, 3), (4, 20), (5, 21), (6, 24), (7, 25), (0, 2), (1, 3), (4, 10), (5, 11), (16, 30), (17, 31), (2, 12), (3, 13), (4, 14), (5, 15), (6, 12), (7, 13), (8, 12), (9, 13), (10, 14), (11, 15), (6, 12), (7, 13), (0, 8), (1, 9), (0, 10), (1, 11), (6, 16), (7, 17), (2, 8), (3, 9), (2, 4), (3, 5), (4, 12), (5, 13), (14, 18), (15, 19), (16, 20), (17, 21), (28, 30), (29, 31), (0, 28), (1, 29), (0, 22)]),
  (50, [(1, 23), (6, 12), (7, 13), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (14, 22), (15, 23), (16, 18), (17, 19), (12, 20), (13, 21), (14, 18), (15, 19), (16, 18), (17, 19), (6, 20), (7, 21), (0, 6), (1, 7), (8, 10), (9, 11), (10, 20), (11, 21), (0, 2), (1, 3), (4, 22), (5, 23), (12, 24), (13, 25), (2, 12), (3, 13), (0, 4), (1, 5), (16, 32), (17, 33), (34, 38), (35, 39), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 6)]),
  (50, [(5, 7), (0, 2), (1, 3), (2, 4), (3, 5), (4, 16), (5, 17), (2, 6), (3, 7), (0, 4), (1, 5), (10, 24), (11, 25), (6, 26), (7, 27), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (2, 8), (3, 9), (4, 6), (5, 7), (0, 8), (1, 9), (0, 10), (1, 11), (12, 20), (13, 21), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (0, 6), (1, 7), (8, 14), (9, 15), (10, 16), (11, 17), (2, 12), (3, 13), (4, 14), (5, 15), (6, 12), (7, 13), (6, 8)]),
  (50, [(7, 9), (0, 8), (1, 9), (10, 12), (11, 13), (14, 22), (15, 23), (2, 16), (3, 17), (4, 6), (5, 7), (0, 8), (1, 9), (10, 14), (11, 15), (16, 26), (17, 27), (0, 2), (1, 3), (4, 14), (5, 15), (16, 28), (17, 29), (2, 6), (3, 7), (4, 8), (5, 9), (10, 12), (11, 13), (0, 12), (1, 13), (0, 14), (1, 15), (6, 16), (7, 17), (0, 2), (1, 3), (0, 2), (1, 3), (4, 6), (5, 7), (2, 8), (3, 9), (2, 4), (3, 5), (4, 20), (5, 21), (0, 18), (1, 19), (20, 22)]),
  (50, [(21, 23), (6, 24), (7, 25), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (2, 4), (3, 5), (4, 6), (5, 7), (8, 14), (9, 15), (10, 16), (11, 17), (20, 26), (21, 27), (0, 22), (1, 23), (0, 24), (1, 25), (6, 12), (7, 13), (2, 6), (3, 7), (0, 2), (1, 3), (4, 10), (5, 11), (0, 12), (1, 13), (0, 2), (1, 3), (4, 16), (5, 17), (2, 22), (3, 23), (2, 4), (3, 5), (4, 6)]),
  (50, [(5, 7), (0, 6), (1, 7), (8, 10), (9, 11), (10, 26), (11, 27), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (6, 8), (7, 9), (2, 8), (3, 9), (4, 10), (5, 11), (26, 30), (27, 31), (42, 48), (43, 49), (6, 28), (7, 29), (8, 18), (9, 19), (0, 10), (1, 11), (12, 20), (13, 21), (6, 12), (7, 13), (2, 8), (3, 9), (4, 10), (5, 11), (12, 22), (13, 23), (14, 24), (15, 25), (12, 16), (13, 17), (12, 14), (13, 15), (14, 16), (15, 17), (16, 28), (17, 29), (6, 32)]),
  (50, [(7, 33), (0, 8), (1, 9), (10, 12), (11, 13), (0, 14), (1, 15), (2, 16), (3, 17), (4, 20), (5, 21), (0, 2), (1, 3), (4, 14), (5, 15), (16, 26), (17, 27), (2, 22), (3, 23), (0, 4), (1, 5), (26, 28), (27, 29), (6, 18), (7, 19), (2, 8), (3, 9), (4, 6), (5, 7), (8, 12), (9, 13), (10, 14), (11, 15), (6, 16), (7, 17), (0, 8), (1, 9), (0, 10), (1, 11), (20, 24), (21, 25), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (2, 18), (3, 19), (0, 4)]),
  (50, [(1, 5), (26, 28), (27, 29), (12, 28), (13, 29), (2, 14), (3, 15), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (6, 10), (7, 11), (0, 8), (1, 9), (0, 10), (1, 11), (42, 44), (43, 45), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (2, 22), (3, 23), (0, 4), (1, 5), (24, 26), (25, 27), (26, 32), (27, 33), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (2, 10), (3, 11), (4, 20)]),
  (50, [(5, 21), (2, 6), (3, 7), (4, 8), (5, 9), (10, 16), (11, 17), (0, 6), (1, 7), (0, 8), (1, 9), (10, 24), (11, 25), (2, 6), (3, 7), (2, 4), (3, 5), (4, 6), (5, 7), (8, 12), (9, 13), (10, 14), (11, 15), (12, 16), (13, 17), (14, 30), (15, 31), (16, 22), (17, 23), (6, 24), (7, 25), (0, 6), (1, 7), (8, 10), (9, 11), (10, 16), (11, 17), (0, 2), (1, 3), (0, 4), (1, 5), (16, 36), (17, 37), (2, 12), (3, 13), (0, 2), (1, 3), (4, 12), (5, 13), (0, 14)]),
  (50, [(1, 15), (2, 16), (3, 17), (4, 6), (5, 7), (0, 2), (1, 3), (4, 10), (5, 11), (6, 12), (7, 13), (2, 6), (3, 7), (4, 8), (5, 9), (10, 16), (11, 17), (6, 18), (7, 19), (0, 8), (1, 9), (6, 10), (7, 11), (8, 26), (9, 27), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 12), (5, 13), (2, 14), (3, 15), (0, 2), (1, 3), (4, 12), (5, 13), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (4, 8)]),
  (50, [(5, 9), (6, 10), (7, 11), (2, 6), (3, 7), (4, 8), (5, 9), (10, 12), (11, 13), (0, 6), (1, 7), (8, 16), (9, 17), (6, 10), (7, 11), (0, 2), (1, 3), (4, 10), (5, 11), (6, 24), (7, 25), (0, 2), (1, 3), (4, 10), (5, 11), (16, 26), (17, 27), (2, 12), (3, 13), (4, 14), (5, 15), (6, 12), (7, 13), (8, 12), (9, 13), (0, 10), (1, 11), (6, 16), (7, 17), (0, 8), (1, 9), (2, 10), (3, 11), (4, 6), (5, 7), (0, 2), (1, 3), (4, 10), (5, 11), (12, 26)]),
  (50, [(13, 27), (2, 14), (3, 15), (4, 16), (5, 17), (32, 38), (33, 39), (0, 6), (1, 7), (8, 22), (9, 23), (6, 10), (7, 11), (2, 8), (3, 9), (0, 4), (1, 5), (6, 12), (7, 13), (8, 14), (9, 15), (0, 2), (1, 3), (4, 12), (5, 13), (0, 14), (1, 15), (2, 16), (3, 17), (4, 6), (5, 7), (2, 8), (3, 9), (4, 10), (5, 11), (20, 26), (21, 27), (6, 12), (7, 13), (8, 14), (9, 15), (10, 12), (11, 13), (6, 14), (7, 15), (8, 16), (9, 17), (6, 10), (7, 11), (8, 14)]),
  (50, [(9, 15), (0, 10), (1, 11), (26, 32), (27, 33), (18, 22), (19, 23), (2, 20), (3, 21), (4, 12), (5, 13), (14, 18), (15, 19), (16, 20), (17, 21), (30, 32), (31, 33), (12, 18), (13, 19), (0, 14), (1, 15), (16, 24), (17, 25), (6, 12), (7, 13), (2, 8), (3, 9), (4, 10), (5, 11), (0, 14), (1, 15), (16, 18), (17, 19), (20, 24), (21, 25), (2, 18), (3, 19), (0, 4), (1, 5), (24, 36), (25, 37), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (0, 2), (1, 3), (0, 4)]),
  (50, [(1, 5), (6, 26), (7, 27), (2, 8), (3, 9), (0, 2), (1, 3), (4, 16), (5, 17), (6, 22), (7, 23), (2, 8), (3, 9), (4, 6), (5, 7), (8, 22), (9, 23), (10, 18), (11, 19), (6, 20), (7, 21), (6, 8), (7, 9), (8, 10), (9, 11), (10, 16), (11, 17), (0, 6), (1, 7), (8, 36), (9, 37), (10, 12), (11, 13), (2, 14), (3, 15), (4, 16), (5, 17), (24, 48), (25, 49), (0, 12), (1, 13), (0, 14), (1, 15), (12, 16), (13, 17), (2, 14), (3, 15), (2, 4), (3, 5), (4, 6)]),
  (50, [(5, 7), (8, 12), (9, 13), (10, 14), (11, 15), (16, 28), (17, 29), (0, 12), (1, 13), (14, 24), (15, 25), (6, 16), (7, 17), (2, 6), (3, 7), (0, 4), (1, 5), (10, 20), (11, 21), (0, 26), (1, 27), (2, 22), (3, 23), (4, 24), (5, 25), (2, 18), (3, 19), (4, 20), (5, 21), (6, 12), (7, 13), (0, 8), (1, 9), (10, 16), (11, 17), (20, 28), (21, 29), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (0, 10), (1, 11), (16, 20), (17, 21), (30, 34)]),
  (50, [(31, 35), (2, 18), (3, 19), (4, 6), (5, 7), (0, 8), (1, 9), (0, 10), (1, 11), (12, 30), (13, 31), (0, 2), (1, 3), (2, 4), (3, 5), (4, 28), (5, 29), (2, 6), (3, 7), (0, 4), (1, 5), (10, 12), (11, 13), (14, 18), (15, 19), (0, 2), (1, 3), (4, 6), (5, 7), (6, 8), (7, 9), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (0, 2), (1, 3), (4, 20), (5, 21), (0, 2), (1, 3), (2, 4), (3, 5), (4, 10), (5, 11), (0, 2), (1, 3), (4, 8)]),
  (50, [(5, 9), (10, 16), (11, 17), (2, 6), (3, 7), (0, 4), (1, 5), (6, 10), (7, 11), (0, 6), (1, 7), (0, 2), (1, 3), (4, 6), (5, 7), (2, 8), (3, 9), (0, 2), (1, 3), (4, 6), (5, 7), (8, 12), (9, 13), (2, 10), (3, 11), (4, 16), (5, 17), (0, 6), (1, 7), (0, 8), (1, 9), (6, 10), (7, 11), (2, 6), (3, 7), (2, 4), (3, 5), (4, 10), (5, 11), (0, 6), (1, 7), (8, 14), (9, 15), (10, 12), (11, 13), (2, 14), (3, 15), (0, 4), (1, 5), (6, 12)]),
  (50, [(7, 13), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (2, 12), (3, 13), (4, 14), (5, 15), (6, 12), (7, 13), (8, 12), (9, 13), (0, 10), (1, 11), (16, 20), (17, 21), (6, 12), (7, 13), (2, 8), (3, 9), (4, 6), (5, 7), (0, 8), (1, 9), (10, 18), (11, 19), (12, 20), (13, 21), (2, 12), (3, 13), (4, 14), (5, 15), (16, 20), (17, 21), (0, 6), (1, 7), (0, 8), (1, 9), (10, 12), (11, 13), (2, 14), (3, 15), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8)]),
  (50, [(1, 9), (0, 2), (1, 3), (4, 12), (5, 13), (2, 14), (3, 15), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (10, 20), (11, 21), (0, 6), (1, 7), (8, 14), (9, 15), (6, 10), (7, 11), (2, 6), (3, 7), (4, 8), (5, 9), (10, 12), (11, 13), (14, 26), (15, 27), (0, 16), (1, 17), (24, 28), (25, 29), (0, 18), (1, 19), (2, 20), (3, 21), (4, 6), (5, 7), (0, 2), (1, 3), (4, 10), (5, 11), (16, 20), (17, 21), (2, 12), (3, 13), (0, 4)]),
  (50, [(1, 5), (12, 16), (13, 17), (6, 12), (7, 13), (0, 2), (1, 3), (4, 6), (5, 7), (0, 8), (1, 9), (2, 10), (3, 11), (4, 6), (5, 7), (2, 8), (3, 9), (4, 10), (5, 11), (12, 24), (13, 25), (6, 14), (7, 15), (8, 16), (9, 17), (10, 32), (11, 33), (0, 6), (1, 7), (8, 22), (9, 23), (6, 10), (7, 11), (2, 8), (3, 9), (0, 4), (1, 5), (12, 16), (13, 17), (14, 22), (15, 23), (2, 16), (3, 17), (4, 12), (5, 13), (0, 14), (1, 15), (16, 18), (17, 19), (6, 20)]),
  (50, [(7, 21), (0, 2), (1, 3), (4, 10), (5, 11), (16, 26), (17, 27), (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13), (2, 14), (3, 15), (0, 4), (1, 5), (6, 24), (7, 25), (8, 26), (9, 27), (2, 10), (3, 11), (4, 6), (5, 7), (0, 8), (1, 9), (10, 18), (11, 19), (6, 12), (7, 13), (2, 8), (3, 9), (4, 10), (5, 11), (28, 38), (29, 39), (0, 6), (1, 7), (8, 14), (9, 15), (10, 16), (11, 17), (2, 26), (3, 27), (4, 18), (5, 19), (6, 12), (7, 13), (8, 14)]),
  (48, [(9, 15), (0, 10), (1, 11), (12, 20), (13, 21), (0, 14), (1, 15), (2, 16), (3, 17), (4, 6), (5, 7), (0, 2), (1, 3), (4, 10), (5, 11), (28, 30), (29, 31), (0, 2), (1, 3), (0, 4), (1, 5), (16, 26), (17, 27), (2, 6), (3, 7), (2, 4), (3, 5), (4, 6), (5, 7), (8, 14), (9, 15), (10, 16), (11, 17), (6, 20), (7, 21), (8, 22), (9, 23), (10, 24), (11, 25), (6, 12), (7, 13), (6, 8), (7, 9), (8, 10), (9, 11), (10, 26), (11, 27), (0, 18)])
]

private lemma witnessBlocks_sum : (witnessBlocks.map (fun b => b.1)).sum = 2998 := rfl

private lemma witnessBlocks_ok : checkBlocks 3 witnessBlocks = true := rfl

private lemma small_ne_one (n : ℕ) (hn : n < 3) : OMA.S_oeis_a237706.a n ≠ 1 := by
  have hempty : {t : ℕ | OMA.S_oeis_a237706.P n t} = ∅ := by
    ext p; simp only [Set.mem_empty_iff_false, iff_false]
    intro hp; have := hp.1.two_le; have := hp.2.1; omega
  simp [OMA.S_oeis_a237706.a, hempty]

theorem solve : OMA.R_oeis_a237706_R1.H1 := by
  intro n hn1 hn2
  by_cases hbig : 3 ≤ n
  · have ⟨hpos, h1⟩ := checkBlocks_sound witnessBlocks 3 2998
      witnessBlocks_sum witnessBlocks_ok n hbig (by omega)
    exact ⟨fun _ => hpos, h1⟩
  · exact ⟨fun h => by omega, fun ha1 => by exfalso; exact small_ne_one n (by omega) ha1⟩

end A237706H1

theorem OMA.solution : OMA.R_oeis_a237706_R1.H1 := A237706H1.solve
