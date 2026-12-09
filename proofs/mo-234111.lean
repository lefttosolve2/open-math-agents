import OMAStatements.S_mo_234111

private def rowGo : ℕ → ℤ → ℤ → List ℤ → List ℤ
  | _, _, _, [] => []
  | _, _, _, [_] => []
  | _, _, _, [_, _] => []
  | k, rk, rk1, p1 :: p2 :: p3 :: rest =>
    let rk2 := 2 * rk1 + ((k : ℤ) + 3) * p3 - ((k : ℤ) + 2) * p2 - rk + p1
    rk2 :: rowGo (k + 1) rk1 rk2 (p2 :: p3 :: rest)

private def rowL : List ℤ → List ℤ
  | [p0, p1, p2] => [p1, 2 * p1 + 2 * p2 - p1 + p0]
  | p0 :: p1 :: p2 :: p3 :: rest =>
    let r0 := p1
    let r1 := 2 * p1 + 2 * p2 - p1 + p0
    r0 :: r1 :: rowGo 0 r0 r1 (p1 :: p2 :: p3 :: rest)
  | _ => []

private lemma rowGo_spec (p : ℕ → ℤ) (k : ℕ) (rk rk1 : ℤ) (tail : List ℤ) (M : ℕ)
    (hlen : tail.length = M + 2)
    (htail : ∀ j ≤ M + 1, tail.getD j 0 = p (k + 1 + j))
    (hrk : rk = OMA.S_mo_234111.row p k)
    (hrk1 : rk1 = OMA.S_mo_234111.row p (k + 1)) :
    (rowGo k rk rk1 tail).length = M ∧
      ∀ j < M, (rowGo k rk rk1 tail).getD j 0 = OMA.S_mo_234111.row p (k + 2 + j) := by
  induction M generalizing k rk rk1 tail with
  | zero =>
    rcases tail with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hlen
    simp [rowGo]
  | succ M ih =>
    rcases tail with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hp1 : p1 = p (k + 1) := by simpa using htail 0 (by omega)
      have hp2 : p2 = p (k + 2) := by simpa using htail 1 (by omega)
      have hp3 : p3 = p (k + 3) := by simpa using htail 2 (by omega)
      have hrk2 : 2 * rk1 + ((k : ℤ) + 3) * p3 - ((k : ℤ) + 2) * p2 - rk + p1 =
          OMA.S_mo_234111.row p (k + 2) := by
        rw [OMA.S_mo_234111.row, hrk, hrk1, hp1, hp2, hp3]
      have htail' : ∀ j ≤ M + 1, (p2 :: p3 :: rest).getD j 0 = p (k + 1 + 1 + j) := by
        intro j hj
        have := htail (j + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
      obtain ⟨hlen', hget'⟩ := ih (k + 1) rk1 (OMA.S_mo_234111.row p (k + 2))
        (p2 :: p3 :: rest) (by simpa using hlen) htail' hrk1 rfl
      simp only [rowGo, List.length_cons, hrk2, hlen', true_and]
      intro j hj
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getD_cons_succ]
        rw [hget' j' (by omega)]
        congr 1; omega

private lemma rowL_spec (p : ℕ → ℤ) (l : List ℤ) (N : ℕ) (hN : 2 ≤ N)
    (hlen : l.length = N + 1)
    (hl : ∀ k ≤ N, l.getD k 0 = p k) :
    (rowL l).length = N ∧
      ∀ k ≤ N - 1, (rowL l).getD k 0 = OMA.S_mo_234111.row p k := by
  rcases l with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, rest⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen; omega
  · simp at hlen; omega
  · simp only [List.length_cons, List.length_nil] at hlen
    have hN2 : N = 2 := by omega
    subst hN2
    have hp0 : p0 = p 0 := by simpa using hl 0 (by omega)
    have hp1 : p1 = p 1 := by simpa using hl 1 (by omega)
    have hp2 : p2 = p 2 := by simpa using hl 2 (by omega)
    refine ⟨?_, fun k hk => ?_⟩
    · simp [rowL]
    · cases k with
      | zero => simp [rowL, OMA.S_mo_234111.row, hp1]
      | succ k' =>
        cases k' with
        | zero => simp [rowL, OMA.S_mo_234111.row, hp0, hp1, hp2]
        | succ j => omega
  · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hp0 : p0 = p 0 := by simpa using hl 0 (by omega)
    have hp1 : p1 = p 1 := by simpa using hl 1 (by omega)
    have hp2 : p2 = p 2 := by simpa using hl 2 (by omega)
    have hr0 : p1 = OMA.S_mo_234111.row p 0 := by simp [OMA.S_mo_234111.row, hp1]
    have hr1 : 2 * p1 + 2 * p2 - p1 + p0 = OMA.S_mo_234111.row p 1 := by
      simp [OMA.S_mo_234111.row, hp0, hp1, hp2]
    have htail : ∀ j ≤ rest.length + 1 + 1, (p1 :: p2 :: p3 :: rest).getD j 0 = p (0 + 1 + j) := by
      intro j hj
      have := hl (j + 1) (by omega)
      simpa [Nat.add_comm] using this
    obtain ⟨hlen', hget'⟩ := rowGo_spec p 0 p1 (2 * p1 + 2 * p2 - p1 + p0)
      (p1 :: p2 :: p3 :: rest) (rest.length + 1) (by simp) htail hr0 hr1
    have hN_eq : N = rest.length + 3 := by omega
    refine ⟨by simp [rowL, hlen', hN_eq], fun k hk => ?_⟩
    cases k with
    | zero => simpa [rowL] using hr0
    | succ k' =>
      cases k' with
      | zero => simpa [rowL] using hr1
      | succ j =>
        simp only [rowL, List.getD_cons_succ]
        rw [hget' j (by rw [hN_eq] at hk; omega), show 0 + 2 + j = j + 1 + 1 by omega]

private def buildTbl : List ℤ → ℕ → List (List ℤ)
  | _, 0 => []
  | cur, n + 1 => cur :: buildTbl (rowL cur) n

private lemma buildTbl_spec (n0 : ℕ) (cur : List ℤ) (S : ℕ)
    (hlen : cur.length = S + 1)
    (hcur : ∀ k ≤ S, cur.getD k 0 = OMA.S_mo_234111.a n0 k) :
    ∀ i < S, ((buildTbl cur S).getD i []).getD 0 0 = OMA.S_mo_234111.a (n0 + i) 0 := by
  intro i hi
  induction S generalizing n0 cur i with
  | zero => omega
  | succ S ih =>
    cases i with
    | zero =>
      simp only [buildTbl, List.getD_cons_zero]
      exact hcur 0 (by omega)
    | succ j =>
      simp only [buildTbl, List.getD_cons_succ]
      cases S with
      | zero => omega
      | succ S' =>
        obtain ⟨hlen', hget'⟩ := rowL_spec (OMA.S_mo_234111.a n0) cur (S' + 2)
          (by omega) hlen hcur
        have h1 := ih (n0 + 1) (rowL cur) hlen'
          (fun k hk => by rw [hget' k (by omega)]; rfl) j (by omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1

private def stepN : ℕ → List ℤ → List ℤ
  | 0, l => l
  | n + 1, l => stepN n (rowL l)

private lemma stepN_spec (n0 : ℕ) (cur : List ℤ) (steps S : ℕ)
    (hle : steps + 2 ≤ S) (hlen : cur.length = S + 1)
    (hcur : ∀ k ≤ S, cur.getD k 0 = OMA.S_mo_234111.a n0 k) :
    (stepN steps cur).length = S - steps + 1 ∧
      ∀ k ≤ S - steps, (stepN steps cur).getD k 0 = OMA.S_mo_234111.a (n0 + steps) k := by
  induction steps generalizing n0 cur S with
  | zero => simpa [stepN] using ⟨hlen, hcur⟩
  | succ steps ih =>
    cases S with
    | zero => omega
    | succ S' =>
      cases S' with
      | zero => omega
      | succ S'' =>
        obtain ⟨hlen', hget'⟩ := rowL_spec (OMA.S_mo_234111.a n0) cur (S'' + 2)
          (by omega) hlen hcur
        obtain ⟨hl, hg⟩ := ih (n0 + 1) (rowL cur) (S'' + 1) (by omega) hlen'
          (fun k hk => by rw [hget' k (by omega)]; rfl)
        refine ⟨by dsimp only [stepN]; rw [hl]; omega, fun k hk => ?_⟩
        have hk' : k ≤ S'' + 1 - steps := by omega
        have hsum : n0 + 1 + steps = n0 + (steps + 1) := by omega
        dsimp only [stepN]
        rw [hg k hk', hsum]

private def mid4 : List ℤ :=
  [36, 329, 1645, 5970, 17605, 44786, 101934, 212640, 413490, 758835, 1326611, 2225314,
   3602235, 5653060]

private def midRow : List ℤ :=
  [721315, 12310199, 110791791, 699501450, 3477952005, 14496606630, 52665876978,
   171232032972, 507781377675, 1393089544990]

private def tblA : List (List ℤ) :=
  buildTbl (1 :: List.replicate 8 0) 8

private def tblB : List (List ℤ) :=
  buildTbl midRow 9

private theorem mid4_eq : stepN 4 (1 :: List.replicate 17 0) = mid4 := by decide
private theorem mid8_eq : stepN 4 mid4 = midRow := by decide

private theorem chkA_ok :
    (tblA.map (fun r => r.getD 0 0)).getD 0 0 == 1 &&
    (tblA.map (fun r => r.getD 0 0)).getD 1 0 == 0 &&
    ((List.range 6).all fun m =>
      let a0 := tblA.map (fun r => r.getD 0 0)
      a0.getD (m + 2) 0 == (2 * ((m : ℤ) + 1) + 1) * a0.getD (m + 1) 0 + a0.getD m 0) = true := by
  decide

private theorem chkB_ok :
    let a0 := tblA.map (fun r => r.getD 0 0) ++ tblB.map (fun r => r.getD 0 0)
    (List.range 9).all (fun k =>
      let m := k + 6
      a0.getD (m + 2) 0 == (2 * ((m : ℤ) + 1) + 1) * a0.getD (m + 1) 0 + a0.getD m 0) = true := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_234111.main := by
  have ha0_8 : ∀ k ≤ 8, (1 :: List.replicate 8 0 : List ℤ).getD k 0 = OMA.S_mo_234111.a 0 k := by
    intro k hk
    cases k with
    | zero => simp [OMA.S_mo_234111.a]
    | succ k' =>
      simp only [List.getD_cons_succ, OMA.S_mo_234111.a, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]
      rfl
  have ha0 : ∀ k ≤ 17, (1 :: List.replicate 17 0 : List ℤ).getD k 0 = OMA.S_mo_234111.a 0 k := by
    intro k hk
    cases k with
    | zero => simp [OMA.S_mo_234111.a]
    | succ k' =>
      simp only [List.getD_cons_succ, OMA.S_mo_234111.a, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]
      rfl
  have haA : ∀ i < 8, (tblA.getD i []).getD 0 0 = OMA.S_mo_234111.a i 0 := by
    intro i hi
    simpa [tblA] using buildTbl_spec 0 (1 :: List.replicate 8 0) 8 (by simp) ha0_8 i hi
  obtain ⟨hmid4Len, hmid4Get⟩ := stepN_spec 0 (1 :: List.replicate 17 0) 4 17 (by omega)
    (by simp) ha0
  rw [mid4_eq] at hmid4Len hmid4Get
  obtain ⟨hmidLen, hmidGet⟩ := stepN_spec 4 mid4 4 13 (by omega)
    (by simpa using hmid4Len) (fun k hk => hmid4Get k (by omega))
  rw [mid8_eq] at hmidLen hmidGet
  have haB : ∀ i < 9, (tblB.getD i []).getD 0 0 = OMA.S_mo_234111.a (8 + i) 0 := by
    intro i hi
    exact buildTbl_spec 8 midRow 9 (by simpa using hmidLen)
      (fun k hk => hmidGet k (by omega)) i hi
  let a0 := tblA.map (fun r => r.getD 0 0) ++ tblB.map (fun r => r.getD 0 0)
  have hlenA : tblA.length = 8 := by
    have : ∀ (c : List ℤ) (s : ℕ), (buildTbl c s).length = s := by
      intro c s; induction s generalizing c with | zero => rfl | succ s ih => simp [buildTbl, ih]
    exact this _ 8
  have hlenB : tblB.length = 9 := by
    have : ∀ (c : List ℤ) (s : ℕ), (buildTbl c s).length = s := by
      intro c s; induction s generalizing c with | zero => rfl | succ s ih => simp [buildTbl, ih]
    exact this _ 9
  have hgetA : ∀ i < 8, (tblA.map (fun r => r.getD 0 0)).getD i 0 = OMA.S_mo_234111.a i 0 := by
    intro i hi
    have hlt : i < tblA.length := hlenA.symm ▸ hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using haA i hi
  have hgetB : ∀ i < 9, (tblB.map (fun r => r.getD 0 0)).getD i 0 = OMA.S_mo_234111.a (8 + i) 0 := by
    intro i hi
    have hlt : i < tblB.length := hlenB.symm ▸ hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using haB i hi
  have hget : ∀ i < 17, a0.getD i 0 = OMA.S_mo_234111.a i 0 := by
    intro i hi
    dsimp [a0]
    have hlenMap : (tblA.map (fun r => r.getD 0 0)).length = 8 := by simp [hlenA]
    by_cases hi8 : i < 8
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlenMap.symm ▸ hi8),
        ← List.getD_eq_getElem?_getD]
      exact hgetA i hi8
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenMap,
        ← List.getD_eq_getElem?_getD, hgetB (i - 8) (by omega)]
      congr 1; omega
  have hcA := chkA_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hcA
  rcases hcA with ⟨⟨h0, h1⟩, hrecA⟩
  have hcB := chkB_ok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hcB
  refine ⟨?_, ?_, ?_⟩
  · rw [← hgetA 0 (by omega), h0]
  · rw [← hgetA 1 (by omega), h1]
  · intro m hm
    by_cases hm6 : m < 6
    · have := hrecA m hm6
      rw [hgetA (m + 2) (by omega), hgetA (m + 1) (by omega), hgetA m (by omega)] at this
      exact this
    · have := hcB (m - 6) (by omega)
      have hm6eq : m - 6 + 6 = m := by omega
      change (a0.getD (m - 6 + 6 + 2) 0 =
        (2 * ((↑(m - 6 + 6) : ℤ) + 1) + 1) * a0.getD (m - 6 + 6 + 1) 0 + a0.getD (m - 6 + 6) 0) at this
      rw [hm6eq] at this
      rw [hget (m + 2) (by omega), hget (m + 1) (by omega), hget m (by omega)] at this
      exact this
