import OMAReductions.R_oeis_a186189_R1

-- Step oeis-a186189.R1.H1: hypothesis H1 of reduction oeis-a186189.R1
-- Credit: @edward

open OMA.S_oeis_a186189

private lemma kolakoskiPrefix_mem {n x : ℕ} (hx : x ∈ kolakoskiPrefix n) : x = 1 ∨ x = 2 := by
  induction n generalizing x with
  | zero =>
    simp only [kolakoskiPrefix, List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  | succ n ih =>
    simp only [kolakoskiPrefix, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩
    · exact ih h
    · split_ifs <;> omega

private lemma kolakoskiPrefix_len (n : ℕ) : n + 3 ≤ (kolakoskiPrefix n).length := by
  induction n with
  | zero => simp [kolakoskiPrefix]
  | succ n ih =>
    simp only [kolakoskiPrefix, List.length_append, List.length_replicate]
    have hmem : (kolakoskiPrefix n).getD (n + 2) 1 = 1 ∨ (kolakoskiPrefix n).getD (n + 2) 1 = 2 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : (kolakoskiPrefix n)[n + 2]? with
      | none => left; rfl
      | some v => exact kolakoskiPrefix_mem (List.mem_of_getElem? h)
    omega

private lemma kolakoskiPrefix_len_mono {m n : ℕ} (hmn : m ≤ n) :
    (kolakoskiPrefix m).length ≤ (kolakoskiPrefix n).length := by
  induction hmn with
  | refl => exact le_rfl
  | @step a _ iha =>
    calc (kolakoskiPrefix m).length ≤ (kolakoskiPrefix a).length := iha
      _ ≤ (kolakoskiPrefix (a + 1)).length := by
        simp only [kolakoskiPrefix, List.length_append, List.length_replicate]
        omega

private lemma kolakoskiPrefix_take_le {m n : ℕ} (hmn : m ≤ n) {k : ℕ}
    (hk : k ≤ (kolakoskiPrefix m).length) :
    (kolakoskiPrefix m).take k = (kolakoskiPrefix n).take k := by
  induction hmn with
  | refl => rfl
  | @step n hle ih =>
    rw [ih]
    simp only [kolakoskiPrefix]
    exact (List.take_append_of_le_length (hk.trans (kolakoskiPrefix_len_mono hle))).symm

private def popQueue : List ℕ → List ℕ → ℕ × List ℕ × List ℕ
  | r :: rest, qb => (r, rest, qb)
  | [], qb =>
    match qb.reverse with
    | [] => (1, [], [])
    | r :: rest => (r, rest, [])

private def fastStep (n : ℕ) (st : List ℕ × List ℕ × List ℕ) : List ℕ × List ℕ × List ℕ :=
  let (revOut, qf, qb) := st
  let (r, qf', qb') := popQueue qf qb
  let sym := if n % 2 = 0 then 1 else 2
  let rep := List.replicate r sym
  (rep.reverse ++ revOut, qf', rep.reverse ++ qb')

private def fastK : ℕ → List ℕ × List ℕ × List ℕ
  | 0 => ([2, 2, 1], [2], [])
  | n + 1 => fastStep n (fastK n)

private lemma popQueue_spec {qf qb l : List ℕ} (h : qf ++ qb.reverse = l) (hne : l ≠ []) :
    let res := popQueue qf qb
    res.1 = l.headD 1 ∧ res.2.1 ++ res.2.2.reverse = l.tail := by
  cases qf with
  | cons r rest =>
    simp only [popQueue, List.cons_append] at h ⊢
    subst h
    simp
  | nil =>
    simp only [List.nil_append] at h
    subst h
    simp only [popQueue]
    cases hrev : qb.reverse with
    | nil => exact absurd hrev hne
    | cons r rest => simp

private lemma fastK_spec (n : ℕ) :
    (fastK n).1.reverse = kolakoskiPrefix n ∧
      (fastK n).2.1 ++ (fastK n).2.2.reverse = (kolakoskiPrefix n).drop (n + 2) := by
  induction n with
  | zero => simp [fastK, kolakoskiPrefix]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hlen : n + 3 ≤ (kolakoskiPrefix n).length := kolakoskiPrefix_len n
    have hne : (kolakoskiPrefix n).drop (n + 2) ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this
      omega
    have hpop := popQueue_spec ih2 hne
    simp only [fastK, fastStep, kolakoskiPrefix]
    set res := popQueue (fastK n).2.1 (fastK n).2.2
    have hr : res.1 = (kolakoskiPrefix n).getD (n + 2) 1 := by
      rw [hpop.1, List.getD_eq_getElem?_getD]
      have hget : ((kolakoskiPrefix n).drop (n + 2)).head? = (kolakoskiPrefix n)[n + 2]? := by
        rw [List.head?_drop]
      rw [List.headD_eq_head?_getD, hget]
    refine ⟨?_, ?_⟩
    · rw [List.reverse_append, List.reverse_reverse, ih1, hr]
    · rw [List.reverse_append, List.reverse_reverse, ← List.append_assoc, hpop.2, hr]
      have hdrop : (kolakoskiPrefix n).drop (n + 2 + 1) = ((kolakoskiPrefix n).drop (n + 2)).tail := by
        rw [List.drop_add_one_eq_tail_drop]
      rw [← hdrop, List.drop_append_of_le_length hlen]

private def prefTwos (acc : ℕ) : List ℕ → List ℕ
  | [] => [acc]
  | x :: xs => acc :: prefTwos (if x == 2 then acc + 1 else acc) xs

private lemma prefTwos_getD (l : List ℕ) (acc n : ℕ) (hn : n ≤ l.length) :
    (prefTwos acc l).getD n 0 = acc + (l.take n).count 2 := by
  induction l generalizing acc n with
  | nil =>
    have : n = 0 := by simpa using hn
    subst this
    simp [prefTwos]
  | cons x xs ih =>
    cases n with
    | zero => simp [prefTwos]
    | succ n =>
      simp only [prefTwos, List.getD_cons_succ, List.take_succ_cons, List.count_cons]
      have hn' : n ≤ xs.length := by simpa using hn
      rw [ih _ n hn']
      by_cases hx : x = 2
      · subst hx; simp; omega
      · simp [hx]

private inductive BTree : Type
  | leaf : ℕ → BTree
  | node : BTree → BTree → BTree

private def ofList : ℕ → List ℕ → BTree × List ℕ
  | 0, [] => (.leaf 0, [])
  | 0, x :: xs => (.leaf x, xs)
  | d + 1, xs =>
    let (l, xs1) := ofList d xs
    let (r, xs2) := ofList d xs1
    (.node l r, xs2)

private def getTree : ℕ → BTree → ℕ → ℕ
  | 0, .leaf x, _ => x
  | 0, .node _ _, _ => 0
  | d + 1, .node l r, i =>
    let half := 2 ^ d
    if i < half then getTree d l i else getTree d r (i - half)
  | _ + 1, .leaf _, _ => 0

private lemma ofList_spec (d : ℕ) (xs : List ℕ) :
    (ofList d xs).2 = xs.drop (2 ^ d) ∧
      ∀ i : ℕ, i < 2 ^ d → getTree d (ofList d xs).1 i = xs.getD i 0 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rfl
    | cons x xs =>
      refine ⟨rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      rfl
  | succ d ih =>
    have ih1 := ih xs
    have ih2 := ih (ofList d xs).2
    simp only [ofList]
    refine ⟨?_, ?_⟩
    · rw [ih2.1, ih1.1, List.drop_drop, Nat.pow_succ, Nat.mul_two, Nat.add_comm]
    · intro i hi
      simp only [getTree]
      by_cases h : i < 2 ^ d
      · rw [if_pos h]
        exact ih1.2 i h
      · rw [if_neg h]
        have hlt : i - 2 ^ d < 2 ^ d := by
          rw [Nat.pow_succ, Nat.mul_two] at hi
          omega
        rw [ih2.2 (i - 2 ^ d) hlt, ih1.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_drop]
        have heq : 2 ^ d + (i - 2 ^ d) = i := by omega
        rw [heq]

private def checkIter (t : BTree) (n fuel j cur : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if cur ≤ 1 then
      0 < j && (j == Nat.log 2 n || j == Nat.log 2 n + 1)
    else
      checkIter t n fuel (j + 1) (getTree 12 t cur)

private def checkAll : Bool :=
  let pref := (fastK 3000).1.reverse.take 3000
  let counts := prefTwos 0 pref
  let tree := (ofList 12 counts).1
  (List.range 3000).all fun i =>
    let n := i + 1
    checkIter tree n 20 1 (getTree 12 tree n)

private lemma checkAll_ok : checkAll = true := by
  decide +kernel

private lemma countTwos_le (n : ℕ) : countTwos n ≤ n := by
  exact (List.count_le_length).trans (List.length_take_le n (kolakoskiPrefix n))

private lemma iter_countTwos_le (j n : ℕ) : (countTwos^[j]) n ≤ n := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (countTwos_le _).trans (ih n)

private lemma checkIter_sound (t : BTree)
    (ht : ∀ x, x ≤ 3000 → getTree 12 t x = countTwos x)
    (n : ℕ) (hn : n ≤ 3000) (fuel j cur : ℕ)
    (hcur : cur = (countTwos^[j]) n)
    (hprev : ∀ j', 0 < j' → j' < j → 1 < (countTwos^[j']) n)
    (hres : checkIter t n fuel j cur = true) :
    ∃ k : ℕ, IsLeast {m : ℕ | 0 < m ∧ (countTwos^[m]) n ≤ 1} k ∧
      (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1) := by
  induction fuel generalizing j cur with
  | zero => simp [checkIter] at hres
  | succ fuel ih =>
    simp only [checkIter] at hres
    split_ifs at hres with hle
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hres
      refine ⟨j, ⟨⟨hres.1, ?_⟩, ?_⟩, hres.2⟩
      · rw [← hcur]; exact hle
      · intro m ⟨hm0, hm1⟩
        by_contra! hlt
        exact absurd hm1 (not_le.mpr (hprev m hm0 hlt))
    · have hcur_le : cur ≤ 3000 := by
        rw [hcur]
        exact (iter_countTwos_le j n).trans hn
      have hcur_next : getTree 12 t cur = (countTwos^[j + 1]) n := by
        rw [ht cur hcur_le, hcur, Function.iterate_succ_apply']
      have hprev_next : ∀ j', 0 < j' → j' < j + 1 → 1 < (countTwos^[j']) n := by
        intro j' hj0 hj1
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj1) with hlt | rfl
        · exact hprev j' hj0 hlt
        · rw [← hcur]; omega
      exact ih (j + 1) (getTree 12 t cur) hcur_next hprev_next hres

theorem OMA.solution : OMA.R_oeis_a186189_R1.H1 := by
  intro n hn0 hn3000
  have htree : ∀ x, x ≤ 3000 →
      getTree 12 (ofList 12 (prefTwos 0 ((fastK 3000).1.reverse.take 3000))).1 x = countTwos x := by
    intro x hx
    have hx4096 : x < 2 ^ 12 := by omega
    rw [(ofList_spec 12 _).2 x hx4096]
    have hlen3000 : ((fastK 3000).1.reverse.take 3000).length = 3000 := by
      rw [(fastK_spec 3000).1, List.length_take]
      have := kolakoskiPrefix_len 3000
      omega
    rw [prefTwos_getD _ 0 x (by omega), zero_add, (fastK_spec 3000).1, List.take_take,
      Nat.min_eq_left hx]
    have htake : (kolakoskiPrefix x).take x = (kolakoskiPrefix 3000).take x :=
      kolakoskiPrefix_take_le hx (by have := kolakoskiPrefix_len x; omega)
    rw [← htake]
    rfl
  have hmem : n - 1 ∈ List.range 3000 := List.mem_range.mpr (by omega)
  have hok := List.all_eq_true.mp checkAll_ok (n - 1) hmem
  dsimp only at hok
  have hnp : n - 1 + 1 = n := by omega
  rw [hnp] at hok
  exact checkIter_sound _ htree n hn3000 20 1 _ (by rw [htree n hn3000]; rfl)
    (fun j' hj0 hj1 => by omega) hok
