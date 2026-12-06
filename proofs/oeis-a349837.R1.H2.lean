import OMAReductions.R_oeis_a349837_R1

/-!
# A certified finite range of Mersenne-prime means

Credit: @rongou

The bit in column t of row k records that k distinct Mersenne exponents
sum to t. Adding e to a subset shifts its row by e and increases its
cardinality by one. All 27 primality claims, including the exponent
44,497, are checked using the Lucas–Lehmer test in blocks of 256.

A separate search on the published list of 52 exponents excludes a
subset of average 39,459,648. A divisor-equation solution at that index
would force an unlisted prime exponent no greater than 1,612,590,708.
The interval calculation also verifies means through 26,959,568 for this
list, using only its 25 larger primality claims as hypotheses when lifting
to the divisor equation. The list is from https://www.mersenne.org/primes/
-/

namespace OMA.SigmaTauPositive
open LucasLehmer

private def llStep (q x : ℕ) := (x^2+(q-2))%q

/-- Divide a block of 2^i Lucas–Lehmer iterations into equal halves. -/
private def doubleBlock (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => llStep q x
  | i+1, x => doubleBlock q i (doubleBlock q i x)

private theorem doubleBlock_eq (q i x : ℕ) : doubleBlock q i x = (llStep q)^[2^i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => rw [doubleBlock, ih, ih, ← Function.iterate_add_apply, pow_succ, Nat.mul_two]

/-- Modular arithmetic in blocks of 256 bounds the kernel's reduction depth. -/
private def rounds (q : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => doubleBlock q 8 (rounds q k x)

private theorem rounds_eq (q k x : ℕ) : rounds q k x = (llStep q)^[256*k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rounds,doubleBlock_eq,ih,← Function.iterate_add_apply, Nat.mul_succ, Nat.add_comm (256*k)]; rfl

private theorem iterate_eq (q i : ℕ) : (llStep q)^[i] (4%q) = norm_num_ext.sModNat q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih]; rfl

private def residue (q k : ℕ) := (llStep q)^[k%256] (rounds q (k/256) (4%q))

private theorem residue_eq (q k : ℕ) : residue q k = norm_num_ext.sModNat q k := by
  rw [residue, rounds_eq, ← Function.iterate_add_apply, Nat.mod_add_div, iterate_eq]

private def llPass (e : ℕ) : Bool := e == 2 || (decide (1 < e) && decide (residue (2^e-1) (e-2) = 0))

theorem llPass_sound {e : ℕ} (h : llPass e = true) : (mersenne e).Prime := by
  simp only [llPass, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨he,hr⟩
  · decide
  · apply lucas_lehmer_sufficiency _ he
    apply norm_num_ext.testTrueHelper _ (Nat.blt_eq.mpr he)
    rwa [norm_num_ext.sModNatTR_eq_sModNat, ← residue_eq]


open Finset

/-- Row k has bit j set for the sums j realized using k different exponents. -/
private def addRows (e : ℕ) : List ℕ → ℕ → List ℕ
  | [], prev => [prev <<< e]
  | x::xs, prev => (x ||| (prev <<< e)) :: addRows e xs x

private def rows : List ℕ → List ℕ
  | [] => [1]
  | e::es => addRows e (rows es) 0

private def row : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x::_, 0 => x
  | _::xs, k+1 => row xs k

private theorem row_add_zero (e prev : ℕ) (l : List ℕ) :
    row (addRows e l prev) 0 = row l 0 ||| (prev <<< e) := by cases l <;> simp [row, addRows]

private theorem row_add_succ (e prev : ℕ) (l : List ℕ) (k : ℕ) :
    row (addRows e l prev) (k+1) = row l (k+1) ||| (row l k <<< e) := by
  induction l generalizing prev k with
  | nil => simp [addRows,row]
  | cons x xs ih => cases k with
    | zero => exact row_add_zero e x xs
    | succ k => exact ih x k

private theorem bit_realized (xs : List ℕ) (hn : xs.Nodup) {k t : ℕ}
    (hb : (row (rows xs) k).testBit t = true) :
    ∃ s : Finset ℕ, (∀ e ∈ s, e ∈ xs) ∧ s.card = k ∧ ∑ e ∈ s, e = t := by
  induction xs generalizing k t with
  | nil =>
    cases k with
    | zero =>
      have ht := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hb
      exact ⟨∅, by simp, by simp, by simp [ht]⟩
    | succ k => simp [rows,row] at hb
  | cons e es ih =>
    obtain ⟨he, htail⟩ := List.nodup_cons.mp hn
    have skip {j v : ℕ} (h : (row (rows es) j).testBit v = true) :
        ∃ s : Finset ℕ, (∀ x ∈ s, x ∈ e::es) ∧ s.card = j ∧ ∑ x ∈ s, x = v := by
      obtain ⟨s,hs,hc,ht⟩ := ih htail h
      exact ⟨s, fun x hx => List.mem_cons_of_mem e (hs x hx), hc, ht⟩
    cases k with
    | zero =>
      apply skip
      simpa only [rows,row_add_zero,Nat.zero_shiftLeft,Nat.or_zero] using hb
    | succ k =>
      rw [rows,row_add_succ,Nat.testBit_or,Bool.or_eq_true] at hb
      rcases hb with h|h
      · exact skip h
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨s,hs,hc,ht⟩ := ih htail h.2
        have hne : e ∉ s := fun hx => he (hs _ hx)
        refine ⟨insert e s, ?_, by rw [card_insert_of_notMem hne,hc], ?_⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl|hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem e (hs x hx)
        · rw [sum_insert hne,ht]; omega

private def primeExponents : List ℕ :=
  [2,3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,9689,9941,11213,19937,21701,23209,44497]

private def hasMean (xs : List ℕ) (n : ℕ) : Bool :=
  (List.range xs.length).any fun j => (row (rows xs) (j+1)).testBit ((j+1)*n)

private theorem hasMean_sound {xs : List ℕ} (hn : xs.Nodup) {n : ℕ} (h : hasMean xs n = true) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, e ∈ xs) ∧ ∑ e ∈ s, e = s.card * n := by
  obtain ⟨j,_,hj⟩ := List.any_eq_true.mp h
  obtain ⟨s, hs, hc, ht⟩ := bit_realized xs hn hj
  exact ⟨s, card_pos.mp (by omega), hs, hc ▸ ht⟩

private def covered (n : ℕ) := decide (n < 2 ∨ n = 76 ∨ n = 81) || hasMean primeExponents n

set_option maxRecDepth 32768 in
private theorem coverage_table : (List.range 14264).all covered = true := by decide +kernel


set_option maxRecDepth 8192 in
private theorem prime_tests : primeExponents.all llPass = true := by decide +kernel

private theorem positive {n : ℕ} (hn : 2 ≤ n) (hle : n ≤ 14263) (h76 : n ≠ 76) (h81 : n ≠ 81) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, (mersenne e).Prime) ∧ ∑ e ∈ s, e = s.card*n := by
  have ht := List.all_eq_true.mp coverage_table n (List.mem_range.mpr (by omega))
  have yes : hasMean primeExponents n = true := by simpa [covered, hn.not_gt, h76, h81] using ht
  obtain ⟨s, hs, hall, hav⟩ := hasMean_sound (by decide : primeExponents.Nodup) yes
  exact ⟨s, hs, fun e he => llPass_sound (List.all_eq_true.mp prime_tests e (hall e he)), hav⟩

/-- Every actual subset sets its bit in the corresponding row. -/
private theorem bit_complete (xs : List ℕ) (s : Finset ℕ) (hs : ∀ e ∈ s, e ∈ xs) :
    (row (rows xs) s.card).testBit (∑ e ∈ s, e) = true := by
  induction xs generalizing s with
  | nil =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using hs i hi)
    subst s; decide
  | cons e es ih =>
    by_cases he : e ∈ s
    · have hsub : ∀ i ∈ s.erase e, i ∈ es := fun i hi =>
        (List.mem_cons.mp (hs i (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
      rw [← card_erase_add_one he, ← add_sum_erase s _ he, rows, row_add_succ, Nat.testBit_or]
      rw [Bool.or_eq_true]
      right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by simpa using ih (s.erase e) hsub⟩
    · have hsub : ∀ i ∈ s, i ∈ es := fun i hi =>
        (List.mem_cons.mp (hs i hi)).resolve_left (fun h => he (h ▸ hi))
      have h := ih s hsub
      cases hj : s.card with
      | zero => simpa [rows, row_add_zero, hj] using h
      | succ j =>
        rw [rows, row_add_succ, Nat.testBit_or, Bool.or_eq_true]; exact Or.inl (hj ▸ h)

private def largerExponents : List ℕ :=
  [136279841,82589933,77232917,74207281,57885161,43112609,42643801,37156667,
   32582657,30402457,25964951,24036583,20996011,13466917,6972593,3021377,2976221,
   1398269,1257787,859433,756839,216091,132049,110503,86243]

/-- The 52 listed Mersenne-prime exponents, ending with the discovery in October 2024. -/
def publishedExponents : Finset ℕ := (largerExponents ++ primeExponents).toFinset

private theorem le_list_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- Branch on the larger exponents and consult the precomputed rows for the smaller ones. -/
private def exactSum (base : List ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], k, t => (row (rows base) k).testBit t
  | e::es, k, t =>
    if k * (e::(es ++ base)).foldr max 0 < t then false else
      exactSum base es k t || (decide (0 < k ∧ e ≤ t) && exactSum base es (k-1) (t-e))

private theorem exactSum_complete (base hi : List ℕ) (s : Finset ℕ) (hs : ∀ e ∈ s, e ∈ hi ++ base) :
    exactSum base hi s.card (∑ e ∈ s, e) = true := by
  induction hi generalizing s with
  | nil => exact bit_complete base s (by simpa using hs)
  | cons e es ih =>
    have hle := sum_le_sum (s := s) (g := fun _ => (e::(es++base)).foldr max 0)
      (fun i hi => le_list_max (hs i hi))
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hle
    have hbound : ¬ s.card * (e::(es++base)).foldr max 0 < ∑ i ∈ s, i := by exact_mod_cast hle.not_gt
    rw [exactSum, if_neg hbound, Bool.or_eq_true]
    by_cases he : e ∈ s
    · right
      have hsub : ∀ i ∈ s.erase e, i ∈ es ++ base := fun i hi =>
        (List.mem_cons.mp (hs i (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
      have hh := ih (s.erase e) hsub
      rw [Bool.and_eq_true, decide_eq_true_eq, ← card_erase_add_one he, ← add_sum_erase s _ he]
      exact ⟨⟨by omega,by omega⟩, by simpa using hh⟩
    · exact Or.inl (ih s (fun i hi => (List.mem_cons.mp (hs i hi)).resolve_left (fun h => he (h ▸ hi))))

private def rejects (k : ℕ) := !exactSum primeExponents largerExponents k (k*39459648)

private theorem boundary_check : (List.range 19).all (fun k => k == 0 || rejects k) = true := by decide +kernel

/-- None of the 52 exponents has a nonempty subset of average 39,459,648. -/
theorem boundary_exclusion {s : Finset ℕ} (hs : s.Nonempty) (hsub : s ⊆ publishedExponents) :
    ∑ e ∈ s,e ≠ s.card * 39459648 := by
  intro hmean
  have htot : ∑ e ∈ publishedExponents,e = 716504643 := by decide +kernel
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hsub (fun _ _ _ => Nat.zero_le _)
  have hk : s.card < 19 := by omega
  have ht := List.all_eq_true.mp boundary_check s.card (List.mem_range.mpr hk)
  have hk0 := (card_pos.mpr hs).ne'
  simp [rejects, hk0] at ht
  have hh := exactSum_complete primeExponents largerExponents s (fun e he => List.mem_toFinset.mp (hsub he))
  rw [hmean] at hh
  simp_all


/-- At this particular index any solution forces a Mersenne-prime exponent outside
    the published 52, in a concrete finite interval. -/
theorem new_exponent_of_boundary_solution {m : ℕ} (hm : 1 < m)
    (he : ∑ d ∈ m.divisors, d = m.divisors.card ^ 39459648) :
    ∃ e ≤ 1612590708, e ∉ publishedExponents ∧ (mersenne e).Prime := by
  obtain ⟨s,hs,hp,hmean⟩ := OMA.R_oeis_a349837_R1.necessary hm he
  by_contra! hn
  have low : ∀ i ∈ s, i < 39459648 → i ∈ publishedExponents := by
    intro i hi hl
    by_contra h
    exact hn i (by omega) h (hp i hi)
  have bound : 39459648 + ∑ i ∈ publishedExponents, (39459648-i) = 1612590708 := by decide +kernel
  apply boundary_exclusion hs _ hmean
  intro i hi
  by_contra h
  have hx := OMA.R_oeis_a349837_R1.member_le_mean_add_deficits hi hmean low
  exact hn i (by omega) h (hp i hi)

/-- A closed interval of attainable sums for a prescribed subset cardinality. -/
private abbrev Span := ℕ × ℕ
private abbrev Entry := ℕ × Span

private def validOn (P : ℕ → Prop) (i : Span) := ∀ t, i.1 ≤ t → t ≤ i.2 → P t

private def pushSpan (acc : List Span) (i : Span) : List Span :=
  match acc with
  | [] => [i]
  | j::rest => if i.1 ≤ j.2+1 ∧ j.1 ≤ i.2+1 then
      (min i.1 j.1, max i.2 j.2)::rest else i::j::rest

private theorem push_valid {P : ℕ → Prop} {acc : List Span} {i : Span}
    (hacc : ∀ j ∈ acc, validOn P j) (hi : validOn P i) :
    ∀ j ∈ pushSpan acc i, validOn P j := by
  cases acc with
  | nil => simpa [pushSpan] using hi
  | cons j rest =>
    simp only [pushSpan]
    split_ifs with hadj
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hr
      · intro t ht ht'
        by_cases h : i.1 ≤ t ∧ t ≤ i.2
        · exact hi t h.1 h.2
        · apply hacc j List.mem_cons_self t <;> dsimp at * <;> omega
      · exact hacc _ (List.mem_cons_of_mem _ hr)
    · simpa only [List.forall_mem_cons] using And.intro hi hacc

private def insertSpan (before : Span → Span → Bool) (i : Span) : List Span → List Span
  | [] => [i]
  | j::js => if before i j then i::j::js else j::insertSpan before i js

private def sortSpans (before : Span → Span → Bool) : List Span → List Span
  | [] => []
  | i::is => insertSpan before i (sortSpans before is)

private theorem mem_insertSpan {before : Span → Span → Bool} {x i : Span} (l : List Span) :
    x ∈ insertSpan before i l ↔ x = i ∨ x ∈ l := by
  induction l with
  | nil => simp [insertSpan]
  | cons a l ih => simp only [insertSpan]; split <;> simp [ih, or_left_comm]

private theorem mem_sortSpans {before : Span → Span → Bool} {x : Span} (l : List Span) :
    x ∈ sortSpans before l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortSpans]
  | cons a l ih => rw [sortSpans, mem_insertSpan, ih, List.mem_cons]

private def unionSpans (xs : List Span) : List Span :=
  ((sortSpans (fun i j => decide (i.1 ≤ j.1)) xs).foldl pushSpan []).reverse

private theorem union_valid {P : ℕ → Prop} (xs : List Span) (h : ∀ i ∈ xs, validOn P i) :
    ∀ j ∈ unionSpans xs, validOn P j := by
  have fold (ys : List Span) (acc : List Span) (hy : ∀ i ∈ ys, validOn P i)
      (ha : ∀ i ∈ acc, validOn P i) : ∀ i ∈ ys.foldl pushSpan acc, validOn P i := by
    induction ys generalizing acc with
    | nil => exact ha
    | cons y ys ih =>
      rw [List.forall_mem_cons] at hy
      exact ih (pushSpan acc y) hy.2 (push_valid ha hy.1)
  intro j hj
  apply fold _ [] (fun i hi => h i ((mem_sortSpans _).mp hi)) (by simp) j
  exact List.mem_reverse.mp hj

private def shortlist (xs : List Span) : List Span :=
  (sortSpans (fun i j => decide (j.2-j.1 ≤ i.2-i.1)) (unionSpans xs)).take 4

private theorem shortlist_valid {P : ℕ → Prop} {xs : List Span} (h : ∀ i ∈ xs, validOn P i) :
    ∀ j ∈ shortlist xs, validOn P j := fun j hj =>
  union_valid xs h j ((mem_sortSpans _).mp (List.mem_of_mem_take hj))

private def attainable (xs : List ℕ) (k t : ℕ) :=
  ∃ s : Finset ℕ, (∀ e ∈ s, e ∈ xs) ∧ s.card = k ∧ ∑ e ∈ s, e = t

private def tableValid (xs : List ℕ) (tab : List Entry) :=
  ∀ ent ∈ tab, validOn (attainable xs ent.1) ent.2

private def coreSpans : List Entry :=
  [(6,9739,10228),(7,22681,28595),(8,9214,63698),(9,5475,94783),
   (10,5575,115654),(11,7274,127451),(12,10053,134302),(13,13930,141899),
   (14,17553,145522),(15,25150,149399),(16,32001,152178),(17,43798,153877),
   (18,64669,153977),(19,95754,150238),(20,130857,136771),(21,149224,149713)]

private def spanBits (v : ℕ) (i : Span) : Bool :=
  let mask := 2^(i.2-i.1+1)-1
  decide ((v >>> i.1) &&& mask = mask)

private theorem spanBits_sound {v t : ℕ} {i : Span} (hb : spanBits v i = true) (hl : i.1 ≤ t) (hh : t ≤ i.2) :
    v.testBit t = true := by
  simp only [spanBits, decide_eq_true_eq] at hb
  have h := congrArg (fun x : ℕ => x.testBit (t-i.1)) hb
  have hidx : t-i.1 < i.2-i.1+1 := by omega
  simpa only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_cancel' hl,
    Nat.testBit_two_pow_sub_one, decide_eq_true hidx, Bool.and_true] using h

private theorem core_valid : tableValid primeExponents coreSpans := by
  have checked : coreSpans.all (fun ent => spanBits (row (rows primeExponents) ent.1) ent.2) = true := by decide +kernel
  intro ent h t hl hh
  exact bit_realized _ (by decide : primeExponents.Nodup)
    (spanBits_sound (List.all_eq_true.mp checked _ h) hl hh)

private def addChoices (e k : ℕ) (tab : List Entry) : List Span :=
  ((tab.filter (fun j => j.1 == k)).map Prod.snd) ++
    ((tab.filter (fun j => j.1+1 == k)).map (fun j => (j.2.1+e,j.2.2+e)))

private theorem addChoices_valid {xs : List ℕ} {e k : ℕ} (hne : e ∉ xs) {tab : List Entry}
    (ht : tableValid xs tab) : ∀ i ∈ addChoices e k tab, validOn (attainable (e::xs) k) i := by
  intro i hi t hl hh
  rcases List.mem_append.mp hi with h|h
  · obtain ⟨ent,hent,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hent
    obtain ⟨s,hs,hc,hsum⟩ := ht ent hm t hl hh
    exact ⟨s, fun x hx => List.mem_cons_of_mem e (hs x hx), hc.trans (eq_of_beq hk), hsum⟩
  · obtain ⟨ent,hent,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,hk⟩ := List.mem_filter.mp hent
    dsimp at hl hh
    obtain ⟨s,hs,hc,hsum⟩ := ht ent hm (t-e) (by omega) (by omega)
    have he : e ∉ s := fun h => hne (hs e h)
    refine ⟨insert e s, ?_, by rw [card_insert_of_notMem he,hc]; exact eq_of_beq hk, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem e (hs x h)
    · rw [sum_insert he,hsum]; omega

private def extendTable (e : ℕ) (tab : List Entry) : List Entry :=
  (List.range 53).flatMap fun k => (shortlist (addChoices e k tab)).map (k, ·)

private theorem extend_valid {xs : List ℕ} {e : ℕ} (hne : e ∉ xs) {tab : List Entry} (ht : tableValid xs tab) :
    tableValid (e::xs) (extendTable e tab) := by
  intro ent hm
  obtain ⟨k,_,hk⟩ := List.mem_flatMap.mp hm
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact shortlist_valid (addChoices_valid hne ht) i hi

private def intervalTable : List ℕ → List Entry
  | [] => coreSpans
  | e::es => extendTable e (intervalTable es)

private theorem intervalTable_valid (xs : List ℕ) (hn : (xs++primeExponents).Nodup) :
    tableValid (xs++primeExponents) (intervalTable xs) := by
  induction xs with
  | nil => exact core_valid
  | cons e es ih => exact extend_valid (List.nodup_cons.mp hn).1 (ih (List.nodup_cons.mp hn).2)

/-- Passing from attainable sums to means discards the at most one rounded lower endpoint. -/
private def meanSpans (tab : List Entry) : List Span :=
  (tab.filter (fun u => decide (0<u.1))).map fun u => (u.2.1/u.1+1, u.2.2/u.1)

private theorem meanSpans_valid {xs : List ℕ} {tab : List Entry} (ht : tableValid xs tab) :
    ∀ i ∈ meanSpans tab, validOn (fun n => ∃ s : Finset ℕ, s.Nonempty ∧
      (∀ e ∈ s, e ∈ xs) ∧ ∑ e ∈ s,e = s.card*n) i := by
  intro i hi n hl hh
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  obtain ⟨hm, hk⟩ := List.mem_filter.mp hu
  have hp : 0 < u.1 := of_decide_eq_true hk
  dsimp at hl hh
  have hlo : u.2.1 < n*u.1 := (Nat.div_lt_iff_lt_mul hp).mp (by omega)
  have hhi : n*u.1 ≤ u.2.2 := (Nat.le_div_iff_mul_le hp).mp hh
  obtain ⟨s,hs,hc,hsum⟩ := ht u hm (n*u.1) hlo.le hhi
  exact ⟨s,card_pos.mp (hc ▸ hp), hs, by rw [hsum,hc,Nat.mul_comm]⟩

private def bigMeans := unionSpans (meanSpans (intervalTable largerExponents))

set_option maxRecDepth 16384 in
private theorem coveredInterval : bigMeans.any (fun i => decide (i.1 ≤ 14264 ∧ 26959568 ≤ i.2)) = true := by
  decide +kernel

/-- The finite-set coverage up to 26,959,568 uses the published prime exponents above 44,497. -/
theorem published_coverage {n : ℕ} (lo : 14264 ≤ n) (hi : n ≤ 26959568) :
    ∃ s : Finset ℕ, s.Nonempty ∧ (∀ e ∈ s, e ∈ publishedExponents) ∧ ∑ e ∈ s,e = s.card*n := by
  obtain ⟨i,hi',h⟩ := List.any_eq_true.mp coveredInterval
  have hb := of_decide_eq_true h
  obtain ⟨s,hs,hp,hm⟩ := union_valid _ (meanSpans_valid (intervalTable_valid largerExponents (by decide))) i hi' n
    (hb.1.trans lo) (hi.trans hb.2)
  exact ⟨s,hs, fun e he => List.mem_toFinset.mpr (hp e he),hm⟩

/-- Primality of the 25 published Mersenne numbers above the certified core suffices
    for the original divisor equation throughout this larger finite interval. -/
theorem divisor_coverage_of_large_primes
    (prime : ∀ e ∈ publishedExponents, 44497 < e → (mersenne e).Prime)
    {n : ℕ} (hn : 2 ≤ n) (hi : n ≤ 26959568) (h76 : n ≠ 76) (h81 : n ≠ 81) :
    ∃ m : ℕ, 1 < m ∧ ∑ d ∈ m.divisors, d = m.divisors.card^n := by
  by_cases hlo : n ≤ 14263
  · obtain ⟨s,hs,hp,hm⟩ := positive hn hlo h76 h81
    exact OMA.R_oeis_a349837_R1.sufficient hs hp hm
  obtain ⟨s,hs,hmem,hm⟩ := published_coverage (by omega) hi
  refine OMA.R_oeis_a349837_R1.sufficient hs (fun e he => ?_) hm
  have hlist := hmem e he
  rcases List.mem_append.mp (List.mem_toFinset.mp hlist) with h|h
  · have large : largerExponents.all (fun j => decide (44497 < j)) = true := by decide +kernel
    exact prime e hlist (of_decide_eq_true (List.all_eq_true.mp large e h))
  · exact llPass_sound (List.all_eq_true.mp prime_tests e h)

end OMA.SigmaTauPositive

theorem OMA.solution : OMA.R_oeis_a349837_R1.H2 := by
  intro n hn hle h76 h81
  exact OMA.SigmaTauPositive.positive hn hle h76 h81
