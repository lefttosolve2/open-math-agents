import OMAReductions.R_wp_j_barwise_R1

namespace OMA_wp_j_barwise_H1

open OMA.S_wp_j_barwise

private abbrev Val := Option (List ℕ × List ℕ)

private def eraseAll (x : ℕ) (l : List ℕ) : List ℕ :=
  l.foldr (fun y acc => if y = x then acc else y :: acc) []

private lemma mem_eraseAll {x y : ℕ} {l : List ℕ} :
    y ∈ eraseAll x l ↔ y ∈ l ∧ y ≠ x := by
  induction l with
  | nil => simp [eraseAll]
  | cons a t ih =>
    simp only [eraseAll, List.foldr_cons]
    split_ifs with hax
    · subst hax
      simp only [List.mem_cons]
      change y ∈ eraseAll a t ↔ _
      rw [ih]
      exact ⟨fun ⟨hm, hne⟩ => ⟨Or.inr hm, hne⟩, fun ⟨hm, hne⟩ => ⟨hm.resolve_left hne, hne⟩⟩
    · simp only [List.mem_cons]
      change (y = a ∨ y ∈ eraseAll x t) ↔ _
      rw [ih]
      constructor
      · rintro (rfl | ⟨hm, hne⟩)
        · exact ⟨Or.inl rfl, hax⟩
        · exact ⟨Or.inr hm, hne⟩
      · rintro ⟨rfl | hm, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hne⟩

private lemma toFinset_eraseAll (x : ℕ) (l : List ℕ) :
    (eraseAll x l).toFinset = l.toFinset.erase x := by
  ext y
  simp [mem_eraseAll, and_comm]

private lemma primrec₂_eraseAll : Primrec₂ eraseAll :=
  Primrec.list_foldr (Primrec.snd : Primrec (fun p : ℕ × List ℕ => p.2))
    (Primrec.const ([] : List ℕ))
    (h := fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) => if q.1 = p.1 then q.2 else q.1 :: q.2)
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

private lemma lt_pair_of_pos {a b : ℕ} (ha : 0 < a) : b < Nat.pair a b := by
  rw [Nat.pair]
  split_ifs with h
  · nlinarith
  · nlinarith

private lemma left_lt_pair_of_pos {a u v : ℕ} (ha : 0 < a) : u < Nat.pair a (Nat.pair u v) :=
  lt_of_le_of_lt (Nat.left_le_pair u v) (lt_pair_of_pos ha)

private lemma right_lt_pair_of_pos {a u v : ℕ} (ha : 0 < a) : v < Nat.pair a (Nat.pair u v) :=
  lt_of_le_of_lt (Nat.right_le_pair u v) (lt_pair_of_pos ha)

private def stepVal (l : List Val) : Val :=
  let n := l.length
  let tag := n.unpair.1
  let arg := n.unpair.2
  let u := arg.unpair.1
  let v := arg.unpair.2
  if tag = 0 then some ([u, v], [])
  else if tag = 1 then some ([u, v], [])
  else if tag = 2 then some ([u], [v])
  else if tag = 3 then (l[arg]?).bind id
  else if tag = 4 then
    ((l[u]?).bind id).bind fun p =>
      ((l[v]?).bind id).bind fun q => some (p.1 ++ q.1, p.2 ++ q.2)
  else if tag = 5 then
    ((l[v]?).bind id).bind fun p => some (eraseAll u p.1, p.2)
  else if tag = 6 then
    ((l[v]?).bind id).bind fun p => some (p.1, eraseAll u p.2)
  else none

private lemma primrec_stepVal : Primrec stepVal := by
  have hlen : Primrec (fun l : List Val => l.length) := Primrec.list_length
  have htag : Primrec (fun l : List Val => l.length.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hlen)
  have harg : Primrec (fun l : List Val => l.length.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hlen)
  have hu : Primrec (fun l : List Val => l.length.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp harg)
  have hv : Primrec (fun l : List Val => l.length.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp harg)
  have hget : ∀ (idx : List Val → ℕ), Primrec idx →
      Primrec (fun l : List Val => (l[idx l]?).bind id) := fun idx hidx =>
    Primrec.option_bind (Primrec.list_getElem?.comp Primrec.id hidx) Primrec.snd
  have h01 : Primrec (fun l : List Val =>
      (some ([l.length.unpair.2.unpair.1, l.length.unpair.2.unpair.2], []) : Val)) :=
    Primrec.option_some.comp <|
      Primrec.pair
        (Primrec.list_cons.comp hu (Primrec.list_cons.comp hv (Primrec.const [])))
        (Primrec.const [])
  have h2 : Primrec (fun l : List Val =>
      (some ([l.length.unpair.2.unpair.1], [l.length.unpair.2.unpair.2]) : Val)) :=
    Primrec.option_some.comp <|
      Primrec.pair
        (Primrec.list_cons.comp hu (Primrec.const []))
        (Primrec.list_cons.comp hv (Primrec.const []))
  have h3 : Primrec (fun l : List Val => (l[l.length.unpair.2]?).bind id) := hget _ harg
  have h4 : Primrec (fun l : List Val =>
      ((l[l.length.unpair.2.unpair.1]?).bind id).bind fun p =>
        ((l[l.length.unpair.2.unpair.2]?).bind id).bind fun q =>
          some (p.1 ++ q.1, p.2 ++ q.2)) := by
    refine Primrec.option_bind (hget _ hu) ?_
    refine Primrec.option_bind ((hget _ hv).comp Primrec.fst) ?_
    refine Primrec.option_some.comp ?_
    exact Primrec.pair
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have h5 : Primrec (fun l : List Val =>
      ((l[l.length.unpair.2.unpair.2]?).bind id).bind fun p =>
        some (eraseAll l.length.unpair.2.unpair.1 p.1, p.2)) := by
    refine Primrec.option_bind (hget _ hv) ?_
    refine Primrec.option_some.comp ?_
    exact Primrec.pair
      (primrec₂_eraseAll.comp (hu.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  have h6 : Primrec (fun l : List Val =>
      ((l[l.length.unpair.2.unpair.2]?).bind id).bind fun p =>
        some (p.1, eraseAll l.length.unpair.2.unpair.1 p.2)) := by
    refine Primrec.option_bind (hget _ hv) ?_
    refine Primrec.option_some.comp ?_
    exact Primrec.pair
      (Primrec.fst.comp Primrec.snd)
      (primrec₂_eraseAll.comp (hu.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  unfold stepVal
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h01 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h01 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) h2 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) h5 <|
    Primrec.ite (Primrec.eq.comp htag (Primrec.const 6)) h6 (Primrec.const none)

private def evalCode (n : ℕ) : Val :=
  let tag := n.unpair.1
  let arg := n.unpair.2
  let u := arg.unpair.1
  let v := arg.unpair.2
  if h0 : tag = 0 then some ([u, v], [])
  else if h1 : tag = 1 then some ([u, v], [])
  else if h2 : tag = 2 then some ([u], [v])
  else if h3 : tag = 3 then
    have : arg < n := by
      have hpair : Nat.pair tag arg = n := Nat.pair_unpair n
      rw [← hpair, h3]; exact lt_pair_of_pos (by omega)
    evalCode arg
  else if h4 : tag = 4 then
    have hu_lt : u < n := by
      have hpair : Nat.pair tag (Nat.pair u v) = n := by
        simp only [tag, arg, u, v, Nat.pair_unpair]
      rw [← hpair, h4]; exact left_lt_pair_of_pos (by omega)
    have hv_lt : v < n := by
      have hpair : Nat.pair tag (Nat.pair u v) = n := by
        simp only [tag, arg, u, v, Nat.pair_unpair]
      rw [← hpair, h4]; exact right_lt_pair_of_pos (by omega)
    (evalCode u).bind fun p => (evalCode v).bind fun q => some (p.1 ++ q.1, p.2 ++ q.2)
  else if h5 : tag = 5 then
    have hv_lt : v < n := by
      have hpair : Nat.pair tag (Nat.pair u v) = n := by
        simp only [tag, arg, u, v, Nat.pair_unpair]
      rw [← hpair, h5]; exact right_lt_pair_of_pos (by omega)
    (evalCode v).bind fun p => some (eraseAll u p.1, p.2)
  else if h6 : tag = 6 then
    have hv_lt : v < n := by
      have hpair : Nat.pair tag (Nat.pair u v) = n := by
        simp only [tag, arg, u, v, Nat.pair_unpair]
      rw [← hpair, h6]; exact right_lt_pair_of_pos (by omega)
    (evalCode v).bind fun p => some (p.1, eraseAll u p.2)
  else none

private lemma stepVal_range_map (n : ℕ) :
    stepVal ((List.range n).map evalCode) = evalCode n := by
  have hlen : ((List.range n).map evalCode).length = n := by simp
  have hget : ∀ k, k < n → (((List.range n).map evalCode)[k]?).bind id = evalCode k := by
    intro k hk
    simp [hk]
  unfold stepVal
  rw [evalCode.eq_def]
  dsimp only
  rw [hlen]
  by_cases h0 : n.unpair.1 = 0
  · rw [if_pos h0, dif_pos h0]
  rw [if_neg h0, dif_neg h0]
  by_cases h1 : n.unpair.1 = 1
  · rw [if_pos h1, dif_pos h1]
  rw [if_neg h1, dif_neg h1]
  by_cases h2 : n.unpair.1 = 2
  · rw [if_pos h2, dif_pos h2]
  rw [if_neg h2, dif_neg h2]
  by_cases h3 : n.unpair.1 = 3
  · rw [if_pos h3, dif_pos h3]
    have hlt : n.unpair.2 < n :=
      calc n.unpair.2 < Nat.pair 3 n.unpair.2 := lt_pair_of_pos (by decide)
        _ = n := by rw [← h3, Nat.pair_unpair n]
    exact hget _ hlt
  rw [if_neg h3, dif_neg h3]
  by_cases h4 : n.unpair.1 = 4
  · rw [if_pos h4, dif_pos h4]
    have hpair : Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
      rw [Nat.pair_unpair n.unpair.2, ← h4, Nat.pair_unpair n]
    have hu_lt : n.unpair.2.unpair.1 < n :=
      calc n.unpair.2.unpair.1 < Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
            left_lt_pair_of_pos (by decide)
        _ = n := hpair
    have hv_lt : n.unpair.2.unpair.2 < n :=
      calc n.unpair.2.unpair.2 < Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
            right_lt_pair_of_pos (by decide)
        _ = n := hpair
    rw [hget _ hu_lt, hget _ hv_lt]
  rw [if_neg h4, dif_neg h4]
  by_cases h5 : n.unpair.1 = 5
  · rw [if_pos h5, dif_pos h5]
    have hpair : Nat.pair 5 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
      rw [Nat.pair_unpair n.unpair.2, ← h5, Nat.pair_unpair n]
    have hv_lt : n.unpair.2.unpair.2 < n :=
      calc n.unpair.2.unpair.2 < Nat.pair 5 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
            right_lt_pair_of_pos (by decide)
        _ = n := hpair
    rw [hget _ hv_lt]
  rw [if_neg h5, dif_neg h5]
  by_cases h6 : n.unpair.1 = 6
  · rw [if_pos h6, dif_pos h6]
    have hpair : Nat.pair 6 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
      rw [Nat.pair_unpair n.unpair.2, ← h6, Nat.pair_unpair n]
    have hv_lt : n.unpair.2.unpair.2 < n :=
      calc n.unpair.2.unpair.2 < Nat.pair 6 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
            right_lt_pair_of_pos (by decide)
        _ = n := hpair
    rw [hget _ hv_lt]
  rw [if_neg h6, dif_neg h6]

private lemma primrec_evalCode : Primrec evalCode := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => evalCode n) :=
    Primrec.nat_strong_rec (fun (_ : Unit) n => evalCode n)
      (g := fun _ l => some (stepVal l))
      (Primrec.option_some.comp (primrec_stepVal.comp Primrec.snd))
      (fun _ n => by rw [stepVal_range_map])
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma evalCode_of_formula (φ : Formula) :
    ∃ fe fs : List ℕ, evalCode φ.code = some (fe, fs) ∧
      fe.toFinset = φ.freeElem ∧ fs.toFinset = φ.freeSet := by
  induction φ with
  | lt x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [evalCode.eq_def]; simp [Formula.code]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | eq x y =>
    refine ⟨[x, y], [], ?_, ?_, ?_⟩
    · rw [evalCode.eq_def]; simp [Formula.code]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | mem x X =>
    refine ⟨[x], [X], ?_, ?_, ?_⟩
    · rw [evalCode.eq_def]; simp [Formula.code]
    · simp [Formula.freeElem]
    · simp [Formula.freeSet]
  | neg φ ih =>
    obtain ⟨fe, fs, hval, hfe, hfs⟩ := ih
    refine ⟨fe, fs, ?_, hfe, hfs⟩
    rw [evalCode.eq_def]; simp [Formula.code, hval]
  | conj φ ψ ihφ ihψ =>
    obtain ⟨fe1, fs1, hval1, hfe1, hfs1⟩ := ihφ
    obtain ⟨fe2, fs2, hval2, hfe2, hfs2⟩ := ihψ
    refine ⟨fe1 ++ fe2, fs1 ++ fs2, ?_, ?_, ?_⟩
    · rw [evalCode.eq_def]; simp [Formula.code, hval1, hval2]
    · simp [Formula.freeElem, hfe1, hfe2]
    · simp [Formula.freeSet, hfs1, hfs2]
  | exElem x φ ih =>
    obtain ⟨fe, fs, hval, hfe, hfs⟩ := ih
    refine ⟨eraseAll x fe, fs, ?_, ?_, hfs⟩
    · rw [evalCode.eq_def]; simp [Formula.code, hval]
    · rw [toFinset_eraseAll, hfe]; rfl
  | exSet X φ ih =>
    obtain ⟨fe, fs, hval, hfe, hfs⟩ := ih
    refine ⟨fe, eraseAll X fs, ?_, hfe, ?_⟩
    · rw [evalCode.eq_def]; simp [Formula.code, hval]
    · rw [toFinset_eraseAll, hfs]; rfl

private lemma formula_of_evalCode (n : ℕ) :
    ∀ fe fs : List ℕ, evalCode n = some (fe, fs) →
      ∃ φ : Formula, φ.code = n ∧ fe.toFinset = φ.freeElem ∧ fs.toFinset = φ.freeSet := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro fe fs hval
    rw [evalCode.eq_def] at hval
    dsimp only at hval
    by_cases h0 : n.unpair.1 = 0
    · simp only [h0, dite_true, Option.some.injEq, Prod.mk.injEq] at hval
      obtain ⟨rfl, rfl⟩ := hval
      refine ⟨Formula.lt n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_, ?_, ?_⟩
      · simp [Formula.code, ← h0, Nat.pair_unpair]
      · simp [Formula.freeElem]
      · simp [Formula.freeSet]
    by_cases h1 : n.unpair.1 = 1
    · simp only [h0, h1, dite_false, dite_true, Option.some.injEq, Prod.mk.injEq] at hval
      obtain ⟨rfl, rfl⟩ := hval
      refine ⟨Formula.eq n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_, ?_, ?_⟩
      · simp [Formula.code, ← h1, Nat.pair_unpair]
      · simp [Formula.freeElem]
      · simp [Formula.freeSet]
    by_cases h2 : n.unpair.1 = 2
    · simp only [h0, h1, h2, dite_false, dite_true, Option.some.injEq, Prod.mk.injEq] at hval
      obtain ⟨rfl, rfl⟩ := hval
      refine ⟨Formula.mem n.unpair.2.unpair.1 n.unpair.2.unpair.2, ?_, ?_, ?_⟩
      · simp [Formula.code, ← h2, Nat.pair_unpair]
      · simp [Formula.freeElem]
      · simp [Formula.freeSet]
    by_cases h3 : n.unpair.1 = 3
    · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3] at hval
      have hlt : n.unpair.2 < n :=
        calc n.unpair.2 < Nat.pair 3 n.unpair.2 := lt_pair_of_pos (by decide)
          _ = n := by rw [← h3, Nat.pair_unpair n]
      obtain ⟨φ, hφc, hfe, hfs⟩ := ih _ hlt fe fs hval
      refine ⟨Formula.neg φ, ?_, hfe, hfs⟩
      simp [Formula.code, hφc, ← h3, Nat.pair_unpair]
    by_cases h4 : n.unpair.1 = 4
    · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4] at hval
      have hpair : Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
        rw [Nat.pair_unpair n.unpair.2, ← h4, Nat.pair_unpair n]
      have hu_lt : n.unpair.2.unpair.1 < n :=
        calc n.unpair.2.unpair.1 < Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
              left_lt_pair_of_pos (by decide)
          _ = n := hpair
      have hv_lt : n.unpair.2.unpair.2 < n :=
        calc n.unpair.2.unpair.2 < Nat.pair 4 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
              right_lt_pair_of_pos (by decide)
          _ = n := hpair
      cases hu : evalCode n.unpair.2.unpair.1 with
      | none => simp [hu] at hval
      | some p =>
        cases hv : evalCode n.unpair.2.unpair.2 with
        | none => simp [hu, hv] at hval
        | some q =>
          simp only [hu, hv, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hval
          obtain ⟨rfl, rfl⟩ := hval
          obtain ⟨φ, hφc, hfe1, hfs1⟩ := ih _ hu_lt p.1 p.2 hu
          obtain ⟨ψ, hψc, hfe2, hfs2⟩ := ih _ hv_lt q.1 q.2 hv
          refine ⟨Formula.conj φ ψ, ?_, ?_, ?_⟩
          · simp [Formula.code, hφc, hψc, ← h4, Nat.pair_unpair]
          · simp [Formula.freeElem, hfe1, hfe2]
          · simp [Formula.freeSet, hfs1, hfs2]
    by_cases h5 : n.unpair.1 = 5
    · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_pos h5] at hval
      have hpair : Nat.pair 5 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
        rw [Nat.pair_unpair n.unpair.2, ← h5, Nat.pair_unpair n]
      have hv_lt : n.unpair.2.unpair.2 < n :=
        calc n.unpair.2.unpair.2 < Nat.pair 5 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
              right_lt_pair_of_pos (by decide)
          _ = n := hpair
      cases hv : evalCode n.unpair.2.unpair.2 with
      | none => simp [hv] at hval
      | some p =>
        simp only [hv, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hval
        obtain ⟨rfl, rfl⟩ := hval
        obtain ⟨φ, hφc, hfe, hfs⟩ := ih _ hv_lt p.1 p.2 hv
        refine ⟨Formula.exElem n.unpair.2.unpair.1 φ, ?_, ?_, hfs⟩
        · simp [Formula.code, hφc, ← h5, Nat.pair_unpair]
        · rw [toFinset_eraseAll, hfe]; rfl
    by_cases h6 : n.unpair.1 = 6
    · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_pos h6] at hval
      have hpair : Nat.pair 6 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) = n := by
        rw [Nat.pair_unpair n.unpair.2, ← h6, Nat.pair_unpair n]
      have hv_lt : n.unpair.2.unpair.2 < n :=
        calc n.unpair.2.unpair.2 < Nat.pair 6 (Nat.pair n.unpair.2.unpair.1 n.unpair.2.unpair.2) :=
              right_lt_pair_of_pos (by decide)
          _ = n := hpair
      cases hv : evalCode n.unpair.2.unpair.2 with
      | none => simp [hv] at hval
      | some p =>
        simp only [hv, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hval
        obtain ⟨rfl, rfl⟩ := hval
        obtain ⟨φ, hφc, hfe, hfs⟩ := ih _ hv_lt p.1 p.2 hv
        refine ⟨Formula.exSet n.unpair.2.unpair.1 φ, ?_, hfe, ?_⟩
        · simp [Formula.code, hφc, ← h6, Nat.pair_unpair]
        · rw [toFinset_eraseAll, hfs]; rfl
    · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6] at hval
      simp at hval

private lemma isSentence_code_iff (n : ℕ) :
    (∃ φ : Formula, φ.code = n ∧ φ.IsSentence) ↔ evalCode n = some ([], []) := by
  constructor
  · rintro ⟨φ, rfl, hfe0, hfs0⟩
    obtain ⟨fe, fs, hval, hfe, hfs⟩ := evalCode_of_formula φ
    have hfe_nil : fe = [] := by
      cases fe with
      | nil => rfl
      | cons a t =>
        exfalso
        have : a ∈ (a :: t).toFinset := by simp
        rw [hfe, hfe0] at this
        exact Finset.notMem_empty a this
    have hfs_nil : fs = [] := by
      cases fs with
      | nil => rfl
      | cons a t =>
        exfalso
        have : a ∈ (a :: t).toFinset := by simp
        rw [hfs, hfs0] at this
        exact Finset.notMem_empty a this
    rw [hval, hfe_nil, hfs_nil]
  · intro hval
    obtain ⟨φ, hφc, hfe, hfs⟩ := formula_of_evalCode n [] [] hval
    exact ⟨φ, hφc, by simpa using hfe.symm, by simpa using hfs.symm⟩

end OMA_wp_j_barwise_H1

theorem OMA.solution : OMA.R_wp_j_barwise_R1.H1 := by
  obtain ⟨inst, hf⟩ :=
    (Primrec.eq.comp OMA_wp_j_barwise_H1.primrec_evalCode (Primrec.const (some ([], []))) :
      PrimrecPred (fun n : ℕ => OMA_wp_j_barwise_H1.evalCode n = some ([], [])))
  have hcomp : ComputablePred (fun n : ℕ => OMA_wp_j_barwise_H1.evalCode n = some ([], [])) :=
    ComputablePred.computable_iff.mpr ⟨fun n => @decide _ (inst n), hf.to_comp,
      funext fun n => propext (@decide_eq_true_iff _ (inst n)).symm⟩
  unfold OMA.R_wp_j_barwise_R1.H1
  convert hcomp using 1
  ext n
  exact OMA_wp_j_barwise_H1.isSentence_code_iff n
