import OMAStatements.S_oeis_a277623

-- Problem: A277623: Each odd term t of the sequence is followed by t even terms and each odd digit k of the sequence is followed by k even digits.
-- Upstream: formal-conjectures statements/oeis-a277623.lean:0 (declaration OMA.S_oeis_a277623.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Independent disproof using witness 2000000001 (smallest odd number requiring incoming digit state 9).

namespace A277623Disproof

open OMA.S_oeis_a277623

private def foldDigits (init : Option ℕ) (ds : List ℕ) : Option ℕ :=
  ds.foldl (fun state digit => state.bind (consume · digit)) init

private lemma consumeDigits_eq_foldDigits (need n : ℕ) :
    consumeDigits need n = foldDigits (some need) (Nat.digits 10 n).reverse := rfl

private lemma foldDigits_none (ds : List ℕ) : foldDigits none ds = none := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact ih

private lemma foldDigits_append (init : Option ℕ) (ds1 ds2 : List ℕ) :
    foldDigits init (ds1 ++ ds2) = foldDigits (foldDigits init ds1) ds2 := by
  simp [foldDigits, List.foldl_append]

private lemma consume_le_nine {s d r : ℕ} (hs : s ≤ 9) (hd : d < 10)
    (h : consume s d = some r) : r ≤ 9 := by
  by_cases hs0 : s = 0
  · simp only [consume, hs0, ↓reduceIte] at h
    split_ifs at h
    · have := Option.some.inj h; omega
  · simp only [consume, hs0, ↓reduceIte] at h
    split_ifs at h
    · have := Option.some.inj h; omega

private lemma foldDigits_le_nine {ds : List ℕ} {s r : ℕ} (hs : s ≤ 9)
    (hds : ∀ d ∈ ds, d < 10) (h : foldDigits (some s) ds = some r) : r ≤ 9 := by
  induction ds generalizing s with
  | nil =>
    simp [foldDigits] at h
    omega
  | cons d ds ih =>
    change foldDigits (consume s d) ds = some r at h
    cases hc : consume s d with
    | none =>
      rw [hc, foldDigits_none] at h
      cases h
    | some s' =>
      rw [hc] at h
      have hd : d < 10 := hds d (by simp)
      have hs' : s' ≤ 9 := consume_le_nine hs hd hc
      exact ih hs' (fun x hx => hds x (by simp [hx])) h

private lemma consumeDigits_le_nine {s n r : ℕ} (hs : s ≤ 9)
    (h : consumeDigits s n = some r) : r ≤ 9 := by
  rw [consumeDigits_eq_foldDigits] at h
  apply foldDigits_le_nine hs _ h
  intro d hd
  exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)

private lemma consumeDigits_even_le_eight {s n r : ℕ} (hs : s ≤ 9)
    (hpos : 0 < n) (heven : Even n) (h : consumeDigits s n = some r) : r ≤ 8 := by
  rw [consumeDigits_eq_foldDigits] at h
  have hdig : Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
    Nat.digits_def' (by norm_num : 2 ≤ 10) hpos
  rw [hdig, List.reverse_cons, foldDigits_append] at h
  cases hmid : foldDigits (some s) (Nat.digits 10 (n / 10)).reverse with
  | none =>
    rw [hmid, foldDigits_none] at h
    cases h
  | some t =>
    rw [hmid] at h
    have ht : t ≤ 9 := by
      apply foldDigits_le_nine hs _ hmid
      intro d hd
      exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hd)
    change consume t (n % 10) = some r at h
    have heven_mod : Even (n % 10) := by
      rw [Nat.even_iff] at heven ⊢
      omega
    have hnot_odd : ¬ Odd (n % 10) := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at heven_mod
      omega
    by_cases htz : t = 0
    · simp only [consume, htz, ↓reduceIte, hnot_odd] at h
      cases h
    · simp only [consume, htz, ↓reduceIte, heven_mod] at h
      have := Option.some.inj h
      omega

private def rep10 : ℕ → List ℕ
  | 0 => []
  | m + 1 => 1 :: 0 :: rep10 m

private lemma rep10_lt_ten (m : ℕ) : ∀ d ∈ rep10 m, d < 10 := by
  induction m with
  | zero => intro d hd; simp [rep10] at hd
  | succ m ih =>
    intro d hd
    simp only [rep10, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd
    · omega
    · omega
    · exact ih d hd

private lemma rep10_length (m : ℕ) : (rep10 m).length = 2 * m := by
  induction m with
  | zero => simp [rep10]
  | succ m ih => simp [rep10, ih]; omega

private lemma foldDigits_rep10 (m : ℕ) :
    foldDigits (some 0) (rep10 m) = some 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change foldDigits (consume 0 1 |>.bind (consume · 0)) (rep10 m) = some 0
    have hstep : (consume 0 1).bind (consume · 0) = some 0 := by
      decide
    rw [hstep]
    exact ih

private lemma foldDigits_zeros (d : ℕ) :
    foldDigits (some d) (List.replicate d 0) = some 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ]
    change foldDigits (consume (d + 1) 0) (List.replicate d 0) = some 0
    have hstep : consume (d + 1) 0 = some d := by
      unfold consume
      have hev : Even 0 := ⟨0, rfl⟩
      simp [hev]
    rw [hstep]
    exact ih

private lemma ofDigits_injective_of_length {ms : ℕ → List ℕ}
    (hlt : ∀ m, ∀ d ∈ ms m, d < 10)
    (hne : ∀ m, ms m ≠ [])
    (hhead : ∀ m, (ms m).head (hne m) ≠ 0)
    (hlen : Function.Injective (fun m => (ms m).length)) :
    Function.Injective (fun m => Nat.ofDigits 10 (ms m).reverse) := by
  have hdig : ∀ m, Nat.digits 10 (Nat.ofDigits 10 (ms m).reverse) = (ms m).reverse := by
    intro m
    apply Nat.digits_ofDigits 10 (by norm_num : 1 < 10)
    · intro d hd
      exact hlt m d (List.mem_reverse.mp hd)
    · intro hrev
      rw [List.getLast_reverse]
      exact hhead m
  intro m1 m2 h
  dsimp only at h
  have h1 : (ms m1).reverse = (ms m2).reverse := by
    rw [← hdig m1, ← hdig m2, h]
  have h2 : (ms m1).length = (ms m2).length := by
    have := congrArg List.length h1
    simpa using this
  exact hlen h2

private lemma exists_notMem_of_injective (used : Finset ℕ) {f : ℕ → ℕ}
    (hf : Function.Injective f) : ∃ m : ℕ, f m ∉ used := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.range (used.card + 1)).image f ⊆ used := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
    exact hall m
  have hcard : used.card + 1 ≤ used.card := by
    calc
      used.card + 1 = (Finset.range (used.card + 1)).card := by simp
      _ = ((Finset.range (used.card + 1)).image f).card :=
        (Finset.card_image_of_injective _ hf).symm
      _ ≤ used.card := Finset.card_le_card hsub
  omega

private lemma ofDigits_pos_of_valid {l : List ℕ}
    (hlt : ∀ d ∈ l, d < 10) (hne : l ≠ []) (hhead : l.head hne ≠ 0) :
    0 < Nat.ofDigits 10 l.reverse := by
  have hdig : Nat.digits 10 (Nat.ofDigits 10 l.reverse) = l.reverse := by
    apply Nat.digits_ofDigits 10 (by norm_num : 1 < 10)
    · intro d hd
      exact hlt d (List.mem_reverse.mp hd)
    · intro _
      rw [List.getLast_reverse]
      exact hhead
  by_contra h0
  have hz : Nat.ofDigits 10 l.reverse = 0 := by omega
  rw [hz] at hdig
  simp at hdig
  exact hne hdig

private lemma consumeDigits_of_valid {need : ℕ} {l : List ℕ}
    (hlt : ∀ d ∈ l, d < 10) (hne : l ≠ []) (hhead : l.head hne ≠ 0) :
    consumeDigits need (Nat.ofDigits 10 l.reverse) = foldDigits (some need) l := by
  rw [consumeDigits_eq_foldDigits]
  have hdig : Nat.digits 10 (Nat.ofDigits 10 l.reverse) = l.reverse := by
    apply Nat.digits_ofDigits 10 (by norm_num : 1 < 10)
    · intro d hd
      exact hlt d (List.mem_reverse.mp hd)
    · intro _
      rw [List.getLast_reverse]
      exact hhead
  rw [hdig, List.reverse_reverse]

private lemma ofDigits_append_one (l : List ℕ) :
    Odd (Nat.ofDigits 10 (l ++ [1]).reverse) := by
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
  exact ⟨5 * Nat.ofDigits 10 l.reverse, by ring⟩

private lemma ofDigits_append_zero (l : List ℕ) :
    Even (Nat.ofDigits 10 (l ++ [0]).reverse) := by
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits_cons]
  exact ⟨5 * Nat.ofDigits 10 l.reverse, by ring⟩

private lemma candidate_nonempty (used : Finset ℕ) (et ed : ℕ) :
    ({k : ℕ | 0 < k ∧ k ∉ used ∧
      (consume et k).isSome = true ∧
      (consumeDigits ed k).isSome = true}).Nonempty := by
  by_cases het : et = 0
  · subst het
    cases ed with
    | zero =>
      let ms : ℕ → List ℕ := fun m => rep10 m ++ [1]
      have hlt : ∀ m, ∀ d ∈ ms m, d < 10 := by
        intro m d hd
        simp only [ms, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact rep10_lt_ten m d hd
        · omega
      have hne : ∀ m, ms m ≠ [] := by intro m; simp [ms]
      have hhead : ∀ m, (ms m).head (hne m) ≠ 0 := by
        intro m
        cases m with
        | zero => simp [ms, rep10]
        | succ m => simp [ms, rep10]
      have hlen : Function.Injective (fun m => (ms m).length) := by
        intro m1 m2 h
        simp only [ms, List.length_append, List.length_singleton, rep10_length] at h
        omega
      obtain ⟨m, hm⟩ := exists_notMem_of_injective used (ofDigits_injective_of_length hlt hne hhead hlen)
      refine ⟨Nat.ofDigits 10 (ms m).reverse, ?_, hm, ?_, ?_⟩
      · exact ofDigits_pos_of_valid (hlt m) (hne m) (hhead m)
      · have hodd : Odd (Nat.ofDigits 10 (ms m).reverse) := ofDigits_append_one (rep10 m)
        simp [consume, hodd]
      · rw [consumeDigits_of_valid (hlt m) (hne m) (hhead m)]
        simp only [ms, foldDigits_append, foldDigits_rep10]
        decide
    | succ d =>
      let ms : ℕ → List ℕ := fun m => [2] ++ List.replicate d 0 ++ rep10 m ++ [1]
      have hlt : ∀ m, ∀ x ∈ ms m, x < 10 := by
        intro m x hx
        simp only [ms, List.mem_append, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with (((rfl | ⟨_, rfl⟩) | hx) | rfl)
        · omega
        · omega
        · exact rep10_lt_ten m x hx
        · omega
      have hne : ∀ m, ms m ≠ [] := by intro m; simp [ms]
      have hhead : ∀ m, (ms m).head (hne m) ≠ 0 := by intro m; simp [ms]
      have hlen : Function.Injective (fun m => (ms m).length) := by
        intro m1 m2 h
        simp only [ms, List.length_append, List.length_singleton, List.length_replicate,
          rep10_length] at h
        omega
      obtain ⟨m, hm⟩ := exists_notMem_of_injective used (ofDigits_injective_of_length hlt hne hhead hlen)
      refine ⟨Nat.ofDigits 10 (ms m).reverse, ?_, hm, ?_, ?_⟩
      · exact ofDigits_pos_of_valid (hlt m) (hne m) (hhead m)
      · have hodd : Odd (Nat.ofDigits 10 (ms m).reverse) :=
          ofDigits_append_one ([2] ++ List.replicate d 0 ++ rep10 m)
        simp [consume, hodd]
      · rw [consumeDigits_of_valid (hlt m) (hne m) (hhead m)]
        simp only [ms, foldDigits_append]
        have h2 : foldDigits (some (d + 1)) [2] = some d := by
          change consume (d + 1) 2 = some d
          unfold consume
          have hev : Even 2 := ⟨1, rfl⟩
          simp [hev]
        rw [h2, foldDigits_zeros, foldDigits_rep10]
        decide
  · cases ed with
    | zero =>
      let ms : ℕ → List ℕ := fun m => (rep10 m ++ [1]) ++ [0]
      have hlt : ∀ m, ∀ x ∈ ms m, x < 10 := by
        intro m x hx
        simp only [ms, List.mem_append, List.mem_singleton] at hx
        rcases hx with ((hx | rfl) | rfl)
        · exact rep10_lt_ten m x hx
        · omega
        · omega
      have hne : ∀ m, ms m ≠ [] := by intro m; simp [ms]
      have hhead : ∀ m, (ms m).head (hne m) ≠ 0 := by
        intro m
        cases m with
        | zero => simp [ms, rep10]
        | succ m => simp [ms, rep10]
      have hlen : Function.Injective (fun m => (ms m).length) := by
        intro m1 m2 h
        simp only [ms, List.length_append, List.length_singleton, rep10_length] at h
        omega
      obtain ⟨m, hm⟩ := exists_notMem_of_injective used (ofDigits_injective_of_length hlt hne hhead hlen)
      refine ⟨Nat.ofDigits 10 (ms m).reverse, ?_, hm, ?_, ?_⟩
      · exact ofDigits_pos_of_valid (hlt m) (hne m) (hhead m)
      · have heven : Even (Nat.ofDigits 10 (ms m).reverse) :=
          ofDigits_append_zero (rep10 m ++ [1])
        simp [consume, het, heven]
      · rw [consumeDigits_of_valid (hlt m) (hne m) (hhead m)]
        simp only [ms, foldDigits_append, foldDigits_rep10]
        decide
    | succ d =>
      let ms : ℕ → List ℕ := fun m => ([2] ++ List.replicate d 0 ++ rep10 m ++ [1]) ++ [0]
      have hlt : ∀ m, ∀ x ∈ ms m, x < 10 := by
        intro m x hx
        simp only [ms, List.mem_append, List.mem_singleton, List.mem_replicate] at hx
        rcases hx with ((((rfl | ⟨_, rfl⟩) | hx) | rfl) | rfl)
        · omega
        · omega
        · exact rep10_lt_ten m x hx
        · omega
        · omega
      have hne : ∀ m, ms m ≠ [] := by intro m; simp [ms]
      have hhead : ∀ m, (ms m).head (hne m) ≠ 0 := by intro m; simp [ms]
      have hlen : Function.Injective (fun m => (ms m).length) := by
        intro m1 m2 h
        simp only [ms, List.length_append, List.length_singleton, List.length_replicate,
          rep10_length] at h
        omega
      obtain ⟨m, hm⟩ := exists_notMem_of_injective used (ofDigits_injective_of_length hlt hne hhead hlen)
      refine ⟨Nat.ofDigits 10 (ms m).reverse, ?_, hm, ?_, ?_⟩
      · exact ofDigits_pos_of_valid (hlt m) (hne m) (hhead m)
      · have heven : Even (Nat.ofDigits 10 (ms m).reverse) :=
          ofDigits_append_zero ([2] ++ List.replicate d 0 ++ rep10 m ++ [1])
        simp [consume, het, heven]
      · rw [consumeDigits_of_valid (hlt m) (hne m) (hhead m)]
        simp only [ms, foldDigits_append]
        have h2 : foldDigits (some (d + 1)) [2] = some d := by
          change consume (d + 1) 2 = some d
          unfold consume
          have hev : Even 2 := ⟨1, rfl⟩
          simp [hev]
        rw [h2, foldDigits_zeros, foldDigits_rep10]
        decide

private def W : ℕ := 2000000001

private lemma digits_W : Nat.digits 10 W = [1, 0, 0, 0, 0, 0, 0, 0, 0, 2] := by
  have hof : Nat.ofDigits 10 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2] = W := by decide
  rw [← hof]
  exact Nat.digits_ofDigits 10 (by decide) [1, 0, 0, 0, 0, 0, 0, 0, 0, 2] (by decide) (by decide)

private lemma consumeDigits_nine_W : (consumeDigits 9 W).isSome = true := by
  rw [consumeDigits_eq_foldDigits, digits_W]
  decide

private lemma consumeDigits_le_eight_W {d : ℕ} (hd : d ≤ 8) :
    consumeDigits d W = none := by
  rw [consumeDigits_eq_foldDigits, digits_W]
  interval_cases d <;> decide

private lemma greedyState_inv (n : ℕ) :
    (greedyState n).evenDigitsDue ≤ 9 ∧
    ((greedyState n).evenTermsDue = 0 → (greedyState n).evenDigitsDue ≤ 8) ∧
    W ∉ (greedyState n).used := by
  induction n with
  | zero =>
    refine ⟨by simp [greedyState], by simp [greedyState], ?_⟩
    simp [greedyState, W]
  | succ n ih =>
    rcases ih with ⟨hdig, himp, hW⟩
    set current := greedyState n
    set S : Set ℕ := {k : ℕ | 0 < k ∧ k ∉ current.used ∧
      (consume current.evenTermsDue k).isSome = true ∧
      (consumeDigits current.evenDigitsDue k).isSome = true}
    have hne : S.Nonempty := candidate_nonempty current.used current.evenTermsDue current.evenDigitsDue
    have hmem : sInf S ∈ S := Nat.sInf_mem hne
    set nxt := sInf S
    rcases hmem with ⟨hpos, _, hterm, hcdig⟩
    rcases Option.isSome_iff_exists.mp hterm with ⟨et', het'⟩
    rcases Option.isSome_iff_exists.mp hcdig with ⟨ed', hed'⟩
    have hstep_used : (greedyState (n + 1)).used = insert nxt current.used := rfl
    have hstep_et : (greedyState (n + 1)).evenTermsDue = et' := by
      change (consume current.evenTermsDue nxt).getD 0 = et'
      rw [het']
      rfl
    have hstep_ed : (greedyState (n + 1)).evenDigitsDue = ed' := by
      change (consumeDigits current.evenDigitsDue nxt).getD 0 = ed'
      rw [hed']
      rfl
    rw [hstep_used, hstep_et, hstep_ed]
    refine ⟨consumeDigits_le_nine hdig hed', ?_, ?_⟩
    · intro het0
      subst het0
      by_cases hct : current.evenTermsDue = 0
      · rw [hct] at het'
        unfold consume at het'
        simp only [↓reduceIte] at het'
        split_ifs at het'
        have h0 : nxt = 0 := Option.some.inj het'
        omega
      · unfold consume at het'
        simp only [hct, ↓reduceIte] at het'
        split_ifs at het' with hev
        exact consumeDigits_even_le_eight hdig hpos hev hed'
    · intro hin
      rcases Finset.mem_insert.mp hin with hEq | hOld
      · have hoddW : Odd W := ⟨1000000000, by decide⟩
        have hnotEvenW : ¬ Even W := by
          rw [Nat.even_iff]
          decide
        rw [← hEq] at het' hed'
        have hct0 : current.evenTermsDue = 0 := by
          by_contra hct
          unfold consume at het'
          simp only [hct, ↓reduceIte, hnotEvenW] at het'
          cases het'
        have hed8 : current.evenDigitsDue ≤ 8 := himp hct0
        rw [consumeDigits_le_eight_W hed8] at hed'
        cases hed'
      · exact hW hOld

end A277623Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro hmain
  have hodd : Odd A277623Disproof.W := ⟨1000000000, by decide⟩
  have hdig : ∃ need : ℕ, need ≤ 9 ∧ (OMA.S_oeis_a277623.consumeDigits need A277623Disproof.W).isSome = true :=
    ⟨9, by omega, A277623Disproof.consumeDigits_nine_W⟩
  obtain ⟨n, hn⟩ := hmain A277623Disproof.W hodd hdig
  exact (A277623Disproof.greedyState_inv n).2.2 hn
