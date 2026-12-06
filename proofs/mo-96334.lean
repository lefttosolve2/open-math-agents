import OMAStatements.S_mo_96334

private def ways : ℕ → ℕ → ℕ
  | 0, rem => if rem == 0 then 1 else 0
  | k + 1, rem =>
    let w := 60 / (k + 1)
    (List.range (k + 2)).foldl
      (fun acc c => acc + if c * w ≤ rem then ways k (rem - c * w) else 0) 0

private lemma foldl_add_eq_sum (m : ℕ) (g : ℕ → ℕ) :
    (List.range m).foldl (fun acc c => acc + g c) 0 = ∑ c ∈ Finset.range m, g c := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

private def snocEmb (n c : ℕ) : (Fin n → ℕ) ↪ (Fin (n + 1) → ℕ) :=
  ⟨fun b' => Fin.snoc b' c, fun b1 b2 h => by simpa using congrArg Fin.init h⟩

private lemma snocEmb_apply (n c : ℕ) (b' : Fin n → ℕ) : snocEmb n c b' = Fin.snoc b' c := rfl

private lemma ways_eq_card (n rem : ℕ) :
    ways n rem = ((Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)).filter
      (fun b : Fin n → ℕ => ∑ k : Fin n, b k * (60 / (k.val + 1)) = rem)).card := by
  induction n generalizing rem with
  | zero =>
    unfold ways
    have huniq : (Fintype.piFinset fun k : Fin 0 => Finset.range (k.val + 2)) = {Fin.elim0} := by
      ext b
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [huniq]
    by_cases hr : rem = 0
    · subst hr; simp
    · simp [beq_false_of_ne hr, Ne.symm hr]
  | succ n ih =>
    unfold ways
    have hfold := foldl_add_eq_sum (n + 2)
      (fun c => if c * (60 / (n + 1)) ≤ rem then ways n (rem - c * (60 / (n + 1))) else 0)
    rw [hfold]
    let e : (Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun b => (Fin.init b, b (Fin.last n))
        left_inv := fun p => Prod.ext (by simp) (by simp)
        right_inv := fun b => Fin.snoc_init_self b }
    let P (b : Fin (n + 1) → ℕ) : Prop := ∑ k : Fin (n + 1), b k * (60 / (k.val + 1)) = rem
    let box := Fintype.piFinset fun k : Fin (n + 1) => Finset.range (k.val + 2)
    let box' := Fintype.piFinset fun k : Fin n => Finset.range (k.val + 2)
    have hsplit : box.filter P = (Finset.range (n + 2)).biUnion (fun c =>
        (box'.filter (fun b' =>
          ∑ k : Fin n, b' k * (60 / (k.val + 1)) + c * (60 / (n + 1)) = rem)).map
          (snocEmb n c)) := by
      ext b
      simp only [Finset.mem_filter, box, Fintype.mem_piFinset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_map, snocEmb_apply, box']
      constructor
      · rintro ⟨hb, hsum⟩
        refine ⟨b (Fin.last n), ?_, Fin.init b, ⟨fun k => ?_, ?_⟩, Fin.snoc_init_self b⟩
        · simpa [Fin.val_last] using hb (Fin.last n)
        · simpa [Fin.init, Fin.val_castSucc] using hb k.castSucc
        · dsimp [P] at hsum
          rw [Fin.sum_univ_castSucc] at hsum
          simpa [Fin.init, Fin.val_castSucc, Fin.val_last] using hsum
      · rintro ⟨c, hc, b', ⟨hb', hsum'⟩, rfl⟩
        refine ⟨fun k => ?_, ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) k
          · simpa [Fin.snoc_last, Fin.val_last] using hc
          · simpa [Fin.snoc_castSucc, Fin.val_castSucc] using hb' j
        · dsimp [P]
          rw [Fin.sum_univ_castSucc]
          simpa [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last] using hsum'
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.card_map]
      by_cases hle : c * (60 / (n + 1)) ≤ rem
      · rw [if_pos hle, ih (rem - c * (60 / (n + 1)))]
        congr 1; ext b'
        simp only [Finset.mem_filter]
        constructor <;> rintro ⟨hb', hs⟩ <;> exact ⟨hb', by omega⟩
      · rw [if_neg hle]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b' _; omega
    · intro c1 _ c2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro b hm1 hm2
      simp only [Finset.mem_map, Finset.mem_filter, snocEmb_apply] at hm1 hm2
      rcases hm1 with ⟨b1, _, rfl⟩
      rcases hm2 with ⟨b2, _, hbeq⟩
      have hlast := congrArg (fun f => f (Fin.last n)) hbeq
      simp only [Fin.snoc_last] at hlast
      exact hne hlast.symm

private theorem dvd60 : ∀ j < 6, (j + 1) ∣ 60 := by decide

private lemma egyptCount_eq_ways (n : ℕ) (hn : n ≤ 6) :
    OMA.S_mo_96334.egyptCount n = ways n 60 := by
  rw [ways_eq_card n 60]
  unfold OMA.S_mo_96334.egyptCount
  congr 1; ext b
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hb, hs⟩ <;> refine ⟨hb, ?_⟩
  · have hq : ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) = (60 : ℚ) := by
      have hmul := congrArg (fun x : ℚ => 60 * x) hs
      rw [Finset.mul_sum] at hmul
      push_cast
      have hterm : ∑ k : Fin n, (b k : ℚ) * ((60 / (k.val + 1) : ℕ) : ℚ) =
          ∑ k : Fin n, 60 * ((b k : ℚ) / ((k.val : ℚ) + 1)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdvd := dvd60 k.val (by omega)
        have hk0 : ((k.val : ℚ) + 1) ≠ 0 := by positivity
        have hcast : ((60 / (k.val + 1) : ℕ) : ℚ) = 60 / ((k.val : ℚ) + 1) := by
          have hm : (k.val + 1) * (60 / (k.val + 1)) = 60 := Nat.mul_div_cancel' hdvd
          have hqm : ((k.val : ℚ) + 1) * ((60 / (k.val + 1) : ℕ) : ℚ) = 60 := by exact_mod_cast hm
          field_simp [hk0] at hqm ⊢
          linarith
        rw [hcast]; ring
      rw [hterm, hmul]; ring
    exact_mod_cast hq
  · have hq : 60 * (∑ k : Fin n, (b k : ℚ) / ((k.val : ℚ) + 1)) = 60 * 1 := by
      rw [Finset.mul_sum]
      have hterm : ∑ k : Fin n, 60 * ((b k : ℚ) / ((k.val : ℚ) + 1)) =
          ((∑ k : Fin n, b k * (60 / (k.val + 1)) : ℕ) : ℚ) := by
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdvd := dvd60 k.val (by omega)
        have hk0 : ((k.val : ℚ) + 1) ≠ 0 := by positivity
        have hcast : ((60 / (k.val + 1) : ℕ) : ℚ) = 60 / ((k.val : ℚ) + 1) := by
          have hm : (k.val + 1) * (60 / (k.val + 1)) = 60 := Nat.mul_div_cancel' hdvd
          have hqm : ((k.val : ℚ) + 1) * ((60 / (k.val + 1) : ℕ) : ℚ) = 60 := by exact_mod_cast hm
          field_simp [hk0] at hqm ⊢
          linarith
        rw [hcast]; ring
      rw [hterm, hs]; norm_num
    linarith

private theorem ways_vals :
    [ways 1 60, ways 2 60, ways 3 60, ways 4 60, ways 5 60, ways 6 60] = [1, 2, 3, 5, 6, 13] := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_96334.main := by
  have h1 := egyptCount_eq_ways 1 (by norm_num)
  have h2 := egyptCount_eq_ways 2 (by norm_num)
  have h3 := egyptCount_eq_ways 3 (by norm_num)
  have h4 := egyptCount_eq_ways 4 (by norm_num)
  have h5 := egyptCount_eq_ways 5 (by norm_num)
  have h6 := egyptCount_eq_ways 6 (by norm_num)
  simpa [List.range_succ, h1, h2, h3, h4, h5, h6] using ways_vals
