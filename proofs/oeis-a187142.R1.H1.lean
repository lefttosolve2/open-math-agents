import OMAReductions.R_oeis_a187142_R1

namespace A187142H1

open OMA.S_oeis_a187142

def cfQ (s m d : ℕ) : ℕ := (s + m) / d

def cfStep (k s : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
  let q := cfQ s st.1 st.2
  let m' := q * st.2 - st.1
  (m', (k - m' * m') / st.2)

def cfState (k s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 => cfStep k s (cfState k s i)

def stepOK (k s : ℕ) (st : ℕ × ℕ) : Bool :=
  let m := st.1
  let d := st.2
  let q := cfQ s m d
  let m' := q * d - m
  let d' := (k - m' * m') / d
  Nat.blt 0 d && Nat.ble m (q * d) && Nat.blt (m' * m') k && (d * d' == k - m' * m')

def insertUniq (x : ℕ) (l : List ℕ) : List ℕ :=
  if l.contains x then l else x :: l

def cfLoop (k s : ℕ) (target : ℕ × ℕ) : ℕ → ℕ × ℕ → List ℕ → Option ℕ
  | 0, _, _ => none
  | fuel + 1, cur, acc =>
    if stepOK k s cur then
      let acc' := insertUniq (cfQ s cur.1 cur.2) acc
      let nxt := cfStep k s cur
      if nxt == target then
        some acc'.length
      else
        cfLoop k s target fuel nxt acc'
    else
      none

def cfCardOpt (k s : ℕ) : Option ℕ :=
  if k == s * s then some 1
  else cfLoop k s (cfStep k s (0, 1)) 65 (cfStep k s (0, 1)) [s]

def targetVal : ℕ → ℕ
  | 2 => 2
  | 3 => 7
  | 4 => 14
  | 5 => 19
  | 6 => 61
  | 7 => 94
  | 8 => 151
  | 9 => 211
  | 10 => 436
  | 11 => 604
  | 12 => 844
  | 13 => 919
  | _ => 0

def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, k, s =>
    let s' := if Nat.ble ((s + 1) * (s + 1)) k then s + 1 else s
    if Nat.ble (s' * s') k && Nat.blt k ((s' + 1) * (s' + 1)) then
      match cfCardOpt k s' with
      | none => false
      | some c =>
        let ok := Nat.blt c 2 || Nat.blt 13 c || Nat.ble (targetVal c) k
        ok && checkRange count (k + 1) s'
    else
      false

private lemma insertUniq_nodup {x : ℕ} {l : List ℕ} (hl : l.Nodup) :
    (insertUniq x l).Nodup := by
  unfold insertUniq
  split_ifs with h
  · exact hl
  · rw [List.nodup_cons]
    refine ⟨?_, hl⟩
    intro hx
    exact h (List.contains_iff_mem.mpr hx)

private lemma mem_insertUniq {x y : ℕ} {l : List ℕ} :
    y ∈ insertUniq x l ↔ y = x ∨ y ∈ l := by
  unfold insertUniq
  split_ifs with h
  · have hx : x ∈ l := List.contains_iff_mem.mp h
    constructor
    · intro hy; exact Or.inr hy
    · rintro (rfl | hy)
      · exact hx
      · exact hy
  · simp

private lemma cfTerms_sq {k s : ℕ} (hk : k = s * s) : (cfTerms k).ncard = 1 := by
  have hsqrt : Real.sqrt (k : ℝ) = ((s : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    exact Real.sqrt_mul_self (Nat.cast_nonneg s)
  have hs : (GenContFract.of (Real.sqrt (k : ℝ))).s = Stream'.Seq.nil := by
    rw [hsqrt]
    exact GenContFract.of_s_of_int ℝ (s : ℤ)
  have hset : cfTerms k = {(GenContFract.of (Real.sqrt (k : ℝ))).h} := by
    unfold cfTerms
    ext x
    simp [hs, Stream'.Seq.get?_nil]
  rw [hset, Set.ncard_singleton]

private lemma stepOK_spec {k s m d : ℕ} (h1 : s * s < k) (h2 : k < (s + 1) * (s + 1))
    (hok : stepOK k s (m, d) = true) :
    GenContFract.IntFractPair.of ((Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ)) =
      ⟨(cfQ s m d : ℤ), (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (cfQ s m d : ℝ)⟩ ∧
    (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (cfQ s m d : ℝ) ≠ 0 ∧
    ((Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (cfQ s m d : ℝ))⁻¹ =
      (Real.sqrt (k : ℝ) + ((cfStep k s (m, d)).1 : ℝ)) / ((cfStep k s (m, d)).2 : ℝ) := by
  simp only [stepOK, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨hd0, hmq⟩, hm'k⟩, hdd'⟩
  set q := cfQ s m d
  set m' := q * d - m
  set d' := (k - m' * m') / d
  have hsk_lo : (s : ℝ) < Real.sqrt (k : ℝ) := by
    have h1r : (s : ℝ) * (s : ℝ) < (k : ℝ) := by exact_mod_cast h1
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hsk_hi : Real.sqrt (k : ℝ) < (s : ℝ) + 1 := by
    have h2r : (k : ℝ) < ((s : ℝ) + 1) * ((s : ℝ) + 1) := by exact_mod_cast h2
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hq_lo_nat : q * d ≤ s + m := Nat.div_mul_le_self (s + m) d
  have hq_hi_nat : s + m + 1 ≤ (q + 1) * d := by
    have hlt : s + m < (q + 1) * d := by
      have := Nat.lt_div_mul_add (a := s + m) hd0
      simpa [q, cfQ, Nat.add_mul] using this
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hq_lo_r : (q : ℝ) * (d : ℝ) ≤ (s : ℝ) + (m : ℝ) := by exact_mod_cast hq_lo_nat
  have hq_hi_r : (s : ℝ) + (m : ℝ) + 1 ≤ ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hq_hi_nat
  have hval_lo : (q : ℝ) < (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) := by
    rw [lt_div_iff₀ hd_pos]
    linarith
  have hval_hi : (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_pos]
    linarith
  have hfloor : ⌊(Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ)⌋ = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hval_lo.le, by exact_mod_cast hval_hi⟩
  have hfr_ne : (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (q : ℝ) ≠ 0 := by
    linarith
  have hm'_r : (m' : ℝ) = (q : ℝ) * (d : ℝ) - (m : ℝ) := by
    have : m' + m = q * d := Nat.sub_add_cancel hmq
    have hcast : (m' : ℝ) + (m : ℝ) = (q : ℝ) * (d : ℝ) := by exact_mod_cast this
    linarith
  have hdd'_r : (d : ℝ) * (d' : ℝ) = (k : ℝ) - (m' : ℝ) * (m' : ℝ) := by
    have : d * d' + m' * m' = k := by
      rw [hdd']
      exact Nat.sub_add_cancel hm'k.le
    have hcast : (d : ℝ) * (d' : ℝ) + (m' : ℝ) * (m' : ℝ) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hm'k_r : (m' : ℝ) * (m' : ℝ) < (k : ℝ) := by exact_mod_cast hm'k
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by
    nlinarith
  have hdiff_ne : Real.sqrt (k : ℝ) - (m' : ℝ) ≠ 0 := by
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    intro h0
    have heq : Real.sqrt (k : ℝ) = (m' : ℝ) := sub_eq_zero.mp h0
    nlinarith
  refine ⟨?_, hfr_ne, ?_⟩
  · simp [GenContFract.IntFractPair.of, Int.fract, hfloor]
  · change ((Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (q : ℝ))⁻¹ =
      (Real.sqrt (k : ℝ) + (m' : ℝ)) / (d' : ℝ)
    have h1eq : (Real.sqrt (k : ℝ) + (m : ℝ)) / (d : ℝ) - (q : ℝ) =
        (Real.sqrt (k : ℝ) - (m' : ℝ)) / (d : ℝ) := by
      field_simp [hd_pos.ne']
      linarith
    rw [h1eq, inv_div]
    rw [div_eq_div_iff hdiff_ne hd'_pos.ne']
    have hsq : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    nlinarith

private lemma cfState_add_period {k s P : ℕ} (hper : cfState k s (P + 1) = cfState k s 1) :
    ∀ t, cfState k s (1 + t + P) = cfState k s (1 + t)
  | 0 => by simpa [Nat.add_comm] using hper
  | t + 1 => by
    have ih := cfState_add_period hper t
    have h1 : 1 + (t + 1) + P = (1 + t + P) + 1 := by omega
    have h2 : 1 + (t + 1) = (1 + t) + 1 := by omega
    rw [h1, h2, cfState, cfState, ih]

private lemma cfState_mul_period {k s P : ℕ} (hper : cfState k s (P + 1) = cfState k s 1) :
    ∀ q r, cfState k s (1 + (q * P + r)) = cfState k s (1 + r)
  | 0, r => by simp
  | q + 1, r => by
    have ih := cfState_mul_period hper q r
    have h1 : 1 + ((q + 1) * P + r) = 1 + (q * P + r) + P := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h1, cfState_add_period hper, ih]

private lemma cfState_mod_period {k s P : ℕ}
    (hper : cfState k s (P + 1) = cfState k s 1) (i : ℕ) :
    cfState k s (i + 1) = cfState k s (1 + i % P) := by
  have hdiv : i = i / P * P + i % P := by
    have := Nat.div_add_mod i P
    rw [Nat.mul_comm] at this
    omega
  calc cfState k s (i + 1)
      = cfState k s (1 + (i / P * P + i % P)) := by congr 1; omega
    _ = cfState k s (1 + i % P) := cfState_mul_period hper (i / P) (i % P)

private lemma cfLoop_spec {k s : ℕ} :
    ∀ fuel t acc c,
      cfLoop k s (cfState k s 1) fuel (cfState k s t) acc = some c →
      1 ≤ t →
      acc.Nodup →
      (∀ x, x ∈ acc ↔ ∃ j < t, cfQ s (cfState k s j).1 (cfState k s j).2 = x) →
      (∀ j < t, stepOK k s (cfState k s j) = true) →
      ∃ (P : ℕ) (L : List ℕ), 1 ≤ P ∧
        cfState k s (P + 1) = cfState k s 1 ∧
        (∀ j ≤ P, stepOK k s (cfState k s j) = true) ∧
        L.Nodup ∧ L.length = c ∧
        (∀ x, x ∈ L ↔ ∃ j ≤ P, cfQ s (cfState k s j).1 (cfState k s j).2 = x)
  | 0, _, _, _, h, _, _, _, _ => by simp [cfLoop] at h
  | fuel + 1, t, acc, c, h, ht, hnodup, hmem, hok => by
    unfold cfLoop at h
    dsimp only at h
    split_ifs at h with hcur hnxt
    · have hok' : ∀ j ≤ t, stepOK k s (cfState k s j) = true := by
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · exact hok j hlt
        · exact hcur
      have hmem' : ∀ x, x ∈ insertUniq (cfQ s (cfState k s t).1 (cfState k s t).2) acc ↔
          ∃ j ≤ t, cfQ s (cfState k s j).1 (cfState k s j).2 = x := by
        intro x
        rw [mem_insertUniq, hmem]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨t, le_rfl, rfl⟩
          · exact ⟨j, hj.le, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | rfl
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl rfl
      have hper : cfState k s (t + 1) = cfState k s 1 := by
        simpa [cfState] using (beq_iff_eq.mp hnxt)
      have hc : (insertUniq (cfQ s (cfState k s t).1 (cfState k s t).2) acc).length = c :=
        Option.some.inj h
      exact ⟨t, insertUniq (cfQ s (cfState k s t).1 (cfState k s t).2) acc, ht, hper, hok',
        insertUniq_nodup hnodup, hc, hmem'⟩
    · have hok' : ∀ j < t + 1, stepOK k s (cfState k s j) = true := by
        intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hok j hlt
        · exact hcur
      have hmem' : ∀ x, x ∈ insertUniq (cfQ s (cfState k s t).1 (cfState k s t).2) acc ↔
          ∃ j < t + 1, cfQ s (cfState k s j).1 (cfState k s j).2 = x := by
        intro x
        rw [mem_insertUniq, hmem]
        constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨t, Nat.lt_succ_self t, rfl⟩
          · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact Or.inr ⟨j, hlt, rfl⟩
          · exact Or.inl rfl
      have hrec : cfLoop k s (cfState k s 1) fuel (cfState k s (t + 1))
          (insertUniq (cfQ s (cfState k s t).1 (cfState k s t).2) acc) = some c := by
        simpa [cfState] using h
      exact cfLoop_spec fuel (t + 1) _ c hrec (by omega) (insertUniq_nodup hnodup) hmem' hok'

private lemma stream_eq_cfState {k s : ℕ} (h1 : s * s < k) (h2 : k < (s + 1) * (s + 1))
    (hall : ∀ i, stepOK k s (cfState k s i) = true) :
    ∀ i, GenContFract.IntFractPair.stream (Real.sqrt (k : ℝ)) i =
      some ⟨(cfQ s (cfState k s i).1 (cfState k s i).2 : ℤ),
        (Real.sqrt (k : ℝ) + ((cfState k s i).1 : ℝ)) / ((cfState k s i).2 : ℝ) -
          (cfQ s (cfState k s i).1 (cfState k s i).2 : ℝ)⟩
  | 0 => by
    rw [GenContFract.IntFractPair.stream_zero]
    have hsp := (stepOK_spec h1 h2 (hall 0)).1
    simp only [cfState, Nat.cast_zero, add_zero, Nat.cast_one, div_one] at hsp ⊢
    exact congrArg some hsp
  | i + 1 => by
    have ih := stream_eq_cfState h1 h2 hall i
    have hsp_i := stepOK_spec h1 h2 (hall i)
    have hsp_succ := stepOK_spec h1 h2 (hall (i + 1))
    rw [GenContFract.IntFractPair.stream_succ_of_some ih hsp_i.2.1]
    have hinv : ((Real.sqrt (k : ℝ) + ((cfState k s i).1 : ℝ)) / ((cfState k s i).2 : ℝ) -
        (cfQ s (cfState k s i).1 (cfState k s i).2 : ℝ))⁻¹ =
        (Real.sqrt (k : ℝ) + ((cfState k s (i + 1)).1 : ℝ)) / ((cfState k s (i + 1)).2 : ℝ) := by
      simpa [cfState] using hsp_i.2.2
    rw [hinv]
    exact congrArg some hsp_succ.1

private lemma cfCardOpt_sound {k s c : ℕ} (h1 : s * s ≤ k) (h2 : k < (s + 1) * (s + 1))
    (hopt : cfCardOpt k s = some c) : (cfTerms k).ncard = c := by
  unfold cfCardOpt at hopt
  split_ifs at hopt with hsq
  · have hksq : k = s * s := beq_iff_eq.mp hsq
    have hc : 1 = c := Option.some.inj hopt
    rw [cfTerms_sq hksq, hc]
  · have hlt : s * s < k := lt_of_le_of_ne h1 (Ne.symm (by simpa using hsq))
    have hok0 : stepOK k s (cfState k s 0) = true := by
      simp only [cfState, stepOK, cfQ, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq]
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · simpa using hlt
      · simp
    have hloop : cfLoop k s (cfState k s 1) 65 (cfState k s 1) [s] = some c := by
      simpa [cfState] using hopt
    have hmem0 : ∀ x, x ∈ ([s] : List ℕ) ↔ ∃ j < 1, cfQ s (cfState k s j).1 (cfState k s j).2 = x := by
      intro x
      simp only [List.mem_singleton, Nat.lt_one_iff, exists_eq_left, cfState, cfQ, Nat.add_zero,
        Nat.div_one]
      exact eq_comm
    have hok_lt1 : ∀ j < 1, stepOK k s (cfState k s j) = true := by
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      exact hok0
    obtain ⟨P, L, hP1, hper, hokP, hnodup, hlen, hmemL⟩ :=
      cfLoop_spec 65 1 [s] c hloop le_rfl (by simp) hmem0 hok_lt1
    have hall : ∀ i, stepOK k s (cfState k s i) = true := by
      intro i
      cases i with
      | zero => exact hokP 0 (Nat.zero_le P)
      | succ j =>
        rw [cfState_mod_period hper j]
        have hmod : j % P < P := Nat.mod_lt j (by omega)
        exact hokP (1 + j % P) (by omega)
    have hstream := stream_eq_cfState hlt h2 hall
    have hhead : (GenContFract.of (Real.sqrt (k : ℝ))).h =
        ((cfQ s (cfState k s 0).1 (cfState k s 0).2 : ℕ) : ℝ) := by
      have h0 := hstream 0
      rw [GenContFract.IntFractPair.stream_zero] at h0
      have hb : (GenContFract.IntFractPair.of (Real.sqrt (k : ℝ))).b =
          (cfQ s (cfState k s 0).1 (cfState k s 0).2 : ℤ) := by
        simpa using congrArg GenContFract.IntFractPair.b (Option.some.inj h0)
      rw [GenContFract.of_h_eq_intFractPair_seq1_fst_b,
        GenContFract.IntFractPair.seq1_fst_eq_of, hb]
      norm_cast
    have hseq : ∀ i, (GenContFract.of (Real.sqrt (k : ℝ))).s.get? i =
        some ⟨1, ((cfQ s (cfState k s (i + 1)).1 (cfState k s (i + 1)).2 : ℕ) : ℝ)⟩ := by
      intro i
      have hi := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (hstream (i + 1))
      simpa using hi
    have hset : cfTerms k = (fun x : ℕ => (x : ℝ)) '' (L.toFinset : Set ℕ) := by
      unfold cfTerms
      ext y
      simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
        List.mem_toFinset, hhead, hseq, Option.some.injEq, exists_eq_left']
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · refine ⟨cfQ s (cfState k s 0).1 (cfState k s 0).2, ?_, rfl⟩
          exact (hmemL _).mpr ⟨0, Nat.zero_le P, rfl⟩
        · refine ⟨cfQ s (cfState k s (i + 1)).1 (cfState k s (i + 1)).2, ?_, rfl⟩
          rw [cfState_mod_period hper i]
          have hmod : i % P < P := Nat.mod_lt i (by omega)
          exact (hmemL _).mpr ⟨1 + i % P, by omega, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨j, hjP, rfl⟩ := (hmemL x).mp hx
        cases j with
        | zero => exact Or.inl rfl
        | succ m => exact Or.inr ⟨m, rfl⟩
    rw [hset, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup hnodup, hlen]

private lemma checkRange_sound :
    ∀ count k0 s0, checkRange count k0 s0 = true →
      ∀ k, k0 ≤ k → k < k0 + count →
        ∃ s c, s * s ≤ k ∧ k < (s + 1) * (s + 1) ∧ cfCardOpt k s = some c ∧
          (2 ≤ c → c ≤ 13 → targetVal c ≤ k)
  | 0, _, _, _, _, hk1, hk2 => by omega
  | count + 1, k0, s0, h, k, hk1, hk2 => by
    unfold checkRange at h
    dsimp only at h
    set s' := if Nat.ble ((s0 + 1) * (s0 + 1)) k0 then s0 + 1 else s0
    split_ifs at h with hsq
    · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hsq
      cases hopt : cfCardOpt k0 s' with
      | none => simp [hopt] at h
      | some c =>
        simp only [hopt, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
        rcases h with ⟨hok, hrest⟩
        rcases eq_or_lt_of_le hk1 with rfl | hlt
        · refine ⟨s', c, hsq.1, hsq.2, hopt, ?_⟩
          intro hc2 hc13
          rcases hok with (hlt2 | hgt13) | hle
          · omega
          · omega
          · exact hle
        · exact checkRange_sound count (k0 + 1) s' hrest k (by omega) (by omega)

private lemma check_01 : checkRange 100 1 1 = true := by decide +kernel
private lemma check_02 : checkRange 100 101 10 = true := by decide +kernel
private lemma check_03 : checkRange 100 201 14 = true := by decide +kernel
private lemma check_04 : checkRange 100 301 17 = true := by decide +kernel
private lemma check_05 : checkRange 100 401 20 = true := by decide +kernel
private lemma check_06 : checkRange 100 501 22 = true := by decide +kernel
private lemma check_07 : checkRange 100 601 24 = true := by decide +kernel
private lemma check_08 : checkRange 100 701 26 = true := by decide +kernel
private lemma check_09 : checkRange 100 801 28 = true := by decide +kernel
private lemma check_10 : checkRange 19 901 30 = true := by decide +kernel

private lemma lower_bound {k n : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 919)
    (hn2 : 2 ≤ n) (hn13 : n ≤ 13) (hcard : (cfTerms k).ncard = n) :
    targetVal n ≤ k := by
  have hex : ∃ s c, s * s ≤ k ∧ k < (s + 1) * (s + 1) ∧ cfCardOpt k s = some c ∧
      (2 ≤ c → c ≤ 13 → targetVal c ≤ k) := by
    by_cases h1 : k < 101
    · exact checkRange_sound 100 1 1 check_01 k (by omega) (by omega)
    · by_cases h2 : k < 201
      · exact checkRange_sound 100 101 10 check_02 k (by omega) (by omega)
      · by_cases h3 : k < 301
        · exact checkRange_sound 100 201 14 check_03 k (by omega) (by omega)
        · by_cases h4 : k < 401
          · exact checkRange_sound 100 301 17 check_04 k (by omega) (by omega)
          · by_cases h5 : k < 501
            · exact checkRange_sound 100 401 20 check_05 k (by omega) (by omega)
            · by_cases h6 : k < 601
              · exact checkRange_sound 100 501 22 check_06 k (by omega) (by omega)
              · by_cases h7 : k < 701
                · exact checkRange_sound 100 601 24 check_07 k (by omega) (by omega)
                · by_cases h8 : k < 801
                  · exact checkRange_sound 100 701 26 check_08 k (by omega) (by omega)
                  · by_cases h9 : k < 901
                    · exact checkRange_sound 100 801 28 check_09 k (by omega) (by omega)
                    · exact checkRange_sound 19 901 30 check_10 k (by omega) (by omega)
  rcases hex with ⟨s, c, hs1, hs2, hopt, hle⟩
  have hceq : c = n := by
    have := cfCardOpt_sound hs1 hs2 hopt
    omega
  subst hceq
  exact hle hn2 hn13

private lemma nat_sInf_eq {S : Set ℕ} {v : ℕ} (hv : v ∈ S) (hmin : ∀ k < v, k ∉ S) :
    sInf S = v := by
  apply le_antisymm (Nat.sInf_le hv)
  by_contra h
  exact hmin _ (Nat.lt_of_not_ge h) (Nat.sInf_mem ⟨v, hv⟩)

private lemma a_eq_of_cert (n v s : ℕ) (hn2 : 2 ≤ n) (hn13 : n ≤ 13)
    (hv0 : 0 < v) (hv919 : v ≤ 919) (ht : targetVal n = v)
    (hs1 : s * s ≤ v) (hs2 : v < (s + 1) * (s + 1)) (hopt : cfCardOpt v s = some n) :
    a n = v := by
  unfold a
  apply nat_sInf_eq
  · exact ⟨hv0, cfCardOpt_sound hs1 hs2 hopt⟩
  · intro k hkv ⟨hk0, hcard⟩
    have hle := lower_bound hk0 (by omega) hn2 hn13 hcard
    omega

end A187142H1

theorem OMA.solution : OMA.R_oeis_a187142_R1.H1 := by
  intro n hn2 hn13
  interval_cases n
  · have ha : OMA.S_oeis_a187142.a 2 = 2 :=
      A187142H1.a_eq_of_cert 2 2 1 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨2, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 3 = 7 :=
      A187142H1.a_eq_of_cert 3 7 2 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨7, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 4 = 14 :=
      A187142H1.a_eq_of_cert 4 14 3 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨7, by norm_num, Or.inr (Or.inl ha)⟩
  · have ha : OMA.S_oeis_a187142.a 5 = 19 :=
      A187142H1.a_eq_of_cert 5 19 4 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨19, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 6 = 61 :=
      A187142H1.a_eq_of_cert 6 61 7 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨61, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 7 = 94 :=
      A187142H1.a_eq_of_cert 7 94 9 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨47, by norm_num, Or.inr (Or.inl ha)⟩
  · have ha : OMA.S_oeis_a187142.a 8 = 151 :=
      A187142H1.a_eq_of_cert 8 151 12 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨151, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 9 = 211 :=
      A187142H1.a_eq_of_cert 9 211 14 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨211, by norm_num, Or.inl ha⟩
  · have ha : OMA.S_oeis_a187142.a 10 = 436 :=
      A187142H1.a_eq_of_cert 10 436 20 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨109, by norm_num, Or.inr (Or.inr ha)⟩
  · have ha : OMA.S_oeis_a187142.a 11 = 604 :=
      A187142H1.a_eq_of_cert 11 604 24 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨151, by norm_num, Or.inr (Or.inr ha)⟩
  · have ha : OMA.S_oeis_a187142.a 12 = 844 :=
      A187142H1.a_eq_of_cert 12 844 29 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨211, by norm_num, Or.inr (Or.inr ha)⟩
  · have ha : OMA.S_oeis_a187142.a 13 = 919 :=
      A187142H1.a_eq_of_cert 13 919 30 (by decide) (by decide) (by decide) (by decide) rfl
        (by decide) (by decide) (by decide +kernel)
    exact ⟨919, by norm_num, Or.inl ha⟩
