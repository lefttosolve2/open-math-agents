import OMAStatements.S_mo_402670
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-402670`: Enumeration of binary `(s, s + 1)`-core partitions

For `s ≥ 1` and a binary partition `P` (a multiset of powers of `2`), `hookBase P p c` depends
only on the parts of `P` strictly smaller than `p`. Given a multiset `P` whose parts are all
`< 2 ^ i`, the admissible multiplicities `m` of `2 ^ i` that avoid hook lengths `s` and `s + 1`
in the block of rows of length `2 ^ i` are precisely `0 ≤ m ≤ room s (2 ^ i) P`.

By induction on `k`, the set `ExtSet s k i P` of valid extensions using powers `2 ^ j` with
`i ≤ j < i + k` is finite and has cardinality `countFrom s k i P`. Moreover, no binary
`(s, s + 1)`-core partition can contain a part `p = 2 ^ j ≥ 2 * s`, since all smaller binary
parts are at most `p / 2`, forcing `hookBase P p (p + 1 - s) = s`. Hence taking
`k = Nat.log 2 (2 * s - 1) + 1`, `i = 0`, `P = 0` yields
`{P | IsBinaryCore s P}.ncard = total s`. Finally, we verify `total 13 = 1233` by reducing
`countFrom 13 5 0 0` to closed-form room functions on the four multiplicities `(m₀, m₁, m₂, m₃)`.
-/

open OMA.S_mo_402670

private lemma le_foldr_min_iff (L : List ℕ) (a m : ℕ) :
    m ≤ L.foldr min a ↔ m ≤ a ∧ ∀ x ∈ L, m ≤ x := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

private lemma hookBase_add_ge {R P : Multiset ℕ} {p c : ℕ} (hR : ∀ q ∈ R, p ≤ q) :
    hookBase (R + P) p c = hookBase P p c := by
  dsimp only [hookBase]
  rw [Multiset.filter_add, Multiset.card_add]
  have hzero : R.filter (fun q => c ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    exact Nat.not_lt_of_ge (hR q hq.1) hq.2.2
  rw [hzero, Multiset.card_zero, zero_add]

private lemma hookBase_self (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  dsimp only [hookBase]
  have hzero : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro q hq
    rw [Multiset.mem_filter] at hq
    exact Nat.not_lt_of_ge hq.2.1 hq.2.2
  rw [hzero, Multiset.card_zero, Nat.sub_self, zero_add, add_zero]

private lemma le_room_iff {s p m : ℕ} (hs : 1 ≤ s) (hp : 1 ≤ p) (P : Multiset ℕ) :
    m ≤ room s p P ↔
      ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m →
        hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1 := by
  dsimp only [room]
  rw [le_foldr_min_iff]
  constructor
  · rintro ⟨hms, hall⟩ c hc1 hcp r hr
    have hmem : (let b := hookBase P p ((c - 1) + 1); if b ≤ s + 1 then s - b else s) ∈
        (List.range p).map (fun j =>
          let b := hookBase P p (j + 1); if b ≤ s + 1 then s - b else s) :=
      List.mem_map.mpr ⟨c - 1, List.mem_range.mpr (by omega), rfl⟩
    have hmle := hall _ hmem
    have hc_eq : c - 1 + 1 = c := by omega
    rw [hc_eq] at hmle
    dsimp only at hmle
    by_cases hb : hookBase P p c ≤ s + 1
    · rw [if_pos hb] at hmle
      omega
    · omega
  · intro hcore
    have hms : m ≤ s := by
      by_contra hlt
      have hgt : s < m := Nat.lt_of_not_ge hlt
      have h1 := (hcore p hp le_rfl (s - 1) (by omega)).1
      rw [hookBase_self] at h1
      omega
    refine ⟨hms, ?_⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hjp : j < p := List.mem_range.mp hj
    by_cases hb : hookBase P p (j + 1) ≤ s + 1
    · rw [if_pos hb]
      by_contra hlt
      have hgt : s - hookBase P p (j + 1) < m := Nat.lt_of_not_ge hlt
      by_cases hbs : hookBase P p (j + 1) ≤ s
      · have h1 := (hcore (j + 1) (by omega) (by omega) (s - hookBase P p (j + 1)) hgt).1
        omega
      · have h2 := (hcore (j + 1) (by omega) (by omega) 0 (by omega)).2
        omega
    · rw [if_neg hb]
      exact hms

private def ExtSet (s k i : ℕ) (P : Multiset ℕ) : Set (Multiset ℕ) :=
  {Q | (∀ q ∈ Q, ∃ j, i ≤ j ∧ j < i + k ∧ q = 2 ^ j) ∧
    ∀ q ∈ Q, ∀ c, 1 ≤ c → c ≤ q → ∀ r, r < (Q + P).count q →
      hookBase (Q + P) q c + r ≠ s ∧ hookBase (Q + P) q c + r ≠ s + 1}

private lemma ncard_biUnion_range {α : Type*} (f : ℕ → Set α) (n : ℕ)
    (hfin : ∀ m < n, (f m).Finite)
    (hdisj : ∀ m₁ < n, ∀ m₂ < n, m₁ ≠ m₂ → Disjoint (f m₁) (f m₂)) :
    (⋃ m ∈ Finset.range n, f m).Finite ∧
      (⋃ m ∈ Finset.range n, f m).ncard = ((List.range n).map (fun m => (f m).ncard)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (⋃ m ∈ Finset.range (n + 1), f m) =
        (⋃ m ∈ Finset.range n, f m) ∪ f n := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_union]
      constructor
      · rintro ⟨m, hm, hxm⟩
        by_cases hmn : m < n
        · exact Or.inl ⟨m, hmn, hxm⟩
        · have heq : m = n := by omega
          subst heq
          exact Or.inr hxm
      · rintro (⟨m, hm, hxm⟩ | hxn)
        · exact ⟨m, by omega, hxm⟩
        · exact ⟨n, Nat.lt_succ_self n, hxn⟩
    have hih := ih (fun m hm => hfin m (by omega))
      (fun m₁ hm₁ m₂ hm₂ hne => hdisj m₁ (by omega) m₂ (by omega) hne)
    have hfn : (f n).Finite := hfin n (Nat.lt_succ_self n)
    have hd : Disjoint (⋃ m ∈ Finset.range n, f m) (f n) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      simp only [Set.mem_iUnion, Finset.mem_range] at hx1
      rcases hx1 with ⟨m, hm, hxm⟩
      exact Set.disjoint_left.mp (hdisj m (by omega) n (Nat.lt_succ_self n) (by omega)) hxm hx2
    rw [hsplit]
    refine ⟨hih.1.union hfn, ?_⟩
    rw [Set.ncard_union_eq hd hih.1 hfn, hih.2, List.range_succ, List.map_append, List.sum_append]
    simp

private lemma ext_finite_and_ncard {s : ℕ} (hs : 1 ≤ s) :
    ∀ (k i : ℕ) (P : Multiset ℕ), (∀ q ∈ P, q < 2 ^ i) →
      (ExtSet s k i P).Finite ∧ (ExtSet s k i P).ncard = countFrom s k i P := by
  intro k
  induction k with
  | zero =>
    intro i P _
    have hset : ExtSet s 0 i P = {0} := by
      ext Q
      simp only [ExtSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hpow, _⟩
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro q hq
        rcases hpow q hq with ⟨j, hj1, hj2, _⟩
        omega
      · rintro rfl
        exact ⟨fun q hq => absurd hq (Multiset.notMem_zero q),
          fun q hq => absurd hq (Multiset.notMem_zero q)⟩
    rw [hset]
    exact ⟨Set.finite_singleton 0, by simp [countFrom]⟩
  | succ k ih =>
    intro i P hP
    let R : ℕ := room s (2 ^ i) P
    let f : ℕ → Set (Multiset ℕ) := fun m =>
      (fun Q' => Q' + Multiset.replicate m (2 ^ i)) ''
        ExtSet s k (i + 1) (Multiset.replicate m (2 ^ i) + P)
    have hPm : ∀ m : ℕ, ∀ q ∈ Multiset.replicate m (2 ^ i) + P, q < 2 ^ (i + 1) := by
      intro m q hq
      rw [Multiset.mem_add] at hq
      rcases hq with hq | hq
      · rw [(Multiset.mem_replicate.mp hq).2]
        exact pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) (Nat.lt_succ_self i)
      · exact (hP q hq).trans (pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) (Nat.lt_succ_self i))
    have hcount_eq : ∀ (m : ℕ) (Q' : Multiset ℕ),
        Q' ∈ ExtSet s k (i + 1) (Multiset.replicate m (2 ^ i) + P) →
        (Q' + Multiset.replicate m (2 ^ i)).count (2 ^ i) = m := by
      intro m Q' hQ'
      have hnot : 2 ^ i ∉ Q' := by
        intro hmem
        rcases hQ'.1 (2 ^ i) hmem with ⟨j, hj1, _, hpow⟩
        have hlt : 2 ^ i < 2 ^ j := pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) (by omega)
        omega
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnot, Multiset.count_replicate_self,
        zero_add]
    have hunion : ExtSet s (k + 1) i P = ⋃ m ∈ Finset.range (R + 1), f m := by
      ext Q
      simp only [Set.mem_iUnion, Finset.mem_range, f, Set.mem_image]
      constructor
      · intro hQ
        let m := Q.count (2 ^ i)
        let Q' := Q.filter (fun q => q ≠ 2 ^ i)
        have hdecomp : Q' + Multiset.replicate m (2 ^ i) = Q := by
          ext q
          rw [Multiset.count_add, Multiset.count_replicate]
          by_cases hq : q = 2 ^ i
          · subst hq
            rw [Multiset.count_filter_of_neg (fun h => h rfl), if_pos rfl, zero_add]
          · rw [Multiset.count_filter, if_pos hq, if_neg (Ne.symm hq), add_zero]
        have hm_le : m ≤ R := by
          have hp1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
          rw [le_room_iff hs hp1 P]
          intro c hc1 hcp r hr
          have hmemQ : 2 ^ i ∈ Q := Multiset.count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le r) hr)
          have hPnot : 2 ^ i ∉ P := fun h => Nat.lt_irrefl _ (hP (2 ^ i) h)
          have hcnt : (Q + P).count (2 ^ i) = m := by
            rw [Multiset.count_add, Multiset.count_eq_zero.mpr hPnot, add_zero]
          have hQge : ∀ q ∈ Q, 2 ^ i ≤ q := by
            intro q hq
            rcases hQ.1 q hq with ⟨j, hj1, _, rfl⟩
            exact Nat.pow_le_pow_right (by norm_num) hj1
          have hhb : hookBase (Q + P) (2 ^ i) c = hookBase P (2 ^ i) c := hookBase_add_ge hQge
          rw [← hhb]
          exact hQ.2 (2 ^ i) hmemQ c hc1 hcp r (hcnt.symm ▸ hr)
        refine ⟨m, Nat.lt_succ_of_le hm_le, Q', ?_, hdecomp⟩
        have hQP_eq : Q' + (Multiset.replicate m (2 ^ i) + P) = Q + P := by
          rw [← add_assoc, hdecomp]
        refine ⟨?_, ?_⟩
        · intro q hq
          rw [Multiset.mem_filter] at hq
          rcases hQ.1 q hq.1 with ⟨j, hj1, hj2, hpow⟩
          have hjne : j ≠ i := fun h => hq.2 (hpow.trans (congrArg (2 ^ ·) h))
          exact ⟨j, by omega, by omega, hpow⟩
        · intro q hq c hc1 hcq r hr
          rw [hQP_eq] at hr ⊢
          exact hQ.2 q (Multiset.mem_filter.mp hq).1 c hc1 hcq r hr
      · rintro ⟨m, hm, Q', hQ', rfl⟩
        have hmR : m ≤ R := Nat.lt_succ_iff.mp hm
        have hQ'ge : ∀ q ∈ Q', 2 ^ i ≤ q := by
          intro q hq
          rcases hQ'.1 q hq with ⟨j, hj1, _, rfl⟩
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hQP_eq : Q' + Multiset.replicate m (2 ^ i) + P =
            Q' + (Multiset.replicate m (2 ^ i) + P) := add_assoc _ _ _
        refine ⟨?_, ?_⟩
        · intro q hq
          rw [Multiset.mem_add] at hq
          rcases hq with hq | hq
          · rcases hQ'.1 q hq with ⟨j, hj1, hj2, rfl⟩
            exact ⟨j, by omega, by omega, rfl⟩
          · exact ⟨i, le_rfl, by omega, (Multiset.mem_replicate.mp hq).2⟩
        · intro q hq c hc1 hcq r hr
          rw [Multiset.mem_add] at hq
          rcases hq with hq | hq
          · rw [hQP_eq] at hr ⊢
            exact hQ'.2 q hq c hc1 hcq r hr
          · have hqi : q = 2 ^ i := (Multiset.mem_replicate.mp hq).2
            subst hqi
            have hPnot : 2 ^ i ∉ P := fun h => Nat.lt_irrefl _ (hP (2 ^ i) h)
            have hcnt : (Q' + Multiset.replicate m (2 ^ i) + P).count (2 ^ i) = m := by
              rw [Multiset.count_add, hcount_eq m Q' hQ', Multiset.count_eq_zero.mpr hPnot,
                add_zero]
            have hge : ∀ x ∈ Q' + Multiset.replicate m (2 ^ i), 2 ^ i ≤ x := by
              intro x hx
              rw [Multiset.mem_add] at hx
              rcases hx with hx | hx
              · exact hQ'ge x hx
              · exact le_of_eq (Multiset.mem_replicate.mp hx).2.symm
            rw [hookBase_add_ge hge]
            have hp1 : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by norm_num)
            exact (le_room_iff hs hp1 P).mp hmR c hc1 hcq r (hcnt ▸ hr)
    have hfin_f : ∀ m < R + 1, (f m).Finite := fun m _ =>
      (ih (i + 1) _ (hPm m)).1.image _
    have hdisj_f : ∀ m₁ < R + 1, ∀ m₂ < R + 1, m₁ ≠ m₂ → Disjoint (f m₁) (f m₂) := by
      intro m₁ _ m₂ _ hne
      rw [Set.disjoint_left]
      rintro Q ⟨Q₁, hQ₁, rfl⟩ ⟨Q₂, hQ₂, heq⟩
      have h1 := hcount_eq m₁ Q₁ hQ₁
      have h2 := hcount_eq m₂ Q₂ hQ₂
      dsimp only at heq
      rw [heq] at h2
      exact hne (h1.symm.trans h2)
    have hnc := ncard_biUnion_range f (R + 1) hfin_f hdisj_f
    rw [hunion]
    refine ⟨hnc.1, ?_⟩
    rw [hnc.2]
    dsimp only [countFrom]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    have hinj : Function.Injective (fun Q' : Multiset ℕ => Q' + Multiset.replicate m (2 ^ i)) :=
      fun _ _ h => add_right_cancel h
    rw [Set.ncard_image_of_injective _ hinj, (ih (i + 1) _ (hPm m)).2]

private lemma binaryCore_eq_ext {s : ℕ} (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P} = ExtSet s (Nat.log 2 (2 * s - 1) + 1) 0 0 := by
  ext P
  simp only [Set.mem_ofPred_eq, IsBinaryCore, IsCore, ExtSet, add_zero, zero_add]
  constructor
  · rintro ⟨hpow, hcore⟩
    refine ⟨?_, hcore⟩
    intro p hp
    rcases hpow p hp with ⟨j, rfl⟩
    refine ⟨j, Nat.zero_le j, ?_, rfl⟩
    by_contra hge
    have hle : Nat.log 2 (2 * s - 1) + 1 ≤ j := Nat.le_of_not_lt hge
    have hlt : 2 * s - 1 < 2 ^ (Nat.log 2 (2 * s - 1) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * s - 1)
    have h2s : 2 * s ≤ 2 ^ j := by
      have hpow_le : 2 ^ (Nat.log 2 (2 * s - 1) + 1) ≤ 2 ^ j :=
        Nat.pow_le_pow_right (by norm_num) hle
      omega
    have hjpos : 1 ≤ j := by omega
    have hhalf : 2 ^ j = 2 * 2 ^ (j - 1) := by
      have : j = (j - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, mul_comm]
    let c := 2 ^ j + 1 - s
    have hc1 : 1 ≤ c := by omega
    have hcp : c ≤ 2 ^ j := by omega
    have hfilt : P.filter (fun q => c ≤ q ∧ q < 2 ^ j) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro q hq
      rw [Multiset.mem_filter] at hq
      rcases hpow q hq.1 with ⟨i, rfl⟩
      have hij : i < j := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp hq.2.2
      have hqle : 2 ^ i ≤ 2 ^ (j - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hhb : hookBase P (2 ^ j) c = s := by
      dsimp only [hookBase]
      rw [hfilt, Multiset.card_zero, add_zero]
      omega
    have hbad := (hcore (2 ^ j) hp c hc1 hcp 0 (Multiset.count_pos.mpr hp)).1
    omega
  · rintro ⟨hpow, hcore⟩
    exact ⟨fun p hp => let ⟨j, _, _, hj⟩ := hpow p hp; ⟨j, hj⟩, hcore⟩

private def countsToMultiset : List (ℕ × ℕ) → Multiset ℕ
  | [] => 0
  | (q, m) :: rest => Multiset.replicate m q + countsToMultiset rest

private def fastFilterCard (p c : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, m) :: rest => (if c ≤ q ∧ q < p then m else 0) + fastFilterCard p c rest

private def fastHookBase (cs : List (ℕ × ℕ)) (p c : ℕ) : ℕ :=
  p - c + 1 + fastFilterCard p c cs

private def fastRoom (s p : ℕ) (cs : List (ℕ × ℕ)) : ℕ :=
  ((List.range p).map (fun j =>
    let b := fastHookBase cs p (j + 1)
    if b ≤ s + 1 then s - b else s)).foldr min s

private lemma filter_replicate_card (q m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Multiset.replicate m q).filter P).card = if P q then m else 0 := by
  by_cases h : P q
  · rw [if_pos h]
    have hself : (Multiset.replicate m q).filter P = Multiset.replicate m q :=
      Multiset.filter_eq_self.mpr fun x hx => by
        rw [(Multiset.mem_replicate.mp hx).2]
        exact h
    rw [hself, Multiset.card_replicate]
  · rw [if_neg h]
    have hzero : (Multiset.replicate m q).filter P = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      rw [Multiset.mem_filter] at hx
      rw [(Multiset.mem_replicate.mp hx.1).2] at hx
      exact h hx.2
    rw [hzero, Multiset.card_zero]

private lemma fastFilterCard_eq (p c : ℕ) (cs : List (ℕ × ℕ)) :
    ((countsToMultiset cs).filter (fun q => c ≤ q ∧ q < p)).card = fastFilterCard p c cs := by
  induction cs with
  | nil => simp [countsToMultiset, fastFilterCard]
  | cons hd tl ih =>
    rcases hd with ⟨q, m⟩
    simp only [countsToMultiset, fastFilterCard, Multiset.filter_add, Multiset.card_add, ih,
      filter_replicate_card]

private lemma fastRoom_eq (s p : ℕ) (cs : List (ℕ × ℕ)) :
    room s p (countsToMultiset cs) = fastRoom s p cs := by
  dsimp only [room, fastRoom, hookBase, fastHookBase]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  rw [fastFilterCard_eq]

private lemma sum_map_const_one (n : ℕ) : ((List.range n).map (fun _ => (1 : ℕ))).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp

private lemma countFrom_one (s i : ℕ) (P : Multiset ℕ) :
    countFrom s 1 i P = room s (2 ^ i) P + 1 := by
  dsimp only [countFrom]
  exact sum_map_const_one (room s (2 ^ i) P + 1)

private def val13 (b : ℕ) : ℕ := if b ≤ 14 then 13 - b else 13

private def r2 (m0 : ℕ) : ℕ := min (val13 (2 + m0)) 12

private def r4 (m0 m1 : ℕ) : ℕ := min (val13 (4 + m0 + m1)) (min (val13 (3 + m1)) 11)

private def r8 (m0 m1 m2 : ℕ) : ℕ :=
  min (val13 (8 + m0 + m1 + m2))
    (min (val13 (7 + m1 + m2)) (min (val13 (6 + m2)) (min (val13 (5 + m2)) 9)))

private def r16 (m2 m3 : ℕ) : ℕ :=
  min (val13 (14 + m2 + m3))
    (min (val13 (13 + m2 + m3))
      (min (val13 (12 + m3)) (min (val13 (11 + m3)) (min (val13 (10 + m3))
        (min (val13 (9 + m3)) 5)))))

private lemma val13_eq_13 {b : ℕ} (hb : 15 ≤ b) : val13 b = 13 := by
  dsimp only [val13]
  rw [if_neg (by omega)]

private lemma fastRoom_13_eq_map (p : ℕ) (cs : List (ℕ × ℕ)) :
    fastRoom 13 p cs =
      (((List.range p).map (fun j => j + 1)).map (fun c => val13 (fastHookBase cs p c))).foldr
        min 13 := by
  rw [List.map_map]
  rfl

private lemma fastRoom_13_2 (m0 : ℕ) : fastRoom 13 2 [(1, m0)] = r2 m0 := by
  rw [fastRoom_13_eq_map, show (List.range 2).map (fun j => j + 1) = [1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have h1 : fastHookBase [(1, m0)] 2 1 = 2 + m0 := by simp [fastHookBase, fastFilterCard]
  have h2 : fastHookBase [(1, m0)] 2 2 = 1 := by simp [fastHookBase, fastFilterCard]
  rw [h1, h2]
  rfl

private lemma fastRoom_13_4 (m0 m1 : ℕ) : fastRoom 13 4 [(2, m1), (1, m0)] = r4 m0 m1 := by
  rw [fastRoom_13_eq_map, show (List.range 4).map (fun j => j + 1) = [1, 2, 3, 4] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have h1 : fastHookBase [(2, m1), (1, m0)] 4 1 = 4 + m0 + m1 := by
    simp [fastHookBase, fastFilterCard]; omega
  have h2 : fastHookBase [(2, m1), (1, m0)] 4 2 = 3 + m1 := by
    simp [fastHookBase, fastFilterCard]
  have h3 : fastHookBase [(2, m1), (1, m0)] 4 3 = 2 := by simp [fastHookBase, fastFilterCard]
  have h4 : fastHookBase [(2, m1), (1, m0)] 4 4 = 1 := by simp [fastHookBase, fastFilterCard]
  rw [h1, h2, h3, h4]
  rfl

private lemma fastRoom_13_8 (m0 m1 m2 : ℕ) :
    fastRoom 13 8 [(4, m2), (2, m1), (1, m0)] = r8 m0 m1 m2 := by
  rw [fastRoom_13_eq_map,
    show (List.range 8).map (fun j => j + 1) = [1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have h1 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 1 = 8 + m0 + m1 + m2 := by
    simp [fastHookBase, fastFilterCard]; omega
  have h2 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 2 = 7 + m1 + m2 := by
    simp [fastHookBase, fastFilterCard]; omega
  have h3 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 3 = 6 + m2 := by
    simp [fastHookBase, fastFilterCard]
  have h4 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 4 = 5 + m2 := by
    simp [fastHookBase, fastFilterCard]
  have h5 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 5 = 4 := by
    simp [fastHookBase, fastFilterCard]
  have h6 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 6 = 3 := by
    simp [fastHookBase, fastFilterCard]
  have h7 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 7 = 2 := by
    simp [fastHookBase, fastFilterCard]
  have h8 : fastHookBase [(4, m2), (2, m1), (1, m0)] 8 8 = 1 := by
    simp [fastHookBase, fastFilterCard]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  rfl

private lemma fastRoom_13_16 (m0 m1 m2 m3 : ℕ) :
    fastRoom 13 16 [(8, m3), (4, m2), (2, m1), (1, m0)] = r16 m2 m3 := by
  rw [fastRoom_13_eq_map,
    show (List.range 16).map (fun j => j + 1) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] from rfl]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  have h1 : val13 (fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 1) = 13 :=
    val13_eq_13 (by simp [fastHookBase, fastFilterCard]; omega)
  have h2 : val13 (fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 2) = 13 :=
    val13_eq_13 (by simp [fastHookBase, fastFilterCard])
  have h3 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 3 = 14 + m2 + m3 := by
    simp [fastHookBase, fastFilterCard]; omega
  have h4 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 4 = 13 + m2 + m3 := by
    simp [fastHookBase, fastFilterCard]; omega
  have h5 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 5 = 12 + m3 := by
    simp [fastHookBase, fastFilterCard]
  have h6 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 6 = 11 + m3 := by
    simp [fastHookBase, fastFilterCard]
  have h7 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 7 = 10 + m3 := by
    simp [fastHookBase, fastFilterCard]
  have h8 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 8 = 9 + m3 := by
    simp [fastHookBase, fastFilterCard]
  have h9 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 9 = 8 := by
    simp [fastHookBase, fastFilterCard]
  have h10 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 10 = 7 := by
    simp [fastHookBase, fastFilterCard]
  have h11 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 11 = 6 := by
    simp [fastHookBase, fastFilterCard]
  have h12 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 12 = 5 := by
    simp [fastHookBase, fastFilterCard]
  have h13 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 13 = 4 := by
    simp [fastHookBase, fastFilterCard]
  have h14 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 14 = 3 := by
    simp [fastHookBase, fastFilterCard]
  have h15 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 15 = 2 := by
    simp [fastHookBase, fastFilterCard]
  have h16 : fastHookBase [(8, m3), (4, m2), (2, m1), (1, m0)] 16 16 = 1 := by
    simp [fastHookBase, fastFilterCard]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  have htail : min (val13 8) (min (val13 7) (min (val13 6) (min (val13 5)
      (min (val13 4) (min (val13 3) (min (val13 2) (min (val13 1) 13))))))) = 5 := by decide
  rw [htail]
  have hle : r16 m2 m3 ≤ 13 := by
    dsimp only [r16]
    omega
  change min 13 (min 13 (r16 m2 m3)) = r16 m2 m3
  omega

private def fastTotal13 : ℕ :=
  ((List.range 13).map fun m0 =>
    ((List.range (r2 m0 + 1)).map fun m1 =>
      ((List.range (r4 m0 m1 + 1)).map fun m2 =>
        ((List.range (r8 m0 m1 m2 + 1)).map fun m3 =>
          r16 m2 m3 + 1).sum).sum).sum).sum

private lemma countFrom_succ (s k i : ℕ) (P : Multiset ℕ) :
    countFrom s (k + 1) i P =
      ((List.range (room s (2 ^ i) P + 1)).map fun m =>
        countFrom s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).sum := rfl

private lemma total_13_eq_fastTotal13 : total 13 = fastTotal13 := by
  have hlog : Nat.log 2 (2 * 13 - 1) + 1 = 5 := by decide
  rw [total, hlog]
  rw [show (0 : Multiset ℕ) = countsToMultiset [] from rfl]
  rw [countFrom_succ]
  dsimp only [fastTotal13]
  have hr0 : room 13 (2 ^ 0) (countsToMultiset []) = 12 := by
    rw [fastRoom_eq]; decide
  rw [hr0]
  refine congrArg List.sum (List.map_congr_left fun m0 _ => ?_)
  rw [show Multiset.replicate m0 (2 ^ 0) + countsToMultiset [] = countsToMultiset [(1, m0)] from rfl]
  rw [countFrom_succ, show (2 : ℕ) ^ 1 = 2 from rfl, fastRoom_eq, fastRoom_13_2]
  refine congrArg List.sum (List.map_congr_left fun m1 _ => ?_)
  rw [show Multiset.replicate m1 2 + countsToMultiset [(1, m0)] =
      countsToMultiset [(2, m1), (1, m0)] from rfl]
  rw [countFrom_succ, show (2 : ℕ) ^ 2 = 4 from rfl, fastRoom_eq, fastRoom_13_4]
  refine congrArg List.sum (List.map_congr_left fun m2 _ => ?_)
  rw [show Multiset.replicate m2 4 + countsToMultiset [(2, m1), (1, m0)] =
      countsToMultiset [(4, m2), (2, m1), (1, m0)] from rfl]
  rw [countFrom_succ, show (2 : ℕ) ^ 3 = 8 from rfl, fastRoom_eq, fastRoom_13_8]
  refine congrArg List.sum (List.map_congr_left fun m3 _ => ?_)
  rw [show Multiset.replicate m3 8 + countsToMultiset [(4, m2), (2, m1), (1, m0)] =
      countsToMultiset [(8, m3), (4, m2), (2, m1), (1, m0)] from rfl]
  rw [countFrom_one, show (2 : ℕ) ^ 4 = 16 from rfl, fastRoom_eq, fastRoom_13_16]

theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [binaryCore_eq_ext hs]
    exact (ext_finite_and_ncard hs (Nat.log 2 (2 * s - 1) + 1) 0 0
      (fun q hq => absurd hq (Multiset.notMem_zero q))).2
  · rw [total_13_eq_fastTotal13]
    decide
