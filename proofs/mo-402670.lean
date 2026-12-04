import OMAStatements.S_mo_402670

namespace OMA.X_mo_402670

open OMA.S_mo_402670

abbrev initialRows (b : ℕ) (Q : Multiset ℕ) := Q.filter (· < b)

lemma pow_step (i : ℕ) : (2 : ℕ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]

lemma pow_lt {i j : ℕ} (h : i < j) : (2 : ℕ) ^ i < 2 ^ j :=
  (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mpr h

lemma pow_le {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j :=
  (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mpr h

lemma prefix_prefix {a b : ℕ} (h : a ≤ b) (Q : Multiset ℕ) :
    initialRows a (initialRows b Q) = initialRows a Q := by
  apply Multiset.ext'
  intro q
  by_cases hq : q < a
  · simp [initialRows, hq, lt_of_lt_of_le hq h]
  · simp [initialRows, hq]

lemma hook_prefix {p b : ℕ} (h : p ≤ b) (Q : Multiset ℕ) (c : ℕ) :
    hookBase (initialRows b Q) p c = hookBase Q p c := by
  unfold hookBase
  congr 2
  apply Multiset.ext'
  intro q
  by_cases hq : c ≤ q ∧ q < p
  · simp [initialRows, hq, lt_of_lt_of_le hq.2 h]
  · simp [initialRows, hq]

lemma core_prefix {s : ℕ} {Q : Multiset ℕ} (hQ : IsCore s Q) (b : ℕ) :
    IsCore s (initialRows b Q) := by
  intro p hp c hc1 hc2 r hr
  obtain ⟨hpQ, hpb⟩ := Multiset.mem_filter.mp hp
  have hr' : r < Q.count p := by simpa [initialRows, hpb] using hr
  rw [hook_prefix hpb.le]
  exact hQ p hpQ c hc1 hc2 r hr'

lemma le_fold_min (m s : ℕ) (l : List ℕ) :
    m ≤ l.foldr min s ↔ m ≤ s ∧ ∀ x ∈ l, m ≤ x := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; tauto

lemma room_iff (s p m : ℕ) (P : Multiset ℕ) :
    m ≤ room s p P ↔
      m ≤ s ∧ ∀ c, 1 ≤ c → c ≤ p →
        hookBase P p c ≤ s + 1 → m ≤ s - hookBase P p c := by
  unfold room
  rw [le_fold_min]
  constructor
  · rintro ⟨hs, hall⟩
    refine ⟨hs, fun c hc1 hc2 hb => ?_⟩
    have hmem : c - 1 ∈ List.range p := List.mem_range.mpr (by omega)
    have h := hall _ (List.mem_map_of_mem (f := fun j =>
      if hookBase P p (j + 1) ≤ s + 1 then s - hookBase P p (j + 1) else s) hmem)
    have he : c - 1 + 1 = c := by omega
    simpa [he, hb] using h
  · rintro ⟨hs, hall⟩
    refine ⟨hs, ?_⟩
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    dsimp only
    split
    · exact hall (j + 1) (by omega) (by omega) (by assumption)
    · exact hs

lemma prefix_add_replicate (p m : ℕ) (P : Multiset ℕ) (hP : ∀ q ∈ P, q < p) :
    initialRows p (Multiset.replicate m p + P) = P := by
  apply Multiset.ext'
  intro q
  by_cases hq : q < p
  · have hne : p ≠ q := by omega
    simp [initialRows, hq, Multiset.count_replicate, hne]
  · have hn : q ∉ P := fun h => hq (hP q h)
    simp [initialRows, hq, Multiset.count_eq_zero.mpr hn]

lemma count_add_replicate (p m : ℕ) (P : Multiset ℕ) (hP : ∀ q ∈ P, q < p) :
    (Multiset.replicate m p + P).count p = m := by
  have h : p ∉ P := fun hm => (lt_irrefl p) (hP p hm)
  simp [Multiset.count_eq_zero.mpr h]

lemma core_add_replicate {s p m : ℕ} {P : Multiset ℕ} (hs : 1 ≤ s) (hp : 0 < p)
    (hP : ∀ q ∈ P, q < p) (hc : IsCore s P) :
    IsCore s (Multiset.replicate m p + P) ↔ m ≤ room s p P := by
  let Q := Multiset.replicate m p + P
  have hprefix : initialRows p Q = P := prefix_add_replicate p m P hP
  have hcount : Q.count p = m := count_add_replicate p m P hP
  have hhook (q c : ℕ) (hq : q ≤ p) : hookBase Q q c = hookBase P q c := by
    rw [← hook_prefix hq Q c, hprefix]
  have hlast : hookBase P p p = 1 := by
    unfold hookBase
    have hempty : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro q _ hq
      omega
    rw [hempty]
    simp
  rw [room_iff]
  constructor
  · intro hQ
    change IsCore s Q at hQ
    have havoid (c : ℕ) (hc1 : 1 ≤ c) (hcp : c ≤ p) (r : ℕ) (hr : r < m) :
        hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1 := by
      have hr' : r < Q.count p := hcount ▸ hr
      have hmem : p ∈ Q := Multiset.count_pos.mp (by omega)
      simpa [hhook p c le_rfl] using hQ p hmem c hc1 hcp r hr'
    refine ⟨?_, ?_⟩
    · by_contra! h
      have hn := (havoid p (by omega) le_rfl (s - 1) (by omega)).1
      rw [hlast] at hn
      omega
    · intro c hc1 hcp hb
      by_contra! hn
      have hh := havoid c hc1 hcp (s - hookBase P p c) hn
      omega
  · rintro ⟨hm, hall⟩ q hq c hc1 hcq r hr
    change q ∈ Q at hq
    change r < Q.count q at hr
    change hookBase Q q c + r ≠ s ∧ hookBase Q q c + r ≠ s + 1
    by_cases hqp : q = p
    · subst q
      rw [hcount] at hr
      rw [hhook p c le_rfl]
      by_cases hb : hookBase P p c ≤ s + 1
      · have hu := hall c hc1 hcq hb
        omega
      · omega
    · have hqP : q ∈ P := by
        rcases Multiset.mem_add.mp hq with hqR | hqP
        · exact (hqp (Multiset.eq_of_mem_replicate hqR)).elim
        · exact hqP
      have hql := hP q hqP
      have hr' : r < (initialRows p Q).count q := by simpa [initialRows, hql] using hr
      rw [hprefix] at hr'
      rw [hhook q c hql.le]
      exact hc q hqP c hc1 hcq r hr'

noncomputable def completions (s : ℕ) : ℕ → ℕ → Multiset ℕ → Finset (Multiset ℕ)
  | 0, _, P => {P}
  | k + 1, i, P => (Finset.range (room s (2 ^ i) P + 1)).biUnion (fun m =>
    completions s k (i + 1) (Multiset.replicate m (2 ^ i) + P))

def Extends (s k i : ℕ) (P Q : Multiset ℕ) : Prop :=
  initialRows (2 ^ i) Q = P ∧ IsCore s Q ∧
    ∀ q ∈ Q, 2 ^ i ≤ q → ∃ j < k, q = 2 ^ (i + j)

lemma added_rows_bound (i m : ℕ) (P : Multiset ℕ) (hP : ∀ q ∈ P, q < 2 ^ i) :
    ∀ q ∈ Multiset.replicate m (2 ^ i) + P, q < 2 ^ (i + 1) := by
  intro q hq
  have hstep : (2 : ℕ) ^ i < 2 ^ (i + 1) := pow_lt (by omega)
  rcases Multiset.mem_add.mp hq with hr | h
  · simpa [Multiset.eq_of_mem_replicate hr] using hstep
  · exact lt_trans (hP q h) hstep

lemma split_rows {s k i : ℕ} {P Q : Multiset ℕ} (h : Extends s (k + 1) i P Q) :
    initialRows (2 ^ (i + 1)) Q = Multiset.replicate (Q.count (2 ^ i)) (2 ^ i) + P := by
  obtain ⟨hp, _, hq⟩ := h
  rw [← hp]
  apply Multiset.ext'
  intro v
  by_cases hv : v < 2 ^ i
  · have hnext : v < 2 ^ (i + 1) := lt_trans hv (pow_lt (Nat.lt_succ_self i))
    have hne : 2 ^ i ≠ v := by omega
    simp [initialRows, hv, hnext, Multiset.count_replicate, hne]
  · by_cases he : v = 2 ^ i
    · subst v
      simp [initialRows, pow_lt (Nat.lt_succ_self i)]
    · have hne : 2 ^ i ≠ v := Ne.symm he
      by_cases hnext : v < 2 ^ (i + 1)
      · have hc : v ∉ Q := by
          intro hvQ
          obtain ⟨j, _, hj⟩ := hq v hvQ (by omega)
          cases j with
          | zero => simp at hj; exact he hj
          | succ j =>
            have := pow_le (i := i + 1) (j := i + (j + 1)) (by omega)
            omega
        simp [initialRows, hv, hnext, Multiset.count_replicate, hne,
          Multiset.count_eq_zero.mpr hc]
      · simp [initialRows, hv, hnext, Multiset.count_replicate, hne]

lemma mem_completions {s : ℕ} (hs : 1 ≤ s) (k i : ℕ) (P Q : Multiset ℕ)
    (hP : ∀ q ∈ P, q < 2 ^ i) (hc : IsCore s P) :
    Q ∈ completions s k i P ↔ Extends s k i P Q := by
  induction k generalizing i P with
  | zero =>
    rw [completions, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Multiset.filter_eq_self.mpr hP, hc, fun q hq h => (by
        have := hP q hq
        omega)⟩
    · rintro ⟨hpre, _, htail⟩
      have hp : initialRows (2 ^ i) Q = Q := Multiset.filter_eq_self.mpr fun q hq => by
        by_contra! hn
        obtain ⟨j, hj, _⟩ := htail q hq hn
        omega
      exact hp.symm.trans hpre
  | succ k ih =>
    rw [completions, Finset.mem_biUnion]
    constructor
    · rintro ⟨m, hm, hmQ⟩
      have hroom : m ≤ room s (2 ^ i) P := by
        have := Finset.mem_range.mp hm
        omega
      let P' := Multiset.replicate m (2 ^ i) + P
      have hc' : IsCore s P' := (core_add_replicate hs (by positivity) hP hc).mpr hroom
      obtain ⟨hpre, hcore, htail⟩ := (ih (i + 1) P'
        (added_rows_bound i m P hP) hc').mp hmQ
      have hstep : (2 : ℕ) ^ i < 2 ^ (i + 1) := pow_lt (Nat.lt_succ_self i)
      refine ⟨?_, hcore, ?_⟩
      · rw [← prefix_prefix hstep.le Q, hpre, prefix_add_replicate _ _ _ hP]
      · intro q hq hlow
        by_cases hh : q < 2 ^ (i + 1)
        · have hq' : q ∈ P' := hpre ▸ Multiset.mem_filter.mpr ⟨hq, hh⟩
          rcases Multiset.mem_add.mp hq' with hr | hp
          · exact ⟨0, by omega, by simpa using Multiset.eq_of_mem_replicate hr⟩
          · exact (not_lt_of_ge hlow (hP q hp)).elim
        · obtain ⟨j, hj, hjq⟩ := htail q hq (by omega)
          refine ⟨j + 1, by omega, ?_⟩
          rw [show i + (j + 1) = i + 1 + j by omega]
          exact hjq
    · intro h
      let m := Q.count (2 ^ i)
      let P' := Multiset.replicate m (2 ^ i) + P
      have hsplit : initialRows (2 ^ (i + 1)) Q = P' := split_rows h
      have hc' : IsCore s P' := hsplit ▸ core_prefix h.2.1 (2 ^ (i + 1))
      have hroom : m ≤ room s (2 ^ i) P :=
        (core_add_replicate hs (by positivity) hP hc).mp hc'
      refine ⟨m, Finset.mem_range.mpr (by omega),
        (ih (i + 1) P' (added_rows_bound i m P hP) hc').mpr ?_⟩
      refine ⟨hsplit, h.2.1, ?_⟩
      intro q hq hlow
      have hstep : (2 : ℕ) ^ i < 2 ^ (i + 1) := pow_lt (Nat.lt_succ_self i)
      obtain ⟨j, hj, heq⟩ := h.2.2 q hq (hstep.le.trans hlow)
      cases j with
      | zero => simp at heq; omega
      | succ j =>
        refine ⟨j, by omega, ?_⟩
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact heq

lemma sum_list_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma card_completions {s : ℕ} (hs : 1 ≤ s) (k i : ℕ) (P : Multiset ℕ)
    (hP : ∀ q ∈ P, q < 2 ^ i) (hc : IsCore s P) :
    (completions s k i P).card = countFrom s k i P := by
  induction k generalizing i P with
  | zero => simp [completions, countFrom]
  | succ k ih =>
    have branch (m : ℕ) (hm : m ∈ Finset.range (room s (2 ^ i) P + 1)) :
        IsCore s (Multiset.replicate m (2 ^ i) + P) :=
      (core_add_replicate hs (by positivity) hP hc).mpr (by
        have := Finset.mem_range.mp hm
        omega)
    rw [completions, countFrom, sum_list_range, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      exact ih (i + 1) _ (added_rows_bound i m P hP) (branch m hm)
    · intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro Q hQa hQb
      have ha' := ((mem_completions hs k (i + 1) _ Q
        (added_rows_bound i a P hP) (branch a ha)).mp hQa).1
      have hb' := ((mem_completions hs k (i + 1) _ Q
        (added_rows_bound i b P hP) (branch b hb)).mp hQb).1
      have he := congrArg (Multiset.count (2 ^ i)) (ha'.symm.trans hb')
      rw [count_add_replicate _ _ _ hP, count_add_replicate _ _ _ hP] at he
      exact hab he

lemma bounded_row {s : ℕ} (hs : 1 ≤ s) {Q : Multiset ℕ} (hQ : IsBinaryCore s Q)
    {i : ℕ} (hi : 2 ^ i ∈ Q) : 2 ^ i ≤ 2 * s - 1 := by
  cases i with
  | zero => simp; omega
  | succ j =>
    let w := (2 : ℕ) ^ j
    let p := (2 : ℕ) ^ (j + 1)
    have hp : p = 2 * w := pow_step j
    change p ≤ 2 * s - 1
    change p ∈ Q at hi
    by_contra! h
    let c := p - s + 1
    have hc1 : 1 ≤ c := by dsimp [c]; omega
    have hc2 : c ≤ p := by dsimp [c]; omega
    have hcw : w < c := by dsimp [c]; omega
    have hfilter : Q.filter (fun q => c ≤ q ∧ q < p) = 0 := by
      apply Multiset.filter_eq_nil.mpr
      intro q hq hcp
      obtain ⟨a, rfl⟩ := hQ.1 q hq
      have haj : a ≤ j := by
        by_contra! hh
        have hn : p ≤ (2 : ℕ) ^ a := pow_le (by omega)
        exact (not_lt_of_ge hn) hcp.2
      have hw : (2 : ℕ) ^ a ≤ w := pow_le haj
      have hcq := hcp.1
      omega
    have hbase : hookBase Q p c = s := by
      unfold hookBase
      rw [hfilter, Multiset.card_zero, Nat.add_zero]
      dsimp [c]
      omega
    have hno := (hQ.2 p hi c hc1 hc2 0 (Multiset.count_pos.mpr hi)).1
    exact hno (by simpa using hbase)

lemma count_all (s : ℕ) (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s := by
  let k := Nat.log 2 (2 * s - 1) + 1
  have hc : IsCore s 0 := by simp [IsCore]
  let E := completions s k 0 0
  have hset : (E : Set (Multiset ℕ)) = {P | IsBinaryCore s P} := by
    ext Q
    change Q ∈ completions s k 0 0 ↔ IsBinaryCore s Q
    rw [mem_completions hs k 0 0 Q (by simp) hc]
    constructor
    · rintro ⟨hpre, hcore, htail⟩
      refine ⟨fun q hq => ?_, hcore⟩
      have hqpos : 1 ≤ q := by
        by_contra! hn
        have hmem : q ∈ initialRows (2 ^ 0) Q := Multiset.mem_filter.mpr ⟨hq, by norm_num <;> omega⟩
        rw [hpre] at hmem
        exact Multiset.notMem_zero q hmem
      obtain ⟨j, _, hj⟩ := htail q hq (by simpa)
      exact ⟨j, by simpa using hj⟩
    · intro hQ
      refine ⟨Multiset.filter_eq_nil.mpr ?_, hQ.2, ?_⟩
      · intro q hq
        obtain ⟨i, rfl⟩ := hQ.1 q hq
        simp
      · intro q hq _
        obtain ⟨i, rfl⟩ := hQ.1 q hq
        have hi := Nat.le_log_of_pow_le (by decide : 1 < 2) (bounded_row hs hQ hq)
        exact ⟨i, by dsimp [k]; omega, by simp⟩
  rw [← hset, Set.ncard_coe_finset]
  exact card_completions hs k 0 0 (by simp) hc

end OMA.X_mo_402670

set_option maxRecDepth 10000 in
set_option maxHeartbeats 15000000 in
theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  exact ⟨OMA.X_mo_402670.count_all, by decide⟩
