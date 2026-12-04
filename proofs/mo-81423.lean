import OMAStatements.S_mo_81423

namespace OMA.S_mo_81423

abbrev Orders (n : ℕ) := Finset (Equiv.Perm (Fin n))

def advance (t : ℕ) (s : Finset ℕ) (b : Bool) : Finset ℕ :=
  if b then insert t s else s

def play : List ℕ → ℕ → Finset ℕ → Policy → Finset ℕ
  | [], _, s, _ => s
  | r :: rs, t, s, p => play rs (t + 1) (advance t s (p [r])) (fun h => p (r :: h))

lemma mem_play (h : List ℕ) (t : ℕ) (s : Finset ℕ) (p : Policy) (i : ℕ) :
    i ∈ play h t s p ↔ i ∈ s ∨ ∃ j, j < h.length ∧ i = t + j ∧ p (h.take (j+1)) = true := by
  induction h generalizing t s p with
  | nil => simp [play]
  | cons r rs ih =>
    rw [play, ih]
    constructor
    · rintro (hi | ⟨j, hj, he, hp⟩)
      · cases hb : p [r] with
        | false => exact Or.inl (by simpa [advance, hb] using hi)
        | true =>
          rcases (show i = t ∨ i ∈ s by simpa [advance, hb] using hi) with he | he
          · exact Or.inr ⟨0, by simp, by simpa using he, hb⟩
          · exact Or.inl he
      · exact Or.inr ⟨j+1, by simpa using hj, by omega, hp⟩
    · rintro (hi | ⟨j, hj, he, hp⟩)
      · left
        cases p [r] <;> simp [advance, hi]
      · cases j with
        | zero =>
          left
          change p [r] = true at hp
          simp [advance, hp, show i = t by omega]
        | succ j =>
          right
          exact ⟨j, by simpa using hj, by omega, hp⟩

lemma play_congr (h : List ℕ) (t : ℕ) (s : Finset ℕ) {p q : Policy}
    (he : ∀ l : List ℕ, l ≠ [] → p l = q l) : play h t s p = play h t s q := by
  ext i
  simp only [mem_play]
  refine or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => ?_)
  rw [he (h.take (j+1))]
  intro e
  have hl := congrArg List.length e
  simp only [List.length_take, List.length_nil] at hl
  omega

lemma play_root (h : List ℕ) (p : Policy) : play h 0 ∅ p = selected p h := by
  ext i
  simp only [mem_play, Finset.notMem_empty, false_or, Nat.zero_add, selected,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl, hp⟩
    exact ⟨hj, hp⟩
  · intro hi
    exact ⟨i, hi.1, rfl, hi.2⟩

def rankAt {n : ℕ} (t : ℕ) (π : Equiv.Perm (Fin n)) := ((observations π)[t]?).getD 0

def cut {n : ℕ} (t : ℕ) (ps : Orders n) (r : ℕ) : Orders n :=
  ps.filter fun π => rankAt t π = r

@[simp] lemma obs_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (observations π).length = n := by
  simp [observations]

lemma obs_drop {n t : ℕ} (ht : t < n) (π : Equiv.Perm (Fin n)) :
    (observations π).drop t = rankAt t π :: (observations π).drop (t+1) := by
  have h : t < (observations π).length := by simpa using ht
  rw [List.drop_eq_getElem_cons h]
  simp [rankAt, List.getElem?_eq_getElem h]

lemma rank_bound {n t : ℕ} (ht : t < n) (π : Equiv.Perm (Fin n)) : rankAt t π < t+1 := by
  have h : t < (observations π).length := by simpa using ht
  have he : rankAt t π = (Finset.univ.filter fun j : Fin n => j < (⟨t, ht⟩ : Fin n) ∧ π j < π ⟨t, ht⟩).card := by
    unfold rankAt
    rw [List.getElem?_eq_getElem h]
    simp [observations]
  have hc : (Finset.univ.filter fun j : Fin n => j < (⟨t, ht⟩ : Fin n) ∧ π j < π ⟨t, ht⟩).card ≤
      (Finset.Iio (⟨t, ht⟩ : Fin n)).card := by
    apply Finset.card_le_card
    intro j hj
    exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2.1
  have hi : (Finset.Iio (⟨t, ht⟩ : Fin n)).card = t := by simp
  omega

def outcome {n : ℕ} (t : ℕ) (s : Finset ℕ) (p : Policy) (π : Equiv.Perm (Fin n)) :=
  play ((observations π).drop t) t s p

def legal {n : ℕ} (t k : ℕ) (ps : Orders n) (s : Finset ℕ) (p : Policy) : Prop :=
  ∀ π ∈ ps, (outcome t s p π).card ≤ k

def score {n : ℕ} (t : ℕ) (wins : Finset ℕ → Bool) (ps : Orders n) (s : Finset ℕ) (p : Policy) : ℕ :=
  (ps.filter fun π => wins (selectedRanks π (outcome t s p π)) = true).card

lemma outcome_step {n t : ℕ} (ht : t < n) (π : Equiv.Perm (Fin n)) (s : Finset ℕ) (p : Policy) :
    outcome t s p π = outcome (t+1) (advance t s (p [rankAt t π])) (fun h => p (rankAt t π :: h)) π := by
  unfold outcome
  rw [obs_drop ht, play]

lemma score_split {n t : ℕ} (ht : t < n) (wins : Finset ℕ → Bool) (ps : Orders n) (s : Finset ℕ) (p : Policy) :
    score t wins ps s p = ∑ r ∈ Finset.range (t+1),
      score (t+1) wins (cut t ps r) (advance t s (p [r])) (fun h => p (r :: h)) := by
  unfold score
  rw [Finset.card_eq_sum_card_fiberwise (f := rankAt t) (t := Finset.range (t+1))
    (fun π _ => Finset.mem_range.mpr (rank_bound ht π))]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  ext π
  simp only [Finset.mem_filter, cut]
  constructor
  · rintro ⟨⟨hp, hw⟩, hr⟩
    exact ⟨⟨hp, hr⟩, by simpa only [outcome_step ht π s p, hr] using hw⟩
  · rintro ⟨⟨hp, hr⟩, hw⟩
    exact ⟨⟨hp, by simpa only [outcome_step ht π s p, hr]⟩, hr⟩

def pick (k : ℕ) (s : Finset ℕ) (x y : ℕ) : Bool := decide (s.card < k ∧ x ≤ y)

lemma pick_allowed (k : ℕ) (s : Finset ℕ) (x y : ℕ) :
    pick k s x y = true → s.card < k := by
  simp only [pick, decide_eq_true_eq]
  exact And.left

lemma pick_max (k : ℕ) (s : Finset ℕ) (f : Bool → ℕ) (b : Bool) (hb : b = true → s.card < k) :
    f b ≤ f (pick k s (f false) (f true)) := by
  by_cases h : s.card < k ∧ f false ≤ f true
  · cases b <;> simp [pick, h]
  · cases b with
    | false => simp [pick, h]
    | true =>
      have hl := hb rfl
      have : f true ≤ f false := by omega
      simpa [pick, h] using this

def child (n k : ℕ) (wins : Finset ℕ → Bool) (m t : ℕ) (ps : Orders n) (s : Finset ℕ)
    (r : ℕ) (b : Bool) : ℕ × Policy :=
  if b then backward n k wins m (cut t ps r) (insert t s)
  else backward n k wins m (cut t ps r) s

lemma child_eq (n k : ℕ) (wins : Finset ℕ → Bool) (m t : ℕ) (ps : Orders n) (s : Finset ℕ)
    (r : ℕ) (b : Bool) : child n k wins m t ps s r b =
      backward n k wins m (cut t ps r) (advance t s b) := by
  cases b <;> rfl

def stepPolicy (b : ℕ → Bool) (c : ℕ → Bool → ℕ × Policy) : Policy
  | [] => false
  | r :: rs => if rs.isEmpty then b r else (c r (b r)).2 rs

lemma back_step (n k : ℕ) (wins : Finset ℕ → Bool) (m : ℕ) (ps : Orders n) (s : Finset ℕ) :
    let t := n - (m+1)
    let c := child n k wins m t ps s
    let b := fun r => pick k s (c r false).1 (c r true).1
    backward n k wins (m+1) ps s =
      (∑ r ∈ Finset.range (t+1), (c r (b r)).1, stepPolicy b c) := by
  rfl

abbrev cert {n : ℕ} (t k : ℕ) (wins : Finset ℕ → Bool) (ps : Orders n) (s : Finset ℕ)
    (result : ℕ × Policy) : Prop :=
  legal t k ps s result.2 ∧ score t wins ps s result.2 = result.1 ∧
    ∀ p : Policy, legal t k ps s p → score t wins ps s p ≤ result.1

set_option maxHeartbeats 1000000 in
lemma back_cert (n k : ℕ) (wins : Finset ℕ → Bool) (m : ℕ) (hm : m ≤ n)
    (ps : Orders n) (s : Finset ℕ) (hs : s ⊆ Finset.range (n-m)) (hk : s.card ≤ k) :
    cert (n-m) k wins ps s (backward n k wins m ps s) := by
  induction m generalizing ps s with
  | zero =>
    have ho (π : Equiv.Perm (Fin n)) (p : Policy) : outcome (n-0) s p π = s := by
      unfold outcome
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    refine ⟨fun π _ => ?_, ?_, fun p _ => ?_⟩
    · rw [ho]
      exact hk
    · simp only [score, ho]; rfl
    · simp only [score, ho]; rfl
  | succ m ih =>
    let t := n - (m+1)
    have ht : t < n := by dsimp [t]; omega
    have hsuc : n-m = t+1 := by dsimp [t]; omega
    let c := child n k wins m t ps s
    let b := fun r => pick k s (c r false).1 (c r true).1
    let p := stepPolicy b c
    rw [back_step]
    change cert t k wins ps s (∑ r ∈ Finset.range (t+1), (c r (b r)).1, p)
    have hnot : t ∉ s := fun h => (Nat.lt_irrefl t) (Finset.mem_range.mp (hs h))
    have hsub (a : Bool) : advance t s a ⊆ Finset.range (n-m) := by
      rw [hsuc]
      have hh : s ⊆ Finset.range (t+1) := fun i hi => Finset.mem_range.mpr
        (Nat.lt_succ_of_lt (Finset.mem_range.mp (hs hi)))
      cases a with
      | false => exact hh
      | true =>
        change insert t s ⊆ Finset.range (t+1)
        exact Finset.insert_subset_iff.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), hh⟩
    have hvalid (r : ℕ) : (advance t s (b r)).card ≤ k := by
      cases hb : b r with
      | false => simpa [advance, hb] using hk
      | true =>
        have hh := pick_allowed k s (c r false).1 (c r true).1 hb
        simpa [advance, hb, Finset.card_insert_of_notMem hnot] using Nat.succ_le_of_lt hh
    have hI (r : ℕ) (a : Bool) (ha : (advance t s a).card ≤ k) :
        cert (t+1) k wins (cut t ps r) (advance t s a) (c r a) := by
      rw [show c r a = backward n k wins m (cut t ps r) (advance t s a) from child_eq .., ← hsuc]
      exact ih (by omega) _ _ (hsub a) ha
    have hpol (r : ℕ) : p [r] = b r := rfl
    have hcont (π : Equiv.Perm (Fin n)) (r : ℕ) :
        outcome (t+1) (advance t s (p [r])) (fun h => p (r :: h)) π =
          outcome (t+1) (advance t s (b r)) (c r (b r)).2 π := by
      rw [hpol]
      apply play_congr
      intro h hh
      cases h with
      | nil => exact (hh rfl).elim
      | cons a as => rfl
    refine ⟨?_, ?_, ?_⟩
    · intro π hπ
      rw [outcome_step ht π s p, hcont]
      exact (hI _ _ (hvalid _)).1 π (Finset.mem_filter.mpr ⟨hπ, rfl⟩)
    · change score t wins ps s p = _
      rw [score_split ht]
      apply Finset.sum_congr rfl
      intro r _
      refine Eq.trans ?_ (hI r (b r) (hvalid r)).2.1
      unfold score
      simp only [hcont]
    · intro q hq
      rw [score_split ht]
      apply Finset.sum_le_sum
      intro r _
      by_cases he : cut t ps r = ∅
      · simp [score, he]
      have hql : legal (t+1) k (cut t ps r) (advance t s (q [r])) (fun h => q (r :: h)) := by
        intro π hπ
        have hπ' : π ∈ ps ∧ rankAt t π = r := Finset.mem_filter.mp hπ
        simpa only [outcome_step ht π s q, hπ'.2] using hq π hπ'.1
      have hqc : (advance t s (q [r])).card ≤ k := by
        obtain ⟨π, hπ⟩ := Finset.nonempty_iff_ne_empty.mpr he
        refine (Finset.card_le_card ?_).trans (hql π hπ)
        intro i hi
        exact (mem_play _ _ _ _ _).mpr (Or.inl hi)
      have hperm (h : q [r] = true) : s.card < k := by
        simpa [advance, h, Finset.card_insert_of_notMem hnot, Nat.succ_le_iff] using hqc
      refine ((hI r (q [r]) hqc).2.2 _ hql).trans ?_
      exact pick_max k s (fun a => (c r a).1) (q [r]) hperm

lemma solve_all (n k : ℕ) (wins : Finset ℕ → Bool) : solves n k wins := by
  let res := backward n k wins n Finset.univ ∅
  have hc : cert (n := n) 0 k wins Finset.univ ∅ res := by
    simpa only [Nat.sub_self] using back_cert n k wins n le_rfl Finset.univ ∅
      (Finset.empty_subset _) (by simp)
  have hprob (p : Policy) : successProbability n wins p =
      (score (n := n) 0 wins Finset.univ ∅ p : ℚ) / (Fintype.card (Equiv.Perm (Fin n)) : ℚ) := by
    unfold successProbability score
    simp only [outcome, List.drop_zero, play_root]
  change admissible n k res.2 ∧ successProbability n wins res.2 = _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · intro π
    simpa only [outcome, List.drop_zero, play_root] using hc.1 π (Finset.mem_univ π)
  · rw [hprob, hc.2.1]
  · intro p hp
    rw [hprob p, hprob res.2, hc.2.1]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hc.2.2 p (fun π _ => by simpa only [outcome, List.drop_zero, play_root] using hp π)

end OMA.S_mo_81423

theorem OMA.solution : type_of% @OMA.S_mo_81423.main := by
  exact ⟨fun n _ => OMA.S_mo_81423.solve_all n 1 _, fun n _ => OMA.S_mo_81423.solve_all n 1 _,
    fun n _ => OMA.S_mo_81423.solve_all n 2 _⟩