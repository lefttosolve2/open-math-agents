import OMAStatements.S_mo_402670

namespace OMA.S_mo_402670.Aux
open OMA.S_mo_402670

theorem hookBase_add_of_ge (R P : Multiset ℕ) (p c : ℕ) (h : ∀ q ∈ R, p ≤ q) :
    hookBase (R + P) p c = hookBase P p c := by
  unfold hookBase
  rw [Multiset.filter_add, Multiset.card_add]
  have : R.filter (fun q => c ≤ q ∧ q < p) = 0 :=
    Multiset.filter_eq_nil.2 (fun q hq h' => by have := h q hq; omega)
  rw [this]; simp

theorem core_of_add (s : ℕ) (R P : Multiset ℕ) (h : ∀ q ∈ R, ∀ p ∈ P, p < q)
    (H : IsCore s (R + P)) : IsCore s P := by
  intro p hp c hc1 hc2 r hr
  have h1 := H p (Multiset.mem_add.2 (Or.inr hp)) c hc1 hc2 r (by
    rw [Multiset.count_add]; omega)
  rwa [hookBase_add_of_ge R P p c (fun q hq => (h q hq p hp).le)] at h1

theorem le_foldr_min (m s : ℕ) (L : List ℕ) :
    m ≤ L.foldr min s ↔ m ≤ s ∧ ∀ x ∈ L, m ≤ x := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

theorem hookBase_last (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  unfold hookBase
  have : P.filter (fun q => p ≤ q ∧ q < p) = 0 :=
    Multiset.filter_eq_nil.2 (fun q _ h' => by omega)
  rw [this]; simp

theorem cols_iff_room (s p m : ℕ) (P : Multiset ℕ) (hp : 1 ≤ p) :
    (∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m →
      hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1) ↔ m ≤ room s p P := by
  unfold room
  rw [le_foldr_min]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have hms : m ≤ s := by
      by_contra hlt
      have := h p hp le_rfl (s - 1) (by omega)
      rw [hookBase_last] at this
      omega
    refine ⟨hms, fun j hj => ?_⟩
    have hc := h (j + 1) (by omega) (by omega)
    split_ifs with hb
    · by_contra hlt
      have := hc (s - hookBase P p (j + 1)) (by omega)
      omega
    · exact hms
  · rintro ⟨hms, h⟩ c hc1 hc2 r hr
    have := h (c - 1) (by omega)
    rw [Nat.sub_add_cancel hc1] at this
    split_ifs at this with hb <;> omega

theorem core_rep_iff (s p m : ℕ) (P : Multiset ℕ) (hp : 1 ≤ p) (hP : ∀ q ∈ P, q < p) :
    IsCore s (Multiset.replicate m p + P) ↔ IsCore s P ∧ m ≤ room s p P := by
  rw [← cols_iff_room s p m P hp]
  have hb : ∀ q c, q ≤ p → hookBase (Multiset.replicate m p + P) q c = hookBase P q c :=
    fun q c hq => hookBase_add_of_ge _ _ _ _ (fun x hx => by
      rw [Multiset.eq_of_mem_replicate hx]; exact hq)
  have hc0 : P.count p = 0 := Multiset.count_eq_zero.2 (fun h => lt_irrefl _ (hP p h))
  constructor
  · intro H
    refine ⟨core_of_add s _ P (fun q hq p' hp' => by
      rw [Multiset.eq_of_mem_replicate hq]; exact hP p' hp') H, ?_⟩
    intro c hc1 hc2 r hr
    have := H p (Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)))
      c hc1 hc2 r (by rw [Multiset.count_add, Multiset.count_replicate_self]; omega)
    rwa [hb p c le_rfl] at this
  · rintro ⟨H, h⟩ q hq c hc1 hc2 r hr
    rcases Multiset.mem_add.1 hq with hq | hq
    · have hqp := Multiset.eq_of_mem_replicate hq
      subst hqp
      rw [hb q c le_rfl]
      rw [Multiset.count_add, Multiset.count_replicate_self, hc0] at hr
      exact h c hc1 hc2 r (by omega)
    · have hqp := hP q hq
      rw [hb q c hqp.le]
      rw [Multiset.count_add, Multiset.count_replicate] at hr
      split_ifs at hr with hh
      · omega
      · exact H q hq c hc1 hc2 r (by omega)

def F (s : ℕ) : ℕ → ℕ → Multiset ℕ → Finset (Multiset ℕ)
  | 0, _, _ => {0}
  | k + 1, i, P => (Finset.range (room s (2 ^ i) P + 1)).biUnion (fun m =>
      (F s k (i + 1) (Multiset.replicate m (2 ^ i) + P)).image
        (fun Q => Q + Multiset.replicate m (2 ^ i)))

theorem lt_succ_of_rep (i m : ℕ) (P : Multiset ℕ) (hlt : ∀ q ∈ P, q < 2 ^ i) :
    ∀ q ∈ Multiset.replicate m (2 ^ i) + P, q < 2 ^ (i + 1) := by
  intro q hq
  rcases Multiset.mem_add.1 hq with hq | hq
  · rw [Multiset.eq_of_mem_replicate hq, pow_succ]
    have : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  · have := hlt q hq
    rw [pow_succ]
    omega

theorem mem_F (s : ℕ) (k : ℕ) : ∀ i (P : Multiset ℕ), IsCore s P → (∀ q ∈ P, q < 2 ^ i) →
    ∀ Q, Q ∈ F s k i P ↔
      (∀ q ∈ Q, ∃ j, i ≤ j ∧ j < i + k ∧ q = 2 ^ j) ∧ IsCore s (Q + P) := by
  induction k with
  | zero =>
    intro i P hP hlt Q
    simp only [F, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨fun q hq => by simp at hq, by simpa using hP⟩
    · rintro ⟨h, -⟩
      exact Multiset.eq_zero_of_forall_notMem (fun q hq => by
        obtain ⟨j, h1, h2, -⟩ := h q hq; omega)
  | succ k ih =>
    intro i P hP hlt Q
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    simp only [F, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, Q', hQ', rfl⟩
      have hc : IsCore s (Multiset.replicate m (2 ^ i) + P) :=
        (core_rep_iff s _ m P hpos hlt).2 ⟨hP, by omega⟩
      obtain ⟨h1, h2⟩ := (ih (i + 1) _ hc (lt_succ_of_rep i m P hlt) Q').1 hQ'
      refine ⟨fun q hq => ?_, by rwa [add_assoc]⟩
      rcases Multiset.mem_add.1 hq with hq | hq
      · obtain ⟨j, hj1, hj2, rfl⟩ := h1 q hq
        exact ⟨j, by omega, by omega, rfl⟩
      · exact ⟨i, le_rfl, by omega, Multiset.eq_of_mem_replicate hq⟩
    · rintro ⟨h1, h2⟩
      have hQ : Q = Q.filter (fun q => ¬ q = 2 ^ i) +
          Multiset.replicate (Q.count (2 ^ i)) (2 ^ i) := by
        rw [add_comm, ← Multiset.filter_eq', Multiset.filter_add_not]
      have hQ'lev : ∀ q ∈ Q.filter (fun q => ¬ q = 2 ^ i),
          ∃ j, i + 1 ≤ j ∧ j < i + 1 + k ∧ q = 2 ^ j := by
        intro q hq
        rw [Multiset.mem_filter] at hq
        obtain ⟨j, hj1, hj2, rfl⟩ := h1 q hq.1
        refine ⟨j, ?_, by omega, rfl⟩
        rcases Nat.eq_or_lt_of_le hj1 with h | h
        · subst h; exact absurd rfl hq.2
        · omega
      have hlt' := lt_succ_of_rep i (Q.count (2 ^ i)) P hlt
      have hcore' : IsCore s (Q.filter (fun q => ¬ q = 2 ^ i) +
          (Multiset.replicate (Q.count (2 ^ i)) (2 ^ i) + P)) := by
        rw [← add_assoc, ← hQ]; exact h2
      have hc : IsCore s (Multiset.replicate (Q.count (2 ^ i)) (2 ^ i) + P) :=
        core_of_add s _ _ (fun q hq p hp => by
          obtain ⟨j, hj1, -, rfl⟩ := hQ'lev q hq
          have := hlt' p hp
          have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
          omega) hcore'
      have hm := ((core_rep_iff s _ _ P hpos hlt).1 hc).2
      exact ⟨Q.count (2 ^ i), by omega, _, (ih (i + 1) _ hc hlt' _).2 ⟨hQ'lev, hcore'⟩,
        hQ.symm⟩

theorem list_sum_eq (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem card_F (s : ℕ) (k : ℕ) : ∀ i (P : Multiset ℕ), IsCore s P → (∀ q ∈ P, q < 2 ^ i) →
    (F s k i P).card = countFrom s k i P := by
  induction k with
  | zero => intro i P _ _; simp [F, countFrom]
  | succ k ih =>
    intro i P hP hlt
    have hpos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    simp only [F, countFrom]
    rw [list_sum_eq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      have hc := (core_rep_iff s _ m P hpos hlt).2 ⟨hP, by omega⟩
      rw [Finset.card_image_of_injective _ (add_left_injective _)]
      exact ih (i + 1) _ hc (lt_succ_of_rep i m P hlt)
    · intro m hm m' hm' hne
      rw [Finset.mem_coe, Finset.mem_range] at hm hm'
      have hcnt : ∀ m, m < room s (2 ^ i) P + 1 →
          ∀ A ∈ F s k (i + 1) (Multiset.replicate m (2 ^ i) + P), A.count (2 ^ i) = 0 := by
        intro m hm A hA
        have hc := (core_rep_iff s _ m P hpos hlt).2 ⟨hP, by omega⟩
        have hl := ((mem_F s k (i + 1) _ hc (lt_succ_of_rep i m P hlt) A).1 hA).1
        exact Multiset.count_eq_zero.2 (fun h => by
          obtain ⟨j, hj1, -, hj⟩ := hl _ h
          have := Nat.pow_right_injective (le_refl 2) hj
          omega)
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      rw [Finset.mem_image] at hQ hQ'
      obtain ⟨A, hA, rfl⟩ := hQ
      obtain ⟨B, hB, hAB⟩ := hQ'
      apply hne
      have := congrArg (Multiset.count (2 ^ i)) hAB
      simp only [Multiset.count_add, Multiset.count_replicate_self,
        hcnt m hm A hA, hcnt m' hm' B hB] at this
      omega

theorem part_bound (s : ℕ) (hs : 1 ≤ s) (P : Multiset ℕ) (H : IsBinaryCore s P) :
    ∀ p ∈ P, p ≤ 2 * s - 2 := by
  intro p hp
  obtain ⟨hpow, hcore⟩ := H
  obtain ⟨j, rfl⟩ := hpow p hp
  by_contra hlt
  rw [not_le] at hlt
  have hsmall : ∀ q ∈ P, q < 2 ^ j → 2 * q ≤ 2 ^ j := by
    intro q hq hqlt
    obtain ⟨j', rfl⟩ := hpow q hq
    have : j' < j := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hqlt
    have : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) this
    rw [pow_succ] at this
    omega
  have hcnt : 0 < P.count (2 ^ j) := Multiset.count_pos.2 hp
  have := hcore (2 ^ j) hp (2 ^ j - s + 1) (by omega) (by omega) 0 hcnt
  have hf : (P.filter (fun q => 2 ^ j - s + 1 ≤ q ∧ q < 2 ^ j)).card = 0 := by
    rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro q hq hh
    have := hsmall q hq hh.2
    omega
  unfold hookBase at this
  rw [hf] at this
  omega

theorem part1 (s : ℕ) (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s := by
  have h0 : IsCore s 0 := fun p hp => by simp at hp
  have h0' : ∀ q ∈ (0 : Multiset ℕ), q < 2 ^ 0 := fun q hq => by simp at hq
  have hset : {P : Multiset ℕ | IsBinaryCore s P} =
      ↑(F s (Nat.log 2 (2 * s - 1) + 1) 0 0) := by
    ext P
    simp only [Set.mem_setOf_eq, Finset.mem_coe]
    rw [mem_F s _ 0 0 h0 h0' P, add_zero]
    constructor
    · intro H
      refine ⟨fun q hq => ?_, H.2⟩
      have hb := part_bound s hs P H q hq
      obtain ⟨j, rfl⟩ := H.1 q hq
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (show 2 ^ j ≤ 2 * s - 1 by omega)
      exact ⟨j, Nat.zero_le _, by omega, rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun q hq => by obtain ⟨j, -, -, rfl⟩ := h1 q hq; exact ⟨j, rfl⟩, h2⟩
  rw [hset, Set.ncard_coe_finset, card_F s _ 0 0 h0 h0']
  rfl

end OMA.S_mo_402670.Aux

theorem OMA.solution : type_of% @OMA.S_mo_402670.main := by
  refine ⟨fun s hs => OMA.S_mo_402670.Aux.part1 s hs, ?_⟩
  have hlog : Nat.log 2 (2 * 13 - 1) = 4 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  show OMA.S_mo_402670.countFrom 13 (Nat.log 2 (2 * 13 - 1) + 1) 0 0 = 1233
  rw [hlog]
  decide +kernel
