import OMAStatements.S_mo_402670
import Mathlib

namespace OMA.P402670
open OMA.S_mo_402670

lemma le_foldr_min (l : List ℕ) (s m : ℕ) :
    m ≤ l.foldr min s ↔ m ≤ s ∧ ∀ x ∈ l, m ≤ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]
    tauto

lemma hookBase_filter (P : Multiset ℕ) (p p' c : ℕ) (h : p ≤ p') :
    hookBase (P.filter (fun q => q < p')) p c = hookBase P p c := by
  unfold hookBase
  rw [Multiset.filter_filter]
  congr 2
  apply Multiset.filter_congr
  intro q _
  constructor <;> intro h' <;> omega

lemma hookBase_congr (P Q : Multiset ℕ) (p : ℕ)
    (h : Q.filter (fun q => q < p) = P.filter (fun q => q < p)) (c : ℕ) :
    hookBase Q p c = hookBase P p c := by
  rw [← hookBase_filter Q p p c le_rfl, ← hookBase_filter P p p c le_rfl, h]

lemma room_congr (s : ℕ) (P Q : Multiset ℕ) (p : ℕ)
    (h : Q.filter (fun q => q < p) = P.filter (fun q => q < p)) :
    room s p Q = room s p P := by
  unfold room
  simp only [hookBase_congr P Q p h]

lemma hookBase_self (P : Multiset ℕ) (p : ℕ) : hookBase P p p = 1 := by
  unfold hookBase
  have : P.filter (fun q => p ≤ q ∧ q < p) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro q _ h
    omega
  rw [this]
  simp

lemma le_room (s p m : ℕ) (P : Multiset ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    m ≤ room s p P ↔ ∀ c, 1 ≤ c → c ≤ p → ∀ r, r < m →
      hookBase P p c + r ≠ s ∧ hookBase P p c + r ≠ s + 1 := by
  unfold room
  rw [le_foldr_min]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨hms, h⟩ c hc1 hcp r hr
    have h1 := h _ ⟨c - 1, by omega, rfl⟩
    have e : c - 1 + 1 = c := by omega
    simp only [e] at h1
    split_ifs at h1 <;> omega
  · intro h
    have hms : m ≤ s := by
      by_contra hc
      have h1 := h p hp le_rfl (s - 1) (by omega)
      have hb : hookBase P p p = 1 := hookBase_self P p
      omega
    refine ⟨hms, ?_⟩
    rintro x ⟨j, hj, rfl⟩
    split_ifs with hb
    · by_contra hc
      have h1 := h (j + 1) (by omega) (by omega) (s - hookBase P p (j + 1)) (by omega)
      omega
    · exact hms

lemma isCore_iff (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) (hQ : ∀ p ∈ Q, 1 ≤ p) :
    IsCore s Q ↔ ∀ p ∈ Q, Q.count p ≤ room s p Q := by
  unfold IsCore
  refine forall₂_congr fun p hp => ?_
  rw [le_room s p _ Q hs (hQ p hp)]

lemma binary_pos {Q : Multiset ℕ} (hQ : ∀ p ∈ Q, ∃ j : ℕ, p = 2 ^ j) : ∀ p ∈ Q, 1 ≤ p := by
  intro p hp
  obtain ⟨j, rfl⟩ := hQ p hp
  exact Nat.one_le_two_pow

def Good (s i : ℕ) (P : Multiset ℕ) : Prop := IsBinaryCore s P ∧ ∀ q ∈ P, q < 2 ^ i

/-- filter below `p ≤ 2^i` ignores added rows of length `2^i`. -/
lemma filter_rep (m i p : ℕ) (P : Multiset ℕ) (hp : p ≤ 2 ^ i) :
    (Multiset.replicate m (2 ^ i) + P).filter (fun q => q < p) = P.filter (fun q => q < p) := by
  rw [Multiset.filter_add]
  have : (Multiset.replicate m (2 ^ i)).filter (fun q => q < p) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro q hq
    rw [Multiset.eq_of_mem_replicate hq]
    omega
  rw [this, zero_add]

lemma good_add (s : ℕ) (hs : 1 ≤ s) (i m : ℕ) (P : Multiset ℕ) (hP : Good s i P)
    (hm : m ≤ room s (2 ^ i) P) : Good s (i + 1) (Multiset.replicate m (2 ^ i) + P) := by
  have hbin : ∀ p ∈ Multiset.replicate m (2 ^ i) + P, ∃ j : ℕ, p = 2 ^ j := by
    intro p hp
    rcases Multiset.mem_add.1 hp with h | h
    · exact ⟨i, Multiset.eq_of_mem_replicate h⟩
    · exact hP.1.1 p h
  have hlt : 2 ^ i < 2 ^ (i + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega
  refine ⟨⟨hbin, ?_⟩, ?_⟩
  · rw [isCore_iff s hs _ (binary_pos hbin)]
    intro p hp
    rcases Multiset.mem_add.1 hp with h | h
    · have e := Multiset.eq_of_mem_replicate h
      subst e
      rw [room_congr s P _ (2 ^ i) (filter_rep m i (2 ^ i) P le_rfl), Multiset.count_add,
        Multiset.count_replicate_self]
      have : P.count (2 ^ i) = 0 := by
        rw [Multiset.count_eq_zero]
        intro h2
        exact lt_irrefl _ (hP.2 _ h2)
      omega
    · have hlt := hP.2 p h
      rw [room_congr s P _ p (filter_rep m i p P hlt.le), Multiset.count_add,
        Multiset.count_replicate]
      have h3 := (isCore_iff s hs P (binary_pos hP.1.1)).1 hP.1.2 p h
      have : ¬ (2 ^ i = p) := by omega
      simp only [this, if_false, zero_add]
      exact h3
  · intro q hq
    rcases Multiset.mem_add.1 hq with h | h
    · rw [Multiset.eq_of_mem_replicate h]; exact hlt
    · exact (hP.2 q h).trans hlt

lemma good_filter (s : ℕ) (hs : 1 ≤ s) (i : ℕ) (Q : Multiset ℕ) (hQ : IsBinaryCore s Q) :
    Good s i (Q.filter (fun q => q < 2 ^ i)) := by
  have hbin : ∀ p ∈ Q.filter (fun q => q < 2 ^ i), ∃ j : ℕ, p = 2 ^ j :=
    fun p hp => hQ.1 p (Multiset.mem_filter.1 hp).1
  refine ⟨⟨hbin, ?_⟩, fun q hq => (Multiset.mem_filter.1 hq).2⟩
  rw [isCore_iff s hs _ (binary_pos hbin)]
  intro p hp
  have hp' := Multiset.mem_filter.1 hp
  have h3 := (isCore_iff s hs Q (binary_pos hQ.1)).1 hQ.2 p hp'.1
  rw [Multiset.count_filter_of_pos (p := fun q => q < 2 ^ i) hp'.2]
  have e : room s p (Q.filter (fun q => q < 2 ^ i)) = room s p Q := by
    apply room_congr
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro q _
    constructor <;> intro h' <;> omega
  rw [e]
  exact h3

lemma count_le_room (s : ℕ) (hs : 1 ≤ s) (i : ℕ) (Q : Multiset ℕ) (hQ : IsBinaryCore s Q) :
    Q.count (2 ^ i) ≤ room s (2 ^ i) (Q.filter (fun q => q < 2 ^ i)) := by
  by_cases h : 2 ^ i ∈ Q
  · have h3 := (isCore_iff s hs Q (binary_pos hQ.1)).1 hQ.2 _ h
    have e : room s (2 ^ i) (Q.filter (fun q => q < 2 ^ i)) = room s (2 ^ i) Q := by
      apply room_congr
      rw [Multiset.filter_filter]
      apply Multiset.filter_congr
      intro q _
      constructor <;> intro h' <;> omega
    rw [e]
    exact h3
  · rw [Multiset.count_eq_zero.2 h]
    exact Nat.zero_le _

lemma filter_succ (i : ℕ) (Q : Multiset ℕ) (hQ : ∀ p ∈ Q, ∃ j : ℕ, p = 2 ^ j) :
    Q.filter (fun q => q < 2 ^ (i + 1)) =
      Multiset.replicate (Q.count (2 ^ i)) (2 ^ i) + Q.filter (fun q => q < 2 ^ i) := by
  rw [← Multiset.filter_eq' Q (2 ^ i), Multiset.filter_add_filter]
  have h0 : Q.filter (fun a => a = 2 ^ i ∧ a < 2 ^ i) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro q _ h
    omega
  rw [h0, add_zero]
  apply Multiset.filter_congr
  intro q hq
  obtain ⟨j, rfl⟩ := hQ q hq
  rw [Nat.pow_lt_pow_iff_right (by norm_num), Nat.pow_lt_pow_iff_right (by norm_num)]
  constructor
  · intro h
    rcases Nat.lt_or_ge j i with h1 | h1
    · exact Or.inr h1
    · left
      have : j = i := by omega
      rw [this]
  · rintro (h | h)
    · have := Nat.pow_right_injective (le_refl 2) h
      omega
    · omega

def enum (s : ℕ) : ℕ → ℕ → Multiset ℕ → List (Multiset ℕ)
  | 0, _, P => [P]
  | k + 1, i, P => (List.range (room s (2 ^ i) P + 1)).flatMap (fun m =>
      enum s k (i + 1) (Multiset.replicate m (2 ^ i) + P))

lemma length_enum (s k : ℕ) : ∀ (i : ℕ) (P : Multiset ℕ),
    (enum s k i P).length = countFrom s k i P := by
  induction k with
  | zero => intro i P; simp [enum, countFrom]
  | succ k ih =>
    intro i P
    simp only [enum, countFrom, List.length_flatMap, ih]

lemma mem_enum (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : ∀ (i : ℕ) (P : Multiset ℕ), Good s i P →
    ∀ Q, Q ∈ enum s k i P ↔
      IsBinaryCore s Q ∧ Q.filter (fun q => q < 2 ^ i) = P ∧ ∀ q ∈ Q, q < 2 ^ (i + k) := by
  induction k with
  | zero =>
    intro i P hP Q
    simp only [enum, List.mem_singleton, add_zero]
    constructor
    · rintro rfl
      exact ⟨hP.1, Multiset.filter_eq_self.2 hP.2, hP.2⟩
    · rintro ⟨_, h2, h3⟩
      rw [← h2, Multiset.filter_eq_self.2 h3]
  | succ k ih =>
    intro i P hP Q
    simp only [enum, List.mem_flatMap, List.mem_range]
    have e : i + (k + 1) = i + 1 + k := by omega
    rw [e]
    constructor
    · rintro ⟨m, hm, hQ⟩
      have hg := good_add s hs i m P hP (by omega)
      rw [ih (i + 1) _ hg Q] at hQ
      refine ⟨hQ.1, ?_, hQ.2.2⟩
      have h1 : Q.filter (fun q => q < 2 ^ i) =
          (Q.filter (fun q => q < 2 ^ (i + 1))).filter (fun q => q < 2 ^ i) := by
        rw [Multiset.filter_filter]
        apply Multiset.filter_congr
        intro q _
        have : 2 ^ i < 2 ^ (i + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega
        constructor <;> intro h' <;> omega
      rw [h1, hQ.2.1, filter_rep m i (2 ^ i) P le_rfl, Multiset.filter_eq_self.2 hP.2]
    · rintro ⟨h1, h2, h3⟩
      have hc := count_le_room s hs i Q h1
      rw [h2] at hc
      refine ⟨Q.count (2 ^ i), by omega, ?_⟩
      have hg := good_add s hs i (Q.count (2 ^ i)) P hP hc
      rw [ih (i + 1) _ hg Q]
      refine ⟨h1, ?_, h3⟩
      rw [filter_succ i Q h1.1, h2]

lemma nodup_enum (s : ℕ) (hs : 1 ≤ s) (k : ℕ) : ∀ (i : ℕ) (P : Multiset ℕ), Good s i P →
    (enum s k i P).Nodup := by
  induction k with
  | zero => intro i P _; simp [enum]
  | succ k ih =>
    intro i P hP
    simp only [enum]
    rw [List.nodup_flatMap]
    constructor
    · intro m hm
      rw [List.mem_range] at hm
      exact ih (i + 1) _ (good_add s hs i m P hP (by omega))
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := room s (2 ^ i) P + 1))
      intro a b ha hb hab
      rw [List.mem_range] at ha hb
      have hga := good_add s hs i a P hP (by omega)
      have hgb := good_add s hs i b P hP (by omega)
      rw [Function.onFun, List.disjoint_left]
      intro Q hQa hQb
      rw [mem_enum s hs k (i + 1) _ hga Q] at hQa
      rw [mem_enum s hs k (i + 1) _ hgb Q] at hQb
      have h := hQa.2.1.symm.trans hQb.2.1
      have h2 := add_right_cancel h
      have h3 := congrArg Multiset.card h2
      simp only [Multiset.card_replicate] at h3
      exact hab h3

lemma part_le (s : ℕ) (hs : 1 ≤ s) (Q : Multiset ℕ) (hQ : IsBinaryCore s Q) :
    ∀ p ∈ Q, p ≤ 2 * s - 1 := by
  intro p hp
  obtain ⟨j, rfl⟩ := hQ.1 p hp
  cases j with
  | zero => simp; omega
  | succ n =>
    by_contra hc
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
    have hfil : Q.filter (fun q => 2 ^ (n + 1) - s + 1 ≤ q ∧ q < 2 ^ (n + 1)) = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro q hq ⟨h1, h2⟩
      obtain ⟨l, rfl⟩ := hQ.1 q hq
      rw [Nat.pow_lt_pow_iff_right (by norm_num)] at h2
      have h4 : 2 ^ l ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hcore := hQ.2 _ hp (2 ^ (n + 1) - s + 1) (by omega) (by omega) 0
      (Multiset.count_pos.2 hp)
    unfold hookBase at hcore
    rw [hfil] at hcore
    simp only [Multiset.card_zero] at hcore
    omega

theorem first (s : ℕ) (hs : 1 ≤ s) :
    {P : Multiset ℕ | IsBinaryCore s P}.ncard = total s := by
  have hg : Good s 0 (0 : Multiset ℕ) := by
    refine ⟨⟨by simp, ?_⟩, by simp⟩
    intro p hp
    simp at hp
  have hset : {P : Multiset ℕ | IsBinaryCore s P} =
      ((enum s (Nat.log 2 (2 * s - 1) + 1) 0 0).toFinset : Set (Multiset ℕ)) := by
    ext Q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    rw [mem_enum s hs _ 0 0 hg Q]
    constructor
    · intro h
      refine ⟨h, ?_, ?_⟩
      · rw [Multiset.filter_eq_nil]
        intro q hq
        have := binary_pos h.1 q hq
        simp
        omega
      · intro q hq
        have h1 := part_le s hs Q h q hq
        have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (2 * s - 1)
        rw [zero_add]
        omega
    · exact fun h => h.1
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup (nodup_enum s hs _ 0 0 hg),
    length_enum]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem t13 : total 13 = 1233 := by decide +kernel

end OMA.P402670

theorem OMA.solution : type_of% @OMA.S_mo_402670.main :=
  ⟨OMA.P402670.first, OMA.P402670.t13⟩

