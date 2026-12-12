import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R1

-- Credit: @dywsy21
/-!
A wide partition with one doubled length is Latin.

Use every missing length below the doubled length as a possible shift. A shift by
v on a row of length b occupies only the diagonals v and b + v. Thus the next
row that needs shifting has length b + v. Dominance makes this chain long enough
to reach a missing length above the double or twice the doubled length. From
there Hall's theorem allows every subsequent row to be added.
-/

open OMA.S_opg_wide_partition_conjecture
open OMA.R_opg_wide_partition_conjecture_R2_H2_R1
open Finset

namespace SingleDouble

def width (a i : ℕ) : ℕ := if i = 0 then a else i

def Row (d : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ j < d, f j ∈ Icc 1 d) ∧ Set.InjOn f (Set.Iio d)

def Filled (a : ℕ) (S : Finset ℕ) (T : ℕ → ℕ → ℕ) : Prop :=
  (∀ i ∈ S, Row (width a i) (T i)) ∧
  ∀ i ∈ S, ∀ k ∈ S, ∀ j, j < width a i → j < width a k → T i j = T k j → i = k

/-- Ordinary reverse rows and cyclically shifted reverse rows. -/
lemma reverse_row (d : ℕ) : Row d (fun j => d - j) := by
  constructor
  · intro j hj
    simp only [mem_Icc]
    omega
  · intro j hj k hk he
    simp only [Set.mem_Iio] at hj hk he
    omega

def shift (b v j : ℕ) := if j < v then v - j else b + v - j

lemma shift_row {b v : ℕ} (hv : v < b) : Row b (shift b v) := by
  constructor
  · intro j hj
    rw [mem_Icc, shift]
    split <;> omega
  · intro j hj k hk he
    simp only [Set.mem_Iio] at hj hk
    unfold shift at he
    split_ifs at he <;> omega

lemma shift_diagonal {b v j : ℕ} (hj : j < b) :
    j + shift b v j = v ∨ j + shift b v j = b + v := by
  unfold shift
  split <;> omega

/-- Fill lengths in the half-open interval from b to b plus the sum of the
unused shifts. Every diagonal at or below b is one of the unused shifts. -/
lemma chain (G : Finset ℕ) (b : ℕ) (hb : ∀ v ∈ G, 0 < v ∧ v < b) :
    ∃ T : ℕ → ℕ → ℕ,
      (∀ i, b ≤ i → i < b + ∑ v ∈ G, v →
        Row i (T i) ∧ ∀ j < i, j + T i j ∈ G ∨ b < j + T i j) ∧
      ∀ i k, b ≤ i → i < k → k < b + ∑ v ∈ G, v → ∀ j < i, T i j ≠ T k j := by
  induction G using Finset.induction_on generalizing b with
  | empty =>
    refine ⟨fun i j => i - j, ?_, ?_⟩
    · intro i hi h
      simp at h
      omega
    · intro i k hi hik h
      simp at h
      omega
  | @insert v G hv ih =>
    obtain ⟨hv0, hvb⟩ := hb v (mem_insert_self _ _)
    have hG (u : ℕ) (hu : u ∈ G) := hb u (mem_insert_of_mem hu)
    obtain ⟨T, hT, hcol⟩ := ih (b + v) (fun u hu =>
      ⟨(hG u hu).1, by have := (hG u hu).2; omega⟩)
    rw [sum_insert hv, ← Nat.add_assoc]
    let U := fun i j => if i = b then shift b v j else
      if i < b + v then i - j else T i j
    have first (j : ℕ) : U b j = shift b v j := by simp [U]
    have mid (i : ℕ) (hi : b < i) (h : i < b + v) (j : ℕ) : U i j = i - j := by
      simp [U, ne_of_gt hi, h]
    have last (i : ℕ) (hi : b + v ≤ i) (j : ℕ) : U i j = T i j := by
      simp [U, show i ≠ b by omega, not_lt.mpr hi]
    refine ⟨U, ?_, ?_⟩
    · intro i hi hi'
      rcases hi.eq_or_lt with hbi | hi
      · subst i
        rw [show U b = shift b v from funext first]
        refine ⟨shift_row hvb, ?_⟩
        intro j hj
        rcases shift_diagonal (v := v) hj with h | h
        · exact Or.inl (h.symm ▸ mem_insert_self _ _)
        · right; omega
      · by_cases h : i < b + v
        · rw [show U i = (fun j => i - j) from funext (mid i hi h)]
          exact ⟨reverse_row i, fun j hj => Or.inr (by dsimp only; omega)⟩
        · rw [show U i = T i from funext (last i (by omega))]
          obtain ⟨hrow, hd⟩ := hT i (by omega) hi'
          exact ⟨hrow, fun j hj => (hd j hj).imp (fun hx => mem_insert_of_mem hx)
            (fun _ => by omega)⟩
    · intro i k hi hik hk j hj he
      by_cases hi' : b + v ≤ i
      · rw [last i hi' j, last k (by omega) j] at he
        exact hcol i k hi' hik hk j hj he
      have hleft : j + U i j = v ∨ (b < j + U i j ∧ j + U i j ≤ b + v) := by
        rcases hi.eq_or_lt with hbi | hi
        · subst i
          rw [first]
          rcases shift_diagonal (v := v) hj with h | h <;> omega
        · rw [mid i hi (by omega)]
          omega
      by_cases hk' : k < b + v
      · rw [mid k (by omega) hk' j] at he
        rcases hi.eq_or_lt with hbi | hi
        · subst i
          rw [first] at he
          rcases shift_diagonal (v := v) hj with h | h <;> omega
        · rw [mid i hi (by omega)] at he
          omega
      · rw [last k (by omega) j] at he
        rcases (hT k (by omega) hk).2 j (by omega) with h | h
        · have hlt := (hG _ h).2
          have hv' : j + T k j ≠ v := fun e => hv (e ▸ h)
          omega
        · omega

/-- Label zero denotes the ordinary copy of a. Other labels are the lengths
themselves. The shifted chain avoids all ordinary short rows. -/
lemma initial {S G : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hG : ∀ v ∈ G, 0 < v ∧ v < a) (hdis : ∀ v ∈ G, v ∉ S)
    (hbound : ∀ i ∈ S, i < a + ∑ v ∈ G, v) :
    ∃ U, Filled a S U := by
  obtain ⟨T, ht, hc⟩ := chain G a hG
  let U : ℕ → ℕ → ℕ := fun i => if i < a then fun j => width a i - j else T i
  have low (i : ℕ) (hi : i < a) : U i = (fun j => width a i - j) := if_pos hi
  have high (i : ℕ) (hi : a ≤ i) : U i = T i ∧ width a i = i := by
    simp [U, width, not_lt.mpr hi, show i ≠ 0 by omega]
  have sep (i k : ℕ) (hi : i ∈ S) (hk : k ∈ S) (hik : i < k) (j : ℕ)
      (hji : j < width a i) (hjk : j < width a k) (he : U i j = U k j) : False := by
    by_cases hi' : i < a
    · rw [low i hi'] at he
      dsimp only at he
      by_cases hk' : k < a
      · rw [low k hk'] at he
        dsimp only at he
        unfold width at he hji hjk
        split_ifs at * <;> omega
      · obtain ⟨hU, hw⟩ := high k (by omega)
        rw [hU] at he
        rw [hw] at hjk
        have e : j + T k j = width a i := by omega
        have hd := (ht k (by omega) (hbound k hk)).2 j hjk
        rw [e] at hd
        unfold width at hd
        split at hd
        · rcases hd with h | h
          · exact (lt_irrefl a) (hG _ h).2
          · omega
        · exact hd.elim (fun h => hdis _ h hi) (by omega)
    · obtain ⟨hui, hwi⟩ := high i (by omega)
      rw [hui, (high k (by omega)).1] at he
      rw [hwi] at hji
      exact hc i k (by omega) hik (hbound k hk) j hji he
  refine ⟨U, ?_, ?_⟩
  · intro i hi
    by_cases h : i < a
    · rw [low i h]
      exact reverse_row _
    · rw [(high i (by omega)).1, (high i (by omega)).2]
      exact (ht i (by omega) (hbound i hi)).1
  · intro i hi k hk j hji hjk he
    rcases lt_trichotomy i k with h | h | h
    · exact (sep i k hi hk h j hji hjk he).elim
    · exact h
    · exact (sep k i hk hi h j hjk hji he.symm).elim

/-- There are at most n - z rows long enough to contain symbol z or to
reach column z (numbered from one) when a missing label offsets the double
or z itself exceeds a. -/
lemma capacity {a n z : ℕ} {S : Finset ℕ}
    (hs : ∀ i ∈ S, i < n)
    (hgap : a < z ∨ ∃ g, a < g ∧ g < n ∧ g ∉ S) :
    (S.filter (fun i => z ≤ width a i)).card ≤ n - z := by
  by_cases hz : a < z
  · have hsub : S.filter (fun i => z ≤ width a i) ⊆ Ico z n := by
      intro i hi
      obtain ⟨hi, hw⟩ := mem_filter.mp hi
      refine mem_Ico.mpr ⟨?_, hs i hi⟩
      unfold width at hw
      split at hw <;> omega
    exact (card_le_card hsub).trans_eq (Nat.card_Ico _ _)
  · obtain ⟨g, hg, hgn, hgs⟩ := hgap.resolve_left hz
    have hm : g ∈ Ico z n := mem_Ico.mpr ⟨by omega, hgn⟩
    have hsub : S.filter (fun i => z ≤ width a i) ⊆ insert 0 ((Ico z n).erase g) := by
      intro i hi
      obtain ⟨hi, hw⟩ := mem_filter.mp hi
      by_cases h : i = 0
      · exact mem_insert.mpr (Or.inl h)
      rw [width, if_neg h] at hw
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hgs (he ▸ hi),
        mem_Ico.mpr ⟨hw, hs i hi⟩⟩)
    have h := (card_le_card hsub).trans (card_insert_le _ _)
    rw [card_erase_of_mem hm, Nat.card_Ico] at h
    omega

/-- If a symbol occurs in every column of J, its occurrences come from
distinct rows, all long enough to contain it. -/
lemma count_occurrences {a n : ℕ} {S : Finset ℕ} {T : ℕ → ℕ → ℕ}
    (ht : Filled a S T) {J : Finset (Fin n)} {x : ℕ}
    (ho : ∀ j ∈ J, ∃ i ∈ S, j.val < width a i ∧ T i j.val = x) :
    J.card ≤ (S.filter (fun i => x ≤ width a i)).card := by
  let f (j : J) := Classical.choose (ho j.val j.property)
  have hf (j : J) := Classical.choose_spec (ho j.val j.property)
  let g (j : J) : ↥(S.filter (fun i => x ≤ width a i)) := by
    refine ⟨f j, mem_filter.mpr ⟨(hf j).1, ?_⟩⟩
    rw [← (hf j).2.2]
    exact (mem_Icc.mp ((ht.1 (f j) (hf j).1).1 _ (hf j).2.1)).2
  have hgi : Function.Injective g := by
    intro j k h
    have e : f j = f k := congrArg Subtype.val h
    have hj : j.val.val < width a (f j) ∧ T (f j) j.val.val = x := (hf j).2
    have hk : k.val.val < width a (f k) ∧ T (f k) k.val.val = x := (hf k).2
    rw [← e] at hk
    exact Subtype.ext (Fin.ext ((ht.1 (f j) (hf j).1).2 hj.1 hk.1
      (hj.2.trans hk.2.symm)))
  simpa using Fintype.card_le_of_injective g hgi

/-- A missing length strictly between a and n, or the bound n ≥ 2a,
suffices to add a row to any existing filling below n. -/
lemma next_row {a n : ℕ} {S : Finset ℕ} {T : ℕ → ℕ → ℕ}
    (hs : ∀ i ∈ S, i < n) (ht : Filled a S T)
    (hgap : 2 * a ≤ n ∨ ∃ g, a < g ∧ g < n ∧ g ∉ S) :
    ∃ f, Row n f ∧ ∀ i ∈ S, ∀ j < n, j < width a i → T i j ≠ f j := by
  classical
  let A (j : Fin n) := (Icc 1 n).filter
    (fun x => ∀ i ∈ S, j.val < width a i → T i j.val ≠ x)
  have hall (J : Finset (Fin n)) : J.card ≤ (J.biUnion A).card := by
    by_contra! hbad
    let B := Icc 1 n \ J.biUnion A
    have hjn : J.card ≤ n := by simpa using card_le_univ J
    have hsub : J.biUnion A ⊆ Icc 1 n := by
      intro x hx
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hj).1
    have hsum : n < B.card + J.card := by
      unfold B
      rw [card_sdiff_of_subset hsub, Nat.card_Icc]
      omega
    have ho (x : ℕ) (hx : x ∈ B) (j : Fin n) (hj : j ∈ J) :
        ∃ i ∈ S, j.val < width a i ∧ T i j.val = x := by
      by_contra! h
      obtain ⟨hx, hnot⟩ := mem_sdiff.mp hx
      exact hnot (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hx, h⟩⟩)
    have hJ : J.Nonempty := card_pos.mp (by omega)
    let j := J.max' hJ
    have hj : j ∈ J := max'_mem J hJ
    have hjc : J.card ≤ j.val + 1 := by
      have h : J.image Fin.val ⊆ range (j.val + 1) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact mem_range.mpr (Nat.lt_succ_of_le (show y.val ≤ j.val from le_max' J y hy))
      have hc := card_le_card h
      rwa [card_image_of_injective _ Fin.val_injective, card_range] at hc
    by_cases hc : a < j.val + 1 ∨ ∃ g, a < g ∧ g < n ∧ g ∉ S
    · have hB : B ⊆ (S.filter (fun i => j.val + 1 ≤ width a i)).image (fun i => T i j.val) := by
        intro x hx
        obtain ⟨i, hi, hij, he⟩ := ho x hx j hj
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hij⟩, he⟩
      have h := ((card_le_card hB).trans card_image_le).trans
        (capacity hs hc)
      have := j.isLt
      omega
    · have hn : 2 * a ≤ n := hgap.resolve_right (fun h => hc (Or.inr h))
      have hja : j.val + 1 ≤ a := le_of_not_gt (fun h => hc (Or.inl h))
      have hB : B.Nonempty := card_pos.mp (by omega)
      let x := B.max' hB
      have hx : x ∈ B := max'_mem B hB
      have hxc : B.card ≤ x := by
        have h : B ⊆ Icc 1 x := fun y hy =>
          mem_Icc.mpr ⟨(mem_Icc.mp (mem_sdiff.mp hy).1).1, le_max' B y hy⟩
        have he := card_le_card h
        rw [Nat.card_Icc] at he
        omega
      have h := (count_occurrences ht (ho x hx)).trans
        (capacity hs (Or.inl (by omega)))
      omega
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  let F := fun j => if hj : j < n then f ⟨j, hj⟩ else 0
  have he (j : ℕ) (hj : j < n) : F j = f ⟨j, hj⟩ := dif_pos hj
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro j hj
    rw [he j hj]
    exact (mem_filter.mp (hf _)).1
  · intro j hj k hk h
    rw [he j hj, he k hk] at h
    exact congrArg Fin.val (hinj h)
  · intro i hi j hj hj'
    rw [he j hj]
    exact (mem_filter.mp (hf ⟨j, hj⟩)).2 i hi hj'

lemma extend {a n : ℕ} {S : Finset ℕ} (hn : 0 < n) (hs : ∀ i ∈ S, i < n)
    (hgap : 2 * a ≤ n ∨ ∃ g, a < g ∧ g < n ∧ g ∉ S)
    (h : ∃ T, Filled a S T) : ∃ U, Filled a (insert n S) U := by
  obtain ⟨T, ht⟩ := h
  obtain ⟨f, hf, hne⟩ := next_row hs ht hgap
  let U : ℕ → ℕ → ℕ := fun i => if i = n then f else T i
  have hnew : U n = f := if_pos rfl
  have hold (i : ℕ) (hi : i ∈ S) : U i = T i := if_neg (ne_of_lt (hs i hi))
  have hw : width a n = n := if_neg hn.ne'
  refine ⟨U, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · rwa [hnew, hw]
    · rw [hold i hi]
      exact ht.1 i hi
  · intro i hi k hk j hji hjk he
    rcases mem_insert.mp hi with h | hi
    · subst i
      rcases mem_insert.mp hk with h | hk
      · exact h.symm
      · rw [hnew, hold k hk] at he
        rw [hw] at hji
        exact (hne k hk j hji hjk he.symm).elim
    · rcases mem_insert.mp hk with h | hk
      · subst k
        rw [hold i hi, hnew] at he
        rw [hw] at hjk
        exact (hne i hi j hjk hji he).elim
      · rw [hold i hi, hold k hk] at he
        exact ht.2 i hi k hk j hji hjk he

/-- Use the explicit construction below the shift bound. Starting at that
bound, add the larger rows one at a time. -/
lemma fill {S G : Finset ℕ} {a : ℕ} (ha : 0 < a)
    (hg : ∀ v ∈ G, 0 < v ∧ v < a) (hdis : ∀ v ∈ G, v ∉ S)
    (hstep : ∀ n ∈ S, a + (∑ v ∈ G, v) ≤ n →
      2 * a ≤ n ∨ ∃ g, a < g ∧ g < n ∧ g ∉ S) :
    ∃ T, Filled a S T := by
  induction S using Finset.induction_on_max with
  | empty => exact initial ha hg hdis (by simp)
  | insert n S hs ih =>
    by_cases hn : a + (∑ v ∈ G, v) ≤ n
    · have lower (m : ℕ) (hm : m ∈ insert n S) (hb : a + (∑ v ∈ G, v) ≤ m) :
          2 * a ≤ m ∨ ∃ g, a < g ∧ g < m ∧ g ∉ S := by
        rcases hstep m hm hb with h | ⟨g, hg, hgm, hgn⟩
        · exact Or.inl h
        · exact Or.inr ⟨g, hg, hgm, fun h => hgn (mem_insert_of_mem h)⟩
      refine extend (by omega : 0 < n) hs (lower n (mem_insert_self _ _) hn) ?_
      exact ih (fun v hv h => hdis v hv (mem_insert_of_mem h))
        (fun m hm => lower m (mem_insert_of_mem hm))
    · apply initial ha hg hdis
      intro i hi
      rcases mem_insert.mp hi with hi | hi
      · omega
      · have := hs i hi
        omega

/-- Sum of the first k column heights, by counting cells row by row. -/
lemma clipped (m : Multiset ℕ) (k : ℕ) :
    ((List.range k).map fun j => m.countP (fun p => j < p)).sum =
      (m.map (fun p => min p k)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have h : ((List.range k).map fun j => if j < p then 1 else 0).sum = min p k := by
      clear ih
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih]
        simp only [List.map_singleton, List.sum_singleton]
        split <;> omega
    simp only [Multiset.countP_cons, List.sum_map_add, ih, h, Multiset.map_cons,
      Multiset.sum_cons, add_comm]

/-- An upper bound on the sum of any k entries. Each contributes at most a
plus its excess above a. -/
lemma top_bound (l : List ℕ) (a k : ℕ) :
    (l.take k).sum ≤ k * a + (l.map (fun p => p - a)).sum := by
  induction l generalizing k with
  | nil => simp
  | cons p l ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.sum_cons, List.map_cons, Nat.succ_mul]
      have := ih k
      omega

lemma budget {m : Multiset ℕ} (hw : IsWide m) (μ : Multiset ℕ) (hμ : μ ≤ m)
    (a k : ℕ) (hk : k ≤ μ.sup) :
    (μ.map (fun p => min p k)).sum ≤ k * a + (μ.map (fun p => p - a)).sum := by
  have h := (hw μ hμ k).trans (top_bound (sortedParts μ) a k)
  unfold conjugate at h
  rw [← List.map_take, List.take_range, min_eq_left hk, clipped] at h
  have hs : (↑(sortedParts μ) : Multiset ℕ) = μ := Multiset.sort_eq _ _
  rw [← Multiset.sum_coe, ← Multiset.map_coe, hs] at h
  exact h

/-- The preceding bound is exact for the full staircase ending at a + k - 1. -/
lemma staircase (a k : ℕ) :
    (∑ p ∈ range (a + k), min p k) =
      k * a + ∑ p ∈ range (a + k), (p - a) := by
  induction k with
  | zero =>
    have h : (∑ p ∈ range a, (p - a)) = 0 := by
      apply sum_eq_zero
      intro p hp
      exact Nat.sub_eq_zero_of_le (mem_range.mp hp).le
    simp [h]
  | succ k ih =>
    rw [← Nat.add_assoc, sum_range_succ', sum_range_succ (fun p => p - a), Nat.succ_mul]
    have e (p : ℕ) : min (p + 1) (k + 1) = min p k + 1 := by omega
    simp only [e, sum_add_distrib, sum_const, card_range, smul_eq_mul,
      mul_one, ih, zero_min]
    omega

lemma staircase_pos {a : ℕ} (ha : 0 < a) (k : ℕ) :
    (∑ p ∈ Ico 1 (a + k), min p k) =
      k * a + ∑ p ∈ Ico 1 (a + k), (p - a) := by
  have h := staircase a k
  have e : range (a + k) = insert 0 (Ico 1 (a + k)) := by
    ext i
    simp only [mem_range, mem_insert, mem_Ico]
    omega
  rw [e, sum_insert (by simp), sum_insert (by simp)] at h
  simpa using h

def gaps (m : Multiset ℕ) (a : ℕ) := Ico 1 a \ m.toFinset

/-- If a through a + k - 1 all occur, with a occurring twice and k ≤ a,
dominance forces at least k units of shift. In the complete staircase the
extra a costs k, and omitting a length v can save at most v. -/
lemma reserve {m : Multiset ℕ} {a k : ℕ} (ha : 0 < a) (ha2 : m.count a = 2)
    (hw : IsWide m) (hk : k ≤ a) (hk0 : 0 < k)
    (hfull : ∀ p, a ≤ p → p < a + k → p ∈ m) :
    k ≤ ∑ v ∈ gaps m a, v := by
  let F := Ico 1 (a + k) \ gaps m a
  have hF (p : ℕ) (hp : p ∈ F) : p ∈ m := by
    obtain ⟨h, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨h1, h2⟩ := mem_Ico.mp h
    rcases lt_or_ge p a with hlt | hge
    · by_contra hn
      exact hnot (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨h1, hlt⟩, fun hm =>
        hn (Multiset.mem_toFinset.mp hm)⟩)
    · exact hfull p hge h2
  have haf : a ∈ F := by
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨ha, by omega⟩, by simp [gaps]⟩
  have hsub : a ::ₘ F.val ≤ m := by
    rw [Multiset.le_iff_count]
    intro p
    by_cases e : p = a
    · subst p
      rw [Multiset.count_cons_self, Multiset.count_eq_one_of_mem F.nodup haf, ha2]
    rw [Multiset.count_cons_of_ne e]
    by_cases hp : p ∈ F
    · rw [Multiset.count_eq_one_of_mem F.nodup hp]
      exact Multiset.count_pos.mpr (hF p hp)
    · rw [Multiset.count_eq_zero_of_notMem hp]
      exact Nat.zero_le _
  have hsup : k ≤ (a ::ₘ F.val).sup :=
    hk.trans (Multiset.le_sup (Multiset.mem_cons_self _ _))
  have hb := budget hw _ hsub a k hsup
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    min_eq_right hk, Nat.sub_self, zero_add] at hb
  change k + (∑ p ∈ F, min p k) ≤ k * a + ∑ p ∈ F, (p - a) at hb
  have hg : gaps m a ⊆ Ico 1 (a + k) := by
    intro v hv
    obtain ⟨h1, h2⟩ := mem_Ico.mp (mem_sdiff.mp hv).1
    exact mem_Ico.mpr ⟨h1, by omega⟩
  have hc : (∑ p ∈ F, min p k) + (∑ p ∈ gaps m a, min p k) =
      ∑ p ∈ Ico 1 (a + k), min p k := sum_sdiff hg
  have he : (∑ p ∈ F, (p - a)) + (∑ p ∈ gaps m a, (p - a)) =
      ∑ p ∈ Ico 1 (a + k), (p - a) := sum_sdiff hg
  have hu : (∑ p ∈ gaps m a, min p k) ≤ ∑ p ∈ gaps m a, p :=
    sum_le_sum (fun _ _ => min_le_left _ _)
  rw [staircase_pos ha k] at hc
  omega

/-- The only rows beyond the explicit construction are covered by Hall. -/
lemma after_chain {m : Multiset ℕ} {a : ℕ} (ha : 0 < a) (ha2 : m.count a = 2)
    (hw : IsWide m) (n : ℕ) (hn : n ∈ insert 0 m.toFinset)
    (hb : a + (∑ v ∈ gaps m a, v) ≤ n) :
    2 * a ≤ n ∨ ∃ g, a < g ∧ g < n ∧ g ∉ insert 0 m.toFinset := by
  by_contra! h
  obtain ⟨hsmall, h⟩ := h
  have hfull (p : ℕ) (hp : a ≤ p) (hpk : p < a + (n + 1 - a)) : p ∈ m := by
    by_cases e : p = a
    · subst p
      exact Multiset.count_pos.mp (by omega)
    have hm : p ∈ insert 0 m.toFinset := by
      rcases lt_or_eq_of_le (show p ≤ n by omega) with hlt | heq
      · exact h p (by omega) hlt
      · rwa [heq]
    exact Multiset.mem_toFinset.mp ((mem_insert.mp hm).resolve_left (by omega))
  have hh := reserve ha ha2 hw (k := n + 1 - a) (by omega) (by omega) hfull
  omega

/-- Recover the sorted row order by replacing the first occurrence of a by
the special label zero. -/
lemma labels (m : Multiset ℕ) (a : ℕ) (hpos : ∀ p ∈ m, 0 < p)
    (ha : m.count a = 2) (hrest : ∀ b ≠ a, m.count b ≤ 1) :
    ∃ l : List ℕ, l.Nodup ∧ (∀ i ∈ l, i ∈ insert 0 m.toFinset) ∧
      sortedParts m = l.map (width a) := by
  obtain ⟨hi, lo, hm, hhi, hlo, hu, hd, hp⟩ :=
    decompose_unique_double m a hpos ha hrest
  have ha0 := hpos a (Multiset.count_pos.mp (by omega))
  refine ⟨hi ++ 0 :: a :: lo, ?_, ?_, ?_⟩
  · rw [List.nodup_append']
    refine ⟨hhi.nodup, ?_, ?_⟩
    · have h0 : 0 ∉ lo := fun h => by have := hp _ h; omega
      have hna : a ∉ lo := fun h => (lt_irrefl _) (hd a h)
      simp [h0, hna, hlo.nodup, ha0.ne]
    · intro p hph hpl
      have := hu p hph
      simp only [List.mem_cons] at hpl
      rcases hpl with h | h | h
      · omega
      · omega
      · have := hd p h
        omega
  · intro i hi'
    rw [hm]
    simp only [List.mem_append, List.mem_cons] at hi'
    simp only [mem_insert, Multiset.mem_toFinset, Multiset.mem_coe, List.mem_append,
      List.mem_cons]
    tauto
  · have hi' : hi.map (width a) = hi := by
      refine (List.map_congr_left ?_).trans (List.map_id hi)
      intro i hi
      have := hu i hi
      exact if_neg (by omega)
    have lo' : lo.map (width a) = lo := by
      refine (List.map_congr_left ?_).trans (List.map_id lo)
      intro i hi
      have := hp i hi
      exact if_neg (by omega)
    rw [hm, sortedParts_coe_eq (pairwise_ge_doubled hhi hlo hu hd)]
    simp only [List.map_append, List.map_cons, hi', lo']
    simp [width]

lemma to_latin {m : Multiset ℕ} {a : ℕ} {l : List ℕ}
    (hnd : l.Nodup) (hm : ∀ i ∈ l, i ∈ insert 0 m.toFinset)
    (hl : sortedParts m = l.map (width a))
    (h : ∃ U, Filled a (insert 0 m.toFinset) U) : IsLatin m := by
  obtain ⟨U, hU⟩ := h
  have index (i : ℕ) (hi : 0 < rowLen m i) : i < l.length := by
    by_contra! h
    rw [rowLen, hl, List.getD_eq_default _ _ (by simpa using h)] at hi
    omega
  have label (i : ℕ) (hi : i < l.length) : l.getD i 0 ∈ insert 0 m.toFinset := by
    rw [List.getD_eq_getElem _ _ hi]
    exact hm _ (List.getElem_mem hi)
  have len (i : ℕ) (hi : i < l.length) : rowLen m i = width a (l.getD i 0) := by
    rw [rowLen, hl, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi]
  refine ⟨fun i => U (l.getD i 0), ?_, ?_⟩
  · intro i
    by_cases hi : 0 < rowLen m i
    · have hi' := index i hi
      rw [len i hi']
      exact hU.1 _ (label i hi')
    · have hz : rowLen m i = 0 := by omega
      simp [hz, Set.InjOn]
  · intro i k j hne hji hjk he
    have hi := index i (by omega)
    have hk := index k (by omega)
    rw [len i hi] at hji
    rw [len k hk] at hjk
    have ht := hU.2 _ (label i hi) _ (label k hk) j hji hjk he
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk] at ht
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp ht)

/-- The result needs no condition on the presence of 1 or on free slots. -/
theorem latin (m : Multiset ℕ) (a : ℕ) (hpos : ∀ p ∈ m, 0 < p)
    (ha : m.count a = 2) (hrest : ∀ b ≠ a, m.count b ≤ 1)
    (hw : IsWide m) : IsLatin m := by
  have ha0 := hpos a (Multiset.count_pos.mp (by omega))
  obtain ⟨l, hnd, hm, hl⟩ := labels m a hpos ha hrest
  apply to_latin hnd hm hl
  refine fill ha0 ?_ ?_ (after_chain ha0 ha hw)
  · intro v hv
    exact mem_Ico.mp (mem_sdiff.mp hv).1
  · intro v hv h
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
    have := (mem_Ico.mp h1).1
    exact h2 ((mem_insert.mp h).resolve_left (by omega))

end SingleDouble

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R1.H2 := by
  intro n lam a ha hrest _ _ _ _ hw
  exact SingleDouble.latin lam.parts a (fun _ hp => lam.parts_pos hp) ha hrest hw
