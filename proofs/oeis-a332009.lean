import OMAStatements.S_oeis_a332009

/-!
Proof of OEIS A332009: `T n 1 = a083329 (n - 1)` for all `n ≥ 2`.

A permutation `w` of `{1, ..., n}` with exactly one descent splits uniquely as `w = A ++ B`
where `A, B` are nonempty strictly increasing lists with `B.head < A.getLast`.
Such a word is a derangement iff `1 ∉ A` (otherwise `w[0] = 1`) and `n ∉ B` (otherwise
`w[n - 1] = n`), which holds iff `A` is the sorted list of `insert n S` for some
`S ⊆ {2, ..., n - 1}` and `B` is the sorted list of its complement in `{1, ..., n}`.
This gives a bijection between `derangementsWithDescents n 1` and the powerset of `{2, ..., n - 1}`:
* the count is `2 ^ (n - 2)`,
* the sum of first letters `∑ S ⊆ Ico 2 n, min(insert n S)` equals `3 * 2 ^ (n - 2) - 1 = a083329 (n - 1)`
  by a 2-way split on `2 ∈ S` and induction on `n`,
* `gcd(3 * 2 ^ (n - 2) - 1, 2 ^ (n - 2)) = 1`, so the reduced numerator is `a083329 (n - 1)`.
-/

namespace OMA.S_oeis_a332009

private lemma descents_eq_zero_of_pairwise_le :
    ∀ l : List ℕ, l.Pairwise (· ≤ ·) → descents l = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    rw [List.pairwise_cons] at h
    have hab : a ≤ b := h.1 b (List.mem_cons_self ..)
    have hlt : ¬ (b < a) := by omega
    simp only [descents, if_neg hlt, zero_add]
    exact descents_eq_zero_of_pairwise_le (b :: t) h.2

private lemma descents_append_of_pairwise_le :
    ∀ (A B : List ℕ) (hA : A ≠ []) (hB : B ≠ []),
      A.Pairwise (· ≤ ·) → B.Pairwise (· ≤ ·) →
      B.head hB < A.getLast hA →
      descents (A ++ B) = 1
  | [], _, hA, _, _, _, _ => (hA rfl).elim
  | [a], b :: t, _, _, _, hBp, hlt => by
    simp only [List.singleton_append, descents]
    have hba : b < a := hlt
    rw [if_pos hba, descents_eq_zero_of_pairwise_le (b :: t) hBp]
  | a :: a' :: as, B, hA, hB, hAp, hBp, hlt => by
    rw [List.pairwise_cons] at hAp
    have haa' : a ≤ a' := hAp.1 a' (List.mem_cons_self ..)
    have hnot : ¬ (a' < a) := by omega
    change descents (a :: a' :: (as ++ B)) = 1
    simp only [descents, if_neg hnot, zero_add]
    exact descents_append_of_pairwise_le (a' :: as) B (List.cons_ne_nil a' as) hB hAp.2 hBp hlt

private lemma split_of_descents_eq_one :
    ∀ w : List ℕ, descents w = 1 →
      ∃ (A B : List ℕ) (hA : A ≠ []) (hB : B ≠ []),
        w = A ++ B ∧ A.Pairwise (· ≤ ·) ∧ B.Pairwise (· ≤ ·) ∧ B.head hB < A.getLast hA
  | [], h => by simp [descents] at h
  | [_], h => by simp [descents] at h
  | a :: b :: t, h => by
    simp only [descents] at h
    by_cases hba : b < a
    · rw [if_pos hba] at h
      have hdt : descents (b :: t) = 0 := by omega
      have hBp : (b :: t).Pairwise (· ≤ ·) := by
        clear h hba a
        induction t generalizing b with
        | nil => exact List.pairwise_singleton _ _
        | cons c cs ih =>
          simp only [descents] at hdt
          have hcb : ¬ (c < b) := by
            intro hc
            rw [if_pos hc] at hdt
            omega
          rw [if_neg hcb, zero_add] at hdt
          have hcs := ih c hdt
          rw [List.pairwise_cons]
          refine ⟨fun x hx => ?_, hcs⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact le_trans (by omega) ((List.pairwise_cons.mp hcs).1 x hx')
      exact ⟨[a], b :: t, List.cons_ne_nil a [], List.cons_ne_nil b t, rfl,
        List.pairwise_singleton _ _, hBp, hba⟩
    · rw [if_neg hba, zero_add] at h
      obtain ⟨A, B, hA, hB, hw, hAp, hBp, hlt⟩ := split_of_descents_eq_one (b :: t) h
      cases A with
      | nil => exact (hA rfl).elim
      | cons a0 as =>
        have ha0 : b = a0 := by
          have := congrArg List.head? hw
          simpa using this
        subst ha0
        refine ⟨a :: b :: as, B, List.cons_ne_nil a (b :: as), hB, by simp [hw], ?_, hBp, hlt⟩
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, hAp⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact le_trans (by omega) ((List.pairwise_cons.mp hAp).1 x hx')

private lemma pairwise_lt_ge_add :
    ∀ (l : List ℕ) (c : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, c ≤ x) →
      ∀ i (h : i < l.length), c + i ≤ l[i]
  | [], _, _, _, _, h => by simp at h
  | a :: t, c, hp, hc, 0, _ => by
    simpa using hc a (List.mem_cons_self ..)
  | a :: t, c, hp, hc, i + 1, h => by
    rw [List.pairwise_cons] at hp
    have ha : c ≤ a := hc a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, c + 1 ≤ x := fun x hx => by
      have := hp.1 x hx
      omega
    have ih := pairwise_lt_ge_add t (c + 1) hp.2 ht i (Nat.lt_of_succ_lt_succ h)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma pairwise_lt_le_sub :
    ∀ (l : List ℕ) (C : ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, x ≤ C) →
      ∀ i (h : i < l.length), l[i] + (l.length - 1 - i) ≤ C
  | [], _, _, _, _, h => by simp at h
  | [a], C, _, hC, 0, _ => by
    simpa using hC a (List.mem_cons_self ..)
  | [a], _, _, _, i + 1, h => by simp at h
  | a :: b :: t, C, hp, hC, i, h => by
    rw [List.pairwise_cons] at hp
    cases i with
    | zero =>
      have hrec := pairwise_lt_le_sub (b :: t) C hp.2
        (fun x hx => hC x (List.mem_cons_of_mem _ hx)) 0 (by simp)
      have hab : a < b := hp.1 b (List.mem_cons_self ..)
      simp only [List.length_cons, List.getElem_cons_zero] at hrec ⊢
      omega
    | succ j =>
      have hrec := pairwise_lt_le_sub (b :: t) C hp.2
        (fun x hx => hC x (List.mem_cons_of_mem _ hx)) j (Nat.lt_of_succ_lt_succ h)
      simp only [List.length_cons, List.getElem_cons_succ] at hrec ⊢
      omega

private lemma le_getLast_of_pairwise_le :
    ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, x ≤ l.getLast hl
  | [], hl, _, _, _ => (hl rfl).elim
  | [a], _, _, x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx; exact le_rfl
  | a :: b :: bs, _, hp, x, hx => by
    rw [List.pairwise_cons] at hp
    simp only [List.getLast_cons (List.cons_ne_nil b bs)]
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (hp.1 b (List.mem_cons_self ..))
        (le_getLast_of_pairwise_le (b :: bs) (List.cons_ne_nil b bs) hp.2 b (List.mem_cons_self ..))
    · exact le_getLast_of_pairwise_le (b :: bs) (List.cons_ne_nil b bs) hp.2 x hxt

private lemma head_le_of_pairwise_le :
    ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· ≤ ·) → ∀ x ∈ l, l.head hl ≤ x
  | [], hl, _, _, _ => (hl rfl).elim
  | a :: t, _, hp, x, hx => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · exact hp.1 x hxt

private lemma eq_of_perm_of_pairwise_le :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≤ ·) → l₂.Pairwise (· ≤ ·) → l₁ = l₂
  | [], l₂, hp, _, _ => (List.perm_nil.mp hp.symm).symm
  | a :: t₁, [], hp, _, _ => List.perm_nil.mp hp
  | a :: t₁, b :: t₂, hp, h₁, h₂ => by
    rw [List.pairwise_cons] at h₁ h₂
    have ha : a ∈ b :: t₂ := hp.subset (List.mem_cons_self ..)
    have hb : b ∈ a :: t₁ := hp.symm.subset (List.mem_cons_self ..)
    have hba : b ≤ a := by
      rcases List.mem_cons.mp ha with rfl | hat₂
      · exact le_rfl
      · exact h₂.1 a hat₂
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb with rfl | hbt₁
      · exact le_rfl
      · exact h₁.1 b hbt₁
    have heq : a = b := le_antisymm hab hba
    subst heq
    congr 1
    exact eq_of_perm_of_pairwise_le ((List.perm_cons a).mp hp) h₁.2 h₂.2

private lemma pairwise_lt_of_le_nodup {l : List ℕ} (hle : l.Pairwise (· ≤ ·)) (hnd : l.Nodup) :
    l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnd
    refine ⟨fun b hb => lt_of_le_of_ne (hle.1 b hb) (fun h => hnd.1 (h ▸ hb)), ih hle.2 hnd.2⟩

private def mkWord (n : ℕ) (S : Finset ℕ) : List ℕ :=
  (insert n S).sort (· ≤ ·) ++ (insert 1 (Finset.Ico 2 n \ S)).sort (· ≤ ·)

private lemma mkWord_mem_iff {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) (x : ℕ) :
    x ∈ mkWord n S ↔ x ∈ List.range' 1 n := by
  simp only [mkWord, List.mem_append, Finset.mem_sort, Finset.mem_insert, Finset.mem_sdiff,
    Finset.mem_Ico, List.mem_range', Nat.one_mul]
  constructor
  · rintro ((hxn | hxS) | (hx1 | ⟨⟨h1, h2⟩, _⟩))
    · exact ⟨n - 1, by omega, by omega⟩
    · have := Finset.mem_Ico.mp (hS hxS); exact ⟨x - 1, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨x - 1, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    by_cases hk0 : k = 0
    · exact Or.inr (Or.inl (by omega))
    · by_cases hkn : 1 + k = n
      · exact Or.inl (Or.inl hkn)
      · by_cases hxS : 1 + k ∈ S
        · exact Or.inl (Or.inr hxS)
        · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hxS⟩)

private lemma mkWord_nodup {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) :
    (mkWord n S).Nodup := by
  rw [mkWord, List.nodup_append]
  refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
  intro a ha b hb hab
  subst hab
  rw [Finset.mem_sort] at ha hb
  simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico] at ha hb
  rcases ha with han | haS
  · rcases hb with h1 | ⟨⟨_, h2⟩, _⟩ <;> omega
  · have := Finset.mem_Ico.mp (hS haS)
    rcases hb with h1 | ⟨_, hnotS⟩
    · omega
    · exact hnotS haS

private lemma mkWord_perm {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) :
    (mkWord n S).Perm (List.range' 1 n) := by
  exact (List.perm_ext_iff_of_nodup (mkWord_nodup hn hS) List.nodup_range').mpr
    (mkWord_mem_iff hn hS)

private lemma mkWord_descents {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) :
    descents (mkWord n S) = 1 := by
  set A := (insert n S).sort (· ≤ ·)
  set B := (insert 1 (Finset.Ico 2 n \ S)).sort (· ≤ ·)
  have hAne : A ≠ [] := by
    intro h
    have : n ∈ A := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self n S)
    rw [h] at this; simp at this
  have hBne : B ≠ [] := by
    intro h
    have : 1 ∈ B := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 1 _)
    rw [h] at this; simp at this
  have hAp : A.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hBp : B.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hBhead_le : B.head hBne ≤ 1 :=
    head_le_of_pairwise_le B hBne hBp 1
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 1 _))
  have hAlast_ge : n ≤ A.getLast hAne :=
    le_getLast_of_pairwise_le A hAne hAp n
      ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self n S))
  exact descents_append_of_pairwise_le A B hAne hBne hAp hBp (by omega)

private lemma mkWord_derangement {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) :
    IsDerangement (mkWord n S) := by
  intro i hi
  have hlen0 : (mkWord n S).length = n := by
    simpa only [List.length_range'] using (mkWord_perm hn hS).length_eq
  dsimp only [mkWord] at hi hlen0 ⊢
  set A := (insert n S).sort (· ≤ ·)
  set B := (insert 1 (Finset.Ico 2 n \ S)).sort (· ≤ ·)
  have hAlt : A.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)
  have hBlt : B.Pairwise (· < ·) :=
    pairwise_lt_of_le_nodup (Finset.pairwise_sort _ _) (Finset.sort_nodup _ _)
  have hA2 : ∀ x ∈ A, 2 ≤ x := by
    intro x hx
    rw [Finset.mem_sort, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · omega
    · exact (Finset.mem_Ico.mp (hS hxS)).1
  have hBn : ∀ x ∈ B, x ≤ n - 1 := by
    intro x hx
    rw [Finset.mem_sort, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico] at hx
    rcases hx with rfl | ⟨⟨_, h2⟩, _⟩ <;> omega
  have hlenAB : A.length + B.length = n := by
    simpa only [List.length_append] using hlen0
  by_cases hia : i < A.length
  · rw [List.getElem_append_left hia]
    have hge := pairwise_lt_ge_add A 2 hAlt hA2 i hia
    omega
  · have hiAB : i < A.length + B.length := by
      simpa only [List.length_append] using hi
    have hgeA : A.length ≤ i := Nat.le_of_not_lt hia
    have hj : i - A.length < B.length := by omega
    rw [List.getElem_append_right hgeA]
    have hle := pairwise_lt_le_sub B (n - 1) hBlt hBn (i - A.length) hj
    change B[i - A.length] ≠ i + 1
    omega

private lemma list_eq_sort_of_pairwise_lt (l : List ℕ) (hl : l.Pairwise (· < ·)) (T : Finset ℕ)
    (hT : ∀ x, x ∈ l ↔ x ∈ T) : l = T.sort (· ≤ ·) := by
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have hperm : l.Perm (T.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd (T.sort_nodup (· ≤ ·))).mpr fun x => by
      rw [hT, Finset.mem_sort]
  exact eq_of_perm_of_pairwise_le hperm (hl.imp le_of_lt) (T.pairwise_sort (· ≤ ·))

private lemma mkWord_mem_iff_filter {n : ℕ} (hn : 2 ≤ n) (w : List ℕ) :
    w ∈ derangementsWithDescents n 1 ↔
      ∃ S ∈ (Finset.Ico 2 n).powerset, mkWord n S = w := by
  simp only [derangementsWithDescents, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, perms, List.mem_permutations, Finset.mem_powerset]
  constructor
  · rintro ⟨hperm, hder, hdesc⟩
    obtain ⟨A, B, hA, hB, rfl, hAp, hBp, hlt⟩ := split_of_descents_eq_one w hdesc
    have hnd : (A ++ B).Nodup := hperm.nodup_iff.mpr List.nodup_range'
    have hndA : A.Nodup := (List.nodup_append.mp hnd).1
    have hndB : B.Nodup := (List.nodup_append.mp hnd).2.1
    have hdisj : ∀ x ∈ A, x ∉ B := fun x hxA hxB => (List.nodup_append.mp hnd).2.2 x hxA x hxB rfl
    have hAlt : A.Pairwise (· < ·) := pairwise_lt_of_le_nodup hAp hndA
    have hBlt : B.Pairwise (· < ·) := pairwise_lt_of_le_nodup hBp hndB
    have hmem_range : ∀ x, x ∈ A ++ B ↔ 1 ≤ x ∧ x ≤ n := fun x => by
      rw [hperm.mem_iff, List.mem_range']
      constructor
      · rintro ⟨k, hk, rfl⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    have hlen : (A ++ B).length = n := by
      simpa [List.length_range'] using hperm.length_eq
    have h1notA : 1 ∉ A := by
      intro h1A
      cases A with
      | nil => exact (hA rfl).elim
      | cons a0 as =>
        have ha0_ge : 1 ≤ a0 := ((hmem_range a0).mp (List.mem_append_left B (List.mem_cons_self ..))).1
        have ha0 : a0 = 1 := by
          rcases List.mem_cons.mp h1A with rfl | h1as
          · rfl
          · have := (List.pairwise_cons.mp hAlt).1 1 h1as
            omega
        have hder0 := hder 0 (by rw [hlen]; omega)
        simp only [List.cons_append, List.getElem_cons_zero] at hder0
        exact hder0 ha0
    have hnnotB : n ∉ B := by
      intro hnB
      have hBlast : B[B.length - 1]'(by have := List.length_pos_of_ne_nil hB; omega) = n := by
        have hgetLast : B[B.length - 1]'(by have := List.length_pos_of_ne_nil hB; omega) = B.getLast hB :=
          (List.getLast_eq_getElem hB).symm
        rw [hgetLast]
        have hle : B.getLast hB ≤ n :=
          ((hmem_range _).mp (List.mem_append_right A (List.getLast_mem hB))).2
        have hge : n ≤ B.getLast hB := le_getLast_of_pairwise_le B hB hBp n hnB
        omega
      have hdern := hder (n - 1) (by rw [hlen]; omega)
      have hAlen : A.length ≤ n - 1 := by
        have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
        simp only [List.length_append] at hlen
        omega
      have hgetn : (A ++ B)[n - 1]'(by rw [hlen]; omega) =
          B[B.length - 1]'(by have := List.length_pos_of_ne_nil hB; omega) := by
        rw [List.getElem_append_right hAlen]
        congr 1
        simp only [List.length_append] at hlen
        omega
      rw [hgetn, hBlast] at hdern
      omega
    have hnA : n ∈ A := by
      have hnAB : n ∈ A ++ B := (hmem_range n).mpr ⟨by omega, le_rfl⟩
      rcases List.mem_append.mp hnAB with h | h
      · exact h
      · exact (hnnotB h).elim
    have h1B : 1 ∈ B := by
      have h1AB : 1 ∈ A ++ B := (hmem_range 1).mpr ⟨le_rfl, by omega⟩
      rcases List.mem_append.mp h1AB with h | h
      · exact (h1notA h).elim
      · exact h
    let S : Finset ℕ := A.toFinset.erase n
    have hSsub : S ⊆ Finset.Ico 2 n := by
      intro x hx
      rw [Finset.mem_erase, List.mem_toFinset] at hx
      have hxr := (hmem_range x).mp (List.mem_append_left B hx.2)
      have hx1 : x ≠ 1 := fun h => h1notA (h ▸ hx.2)
      rw [Finset.mem_Ico]
      omega
    refine ⟨S, hSsub, ?_⟩
    have hAeq : A = (insert n S).sort (· ≤ ·) := by
      apply list_eq_sort_of_pairwise_lt A hAlt
      intro x
      simp only [S, Finset.mem_insert, Finset.mem_erase, List.mem_toFinset]
      constructor
      · intro hxA
        by_cases hxn : x = n
        · exact Or.inl hxn
        · exact Or.inr ⟨hxn, hxA⟩
      · rintro (rfl | ⟨_, hxA⟩)
        · exact hnA
        · exact hxA
    have hBeq : B = (insert 1 (Finset.Ico 2 n \ S)).sort (· ≤ ·) := by
      apply list_eq_sort_of_pairwise_lt B hBlt
      intro x
      simp only [S, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_erase,
        List.mem_toFinset]
      constructor
      · intro hxB
        by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          have hxr := (hmem_range x).mp (List.mem_append_right A hxB)
          have hxn : x ≠ n := fun h => hnnotB (h ▸ hxB)
          have hxnotA : x ∉ A := fun h => hdisj x h hxB
          exact ⟨⟨by omega, by omega⟩, fun ⟨_, hxA⟩ => hxnotA hxA⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hnotS⟩)
        · exact h1B
        · have hxAB : x ∈ A ++ B := (hmem_range x).mpr ⟨by omega, by omega⟩
          rcases List.mem_append.mp hxAB with hxA | hxB
          · exact (hnotS ⟨by omega, hxA⟩).elim
          · exact hxB
    rw [mkWord, ← hAeq, ← hBeq]
  · rintro ⟨S, hS, rfl⟩
    exact ⟨mkWord_perm hn hS, mkWord_derangement hn hS, mkWord_descents hn hS⟩

private lemma takeWhile_append_one :
    ∀ (A B : List ℕ), (1 ∉ A) → (∃ bs, B = 1 :: bs) →
      (A ++ B).takeWhile (fun x => decide (x ≠ 1)) = A
  | [], _, _, ⟨bs, rfl⟩ => by simp
  | a :: as, B, h1, hB => by
    have ha1 : a ≠ 1 := fun h => h1 (h ▸ List.mem_cons_self ..)
    have h1as : 1 ∉ as := fun h => h1 (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, List.takeWhile_cons, decide_eq_true ha1, ↓reduceIte]
    congr 1
    exact takeWhile_append_one as B h1as hB

private lemma mkWord_takeWhile {n : ℕ} (hn : 2 ≤ n) {S : Finset ℕ} (hS : S ⊆ Finset.Ico 2 n) :
    (mkWord n S).takeWhile (fun x => decide (x ≠ 1)) = (insert n S).sort (· ≤ ·) := by
  apply takeWhile_append_one
  · rw [Finset.mem_sort, Finset.mem_insert]
    rintro (h | h)
    · omega
    · have := Finset.mem_Ico.mp (hS h); omega
  · set B := (insert 1 (Finset.Ico 2 n \ S)).sort (· ≤ ·) with hB_def
    have h1B : 1 ∈ B := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self 1 _)
    have hBp : B.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    cases hB : B with
    | nil => rw [hB] at h1B; simp at h1B
    | cons b0 bs =>
      have hb0_ge : 1 ≤ b0 := by
        have hb0 : b0 ∈ B := hB ▸ List.mem_cons_self ..
        rw [hB_def, Finset.mem_sort, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_Ico] at hb0
        rcases hb0 with rfl | ⟨⟨_, _⟩, _⟩ <;> omega
      rw [hB] at h1B hBp
      have hb0 : b0 = 1 := by
        rcases List.mem_cons.mp h1B with rfl | h1bs
        · rfl
        · have := (List.pairwise_cons.mp hBp).1 1 h1bs
          omega
      exact ⟨bs, by rw [hb0]⟩

private lemma mkWord_injOn {n : ℕ} (hn : 2 ≤ n) :
    Set.InjOn (mkWord n) ((Finset.Ico 2 n).powerset : Set (Finset ℕ)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
  have hAeq : (insert n S₁).sort (· ≤ ·) = (insert n S₂).sort (· ≤ ·) := by
    rw [← mkWord_takeWhile hn hS₁, ← mkWord_takeWhile hn hS₂, heq]
  ext x
  have hmem : x ∈ insert n S₁ ↔ x ∈ insert n S₂ := by
    rw [← Finset.mem_sort (· ≤ ·), hAeq, Finset.mem_sort]
  simp only [Finset.mem_insert] at hmem
  by_cases hxn : x = n
  · rw [hxn]
    have h1 : n ∉ S₁ := fun h => by have := Finset.mem_Ico.mp (hS₁ h); omega
    have h2 : n ∉ S₂ := fun h => by have := Finset.mem_Ico.mp (hS₂ h); omega
    exact ⟨fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  · simpa [hxn] using hmem

private lemma derangementsWithDescents_nodup (n k : ℕ) :
    (derangementsWithDescents n k).Nodup :=
  (List.nodup_permutations _ List.nodup_range').filter _

private lemma firstLetter_mkWord {n : ℕ} {S : Finset ℕ} :
    firstLetter (mkWord n S) = (insert n S).min' (Finset.insert_nonempty n S) := by
  set T := insert n S with hT_def
  have hAne : T.sort (· ≤ ·) ≠ [] := by
    intro h
    have : n ∈ T.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self n S)
    rw [h] at this; simp at this
  cases hA : T.sort (· ≤ ·) with
  | nil => exact (hAne hA).elim
  | cons a0 as =>
    have hfl : firstLetter (mkWord n S) = a0 := by
      unfold firstLetter mkWord
      rw [← hT_def, hA]
      rfl
    rw [hfl]
    have ha0T : a0 ∈ T := (Finset.mem_sort (· ≤ ·)).mp (hA ▸ List.mem_cons_self ..)
    have hAp : (a0 :: as).Pairwise (· ≤ ·) := hA ▸ T.pairwise_sort (· ≤ ·)
    apply le_antisymm
    · exact Finset.le_min' T (Finset.insert_nonempty n S) a0 fun y hy => by
        have hyA : y ∈ a0 :: as := hA ▸ (Finset.mem_sort (· ≤ ·)).mpr hy
        rcases List.mem_cons.mp hyA with rfl | hyas
        · exact le_rfl
        · exact (List.pairwise_cons.mp hAp).1 y hyas
    · exact Finset.min'_le T a0 ha0T

private lemma sum_min_powerset :
    ∀ n : ℕ, 2 ≤ n →
      ∑ S ∈ (Finset.Ico 2 n).powerset, (insert n S).min' (Finset.insert_nonempty n S) =
        3 * 2 ^ (n - 2) - 1 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hIco : Finset.Ico 2 (m + 3) = insert 2 (Finset.Ico 3 (m + 3)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have h2not : 2 ∉ Finset.Ico 3 (m + 3) := by simp
    have hshift : Finset.Ico 3 (m + 3) = (Finset.Ico 2 (m + 2)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        omega
    have hpow : (Finset.Ico 2 (m + 3)).powerset =
        (Finset.Ico 3 (m + 3)).powerset ∪
          ((Finset.Ico 3 (m + 3)).powerset.image (insert 2)) := by
      rw [hIco, Finset.powerset_insert]
    have hdisj : Disjoint (Finset.Ico 3 (m + 3)).powerset
        ((Finset.Ico 3 (m + 3)).powerset.image (insert 2)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      rcases hS2 with ⟨T, _, rfl⟩
      rw [Finset.mem_powerset] at hS1
      exact h2not (hS1 (Finset.mem_insert_self 2 T))
    rw [hpow, Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert 2) ((Finset.Ico 3 (m + 3)).powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hT₁ hT₂
      have h1 : 2 ∉ T₁ := fun h => h2not (hT₁ h)
      have h2 : 2 ∉ T₂ := fun h => h2not (hT₂ h)
      have := congrArg (fun s => Finset.erase s 2) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [Finset.sum_image hinj]
    have hpart2 :
        ∑ T ∈ (Finset.Ico 3 (m + 3)).powerset,
          (insert (m + 3) (insert 2 T)).min' (Finset.insert_nonempty _ _) = 2 * 2 ^ m := by
      have hconst : ∀ T ∈ (Finset.Ico 3 (m + 3)).powerset,
          (insert (m + 3) (insert 2 T)).min' (Finset.insert_nonempty _ _) = 2 := by
        intro T hT
        rw [Finset.mem_powerset] at hT
        apply le_antisymm
        · exact Finset.min'_le _ 2 (Finset.mem_insert_of_mem (Finset.mem_insert_self 2 T))
        · apply Finset.le_min'
          intro y hy
          simp only [Finset.mem_insert] at hy
          rcases hy with rfl | rfl | hyT
          · omega
          · exact le_rfl
          · have := Finset.mem_Ico.mp (hT hyT); omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powerset, Nat.card_Ico]
      simp [mul_comm]
    have hpart1 :
        ∑ T ∈ (Finset.Ico 3 (m + 3)).powerset,
          (insert (m + 3) T).min' (Finset.insert_nonempty _ _) =
        (∑ S ∈ (Finset.Ico 2 (m + 2)).powerset,
          (insert (m + 2) S).min' (Finset.insert_nonempty _ _)) + 2 ^ m := by
      have himg_pow : (Finset.Ico 3 (m + 3)).powerset =
          (Finset.Ico 2 (m + 2)).powerset.image (Finset.image (· + 1)) := by
        rw [hshift, Finset.powerset_image]
      rw [himg_pow]
      have hinj2 : Set.InjOn (Finset.image (· + 1))
          ((Finset.Ico 2 (m + 2)).powerset : Set (Finset ℕ)) := by
        intro S₁ _ S₂ _ heq
        ext x
        have hmem : x + 1 ∈ S₁.image (· + 1) ↔ x + 1 ∈ S₂.image (· + 1) := by rw [heq]
        simpa using hmem
      rw [Finset.sum_image hinj2]
      have hterm : ∀ S ∈ (Finset.Ico 2 (m + 2)).powerset,
          (insert (m + 3) (S.image (· + 1))).min' (Finset.insert_nonempty _ _) =
            (insert (m + 2) S).min' (Finset.insert_nonempty _ _) + 1 := by
        intro S _
        have hEq : insert (m + 3) (S.image (· + 1)) = (insert (m + 2) S).image (· + 1) := by
          simp
        apply le_antisymm
        · apply Finset.min'_le
          rw [hEq]
          exact Finset.mem_image_of_mem _ (Finset.min'_mem _ _)
        · apply Finset.le_min'
          intro y hy
          rw [hEq, Finset.mem_image] at hy
          rcases hy with ⟨z, hz, rfl⟩
          exact Nat.add_le_add_right (Finset.min'_le _ z hz) 1
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_powerset, Nat.card_Ico]
      simp
    have hih := ih (by omega)
    rw [hpart1, hpart2, hih]
    have hpos : 1 ≤ 3 * 2 ^ m := by
      have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      omega
    simp only [show m + 2 - 2 = m by omega, show m + 3 - 2 = m + 1 by omega]
    rw [pow_succ]
    omega

private lemma count_and_sum {n : ℕ} (hn : 2 ≤ n) :
    (derangementsWithDescents n 1).length = 2 ^ (n - 2) ∧
    ((derangementsWithDescents n 1).map firstLetter).sum = a083329 (n - 1) := by
  set L := derangementsWithDescents n 1 with hL_def
  have hnd : L.Nodup := derangementsWithDescents_nodup n 1
  have htoFinset : L.toFinset = (Finset.Ico 2 n).powerset.image (mkWord n) := by
    ext w
    rw [List.mem_toFinset, Finset.mem_image, hL_def]
    exact mkWord_mem_iff_filter hn w
  have hlen : L.length = 2 ^ (n - 2) := by
    rw [← List.toFinset_card_of_nodup hnd, htoFinset, Finset.card_image_of_injOn (mkWord_injOn hn),
      Finset.card_powerset, Nat.card_Ico]
  have hsum : (L.map firstLetter).sum = a083329 (n - 1) := by
    have h1 : (L.map firstLetter).sum = ∑ w ∈ L.toFinset, firstLetter w := by
      rw [← List.sum_toFinset firstLetter hnd]
    rw [h1, htoFinset, Finset.sum_image (mkWord_injOn hn)]
    have h2 : ∑ S ∈ (Finset.Ico 2 n).powerset, firstLetter (mkWord n S) =
        ∑ S ∈ (Finset.Ico 2 n).powerset, (insert n S).min' (Finset.insert_nonempty n S) := by
      refine Finset.sum_congr rfl fun S _ => firstLetter_mkWord
    rw [h2, sum_min_powerset n hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp [a083329]
  exact ⟨hlen, hsum⟩

lemma main_proof : ∀ n : ℕ, 2 ≤ n → T n 1 = a083329 (n - 1) := by
  intro n hn
  obtain ⟨hlen, hsum⟩ := count_and_sum hn
  have havg : average n 1 = (a083329 (n - 1) : ℚ) / ((2 ^ (n - 2) : ℕ) : ℚ) := by
    rw [average, hlen, hsum]
  have hcop : Nat.Coprime (a083329 (n - 1)) (2 ^ (n - 2)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    cases m with
    | zero => simp [a083329]
    | succ k =>
      simp only [show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 + 2 - 2 = k + 1 by omega,
        a083329]
      refine Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_two_right]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      refine ⟨3 * 2 ^ k - 1, ?_⟩
      rw [pow_succ]
      omega
  have hden_ne : (2 ^ (n - 2) : ℕ) ≠ 0 := pow_ne_zero _ (by decide)
  let q : ℚ :=
    { num := (a083329 (n - 1) : ℤ)
      den := 2 ^ (n - 2)
      den_nz := hden_ne
      reduced := by simpa using hcop }
  have hq : average n 1 = q := by
    rw [havg]
    simpa [q] using q.num_div_den
  rw [T, hq]
  simp [q]

end OMA.S_oeis_a332009

theorem OMA.solution : type_of% @OMA.S_oeis_a332009.main :=
  OMA.S_oeis_a332009.main_proof
