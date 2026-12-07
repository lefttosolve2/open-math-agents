import OMAStatements.S_mo_321935

-- Problem: Minimum number of balanced partitions
-- Upstream: formal-conjectures statements/mo-321935.lean:0 (declaration OMA.S_mo_321935.main)
-- Credit: @Varun2616 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The minimum number of balanced partitions of 2n positive reals is C(2n,n)/2.

Lower bound: the subsets of the positions are split into chains of de Bruijn type, built by adding the
elements in increasing order of weight.  A chain is (Q, R, l): the sets Q together with an initial
segment of the list l.  Q and R are matched elements (|Q| = |R|), and the greedy choice of which pair
to match keeps the signed sum of the matched elements within the largest matched weight on that side.
Hence every chain contains a balanced set, and every n-set lies in exactly one chain.
-/

namespace Mo321935

open Finset

variable {α : Type} [DecidableEq α]

abbrev Chain (α : Type) := Finset α × Finset α × List α

def Mem (T : Finset α) (C : Chain α) : Prop :=
  ∃ i ≤ C.2.2.length, T = C.1 ∪ (C.2.2.take i).toFinset

structure Good (x : α → ℝ) (U : Finset α) (C : Chain α) : Prop where
  nodup : C.2.2.Nodup
  dQR : Disjoint C.1 C.2.1
  dQl : Disjoint C.1 C.2.2.toFinset
  dRl : Disjoint C.2.1 C.2.2.toFinset
  union : C.1 ∪ C.2.1 ∪ C.2.2.toFinset = U
  card : C.1.card = C.2.1.card
  pos : 0 < ∑ i ∈ C.1, x i - ∑ i ∈ C.2.1, x i →
    ∃ q ∈ C.1, ∑ i ∈ C.1, x i - ∑ i ∈ C.2.1, x i ≤ x q
  neg : ∑ i ∈ C.1, x i - ∑ i ∈ C.2.1, x i < 0 →
    ∃ r ∈ C.2.1, -(∑ i ∈ C.1, x i - ∑ i ∈ C.2.1, x i) ≤ x r

structure Step (x : α → ℝ) (U : Finset α) (e : α) (C : Chain α) (L : List (Chain α)) : Prop where
  good : ∀ D ∈ L, Good x (insert e U) D
  up : ∀ T, Mem T C → (∃ D ∈ L, Mem T D) ∧ (∃ D ∈ L, Mem (insert e T) D)
  down : ∀ D ∈ L, ∀ T, Mem T D → Mem (T.erase e) C
  uniq : ∀ D ∈ L, ∀ D' ∈ L, ∀ T, Mem T D → Mem T D' → D = D'

set_option maxHeartbeats 2000000 in
lemma step (x : α → ℝ) (hx : ∀ a, 0 < x a) (U : Finset α) (e : α) (he : e ∉ U)
    (hmax : ∀ u ∈ U, x u ≤ x e) (C : Chain α) (hC : Good x U C) :
    ∃ L, Step x U e C L := by
  obtain ⟨Q, R, l⟩ := C
  obtain ⟨nd, dQR, dQl, dRl, hun, hcard, hpos, hneg⟩ := hC
  dsimp only at nd dQR dQl dRl hun hcard hpos hneg
  have heQ : e ∉ Q := fun h => he (hun ▸ by simp [h])
  have heR : e ∉ R := fun h => he (hun ▸ by simp [h])
  have hel : e ∉ l := fun h => he (hun ▸ by simp [h])
  have heT : ∀ i, e ∉ Q ∪ (l.take i).toFinset := by
    intro i h
    rcases mem_union.1 h with h | h
    · exact heQ h
    · exact hel (List.mem_of_mem_take (List.mem_toFinset.1 h))
  rcases eq_or_ne l [] with rfl | hl
  · refine ⟨[(Q, R, [e])], ?_, ?_, ?_, ?_⟩
    · intro D hD
      rw [List.mem_singleton] at hD
      subst hD
      refine ⟨by simp, dQR, by simpa using heQ, by simpa using heR, ?_, hcard, hpos, hneg⟩
      subst hun
      ext a
      simp
    · intro T ⟨i, hi, hT⟩
      have hT' : T = Q := by simpa using hT
      refine ⟨⟨_, List.mem_singleton_self _, 0, by simp, by simp [hT']⟩,
        ⟨_, List.mem_singleton_self _, 1, by simp, ?_⟩⟩
      ext a
      simp [hT']
    · intro D hD T ⟨i, hi, hT⟩
      rw [List.mem_singleton] at hD
      subst hD
      refine ⟨0, by simp, ?_⟩
      have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi' with rfl | rfl
      · simp at hT
        simp [hT, erase_eq_of_notMem heQ]
      · have : T = insert e Q := by
          rw [hT]
          ext a
          simp
        simp [this, erase_insert heQ]
    · intro D hD D' hD' _ _ _
      rw [List.mem_singleton] at hD hD'
      rw [hD, hD']
  by_cases hm : ∑ i ∈ Q, x i - ∑ i ∈ R, x i ≤ 0
  · obtain ⟨l', f, rfl⟩ : ∃ l' f, l = l' ++ [f] :=
      ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
    have hfl : f ∉ l' := by
      intro h
      exact (List.nodup_append.1 nd).2.2 f h f (by simp) rfl
    have hfQ : f ∉ Q := fun h => disjoint_left.1 dQl h (by simp)
    have hfR : f ∉ R := fun h => disjoint_left.1 dRl h (by simp)
    have hfe : f ≠ e := fun h => hel (by simp [h])
    have hel' : e ∉ l' := fun h => hel (by simp [h])
    have hfU : f ∈ U := hun ▸ by simp
    have hxf := hmax f hfU
    have htake : ∀ i ≤ l'.length, (l' ++ [f]).take i = l'.take i := fun i hi =>
      List.take_append_of_le_length hi
    refine ⟨[(Q, R, (l' ++ [f]) ++ [e]), (insert e Q, insert f R, l')], ?_, ?_, ?_, ?_⟩
    · intro D hD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · refine ⟨?_, dQR, ?_, ?_, ?_, hcard, hpos, hneg⟩
        · dsimp only
          rw [List.nodup_append]
          refine ⟨nd, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          exact fun h => hel (hb ▸ h ▸ ha)
        · dsimp only
          rw [List.toFinset_append, disjoint_union_right]
          exact ⟨dQl, by simpa using heQ⟩
        · dsimp only
          rw [List.toFinset_append, disjoint_union_right]
          exact ⟨dRl, by simpa using heR⟩
        · subst hun
          ext a
          simp
          tauto
      · have hs : ∑ i ∈ insert e Q, x i - ∑ i ∈ insert f R, x i
            = (∑ i ∈ Q, x i - ∑ i ∈ R, x i) + x e - x f := by
          rw [sum_insert heQ, sum_insert hfR]
          ring
        refine ⟨(List.nodup_append.1 nd).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only
          rw [disjoint_insert_left, disjoint_insert_right, mem_insert]
          exact ⟨by rintro (h | h); exacts [hfe h.symm, heR h], hfQ, dQR⟩
        · dsimp only
          rw [disjoint_insert_left]
          refine ⟨by simpa using hel', ?_⟩
          exact dQl.mono_right (by intro a; simp; tauto)
        · dsimp only
          rw [disjoint_insert_left]
          refine ⟨by simpa using hfl, ?_⟩
          exact dRl.mono_right (by intro a; simp; tauto)
        · subst hun
          ext a
          simp
          tauto
        · dsimp only
          rw [card_insert_of_notMem heQ, card_insert_of_notMem hfR, hcard]
        · intro _
          refine ⟨e, mem_insert_self _ _, ?_⟩
          dsimp only
          rw [hs]
          linarith [hx f]
        · intro h
          dsimp only at h ⊢
          rw [hs] at h ⊢
          obtain ⟨r, hr, h'⟩ := hneg (by linarith)
          exact ⟨r, mem_insert_of_mem hr, by linarith⟩
    · intro T ⟨i, hi, hT⟩
      dsimp only at hi hT
      have hlen : (l' ++ [f]).length = l'.length + 1 := by simp
      constructor
      · refine ⟨_, List.mem_cons_self, i, ?_, ?_⟩
        · simp at hi ⊢
          omega
        · dsimp only
          rw [List.take_append_of_le_length hi]
          exact hT
      · by_cases h : i ≤ l'.length
        · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), i, h, ?_⟩
          dsimp only
          rw [hT, htake i h, insert_union]
        · have hi' : i = (l' ++ [f]).length := by omega
          refine ⟨_, List.mem_cons_self, (l' ++ [f] ++ [e]).length, le_rfl, ?_⟩
          dsimp only
          rw [hT, hi', List.take_length, List.take_length]
          ext a
          simp
          tauto
    · intro D hD T ⟨i, hi, hT⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · dsimp only at hi hT
        by_cases h : i ≤ (l' ++ [f]).length
        · rw [List.take_append_of_le_length h] at hT
          refine ⟨i, h, ?_⟩
          rw [hT, erase_eq_of_notMem (heT i)]
        · have hi' : i = (l' ++ [f] ++ [e]).length := by
            simp at hi h ⊢
            omega
          rw [hi', List.take_length] at hT
          have : T = insert e (Q ∪ (l' ++ [f]).toFinset) := by
            rw [hT]
            ext a
            simp
            tauto
          refine ⟨(l' ++ [f]).length, le_rfl, ?_⟩
          dsimp only
          rw [this, List.take_length, erase_insert]
          have := heT (l' ++ [f]).length
          rwa [List.take_length] at this
      · dsimp only at hi hT
        refine ⟨i, by simp; omega, ?_⟩
        dsimp only
        rw [hT, htake i hi, insert_union, erase_insert]
        rw [← htake i hi]
        exact heT i
    · have key : ∀ T, Mem T (Q, R, (l' ++ [f]) ++ [e]) →
          Mem T (insert e Q, insert f R, l') → False := by
        intro T ⟨i, hi, hT⟩ ⟨j, hj, hT'⟩
        dsimp only at hi hT hj hT'
        have h1 : e ∈ T := by simp [hT']
        have h2 : f ∉ T := by
          rw [hT']
          simp only [mem_union, mem_insert, List.mem_toFinset, not_or]
          exact ⟨⟨hfe, hfQ⟩, fun h => hfl (List.mem_of_mem_take h)⟩
        by_cases h : i ≤ (l' ++ [f]).length
        · rw [List.take_append_of_le_length h] at hT
          exact heT i (hT ▸ h1)
        · have hi' : i = (l' ++ [f] ++ [e]).length := by
            simp at hi h ⊢
            omega
          rw [hi', List.take_length] at hT
          exact h2 (by simp [hT])
      intro D hD D' hD' T h h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD hD'
      rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
      exacts [rfl, (key T h h').elim, (key T h' h).elim, rfl]
  · push Not at hm
    obtain ⟨f, l', rfl⟩ : ∃ f l', l = f :: l' := List.exists_cons_of_ne_nil hl
    have hfl : f ∉ l' := (List.nodup_cons.1 nd).1
    have hfQ : f ∉ Q := fun h => disjoint_left.1 dQl h (by simp)
    have hfR : f ∉ R := fun h => disjoint_left.1 dRl h (by simp)
    have hfe : f ≠ e := fun h => hel (by simp [h])
    have hel' : e ∉ l' := fun h => hel (by simp [h])
    have hfU : f ∈ U := hun ▸ by simp
    have hxf := hmax f hfU
    have htake : ∀ i, insert f Q ∪ (l'.take i).toFinset = Q ∪ ((f :: l').take (i + 1)).toFinset := by
      intro i
      rw [List.take_succ_cons, List.toFinset_cons, insert_union, union_insert]
    refine ⟨[(Q, R, e :: f :: l'), (insert f Q, insert e R, l')], ?_, ?_, ?_, ?_⟩
    · intro D hD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · refine ⟨List.nodup_cons.2 ⟨hel, nd⟩, dQR, ?_, ?_, ?_, hcard, hpos, hneg⟩
        · dsimp only
          rw [List.toFinset_cons, disjoint_insert_right]
          exact ⟨heQ, dQl⟩
        · dsimp only
          rw [List.toFinset_cons, disjoint_insert_right]
          exact ⟨heR, dRl⟩
        · subst hun
          ext a
          simp
      · have hs : ∑ i ∈ insert f Q, x i - ∑ i ∈ insert e R, x i
            = (∑ i ∈ Q, x i - ∑ i ∈ R, x i) + x f - x e := by
          rw [sum_insert hfQ, sum_insert heR]
          ring
        refine ⟨(List.nodup_cons.1 nd).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only
          rw [disjoint_insert_left, disjoint_insert_right, mem_insert]
          exact ⟨by rintro (h | h); exacts [hfe h, hfR h], heQ, dQR⟩
        · dsimp only
          rw [disjoint_insert_left]
          refine ⟨by simpa using hfl, ?_⟩
          exact dQl.mono_right (by intro a; simp; tauto)
        · dsimp only
          rw [disjoint_insert_left]
          refine ⟨by simpa using hel', ?_⟩
          exact dRl.mono_right (by intro a; simp; tauto)
        · subst hun
          ext a
          simp
        · dsimp only
          rw [card_insert_of_notMem hfQ, card_insert_of_notMem heR, hcard]
        · intro h
          dsimp only at h ⊢
          rw [hs] at h ⊢
          obtain ⟨q, hq, h'⟩ := hpos hm
          exact ⟨q, mem_insert_of_mem hq, by linarith⟩
        · intro _
          refine ⟨e, mem_insert_self _ _, ?_⟩
          dsimp only
          rw [hs]
          linarith [hx f]
    · intro T ⟨i, hi, hT⟩
      dsimp only at hi hT
      constructor
      · cases i with
        | zero =>
          exact ⟨_, List.mem_cons_self, 0, Nat.zero_le _, by simpa using hT⟩
        | succ j =>
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), j, by simpa using hi, ?_⟩
          dsimp only
          rw [htake]
          exact hT
      · refine ⟨_, List.mem_cons_self, i + 1, by simpa using hi, ?_⟩
        dsimp only
        rw [hT, List.take_succ_cons, List.toFinset_cons, union_insert]
    · intro D hD T ⟨i, hi, hT⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · dsimp only at hi hT
        cases i with
        | zero =>
          have : T = Q := by simpa using hT
          exact ⟨0, Nat.zero_le _, by simp [this, erase_eq_of_notMem heQ]⟩
        | succ j =>
          rw [List.take_succ_cons, List.toFinset_cons, union_insert] at hT
          refine ⟨j, by simpa using hi, ?_⟩
          rw [hT, erase_insert (heT j)]
      · dsimp only at hi hT
        rw [htake] at hT
        refine ⟨i + 1, by simpa using hi, ?_⟩
        rw [hT, erase_eq_of_notMem (heT _)]
    · have key : ∀ T, Mem T (Q, R, e :: f :: l') → Mem T (insert f Q, insert e R, l') → False := by
        intro T ⟨i, hi, hT⟩ ⟨j, hj, hT'⟩
        dsimp only at hi hT hj hT'
        have h1 : f ∈ T := by simp [hT']
        have h2 : e ∉ T := by
          rw [hT', htake]
          exact heT _
        cases i with
        | zero =>
          have : T = Q := by simpa using hT
          exact hfQ (this ▸ h1)
        | succ k => exact h2 (by rw [hT, List.take_succ_cons]; simp)
      intro D hD D' hD' T h h'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD hD'
      rcases hD with rfl | rfl <;> rcases hD' with rfl | rfl
      exacts [rfl, (key T h h').elim, (key T h' h).elim, rfl]

lemma decomposition (x : α → ℝ) (hx : ∀ a, 0 < x a) (U : Finset α) :
    ∃ F : Set (Chain α), (∀ C ∈ F, Good x U C) ∧ (∀ T ⊆ U, ∃ C ∈ F, Mem T C) ∧
      (∀ C ∈ F, ∀ C' ∈ F, ∀ T, Mem T C → Mem T C' → C = C') := by
  induction U using Finset.induction_on_max_value x with
  | empty =>
    refine ⟨{(∅, ∅, [])}, ?_, ?_, ?_⟩
    · intro C hC
      rw [Set.mem_singleton_iff] at hC
      subst hC
      exact ⟨List.nodup_nil, by simp, by simp, by simp, by simp, rfl, by simp, by simp⟩
    · intro T hT
      exact ⟨_, rfl, 0, Nat.zero_le _, by simpa using subset_empty.1 hT⟩
    · intro C hC C' hC' _ _ _
      rw [Set.mem_singleton_iff] at hC hC'
      rw [hC, hC']
  | insert e U he hmax ih =>
    obtain ⟨F, hg, hcov, huniq⟩ := ih
    have h : ∀ C, ∃ L, C ∈ F → Step x U e C L := by
      intro C
      by_cases hC : C ∈ F
      · obtain ⟨L, hL⟩ := step x hx U e he hmax C (hg C hC)
        exact ⟨L, fun _ => hL⟩
      · exact ⟨[], fun h => absurd h hC⟩
    choose L hL using h
    refine ⟨{D | ∃ C ∈ F, D ∈ L C}, ?_, ?_, ?_⟩
    · rintro D ⟨C, hC, hD⟩
      exact (hL C hC).good D hD
    · intro T hT
      have hT' : T.erase e ⊆ U := by
        intro a ha
        rw [mem_erase] at ha
        exact (mem_insert.1 (hT ha.2)).resolve_left ha.1
      obtain ⟨C, hC, hm⟩ := hcov _ hT'
      by_cases heT : e ∈ T
      · obtain ⟨D, hD, hm'⟩ := ((hL C hC).up _ hm).2
        rw [insert_erase heT] at hm'
        exact ⟨D, ⟨C, hC, hD⟩, hm'⟩
      · obtain ⟨D, hD, hm'⟩ := ((hL C hC).up _ hm).1
        rw [erase_eq_of_notMem heT] at hm'
        exact ⟨D, ⟨C, hC, hD⟩, hm'⟩
    · rintro D ⟨C, hC, hD⟩ D' ⟨C', hC', hD'⟩ T h1 h2
      have : C = C' := huniq C hC C' hC' _ ((hL C hC).down D hD T h1) ((hL C' hC').down D' hD' T h2)
      subst this
      exact (hL C hC).uniq D hD D' hD' T h1 h2

lemma card_mem {x : α → ℝ} {U : Finset α} {C : Chain α} (hC : Good x U C) {i : ℕ}
    (hi : i ≤ C.2.2.length) : (C.1 ∪ (C.2.2.take i).toFinset).card = C.1.card + i := by
  rw [card_union_of_disjoint, List.toFinset_card_of_nodup (hC.nodup.sublist (List.take_sublist _ _)),
    List.length_take, min_eq_left hi]
  exact hC.dQl.mono_right (fun a ha =>
    List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 ha)))

variable [Fintype α]

def Low (x : α → ℝ) (A : Finset α) : Prop :=
  ∑ i ∈ A, x i - ∑ i ∈ Aᶜ, x i ≤ 0 ∨ ∃ a ∈ A, ∑ i ∈ A, x i - ∑ i ∈ Aᶜ, x i ≤ x a

def High (x : α → ℝ) (A : Finset α) : Prop :=
  ∑ i ∈ Aᶜ, x i - ∑ i ∈ A, x i ≤ 0 ∨ ∃ a ∈ Aᶜ, ∑ i ∈ Aᶜ, x i - ∑ i ∈ A, x i ≤ x a

lemma exists_balanced (x : α → ℝ) (hx : ∀ a, 0 < x a) (C : Chain α) (hC : Good x univ C) :
    ∃ B, Mem B C ∧ Low x B ∧ High x B := by
  classical
  obtain ⟨Q, R, l⟩ := C
  obtain ⟨nd, dQR, dQl, dRl, hun, hcard, hpos, hneg⟩ := hC
  dsimp only at nd dQR dQl dRl hun hcard hpos hneg
  set A : ℕ → Finset α := fun i => Q ∪ (l.take i).toFinset with hA
  have hAl : A l.length = Q ∪ l.toFinset := by simp [hA]
  have hA0 : A 0 = Q := by simp [hA]
  have hcompl : (Q ∪ l.toFinset)ᶜ = R := by
    ext a
    have := (Finset.ext_iff.1 hun a).2 (mem_univ a)
    rw [mem_union, mem_union] at this
    rw [mem_compl, mem_union]
    constructor
    · intro h
      tauto
    · rintro h (h' | h')
      exacts [disjoint_left.1 dQR h' h, disjoint_left.1 dRl h h']
  have htot : ∀ B : Finset α, ∑ i ∈ Bᶜ, x i
      = ∑ i ∈ Q, x i + ∑ i ∈ R, x i + ∑ i ∈ l.toFinset, x i - ∑ i ∈ B, x i := by
    intro B
    have h1 := sum_compl_add_sum B x
    have h2 : ∑ i, x i = ∑ i ∈ Q, x i + ∑ i ∈ R, x i + ∑ i ∈ l.toFinset, x i := by
      rw [← hun, sum_union (disjoint_union_left.2 ⟨dQl, dRl⟩), sum_union dQR]
    linarith
  have hstep : ∀ i, (hi : i < l.length) →
      l[i] ∉ A i ∧ A (i + 1) = insert l[i] (A i) := by
    intro i hi
    constructor
    · intro h
      rcases mem_union.1 h with h | h
      · exact disjoint_left.1 dQl h (List.mem_toFinset.2 (List.getElem_mem hi))
      · rw [List.mem_toFinset, List.mem_take_iff_getElem] at h
        obtain ⟨j, hj, h⟩ := h
        have := (nd.getElem_inj_iff).1 h
        omega
    · simp only [hA]
      rw [List.take_succ_eq_append_getElem hi, List.toFinset_append]
      ext a
      simp
  have hl0 : 0 ≤ ∑ i ∈ l.toFinset, x i := sum_nonneg fun i _ => (hx i).le
  have htop : High x (A l.length) := by
    rw [hAl]
    unfold High
    rw [hcompl, sum_union dQl]
    rcases le_or_gt (∑ i ∈ R, x i - (∑ i ∈ Q, x i + ∑ i ∈ l.toFinset, x i)) 0 with h | h
    · exact Or.inl h
    · obtain ⟨r, hr, h'⟩ := hneg (by linarith)
      exact Or.inr ⟨r, hr, by linarith⟩
  have hbot : Low x (A 0) := by
    rw [hA0]
    unfold Low
    rw [htot Q]
    rcases le_or_gt (∑ i ∈ Q, x i - (∑ i ∈ Q, x i + ∑ i ∈ R, x i + ∑ i ∈ l.toFinset, x i
        - ∑ i ∈ Q, x i)) 0 with h | h
    · exact Or.inl h
    · obtain ⟨q, hq, h'⟩ := hpos (by linarith)
      exact Or.inr ⟨q, hq, by linarith⟩
  have hex : ∃ i, High x (A i) := ⟨_, htop⟩
  have hle : Nat.find hex ≤ l.length := Nat.find_min' hex htop
  refine ⟨A (Nat.find hex), ⟨Nat.find hex, hle, rfl⟩, ?_, Nat.find_spec hex⟩
  rcases hf : Nat.find hex with _ | j
  · exact hbot
  have hj : j < l.length := by omega
  have hn : ¬ High x (A j) := Nat.find_min hex (by omega)
  obtain ⟨hnot, heq⟩ := hstep j hj
  unfold High at hn
  push Not at hn
  have h1 := hn.2 l[j] (mem_compl.2 hnot)
  refine Or.inr ⟨l[j], heq ▸ mem_insert_self _ _, ?_⟩
  rw [htot (A (j + 1)), heq, sum_insert hnot]
  rw [htot (A j)] at h1
  linarith

lemma balanced_of (x : α → ℝ) (hx : ∀ a, 0 < x a) (hα : 1 < Fintype.card α) (A : Finset α)
    (hlow : Low x A) (hhigh : High x A) :
    ∃ (hA : A.Nonempty) (hB : Aᶜ.Nonempty),
      ∑ i ∈ Aᶜ, x i - Aᶜ.sup' hB x ≤ ∑ i ∈ A, x i ∧
      ∑ i ∈ A, x i - A.sup' hA x ≤ ∑ i ∈ Aᶜ, x i := by
  have hbig : ∀ a : α, x a < ∑ i, x i := by
    intro a
    obtain ⟨b, hb⟩ := Fintype.exists_ne_of_one_lt_card hα a
    exact single_lt_sum hb (mem_univ a) (mem_univ b) (hx b) (fun k _ _ => (hx k).le)
  have hpos : 0 < ∑ i, x i := by
    obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
    exact lt_trans (hx a) (hbig a)
  have hA : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    unfold High at hhigh
    rw [compl_empty, sum_empty, sub_zero] at hhigh
    rcases hhigh with h | ⟨a, _, h⟩
    · linarith
    · linarith [hbig a]
  have hB : Aᶜ.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have hu : A = univ := by
      rw [← compl_compl A, h0, compl_empty]
    unfold Low at hlow
    rw [h0, sum_empty, sub_zero, hu] at hlow
    rcases hlow with h | ⟨a, _, h⟩
    · linarith
    · linarith [hbig a]
  refine ⟨hA, hB, ?_, ?_⟩
  · rcases hhigh with h | ⟨a, ha, h⟩
    · obtain ⟨b, hb⟩ := hB
      have := le_sup' x hb
      linarith [hx b]
    · have := le_sup' x ha
      linarith
  · rcases hlow with h | ⟨a, ha, h⟩
    · obtain ⟨b, hb⟩ := hA
      have := le_sup' x hb
      linarith [hx b]
    · have := le_sup' x ha
      linarith

open OMA.S_mo_321935

lemma isBalanced_compl {m : ℕ} (x : Fin m → ℝ) (A : Finset (Fin m)) (h : IsBalanced x A) :
    IsBalanced x Aᶜ := by
  obtain ⟨hA, hB, h1, h2⟩ := h
  unfold IsBalanced
  rw [compl_compl]
  exact ⟨hB, hA, h2, h1⟩

lemma two_mul_card {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (S : Finset (Finset (Fin m)))
    (hS : ∀ A, A ∈ S ↔ IsBalanced x A) :
    2 * (balancedPartitions x).card = S.card := by
  classical
  have h : balancedPartitions x = S.image fun A => {A, Aᶜ} := by
    unfold balancedPartitions
    congr 1
    ext A
    simp [hS]
  rw [h, card_eq_sum_card_image (fun A : Finset (Fin m) => ({A, Aᶜ} : Finset (Finset (Fin m)))) S,
    mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨A, hA, rfl⟩ := mem_image.1 hb
  have hA' : Aᶜ ∈ S := (hS _).2 (isBalanced_compl x A ((hS _).1 hA))
  have hne : A ≠ Aᶜ := by
    intro h
    have i : Fin m := ⟨0, hm⟩
    have := Finset.ext_iff.1 h i
    rw [mem_compl] at this
    tauto
  have hfib : S.filter (fun B => ({B, Bᶜ} : Finset (Finset (Fin m))) = {A, Aᶜ}) = {A, Aᶜ} := by
    ext B
    rw [mem_filter]
    constructor
    · rintro ⟨_, hB⟩
      rw [← hB]
      exact mem_insert_self _ _
    · intro hB
      rw [mem_insert, mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact ⟨hA, rfl⟩
      · exact ⟨hA', by rw [compl_compl, pair_comm]⟩
  rw [hfib, card_pair hne]

end Mo321935

open Finset Mo321935 OMA.S_mo_321935

theorem OMA.solution : type_of% @OMA.S_mo_321935.main := by
  classical
  intro n hn
  have h0 : 0 < 2 * n := by omega
  have heven : 2 * ((2 * n).choose n / 2) = (2 * n).choose n :=
    Nat.mul_div_cancel' (Nat.two_dvd_centralBinom_of_one_le hn)
  constructor
  · refine ⟨fun _ => 1, fun _ => one_pos, ?_⟩
    have hS : ∀ A : Finset (Fin (2 * n)),
        A ∈ univ.powersetCard n ↔ IsBalanced (fun _ => (1 : ℝ)) A := by
      intro A
      have hc : A.card + Aᶜ.card = 2 * n := by
        rw [card_add_card_compl, Fintype.card_fin]
      rw [mem_powersetCard]
      unfold IsBalanced
      constructor
      · rintro ⟨_, h⟩
        have h' : Aᶜ.card = n := by omega
        have hA : A.Nonempty := card_pos.1 (by omega)
        have hB : Aᶜ.Nonempty := card_pos.1 (by omega)
        refine ⟨hA, hB, ?_⟩
        simp [h, h']
      · rintro ⟨hA, hB, h1, h2⟩
        refine ⟨subset_univ _, ?_⟩
        simp only [sup'_const, sum_const, nsmul_eq_mul, mul_one] at h1 h2
        have e1 : Aᶜ.card ≤ A.card + 1 := by
          have : (Aᶜ.card : ℝ) ≤ A.card + 1 := by linarith
          exact_mod_cast this
        have e2 : A.card ≤ Aᶜ.card + 1 := by
          have : (A.card : ℝ) ≤ Aᶜ.card + 1 := by linarith
          exact_mod_cast this
        omega
    have := two_mul_card h0 _ _ hS
    rw [card_powersetCard, card_univ, Fintype.card_fin] at this
    omega
  · rintro k ⟨x, hx, rfl⟩
    have hS : ∀ A : Finset (Fin (2 * n)), A ∈ univ.filter (IsBalanced x) ↔ IsBalanced x A := by
      intro A
      simp
    have h2 := two_mul_card h0 x _ hS
    obtain ⟨F, hg, hcov, huniq⟩ := decomposition x hx (univ : Finset (Fin (2 * n)))
    choose C hC hmem using fun T : Finset (Fin (2 * n)) => hcov T (subset_univ _)
    choose B hB hlow hhigh using fun T => exists_balanced x hx (C T) (hg _ (hC T))
    have hle : (univ.powersetCard n : Finset (Finset (Fin (2 * n)))).card
        ≤ (univ.filter (IsBalanced x)).card := by
      refine card_le_card_of_injOn B ?_ ?_
      · intro T _
        rw [mem_coe, hS]
        exact balanced_of x hx (by rw [Fintype.card_fin]; omega) _ (hlow T) (hhigh T)
      · intro T1 h1 T2 h2 h
        rw [mem_coe, mem_powersetCard] at h1 h2
        have hCC : C T1 = C T2 :=
          huniq _ (hC T1) _ (hC T2) (B T1) (hB T1) (h ▸ hB T2)
        obtain ⟨i, hi, e1⟩ := hmem T1
        have m2 := hmem T2
        rw [← hCC] at m2
        obtain ⟨j, hj, e2⟩ := m2
        have c1 := card_mem (hg _ (hC T1)) hi
        have c2 := card_mem (hg _ (hC T1)) hj
        rw [← e1, h1.2] at c1
        rw [← e2, h2.2] at c2
        have : i = j := by omega
        rw [e1, e2, this]
    rw [card_powersetCard, card_univ, Fintype.card_fin] at hle
    omega
