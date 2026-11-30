import OMAStatements.S_mo_66390
import Mathlib.Data.Nat.Pairing

namespace OMA.P_mo_66390

open Set OMA.S_mo_66390

private lemma isSigma_closure {α : Type*} [TopologicalSpace α] :
    ∀ k : ℕ,
      IsSigma k (∅ : Set α) ∧
      IsSigma k (Set.univ : Set α) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∪ t)) ∧
      (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t))
  | 0 => ⟨isOpen_empty, isOpen_univ, fun _ _ hs ht => hs.union ht, fun _ _ hs ht => hs.inter ht⟩
  | k + 1 => by
    obtain ⟨hE, hU, hUnion, hInter⟩ := isSigma_closure (α := α) k
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨fun _ => ∅, fun _ => by simpa using hU, by simp⟩
    · refine ⟨fun _ => Set.univ, fun _ => by simpa using hE, by ext; simp⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun n => if n % 2 = 0 then A (n / 2) else B (n / 2), ?_, ?_⟩
      · intro n
        by_cases h : n % 2 = 0 <;> simp [h, hA, hB]
      · ext x
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
          · exact ⟨2 * i, by simp [hi]⟩
          · exact ⟨2 * i + 1, by
              have hdiv : (2 * i + 1) / 2 = i := by omega
              simp [hdiv, hi]⟩
        · rintro ⟨n, hn⟩
          by_cases h : n % 2 = 0
          · left; simp [h] at hn; exact ⟨n / 2, hn⟩
          · right; simp [h] at hn; exact ⟨n / 2, hn⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun n => A (Nat.unpair n).1 ∩ B (Nat.unpair n).2, ?_, ?_⟩
      · intro n
        rw [compl_inter]
        exact hUnion _ _ (hA _) (hB _)
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          exact ⟨Nat.pair i j, by simp [Nat.unpair_pair, hi, hj]⟩
        · rintro ⟨n, h1, h2⟩
          exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩

private lemma isDelta_empty {α : Type*} [TopologicalSpace α] (n : ℕ) :
    IsDelta n (∅ : Set α) := by
  obtain ⟨hE, hU, _, _⟩ := isSigma_closure (α := α) (n - 1)
  exact ⟨hE, by simpa using hU⟩

private lemma isDelta_univ {α : Type*} [TopologicalSpace α] (n : ℕ) :
    IsDelta n (Set.univ : Set α) := by
  obtain ⟨hE, hU, _, _⟩ := isSigma_closure (α := α) (n - 1)
  exact ⟨hU, by simpa using hE⟩

private lemma isDelta_union {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) := by
  obtain ⟨_, _, hUnion, hInter⟩ := isSigma_closure (α := α) (n - 1)
  exact ⟨hUnion _ _ hs.1 ht.1, by rw [compl_union]; exact hInter _ _ hs.2 ht.2⟩

private lemma isDelta_inter {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∩ t) := by
  obtain ⟨_, _, hUnion, hInter⟩ := isSigma_closure (α := α) (n - 1)
  exact ⟨hInter _ _ hs.1 ht.1, by rw [compl_inter]; exact hUnion _ _ hs.2 ht.2⟩

private def bUnion {α : Type*} (F : ℕ → Set α) : ℕ → Set α
  | 0 => ∅
  | m + 1 => bUnion F m ∪ F m

private def bInter {α : Type*} (F : ℕ → Set α) : ℕ → Set α
  | 0 => Set.univ
  | m + 1 => bInter F m ∩ F m

private lemma mem_bUnion {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ bUnion F m ↔ ∃ i < m, x ∈ F i := by
  induction m with
  | zero => simp [bUnion]
  | succ m ih =>
    simp only [bUnion, mem_union, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
      · exact ⟨m, Nat.lt_succ_self m, hx⟩
    · rintro ⟨i, hi, hx⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, hx⟩
      · exact Or.inr hx

private lemma mem_bInter {α : Type*} {F : ℕ → Set α} {m : ℕ} {x : α} :
    x ∈ bInter F m ↔ ∀ i < m, x ∈ F i := by
  induction m with
  | zero => simp [bInter]
  | succ m ih =>
    simp only [bInter, mem_inter_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m (Nat.lt_succ_self m)⟩

private lemma isDelta_bUnion {α : Type*} [TopologicalSpace α] {n : ℕ} {F : ℕ → Set α}
    (hF : ∀ i, IsDelta n (F i)) : ∀ m, IsDelta n (bUnion F m)
  | 0 => isDelta_empty n
  | m + 1 => isDelta_union (isDelta_bUnion hF m) (hF m)

private lemma isDelta_bInter {α : Type*} [TopologicalSpace α] {n : ℕ} {F : ℕ → Set α}
    (hF : ∀ i, IsDelta n (F i)) : ∀ m, IsDelta n (bInter F m)
  | 0 => isDelta_univ n
  | m + 1 => isDelta_inter (isDelta_bInter hF m) (hF m)

private lemma exists_bound_lt {P : ℕ → ℕ → Prop} :
    ∀ m : ℕ, (∀ k < m, ∃ j, P k j) → ∃ N : ℕ, ∀ k < m, ∃ j < N, P k j
  | 0, _ => ⟨0, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
  | m + 1, h => by
    obtain ⟨N₁, hN₁⟩ := exists_bound_lt m (fun k hk => h k (Nat.lt_succ_of_lt hk))
    obtain ⟨j₀, hj₀⟩ := h m (Nat.lt_succ_self m)
    refine ⟨max N₁ (j₀ + 1), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · obtain ⟨j, hj, hp⟩ := hN₁ k hlt
      exact ⟨j, lt_of_lt_of_le hj (le_max_left _ _), hp⟩
    · exact ⟨j₀, lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_right _ _), hj₀⟩

end OMA.P_mo_66390

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n _hn S X Y hX hY hSX hSY
  let C : ℕ → Set (ℕ → ℕ) := fun m =>
    OMA.P_mo_66390.bUnion (fun i =>
      OMA.P_mo_66390.bInter (X i) m ∩
      OMA.P_mo_66390.bInter (fun k => OMA.P_mo_66390.bUnion (Y k) m) i) m
  have hC_delta : ∀ m, OMA.S_mo_66390.IsDelta n (C m) := fun m =>
    OMA.P_mo_66390.isDelta_bUnion (fun i =>
      OMA.P_mo_66390.isDelta_inter
        (OMA.P_mo_66390.isDelta_bInter (hX i) m)
        (OMA.P_mo_66390.isDelta_bInter (fun k => OMA.P_mo_66390.isDelta_bUnion (hY k) m) i)) m
  refine ⟨fun i j => C (i + j), fun i j => hC_delta (i + j), ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      have hxX : x ∈ ⋃ i, ⋂ j, X i j := hSX ▸ hx
      have hxY : x ∈ ⋂ i, ⋃ j, Y i j := hSY ▸ hx
      simp only [Set.mem_iUnion, Set.mem_iInter] at hxX hxY
      obtain ⟨i₀, hi₀⟩ := hxX
      obtain ⟨N, hN⟩ := OMA.P_mo_66390.exists_bound_lt i₀ (fun k _ => hxY k)
      rw [Set.mem_iUnion]
      refine ⟨max (i₀ + 1) N, ?_⟩
      rw [Set.mem_iInter]
      intro j
      change x ∈ C (max (i₀ + 1) N + j)
      rw [OMA.P_mo_66390.mem_bUnion]
      refine ⟨i₀, by omega, ?_, ?_⟩
      · rw [OMA.P_mo_66390.mem_bInter]
        intro j' _
        exact hi₀ j'
      · rw [OMA.P_mo_66390.mem_bInter]
        intro k hk
        rw [OMA.P_mo_66390.mem_bUnion]
        obtain ⟨j', hj', hxj'⟩ := hN k hk
        exact ⟨j', by omega, hxj'⟩
    · intro hx
      by_contra hxS
      have hxX : x ∉ ⋃ i, ⋂ j, X i j := hSX ▸ hxS
      have hxY : x ∉ ⋂ i, ⋃ j, Y i j := hSY ▸ hxS
      simp only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] at hxX hxY
      obtain ⟨k₀, hk₀⟩ := hxY
      obtain ⟨N, hN⟩ := OMA.P_mo_66390.exists_bound_lt (k₀ + 1) (fun i _ => hxX i)
      rw [Set.mem_iUnion] at hx
      obtain ⟨m₀, hm₀⟩ := hx
      rw [Set.mem_iInter] at hm₀
      have hmem : x ∈ C (m₀ + N) := hm₀ N
      rw [OMA.P_mo_66390.mem_bUnion] at hmem
      obtain ⟨i, _, h1, h2⟩ := hmem
      by_cases hik : i ≤ k₀
      · obtain ⟨j', hj', hxj'⟩ := hN i (Nat.lt_succ_of_le hik)
        rw [OMA.P_mo_66390.mem_bInter] at h1
        exact hxj' (h1 j' (by omega))
      · rw [OMA.P_mo_66390.mem_bInter] at h2
        have h2k := h2 k₀ (by omega)
        rw [OMA.P_mo_66390.mem_bUnion] at h2k
        obtain ⟨j', _, hxj'⟩ := h2k
        exact hk₀ j' hxj'
  · ext x
    constructor
    · intro hx
      have hxX : x ∈ ⋃ i, ⋂ j, X i j := hSX ▸ hx
      have hxY : x ∈ ⋂ i, ⋃ j, Y i j := hSY ▸ hx
      simp only [Set.mem_iUnion, Set.mem_iInter] at hxX hxY
      obtain ⟨i₀, hi₀⟩ := hxX
      obtain ⟨N, hN⟩ := OMA.P_mo_66390.exists_bound_lt i₀ (fun k _ => hxY k)
      rw [Set.mem_iInter]
      intro m
      rw [Set.mem_iUnion]
      refine ⟨max (i₀ + 1) N, ?_⟩
      change x ∈ C (m + max (i₀ + 1) N)
      rw [OMA.P_mo_66390.mem_bUnion]
      refine ⟨i₀, by omega, ?_, ?_⟩
      · rw [OMA.P_mo_66390.mem_bInter]
        intro j' _
        exact hi₀ j'
      · rw [OMA.P_mo_66390.mem_bInter]
        intro k hk
        rw [OMA.P_mo_66390.mem_bUnion]
        obtain ⟨j', hj', hxj'⟩ := hN k hk
        exact ⟨j', by omega, hxj'⟩
    · intro hx
      by_contra hxS
      have hxX : x ∉ ⋃ i, ⋂ j, X i j := hSX ▸ hxS
      have hxY : x ∉ ⋂ i, ⋃ j, Y i j := hSY ▸ hxS
      simp only [Set.mem_iUnion, Set.mem_iInter, not_exists, not_forall] at hxX hxY
      obtain ⟨k₀, hk₀⟩ := hxY
      obtain ⟨N, hN⟩ := OMA.P_mo_66390.exists_bound_lt (k₀ + 1) (fun i _ => hxX i)
      rw [Set.mem_iInter] at hx
      obtain ⟨j, hmem⟩ := Set.mem_iUnion.mp (hx N)
      change x ∈ C (N + j) at hmem
      rw [OMA.P_mo_66390.mem_bUnion] at hmem
      obtain ⟨i, _, h1, h2⟩ := hmem
      by_cases hik : i ≤ k₀
      · obtain ⟨j', hj', hxj'⟩ := hN i (Nat.lt_succ_of_le hik)
        rw [OMA.P_mo_66390.mem_bInter] at h1
        exact hxj' (h1 j' (by omega))
      · rw [OMA.P_mo_66390.mem_bInter] at h2
        have h2k := h2 k₀ (by omega)
        rw [OMA.P_mo_66390.mem_bUnion] at h2k
        obtain ⟨j', _, hxj'⟩ := h2k
        exact hk₀ j' hxj'
