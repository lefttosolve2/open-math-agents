import OMAStatements.S_mo_66390

namespace OMA.X_mo_66390

open Set OMA.S_mo_66390

variable {α : Type*} [TopologicalSpace α]

lemma sigma_univ_empty : ∀ k : ℕ, IsSigma k (univ : Set α) ∧ IsSigma k (∅ : Set α) := by
  intro k
  induction k with
  | zero => exact ⟨isOpen_univ, isOpen_empty⟩
  | succ k ih =>
    refine ⟨⟨fun _ => univ, fun _ => by rw [compl_univ]; exact ih.2, by rw [iUnion_const]⟩,
      ⟨fun _ => ∅, fun _ => by rw [compl_empty]; exact ih.1, by rw [iUnion_const]⟩⟩

lemma sigma_inter_union : ∀ k : ℕ, ∀ s t : Set α, IsSigma k s → IsSigma k t →
    IsSigma k (s ∩ t) ∧ IsSigma k (s ∪ t) := by
  intro k
  induction k with
  | zero => intro s t hs ht; exact ⟨hs.inter ht, hs.union ht⟩
  | succ k ih =>
    intro s t hs ht
    obtain ⟨A, hA, rfl⟩ := hs
    obtain ⟨B, hB, rfl⟩ := ht
    constructor
    · refine ⟨fun m => A (Nat.unpair m).1 ∩ B (Nat.unpair m).2, fun m => ?_, ?_⟩
      · rw [compl_inter]
        exact (ih _ _ (hA _) (hB _)).2
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          exact ⟨Nat.pair i j, by rw [Nat.unpair_pair]; exact hi, by rw [Nat.unpair_pair]; exact hj⟩
        · rintro ⟨m, h1, h2⟩
          exact ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    · refine ⟨fun m => A m ∪ B m, fun m => ?_, ?_⟩
      · rw [compl_union]
        exact (ih _ _ (hA m) (hB m)).1
      · rw [iUnion_union_distrib]

lemma delta_inter {n : ℕ} {s t : Set α} (hs : IsDelta n s) (ht : IsDelta n t) :
    IsDelta n (s ∩ t) :=
  ⟨(sigma_inter_union _ _ _ hs.1 ht.1).1, by
    rw [compl_inter]; exact (sigma_inter_union _ _ _ hs.2 ht.2).2⟩

lemma delta_union {n : ℕ} {s t : Set α} (hs : IsDelta n s) (ht : IsDelta n t) :
    IsDelta n (s ∪ t) :=
  ⟨(sigma_inter_union _ _ _ hs.1 ht.1).2, by
    rw [compl_union]; exact (sigma_inter_union _ _ _ hs.2 ht.2).1⟩

lemma delta_univ (n : ℕ) : IsDelta n (univ : Set α) :=
  ⟨(sigma_univ_empty _).1, by rw [compl_univ]; exact (sigma_univ_empty _).2⟩

lemma delta_empty (n : ℕ) : IsDelta n (∅ : Set α) :=
  ⟨(sigma_univ_empty _).2, by rw [compl_empty]; exact (sigma_univ_empty _).1⟩

lemma delta_biInter {n : ℕ} (s : Finset ℕ) (f : ℕ → Set α) (h : ∀ j ∈ s, IsDelta n (f j)) :
    IsDelta n (⋂ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]; exact delta_univ n
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact delta_inter (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma delta_biUnion {n : ℕ} (s : Finset ℕ) (f : ℕ → Set α) (h : ∀ j ∈ s, IsDelta n (f j)) :
    IsDelta n (⋃ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]; exact delta_empty n
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact delta_union (h a (Finset.mem_insert_self a s))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- The finite approximation: some `i ≤ k` lies in the first `k + 1` sets of row `i` of `X`,
and every row `i' ≤ i` of `Y` already meets the point among its first `k + 1` sets. -/
def C (X Y : ℕ → ℕ → Set α) (k : ℕ) : Set α :=
  ⋃ i ∈ Finset.range (k + 1),
    ((⋂ j ∈ Finset.range (k + 1), X i j) ∩ ⋂ i' ∈ Finset.range (i + 1),
      ⋃ j ∈ Finset.range (k + 1), Y i' j)

lemma mem_C {X Y : ℕ → ℕ → Set α} {k : ℕ} {x : α} :
    x ∈ C X Y k ↔ ∃ i ≤ k, (∀ j ≤ k, x ∈ X i j) ∧ ∀ i' ≤ i, ∃ j ≤ k, x ∈ Y i' j := by
  simp only [C, mem_iUnion, mem_iInter, mem_inter_iff, Finset.mem_range, Nat.lt_succ_iff,
    exists_prop]

lemma eventually_in {X Y : ℕ → ℕ → Set α} {x : α} (hA : ∃ i, ∀ j, x ∈ X i j)
    (hB : ∀ i, ∃ j, x ∈ Y i j) : ∃ K, ∀ k, K ≤ k → x ∈ C X Y k := by
  classical
  obtain ⟨i0, hi0⟩ := hA
  choose g hg using hB
  refine ⟨i0 + (Finset.range (i0 + 1)).sup g, fun k hk => mem_C.2 ⟨i0, by omega,
    fun j _ => hi0 j, fun i' hi' => ⟨g i', ?_, hg i'⟩⟩⟩
  exact le_trans (Finset.le_sup (f := g) (Finset.mem_range.2 (Nat.lt_succ_of_le hi')))
    (le_trans (Nat.le_add_left _ _) hk)

lemma eventually_out {X Y : ℕ → ℕ → Set α} {x : α} (hA : ∀ i, ∃ j, x ∉ X i j)
    (hB : ∃ i, ∀ j, x ∉ Y i j) : ∃ K, ∀ k, K ≤ k → x ∉ C X Y k := by
  classical
  obtain ⟨i1, hi1⟩ := hB
  choose g hg using hA
  refine ⟨(Finset.range i1).sup g, fun k hk hx => ?_⟩
  obtain ⟨i, hik, hX, hY⟩ := mem_C.1 hx
  by_cases hii : i1 ≤ i
  · obtain ⟨j, -, hj⟩ := hY i1 hii
    exact hi1 j hj
  · exact hg i (hX (g i) (le_trans (Finset.le_sup (f := g) (Finset.mem_range.2 (lt_of_not_ge hii))) hk))

end OMA.X_mo_66390

open Set OMA.X_mo_66390 in
theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n hn S X Y hX hY hS1 hS2
  refine ⟨fun i j => C X Y (i + j), fun i j => ?_, ?_, ?_⟩
  · refine delta_biUnion _ _ (fun i' _ => delta_inter (delta_biInter _ _ (fun j _ => hX _ _))
      (delta_biInter _ _ (fun i'' _ => delta_biUnion _ _ (fun j _ => hY _ _))))
  · have inS : ∀ x, x ∈ S → (∃ i, ∀ j, x ∈ X i j) ∧ ∀ i, ∃ j, x ∈ Y i j := by
      intro x hx
      constructor
      · rw [hS1] at hx; simpa only [mem_iUnion, mem_iInter] using hx
      · rw [hS2] at hx; simpa only [mem_iInter, mem_iUnion] using hx
    have notS : ∀ x, x ∉ S → (∀ i, ∃ j, x ∉ X i j) ∧ ∃ i, ∀ j, x ∉ Y i j := by
      intro x hx
      constructor
      · rw [hS1] at hx; simpa only [mem_iUnion, mem_iInter, not_exists, not_forall] using hx
      · rw [hS2] at hx; simpa only [mem_iInter, mem_iUnion, not_exists, not_forall] using hx
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro hx
      obtain ⟨K, hK⟩ := eventually_in (inS x hx).1 (inS x hx).2
      exact ⟨K, fun j => hK _ (by omega)⟩
    · rintro ⟨i, hi⟩
      by_contra hx
      obtain ⟨K, hK⟩ := eventually_out (notS x hx).1 (notS x hx).2
      exact hK (i + K) (by omega) (hi K)
  · have inS : ∀ x, x ∈ S → (∃ i, ∀ j, x ∈ X i j) ∧ ∀ i, ∃ j, x ∈ Y i j := by
      intro x hx
      constructor
      · rw [hS1] at hx; simpa only [mem_iUnion, mem_iInter] using hx
      · rw [hS2] at hx; simpa only [mem_iInter, mem_iUnion] using hx
    have notS : ∀ x, x ∉ S → (∀ i, ∃ j, x ∉ X i j) ∧ ∃ i, ∀ j, x ∉ Y i j := by
      intro x hx
      constructor
      · rw [hS1] at hx; simpa only [mem_iUnion, mem_iInter, not_exists, not_forall] using hx
      · rw [hS2] at hx; simpa only [mem_iInter, mem_iUnion, not_exists, not_forall] using hx
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · intro hx i
      obtain ⟨K, hK⟩ := eventually_in (inS x hx).1 (inS x hx).2
      exact ⟨K, hK _ (by omega)⟩
    · intro hi
      by_contra hx
      obtain ⟨K, hK⟩ := eventually_out (notS x hx).1 (notS x hx).2
      obtain ⟨j, hj⟩ := hi K
      exact hK (K + j) (by omega) hj
