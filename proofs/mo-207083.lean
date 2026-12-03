import OMAStatements.S_mo_207083

/-!
Independent intersection/refinement proof. Tom Solberg, MO207083;
statement @marcusbuffett, PR #140431. Uses Mathlib generic convexity and
finite-set facts. No external complete target proof was copied.
-/

open Set

namespace D8ConvexPartition

abbrev V := Fin 2 → ℝ

def Valid {n : ℕ} (X : Set V) (P : Fin n → Set V) (Q : Finset (Set V)) : Prop :=
  (∀ C ∈ Q, C.Nonempty ∧ Convex ℝ C ∧ ∃ i, C ⊆ P i) ∧
  (Q : Set (Set V)).PairwiseDisjoint id ∧ ⋃₀ (Q : Set (Set V)) = X

lemma ordered_points (C : Set V) (hC : C.Infinite) :
    ∃ u ∈ C, ∃ v ∈ C, ∃ j : Fin 2, u j < v j := by
  rcases hC.nontrivial with ⟨u, hu, v, hv, hne⟩
  have hj : ∃ j, u j ≠ v j := by
    by_contra! h
    exact hne (funext h)
  rcases hj with ⟨j, hj⟩
  rcases lt_or_gt_of_ne hj with h | h
  · exact ⟨u, hu, v, hv, j, h⟩
  · exact ⟨v, hv, u, hu, j, h⟩

lemma refine_once {n : ℕ} (X : Set V) (P : Fin n → Set V) (hX : X.Infinite)
    (Q : Finset (Set V)) (hQ : Valid X P Q) :
    ∃ R : Finset (Set V), Valid X P R ∧ R.card = Q.card + 1 := by
  classical
  have hinf : ∃ C ∈ Q, C.Infinite := by
    by_contra h
    apply hX
    rw [← hQ.2.2]
    apply Q.finite_toSet.sUnion
    intro C hC
    by_contra hCinf
    exact h ⟨C, hC, hCinf⟩
  rcases hinf with ⟨C, hCQ, hCinf⟩
  rcases ordered_points C hCinf with ⟨u, hu, v, hv, j, huv⟩
  let A : Set V := C ∩ (fun z => z j) ⁻¹' Iio (v j)
  let B : Set V := C ∩ (fun z => z j) ⁻¹' Ici (v j)
  have huA : u ∈ A := ⟨hu, huv⟩
  have hvB : v ∈ B := ⟨hv, (show v j ≤ v j from le_rfl)⟩
  have hAC : A ⊆ C := inter_subset_left
  have hBC : B ⊆ C := inter_subset_left
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    have ha : z j < v j := hzA.2
    have hb : v j ≤ z j := hzB.2
    exact not_lt_of_ge hb ha
  have hABne : A ≠ B := by
    intro h
    exact Set.disjoint_left.mp hAB huA (h ▸ huA)
  have hABunion : A ∪ B = C := by
    ext z
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hz
      by_cases h : z j < v j
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, le_of_not_gt h⟩
  have hAconv : Convex ℝ A :=
    (hQ.1 C hCQ).2.1.inter
      ((convex_Iio (v j)).linear_preimage (LinearMap.proj j : V →ₗ[ℝ] ℝ))
  have hBconv : Convex ℝ B :=
    (hQ.1 C hCQ).2.1.inter
      ((convex_Ici (v j)).linear_preimage (LinearMap.proj j : V →ₗ[ℝ] ℝ))
  have hAold : A ∉ Q.erase C := by
    intro h
    rcases Finset.mem_erase.mp h with ⟨hne, hAQ⟩
    exact Set.disjoint_left.mp (hQ.2.1 hAQ hCQ hne) huA (hAC huA)
  have hBold : B ∉ Q.erase C := by
    intro h
    rcases Finset.mem_erase.mp h with ⟨hne, hBQ⟩
    exact Set.disjoint_left.mp (hQ.2.1 hBQ hCQ hne) hvB (hBC hvB)
  have hAinsert : A ∉ insert B (Q.erase C) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hABne, hAold⟩
  have hOldA : ∀ D ∈ Q.erase C, Disjoint A D := by
    intro D hD
    rcases Finset.mem_erase.mp hD with ⟨hne, hDQ⟩
    exact (hQ.2.1 hCQ hDQ hne.symm).mono_left hAC
  have hOldB : ∀ D ∈ Q.erase C, Disjoint B D := by
    intro D hD
    rcases Finset.mem_erase.mp hD with ⟨hne, hDQ⟩
    exact (hQ.2.1 hCQ hDQ hne.symm).mono_left hBC
  let R : Finset (Set V) := insert A (insert B (Q.erase C))
  refine ⟨R, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro D hD
      change D ∈ insert A (insert B (Q.erase C)) at hD
      simp only [Finset.mem_insert, Finset.mem_erase] at hD
      rcases hD with rfl | rfl | ⟨_, hD⟩
      · rcases (hQ.1 C hCQ).2.2 with ⟨i, hi⟩
        exact ⟨⟨u, huA⟩, hAconv, i, hAC.trans hi⟩
      · rcases (hQ.1 C hCQ).2.2 with ⟨i, hi⟩
        exact ⟨⟨v, hvB⟩, hBconv, i, hBC.trans hi⟩
      · exact hQ.1 D hD
    · intro D hD E hE hne
      change D ∈ insert A (insert B (Q.erase C)) at hD
      change E ∈ insert A (insert B (Q.erase C)) at hE
      simp only [Finset.mem_insert] at hD hE
      rcases hD with rfl | rfl | hD
      · rcases hE with rfl | rfl | hE
        · exact (hne rfl).elim
        · exact hAB
        · exact hOldA E hE
      · rcases hE with rfl | rfl | hE
        · exact hAB.symm
        · exact (hne rfl).elim
        · exact hOldB E hE
      · rcases hE with rfl | rfl | hE
        · exact (hOldA D hD).symm
        · exact (hOldB D hD).symm
        · exact hQ.2.1 (Finset.mem_of_mem_erase hD) (Finset.mem_of_mem_erase hE) hne
    · rw [← hQ.2.2]
      change ⋃₀ ((insert A (insert B (Q.erase C)) : Finset (Set V)) : Set (Set V)) = _
      simp only [Finset.coe_insert, Set.sUnion_insert]
      rw [← Set.union_assoc, hABunion]
      simpa only [Finset.coe_insert, Set.sUnion_insert] using
        congrArg (fun Z : Finset (Set V) => ⋃₀ (Z : Set (Set V)))
          (Finset.insert_erase hCQ)
  · change (insert A (insert B (Q.erase C))).card = _
    rw [Finset.card_insert_of_notMem hAinsert, Finset.card_insert_of_notMem hBold]
    have h := Finset.card_erase_add_one hCQ
    omega

lemma refine_many {n : ℕ} (X : Set V) (P : Fin n → Set V) (hX : X.Infinite)
    (Q : Finset (Set V)) (hQ : Valid X P Q) (k : ℕ) :
    ∃ R : Finset (Set V), Valid X P R ∧ R.card = Q.card + k := by
  induction k with
  | zero => exact ⟨Q, hQ, by omega⟩
  | succ k ih =>
    rcases ih with ⟨R, hR, hcard⟩
    rcases refine_once X P hX R hR with ⟨S, hS, hScard⟩
    exact ⟨S, hS, by omega⟩

theorem whole :
    ∀ (n : ℕ) (X Y : Set V) (P : Fin n → Set V),
      X.Infinite → Convex ℝ X → Convex ℝ Y → X ⊆ Y →
      (∀ i, (P i).Nonempty ∧ Convex ℝ (P i)) →
      Pairwise (fun i j => Disjoint (P i) (P j)) →
      (⋃ i, P i) = Y →
      ∃ Q : Finset (Set V),
        Q.card = n ∧
        (∀ s ∈ Q, s.Nonempty ∧ Convex ℝ s ∧ ∃ i, s ⊆ P i) ∧
        (Q : Set (Set V)).PairwiseDisjoint id ∧
        ⋃₀ (Q : Set (Set V)) = X := by
  classical
  intro n X Y P hX hXconv hYconv hXY hP hdisj hcover
  let Q : Finset (Set V) :=
    (Finset.univ.image fun i : Fin n => X ∩ P i).filter Set.Nonempty
  have hQcard : Q.card ≤ n := by
    calc
      Q.card ≤ (Finset.univ.image fun i : Fin n => X ∩ P i).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hQ : Valid X P Q := by
    refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hC, hne⟩
      rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
      exact ⟨hne, hXconv.inter (hP i).2, i, inter_subset_right⟩
    · intro A hA B hB hne
      rcases Finset.mem_filter.mp hA with ⟨hA, _⟩
      rcases Finset.mem_filter.mp hB with ⟨hB, _⟩
      rcases Finset.mem_image.mp hA with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have hij : i ≠ j := by intro h; subst j; exact hne rfl
      exact (hdisj hij).mono inter_subset_right inter_subset_right
    · ext x
      constructor
      · rintro ⟨C, hC, hxC⟩
        rcases Finset.mem_filter.mp hC with ⟨hC, _⟩
        rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
        exact hxC.1
      · intro hx
        have hy : x ∈ ⋃ i, P i := by rw [hcover]; exact hXY hx
        rcases mem_iUnion.mp hy with ⟨i, hi⟩
        refine ⟨X ∩ P i, ?_, hx, hi⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ⟨x, hx, hi⟩⟩
  rcases refine_many X P hX Q hQ (n - Q.card) with ⟨R, hR, hRcard⟩
  refine ⟨R, ?_, hR.1, hR.2.1, hR.2.2⟩
  omega

end D8ConvexPartition

theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  simpa only [D8ConvexPartition.V] using D8ConvexPartition.whole
