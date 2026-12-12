import OMAReductions.R_mo_258124_R1_H1_R1

-- Credit: @Genbox
-- Column elimination over a division ring. A right inverse supplies each
-- new pivot, even when some earlier rows have already been diagonalized.
namespace ColumnElimination

open Matrix

variable {D : Type} [DivisionRing D] {m : ℕ}

def Reached (X A : Matrix (Fin m) (Fin m) D) : Prop :=
  ∃ L : List (Matrix (Fin m) (Fin m) D),
    (∀ T ∈ L, ∃ (i j : Fin m) (c : D), i ≠ j ∧ T = 1 + Matrix.single i j c) ∧
    X * L.prod = A ∧ ∃ B, A * B = 1

def Cleared (A : Matrix (Fin m) (Fin m) D) (s : Finset (Fin m)) : Prop :=
  ∀ i ∈ s, ∀ j, i ≠ j → A i j = 0

variable {X A B : Matrix (Fin m) (Fin m) D} {s : Finset (Fin m)} {i j : Fin m}

lemma rowProduct (h : Cleared A s) (hi : i ∈ s) (hB : A * B = 1) (k : Fin m) :
    A i i * B i k = if i = k then 1 else 0 := by
  have he := congrArg (fun M : Matrix (Fin m) (Fin m) D => M i k) hB
  change (A * B) i k = (1 : Matrix (Fin m) (Fin m) D) i k at he
  rw [Matrix.mul_apply, Finset.sum_eq_single i, Matrix.one_apply] at he
  · exact he
  · intro l _ hl
    rw [h i hi l hl.symm, zero_mul]
  · simp

lemma diagonalNonzero (h : Cleared A s) (hi : i ∈ s) (hB : A * B = 1) :
    A i i ≠ 0 := by
  have he := rowProduct h hi hB i
  intro hz
  simp [hz] at he

lemma fresh (h : Cleared A s) (hi : i ∉ s) (hB : A * B = 1) :
    ∃ j ∉ s, A i j ≠ 0 := by
  by_contra! hzero
  have he : (A * B) i i = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k ∈ s
    · have hki : k ≠ i := by rintro rfl; contradiction
      have hp := rowProduct h hk hB i
      rw [if_neg hki] at hp
      rw [(mul_eq_zero.mp hp).resolve_left (diagonalNonzero h hk hB), mul_zero]
    · rw [hzero k hk, zero_mul]
  simp [hB] at he

lemma addColumn (ha : Reached X A) (hs : Cleared A s) (hi : i ∉ s)
    (hne : i ≠ j) (c : D) :
    ∃ Y, Reached X Y ∧ Cleared Y s ∧
      (∀ k, Y k j = A k j + A k i * c) ∧
      ∀ k l, l ≠ j → Y k l = A k l := by
  obtain ⟨L,hL,hX,B,hB⟩ := ha
  let T : Matrix (Fin m) (Fin m) D := 1 + Matrix.single i j c
  let U : Matrix (Fin m) (Fin m) D := 1 + Matrix.single i j (-c)
  have cancel : T * U = 1 := by
    unfold T U
    simp [mul_add, add_mul, hne.symm, ← Matrix.single_neg, add_assoc]
  have atj : ∀ k, (A*T) k j = A k j + A k i * c := by
    intro k
    simp [T, mul_add]
  have away : ∀ k l, l ≠ j → (A*T) k l = A k l := by
    intro k l hl
    simp [T, mul_add, hl]
  refine ⟨A*T, ⟨L ++ [T], ?_, ?_, U*B, ?_⟩, ?_, atj, away⟩
  · intro V hV
    rcases List.mem_append.mp hV with hV | hV
    · exact hL V hV
    · exact ⟨i,j,c,hne,List.mem_singleton.mp hV⟩
  · rw [List.prod_append, List.prod_singleton, ← mul_assoc, hX]
  · rw [mul_assoc, ← mul_assoc T, cancel, one_mul, hB]
  · intro k hk l hkl
    have hki : k ≠ i := by rintro rfl; contradiction
    by_cases hl : l = j
    · subst l
      rw [atj, hs k hk i hki, zero_mul, add_zero, hs k hk j hkl]
    · rw [away k l hl, hs k hk l hkl]

lemma pivot (ha : Reached X A) (hs : Cleared A s) (hi : i ∉ s) :
    ∃ Y, Reached X Y ∧ Cleared Y s ∧ Y i i ≠ 0 := by
  by_cases hz : A i i = 0
  · obtain ⟨B,hB⟩ := ha.choose_spec.2.2
    obtain ⟨j,hj,hij⟩ := fresh hs hi hB
    have hne : j ≠ i := by rintro rfl; contradiction
    obtain ⟨Y,hY,hy,he,_⟩ := addColumn ha hs hj hne 1
    exact ⟨Y,hY,hy,by rw [he,hz,zero_add,mul_one]; exact hij⟩
  · exact ⟨A,ha,hs,hz⟩

lemma clearRow (ha : Reached X A) (hs : Cleared A s) (hi : i ∉ s)
    (hp : A i i ≠ 0) (t : Finset (Fin m)) :
    ∃ Y, Reached X Y ∧ Cleared Y s ∧ Y i i ≠ 0 ∧ ∀ j ∈ t, i ≠ j → Y i j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨A,ha,hs,hp,by simp⟩
  | @insert j t hj ih =>
    obtain ⟨Y,hY,hy,hpiv,hrow⟩ := ih
    by_cases h : i = j
    · refine ⟨Y,hY,hy,hpiv,?_⟩
      intro k hk hne
      rcases Finset.mem_insert.mp hk with rfl | hk
      · contradiction
      · exact hrow k hk hne
    obtain ⟨Z,hZ,hz,he,haway⟩ := addColumn hY hy hi h (-(Y i i)⁻¹ * Y i j)
    refine ⟨Z,hZ,hz,by rw [haway i i h]; exact hpiv,?_⟩
    intro k hk hne
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [he, ← mul_assoc, mul_neg, mul_inv_cancel₀ hpiv, neg_mul, one_mul, add_neg_cancel]
    · have hkj : k ≠ j := by rintro rfl; contradiction
      rw [haway i k hkj, hrow k hk hne]

lemma eliminate (hx : Reached X X) (s : Finset (Fin m)) :
    ∃ Y, Reached X Y ∧ Cleared Y s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X,hx,by intro i hi; simp at hi⟩
  | @insert i s hi ih =>
    obtain ⟨A,ha,hs⟩ := ih
    obtain ⟨Y,hY,hy,hp⟩ := pivot ha hs hi
    obtain ⟨Z,hZ,hz,_,hrow⟩ := clearRow hY hy hi hp Finset.univ
    refine ⟨Z,hZ,?_⟩
    intro k hk j hne
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hrow j (Finset.mem_univ _) hne
    · exact hz k hk j hne

end ColumnElimination

open ColumnElimination

theorem OMA.solution : OMA.R_mo_258124_R1_H1_R1.H1 := by
  intro D inst m _ X
  let A : Matrix (Fin m) (Fin m) D := X
  have hx : Reached A A := ⟨[],by simp,by simp,↑X⁻¹,X.val_inv⟩
  obtain ⟨Y,⟨L,hL,hA,B,hB⟩,hs⟩ := eliminate hx Finset.univ
  let d : Fin m → Dˣ := fun i =>
    Units.mk0 (Y i i) (diagonalNonzero hs (Finset.mem_univ i) hB)
  refine ⟨d,L,hL,?_⟩
  change A * L.prod = _
  rw [hA]
  ext i j
  by_cases h : i = j
  · subst j
    simp [d]
  · rw [hs i (Finset.mem_univ _) j h, Matrix.diagonal_apply_ne _ h]