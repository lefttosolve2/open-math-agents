import OMAStatements.S_oeis_a284047

-- Reduction oeis-a284047.R1 of A284047
-- Credit: @bravehon8690

namespace OMA.R_oeis_a284047_R1

open OMA.S_oeis_a284047 Finset

-- A quantitative prime-pair question for each fixed shift, independent of the walk.
def H1 : Prop := ∀ m : ℕ, 0 < m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
  ∃ B : Finset ℕ, (∀ x ∈ B, 1 ≤ x ∧ x ≤ t^2 ∧
    (m+x).Prime ∧ (m^2+x^2).Prime) ∧ 2*t < B.card

-- Sublinear overshoot is only required along an unbounded sequence of square cutoffs.
def H2 : Prop := ∀ a : ℕ → ℕ, IsA284047 a → ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
  ∀ i : ℕ, 1 ≤ i → i ≤ t^2 → a i ≤ t^2+t

variable {a : ℕ → ℕ} {m : ℕ}

theorem injective (h : IsA284047 a) : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rcases lt_trichotomy i j with hl|hl|hl
  · exact ((h.2 j (by omega)).1.2.1 i hi hl he).elim
  · exact hl
  · exact ((h.2 i (by omega)).1.2.1 j hj hl he.symm).elim


-- If m has not occurred, visits to its neighbours have distinct successors below m.
theorem forced (h : IsA284047 a) (hm : 0 < m) (T : ℕ) (I : Finset ℕ)
    (vis : ∀ i ∈ I, 1 ≤ i ∧ i < T ∧ (m+a i).Prime ∧ (m^2+a i^2).Prime)
    (many : m < I.card) : ∃ j, 1 ≤ j ∧ j ≤ T ∧ a j = m := by
  by_contra! miss
  have bound : I.card ≤ (range m).card := by
    apply card_le_card_of_injOn (fun i => a (i+1))
    · intro i hi
      obtain ⟨lo,up,p,q⟩ := vis i hi
      have le : a (i+1) ≤ m := (h.2 (i+1) (by omega)).2
        ⟨hm,fun j hj hj' => miss j hj (by omega),by simpa using p,by simpa using q⟩
      exact mem_range.mpr (lt_of_le_of_ne le (miss _ (by omega) (by omega)))
    · intro i _ j _ he
      exact Nat.succ.inj (injective h (show 1 ≤ i+1 by omega) (show 1 ≤ j+1 by omega) he)
  rw [card_range] at bound
  omega

/-- Separate the number-theoretic input B from the maximum of the first N terms. -/
theorem density (h : IsA284047 a) (hm : 0 < m) (N D : ℕ) (B : Finset ℕ)
    (cap : ∀ i, 1 ≤ i → i ≤ N → a i ≤ N + D)
    (good : ∀ x ∈ B, 1 ≤ x ∧ x ≤ N ∧ (m+x).Prime ∧ (m^2+x^2).Prime)
    (many : D + m < B.card) :
    ∃ j, 1 ≤ j ∧ j ≤ N+1 ∧ a j = m := by
  classical
  let P := Icc 1 N
  let I := P.filter (fun i => a i ∈ B)
  let J := P.filter (fun i => a i ∉ B)
  have hj : Set.InjOn a (J : Set ℕ) :=
    fun _ hi _ hj' => injective h (mem_Icc.mp (mem_filter.mp hi).1).1
      (mem_Icc.mp (mem_filter.mp hj').1).1
  have dj : Disjoint (J.image a) B := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2
  have sub : J.image a ∪ B ⊆ Icc 1 (N+D) := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨lo,up⟩ := mem_Icc.mp (mem_filter.mp hi).1
      refine mem_Icc.mpr ⟨?_,cap i lo up⟩
      by_cases he : i = 1
      · simp [he,h.1]
      · exact (h.2 i (by omega)).1.1
    · obtain ⟨lo,up,_⟩ := good x hx
      exact mem_Icc.mpr ⟨lo,by omega⟩
  have le := card_le_card sub
  rw [card_union_of_disjoint dj,card_image_of_injOn hj,Nat.card_Icc] at le
  have count : I.card + J.card = N := by
    unfold I J
    rw [card_filter_add_card_filter_not]
    simp [P]
  apply forced h hm (N+1) I
  · intro i hi
    obtain ⟨hi',hb⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi'
    exact ⟨lo,by omega,(good _ hb).2.2⟩
  · omega


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284047.main := by
  intro pairs drift a h
  refine ⟨injective h,?_⟩
  intro m hm
  obtain ⟨T,hT⟩ := pairs m hm
  obtain ⟨t,ht,cap⟩ := drift a h (max T m)
  obtain ⟨B,good,many⟩ := hT t (by omega)
  obtain ⟨j,hj,_,he⟩ := density h hm (t^2) t B cap good (by omega)
  exact ⟨j,hj,he⟩

end OMA.R_oeis_a284047_R1
