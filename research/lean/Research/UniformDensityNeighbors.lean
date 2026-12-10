import Research.UniformBlockDensity

namespace UniformBlockDensity
open Finset

theorem count_mono_set {F G : Set ℕ} (h : F ⊆ G) (b N : ℕ) : count F b N ≤ count G b N := by
  classical
  unfold count
  apply card_le_card
  intro i hi
  obtain ⟨inside,hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨inside,h hit⟩

/-- The predecessor and successor contribute at most one translated interval each.
At a zero starting point the lower cutoff keeps the predecessor map injective. -/
theorem count_neighbors_le (F : Set ℕ) (b N : ℕ) :
    count {a : ℕ | 2 ≤ a ∧ (a-1 ∈ F ∨ a+1 ∈ F)} b N ≤
      count F (b-1) N + count F (b+1) N := by
  classical
  let L := (range N).filter fun i => 2 ≤ b+i ∧ b+i-1 ∈ F
  let R := (range N).filter fun i => b+1+i ∈ F
  have cover : (range N).filter (fun i => 2 ≤ b+i ∧ (b+i-1 ∈ F ∨ b+i+1 ∈ F)) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨inside,lower,hit⟩ := mem_filter.mp hi
    rcases hit with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨inside,lower,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inside,(by simpa only [Nat.add_right_comm b i 1] using h)⟩)
  have leftBound : L.card ≤ count F (b-1) N := by
    unfold count
    apply card_le_card_of_injOn (fun i => (b+i-1)-(b-1))
    · intro i hi
      obtain ⟨inside,lower,hit⟩ := mem_filter.mp hi
      have lt := mem_range.mp inside
      apply mem_filter.mpr
      dsimp only
      refine ⟨mem_range.mpr (by omega),?_⟩
      rwa [show b-1+(b+i-1-(b-1)) = b+i-1 by omega]
    · intro i hi j hj eq
      have li := (mem_filter.mp hi).2.1
      have lj := (mem_filter.mp hj).2.1
      dsimp only at eq
      omega
  simpa only [count,R,Set.mem_ofPred_eq] using (card_le_card cover).trans ((card_union_le L R).trans (Nat.add_le_add_right leftBound R.card))

/-- Taking immediate neighbors preserves zero uniform upper density. -/
theorem zeroDensity_neighbors {F : Set ℕ} (hF : ZeroDensity F) :
    ZeroDensity {a : ℕ | 2 ≤ a ∧ (a-1 ∈ F ∨ a+1 ∈ F)} := by
  intro ε hε
  obtain ⟨N₀,hN₀⟩ := hF (ε/2) (half_pos hε)
  refine ⟨N₀,fun b N hN => ?_⟩
  have h := count_neighbors_le F b N
  have sum : (count {a : ℕ | 2 ≤ a ∧ (a-1 ∈ F ∨ a+1 ∈ F)} b N : ℝ) ≤
      (count F (b-1) N : ℝ) + (count F (b+1) N : ℝ) := by exact_mod_cast h
  linarith only [sum,hN₀ (b-1) N hN,hN₀ (b+1) N hN]


/-- A set of uniform zero density has gaps of every prescribed length,
starting arbitrarily far out. -/
theorem gaps_of_zero_density {F : Set ℕ} (density : UniformBlockDensity.ZeroDensity F)
    (L lower : ℕ) : ∃ b ≥ lower, ∀ j < L, b+j ∉ F := by
  classical
  by_cases empty : L=0
  · exact ⟨lower,le_rfl,fun j hj => by omega⟩
  have lp : 0<(L:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero empty)
  obtain ⟨cut,bound⟩ := density (1/(2*L)) (by positivity)
  let M := cut+1
  have mp : 0<M := Nat.succ_pos _
  have long : cut≤M*L := by
    have h := Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero empty)
    dsimp [M] at *; omega
  by_contra! bad
  have exists_one (i : Fin M) : ∃ j : ℕ, j<L ∧ lower+i.val*L+j∈F :=
    bad (lower+i.val*L) (Nat.le_add_right _ _)
  choose j inside hit using exists_one
  let A := (range (M*L)).filter fun x => lower+x∈F
  let f (i : Fin M) : ↥A := ⟨i.val*L+j i,mem_filter.mpr ⟨mem_range.mpr (by
    have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h; have := inside i; omega),by simpa [Nat.add_assoc] using hit i⟩⟩
  have inj : Function.Injective f := by
    intro i v e
    have eq := congrArg Subtype.val e
    change i.val*L+j i=v.val*L+j v at eq
    apply Fin.ext
    apply le_antisymm
    · by_contra! lt
      have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h; have := inside v; omega
    · by_contra! lt
      have h := Nat.mul_le_mul_right L (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at h; have := inside i; omega
  have low : M ≤ UniformBlockDensity.count F lower (M*L) := by
    simpa [A,UniformBlockDensity.count] using Fintype.card_le_of_injective f inj
  have high := bound lower (M*L) long
  push_cast at high
  have half : 1/(2*(L:ℝ))*((M:ℝ)*L) = M/2 := by field_simp
  rw [half] at high
  have real := (show (M:ℝ) ≤ UniformBlockDensity.count F lower (M*L) by exact_mod_cast low)
  linarith [show 0<(M:ℝ) by exact_mod_cast mp]

end UniformBlockDensity

#print axioms UniformBlockDensity.zeroDensity_neighbors
#print axioms UniformBlockDensity.gaps_of_zero_density
