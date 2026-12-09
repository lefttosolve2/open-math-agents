import SquaredRectangleProfile

namespace TriLower.TwoUnmatched
open TriLower.SquareProfile
/-- Each unit cell belongs to one square. Counting a horizontal row yields the
integer level-flow profile, with one edge per square. -/
theorem rectangle_profile {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (x y s : ι → ℕ) {H W : ℕ} (hp : 0<H) (wp : 0<W)
    (fits : ∀ j ∈ F, 0<s j ∧ x j+s j≤W ∧ y j+s j≤H)
    (unique : Set.InjOn s F)
    (cells : ∀ c < W, ∀ r < H, ∃! j, j∈F ∧
      x j≤c ∧ c<x j+s j ∧ y j≤r ∧ r<y j+s j) :
    let S := F.image (fun j => (y j,y j+s j))
    Profile S H W ∧ S.card=F.card := by
  classical
  let edge := fun j => (y j,y j+s j)
  have wid (j) : width (edge j)=s j := by simp [width,edge]
  have inj : Set.InjOn edge F := by
    intro i hi j hj eq
    apply unique hi hj
    rw [←wid i,←wid j,eq]
  change Profile (F.image edge) H W ∧ (F.image edge).card=F.card
  refine ⟨⟨hp,wp,?_,?_,?_⟩,Finset.card_image_of_injOn inj⟩
  · intro e he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
    have fit := fits j hj
    change y j<y j+s j ∧ y j+s j≤H
    omega
  · intro e he f hf eq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    exact congrArg edge (unique hi hj (by simpa only [wid] using eq))
  · intro r hr
    let active := F.filter fun j => y j≤r ∧ r<y j+s j
    have active_mem j : j∈active ↔ j∈F ∧ y j≤r ∧ r<y j+s j := Finset.mem_filter
    have levels : row (F.image edge) r = active.image edge := by
      ext e
      simp only [row,Finset.mem_filter,Finset.mem_image]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,hl,hu⟩
        exact ⟨j,(active_mem j).mpr ⟨hj,hl,hu⟩,rfl⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨jF,hl,hu⟩ := (active_mem j).mp hj
        exact ⟨⟨j,jF,rfl⟩,hl,hu⟩
    let cols := fun j => Finset.Ico (x j) (x j+s j)
    have columns (j c) : c∈cols j ↔ x j≤c ∧ c<x j+s j := Finset.mem_Ico
    have covers : active.biUnion cols = Finset.range W := by
      ext c
      rw [Finset.mem_biUnion,Finset.mem_range]
      constructor
      · rintro ⟨j,hj,hc⟩
        exact ((columns j c).mp hc).2.trans_le (fits j ((active_mem j).mp hj).1).2.1
      · intro hc
        obtain ⟨j,⟨hF,p,q,l,u⟩,_⟩ := cells c hc r hr
        exact ⟨j,(active_mem j).mpr ⟨hF,l,u⟩,(columns j c).mpr ⟨p,q⟩⟩
    have disj : (active : Set ι).PairwiseDisjoint cols := by
      intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro c ci cj
      obtain ⟨fi,li,ui⟩ := (active_mem i).mp hi
      obtain ⟨fj,lj,uj⟩ := (active_mem j).mp hj
      obtain ⟨pi,qi⟩ := (columns i c).mp ci
      obtain ⟨pj,qj⟩ := (columns j c).mp cj
      have hc := qi.trans_le (fits i fi).2.1
      exact ne ((cells c hc r hr).unique ⟨fi,pi,qi,li,ui⟩ ⟨fj,pj,qj,lj,uj⟩)
    have cnt := congrArg Finset.card covers
    rw [Finset.card_biUnion disj,Finset.card_range] at cnt
    rw [levels,Finset.sum_image (inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
    simpa [cols,wid] using cnt

end TriLower.TwoUnmatched
