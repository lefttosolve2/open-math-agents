import OMAStatements.S_oeis_a104310

-- Reduction oeis-a104310.R1. Credit: @brennanmceachran.
-- The finite range matches the A104307 table. No table entry is assumed here.
namespace OMA.R_oeis_a104310_R1
open OMA.S_oeis_a104310

private lemma shortComparison {N : ℕ} (large : 16 ≤ N) :
    ∃ Q : Finset ℕ, IsCompleteRuler Q N ∧ Q.card ≤ 17 + N / 16 := by
  let comparison (L : ℕ) : Finset ℕ :=
    (Finset.range 16) ∪ ((Finset.range (L / 16)).image (fun j => 16*(j+1))) ∪ {L}

  have completeComparison {L : ℕ} (big : 16 ≤ L) :
      IsCompleteRuler (comparison L) L := by
    classical
    have small {x : ℕ} (hx : x < 16) : x ∈ comparison L :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hx))
    have multiple {k : ℕ} (hk : k ≤ L / 16) : 16*k ∈ comparison L := by
      cases k with
      | zero => exact small (by decide)
      | succ j => exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩))
    have last : L ∈ comparison L := Finset.mem_union_right _ (by simp)
    refine ⟨⟨small (by decide),last,?_⟩,?_⟩
    · intro x hx
      simp only [comparison, Finset.mem_union, Finset.mem_range, Finset.mem_image,
        Finset.mem_singleton] at hx
      rcases hx with (hx | ⟨k,hk,rfl⟩) | rfl <;> omega
    · intro d _ hd
      by_cases near : L - d < 16
      · exact ⟨L-d,small near,L,last,by omega⟩
      · let k := (d+15)/16
        have hk : k ≤ L/16 := by dsimp [k]; omega
        have ha : 16*k-d < 16 := by dsimp [k]; omega
        refine ⟨16*k-d,small ha,16*k,multiple hk,?_⟩
        dsimp [k]
        omega

  have cardComparison (L : ℕ) : (comparison L).card ≤ 17 + L / 16 := by
    unfold comparison
    calc
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) _
      _ = _ := by simp <;> omega
  exact ⟨comparison N,completeComparison large,cardComparison N⟩

private lemma gapCover {R : Finset ℕ} {L t : ℕ} (hr : IsRuler R L)
    (gap : SegmentsAtMost 8 R L) (ht : t < L) :
    ∃ x ∈ R, x ≤ t ∧ t < x+8 ∧ ∀ z ∈ R, z ≤ t → z ≤ x := by
  classical
  let A := R.filter (· ≤ t)
  have hA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨hr.1,Nat.zero_le _⟩⟩
  let x := A.max' hA
  have hx : x ∈ A := A.max'_mem hA
  obtain ⟨xr,xt⟩ := Finset.mem_filter.mp hx
  have mx (z) (hz : z ∈ R) (zt : z ≤ t) : z ≤ x :=
    A.le_max' z (Finset.mem_filter.mpr ⟨hz,zt⟩)
  obtain ⟨y,yr,xy,yb⟩ := gap x xr (by omega)
  have ty : t < y := by
    by_contra! h
    have := mx y yr h
    omega
  exact ⟨x,xr,xt,by omega,mx⟩

private lemma tailBound {R : Finset ℕ} {L : ℕ} (perfect : IsPerfectRuler R L)
    (gap : SegmentsAtMost 8 R L) : L ≤ 208 := by
  classical
  by_contra! h
  let A := R.filter (· ≤ 20)
  let B := R.filter (L-20 ≤ ·)
  let M := R \ (A ∪ B)
  have far : Finset.Icc (L-20) L ⊆ (A ×ˢ B).image (fun p => p.2-p.1) := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨x,hx,y,hy,e⟩ := perfect.1.2 d (by omega) hi
    have yl := perfect.1.1.2.2 y hy
    apply Finset.mem_image.mpr
    exact ⟨(x,y),Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx,by omega⟩,
      Finset.mem_filter.mpr ⟨hy,by omega⟩⟩,by dsimp; omega⟩
  have prod := (Finset.card_le_card far).trans Finset.card_image_le
  rw [Nat.card_Icc, Finset.card_product] at prod
  have many : 10 ≤ A.card+B.card := by
    by_contra! small
    have test : ∀ i j : Fin 10, i.val+j.val ≤ 9 → i.val*j.val ≤ 20 := by decide
    have p := test ⟨A.card,by omega⟩ ⟨B.card,by omega⟩ (by dsimp; omega)
    dsimp at p
    omega
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  have sub : A ∪ B ⊆ R := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have cardM : M.card = R.card - (A.card + B.card) := by
    rw [Finset.card_sdiff_of_subset sub,Finset.card_union_of_disjoint dis]
  have ab := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at ab
  have neA : A.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨perfect.1.1.1,by decide⟩⟩
  let a := A.max' neA
  have am : a ∈ A := A.max'_mem neA
  let U := insert a M
  have covered : Finset.Ico 20 (L-20) ⊆ U.biUnion (fun x => (Finset.range 8).image (x+·)) := by
    intro t ht
    obtain ⟨tl,th⟩ := Finset.mem_Ico.mp ht
    obtain ⟨x,xr,xt,close,mx⟩ := gapCover perfect.1.1 gap (by omega : t<L)
    have xu : x ∈ U := by
      apply Finset.mem_insert.mpr
      by_cases left : x ≤ 20
      · left
        apply le_antisymm (A.le_max' _ (Finset.mem_filter.mpr ⟨xr,left⟩))
        exact mx a (Finset.mem_filter.mp am).1 (le_trans (Finset.mem_filter.mp am).2 tl)
      · right
        apply Finset.mem_sdiff.mpr
        refine ⟨xr,?_⟩
        simp only [A,B,Finset.mem_union,Finset.mem_filter]
        omega
    exact Finset.mem_biUnion.mpr ⟨x,xu,Finset.mem_image.mpr ⟨t-x,
      Finset.mem_range.mpr (by omega),by omega⟩⟩
  have vol := (Finset.card_le_card covered).trans Finset.card_biUnion_le
  have cap : (∑ x ∈ U, ((Finset.range 8).image (x+·)).card) ≤ U.card * 8 := by
    calc
      _ ≤ ∑ _x ∈ U, (Finset.range 8).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = _ := by simp
  have mid := vol.trans cap
  rw [Nat.card_Ico] at mid
  have size : U.card ≤ M.card+1 := Finset.card_insert_le _ _
  obtain ⟨Q,hQ,sizeQ⟩ := shortComparison (N := L) (by omega)
  have comp := (perfect.2 _ hQ).trans sizeQ
  omega

set_option maxRecDepth 2048 in
set_option maxHeartbeats 4000000 in
private lemma witness :
    ∃ R : Finset ℕ, IsCompleteRuler R 81 ∧ SegmentsAtMost 8 R 81 ∧ R.card = 16 := by
  let witness81 : Finset ℕ := {0,1,5,10,18,26,34,42,50,58,66,74,77,78,80,81}
  refine ⟨witness81, ?_⟩
  have bounded : ∀ d : Fin 82, d.val ≠ 0 →
      ∃ x ∈ witness81, ∃ y ∈ witness81, x + d.val = y := by decide
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold IsRuler
    decide
  · intro d hd hL
    exact bounded ⟨d,by omega⟩ (by simp; omega)
  · unfold SegmentsAtMost
    decide
  · decide

def H1 : Prop := ∀ Q : Finset ℕ, IsCompleteRuler Q 81 → 16 ≤ Q.card

def H2 : Prop := ∀ L ∈ Finset.Icc 82 208, ∀ R : Finset ℕ,
  IsCompleteRuler R L → SegmentsAtMost 8 R L →
  ∃ Q : Finset ℕ, IsCompleteRuler Q L ∧ Q.card < R.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104310.main := by
  intro minimal finiteCases
  constructor
  · obtain ⟨R,complete,gap,card⟩ := witness
    exact ⟨R,⟨complete,fun Q hQ => card ▸ minimal Q hQ⟩,gap⟩
  · rintro L ⟨R,hR,gap⟩
    have bound := tailBound hR gap
    by_contra! large
    obtain ⟨Q,hQ,smaller⟩ := finiteCases L (Finset.mem_Icc.mpr ⟨by omega,bound⟩) R hR.1 gap
    exact (Nat.not_lt_of_ge (hR.2 Q hQ)) smaller

end OMA.R_oeis_a104310_R1
