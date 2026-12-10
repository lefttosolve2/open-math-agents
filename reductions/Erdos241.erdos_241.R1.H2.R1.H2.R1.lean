import OMAReductions.R_Erdos241_erdos_241_R1_H2_R1

-- Reduction Erdos241.erdos_241.R1.H2.R1.H2.R1 of step Erdos241.erdos_241.R1.H2.R1.H2
-- Credit: @kumagi

namespace OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1

open Finset Filter Asymptotics
open scoped Topology

private theorem cover_or_three (A : Finset ℕ) (w : ℕ) :
    (∃ l r : ℕ, ∃ X Y : Finset ℕ, A = X ∪ Y ∧ Disjoint X Y ∧
      X ⊆ Icc l (l+w) ∧ Y ⊆ Icc r (r+w)) ∨
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x+w < y ∧ y+w < z := by
  classical
  by_cases ha : A.Nonempty
  · let x := A.min' ha
    let X := A.filter (fun a => a ≤ x+w)
    let Y := A \ X
    have part : A = X ∪ Y := (union_sdiff_of_subset (filter_subset _ _)).symm
    have hx : X ⊆ Icc x (x+w) := by
      intro a h
      exact mem_Icc.mpr ⟨A.min'_le _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    have dis : Disjoint X Y := disjoint_sdiff
    by_cases hn : Y.Nonempty
    · let y := Y.min' hn
      have hy := Y.min'_mem hn
      by_cases last : ∀ z ∈ Y, z ≤ y+w
      · exact Or.inl ⟨x,y,X,Y,part,dis,hx,fun z hz => mem_Icc.mpr ⟨Y.min'_le _ hz,last z hz⟩⟩
      · push Not at last
        obtain ⟨z,hz,gap⟩ := last
        have hyA := (mem_sdiff.mp hy).1
        have leftGap : x+w < y := by
          by_contra! small
          exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyA,small⟩)
        exact Or.inr ⟨x,A.min'_mem ha,y,hyA,z,(mem_sdiff.mp hz).1,leftGap,gap⟩
    · exact Or.inl ⟨x,0,X,Y,part,dis,hx,fun z hz => (hn ⟨z,hz⟩).elim⟩
  · rw [not_nonempty_iff_eq_empty.mp ha]
    exact Or.inl ⟨0,0,∅,∅,by simp,by simp,by simp,by simp⟩

private theorem cube_bound {x y k w : ℕ} (sum : k = x+y)
    (count : k^2*(k-1) ≤ 4*(3*w+1) + x*y*(k+2)) : (k-3)^3 ≤ 16*w := by
  by_cases small : k ≤ 3
  · simp [Nat.sub_eq_zero_of_le small]
  obtain ⟨t,ht⟩ : ∃ t, k = t+3 := ⟨k-3,by omega⟩
  have bal : 4*x*y ≤ k^2 := by
    rw [sum]
    have h : 0 ≤ ((x : ℤ)-y)^2 := sq_nonneg _
    zify
    nlinarith
  have weighted := Nat.mul_le_mul_right (k+2) bal
  rw [ht] at count weighted ⊢
  simp only [Nat.add_sub_cancel] at *
  have pred : t+3-1=t+2 := by omega
  rw [pred] at count
  nlinarith

/-- Count the signed triples whose values lie within distance w of either band. -/
def H1 : Prop := ∀ {N w l r : ℕ} {A X Y : Finset ℕ},
  A ⊆ Icc 1 N → A = X ∪ Y → Disjoint X Y →
  X ⊆ Icc l (l+w) → Y ⊆ Icc r (r+w) →
  (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
    (∀ a ∈ u, a ∈ A) → (∀ a ∈ v, a ∈ A) → u.sum = v.sum → u = v) →
  A.card^2*(A.card-1) ≤ 4*(3*w+1) + X.card*Y.card*(A.card+2)

/-- The remaining asymptotic estimate only needs sets with three separated points. -/
def H2 : Prop := ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧ (∀ N, 0 ≤ ε N) ∧
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N →
    (∀ u v : Multiset ℕ, u.card = 3 → v.card = 3 →
      (∀ x ∈ u, x ∈ A) → (∀ x ∈ v, x ∈ A) → u.sum = v.sum → u = v) →
    (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x + N/16 < y ∧ y + N/16 < z) →
    (A.card : ℝ) ≤ (1 + ε N) * (N : ℝ) ^ ((1 : ℝ)/3)

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R1_H2_R1.H2 := by
  rintro packed ⟨ε,helim,hepos,hsep⟩
  let extra (N : ℕ) := 3 * (N : ℝ)^(-(1/3 : ℝ))
  have extraLim : Tendsto extra atTop (𝓝 0) := by
    simpa only [extra, mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := (3:ℝ))).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp tendsto_natCast_atTop_atTop)
  refine ⟨fun N => ε N + extra N, (isLittleO_one_iff ℝ).mpr ?_, ?_, ?_⟩
  · simpa using ((isLittleO_one_iff ℝ).mp helim).add extraLim
  · intro N
    exact add_nonneg (hepos N) (by dsimp [extra]; positivity)
  filter_upwards [hsep,eventually_ge_atTop 1] with N hn hN
  intro A hA hB _
  have pos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let t := (N : ℝ)^(1/3 : ℝ)
  have tp : 0 < t := Real.rpow_pos_of_pos pos _
  have scale : extra N * t = 3 := by
    dsimp [extra,t]
    rw [Real.rpow_neg pos.le, mul_assoc, inv_mul_cancel₀ tp.ne', mul_one]
  change (A.card : ℝ) ≤ (1+(ε N+extra N))*t
  rcases cover_or_three A (N/16) with ⟨l,r,X,Y,part,dis,hx,hy⟩ | sep
  · have card := packed hA part dis hx hy hB
    have total : A.card = X.card+Y.card := by rw [part, card_union_of_disjoint dis]
    have b := cube_bound total card
    have num : (A.card-3)^3 ≤ N := by omega
    have re : ((A.card-3 : ℕ) : ℝ) ≤ t := by
      dsimp [t]
      rw [one_div]
      apply (Real.le_rpow_inv_iff_of_pos (by positivity) pos.le (by norm_num : (0:ℝ)<3)).mpr
      simpa only [Real.rpow_ofNat] using (show (((A.card-3 : ℕ) : ℝ)^3) ≤ N by exact_mod_cast num)
    have k : (A.card : ℝ) ≤ ((A.card-3 : ℕ) : ℝ)+3 := by exact_mod_cast (show A.card ≤ A.card-3+3 by omega)
    nlinarith [mul_nonneg (hepos N) tp.le]
  · have b := hn A hA hB sep
    change (A.card : ℝ) ≤ (1+ε N)*t at b
    calc
      _ ≤ (1+ε N)*t := b
      _ ≤ (1+ε N)*t + 3 := by linarith
      _ = (1+(ε N+extra N))*t := by rw [← scale]; ring

end OMA.R_Erdos241_erdos_241_R1_H2_R1_H2_R1
