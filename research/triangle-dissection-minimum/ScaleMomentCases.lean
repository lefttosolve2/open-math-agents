import ScaleWidthTables

/-! The perimeter and area equations leave five signed-width sets at 23 and sixteen at 24. -/

open Finset
namespace TriLower

private def weight (z : ℤ) := z^2 - 2*z - 63
private def floorCost (xs : List ℤ) := (xs.map (fun z => min (weight z) 0)).sum

private def enumWidths : List ℤ → ℤ → ℤ → ℤ → List (List ℤ)
  | [], k,s,e => if k=0 ∧ s=0 ∧ e=0 then [[]] else []
  | z::zs,k,s,e => if e < floorCost (z::zs) then [] else
      enumWidths zs k s e ++ (enumWidths zs (k-1) (s-z) (e-weight z)).map (z :: ·)

private theorem coversWidths (xs : List ℤ) (S : Finset ℤ) (nd : xs.Nodup)
    (sub : ∀ z ∈ S, z ∈ xs) :
    floorCost xs ≤ ∑ z ∈ S, weight z ∧
    ∃ w ∈ enumWidths xs S.card (∑ z ∈ S,z) (∑ z ∈ S,weight z), w.toFinset=S := by
  classical
  induction xs generalizing S with
  | nil =>
    have zero : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by simpa using sub z hz)
    simp [zero,enumWidths,floorCost]
  | cons x xs ih =>
    obtain ⟨_,nd⟩ := List.nodup_cons.mp nd
    by_cases hx : x ∈ S
    · let U := S.erase x
      have miss : x ∉ U := notMem_erase x S
      have subU (z) (hz : z ∈ U) : z ∈ xs :=
        (List.mem_cons.mp (sub z (mem_erase.mp hz).2)).resolve_left (mem_erase.mp hz).1
      obtain ⟨lower,w,hw,ws⟩ := ih U nd subU
      have eq : insert x U = S := insert_erase hx
      rw [←eq,card_insert_of_notMem miss,sum_insert miss,sum_insert miss]
      have cut : floorCost (x::xs) ≤ weight x + ∑ z ∈ U, weight z := by
        change min (weight x) 0 + floorCost xs ≤ _
        linarith [min_le_left (weight x) 0]
      refine ⟨cut,x::w,?_,by simp [ws]⟩
      rw [enumWidths,if_neg (not_lt.mpr cut)]
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨w,by simpa using hw,rfl⟩
    · have subS (z) (hz : z ∈ S) : z ∈ xs :=
        (List.mem_cons.mp (sub z hz)).resolve_left (fun e => hx (e ▸ hz))
      obtain ⟨lower,w,hw,ws⟩ := ih S nd subS
      have cut : floorCost (x::xs) ≤ ∑ z ∈ S, weight z := by
        change min (weight x) 0 + floorCost xs ≤ _
        linarith [min_le_right (weight x) 0]
      exact ⟨cut,w,by simp [enumWidths,not_lt.mpr cut,hw],ws⟩

private def pool : List ℤ := [-24, -23, -22, 24, -21, 23, -20, 22, -19, 21, -18, 20, -17, 19, -16, 18, -15, 17, -14, 16, -13, 15, -12, 14, -11, 13, 1, 2, -1, 3, -10, 12, -2, 4, -3, 5, -4, 6, -9, 11, -5, 7, -8, 10, -6, 8, -7, 9]

private def allListed (found permitted : List (List ℤ)) : Bool :=
  found.all (fun a => permitted.any (fun b => decide (a.toFinset = b.toFinset)))

set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

private theorem checked23 : allListed (enumWidths pool 15 23 (23^2-2*23-945)) widthCases23 = true := by decide +kernel
private theorem checked24 : allListed (enumWidths pool 15 24 (24^2-2*24-945)) widthCases24 = true := by decide +kernel

theorem fifteen_width_cases_23_24 {D : ℕ} (d : D=23 ∨ D=24) (S : Finset ℤ) (card : S.card=15)
    (nz : 0 ∉ S) (per : ∑ z ∈ S,z=D) (area : ∑ z ∈ S,z^2=(D:ℤ)^2) :
    ∃ W ∈ (if D=23 then widthCases23 else widthCases24), W.toFinset=S := by
  have sub (z : ℤ) (hz : z ∈ S) : z ∈ pool := by
    have bound := Finset.single_le_sum (f:=fun j : ℤ => j^2) (fun j _ => sq_nonneg j) hz
    rw [area] at bound
    have bound' : z^2 ≤ 24^2 := by rcases d with rfl | rfl <;> norm_num at bound ⊢ <;> omega
    have zlo : -24 ≤ z := by nlinarith
    have zhi : z ≤ 24 := by nlinarith
    have ne : z ≠ 0 := fun e => nz (e ▸ hz)
    interval_cases z <;> first | decide | contradiction
  have cost : ∑ z ∈ S, weight z = (D:ℤ)^2-2*D-945 := by
    have linear : (∑ z ∈ S, 2*z) = 2*(D:ℤ) := by
      calc
        _ = 2 * ∑ z ∈ S,z := (Finset.mul_sum S (fun z : ℤ => z) 2).symm
        _ = _ := by rw [per]
    simp only [weight,Finset.sum_sub_distrib,area,linear,Finset.sum_const,card,nsmul_eq_mul]
    norm_num
  obtain ⟨w,hw,eq⟩ := (coversWidths pool S (by decide) sub).2
  rw [card,per,cost] at hw
  have chk : allListed (enumWidths pool 15 D ((D:ℤ)^2-2*D-945))
      (if D=23 then widthCases23 else widthCases24) = true := by
    rcases d with rfl|rfl
    · exact checked23
    · exact checked24
  obtain ⟨v,hv,e⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk w hw)
  exact ⟨v,hv,(of_decide_eq_true e).symm.trans eq⟩

end TriLower
#print axioms TriLower.fifteen_width_cases_23_24
