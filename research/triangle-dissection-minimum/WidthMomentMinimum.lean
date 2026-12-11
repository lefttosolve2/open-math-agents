import RealDissections
import IntegerWidthVariance

/-! The first two signed-width moments alone force outer scale at least 22
for fifteen distinct nonzero integral widths. An explicit list attains this
arithmetic threshold. -/

open Finset
namespace TriLower

private def weight (z : ℤ) := z^2-2*z-63
private def floorCost (xs : List ℤ) := (xs.map (fun z => min (weight z) 0)).sum

private def feasible : List ℤ → ℤ → ℤ → ℤ → Bool
  | [], k, s, e => decide (k=0 ∧ s=0 ∧ e=0)
  | z::zs, k, s, e =>
    if e < floorCost (z::zs) then false else
      feasible zs k s e || feasible zs (k-1) (s-z) (e-weight z)

private theorem reflected (xs : List ℤ) (S : Finset ℤ) (nd : xs.Nodup)
    (sub : ∀ z ∈ S, z ∈ xs) :
    floorCost xs ≤ ∑ z ∈ S, weight z ∧
    feasible xs S.card (∑ z ∈ S, z) (∑ z ∈ S, weight z) = true := by
  classical
  induction xs generalizing S with
  | nil =>
    have zero : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by simpa using sub z hz)
    simp [zero,feasible,floorCost]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    by_cases hx : x ∈ S
    · let U := S.erase x
      have miss : x ∉ U := notMem_erase x S
      have subU : ∀ z ∈ U, z ∈ xs := by
        intro z hz
        have h := mem_erase.mp hz
        exact (List.mem_cons.mp (sub z h.2)).resolve_left h.1
      obtain ⟨lower,found⟩ := ih U nd subU
      have eq : insert x U = S := insert_erase hx
      rw [←eq,card_insert_of_notMem miss,sum_insert miss,sum_insert miss]
      have cut : floorCost (x::xs) ≤ weight x + ∑ z ∈ U, weight z := by
        change min (weight x) 0 + floorCost xs ≤ _
        linarith [min_le_left (weight x) 0]
      exact ⟨cut,by simp [feasible,not_lt.mpr cut,found]⟩
    · have subS : ∀ z ∈ S, z ∈ xs := by
        intro z hz
        exact (List.mem_cons.mp (sub z hz)).resolve_left (fun e => hx (e ▸ hz))
      obtain ⟨lower,found⟩ := ih S nd subS
      have cut : floorCost (x::xs) ≤ ∑ z ∈ S, weight z := by
        change min (weight x) 0 + floorCost xs ≤ _
        linarith [min_le_right (weight x) 0]
      exact ⟨cut,by simp [feasible,not_lt.mpr cut,found]⟩

-- Values with the largest cost for changing membership come first.
private def candidates : List ℤ := [-21, -20, -19, 21, -18, 20, -17, 19, -16, 18, -15, 17, -14, 16, -13, 15, -12, 14, -11, 13, 1, 2, -1, 3, -10, 12, -2, 4, -3, 5, -4, 6, -9, 11, -5, 7, -8, 10, -6, 8, -7, 9]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem rejected : ∀ d : Fin 22,
    feasible candidates 15 d.val ((d.val:ℤ)^2-2*d.val-945) = false := by decide +kernel

/-- No set of fifteen signed, distinct nonzero integers obeys the perimeter
and area identities at positive integral outer scale below 22. -/
theorem fifteen_width_scale_min {D : ℕ} (S : Finset ℤ) (card : S.card=15)
    (nz : 0 ∉ S) (per : ∑ z ∈ S, z = D) (area : ∑ z ∈ S, z^2 = (D:ℤ)^2) : 22 ≤ D := by
  by_contra! small
  have incl (z : ℤ) (hz : z ∈ S) : z ∈ candidates := by
    have bound := Finset.single_le_sum (f:=fun j : ℤ => j^2) (fun j _ => sq_nonneg j) hz
    rw [area] at bound
    have hi : (D:ℤ) ≤ 21 := by omega
    have cap : (D:ℤ)^2 ≤ 21^2 := by nlinarith [sq_nonneg ((D:ℤ)-21)]
    have zlo : -21 ≤ z := by nlinarith
    have zhi : z ≤ 21 := by nlinarith
    have ne : z ≠ 0 := fun e => nz (e ▸ hz)
    interval_cases z <;> first | decide | contradiction
  have weightSum : ∑ z ∈ S, weight z = (D:ℤ)^2-2*D-945 := by
    have linear : (∑ z ∈ S, 2*z) = 2*(D:ℤ) := by
      calc
        _ = 2 * ∑ z ∈ S,z := (Finset.mul_sum S (fun z : ℤ => z) 2).symm
        _ = _ := by rw [per]
    simp only [weight,Finset.sum_sub_distrib,area,linear,Finset.sum_const,card,nsmul_eq_mul]
    norm_num
  have ok := (reflected candidates S (by decide) incl).2
  rw [card,per,weightSum] at ok
  have bad := rejected ⟨D,small⟩
  simp_all

private def scale22Widths : Finset ℤ := {1,2,3,4,5,6,7,8,12,-1,-3,-4,-5,-6,-7}
private def at22 := (-22:ℤ) :: 22 :: candidates

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
private theorem needs_each_width : ∀ z ∈ scale22Widths,
    feasible (at22.erase z) 15 22 (22^2-2*22-945) = false := by decide +kernel

/-- The threshold scale has a unique possible set of signed widths. -/
theorem fifteen_widths_at_twenty_two (S : Finset ℤ) (card : S.card=15) (nz : 0 ∉ S)
    (per : ∑ z ∈ S, z = 22) (area : ∑ z ∈ S, z^2 = 22^2) :
    S = {1,2,3,4,5,6,7,8,12,-1,-3,-4,-5,-6,-7} := by
  have incl (z : ℤ) (hz : z ∈ S) : z ∈ at22 := by
    have bound := Finset.single_le_sum (f:=fun j : ℤ => j^2) (fun j _ => sq_nonneg j) hz
    rw [area] at bound
    have zlo : -22 ≤ z := by nlinarith
    have zhi : z ≤ 22 := by nlinarith
    have ne : z ≠ 0 := fun e => nz (e ▸ hz)
    interval_cases z <;> first | decide | contradiction
  have cost : ∑ z ∈ S, weight z = 22^2-2*22-945 := by
    have linear : (∑ z ∈ S, 2*z) = 2*22 := by
      calc
        _ = 2 * ∑ z ∈ S,z := (Finset.mul_sum S (fun z : ℤ => z) 2).symm
        _ = _ := by rw [per]
    simp only [weight,Finset.sum_sub_distrib,area,linear,Finset.sum_const,card,nsmul_eq_mul]
    norm_num
  change S = scale22Widths
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [card]; decide)
  intro z hz
  by_contra absent
  have sub (v : ℤ) (hv : v ∈ S) : v ∈ at22.erase z :=
    (List.mem_erase_of_ne (show v ≠ z from fun eq => absent (eq ▸ hv))).mpr (incl v hv)
  have ok := (reflected (at22.erase z) S ((by decide : at22.Nodup).erase z) sub).2
  rw [card,per,cost] at ok
  exact Bool.noConfusion (ok.symm.trans (needs_each_width z hz))

/-- The scale bound is exact for the two moment constraints. -/
theorem fifteen_width_scale_attained :
    ∃ S : Finset ℤ, S.card=15 ∧ 0 ∉ S ∧ ∑ z ∈ S,z=22 ∧ ∑ z ∈ S,z^2=22^2 := by
  exact ⟨{1,2,3,4,5,6,7,8,12,-1,-3,-4,-5,-6,-7}, by decide +kernel⟩

open Finset Set OMA.S_oeis_a290653

/-- With integral tile sides a perfect fifteen-tile dissection has outer side
at least 22. The outer side is allowed to be real in the hypotheses. -/
theorem fifteen_integral_tiles_outer_lower {L : ℝ} {S : Set Plane}
    {side : Fin 15 → ℕ} {T : Fin 15 → Set Plane}
    (outer : IsEquilateralTriangle L S) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cover : (⋃ i,T i)=S) (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ v : Plane, T j≠(fun x=>x+v) '' T i) :
    ∃ D : ℕ, 22 ≤ D ∧ (D : ℝ) = L := by
  classical
  obtain ⟨P,width⟩ := real_dissection_profile outer shape cover dis per
  obtain ⟨D,w,hDL,inj,ne,perimeter,area⟩ := P.integer_scale_moments outer.1 side width
  let U := Finset.univ.image w
  have card : U.card=15 := by simp [U,Finset.card_image_of_injective _ inj]
  have nz : (0:ℤ) ∉ U := by
    intro member
    obtain ⟨i,_,hi⟩ := mem_image.mp member
    exact ne i hi
  refine ⟨D,fifteen_width_scale_min U card nz ?_ ?_,hDL⟩
  · exact (Finset.sum_image inj.injOn).trans perimeter
  · exact (Finset.sum_image inj.injOn).trans area

end TriLower
#print axioms TriLower.fifteen_width_scale_min
#print axioms TriLower.fifteen_width_scale_attained
#print axioms TriLower.fifteen_widths_at_twenty_two
#print axioms TriLower.fifteen_integral_tiles_outer_lower
