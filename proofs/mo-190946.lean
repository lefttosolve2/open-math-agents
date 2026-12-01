import OMAStatements.S_mo_190946
import Mathlib
open OMA.S_mo_190946
noncomputable section
private def T (x y : ℝ) : Polygon := [(7/25*y,24/25*y),(0,0),(x,0)]
private def P := T 5 (125/17)
private def G := T 5 5
private def Q := T (140/33) (190/33)
private def H := T 4 4
private def R := T (133/33) (133/33)
private lemma cv : ConvexPolygon P := by
  constructor
  · norm_num [P, T]
  constructor
  · norm_num [area,P,T,Finset.sum_range_succ,vertex,cross]
  intro i j k hij hjk hk
  change k < 3 at hk
  interval_cases k <;> interval_cases j <;> interval_cases i <;> norm_num [P,T,orient,cross,vertex] at *
set_option maxHeartbeats 8000000 in
private lemma steps : Step P G ∧ Step G H ∧ Step P Q ∧ Step Q R := by
  refine ⟨⟨(0, 1-5/(125/17)), (2,0), ?_, ?_⟩, ⟨(0,1/5),(1,4/5),?_,?_⟩, ⟨(0,1-(190/33)/(125/17)),(1,(140/33)/5),?_,?_⟩, ⟨(0,1-133/190),(1,133/140),?_,?_⟩⟩ <;>
    norm_num [Bisects,valid,arclength,perimeter,edge,distance,vertex,Finset.sum_range_succ,piece,endpoint,interpolate,P,G,Q,R,H,T,List.range_succ]
set_option maxHeartbeats 8000000 in
private lemma major {S : Polygon} (hs : Step P S) (h : area G ≤ area S) : S = G := by
  rcases hs with ⟨⟨i,u⟩,⟨j,v⟩,⟨⟨hi,hu,hu'⟩,⟨hj,hv,hv'⟩,hd⟩,rfl⟩
  change i < 3 at hi
  change j < 3 at hj
  change 0 ≤ u at hu
  change u < 1 at hu'
  change 0 ≤ v at hv
  change v < 1 at hv'
  interval_cases i <;> interval_cases j <;>
    norm_num [arclength,perimeter,edge,distance,vertex,P,T,Finset.sum_range_succ,abs_eq (by norm_num : (0:ℝ) ≤ 10)] at hd <;>
    rcases hd with hd|hd <;> try (exfalso; linarith)
  all_goals by_cases hz : v = 0
  all_goals norm_num [piece,endpoint,interpolate,area,vertex,cross,P,G,T,Finset.sum_range_succ,List.range_succ,hz] at h
  all_goals norm_num [piece,endpoint,interpolate,vertex,P,G,T,List.range_succ,hz]
  all_goals try linarith
  all_goals try have hvp : 0 < v := lt_of_le_of_ne hv (Ne.symm hz)
  all_goals try (exfalso; nlinarith [mul_nonneg hu hv, mul_nonneg (sub_nonneg.mpr hu'.le) hv, mul_nonneg hu (sub_nonneg.mpr hv'.le), mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hv'.le),congrArg (fun z : ℝ => z * u) hd, congrArg (fun z : ℝ => z * v) hd, sq_nonneg (v-1)])
  all_goals try (constructor <;> linarith)
set_option maxHeartbeats 8000000 in
private lemma bound {S : Polygon} (hs : Step G S) : area S ≤ area H := by
  rcases hs with ⟨⟨i,u⟩,⟨j,v⟩,⟨⟨hi,hu,hu'⟩,⟨hj,hv,hv'⟩,hd⟩,rfl⟩
  change i < 3 at hi
  change j < 3 at hj
  change 0 ≤ u at hu
  change u < 1 at hu'
  change 0 ≤ v at hv
  change v < 1 at hv'
  interval_cases i <;> interval_cases j <;>
    norm_num [arclength,perimeter,edge,distance,vertex,G,T,Finset.sum_range_succ,abs_eq (by norm_num : (0:ℝ) ≤ 8)] at hd <;>
    rcases hd with hd|hd <;> try (exfalso; linarith)
  all_goals by_cases hz : v = 0
  all_goals norm_num [piece,endpoint,interpolate,area,vertex,cross,H,G,T,Finset.sum_range_succ,List.range_succ,hz]
  all_goals try nlinarith [mul_nonneg hu hv, mul_nonneg (sub_nonneg.mpr hu'.le) hv, mul_nonneg hu (sub_nonneg.mpr hv'.le), mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hv'.le),congrArg (fun z : ℝ => z * u) hd, congrArg (fun z : ℝ => z * v) hd, sq_nonneg (v-4/5)]

theorem OMA.solution : type_of% @OMA.S_mo_190946.main := by
  have g : GreedyStep P G := ⟨steps.1, fun S hs => by by_contra! hn; simpa [major hs hn.le] using hn⟩
  refine ⟨P,Q,R,cv,steps.2.2.1,steps.2.2.2,⟨G,H,g,steps.2.1,fun _ => bound⟩,?_⟩
  intro s t hs ht
  have he := major hs.1 (hs.2 G steps.1)
  subst s
  exact lt_of_le_of_lt (bound ht.1) (by norm_num [area,H,R,T,Finset.sum_range_succ,vertex,cross])
