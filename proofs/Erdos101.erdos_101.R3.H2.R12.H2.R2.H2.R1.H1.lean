import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry
namespace TwoPencils


private lemma coords {x y : ℝ²} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact a
  · exact b

private lemma dep (v w : ℝ²) (hv : v ≠ 0) (h : v 0 * w 1 = v 1 * w 0) :
    ∃ c : ℝ, w = c • v := by
  by_cases hh : v 0 = 0
  · have hn : v 1 ≠ 0 := fun h' => hv (coords hh h')
    refine ⟨w 1 / v 1,coords ?_ ?_⟩
    · change w 0 = w 1 / v 1 * v 0
      rw [div_mul_eq_mul_div,eq_div_iff hn,mul_comm (w 1),mul_comm (w 0)]
      exact h.symm
    · exact (div_mul_cancel₀ _ hn).symm
  refine ⟨w 0 / v 0,coords ?_ ?_⟩
  · exact (div_mul_cancel₀ _ hh).symm
  · change w 1 = w 0 / v 0 * v 1
    rw [div_mul_eq_mul_div,eq_div_iff hh,mul_comm (w 0),mul_comm (w 1)]
    exact h

private lemma col {p u v : ℝ²} (hu : u ≠ p) :
    Collinear ℝ ({p,u,v} : Set ℝ²) ↔
      (u 0 - p 0) * (v 1 - p 1) = (u 1 - p 1) * (v 0 - p 0) := by
  rw [collinear_iff_of_mem (show p ∈ ({p,u,v} : Set ℝ²) by simp)]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨s,hs⟩ := hw u (by simp)
    obtain ⟨t,ht⟩ := hw v (by simp)
    rw [hs,ht]
    simp
    ring
  intro h
  obtain ⟨t,ht⟩ := dep (u - p) (v - p) (sub_ne_zero.mpr hu) h
  refine ⟨u - p,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0,by simp⟩
  · exact ⟨1,by simp⟩
  exact ⟨t,sub_eq_iff_eq_add.mp ht⟩

private noncomputable def det (p q r : ℝ²) :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

private lemma on_line {p q r : ℝ²} (h : p ≠ q) :
    r ∈ line[ℝ,p,q] ↔ det p q r = 0 := by
  rw [det,sub_eq_zero,← col h.symm]
  exact ⟨fun hr => collinear_triple_of_mem_affineSpan_pair
    (left_mem_affineSpan_pair ℝ p q) (right_mem_affineSpan_pair ℝ p q) hr,
    fun hc => hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) h⟩

private lemma pencil {a p q : ℝ²} (hp : a ≠ p) (hq : a ≠ q) :
    line[ℝ,a,p] = line[ℝ,a,q] ↔ det a p q = 0 := by
  rw [← on_line hp]
  constructor
  · intro h
    rw [h]
    exact right_mem_affineSpan_pair _ _ _
  exact fun h => (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair _ _ _) h hq).symm

-- Normalize the signed areas relative to the line uv. Shear the first coordinate
-- if needed so that the two centers have different first coordinates.
private noncomputable def x (t : ℝ) (p : ℝ²) := p 0 + t * p 1
private noncomputable def chart (t : ℝ) (u v p : ℝ²) : ℝ² :=
  !₂[(x t p - x t u) / det u v p,(x t p - x t v) / det u v p]

private lemma equal_coord (u v p q a : ℝ²) (t : ℝ) (ht : x t u ≠ x t v)
    (hp : det u v p ≠ 0) (hq : det u v q ≠ 0) (ha : a = u ∨ a = v) :
    (x t p - x t a) / det u v p = (x t q - x t a) / det u v q ↔ det a p q = 0 := by
  have he : (x t p - x t a) * det u v q - (x t q - x t a) * det u v p =
      (x t v - x t u) * det a p q := by
    rcases ha with rfl | rfl <;> unfold det x <;> ring
  rw [div_eq_div_iff hp hq,← sub_eq_zero,he,mul_eq_zero]
  simp [sub_ne_zero.mpr ht.symm]

-- The denominators and the constant nonzero factor cancel from the determinant test.
set_option maxHeartbeats 2200000 in
private lemma change_det (u v a b p : ℝ²) (t : ℝ)
    (ha : det u v a ≠ 0) (hb : det u v b ≠ 0) (hp : det u v p ≠ 0) :
    det (chart t u v a) (chart t u v b) (chart t u v p) =
      (x t v - x t u) ^ 2 * det a b p / (det u v a * det u v b * det u v p) := by
  have h (z : ℝ²) : chart t u v z 0 = (x t z - x t u) / det u v z := rfl
  have h' (z : ℝ²) : chart t u v z 1 = (x t z - x t v) / det u v z := rfl
  conv_lhs => unfold det
  simp only [h,h']
  field_simp
  unfold det x
  ring

end TwoPencils
open TwoPencils

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H2_R1.H1 := by
  classical
  intro T u v huv U
  have sep : ∃ t : ℝ, x t u ≠ x t v := by
    by_cases h : u 0 = v 0
    · have h' : u 1 ≠ v 1 := fun e => huv (coords h e)
      exact ⟨1,by simp [x,h,h']⟩
    exact ⟨0,by simp [x,h]⟩
  obtain ⟨t,ht⟩ := sep
  have den (p : ℝ²) (hp : p ∈ U) : det u v p ≠ 0 :=
    fun h => (mem_filter.mp hp).2 ((on_line huv).mpr h)
  have au (p : ℝ²) (hp : p ∈ U) : u ≠ p := by
    rintro rfl
    exact (mem_filter.mp hp).2 (left_mem_affineSpan_pair _ _ _)
  have av (p : ℝ²) (hp : p ∈ U) : v ≠ p := by
    rintro rfl
    exact (mem_filter.mp hp).2 (right_mem_affineSpan_pair _ _ _)
  let g := chart t u v
  have coord (p : ℝ²) (hp : p ∈ U) (q : ℝ²) (hq : q ∈ U) (i : Fin 2) :
      g p i = g q i ↔ line[ℝ,(if i = 0 then u else v),p] =
        line[ℝ,(if i = 0 then u else v),q] := by
    by_cases h : i = 0
    · rw [if_pos h,pencil (au p hp) (au q hq),h]
      exact equal_coord u v p q u t ht (den _ hp) (den _ hq) (Or.inl rfl)
    rw [if_neg h,pencil (av p hp) (av q hq),show i = 1 from by omega]
    exact equal_coord u v p q v t ht (den _ hp) (den _ hq) (Or.inr rfl)
  have inj : Set.InjOn g U := by
    intro p hp q hq he
    by_contra hn
    have hu : line[ℝ,u,p] = line[ℝ,u,q] := (coord p hp q hq 0).mp (congrArg (fun z : ℝ² => z 0) he)
    have hv : line[ℝ,v,p] = line[ℝ,v,q] := (coord p hp q hq 1).mp (congrArg (fun z : ℝ² => z 1) he)
    have eq (a : ℝ²) (ha : line[ℝ,a,p] = line[ℝ,a,q]) : a ∈ line[ℝ,p,q] := by
      have hq' : q ∈ line[ℝ,a,p] := by rw [ha]; exact right_mem_affineSpan_pair _ _ _
      rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair _ _ _) hq' hn]
      exact left_mem_affineSpan_pair _ _ _
    have hl := affineSpan_pair_eq_of_mem_of_mem_of_ne (eq u hu) (eq v hv) huv
    apply (mem_filter.mp hp).2
    rw [hl]
    exact left_mem_affineSpan_pair _ _ _
  refine ⟨g,inj,?_,coord⟩
  intro a ha b hb p hp
  by_cases hab : a = b
  · subst b
    rw [Set.pair_eq_singleton,Set.pair_eq_singleton,
      AffineSubspace.mem_affineSpan_singleton,AffineSubspace.mem_affineSpan_singleton]
    exact ⟨congrArg g,inj hp ha⟩
  have hne : g a ≠ g b := fun he => hab (inj ha hb he)
  rw [on_line hab,on_line hne]
  unfold g
  rw [change_det u v a b p t (den _ ha) (den _ hb) (den _ hp)]
  simp [div_eq_zero_iff,den _ ha,den _ hb,den _ hp,sub_ne_zero.mpr ht.symm]
