import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1_H4_R1

-- Credit: @LordMike, parent reduction cbda8b24797ee2fe4729f7fec5f1da09256b08d7,
-- and its informal moment plan (related graph-transform PR #61037).
-- Independently written Fourier moment expansions and maximum-coefficient argument.

namespace U1Affine

open Finset
open scoped BigOperators

variable {p : ℕ} [NeZero p]

noncomputable def chi (z : ZMod p) : ℂ := ZMod.stdAddChar z

lemma chi_zero : chi (0 : ZMod p) = 1 := by
  exact AddChar.map_zero_eq_one _

lemma chi_add (a b : ZMod p) : chi (a+b) = chi a * chi b :=
  AddChar.map_add_eq_mul _ _ _

lemma chi_star (a : ZMod p) : star (chi a) = chi (-a) := by
  simp only [chi,ZMod.stdAddChar_apply,Complex.star_def,
    AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle a)).symm

lemma chi_exp (a : ZMod p) :
    chi a = Complex.exp (2*Real.pi*Complex.I*(a.val : ℂ)/(p : ℂ)) := by
  simpa only [chi,Int.cast_natCast,ZMod.natCast_zmod_val] using
    ZMod.stdAddChar_coe (N := p) (a.val : ℤ)

lemma orthogonality (a : ZMod p) :
    ∑ r : ZMod p, chi (r*a) = if a = 0 then (p : ℂ) else 0 := by
  classical
  split_ifs with ha
  · subst a
    simp [chi,AddChar.map_zero_eq_one,ZMod.card]
  · simpa only [chi,AddChar.mulShift_apply,mul_comm] using
      AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar p) ha)

lemma orthogonality_pair (a b : ZMod p) :
    ∑ t : ZMod p × ZMod p, chi (t.1*a+t.2*b) =
      if a = 0 ∧ b = 0 then (p : ℂ)^2 else 0 := by
  classical
  calc
    _ = (∑ r : ZMod p, chi (r*a)) * (∑ s : ZMod p, chi (s*b)) := by
      simp only [Fintype.sum_prod_type,chi_add,Finset.sum_mul_sum]
    _ = _ := by
      rw [orthogonality,orthogonality]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha,hb,pow_two]

lemma ofReal_norm_sq (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z*star z := by
  rw [Complex.star_def,Complex.mul_conj]
  congr 1
  exact (Complex.normSq_eq_norm_sq z).symm

lemma ofReal_norm_four (z : ℂ) : ((‖z‖^4 : ℝ) : ℂ) = star z*star z*z*z := by
  calc
    _ = ((‖z‖^2 : ℝ) : ℂ) * ((‖z‖^2 : ℝ) : ℂ) := by push_cast; ring
    _ = (z*star z)*(z*star z) := by simp only [ofReal_norm_sq]
    _ = _ := by ring

noncomputable def coeff (ξ : ZMod p → ZMod p) (t : ZMod p × ZMod p) : ℂ :=
  ∑ h : ZMod p, chi (t.1*h+t.2*ξ h)

lemma coeff_zero_second (ξ : ZMod p → ZMod p) (r : ZMod p) :
    coeff ξ (r,0) = if r = 0 then (p : ℂ) else 0 := by
  simp only [coeff,zero_mul,add_zero]
  simpa only [mul_comm] using orthogonality r

lemma norm_sq_expand (ξ : ZMod p → ZMod p) (t : ZMod p × ZMod p) :
    ((‖coeff ξ t‖^2 : ℝ) : ℂ) =
      ∑ q : ZMod p × ZMod p,
        chi (t.1*(q.1-q.2)+t.2*(ξ q.1-ξ q.2)) := by
  classical
  rw [ofReal_norm_sq]
  simp only [coeff,star_sum,chi_star,sum_mul_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [← chi_add]
  congr 1
  ring

lemma norm_four_expand (ξ : ZMod p → ZMod p) (t : ZMod p × ZMod p) :
    ((‖coeff ξ t‖^4 : ℝ) : ℂ) =
      ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
        chi (t.1*(q.1+q.2.1-q.2.2.1-q.2.2.2)+
          t.2*(ξ q.1+ξ q.2.1-ξ q.2.2.1-ξ q.2.2.2)) := by
  classical
  rw [ofReal_norm_four]
  simp only [coeff,star_sum,chi_star,sum_mul,mul_sum,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro d hd
  rw [← chi_add,← chi_add,← chi_add]
  congr 1
  ring

noncomputable def energy (ξ : ZMod p → ZMod p) : ℕ := by
  classical
  exact ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
    fun q => q.1+q.2.1=q.2.2.1+q.2.2.2 ∧
      ξ q.1+ξ q.2.1=ξ q.2.2.1+ξ q.2.2.2).card

lemma second_moment_complex (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p × ZMod p, ((‖coeff ξ t‖^2 : ℝ) : ℂ)) = (p : ℂ)^3 := by
  classical
  calc
    _ = ∑ q : ZMod p × ZMod p, ∑ t : ZMod p × ZMod p,
        chi (t.1*(q.1-q.2)+t.2*(ξ q.1-ξ q.2)) := by
      simp_rw [norm_sq_expand]
      rw [sum_comm]
    _ = ∑ q : ZMod p × ZMod p, if q.1=q.2 then (p : ℂ)^2 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [orthogonality_pair]
      by_cases h : q.1=q.2
      · simp [h]
      · simp [h,sub_eq_zero]
    _ = (p : ℂ)^3 := by
      simp [Fintype.sum_prod_type,ZMod.card]
      ring

lemma second_moment (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p × ZMod p, ‖coeff ξ t‖^2) = (p : ℝ)^3 := by
  exact_mod_cast second_moment_complex ξ

lemma fourth_moment_complex (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p × ZMod p, ((‖coeff ξ t‖^4 : ℝ) : ℂ)) =
      (p : ℂ)^2 * (energy ξ : ℂ) := by
  classical
  calc
    _ = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
      ∑ t : ZMod p × ZMod p,
        chi (t.1*(q.1+q.2.1-q.2.2.1-q.2.2.2)+
          t.2*(ξ q.1+ξ q.2.1-ξ q.2.2.1-ξ q.2.2.2)) := by
      simp_rw [norm_four_expand]
      rw [sum_comm]
    _ = ∑ q : ZMod p × ZMod p × ZMod p × ZMod p,
      if q.1+q.2.1=q.2.2.1+q.2.2.2 ∧
          ξ q.1+ξ q.2.1=ξ q.2.2.1+ξ q.2.2.2
        then (p : ℂ)^2 else 0 := by
      apply sum_congr rfl
      intro q hq
      rw [orthogonality_pair]
      simp only [sub_sub,sub_eq_zero]
    _ = (p : ℂ)^2 * (energy ξ : ℂ) := by
      rw [← sum_filter]
      simp [energy,sum_const,nsmul_eq_mul,mul_comm]

lemma fourth_moment (ξ : ZMod p → ZMod p) :
    (∑ t : ZMod p × ZMod p, ‖coeff ξ t‖^4) =
      (p : ℝ)^2 * (energy ξ : ℝ) := by
  exact_mod_cast fourth_moment_complex ξ

lemma trivial_fourth_moment (ξ : ZMod p → ZMod p) :
    (∑ r : ZMod p, ‖coeff ξ (r,0)‖^4) = (p : ℝ)^4 := by
  classical
  calc
    _ = ∑ r : ZMod p, if r=0 then (p : ℝ)^4 else 0 := by
      apply sum_congr rfl
      intro r hr
      by_cases h : r=0 <;> simp [coeff_zero_second,h]
    _ = _ := by simp

lemma nontrivial_fourth_moment (ξ : ZMod p → ZMod p) :
    (∑ t ∈ (univ : Finset (ZMod p × ZMod p)).filter (fun t => t.2≠0),
      ‖coeff ξ t‖^4) + (p : ℝ)^4 = (p : ℝ)^2 * (energy ξ : ℝ) := by
  classical
  rw [← trivial_fourth_moment ξ,← fourth_moment ξ]
  simp only [sum_filter,Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  calc
    (∑ s : ZMod p, if s≠0 then ‖coeff ξ (r,s)‖^4 else 0) + ‖coeff ξ (r,0)‖^4
      = (∑ s : ZMod p, if s≠0 then ‖coeff ξ (r,s)‖^4 else 0) +
          (∑ s : ZMod p, if s=0 then ‖coeff ξ (r,s)‖^4 else 0) := by simp
    _ = ∑ s : ZMod p, ‖coeff ξ (r,s)‖^4 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro s hs
      by_cases h : s=0 <;> simp [h]

lemma graph_bias (ξ : ZMod p → ZMod p) [Fact p.Prime] :
    ∃ t : ZMod p × ZMod p, t.2≠0 ∧
      (energy ξ : ℝ) - (p : ℝ)^2 ≤ (p : ℝ) * ‖coeff ξ t‖^2 := by
  classical
  let T : Finset (ZMod p × ZMod p) := univ.filter (fun t => t.2≠0)
  have hT : T.Nonempty := ⟨(0,1),by simp [T]⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image T (fun u => ‖coeff ξ u‖^2) hT
  refine ⟨t,(mem_filter.mp ht).2,?_⟩
  have hsum : (∑ u ∈ T, ‖coeff ξ u‖^4) ≤
      ‖coeff ξ t‖^2 * (p : ℝ)^3 := by
    calc
      _ ≤ ∑ u ∈ T, ‖coeff ξ t‖^2 * ‖coeff ξ u‖^2 := by
        apply sum_le_sum
        intro u hu
        calc
          ‖coeff ξ u‖^4 = ‖coeff ξ u‖^2 * ‖coeff ξ u‖^2 := by ring
          _ ≤ ‖coeff ξ t‖^2 * ‖coeff ξ u‖^2 :=
            mul_le_mul_of_nonneg_right (hmax u hu) (sq_nonneg _)
      _ = ‖coeff ξ t‖^2 * (∑ u ∈ T, ‖coeff ξ u‖^2) := by rw [mul_sum]
      _ ≤ ‖coeff ξ t‖^2 * (∑ u : ZMod p × ZMod p, ‖coeff ξ u‖^2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = ‖coeff ξ t‖^2 * (p : ℝ)^3 := by rw [second_moment]
  have hm := nontrivial_fourth_moment ξ
  change (∑ u ∈ T, ‖coeff ξ u‖^4) + (p : ℝ)^4 = _ at hm
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.Prime.pos (Fact.out : p.Prime)
  have hscaled : (p : ℝ)^2 * ((energy ξ : ℝ) - (p : ℝ)^2) ≤
      (p : ℝ)^2 * ((p : ℝ)*‖coeff ξ t‖^2) := by
    nlinarith [hm,hsum]
  exact le_of_mul_le_mul_left hscaled (sq_pos_of_pos hp)

end U1Affine

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro p hp ξ
  obtain ⟨⟨r,s⟩,hs,hb⟩ := U1Affine.graph_bias ξ
  refine ⟨r,s,hs,?_⟩
  simpa only [U1Affine.energy,U1Affine.coeff,U1Affine.chi_exp] using hb
