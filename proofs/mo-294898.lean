import OMAStatements.S_mo_294898

/-!
Independent formalization of the known finite-projective-plane incidence-vector
construction stated by yberman in MathOverflow294898.
Source: https://mathoverflow.net/questions/294898 (CC BY-SA).
Formal statement: @zarnab222-dev, PR117183.
-/

namespace D8Projective
open OMA.S_mo_294898 Configuration

variable (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
  [∀ (p : P) (l : L), Decidable (p ∈ l)]

noncomputable def c : ℝ := 1 / Real.sqrt ((ProjectivePlane.order P L : ℝ)+1)

lemma qpos : 0 < (ProjectivePlane.order P L : ℝ)+1 := by positivity

lemma c_sq : c P L ^ 2 = 1 / ((ProjectivePlane.order P L : ℝ)+1) := by
  unfold c
  rw [div_pow,one_pow,Real.sq_sqrt (le_of_lt (qpos P L))]

lemma line_card (l : L) :
    (Finset.univ.filter fun p : P => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  classical
  rw [← Fintype.card_subtype (fun p : P => p ∈ l),← Nat.card_eq_fintype_card]
  exact ProjectivePlane.pointCount_eq P l

lemma unit_norm (l : L) : ∑ p, vec P L l p ^ 2 = 1 := by
  classical
  have hv (p : P) : vec P L l p ^ 2 = if p ∈ l then c P L ^ 2 else 0 := by
    by_cases h : p ∈ l <;> simp [vec,c,h]
  calc
    ∑ p, vec P L l p ^ 2 =
        ((Finset.univ.filter fun p : P => p ∈ l).card : ℝ) * c P L ^ 2 := by
      simp_rw [hv]
      simp only [Finset.sum_ite,Finset.sum_const,nsmul_eq_mul,mul_zero,add_zero]
    _ = ((ProjectivePlane.order P L : ℝ)+1) * c P L ^ 2 := by rw [line_card];push_cast;rfl
    _ = 1 := by rw [c_sq];exact mul_one_div_cancel (ne_of_gt (qpos P L))

lemma pair_inner (l l' : L) (hne : l≠l') :
    ∑ p, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ)+1) := by
  classical
  obtain ⟨a,ha,huniq⟩ := HasPoints.existsUnique_point P L l l' hne
  have hv (p : P) : vec P L l p * vec P L l' p = if p=a then c P L ^ 2 else 0 := by
    by_cases hp : p=a
    · subst p
      simp [vec,c,ha.1,ha.2,pow_two]
    · have hnot : ¬(p∈l ∧ p∈l') := fun h => hp (huniq p h)
      rcases not_and_or.mp hnot with h1 | h2
      · simp [vec,c,h1,hp]
      · simp [vec,c,h2,hp]
  calc
    ∑ p, vec P L l p * vec P L l' p = c P L ^ 2 := by simp_rw [hv];simp
    _ = 1 / ((ProjectivePlane.order P L : ℝ)+1) := c_sq P L

lemma injective_vec : Function.Injective (vec P L) := by
  intro l l' he
  by_contra hne
  have hinner : ∑ p, vec P L l p * vec P L l' p = 1 := by
    rw [← he]
    simpa only [pow_two] using unit_norm P L l
  have hi := pair_inner P L l l' hne
  rw [hinner] at hi
  have horder : (1 : ℝ) < (ProjectivePlane.order P L : ℝ) := by
    exact_mod_cast ProjectivePlane.one_lt_order P L
  have heq := (eq_div_iff (ne_of_gt (qpos P L))).mp hi
  nlinarith

end D8Projective

open Configuration OMA.S_mo_294898

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  exact ⟨ProjectivePlane.card_points P L,ProjectivePlane.card_lines P L,
    D8Projective.injective_vec P L,D8Projective.unit_norm P L,D8Projective.pair_inner P L⟩

