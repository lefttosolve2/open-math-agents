import OMAStatements.S_mo_294898

namespace OMA.W_mo_294898

open Configuration OMA.S_mo_294898

variable (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
  [∀ (p : P) (l : L), Decidable (p ∈ l)]

lemma card_filter (l : L) :
    (Finset.univ.filter (fun p : P => p ∈ l)).card = ProjectivePlane.order P L + 1 := by
  rw [← ProjectivePlane.pointCount_eq (P := P) (L := L) l, Configuration.pointCount,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma sq (l : L) : ∑ p, vec P L l p ^ 2 = 1 := by
  have h0 : (0:ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have : ∀ p, vec P L l p ^ 2 =
      if p ∈ l then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
    intro p; unfold vec; split_ifs
    · rw [div_pow, Real.sq_sqrt h0.le]; simp
    · simp
  simp_rw [this]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, card_filter, nsmul_eq_mul, add_zero]
  push_cast
  exact mul_one_div_cancel h0.ne'

omit [Fintype L] in
lemma inner (l l' : L) (h : l ≠ l') :
    ∑ p, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
  classical
  have h0 : (0:ℝ) < (ProjectivePlane.order P L : ℝ) + 1 := by positivity
  have hm := HasPoints.mkPoint_ax (P := P) h
  have : ∀ p, vec P L l p * vec P L l' p =
      if p = HasPoints.mkPoint h then 1 / ((ProjectivePlane.order P L : ℝ) + 1) else 0 := by
    intro p; unfold vec
    by_cases h1 : p ∈ l
    · by_cases h2 : p ∈ l'
      · have e : p = HasPoints.mkPoint h :=
          (Nondegenerate.eq_or_eq h1 hm.1 h2 hm.2).resolve_right h
        rw [if_pos h1, if_pos h2, if_pos e, div_mul_div_comm, Real.mul_self_sqrt h0.le, one_mul]
      · have e : p ≠ HasPoints.mkPoint h := fun e => h2 (e ▸ hm.2)
        rw [if_neg h2, if_neg e, mul_zero]
    · have e : p ≠ HasPoints.mkPoint h := fun e => h1 (e ▸ hm.1)
      rw [if_neg h1, if_neg e, zero_mul]
  simp_rw [this]
  simp

end OMA.W_mo_294898

theorem OMA.solution : type_of% @OMA.S_mo_294898.main := by
  intro P L _ _ _ _ _
  refine ⟨Configuration.ProjectivePlane.card_points P L, Configuration.ProjectivePlane.card_lines P L, ?_,
    OMA.W_mo_294898.sq P L, OMA.W_mo_294898.inner P L⟩
  intro l l' heq
  by_contra h
  have h1 := OMA.W_mo_294898.inner P L l l' h
  rw [← heq] at h1
  have h2 := OMA.W_mo_294898.sq P L l
  simp_rw [pow_two] at h2
  rw [h2] at h1
  have h3 := Configuration.ProjectivePlane.one_lt_order P L
  have h4 : (1:ℝ) < (Configuration.ProjectivePlane.order P L : ℝ) := by exact_mod_cast h3
  have h0 : (0:ℝ) < (Configuration.ProjectivePlane.order P L : ℝ) + 1 := by positivity
  rw [eq_div_iff h0.ne'] at h1
  linarith
