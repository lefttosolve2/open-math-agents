import OMAStatements.S_mo_286183

open OMA.S_mo_286183

namespace Mo286183Proof

noncomputable def u (x : Plane) : ℝ := -(x.1 ^ 2 + x.2 ^ 2)

lemma u_concave : StrictConcaveOn ℝ Set.univ u := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
  have hd : 0 < (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
    by_contra h
    push Not at h
    have h1 : x.1 = y.1 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    have h2 : x.2 = y.2 := by nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2)]
    exact hxy (Prod.ext h1 h2)
  simp only [u, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_pos ha hb]

end Mo286183Proof

open Mo286183Proof

theorem OMA.solution : type_of% @OMA.S_mo_286183.main := by
  refine ⟨u, u, {0}, 0, by unfold u; fun_prop, u_concave, by unfold u; fun_prop, u_concave,
    fun x => ?_, rfl⟩
  simp only [Set.mem_singleton_iff, forall_eq, better]
  constructor
  · rintro rfl
    exact ⟨fun h => lt_irrefl _ h.1, fun h => lt_irrefl _ h.1⟩
  · rintro ⟨h1, _⟩
    by_contra hx
    apply h1
    have hpos : 0 < x.1 ^ 2 + x.2 ^ 2 := by
      by_contra h
      push Not at h
      apply hx
      have e1 : x.1 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      have e2 : x.2 = 0 := by nlinarith [sq_nonneg x.1, sq_nonneg x.2]
      exact Prod.ext e1 e2
    have : u x < u 0 := by simp only [u]; simp; linarith
    exact ⟨this, this⟩
