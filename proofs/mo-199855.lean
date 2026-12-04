import OMAStatements.S_mo_199855

open Polynomial OMA.S_mo_199855 in
open scoped ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_199855.main := by
  classical
  intro D p
  have evaldiff (q : ℂ[X]) (z w : ℂ) :
      (w-z)*(difference D q).eval₂ (evalRingHom z) w = z^D*q.eval w-q.eval z*w^D := by
    let Q : Polynomial (ℂ[X]) := C (X^D) * q.map C - C q * X^D
    have he : Q.eval X = 0 := by
      simp only [Q,eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_map,eval₂_C_X]
      ring
    have hh := modByMonic_add_div Q (X-C X)
    rw [modByMonic_X_sub_C_eq_C_eval,he,C_0,zero_add] at hh
    have := congrArg (eval₂RingHom (evalRingHom z) w) hh
    have comp : (evalRingHom z).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext; simp
    simpa [difference,Q,Polynomial.eval₂_map,Polynomial.eval₂_eq_eval_map,Polynomial.map_map,comp] using this
  have invconj (z : ℂ) (h : ‖z‖=1) : z⁻¹ = conj z := by
    simp [Complex.inv_def,Complex.normSq_eq_norm_sq,h]
  have rev (z : ℂ) (hz : ‖z‖ = 1) : (conjugateNumerator D p).eval z =
      z^(2*D) * conj ((numerator D p).eval z) := by
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    simp only [conjugateNumerator,numerator,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      map_sum,map_mul,map_pow,← invconj z hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hk : i.val ≤ 2*D := Nat.lt_succ_iff.mp i.isLt
    have powers : z^(2*D) = z^(2*D-i.val)*z^i.val := by rw [← pow_add,Nat.sub_add_cancel hk]
    rw [powers,inv_pow]
    field_simp <;> ring
  have equiv' (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) (hne : z≠w) :
      curve D p z = curve D p w ↔
      (difference D (numerator D p)).eval₂ (evalRingHom z) w = 0 ∧
      (difference D (conjugateNumerator D p)).eval₂ (evalRingHom z) w = 0 := by
    have z0 : z≠0 := by intro h; simp [h] at hz
    have w0 : w≠0 := by intro h; simp [h] at hw
    have aux (q : ℂ[X]) : (difference D q).eval₂ (evalRingHom z) w = 0 ↔
        q.eval z*w^D = q.eval w*z^D := by
      have h := evaldiff q z w
      constructor
      · intro hd
        rw [hd,mul_zero] at h
        linear_combination h
      · intro hc
        rw [mul_comm (z^D),← hc,sub_self] at h
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [aux,aux]
    unfold curve
    rw [div_eq_div_iff (pow_ne_zero _ z0) (pow_ne_zero _ w0)]
    refine ⟨fun h => ⟨h,?_⟩, And.left⟩
    have ch := congrArg conj h
    simp only [map_mul,map_pow,← invconj z hz,← invconj w hw,inv_pow] at ch
    rw [rev z hz,rev w hw,two_mul,pow_add,pow_add]
    field_simp [z0,w0] at ch
    linear_combination (z^D*w^D) * ch
  refine ⟨equiv',?_⟩
  let R := crossingResultant D p
  by_cases hR : R=0
  · simp [show crossingResultant D p=0 from hR]
  simp only [if_neg (show crossingResultant D p≠0 from hR)]
  have incl : crossingValues D p ⊆ curve D p '' R.rootSet ℂ := by
    rintro v ⟨z,w,hz,hw,hne,hv,hwv⟩
    obtain ⟨h₁,h₂⟩ := (equiv' z w hz hw hne).mp (hv.trans hwv.symm)
    refine ⟨z,Polynomial.mem_rootSet.mpr ⟨hR,?_⟩,hv⟩
    let F := difference D (numerator D p)
    let G := difference D (conjugateNumerator D p)
    obtain ⟨s,t,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant F G (le_max_right 1 _) (le_max_right 1 _)
      (Or.inl (by omega))
    have e := congrArg (eval₂RingHom (evalRingHom z) w) h
    change F.eval₂ (evalRingHom z) w = 0 at h₁
    change G.eval₂ (evalRingHom z) w = 0 at h₂
    simpa [map_add,map_mul,h₁,h₂,R,crossingResultant,F,G] using e.symm
  calc
    _ ≤ _ := Set.encard_le_encard incl
    _ ≤ (R.rootSet ℂ).encard := Set.encard_image_le _ _
    _ ≤ _ := by rw [← (R.rootSet ℂ).toFinite.cast_ncard_eq]; exact_mod_cast R.ncard_rootSet_le ℂ
