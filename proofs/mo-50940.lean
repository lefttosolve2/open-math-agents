import OMAStatements.S_mo_50940

open OMA.S_mo_50940

lemma key_eq (t t' : ℚˣ) (C : WeierstrassCurve.VariableChange ℚ)
    (h : C • branchModel 0 1 3 t = branchModel 0 1 3 t') :
    ∃ w : ℚ, (t' : ℚ) = w ^ 2 * t := by
  have h1 := congrArg WeierstrassCurve.a₁ h
  have h2 := congrArg WeierstrassCurve.a₂ h
  have h3 := congrArg WeierstrassCurve.a₃ h
  have h4 := congrArg WeierstrassCurve.a₄ h
  have h6 := congrArg WeierstrassCurve.a₆ h
  simp only [WeierstrassCurve.variableChange_def, branchModel] at h1 h2 h3 h4 h6
  set v : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ) with hv
  have hv0 : v ≠ 0 := Units.ne_zero _
  set T : ℚ := (t : ℚ)
  set T' : ℚ := (t' : ℚ)
  have hT : T ≠ 0 := Units.ne_zero _
  have hs : C.s = 0 := by
    have : v * (2 * C.s) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hv0
    · linarith
  have ht : C.t = 0 := by
    have : v ^ 3 * (2 * C.t) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hv0
    · linarith
  simp only [hs, ht] at h2 h4 h6
  have e6 : v ^ 6 * (C.r * ((C.r - T) * (C.r - 3 * T))) = 0 := by
    linear_combination h6
  have hv6 : v ^ 6 ≠ 0 := pow_ne_zero _ hv0
  rcases mul_eq_zero.1 e6 with h | h
  · exact absurd h hv6
  rcases mul_eq_zero.1 h with hr | h
  · refine ⟨v, ?_⟩
    rw [hr] at h2
    linear_combination (1/4 : ℚ) * h2
  rcases mul_eq_zero.1 h with hr | hr
  · refine ⟨v / 2, ?_⟩
    have : C.r = T := by linarith
    rw [this] at h2
    linear_combination (1/4 : ℚ) * h2
  · exfalso
    have : C.r = 3 * T := by linarith
    rw [this] at h2 h4
    have hT' : T' = -5 / 4 * v ^ 2 * T := by linear_combination (1/4 : ℚ) * h2
    rw [hT'] at h4
    have h7 : v ^ 4 * T ^ 2 * (6 - 75 / 16) = 0 := by linear_combination h4
    have h8 : v ^ 4 * T ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv0) (pow_ne_zero _ hT)
    rcases mul_eq_zero.1 h7 with h | h
    · exact h8 h
    · norm_num at h

lemma elliptic (t : ℚˣ) : (branchModel 0 1 3 t).IsElliptic := by
  refine ⟨?_⟩
  have : (branchModel 0 1 3 t).Δ = 576 * (t : ℚ) ^ 6 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, branchModel]
    ring
  rw [this, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Units.ne_zero _))

lemma not_sq_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (w : ℚ)
    (h : (p : ℚ) = w ^ 2 * q) : False := by
  haveI := Fact.mk hq
  haveI := Fact.mk hp
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
    exact hp.ne_zero h
  have h' := congrArg (padicValRat q) h
  rw [padicValRat.mul (pow_ne_zero _ hw) (by exact_mod_cast hq.ne_zero), padicValRat.pow _,
    padicValRat.self hq.one_lt, ← padicValRat_of_nat, padicValNat_primes (Ne.symm hpq)] at h'
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro H
  have hfin := H 0 1 3 (by norm_num) (by norm_num) (by norm_num)
  have := Nat.infinite_setOfPred_prime.to_subtype
  let u : {p : ℕ | p.Prime} → ℚˣ := fun p =>
    Units.mk0 (p.1 : ℚ) (by exact_mod_cast p.2.ne_zero)
  refine Set.infinite_of_injective_forall_mem
    (f := fun p : {p : ℕ | p.Prime} => curveClass (branchModel 0 1 3 (u p))) ?_ ?_ hfin
  · intro p q hpq
    have := Quotient.exact hpq
    obtain ⟨C, hC⟩ : branchModel 0 1 3 (u p) ∈
        MulAction.orbit (WeierstrassCurve.VariableChange ℚ) (branchModel 0 1 3 (u q)) := this
    obtain ⟨w, hw⟩ := key_eq _ _ C hC
    by_contra hne
    have hne' : p.1 ≠ q.1 := fun h => hne (Subtype.ext h)
    exact not_sq_mul p.1 q.1 p.2 q.2 hne' w hw
  · intro p
    exact ⟨u p, elliptic _, rfl⟩
