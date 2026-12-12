import OMAStatements.S_mo_316982
import Mathlib

-- Problem: mo-316982
-- Upstream: https://mathoverflow.net/questions/316982
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


namespace OMA.Aux_mo_316982

open scoped Padic
open Module Polynomial OMA.S_mo_316982

private noncomputable def quartic : K[X] := X ^ 4 + C 9

private theorem quartic_degree : quartic.natDegree = 4 := by
  unfold quartic
  exact natDegree_X_pow_add_C

private theorem quartic_monic : quartic.Monic := by
  unfold quartic
  exact monic_X_pow_add_C _ (by decide)

private theorem valuation_neg (x : K) : Padic.valuation (-x) = Padic.valuation x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h := Padic.valuation_mul (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hx
    have hu : Padic.valuation (-1 : K) = 0 := by
      have h := Padic.valuation_pow (-1 : K) 2
      norm_num [neg_sq] at h
      omega
    simpa [hu] using h

private theorem valuation_nine : Padic.valuation (9 : K) = 2 := by
  rw [show (9 : K) = 3 ^ 2 by norm_num, Padic.valuation_pow, show Padic.valuation (3 : K) = 1 from Padic.valuation_p (p := 3)]
  decide

private theorem valuation_six : Padic.valuation (6 : K) = 1 := by
  have htwo : Padic.valuation (2 : K) = 0 := by
    rw [Padic.valuation_ofNat, padicValNat.eq_zero_of_not_dvd (by decide)]
    rfl
  rw [show (6 : K) = 3 * 2 by norm_num,
    Padic.valuation_mul (by norm_num) (by norm_num), show Padic.valuation (3 : K) = 1 from Padic.valuation_p (p := 3), htwo, add_zero]

private theorem no_square_neg_one (x : K) : x ^ 2 ≠ -1 := by
  intro hx
  have hv := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, valuation_neg, Padic.valuation_one] at hv
  let y : ℤ_[3] := ⟨x, (Padic.norm_le_one_iff_val_nonneg x).2 (by omega)⟩
  have hy : y ^ 2 = -1 := by
    apply Subtype.ext
    exact hx
  have hz : (PadicInt.toZMod y) ^ 2 = -1 := by
    simpa only [map_pow, map_neg, map_one] using congrArg PadicInt.toZMod hy
  generalize PadicInt.toZMod y = z at hz
  have h : ∀ z : ZMod 3, z ^ 2 ≠ -1 := by decide
  exact h z hz

private theorem no_square_neg_nine (x : K) : x ^ 2 ≠ -9 := by
  intro hx
  apply no_square_neg_one (x / 3)
  rw [div_pow, hx]
  norm_num

private theorem no_square_six (x : K) : x ^ 2 ≠ 6 := by
  intro hx
  have h := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, valuation_six] at h
  omega

private theorem no_square_neg_six (x : K) : x ^ 2 ≠ -6 := by
  intro hx
  have h := congrArg Padic.valuation hx
  rw [Padic.valuation_pow, valuation_neg, valuation_six] at h
  omega

private theorem quartic_irreducible : Irreducible quartic := by
  have hq1 : quartic ≠ 1 := by
    intro h
    simpa [h] using quartic_degree
  rw [quartic_monic.irreducible_iff_lt_natDegree_lt hq1, quartic_degree]
  intro q hq hdeg hdvd
  have hd : q.natDegree = 1 ∨ q.natDegree = 2 := by
    simp only [Finset.mem_Ioc] at hdeg
    omega
  rcases hd with hd | hd
  · rw [hq.eq_X_add_C hd] at hdvd
    have he : quartic.IsRoot (-q.coeff 0) := by
      apply IsRoot.dvd _ hdvd
      simp [IsRoot]
    apply no_square_neg_nine ((-q.coeff 0) ^ 2)
    rw [IsRoot, quartic, eval_add, eval_pow, eval_X, eval_C] at he
    linear_combination he
  · obtain ⟨r, hr⟩ := hdvd
    have hqm : (q * r).Monic := hr ▸ quartic_monic
    have hrm := hq.of_mul_monic_left hqm
    have hrd : r.natDegree = 2 := by
      have h := congrArg natDegree hr
      rw [quartic_degree, natDegree_mul hq.ne_zero hrm.ne_zero, hd] at h
      omega
    have hq2 : q.coeff 2 = 1 := hd ▸ hq.coeff_natDegree
    have hr2 : r.coeff 2 = 1 := hrd ▸ hrm.coeff_natDegree
    have hq3 : q.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hr3 : r.coeff 3 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h0 := congrArg (fun p : K[X] => p.coeff 0) hr
    have h1 := congrArg (fun p : K[X] => p.coeff 1) hr
    have h2 := congrArg (fun p : K[X] => p.coeff 2) hr
    have h3 := congrArg (fun p : K[X] => p.coeff 3) hr
    change quartic.coeff 0 = (q * r).coeff 0 at h0
    change quartic.coeff 1 = (q * r).coeff 1 at h1
    change quartic.coeff 2 = (q * r).coeff 2 at h2
    change quartic.coeff 3 = (q * r).coeff 3 at h3
    simp [quartic, coeff_X_pow] at h0
    simp [quartic, coeff_X_pow, mul_coeff_one] at h1
    simp [quartic, coeff_X_pow, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hq2, hr2] at h2
    simp [quartic, coeff_X_pow, coeff_mul, Finset.Nat.sum_antidiagonal_succ, hq2, hr2,
      hq3, hr3] at h3
    have ha : r.coeff 1 = -q.coeff 1 := by linear_combination -h3
    rw [ha] at h1 h2
    by_cases hz : q.coeff 1 = 0
    · simp [hz] at h2
      apply no_square_neg_nine (q.coeff 0)
      linear_combination h0 - q.coeff 0 * h2
    · have hprod : q.coeff 1 * (r.coeff 0 - q.coeff 0) = 0 := by
        linear_combination -h1
      have he := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hz)
      rw [he] at h0 h2
      have hfac : (q.coeff 0 - 3) * (q.coeff 0 + 3) = 0 := by
        linear_combination -h0
      rcases mul_eq_zero.mp hfac with hb | hb
      · have hb := sub_eq_zero.mp hb
        apply no_square_six (q.coeff 1)
        linear_combination h2 + 2 * hb
      · apply no_square_neg_six (q.coeff 1)
        linear_combination h2 + 2 * hb

private noncomputable def shift : Module.End K W where
  toFun x := ![-9 * x 3, x 0, x 1, x 2]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply, mul_add]
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, mul_left_comm]

private theorem shift_four (x : W) : (shift ^ 4) x = (-9 : K) • x := by
  change shift (shift (shift (shift x))) = _
  funext i
  fin_cases i <;> rfl

private theorem aeval_quartic {M : Type*} [AddCommGroup M] [Module K M]
    (g : Module.End K M) (hg : ∀ x, (g ^ 4) x = (-9 : K) • x) :
    aeval g quartic = 0 := by
  apply LinearMap.ext
  intro x
  simp [quartic, Algebra.algebraMap_eq_smul_one, hg]

private theorem shift_charpoly : shift.charpoly = quartic := by
  have hm := minpoly.eq_of_irreducible_of_monic quartic_irreducible
    (aeval_quartic shift shift_four) quartic_monic
  refine eq_of_monic_of_dvd_of_natDegree_le quartic_monic shift.charpoly_monic
    (hm.symm ▸ LinearMap.minpoly_dvd_charpoly shift) ?_
  rw [quartic_degree, LinearMap.charpoly_natDegree]
  exact le_of_eq (by simp [W, finrank_fintype_fun_eq_card])

private theorem restrict_four {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : Module.End F M) (c : F) (hf : ∀ x, (f ^ 4) x = c • x)
    (S : Submodule F M) (hS : ∀ x ∈ S, f x ∈ S) (x : S) :
    ((f.restrict hS) ^ 4) x = c • x := by
  apply Subtype.ext
  rw [Module.End.pow_restrict 4 hS]
  exact hf (x : M)

private theorem irreducible_degree_bound {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] [FiniteDimensional F M] [Nontrivial M] (g : Module.End F M)
    {p : F[X]} (hi : Irreducible p) (hm : p.Monic) (ha : aeval g p = 0) :
    p.natDegree ≤ finrank F M := by
  have hp := minpoly.eq_of_irreducible_of_monic hi ha hm
  have hd : p ∣ g.charpoly := hp.symm ▸ LinearMap.minpoly_dvd_charpoly g
  rw [← LinearMap.charpoly_natDegree g]
  exact natDegree_le_of_dvd hd g.charpoly_monic.ne_zero

private theorem stable_trivial (S : Submodule K W) (hS : ∀ x ∈ S, shift x ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hb : S = ⊥
  · exact Or.inl hb
  right
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hb
  have ha : aeval (shift.restrict hS) quartic = 0 :=
    aeval_quartic _ (restrict_four shift (-9) shift_four S hS)
  have hd := irreducible_degree_bound (shift.restrict hS) quartic_irreducible quartic_monic ha
  rw [quartic_degree] at hd
  apply Submodule.eq_top_of_finrank_eq
  have hW : finrank K W = 4 := by simp [W, finrank_fintype_fun_eq_card]
  rw [hW]
  exact (S.finrank_le.trans_eq hW).antisymm hd

private theorem shift_det : LinearMap.det shift = 9 := by
  rw [LinearMap.det_eq_sign_charpoly_coeff, shift_charpoly]
  norm_num [quartic, W, coeff_X_pow, finrank_fintype_fun_eq_card]

private theorem weak_of_finrank_two (T : Submodule K W) (hT : finrank K T = 2) :
    Weak shift T := by
  refine ⟨by rw [shift_det, valuation_nine, hT]; rfl, ?_⟩
  intro S hS
  rcases stable_trivial S hS with rfl | rfl
  · rw [bot_inf_eq, finrank_bot, LinearMap.det_eq_one_of_finrank_eq_zero
      (finrank_bot K W), Padic.valuation_one]
    exact le_rfl
  · have heq : shift.restrict hS =
        (Submodule.topEquiv (R := K) (M := W)).symm.toLinearMap ∘ₗ shift ∘ₗ
          (Submodule.topEquiv (R := K) (M := W)).toLinearMap := by
      apply LinearMap.ext
      intro x
      rfl
    have hdet : (shift.restrict hS).det = shift.det := by
      simpa only [heq, LinearEquiv.symm_symm] using
        LinearMap.det_conj shift (Submodule.topEquiv (R := K) (M := W)).symm
    rw [top_inf_eq, hT, hdet, shift_det, valuation_nine]
    exact le_rfl

private noncomputable def evenPlane : (Fin 2 → K) →ₗ[K] W where
  toFun x := ![x 0, 0, x 1, 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply]

private noncomputable def firstPlane : (Fin 2 → K) →ₗ[K] W where
  toFun x := ![x 0, x 1, 0, 0]
  map_add' x y := by
    funext i
    fin_cases i <;> simp [Pi.add_apply]
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply]

private theorem evenPlane_finrank : finrank K evenPlane.range = 2 := by
  rw [LinearMap.finrank_range_of_inj, finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 2

private theorem firstPlane_finrank : finrank K firstPlane.range = 2 := by
  rw [LinearMap.finrank_range_of_inj, finrank_fintype_fun_eq_card, Fintype.card_fin]
  intro x y h
  funext i
  fin_cases i
  · exact congrFun h 0
  · exact congrFun h 1

private theorem evenPlane_stable (x : W) (hx : x ∈ evenPlane.range) :
    shift (shift x) ∈ evenPlane.range := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨![-9 * y 1, y 0], ?_⟩
  funext i
  fin_cases i <;> simp [shift, evenPlane]

private theorem firstPlane_not_stable :
    ¬ ∀ x ∈ firstPlane.range, shift (shift x) ∈ firstPlane.range := by
  intro h
  obtain ⟨y, hy⟩ := h (firstPlane ![1, 0]) ⟨_, rfl⟩
  have h01 : (0 : K) = 1 := congrFun hy 2
  exact zero_ne_one h01

private theorem planes_inequivalent :
    ¬ ∃ e : W ≃ₗ[K] W, (∀ x, e (shift x) = shift (e x)) ∧
      (∀ x, x ∈ evenPlane.range ↔ e x ∈ firstPlane.range) := by
  rintro ⟨e, he, hm⟩
  apply firstPlane_not_stable
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [← he, ← he]
  exact (hm _).mp (evenPlane_stable x ((hm x).mpr hy))

end OMA.Aux_mo_316982

open Module Polynomial OMA.S_mo_316982 OMA.Aux_mo_316982 in
theorem OMA.solution : type_of% @OMA.S_mo_316982.main := by
  refine ⟨shift, evenPlane.range, firstPlane.range, X ^ 4 + C 9,
    ?_, ?_, ?_, evenPlane_finrank, firstPlane_finrank,
    weak_of_finrank_two _ evenPlane_finrank, weak_of_finrank_two _ firstPlane_finrank,
    stable_trivial, planes_inequivalent⟩
  · have hi : Function.Injective shift := by
      rw [← LinearMap.ker_eq_bot, ← not_ne_iff, ← LinearMap.det_eq_zero_iff_ker_ne_bot, shift_det]
      norm_num
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  · rw [shift_charpoly]
    simp [quartic, C_ofNat]
  · intro z hz
    have hz4 : z ^ 4 = -9 := by
      simp [IsRoot] at hz
      linear_combination hz
    have hn := congrArg norm hz4
    rw [norm_pow, norm_neg] at hn
    norm_num at hn
    nlinarith [sq_nonneg ‖z‖]
