import OMAStatements.S_oeis_a167138
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a167138
open PowerSeries OMA.S_oeis_a167138
open scoped PowerSeries
private abbrev PS := PowerSeries ℂ
private abbrev MA := MonoidAlgebra ℤ ℕ
private lemma hsl : HasSubst (log ℂ) := HasSubst.log

private lemma dlu : derivative ℂ (log ℂ) * (1+X) = 1 := by
  rw [mul_add, mul_one, deriv_log]; ext n; cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_mk]
  | succ n => rw [map_add, show (X : PS) = X^1 by simp, coeff_mul_X_pow]; simp [pow_succ]

private lemma sc0 {g : PS} (hg : g.constantCoeff=0) (f : PS) : coeff 0 (f.subst g) = coeff 0 f := by
  rw [coeff_subst' (.of_constantCoeff_zero' hg), finsum_eq_single _ 0]
  · simp
  · intro d hd; rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hd, smul_zero]

private lemma ec (f : PS) (n : ℕ) : coeff n (derivative ℂ f * (1+X)) = coeff (n+1) f * (n+1) + coeff n f * n := by
  rw [mul_add, mul_one, map_add, coeff_derivative]; cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => rw [show (X : PS) = X^1 by simp, coeff_mul_X_pow, coeff_derivative]; simp

private lemma el : (exp ℂ).subst (log ℂ) = 1+X := by
  let F := (exp ℂ).subst (log ℂ)
  have h : derivative ℂ F * (1+X) = F := by
    dsimp [F]; rw [derivative_subst hsl, derivative_exp, mul_assoc, dlu, mul_one]
  have c0 : coeff 0 F = 1 := by dsimp [F]; rw [sc0 constantCoeff_log, coeff_exp]; norm_num
  have c1 : coeff 1 F = 1 := by have ht := congrArg (coeff 0) h; rw [ec] at ht; simpa [c0] using ht
  have c2 (n : ℕ) : coeff (n+2) F = 0 := by
    induction n with
    | zero => have ht := congrArg (coeff 1) h; rw [ec] at ht; norm_num at ht; exact ht
    | succ n ih =>
      have ht := congrArg (coeff (n+2)) h; rw [ec, ih, zero_mul, add_zero, mul_eq_zero] at ht
      exact ht.resolve_right (by exact_mod_cast Nat.succ_ne_zero (n+2))
  ext n; change coeff n F = _; rcases n with _ | _ | n
  · simpa using c0
  · simpa using c1
  · simpa [coeff_X, show n+2 ≠ 1 by omega] using c2 n

private def atm (k n : ℕ) : ℂ := (k:ℂ)^n
private lemma ta (k : ℕ) : transform (atm k) = (1+PowerSeries.X)^k := by
  have h : egf (atm k) = exp ℂ ^ k := by
    ext n; rw [exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp, egf, coeff_mk]; simp [atm, div_eq_mul_inv]
  rw [transform, h, subst_pow hsl, el]

private noncomputable def mom (n : ℕ) : MA →ₐ[ℤ] ℂ :=
  MonoidAlgebra.lift ℤ ℂ ℕ { toFun := fun k => (k:ℂ)^n, map_one' := by simp, map_mul' := by intros; simp [mul_pow] }
private noncomputable def moms (v : MA) (n : ℕ) : ℂ := mom n v

private lemma am (v w : MA) : transform (moms (v+w)) = transform (moms v) + transform (moms w) := by
  have he : egf (moms (v+w)) = egf (moms v) + egf (moms w) := by ext n; simp [moms, egf, add_div]
  simp only [transform, he, subst_add hsl]

private lemma sm (k : ℕ) (c : ℤ) : transform (moms (MonoidAlgebra.single k c)) = (c : PS) * (1+X)^k := by
  have he : egf (moms (MonoidAlgebra.single k c)) = (c : ℂ) • egf (atm k) := by
    ext n; rw [map_smul]; simp [moms, mom, MonoidAlgebra.lift_single, atm, egf, zsmul_eq_mul, mul_div_assoc]
  rw [transform, he, subst_smul hsl]; change (c : ℂ) • transform (atm k) = _; rw [ta, Algebra.smul_def]; simp

private lemma zm : transform (moms 0) = 0 := by simpa using sm 0 0

private lemma pm (p : Polynomial ℤ) : ∃ v : MA, transform (moms v) = p.eval₂ (Int.castRingHom PS) (1+X) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => obtain ⟨v, hv⟩ := hp; obtain ⟨w, hw⟩ := hq; exact ⟨v+w, by rw [am, hv, hw, Polynomial.eval₂_add]⟩
  | monomial n c => exact ⟨MonoidAlgebra.single n c, by simp [sm, Polynomial.eval₂_monomial]⟩

private lemma mi (v : MA) : integralSeries (transform (moms v)) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => intro n; exact ⟨0, by rw [zm]; simp⟩
  | add _ _ hv hw => intro n; obtain ⟨a, ha⟩ := hv n; obtain ⟨b, hb⟩ := hw n; exact ⟨a+b, by rw [am, map_add, ha, hb]; simp⟩
  | single k c =>
    intro n; refine ⟨c*(k.choose n), ?_⟩
    rw [sm, ← zsmul_eq_mul, map_zsmul]
    have he : (1+X : PS)^k = (((1 + Polynomial.X : Polynomial ℂ)^k : Polynomial ℂ) : PS) := by simp
    rw [he, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]; simp [zsmul_eq_mul]

private def agr (N : ℕ) (F G : PS) : Prop := ∀ j < N, coeff j F = coeff j G

private lemma ags {N : ℕ} {F G u : PS} (hu : u.constantCoeff=0) (h : agr N F G) : agr N (F.subst u) (G.subst u) := by
  have hbound := (nat_le_order (F-G) N fun j hj => by rw [map_sub, h j hj, sub_self]).trans (le_order_subst_left' (φ:=F-G) hu)
  intro j hj
  have hsub : (F-G).subst u = F.subst u - G.subst u := by rw [← coe_substAlgHom (.of_constantCoeff_zero' hu), map_sub]
  simpa [hsub, sub_eq_zero] using coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast hj) hbound)

private lemma agl {N : ℕ} {F G : PS} : agr N (F.subst (log ℂ)) (G.subst (log ℂ)) ↔ agr N F G := by
  refine ⟨fun h => ?_, ags constantCoeff_log⟩
  have unit : IsUnit ((log ℂ).coeff 1) := by simp
  let u := (log ℂ).substInvOfIsUnit unit
  have hu : HasSubst u := HasSubst.substInvOfIsUnit _ _
  have he : (log ℂ).subst u = X := subst_substInvOfIsUnit_right _ constantCoeff_log unit
  simpa only [subst_comp_subst_apply hsl hu, he, X_subst] using ags (u:=u) (by simp [u]) h

private lemma agm (N : ℕ) (L K : ℕ → ℂ) : agr N (transform L) (transform K) ↔ ∀ j < N, L j = K j := by
  rw [transform, transform, agl]; simp only [agr, egf, coeff_mk]
  have hf (n : ℕ) : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  simp [div_left_inj' (hf _)]

private lemma eip (p : Polynomial ℤ) :
    p.eval₂ (Int.castRingHom PS) X = ((p.map (Int.castRingHom ℂ) : Polynomial ℂ) : PS) := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial, Int.coe_castRingHom, Polynomial.map_monomial, Polynomial.coe_monomial]
    rw [show (c : PS) = C (c : ℂ) by simp]; ext j; rw [coeff_C_mul_X_pow, coeff_monomial]

private lemma apx (L : ℕ → ℂ) (h : integralSeries (transform L)) (N : ℕ) : ∃ v, ∀ j < N, L j = moms v j := by
  choose z hz using h; let p := trunc N (mk z)
  obtain ⟨v, hv⟩ := pm (p.comp (Polynomial.X-1))
  refine ⟨v, (agm N L _).mp ?_⟩
  rw [hv, Polynomial.eval₂_comp]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_one, add_sub_cancel_left]
  rw [eip]; intro j hj; simpa [p, Polynomial.coeff_coe, Polynomial.coeff_map, coeff_trunc, hj] using hz j

end OMA.P_oeis_a167138

open OMA.P_oeis_a167138 OMA.S_oeis_a167138 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167138.main := fun L h m _ n => by
  obtain ⟨v, hv⟩ := apx L h (n+1)
  have hx : agr (n+1) (transform fun j => L j ^ m) (transform (moms (v^m))) :=
    (agm _ _ _).mpr fun j hj => by simp [hv j hj, moms]
  rw [hx n (by omega)]; exact mi _ n
