import OMAStatements.S_mo_478984
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_478984
open MeasureTheory intervalIntegral Set

namespace OMA.P_mo_478984

lemma eq_int {a b : ℝ} {F p q : ℝ → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (hd : ∀ x, HasDerivAt F (p x - q x) x) (he : F a = F b) :
    (∫ x in a..b, p x) = ∫ x in a..b, q x := by
  have h := integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((hp.sub hq).intervalIntegrable a b)
  rw [integral_sub (hp.intervalIntegrable a b) (hq.intervalIntegrable a b), he, sub_self] at h
  exact sub_eq_zero.mp h

section
variable (R : ℝ) (b b' σ σ' σ'' f f' f'' : ℝ → ℝ)
variable (cb : Continuous b) (cb' : Continuous b') (cs : Continuous σ)
  (cs' : Continuous σ') (cs'' : Continuous σ'') (cf : Continuous f)
  (cf' : Continuous f') (cf'' : Continuous f'')
variable (db : ∀ x, HasDerivAt b (b' x) x) (ds : ∀ x, HasDerivAt σ (σ' x) x)
  (ds' : ∀ x, HasDerivAt σ' (σ'' x) x) (df : ∀ x, HasDerivAt f (f' x) x)
  (df' : ∀ x, HasDerivAt f' (f'' x) x) (hm : f (-R) = 0) (hp : f R = 0)

include cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp in
lemma energy :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) =
      -(1 / 2 : ℝ) * (∫ x in (-R)..R, (σ x * f' x) ^ 2) +
        ∫ x in (-R)..R, dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2 := by
  have cL : Continuous (fun x => itoGen b σ f' f'' x * f x) := by unfold itoGen; fun_prop
  have c1 : Continuous (fun x => -(1 / 2 : ℝ) * (σ x * f' x) ^ 2) := by fun_prop
  have c2 : Continuous (fun x => dissipativityDensity b' σ σ' σ'' x * (f x) ^ 2) := by
    unfold dissipativityDensity; fun_prop
  have h := eq_int (F := fun x => (b x * f x ^ 2 + σ x ^ 2 * f' x * f x -
      σ x * σ' x * f x ^ 2) / 2) cL (c1.add c2) (a := -R) (b := R) (by
      intro x
      apply (((((db x).mul ((df x).pow 2)).add ((((ds x).pow 2).mul (df' x)).mul (df x))).sub
        (((ds x).mul (ds' x)).mul ((df x).pow 2))).div_const 2).congr_deriv
      simp only [itoGen, dissipativityDensity]
      dsimp
      ring) (by simp [hm, hp])
  simp only [Pi.add_apply] at h
  rw [integral_add (c1.intervalIntegrable (-R) R) (c2.intervalIntegrable (-R) R),
    intervalIntegral.integral_const_mul] at h
  exact h

include cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp in
lemma dissip (ω lam : ℝ) (hR : 0 ≤ R)
    (hw : ∀ x ∈ Icc (-R) R, dissipativityDensity b' σ σ' σ'' x ≤ ω) :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤ ω * (∫ x in (-R)..R, (f x) ^ 2) ∧
    (ω < lam → (lam - ω) ^ 2 * (∫ x in (-R)..R, (f x) ^ 2) ≤
      ∫ x in (-R)..R, (lam * f x - itoGen b σ f' f'' x) ^ 2) := by
  have hr : -R ≤ R := by linarith
  have cL : Continuous (itoGen b σ f' f'') := by unfold itoGen; fun_prop
  have c1 : Continuous (fun x => dissipativityDensity b' σ σ' σ'' x * f x ^ 2) := by
    unfold dissipativityDensity; fun_prop
  have c2 : Continuous (fun x => ω * f x ^ 2) := by fun_prop
  have h1 := integral_mono_on (μ := volume) hr (c1.intervalIntegrable (-R) R) (c2.intervalIntegrable (-R) R)
    (fun x hx => mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg (f x)))
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := integral_nonneg_of_forall (μ := volume) hr (fun x => sq_nonneg (σ x * f' x))
  have he := energy R b b' σ σ' σ'' f f' f'' cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp
  have h3 : (∫ x in (-R)..R, itoGen b σ f' f'' x * f x) ≤ ω * (∫ x in (-R)..R, f x ^ 2) := by linarith
  refine ⟨h3, fun hl => ?_⟩
  have ca : Continuous (fun x => (lam - ω) ^ 2 * f x ^ 2) := by fun_prop
  have cd : Continuous (fun x => 2 * (lam - ω) * (ω * f x ^ 2 - itoGen b σ f' f'' x * f x)) := by fun_prop
  have ce : Continuous (fun x => (lam * f x - itoGen b σ f' f'' x) ^ 2) := by fun_prop
  have hh := integral_mono_on (μ := volume) hr ((ca.add cd).intervalIntegrable (-R) R) (ce.intervalIntegrable (-R) R)
    (by intro x hx; dsimp; nlinarith [sq_nonneg (ω * f x - itoGen b σ f' f'' x)])
  have cLf : Continuous (fun x => itoGen b σ f' f'' x * f x) := by fun_prop
  simp only [Pi.add_apply] at hh
  rw [integral_add (ca.intervalIntegrable (-R) R) (cd.intervalIntegrable (-R) R),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sub (c2.intervalIntegrable (-R) R)
      (cLf.intervalIntegrable (-R) R), intervalIntegral.integral_const_mul] at hh
  have hn := mul_nonneg (show 0 ≤ 2 * (lam - ω) by linarith) (sub_nonneg.mpr h3)
  linarith

variable (g g' g'' : ℝ → ℝ) (cg : Continuous g) (cg' : Continuous g') (cg'' : Continuous g'')
  (dg : ∀ x, HasDerivAt g (g' x) x) (dg' : ∀ x, HasDerivAt g' (g'' x) x)
  (gm : g (-R) = 0) (gp : g R = 0)

include cb cb' cs cs' cs'' cf cf' cf'' cg cg' cg'' db ds ds' df df' dg dg' hm hp gm gp in
lemma dual :
    (∫ x in (-R)..R, itoGen b σ f' f'' x * g x) =
      ∫ x in (-R)..R, f x * fokkerPlanckAdj b b' σ σ' σ'' g g' g'' x := by
  apply eq_int (F := fun x => b x * f x * g x + σ x ^ 2 * (f' x * g x - f x * g' x) / 2 -
      σ x * σ' x * f x * g x)
  · unfold itoGen; fun_prop
  · unfold fokkerPlanckAdj; fun_prop
  · intro x
    apply (((((db x).mul (df x)).mul (dg x)).add
      ((((ds x).pow 2).mul (((df' x).mul (dg x)).sub ((df x).mul (dg' x)))).div_const 2)).sub
        ((((ds x).mul (ds' x)).mul (df x)).mul (dg x))).congr_deriv
    simp only [itoGen, fokkerPlanckAdj]
    dsimp
    ring
  · simp [hm, hp, gm, gp]

end

lemma growth (M : ℕ) (u u' : Fin M → ℝ → ℝ) (ω : ℝ)
    (hd : ∀ k t, HasDerivAt (u k) (u' k t) t)
    (hw : ∀ t, 0 ≤ t → (∑ k, u' k t * u k t) ≤ ω * ∑ k, (u k t) ^ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ k, (u k t) ^ 2) ≤ Real.exp (2 * ω * t) * ∑ k, (u k 0) ^ 2 := by
  let S := fun s => ∑ k, (u k s) ^ 2
  let T := fun s => ∑ k, u' k s * u k s
  have dS : ∀ s, HasDerivAt S (2 * T s) s := by
    intro s
    apply (HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hd k s).fun_pow 2)).congr_deriv
    unfold T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    norm_num
    ring
  let F := fun s => Real.exp (-2 * ω * s) * S s
  have dF : ∀ s, HasDerivAt F (Real.exp (-2 * ω * s) * (2 * T s - 2 * ω * S s)) s := by
    intro s
    apply (((hasDerivAt_id s).const_mul (-2 * ω)).exp.mul (dS s)).congr_deriv
    dsimp
    ring
  have ha : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun s hs => (dF s).continuousAt.continuousWithinAt)
      (fun s hs => (dF s).hasDerivWithinAt)
    intro s hs
    have h := hw s (interior_subset hs)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (by dsimp [S, T]; linarith)
  have h := ha (show (0 : ℝ) ∈ Ici 0 from le_refl (0 : ℝ)) (show t ∈ Ici 0 from ht) ht
  simp [F] at h
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (2 * ω * t))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hh
  exact hh

end OMA.P_mo_478984

open OMA.P_mo_478984

theorem OMA.solution : type_of% @OMA.S_mo_478984.main := by
  refine ⟨energy, ?_, ?_, growth⟩
  · intro R ω lam b b' σ σ' σ'' f f' f'' hR cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp hw
    exact dissip R b b' σ σ' σ'' f f' f'' cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp ω lam hR hw
  · intro R ω b b' σ σ' σ'' f f' f'' g g' g'' hR cb cb' cs cs' cs'' cf cf' cf'' cg cg' cg'' db ds ds' df df' dg dg' hm hp gm gp
    refine ⟨dual R b b' σ σ' σ'' f f' f'' cb cb' cs cs' cs'' cf cf' cf'' db ds ds' df df' hm hp g g' g'' cg cg' cg'' dg dg' gm gp, ?_⟩
    intro hw
    have h := dual R b b' σ σ' σ'' g g' g'' cb cb' cs cs' cs'' cg cg' cg'' db ds ds' dg dg' gm gp g g' g'' cg cg' cg'' dg dg' gm gp
    have hh := (dissip R b b' σ σ' σ'' g g' g'' cb cb' cs cs' cs'' cg cg' cg'' db ds ds' dg dg' gm gp ω ω hR hw).1
    rw [h] at hh
    simpa only [mul_comm (fokkerPlanckAdj b b' σ σ' σ'' g g' g'' _)] using hh
