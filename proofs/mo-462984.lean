import OMAStatements.S_mo_462984
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

open OMA.S_mo_462984

namespace OMA.P_mo_462984

theorem cast_eq {M : Type} {E : M → Type} {f : M → M}
    (F : ∀ p, E (f p)) {r p q : M} (hr : r = p)
    (h₁ : f r = q) (h₂ : f p = q) :
    (h₁ ▸ F r) = (h₂ ▸ F p) := by
  subst p
  rfl

theorem cast_trans {M : Type} {E : M → Type} {p q r : M}
    (hp : p = q) (hq : q = r) (x : E p) :
    (hq ▸ (hp ▸ x)) = (hp.trans hq ▸ x) := by
  subst q
  subst r
  rfl

theorem at_target {M : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (θ : ℝ → M → M) (hi : ∀ t q, θ t (θ (-t) q) = q)
    (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
    (t : ℝ) (p q : M) (h : θ t p = q) (σ : ∀ p, E p) :
    sectionTransport θ hi P t σ q = (h ▸ P t p (σ p)) := by
  have hr : θ (-t) q = p := by
    rw [← h]
    simpa only [neg_neg] using hi (-t) p
  exact cast_eq (fun a => P t a (σ a)) hr (hi t q) h

theorem comm_deriv {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
    (P Pi Q Qi : ℝ → A) (X Y : A)
    (hp : P 0 = 1) (hpi : Pi 0 = 1) (hq : Q 0 = 1) (hqi : Qi 0 = 1)
    (hinv : ∀ t, Pi t * P t = 1)
    (dpi : HasDerivAt Pi X 0) (dp : HasDerivAt P (-X) 0)
    (dqi : HasDerivAt Qi Y 0) (dq : HasDerivAt Q (-Y) 0) :
    (∀ t, HasDerivAt (fun s => commFlow P Pi Q Qi t s) (Pi t * Y * P t - Y) 0) ∧
      HasDerivAt (fun t => Pi t * Y * P t - Y) (X * Y - Y * X) 0 := by
  constructor
  · intro t
    have hd := (((dqi.const_mul (Pi t)).mul_const (P t)).fun_mul dq)
    simpa [commFlow, hqi, hq, hinv, sub_eq_add_neg] using hd
  · apply HasDerivAt.sub_const
    simpa only [hp, hpi, mul_one, one_mul, mul_neg, sub_eq_add_neg] using
      (dpi.mul_const Y).fun_mul dp

end OMA.P_mo_462984

open OMA.P_mo_462984

theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M E _ _ θ hzero hadd hi P hpzero hpadd
    let T := sectionTransport θ hi P
    have heval (t : ℝ) (p : M) (σ : ∀ p, E p) :
        T t σ (θ t p) = P t p (σ p) := at_target θ hi P t p _ rfl σ
    have hcomp (s t : ℝ) : (T s).comp (T t) = T (s + t) := by
      apply LinearMap.ext
      intro σ
      funext q
      let p := θ (-(s + t)) q
      have h : θ (s + t) p = q := hi (s + t) q
      have hs : θ s (θ t p) = q := (hadd s t p).symm.trans h
      change T s (T t σ) q = T (s + t) σ q
      rw [at_target θ hi P s (θ t p) q hs (T t σ), heval t p,
        at_target θ hi P (s + t) p q h σ, hpadd]
      rw [cast_trans]
    have hid : T 0 = LinearMap.id := by
      apply LinearMap.ext
      intro σ
      funext p
      change T 0 σ p = σ p
      rw [at_target θ hi P 0 p p (hzero p) σ, hpzero, cast_trans]
    refine ⟨heval, hcomp, hid, ?_, ?_⟩
    · intro t
      constructor
      · rw [hcomp, neg_add_cancel, hid]
      · rw [hcomp, add_neg_cancel, hid]
    · intros
      rfl
  · intro A _ _ P Pi X d hp hpi hinv dpi dp
    have hd : HasDerivAt (fun t => Pi t * P t) (X + d) 0 := by
      simpa [hp, hpi] using dpi.fun_mul dp
    have hc : HasDerivAt (fun t => Pi t * P t) 0 0 := by
      simpa only [hinv] using (hasDerivAt_const (0 : ℝ) (1 : A))
    exact eq_neg_of_add_eq_zero_right (hd.unique hc)
  · intro A _ _ P Pi Q Qi X Y hp hpi hq hqi hinv dpi dp dqi dq
    exact ⟨_, comm_deriv P Pi Q Qi X Y hp hpi hq hqi hinv dpi dp dqi dq⟩
  · intro A _ _ P Pi Q Qi R X Y Z hp hpi hq hqi hr hinv dpi dp dqi dq dr
    obtain ⟨hs, ht⟩ := comm_deriv P Pi Q Qi X Y hp hpi hq hqi hinv dpi dp dqi dq
    refine ⟨fun t => t • (-Z) + (Pi t * Y * P t - Y), ?_, ?_⟩
    · intro t
      have hR : HasDerivAt (fun s => R (t * s)) (t • (-Z)) 0 :=
        dr.scomp_of_eq 0 (hasDerivAt_const_mul t) (by simp)
      simpa [commFlow, hqi, hq, hr, hinv] using hR.fun_mul (hs t)
    · have hz : HasDerivAt (fun t : ℝ => t • (-Z)) (-Z) 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const (-Z)
      simpa only [sub_eq_add_neg, add_comm (-Z)] using HasDerivAt.fun_add hz ht
