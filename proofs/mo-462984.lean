import OMAStatements.S_mo_462984
import Mathlib

namespace OMA.P_mo_462984
open OMA.S_mo_462984

theorem castH {M : Type} {E : M → Type} {a b : M} (h : a = b) (x : E a) :
    HEq (show E b from h ▸ x) x := by subst h; rfl

theorem p1 {M : Type} {E : M → Type}
      [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
      (θ : ℝ → M → M)
      (hθ0 : ∀ p, θ 0 p = p)
      (hθadd : ∀ s t p, θ (s + t) p = θ s (θ t p))
      (hθinv : ∀ t q, θ t (θ (-t) q) = q)
      (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
      (hP0 : ∀ p v, P 0 p v = (hθ0 p).symm ▸ v)
      (hPadd : ∀ s t p v, P (s + t) p v = (hθadd s t p).symm ▸ P s (θ t p) (P t p v)) :
      (∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p)) ∧
      (∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
        sectionTransport θ hθinv P (s + t)) ∧
      (sectionTransport θ hθinv P 0 = LinearMap.id) ∧
      (∀ t, (sectionTransport θ hθinv P (-t)).comp (sectionTransport θ hθinv P t) = LinearMap.id ∧
            (sectionTransport θ hθinv P t).comp (sectionTransport θ hθinv P (-t)) = LinearMap.id) ∧
      (∀ t p σ, sectionTransport θ hθinv P (-t) σ p =
        (hθinv (-t) p) ▸ P (-t) (θ (-(-t)) p) (σ (θ (-(-t)) p))) := by
  -- evaluation of the transport is heterogeneously equal to the raw parallel transport
  have ev : ∀ t σ q, HEq (sectionTransport θ hθinv P t σ q) (P t (θ (-t) q) (σ (θ (-t) q))) :=
    fun t σ q => castH (E := E) (hθinv t q) _
  have pt : ∀ t (σ : ∀ p, E p) a b, a = b → HEq (P t a (σ a)) (P t b (σ b)) := by
    intro t σ a b h; subst h; rfl
  have congP : ∀ s a b (x : E a) (y : E b), a = b → HEq x y → HEq (P s a x) (P s b y) := by
    intro s a b x y h hxy; subst h; cases hxy; rfl
  have item1 : ∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p) := by
    intro t p σ
    have hq : θ (-t) (θ t p) = p := by have := hθinv (-t) p; rwa [neg_neg] at this
    exact eq_of_heq ((ev t σ (θ t p)).trans (pt t σ _ _ hq))
  have item2 : ∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
      sectionTransport θ hθinv P (s + t) := by
    intro s t
    apply LinearMap.ext; intro σ; funext q
    simp only [LinearMap.comp_apply]
    set q1 := θ (-s) q
    set q2 := θ (-t) q1
    set q3 := θ (-(s + t)) q
    have h32 : q3 = q2 := by
      simp only [q3, q2, q1]; rw [show -(s + t) = -t + -s by ring, hθadd]
    have hL : HEq (sectionTransport θ hθinv P s (sectionTransport θ hθinv P t σ) q)
        (P s (θ t q2) (P t q2 (σ q2))) :=
      (ev s _ q).trans (congP s _ _ _ _ (hθinv t q1).symm (ev t σ q1))
    have hR : HEq (sectionTransport θ hθinv P (s + t) σ q)
        (P s (θ t q3) (P t q3 (σ q3))) := by
      refine (ev (s + t) σ q).trans ?_
      rw [hPadd]
      exact castH (E := E) _ _
    have hD : HEq (P s (θ t q3) (P t q3 (σ q3))) (P s (θ t q2) (P t q2 (σ q2))) := by
      rw [h32]
    exact eq_of_heq (hL.trans (hR.trans hD).symm)
  have item3 : sectionTransport θ hθinv P 0 = LinearMap.id := by
    apply LinearMap.ext; intro σ; funext q
    simp only [LinearMap.id_apply]
    have h0 : θ (-0) q = q := by rw [neg_zero, hθ0]
    refine eq_of_heq ((ev 0 σ q).trans ?_)
    rw [hP0]
    refine (castH (E := E) _ _).trans ?_
    rw [h0]
  refine ⟨item1, item2, item3, fun t => ⟨?_, ?_⟩, fun t p σ => rfl⟩
  · rw [item2, neg_add_cancel, item3]
  · rw [item2, add_neg_cancel, item3]

theorem p2 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv : ℝ → 𝔸) (nablaX dP0 : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hinv : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P dP0 0) : dP0 = -nablaX := by
  have h1 := hdPi.mul hdP
  have h2 : (P_inv * P) = fun _ => (1 : 𝔸) := funext fun t => hinv t
  rw [h2] at h1
  have := h1.unique (hasDerivAt_const 0 (1 : 𝔸))
  rw [hP0, hPi0, mul_one, one_mul] at this
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact this

theorem ds {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
      (P P_inv Q Q_inv : ℝ → 𝔸) (nablaX nablaY : 𝔸)
      (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
      (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
      (hinvP : ∀ t, P_inv t * P t = 1)
      (hdPi : HasDerivAt P_inv nablaX 0)
      (hdP : HasDerivAt P (-nablaX) 0)
      (hdQi : HasDerivAt Q_inv nablaY 0)
      (hdQ : HasDerivAt Q (-nablaY) 0) :
        (∀ t : ℝ, HasDerivAt (fun s => commFlow P P_inv Q Q_inv t s)
          (P_inv t * nablaY * P t - nablaY) 0) ∧
        HasDerivAt (fun t => P_inv t * nablaY * P t - nablaY) (nablaX * nablaY - nablaY * nablaX) 0 := by
  constructor
  · intro t
    have h := (((hdQi.const_mul (P_inv t)).mul_const (P t))).mul hdQ
    unfold commFlow
    refine h.congr_deriv ?_
    rw [hQ0, hQi0, mul_one, mul_one, hinvP]; noncomm_ring
  · have h := ((hdPi.mul_const nablaY).mul hdP).sub_const nablaY
    refine h.congr_deriv ?_
    rw [hP0, hPi0]
    noncomm_ring

end OMA.P_mo_462984

open OMA.S_mo_462984 OMA.P_mo_462984 in
/-- Parallel-transport identities via heterogeneous equality of casts; the derivative claims follow from the product rule and P⁻¹P = 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_462984.main := by
  refine ⟨fun θ hθ0 hθadd hθinv P hP0 hPadd => p1 θ hθ0 hθadd hθinv P hP0 hPadd,
    fun P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP => p2 P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP,
    ?_, ?_⟩
  · intro 𝔸 _ _ P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
    obtain ⟨h1, h2⟩ := ds P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
    exact ⟨_, h1, h2⟩
  · intro 𝔸 _ _ P P_inv Q Q_inv R nablaX nablaY nablaXY hP0 hPi0 hQ0 hQi0 hR0 hinvP hdPi hdP
      hdQi hdQ hdR
    obtain ⟨h1, h2⟩ := ds P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
    refine ⟨fun t => (P_inv t * nablaY * P t - nablaY) - t • nablaXY, fun t => ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ => t * s) t 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
      have hR' : HasDerivAt R (-nablaXY) ((fun s : ℝ => t * s) 0) := by simpa using hdR
      have hRc := hR'.scomp (0 : ℝ) hlin
      have h := hRc.mul (h1 t)
      refine h.congr_deriv ?_
      simp only [Function.comp_apply, mul_zero, hR0, one_mul, commFlow, hQ0, hQi0, mul_one,
          hinvP, smul_neg]
      abel
    · have h3 := h2.sub ((hasDerivAt_id (0 : ℝ)).smul_const nablaXY)
      refine h3.congr_deriv ?_
      simp
