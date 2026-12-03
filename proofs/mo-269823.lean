import OMAStatements.S_mo_269823
import Mathlib

namespace OMA.W219.E269823

open NumberField IsDedekindDomain Filter OMA.S_mo_269823

variable {K : Type*} [Field K] [NumberField K]


theorem loc_inf (v : InfinitePlace K) (ψ : AddChar v.Completion Circle) (hψ : ∃ x, ψ x ≠ 1)
    (a : v.Completion) : (∀ x, ψ (a * x) = 1) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    obtain ⟨y, hy⟩ := hψ
    apply hy
    have := h (a⁻¹ * y)
    rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
  · rintro rfl x
    simp

theorem loc_fin (v : OMA.S_mo_269823.FinitePlace K) (ψ : AddChar (v.adicCompletion K) Circle) (c : ℤ)
    (spec : ∀ d, (∀ x, inBall v d x → ψ x = 1) ↔ c ≤ d) (n : ℤ) (a : v.adicCompletion K) :
    (∀ x, inBall v n x → ψ (a * x) = 1) ↔ inBall v (c - n) a := by
  by_cases ha : a = 0
  · subst ha
    simp [inBall]
  have hva : Valued.v a ≠ 0 := by simpa using ha
  set m := WithZero.log (Valued.v a) with hm
  have hexp : Valued.v a = WithZero.exp m := (WithZero.exp_log hva).symm
  have step : (∀ x, inBall v n x → ψ (a * x) = 1) ↔ (∀ y, inBall v (n - m) y → ψ y = 1) := by
    constructor
    · intro h y hy
      have := h (a⁻¹ * y) ?_
      · rwa [← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
      · unfold inBall at hy ⊢
        rw [map_mul, map_inv₀, hexp, ← WithZero.exp_neg]
        calc WithZero.exp (-m) * Valued.v y ≤ WithZero.exp (-m) * WithZero.exp (-(n - m)) :=
              by gcongr
          _ = WithZero.exp (-n) := by rw [← WithZero.exp_add]; ring_nf
    · intro h x hx
      apply h
      unfold inBall at hx ⊢
      rw [map_mul, hexp]
      calc WithZero.exp m * Valued.v x ≤ WithZero.exp m * WithZero.exp (-n) :=
            by gcongr
        _ = WithZero.exp (-(n - m)) := by rw [← WithZero.exp_add]; ring_nf
  rw [step, spec]
  unfold inBall
  rw [hexp, WithZero.exp_le_exp]
  omega

end OMA.W219.E269823

namespace OMA.W219.E269823b

open NumberField IsDedekindDomain Filter OMA.S_mo_269823 OMA.W219.E269823

universe u

theorem fin_mul {K : Type u} [Field K] [NumberField K] (a b : AdeleRing (𝓞 K) K)
    (v : OMA.S_mo_269823.FinitePlace K) : (a * b).2 v = a.2 v * b.2 v := rfl

theorem inf_mul {K : Type u} [Field K] [NumberField K] (a b : AdeleRing (𝓞 K) K)
    (v : InfinitePlace K) : (a * b).1 v = a.1 v * b.1 v := rfl

theorem single_same {K : Type u} [Field K] [NumberField K]
    [DecidableEq (OMA.S_mo_269823.FinitePlace K)] (v : OMA.S_mo_269823.FinitePlace K)
    (x : v.adicCompletion K) :
    (RestrictedProduct.single (HeightOneSpectrum.adicCompletionIntegers K) v x :
      FiniteAdeleRing (𝓞 K) K) v = x :=
  Pi.single_eq_same (M := fun w : OMA.S_mo_269823.FinitePlace K => w.adicCompletion K) v x

theorem single_ne {K : Type u} [Field K] [NumberField K]
    [DecidableEq (OMA.S_mo_269823.FinitePlace K)] (v w : OMA.S_mo_269823.FinitePlace K)
    (x : v.adicCompletion K) (hw : w ≠ v) :
    (RestrictedProduct.single (HeightOneSpectrum.adicCompletionIntegers K) v x :
      FiniteAdeleRing (𝓞 K) K) w = 0 :=
  Pi.single_eq_of_ne (M := fun w : OMA.S_mo_269823.FinitePlace K => w.adicCompletion K) hw x

theorem aux : ∀ (K : Type u) [Field K] [NumberField K]
    (ψ : LocalCharacters K) (n : OMA.S_mo_269823.FinitePlace K → ℤ),
    (∀ᶠ v in cofinite, n v = 0) → ∀ a : AdeleRing (𝓞 K) K,
    let annihilates := ∀ b : AdeleRing (𝓞 K) K,
      (∀ v, inBall v (n v) (b.2 v)) → adelicCharacter ψ (a * b) = 1
    (annihilates ↔
      (∀ v x, ψ.infinite v (a.1 v * x) = 1) ∧
      (∀ v x, inBall v (n v) x → ψ.finite v (a.2 v * x) = 1)) ∧
    (annihilates ↔
      (∀ v, a.1 v = 0) ∧
      (∀ v, inBall v (ψ.conductor v - n v) (a.2 v))) := by
  intro K _ _ ψ n _ a
  classical
  have h1 : (∀ b : AdeleRing (𝓞 K) K,
      (∀ v, inBall v (n v) (b.2 v)) → adelicCharacter ψ (a * b) = 1) ↔
      ((∀ v x, ψ.infinite v (a.1 v * x) = 1) ∧
      (∀ v x, inBall v (n v) x → ψ.finite v (a.2 v * x) = 1)) := by
    constructor
    · intro hA
      constructor
      · intro v x
        let b : AdeleRing (𝓞 K) K := ((Pi.single v x : InfiniteAdeleRing K), 0)
        have hb : ∀ w, inBall w (n w) (b.2 w) := by
          intro w
          show Valued.v ((0 : FiniteAdeleRing (𝓞 K) K) w) ≤ _
          have : ((0 : FiniteAdeleRing (𝓞 K) K) w) = 0 := rfl
          rw [this, map_zero]; exact zero_le
        have := hA b hb
        unfold adelicCharacter at this
        have hfin : ∏ᶠ w, ψ.finite w ((a * b).2 w) = 1 := by
          have : ∀ w, ψ.finite w ((a * b).2 w) = 1 := by
            intro w
            rw [fin_mul]
            have : b.2 w = 0 := rfl
            rw [this, mul_zero, AddChar.map_zero_eq_one]
          simp [this]
        rw [hfin, mul_one, Finset.prod_eq_single v] at this
        · rw [inf_mul] at this
          simpa [b] using this
        · intro w _ hw
          rw [inf_mul]
          have : b.1 w = 0 := by simp [b, hw]
          rw [this, mul_zero, AddChar.map_zero_eq_one]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro v x hx
        let b : AdeleRing (𝓞 K) K := (0, RestrictedProduct.single _ v x)
        have hb : ∀ w, inBall w (n w) (b.2 w) := by
          intro w
          by_cases hw : w = v
          · subst hw
            have : b.2 w = x := single_same w x
            rw [this]; exact hx
          · have : b.2 w = 0 := single_ne v w x hw
            unfold inBall
            rw [this, map_zero]; exact zero_le
        have := hA b hb
        unfold adelicCharacter at this
        have hinf : ∏ w, ψ.infinite w ((a * b).1 w) = 1 := by
          apply Finset.prod_eq_one
          intro w _
          rw [inf_mul]
          have : b.1 w = 0 := rfl
          rw [this, mul_zero, AddChar.map_zero_eq_one]
        rw [hinf, one_mul, finprod_eq_single _ v] at this
        · rw [fin_mul] at this
          have hbv : b.2 v = x := single_same v x
          rwa [hbv] at this
        · intro w hw
          rw [fin_mul]
          have : b.2 w = 0 := single_ne v w x hw
          rw [this, mul_zero, AddChar.map_zero_eq_one]
    · rintro ⟨hi, hf⟩ b hb
      unfold adelicCharacter
      have hinf : ∏ w, ψ.infinite w ((a * b).1 w) = 1 := by
        apply Finset.prod_eq_one
        intro w _
        rw [inf_mul]; exact hi w _
      have hfin : ∏ᶠ w, ψ.finite w ((a * b).2 w) = 1 := by
        have : ∀ w, ψ.finite w ((a * b).2 w) = 1 := by
          intro w; rw [fin_mul]; exact hf w _ (hb w)
        simp [this]
      rw [hinf, hfin, one_mul]
  refine ⟨h1, h1.trans ?_⟩
  apply and_congr
  · apply forall_congr'; intro v
    exact loc_inf v (ψ.infinite v) (ψ.infinite_nontrivial v) (a.1 v)
  · apply forall_congr'; intro v
    exact loc_fin v (ψ.finite v) (ψ.conductor v) (ψ.conductor_spec v) (n v) (a.2 v)

end OMA.W219.E269823b

theorem OMA.solution : type_of% @OMA.S_mo_269823.main := OMA.W219.E269823b.aux
