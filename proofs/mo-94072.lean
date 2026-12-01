import OMAStatements.S_mo_94072
import Mathlib

/-!
MathOverflow 94072. Counterexample (from the thread): `V = {x z = y} ⊂ F^3`, projected to the
`xy`-plane. `V` is the image of `(a, b) ↦ (a, a b, b)`, so its coordinate ring is `F[Y₀, Y₁]` and
`dim V = 2`; `π(V) = {x ≠ 0} ∪ {0}` has vanishing ideal `⊥` (if `p` vanishes there, `X₀ p`
vanishes everywhere), so `dim π(V) = 2`; but the fiber over `0` is the line `{(0, 0, c)}`, of
dimension `1 ≠ 2 - 2`.
-/

namespace OMA.P94072

open MvPolynomial OMA.S_mo_94072

variable {F : Type} [Field F] [Infinite F]

/-- The image of a polynomial map has, as vanishing ideal, the kernel of the pullback. -/
theorem vanishing_range {n r : ℕ} (g : Fin n → MvPolynomial (Fin r) F) :
    vanishingIdeal F (Set.range fun a : Fin r → F => fun i => aeval a (g i)) =
      RingHom.ker (bind₁ g : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F).toRingHom := by
  ext p
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_range, RingHom.mem_ker,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro a
    have h1 := h a
    rw [← aeval_bind₁] at h1
    exact h1.trans (map_zero (eval a)).symm
  · intro h a
    rw [← aeval_bind₁, h, map_zero]

omit [Infinite F] in
theorem bind_surj {n r : ℕ} (g : Fin n → MvPolynomial (Fin r) F) (hg : ∀ i, ∃ j, g j = X i) :
    Function.Surjective
      (bind₁ g : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin r) F).toRingHom := by
  intro q
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by rw [map_add, hp', hq']⟩
  | mul_X p i hp =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨j, hj⟩ := hg i
    refine ⟨p' * X j, ?_⟩
    rw [map_mul, hp']
    simp [hj]

theorem dim_range {n r : ℕ} (g : Fin n → MvPolynomial (Fin r) F) (hg : ∀ i, ∃ j, g j = X i) :
    dim (Set.range fun a : Fin r → F => fun i => aeval a (g i)) = (r : WithBot ℕ∞) := by
  unfold dim
  rw [vanishing_range, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (bind_surj g hg)),
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

/-- The parametrization `(a, b) ↦ (a, a b, b)` of `V`. -/
noncomputable def gV : Fin 3 → MvPolynomial (Fin 2) F := ![X 0, X 0 * X 1, X 1]

/-- The parametrization `c ↦ (0, 0, c)` of the fiber over `0`. -/
noncomputable def gL : Fin 3 → MvPolynomial (Fin 1) F := ![0, 0, X 0]

/-- The variety `V = {x z = y}`. -/
def V : Set (Fin 3 → F) := zeroLocus F (Ideal.span {(X 0 * X 2 - X 1 : MvPolynomial (Fin 3) F)})

omit [Infinite F] in
theorem mem_V (x : Fin 3 → F) : x ∈ (V : Set (Fin 3 → F)) ↔ x 0 * x 2 - x 1 = 0 := by
  simp [V, zeroLocus_span]

omit [Infinite F] in
theorem V_eq : (V : Set (Fin 3 → F)) =
    Set.range fun a : Fin 2 → F => fun i => aeval a ((gV : Fin 3 → MvPolynomial (Fin 2) F) i) := by
  ext x
  rw [mem_V]
  constructor
  · intro h
    refine ⟨![x 0, x 2], ?_⟩
    funext i
    fin_cases i <;> simp [gV]
    linear_combination h
  · rintro ⟨a, rfl⟩
    simp [gV]

theorem hm : (2 : ℕ) ≤ 3 := by norm_num

theorem proj_vanish :
    vanishingIdeal F (proj hm '' (V : Set (Fin 3 → F))) = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [mem_vanishingIdeal_iff] at hp
  have h : (X 0 * p : MvPolynomial (Fin 2) F) = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hx : x 0 = 0
    · simp [hx]
    · have hmem : (![x 0, x 1, x 1 / x 0] : Fin 3 → F) ∈ (V : Set (Fin 3 → F)) := by
        rw [mem_V]
        simp
        field_simp
        ring
      have hpr : proj hm (![x 0, x 1, x 1 / x 0] : Fin 3 → F) = x := by
        funext i
        fin_cases i <;> rfl
      have h1 := hp x ⟨_, hmem, hpr⟩
      simp only [map_mul, eval_X, map_zero]
      rw [show eval x p = aeval x p from rfl, h1, mul_zero]
  rw [Ideal.mem_bot]
  simpa [X_ne_zero] using h

omit [Infinite F] in
theorem fiber_eq : (V : Set (Fin 3 → F)) ∩ proj hm ⁻¹' {0} =
    Set.range fun a : Fin 1 → F => fun i => aeval a ((gL : Fin 3 → MvPolynomial (Fin 1) F) i) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_V]
  constructor
  · rintro ⟨-, h⟩
    have h0 : x 0 = 0 := congrFun h 0
    have h1 : x 1 = 0 := congrFun h 1
    refine ⟨![x 2], ?_⟩
    funext i
    fin_cases i <;> simp [gL, h0, h1]
  · rintro ⟨a, rfl⟩
    refine ⟨by simp [gL], ?_⟩
    funext i
    fin_cases i <;> simp [gL, proj]

theorem counter :
    ¬ ∀ x ∈ proj hm '' (V : Set (Fin 3 → F)),
      dim ((V : Set (Fin 3 → F)) ∩ proj hm ⁻¹' {x}) = (((2 : ℕ) - 2 : ℕ) : WithBot ℕ∞) := by
  intro h
  have h0 : (0 : Fin 3 → F) ∈ (V : Set (Fin 3 → F)) := by simp [mem_V]
  have h1 := h 0 ⟨0, h0, rfl⟩
  rw [fiber_eq, dim_range gL (fun i => ⟨2, by fin_cases i; rfl⟩)] at h1
  norm_num at h1

end OMA.P94072

open OMA.P94072 OMA.S_mo_94072 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_94072.main := by
  intro h
  have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  have hV : (vanishingIdeal ℂ (V : Set (Fin 3 → ℂ))).IsPrime := by
    rw [V_eq, vanishing_range]
    exact RingHom.ker_isPrime _
  have dV : dim (V : Set (Fin 3 → ℂ)) = ((2 : ℕ) : WithBot ℕ∞) := by
    rw [V_eq]
    exact dim_range gV (fun i => by fin_cases i; exacts [⟨0, rfl⟩, ⟨2, rfl⟩])
  have dP : dim (proj hm '' (V : Set (Fin 3 → ℂ))) = ((2 : ℕ) : WithBot ℕ∞) := by
    unfold dim
    rw [proj_vanish, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  exact counter (h ℂ 3 2 hm V 2 2 ⟨_, rfl⟩ hV dV dP)
