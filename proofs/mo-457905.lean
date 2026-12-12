import OMAStatements.S_mo_457905
import Mathlib

namespace OMA.Sol457905
open OMA.S_mo_457905

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem Jneg {J : V → V} (h : IsLinearEndo J) (x : V) : J (-x) = -J x :=
  (AddMonoidHom.mk' J h.1).map_neg x

theorem Jsub {J : V → V} (h : IsLinearEndo J) (x y : V) : J (x - y) = J x - J y :=
  (AddMonoidHom.mk' J h.1).map_sub x y

theorem Jzero {J : V → V} (h : IsLinearEndo J) : J 0 = 0 :=
  (AddMonoidHom.mk' J h.1).map_zero

theorem brNegL {br : V → V → V} (h : IsLieBracket br) (x y : V) : br (-x) y = -br x y :=
  (AddMonoidHom.mk' (fun x => br x y) (fun a b => h.1 a b y)).map_neg x

theorem brNegR {br : V → V → V} (h : IsLieBracket br) (x y : V) : br x (-y) = -br x y :=
  (AddMonoidHom.mk' (fun y => br x y) (fun a b => h.2.2.1 x a b)).map_neg y

theorem brSubL {br : V → V → V} (h : IsLieBracket br) (x₁ x₂ y : V) :
    br (x₁ - x₂) y = br x₁ y - br x₂ y :=
  (AddMonoidHom.mk' (fun x => br x y) (fun a b => h.1 a b y)).map_sub x₁ x₂

theorem brSubR {br : V → V → V} (h : IsLieBracket br) (x y₁ y₂ : V) :
    br x (y₁ - y₂) = br x y₁ - br x y₂ :=
  (AddMonoidHom.mk' (fun y => br x y) (fun a b => h.2.2.1 x a b)).map_sub y₁ y₂

theorem brAnti {br : V → V → V} (h : IsLieBracket br) (x y : V) : br x y = -br y x := by
  have := h.2.2.2.2.1 (x + y)
  rw [h.1, h.2.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.1] at this
  rw [eq_neg_iff_add_eq_zero]
  calc br x y + br y x = 0 + br x y + (br y x + 0) := by abel
    _ = 0 := this

end OMA.Sol457905

/-- Linear-algebra identities for an almost complex `J` (`J² = -1`, so `J` is bijective with no
real eigenvectors, and `det J² = (-1)^{odd}` is impossible); Nijenhuis-tensor identities from
bilinearity and antisymmetry of the bracket; partial geometric sums; `J`-invariance of the
symmetrized dot product. -/
theorem OMA.solution : type_of% @OMA.S_mo_457905.main := by
  open OMA.S_mo_457905 OMA.Sol457905 in
  refine ⟨⟨fun V _ _ J hJ => ⟨?_, fun x => ?_, fun c v hv => ?_⟩, fun k J hJ => ?_⟩,
    fun V _ _ br J hb hJ => ⟨fun x y => ?_, fun x => ?_, fun x y => ?_, fun x y => ?_,
      fun x a b => ?_⟩, ⟨fun V _ _ br J hb hJ x y => ?_, fun V _ _ J hJ => ⟨fun u v => ?_,
      fun A Ainv hA hAi h1 h2 => ?_⟩⟩, ⟨fun r hr0 hr1 N => ?_, fun M => ?_, fun n J hJ =>
      ⟨fun u v => ?_, fun u => ?_⟩⟩⟩
  · -- bijective
    refine ⟨fun a b hab => ?_, fun y => ⟨-J y, by rw [Jneg hJ.1, hJ.2, neg_neg]⟩⟩
    have := congrArg J hab
    rw [hJ.2, hJ.2] at this
    exact neg_inj.mp this
  · exact ⟨by rw [Jneg hJ.1, hJ.2, neg_neg], by rw [hJ.2, neg_neg]⟩
  · have h2 := congrArg J hv
    rw [hJ.2, hJ.1.2, hv, smul_smul] at h2
    have : (c * c + 1) • v = 0 := by rw [add_smul, one_smul, ← h2]; abel
    rcases smul_eq_zero.mp this with h | h
    · nlinarith [sq_nonneg c]
    · exact h
  · let f : (Fin (2 * k + 1) → ℝ) →ₗ[ℝ] (Fin (2 * k + 1) → ℝ) :=
      { toFun := J, map_add' := hJ.1.1, map_smul' := hJ.1.2 }
    have hff : f.comp f = (-1 : ℝ) • LinearMap.id := by
      apply LinearMap.ext; intro x
      simp [f, hJ.2]
    have hdet := congrArg LinearMap.det hff
    rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun,
      mul_one, Odd.neg_one_pow ⟨k, rfl⟩] at hdet
    nlinarith [mul_self_nonneg (LinearMap.det f)]
  · simp only [nijenhuis]
    rw [brAnti hb (J x) (J y), brAnti hb (J x) y, brAnti hb x (J y), brAnti hb x y, Jneg hJ.1,
      Jneg hJ.1]
    abel
  · simp only [nijenhuis]
    rw [hb.2.2.2.2.1, hb.2.2.2.2.1, brAnti hb (J x) x, Jneg hJ.1]
    abel
  · simp only [nijenhuis]
    rw [hJ.2, brNegL hb, brNegL hb, Jneg hJ.1, Jsub hJ.1, Jsub hJ.1, Jsub hJ.1, hJ.2, hJ.2]
    abel
  · simp only [nijenhuis]
    rw [hJ.2, brNegR hb, brNegR hb, Jneg hJ.1, Jsub hJ.1, Jsub hJ.1, Jsub hJ.1, hJ.2, hJ.2]
    abel
  · simp only [nijenhuis, hJ.1.1, hJ.1.2, hJ.2, hb.2.2.1, hb.2.2.2.1, brNegR hb,
      hb.2.2.2.2.1, Jzero hJ.1, smul_neg, smul_zero, neg_zero]
    rw [brAnti hb x (J x)]
    simp only [hJ.1.1, hJ.1.2, Jneg hJ.1, smul_neg]
    module
  · simp only [complexBracketParts, nijenhuis]
    rw [hJ.1.1]
    abel
  · simp only [diffNijenhuis, sub_self]
    rw [Jzero hJ.1, sub_self]
  · refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun v => ?_⟩
    · show A (J (Ainv (x + y))) = A (J (Ainv x)) + A (J (Ainv y))
      rw [hAi.1, hJ.1.1, hA.1]
    · show A (J (Ainv (c • x))) = c • A (J (Ainv x))
      rw [hAi.2, hJ.1.2, hA.2]
    · show A (J (Ainv (A (J (Ainv v))))) = -v
      rw [h2, hJ.2]
      have := (AddMonoidHom.mk' A hA.1).map_neg (Ainv v)
      simp only [AddMonoidHom.mk'_apply] at this
      rw [this, h1]
  · have hr : r ≠ 1 := by linarith
    have hpos : 0 < 1 - r := by linarith
    unfold schauderPartialSum
    rw [geom_sum_eq hr]
    have : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [this]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith [pow_nonneg hr0 N])
  · obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, by simpa [schauderPartialSum] using hN⟩
  · unfold symmetrizedDot euclDot
    rw [hJ.2, hJ.2]
    simp only [Pi.neg_apply, neg_mul_neg]
    ring
  · unfold symmetrizedDot euclDot
    rw [hJ.2]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
