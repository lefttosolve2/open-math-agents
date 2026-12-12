import OMAStatements.S_mo_457905
import Mathlib
-- Credit: @pankajarm

namespace OMA.X178w8A

open OMA.S_mo_457905

theorem lin_of {V : Type} [AddCommGroup V] [Module ℝ V] (J : V → V) (h : IsLinearEndo J) :
    ∃ L : V →ₗ[ℝ] V, ⇑L = J :=
  ⟨{ toFun := J, map_add' := h.1, map_smul' := h.2 }, rfl⟩

theorem bil_of {V : Type} [AddCommGroup V] [Module ℝ V] (br : V → V → V)
    (h : IsLieBracket br) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] V, (fun x y => B x y) = br :=
  ⟨LinearMap.mk₂ ℝ br h.1 h.2.1 h.2.2.1 h.2.2.2.1, rfl⟩

theorem part1a (V : Type) [AddCommGroup V] [Module ℝ V] (J : V → V) (hJ : IsAlmostComplex J) :
    Function.Bijective J ∧
        (∀ x : V, J (-J x) = x ∧ (-J (J x)) = x) ∧
        (∀ (c : ℝ) (v : V), J v = c • v → v = 0) := by
  obtain ⟨⟨L, rfl⟩, hJJ⟩ := And.intro (lin_of J hJ.1) hJ.2
  refine ⟨⟨fun a b hab => ?_, fun y => ⟨-L y, by rw [map_neg, hJJ, neg_neg]⟩⟩, fun x => ?_, ?_⟩
  · have := congrArg L hab
    rw [hJJ, hJJ] at this
    exact neg_injective this
  · rw [map_neg, hJJ, neg_neg]; exact ⟨rfl, rfl⟩
  · intro c v hv
    have h2 := hJJ v
    rw [hv, map_smul, hv, smul_smul] at h2
    have h3 : (c * c + 1) • v = 0 := by rw [add_smul, h2, one_smul, neg_add_cancel]
    have hne : c * c + 1 ≠ 0 := ne_of_gt (by nlinarith [mul_self_nonneg c])
    exact (smul_eq_zero.mp h3).resolve_left hne

theorem part1b (k : ℕ) (J : (Fin (2 * k + 1) → ℝ) → (Fin (2 * k + 1) → ℝ)) :
    ¬ IsAlmostComplex J := by
  intro hJ
  obtain ⟨L, rfl⟩ := lin_of J hJ.1
  have hJJ := hJ.2
  have hcomp : L.comp L = (-1 : ℝ) • LinearMap.id := by
    apply LinearMap.ext; intro x
    rw [LinearMap.comp_apply, hJJ]; simp
  have hd := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun] at hd
  have : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; simp
  rw [this] at hd
  nlinarith [mul_self_nonneg (LinearMap.det L)]

theorem part2 (V : Type) [AddCommGroup V] [Module ℝ V]
      (br : V → V → V) (J : V → V) (hb : IsLieBracket br) (hJ : IsAlmostComplex J) :
      (∀ x y : V, nijenhuis br J x y = -nijenhuis br J y x) ∧
      (∀ x : V, nijenhuis br J x x = 0) ∧
      (∀ x y : V, nijenhuis br J (J x) y = -J (nijenhuis br J x y)) ∧
      (∀ x y : V, nijenhuis br J x (J y) = -J (nijenhuis br J x y)) ∧
      (∀ x : V, ∀ (a b : ℝ), nijenhuis br J x (a • x + b • J x) = 0) := by
  have halt := hb.2.2.2.2.1
  obtain ⟨⟨L, rfl⟩, hJJ⟩ := And.intro (lin_of J hJ.1) hJ.2
  obtain ⟨B, rfl⟩ := bil_of br hb
  have hskew : ∀ x y, B x y = - B y x := by
    intro x y
    have := halt (x + y)
    have hx : B x x = 0 := halt x
    have hy : B y y = 0 := halt y
    simp only [map_add, LinearMap.add_apply] at this
    rw [hx, hy] at this
    rw [eq_neg_iff_add_eq_zero]
    calc B x y + B y x = 0 + B y x + (B x y + 0) := by abel
      _ = 0 := this
  have hNskew : ∀ x y : V, nijenhuis (fun x y => B x y) L x y
      = -nijenhuis (fun x y => B x y) L y x := by
    intro x y
    simp only [nijenhuis]
    rw [hskew (L x) (L y), hskew (L x) y, hskew x (L y), hskew x y]
    simp only [map_neg]; abel
  have hNxx : ∀ x : V, nijenhuis (fun x y => B x y) L x x = 0 := by
    intro x
    have h := hNskew x x
    have h2 : (2:ℝ) • nijenhuis (fun x y => B x y) L x x = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hNJ2 : ∀ x y : V, nijenhuis (fun x y => B x y) L x (L y)
      = -L (nijenhuis (fun x y => B x y) L x y) := by
    intro x y
    simp only [nijenhuis, hJJ, map_neg, map_sub]
    abel
  refine ⟨hNskew, hNxx, ?_, hNJ2, ?_⟩
  · intro x y
    simp only [nijenhuis, hJJ, map_neg, map_sub, LinearMap.neg_apply]
    abel
  · intro x a b
    have hlin : nijenhuis (fun x y => B x y) L x (a • x + b • L x)
        = a • nijenhuis (fun x y => B x y) L x x + b • nijenhuis (fun x y => B x y) L x (L x) := by
      simp only [nijenhuis, map_add, map_smul, hJJ, smul_sub, smul_neg, map_neg]
      module
    rw [hlin, hNJ2, hNxx]; simp

theorem part3 :
    ((∀ (V : Type) [AddCommGroup V] [Module ℝ V]
        (br : V → V → V) (J : V → V),
        IsLieBracket br → IsAlmostComplex J →
        ∀ x y : V,
          (complexBracketParts br J x y).1 + J (complexBracketParts br J x y).2 =
            -nijenhuis br J x y) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℝ V]
        (J : V → V),
        IsAlmostComplex J →
        (∀ u v : V, diffNijenhuis J (fun _ _ => 0) u v = 0) ∧
        (∀ (A Ainv : V → V), IsLinearEndo A → IsLinearEndo Ainv →
          (∀ v, A (Ainv v) = v) → (∀ v, Ainv (A v) = v) →
          IsAlmostComplex (fun v => A (J (Ainv v)))))) := by
  refine ⟨?_, ?_⟩
  · intro V _ _ br J hb hJ x y
    obtain ⟨⟨L, rfl⟩, hJJ⟩ := And.intro (lin_of J hJ.1) hJ.2
    simp only [complexBracketParts, nijenhuis, map_add]
    abel
  · intro V _ _ J hJ
    obtain ⟨⟨L, rfl⟩, hJJ⟩ := And.intro (lin_of J hJ.1) hJ.2
    refine ⟨fun u v => by simp [diffNijenhuis], ?_⟩
    intro A Ainv hA hAi h1 h2
    obtain ⟨LA, rfl⟩ := lin_of A hA
    obtain ⟨LB, rfl⟩ := lin_of Ainv hAi
    refine ⟨⟨fun x y => by simp, fun c x => by simp⟩, fun x => ?_⟩
    simp only [h2, hJJ, map_neg, h1]

theorem part4 :
    ((∀ (r : ℝ), 0 ≤ r → r < 1 →
        ∀ N : ℕ, schauderPartialSum r N ≤ 1 / (1 - r)) ∧
      (∀ M : ℝ, ∃ N : ℕ, M < schauderPartialSum 1 N) ∧
      (∀ (n : ℕ) (J : (Fin n → ℝ) → (Fin n → ℝ)),
        IsAlmostComplex J →
        (∀ u v : Fin n → ℝ, symmetrizedDot n J (J u) (J v) = symmetrizedDot n J u v) ∧
        (∀ u : Fin n → ℝ, symmetrizedDot n J u (J u) = 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r h0 h1 N
    unfold schauderPartialSum
    have hpos : 0 < 1 - r := by linarith
    rw [le_div_iff₀ hpos, geom_sum_mul_neg]
    have : 0 ≤ r ^ N := pow_nonneg h0 N
    linarith
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    exact ⟨N, by simp [schauderPartialSum, hN]⟩
  · intro n J hJ
    have hJJ := hJ.2
    have hneg : ∀ u v : Fin n → ℝ, euclDot n (-u) (-v) = euclDot n u v := by
      intro u v; simp [euclDot]
    refine ⟨fun u v => ?_, fun u => ?_⟩
    · simp only [symmetrizedDot, hJJ, hneg]; ring
    · simp only [symmetrizedDot, hJJ, euclDot, Pi.neg_apply]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by ring

end OMA.X178w8A

theorem OMA.solution : type_of% @OMA.S_mo_457905.main :=
  ⟨⟨OMA.X178w8A.part1a, OMA.X178w8A.part1b⟩, OMA.X178w8A.part2, OMA.X178w8A.part3,
    OMA.X178w8A.part4⟩
