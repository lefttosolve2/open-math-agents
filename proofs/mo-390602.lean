import OMAStatements.S_mo_390602
import Mathlib

namespace OMA.X390602
open MvPolynomial OMA.S_mo_390602

theorem lin_deg {d : ℕ} (M : Mat d) (i : Fin d) :
    (∑ j, C (M i j) * X j : Poly d).totalDegree ≤ 1 := by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, totalDegree_X]

theorem subst_mono_deg {d : ℕ} (M : Mat d) (e : Fin d →₀ ℕ) :
    (substitute M (monomial e 1)).totalDegree ≤ e.sum (fun _ k => k) := by
  rw [substitute, aeval_monomial, map_one, one_mul]
  unfold Finsupp.prod Finsupp.sum
  apply (totalDegree_finset_prod _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  calc e i * totalDegree (∑ j, C (M i j) * X j : Poly d) ≤ e i * 1 :=
        Nat.mul_le_mul_left _ (lin_deg M i)
    _ = e i := mul_one _

theorem eval_subst {d : ℕ} (M : Mat d) (p : Poly d) (v : Fin d → ℂ) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  have key := comp_aeval (R := ℂ) (f := fun i => (∑ j, C (M i j) * X j : Poly d)) (aeval v)
  have h := DFunLike.congr_fun key p
  simp only [AlgHom.comp_apply] at h
  calc eval v (substitute M p)
      = aeval v (aeval (fun i => (∑ j, C (M i j) * X j : Poly d)) p) := by
        rfl
    _ = aeval (fun i => aeval v (∑ j, C (M i j) * X j : Poly d)) p := h
    _ = eval (M.mulVec v) p := by
        change eval (fun i => eval v (∑ j, C (M i j) * X j : Poly d)) p = _
        congr 2
        funext i
        simp [Matrix.mulVec, dotProduct]

theorem eval_rey {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) (p : Poly d)
    (v : Fin d → ℂ) :
    eval v (reynolds ρ p) = (Fintype.card G : ℂ)⁻¹ * ∑ g, eval ((ρ g).mulVec v) p := by
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, smul_eval, map_sum, eval_subst]

theorem rey_inv {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) (p : Poly d)
    (h : G) (v : Fin d → ℂ) :
    eval ((ρ h).mulVec v) (reynolds ρ p) = eval v (reynolds ρ p) := by
  rw [eval_rey, eval_rey]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight h) (fun g => eval ((ρ g).mulVec v) p)]
  apply Finset.sum_congr rfl
  intro g _
  simp [Matrix.mulVec_mulVec]

theorem rey_deg {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) (e : Fin d →₀ ℕ) :
    (reynolds ρ (monomial e 1)).totalDegree ≤ e.sum (fun _ k => k) := by
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro g _
  exact subst_mono_deg _ e

theorem rey_fix {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) (p : Poly d)
    (hp : ∀ g v, eval ((ρ g).mulVec v) p = eval v p) : reynolds ρ p = p := by
  have hs : ∀ g, substitute (ρ g) p = p := fun g =>
    MvPolynomial.funext (fun v => by rw [eval_subst, hp])
  simp only [reynolds, LinearMap.smul_apply, LinearMap.sum_apply,
    AlgHom.toLinearMap_apply, hs, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

end OMA.X390602

open MvPolynomial OMA.S_mo_390602 in
theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  classical
  have hle : ∀ (e : Fin d →₀ ℕ) i, e i ≤ e.sum (fun _ k => k) := by
    intro e i
    by_cases hi : i ∈ e.support
    · exact Finset.single_le_sum (f := fun i => e i) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.1 hi]; exact Nat.zero_le _
  haveI : Finite (Exponents d n) := by
    refine Finite.of_injective
      (fun e : Exponents d n => fun i : Fin d => (⟨e.1 i, by have := hle e.1 i; have := e.2; omega⟩ : Fin (n + 1))) ?_
    intro e1 e2 h
    apply Subtype.ext
    ext i
    have := congrFun h i
    simp only [Fin.mk.injEq] at this
    exact this
  set s : Set (Poly d) := Set.range (fun e : Exponents d n => averagedMonomial ρ e) with hs
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent ℂ s
  have hpre : ∀ b : t, ∃ e : Exponents d n, averagedMonomial ρ e = b := fun b => hts b.2
  choose E hE using hpre
  haveI : Finite t := ((Set.finite_range _).subset hts).to_subtype
  have hfun : (fun b => averagedMonomial ρ (E b)) = ((↑) : t → Poly d) := funext hE
  refine ⟨t, inferInstance, E, ?_, ?_, ?_⟩
  · intro b1 b2 h
    apply Subtype.ext
    rw [← hE b1, ← hE b2, h]
  · rw [hfun]; exact hli
  · intro p
    rw [hfun, Subtype.range_coe, hspan]
    constructor
    · intro hp
      refine Submodule.span_induction
        (p := fun q _ => q.totalDegree ≤ n ∧ ∀ (g : G) (v : Fin d → ℂ),
          eval ((ρ g).mulVec v) q = eval v q) ?_ ?_ ?_ ?_ hp
      · rintro q ⟨e, rfl⟩
        exact ⟨(OMA.X390602.rey_deg ρ e.1).trans e.2, fun g v => OMA.X390602.rey_inv ρ _ g v⟩
      · exact ⟨by simp, fun g v => by simp⟩
      · intro x y _ _ hx hy
        exact ⟨(totalDegree_add _ _).trans (max_le hx.1 hy.1),
          fun g v => by simp [hx.2 g v, hy.2 g v]⟩
      · intro c x _ hx
        exact ⟨(totalDegree_smul_le _ _).trans hx.1, fun g v => by simp [smul_eval, hx.2 g v]⟩
    · rintro ⟨hdeg, hinv⟩
      rw [← OMA.X390602.rey_fix ρ p hinv]
      rw [p.as_sum]
      rw [map_sum]
      apply Submodule.sum_mem
      intro v hv
      have : monomial v (coeff v p) = coeff v p • monomial v (1 : ℂ) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [this, map_smul]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨⟨v, (le_totalDegree hv).trans hdeg⟩, rfl⟩
