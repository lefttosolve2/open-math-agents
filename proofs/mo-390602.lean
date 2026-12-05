import OMAStatements.S_mo_390602
import Mathlib

open MvPolynomial OMA.S_mo_390602

namespace OMA.Aux390602

/-- Evaluating a linearly substituted polynomial. -/
lemma eval_substitute {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  have h : (eval v).comp (substitute M).toRingHom = eval (M.mulVec v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [substitute]
    · intro i
      simp [substitute, Matrix.mulVec, dotProduct]
  exact RingHom.congr_fun h p

/-- A linear substitution does not raise the total degree. -/
lemma totalDegree_substitute_le {d : ℕ} (M : Mat d) (p : Poly d) :
    (substitute M p).totalDegree ≤ p.totalDegree := by
  have hlin : ∀ i : Fin d, (∑ j, C (M i j) * X j : Poly d).totalDegree ≤ 1 := by
    intro i
    refine totalDegree_finsetSum_le (fun j _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp
  have hmon : ∀ m ∈ p.support,
      (substitute M (monomial m (coeff m p))).totalDegree ≤ p.totalDegree := by
    intro m hm
    have h1 : substitute M (monomial m (coeff m p)) =
        C (coeff m p) * m.prod fun i k => (∑ j, C (M i j) * X j : Poly d) ^ k := by
      unfold substitute
      rw [aeval_monomial, algebraMap_eq]
    rw [h1]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine le_trans ?_ (le_totalDegree hm)
    refine Finset.sum_le_sum (fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    exact (Nat.mul_le_mul_left _ (hlin i)).trans (by simp)
  have h2 : substitute M p = ∑ m ∈ p.support, substitute M (monomial m (coeff m p)) := by
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
  rw [h2]
  exact totalDegree_finsetSum_le hmon

lemma reynolds_apply {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d) (p : Poly d) :
    reynolds ρ p = (Fintype.card G : ℂ)⁻¹ • ∑ g : G, substitute (ρ g) p := by
  simp [reynolds]

lemma eval_reynolds {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (v : Fin d → ℂ) (p : Poly d) :
    eval v (reynolds ρ p) = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, eval ((ρ g).mulVec v) p := by
  rw [reynolds_apply, smul_eval, map_sum]
  simp only [eval_substitute]

lemma reynolds_invariant {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (p : Poly d) (h : G) (v : Fin d → ℂ) :
    eval ((ρ h).mulVec v) (reynolds ρ p) = eval v (reynolds ρ p) := by
  rw [eval_reynolds, eval_reynolds]
  congr 1
  have hmul : ∀ g : G, (ρ g).mulVec ((ρ h).mulVec v) = (ρ (g * h)).mulVec v := by
    intro g
    rw [Matrix.mulVec_mulVec, map_mul]
  simp_rw [hmul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun g => rfl)

lemma reynolds_of_invariant {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (p : Poly d)
    (hp : ∀ (g : G) (v : Fin d → ℂ), eval ((ρ g).mulVec v) p = eval v p) :
    reynolds ρ p = p := by
  apply MvPolynomial.funext
  intro v
  rw [eval_reynolds]
  simp only [hp]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact inv_mul_cancel_left₀ hcard _

lemma totalDegree_reynolds_le {G : Type} [Group G] [Fintype G] {d : ℕ} (ρ : G →* Mat d)
    (p : Poly d) : (reynolds ρ p).totalDegree ≤ p.totalDegree := by
  rw [reynolds_apply]
  refine (totalDegree_smul_le _ _).trans ?_
  exact totalDegree_finsetSum_le (fun g _ => totalDegree_substitute_le _ _)

lemma mem_span_iff {G : Type} [Group G] [Fintype G] (d n : ℕ) (ρ : G →* Mat d) (p : Poly d) :
    p ∈ Submodule.span ℂ (Set.range (averagedMonomial ρ : Exponents d n → Poly d)) ↔
      p.totalDegree ≤ n ∧ ∀ (g : G) (v : Fin d → ℂ),
        eval ((ρ g).mulVec v) p = eval v p := by
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨e, rfl⟩ := hx
      refine ⟨?_, fun g v => reynolds_invariant ρ _ g v⟩
      refine (totalDegree_reynolds_le ρ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact e.2
    | zero => simp
    | add x y _ _ hx hy =>
      exact ⟨(totalDegree_add x y).trans (max_le hx.1 hy.1),
        fun g v => by rw [map_add, map_add, hx.2 g v, hy.2 g v]⟩
    | smul a x _ hx =>
      exact ⟨(totalDegree_smul_le a x).trans hx.1,
        fun g v => by rw [smul_eval, smul_eval, hx.2 g v]⟩
  · rintro ⟨hdeg, hinv⟩
    have h1 : reynolds ρ p = ∑ m ∈ p.support, coeff m p • reynolds ρ (monomial m 1) := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [← reynolds_of_invariant ρ p hinv, h1]
    refine Submodule.sum_mem _ (fun m hm => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨⟨m, (le_totalDegree hm).trans hdeg⟩, rfl⟩

lemma finite_exponents (d n : ℕ) : Finite (Exponents d n) := by
  have hle : ∀ (e : Exponents d n) (i : Fin d), e.val i < n + 1 := by
    intro e i
    have h1 := e.2
    have h2 : e.val i ≤ e.val.sum fun _ k => k := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact Finset.single_le_sum (f := fun i => e.val i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  apply Finite.of_injective
    (fun e : Exponents d n => fun i : Fin d => (⟨e.val i, hle e i⟩ : Fin (n + 1)))
  intro a b hab
  apply Subtype.ext
  ext i
  have h3 := congrFun hab i
  exact Fin.mk.inj h3

end OMA.Aux390602

open OMA.Aux390602 in
theorem OMA.solution : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  have : Finite (Exponents d n) := finite_exponents d n
  obtain ⟨B, e, he, hspan, hli⟩ :=
    exists_linearIndependent' ℂ (averagedMonomial ρ : Exponents d n → Poly d)
  refine ⟨B, Finite.of_injective e he, e, he, hli, fun p => ?_⟩
  have hfun : (fun b => averagedMonomial ρ (e b)) = averagedMonomial ρ ∘ e := rfl
  rw [hfun, hspan]
  exact mem_span_iff d n ρ p
