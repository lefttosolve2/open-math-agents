import OMAStatements.S_mo_390602

namespace OMA.P_mo_390602

open OMA.S_mo_390602 MvPolynomial
open scoped BigOperators

private lemma eval_substitute {d : ℕ} (M : Mat d) (p : Poly d) (v : Fin d → ℂ) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  unfold substitute
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, aeval_X, eval_X, map_sum]
    simp [Matrix.mulVec, dotProduct]

private lemma totalDegree_substitute_le {d : ℕ} (M : Mat d) (p : Poly d) :
    (substitute M p).totalDegree ≤ p.totalDegree := by
  have hlin : ∀ i : Fin d, (∑ j : Fin d, C (M i j) * X j : Poly d).totalDegree ≤ 1 := by
    intro i
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans (totalDegree_mul _ _) ?_
    simp [totalDegree_C, totalDegree_X]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun e he => ?_)
  have hsub_m : substitute M (monomial e (p.coeff e)) =
      C (p.coeff e) * ∏ i ∈ e.support, (∑ j, C (M i j) * X j) ^ e i := by
    unfold substitute
    rw [aeval_monomial]
    simp [Finsupp.prod]
  rw [hsub_m]
  refine le_trans (totalDegree_mul _ _) ?_
  rw [totalDegree_C, zero_add]
  refine le_trans (totalDegree_finsetProd e.support (fun i => (∑ j, C (M i j) * X j) ^ e i)) ?_
  have hpow : ∀ i ∈ e.support,
      totalDegree ((∑ j, C (M i j) * X j) ^ e i) ≤ e i * totalDegree (∑ j, C (M i j) * X j) :=
    fun i _ => totalDegree_pow _ _
  have h1 : ∀ i ∈ e.support, e i * totalDegree (∑ j, C (M i j) * X j) ≤ e i * 1 :=
    fun i _ => Nat.mul_le_mul_left _ (hlin i)
  calc
    ∑ i ∈ e.support, totalDegree ((∑ j, C (M i j) * X j) ^ e i)
        ≤ ∑ i ∈ e.support, e i * totalDegree (∑ j, C (M i j) * X j) :=
      Finset.sum_le_sum hpow
    _ ≤ ∑ i ∈ e.support, e i * 1 := Finset.sum_le_sum h1
    _ = e.sum fun _ k => k := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := le_totalDegree he

private lemma totalDegree_reynolds_le {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) :
    (reynolds ρ p).totalDegree ≤ p.totalDegree := by
  unfold reynolds
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply]
  refine le_trans (totalDegree_smul_le _ _) ?_
  refine le_trans (totalDegree_finsetSum _ _) ?_
  exact Finset.sup_le fun g _ => totalDegree_substitute_le (ρ g) p

private lemma eval_reynolds {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (v : Fin d → ℂ) :
    eval v (reynolds ρ p) =
      ((Fintype.card G : ℂ)⁻¹) * ∑ g : G, eval ((ρ g).mulVec v) p := by
  unfold reynolds
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, AlgHom.toLinearMap_apply,
    smul_eq_C_mul, map_mul, eval_C, map_sum, eval_substitute]

private lemma reynolds_invariant {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (g : G) (v : Fin d → ℂ) :
    eval ((ρ g).mulVec v) (reynolds ρ p) = eval v (reynolds ρ p) := by
  rw [eval_reynolds, eval_reynolds]
  congr 1
  have hmul : ∀ h : G, (ρ h).mulVec ((ρ g).mulVec v) = (ρ (h * g)).mulVec v := by
    intro h
    rw [Matrix.mulVec_mulVec, ← map_mul]
  simp_rw [hmul]
  exact Equiv.sum_comp (Equiv.mulRight g) (fun h => eval ((ρ h).mulVec v) p)

private lemma finite_exponents (d n : ℕ) : Finite (Exponents d n) := by
  let f : Exponents d n → (Fin d → Fin (n + 1)) := fun e i =>
    ⟨e.1 i, Nat.lt_succ_of_le (by
      have h1 : e.1 i ≤ e.1.sum fun _ k => k := by
        by_cases hi : i ∈ e.1.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · simp only [Finsupp.mem_support_iff, not_not] at hi
          simp [hi]
      exact le_trans h1 e.2)⟩
  refine Finite.of_injective f ?_
  intro e₁ e₂ h
  apply Subtype.ext
  ext i
  have hi := congrArg (fun g => (g i).val) h
  exact hi

theorem solution : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  let _ : Finite (Exponents d n) := finite_exponents d n
  let W : Submodule ℂ (Poly d) :=
    Submodule.span ℂ (Set.range (averagedMonomial (n := n) ρ))
  have hW_iff : ∀ p : Poly d,
      p ∈ W ↔ p.totalDegree ≤ n ∧ ∀ (g : G) (v : Fin d → ℂ),
        eval ((ρ g).mulVec v) p = eval v p := by
    intro p
    constructor
    · intro hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨e, rfl⟩
        refine ⟨?_, fun g v => reynolds_invariant ρ (monomial e.val 1) g v⟩
        refine le_trans (totalDegree_reynolds_le ρ (monomial e.val 1)) ?_
        rw [totalDegree_monomial _ one_ne_zero]
        exact e.2
      | zero =>
        refine ⟨by simp, fun _ _ => by simp⟩
      | add x y _ _ ihx ihy =>
        refine ⟨le_trans (totalDegree_add x y) (max_le ihx.1 ihy.1), fun g v => by
          simp [map_add, ihx.2 g v, ihy.2 g v]⟩
      | smul c x _ ihx =>
        refine ⟨le_trans (totalDegree_smul_le c x) ihx.1, fun g v => by
          simp [ihx.2 g v]⟩
    · rintro ⟨hdeg, hinv⟩
      have hfix : reynolds ρ p = p := by
        apply MvPolynomial.funext
        intro v
        rw [eval_reynolds]
        have hsum : ∑ g : G, eval ((ρ g).mulVec v) p = (Fintype.card G : ℂ) * eval v p := by
          simp_rw [hinv _ v]
          simp
        rw [hsum]
        have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hcard]
      rw [← hfix]
      have hp_eq : p = ∑ e ∈ p.support, p.coeff e • monomial e (1 : ℂ) := by
        conv_lhs => rw [p.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [smul_monomial]
      rw [hp_eq, map_sum]
      refine Submodule.sum_mem W fun e he => ?_
      rw [map_smul]
      refine Submodule.smul_mem W _ ?_
      have he_deg : (e.sum fun _ k => k) ≤ n := le_trans (le_totalDegree he) hdeg
      exact Submodule.subset_span ⟨⟨e, he_deg⟩, rfl⟩
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range (averagedMonomial (n := n) ρ))
  let B := {x : Poly d // x ∈ s}
  have hchoose : ∀ b : B, ∃ e : Exponents d n, averagedMonomial ρ e = b.1 :=
    fun b => hs_sub b.2
  let e : B → Exponents d n := fun b => (hchoose b).choose
  have he_eq : ∀ b : B, averagedMonomial ρ (e b) = b.1 := fun b => (hchoose b).choose_spec
  have he_inj : Function.Injective e := by
    intro b₁ b₂ h
    apply Subtype.ext
    rw [← he_eq b₁, ← he_eq b₂, h]
  have hB_fin : Finite B := Finite.of_injective e he_inj
  refine ⟨B, hB_fin, e, he_inj, ?_, ?_⟩
  · have hli : LinearIndependent ℂ (fun b : B => b.1) := hs_li
    simpa [he_eq] using hli
  · intro p
    have hrange : Set.range (fun b : B => averagedMonomial ρ (e b)) = s := by
      ext x
      simp only [Set.mem_range, he_eq, Subtype.exists, exists_prop, exists_eq_right, B]
    rw [hrange, hs_span]
    exact hW_iff p

end OMA.P_mo_390602

theorem OMA.solution : type_of% @OMA.S_mo_390602.main :=
  OMA.P_mo_390602.solution
