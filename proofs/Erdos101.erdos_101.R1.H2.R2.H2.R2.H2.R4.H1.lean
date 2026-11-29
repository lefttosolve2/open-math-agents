import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R4.H1
-- Credit: @Lexovian

private noncomputable def lineParam (a b : EuclideanSpace ℝ (Fin 2)) : Fin 2 → Polynomial ℝ :=
  fun i => Polynomial.C (a i) + Polynomial.C (b i - a i) * Polynomial.X

private lemma eval_pullback (a b : EuclideanSpace ℝ (Fin 2)) (G : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    Polynomial.eval t (MvPolynomial.eval₂ Polynomial.C (lineParam a b) G) =
      MvPolynomial.eval (fun i => t * (b i - a i) + a i) G := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    simp [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
  | add p q hp hq =>
    simp [MvPolynomial.eval₂_add, Polynomial.eval_add, MvPolynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_mul,
      MvPolynomial.eval_X, hp, lineParam, mul_comm, add_comm]

private lemma lineParam_natDegree_le (a b : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (lineParam a b i).natDegree ≤ 1 := by
  dsimp [lineParam]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp [Polynomial.natDegree_C]
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simp [Polynomial.natDegree_C, Polynomial.natDegree_X]

private lemma pullback_natDegree_le (a b : EuclideanSpace ℝ (Fin 2)) (G : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.eval₂ Polynomial.C (lineParam a b) G).natDegree ≤ G.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro m hm
  dsimp only [Function.comp_apply]
  have hterm : (Polynomial.C (MvPolynomial.coeff m G) *
      ∏ x : Fin 2, lineParam a b x ^ m x).natDegree ≤ m 0 + m 1 := by
    refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Fin.sum_univ_two]
    have h0 : (lineParam a b 0 ^ m 0).natDegree ≤ m 0 :=
      (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (m 0) (lineParam_natDegree_le a b 0)).trans (mul_one (m 0)).le)
    have h1 : (lineParam a b 1 ^ m 1).natDegree ≤ m 1 :=
      (Polynomial.natDegree_pow_le).trans
        ((Nat.mul_le_mul_left (m 1) (lineParam_natDegree_le a b 1)).trans (mul_one (m 1)).le)
    omega
  have hdeg : m 0 + m 1 ≤ G.totalDegree := by
    rw [MvPolynomial.totalDegree]
    refine le_trans ?_ (Finset.le_sup hm)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  exact hterm.trans hdeg

open Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R4.H1 := by
  intro G S a b _ hex
  let P : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C (lineParam a b) G
  obtain ⟨p₀, hp₀_line, hp₀_nz⟩ := hex
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp₀_line
  obtain ⟨t₀, rfl⟩ := hp₀_line
  have hP_nz : P ≠ 0 := by
    intro h0
    apply hp₀_nz
    have hev : Polynomial.eval t₀ P = 0 := by simp [h0]
    rw [eval_pullback] at hev
    have hfun : (fun i : Fin 2 => (AffineMap.lineMap a b t₀) i) =
        (fun i : Fin 2 => t₀ * (b i - a i) + a i) := by
      funext i
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [hfun]
    exact hev
  let F := S.filter (fun p => p ∈ line[ℝ, a, b] ∧ MvPolynomial.eval (fun i => p i) G = 0)
  have hex_t : ∀ p, p ∈ F → ∃ t : ℝ, AffineMap.lineMap a b t = p := by
    intro p hp
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2.1
  let param : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => if h : p ∈ F then Classical.choose (hex_t p h) else 0
  have hmaps : ∀ p ∈ F, param p ∈ P.roots.toFinset := by
    intro p hp
    have ht_eq : param p = Classical.choose (hex_t p hp) := dif_pos hp
    rw [ht_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_nz, Polynomial.IsRoot, eval_pullback]
    have hpt := Classical.choose_spec (hex_t p hp)
    have hzero := (Finset.mem_filter.mp hp).2.2
    have hfun : (fun i : Fin 2 => Classical.choose (hex_t p hp) * (b i - a i) + a i) =
        (fun i : Fin 2 => p i) := by
      funext i
      have hi : (AffineMap.lineMap a b (Classical.choose (hex_t p hp))) i = p i :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) hpt
      rw [← hi]
      simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    rw [hfun]
    exact hzero
  have hinj : Set.InjOn param (F : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    have ht : Classical.choose (hex_t p₁ hp₁) = Classical.choose (hex_t p₂ hp₂) := by
      dsimp only [param] at heq
      rw [dif_pos hp₁, dif_pos hp₂] at heq
      exact heq
    have hs₁ := Classical.choose_spec (hex_t p₁ hp₁)
    have hs₂ := Classical.choose_spec (hex_t p₂ hp₂)
    rw [← hs₁, ← hs₂, ht]
  have hc1 : F.card ≤ P.roots.toFinset.card := Finset.card_le_card_of_injOn param hmaps hinj
  have hc2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hc3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  have hc4 : P.natDegree ≤ G.totalDegree := pullback_natDegree_le a b G
  have htot : F.card ≤ G.totalDegree := hc1.trans (hc2.trans (hc3.trans hc4))
  convert htot
