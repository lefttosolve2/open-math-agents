import OMAReductions.R_arxiv_2605_12793_R1

namespace OMA.P_arxiv_2605_12793_R1_H1

open OMA.S_arxiv_2605_12793 OMA.R_arxiv_2605_12793_R1

private def wordProd {G : Type} [Group G] {a n : ℕ}
    (p : FreeGroup (Fin a) →* G) (w : Fin n → Fin a × Bool) : G :=
  (List.ofFn fun i => letterValue p (w i)).prod

private noncomputable def transferMatrix {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {a : ℕ} (p : FreeGroup (Fin a) →* G) : Matrix G G ℚ :=
  Matrix.of fun g h =>
    ((Finset.univ.filter fun l : Fin a × Bool => g * letterValue p l = h).card : ℚ)

private lemma wordProd_succ {G : Type} [Group G] {a n : ℕ}
    (p : FreeGroup (Fin a) →* G) (w : Fin (n + 1) → Fin a × Bool) :
    wordProd p w = wordProd p (fun i : Fin n => w i.castSucc) * letterValue p (w (Fin.last n)) := by
  unfold wordProd
  rw [List.ofFn_succ', List.prod_concat]

private lemma transferMatrix_pow_apply {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {a : ℕ} (p : FreeGroup (Fin a) →* G) :
    ∀ (n : ℕ) (g h : G),
      (transferMatrix p ^ n) g h =
        ((Finset.univ.filter fun w : Fin n → Fin a × Bool => g * wordProd p w = h).card : ℚ)
  | 0, g, h => by
    have hcard :
        (Finset.univ.filter fun w : Fin 0 → Fin a × Bool => g * wordProd p w = h).card =
          if g = h then 1 else 0 := by
      have huniv : (Finset.univ : Finset (Fin 0 → Fin a × Bool)) = {Fin.elim0} := by
        ext w
        exact ⟨fun _ => Finset.mem_singleton.mpr (Subsingleton.elim w Fin.elim0),
          fun _ => Finset.mem_univ _⟩
      rw [huniv, Finset.filter_singleton]
      simp only [wordProd, List.ofFn_zero, List.prod_nil, mul_one]
      split_ifs <;> simp
    rw [pow_zero, hcard]
    by_cases hgh : g = h <;> simp [Matrix.one_apply, hgh]
  | n + 1, g, h => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [transferMatrix_pow_apply p n]
    change ∑ k : G,
        ((Finset.univ.filter fun w : Fin n → Fin a × Bool => g * wordProd p w = k).card : ℚ) *
        ((Finset.univ.filter fun l : Fin a × Bool => k * letterValue p l = h).card : ℚ) =
      ((Finset.univ.filter fun w : Fin (n + 1) → Fin a × Bool => g * wordProd p w = h).card : ℚ)
    norm_cast
    let e : (Fin (n + 1) → Fin a × Bool) ≃ (Fin n → Fin a × Bool) × (Fin a × Bool) :=
      { toFun := fun w => (fun i => w i.castSucc, w (Fin.last n))
        invFun := fun wl => Fin.snoc wl.1 wl.2
        left_inv := fun w => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp
          · simp
        right_inv := fun ⟨w, l⟩ => Prod.ext (funext fun i => by simp) (by simp) }
    have hcard_eq :
        (Finset.univ.filter fun w : Fin (n + 1) → Fin a × Bool => g * wordProd p w = h).card =
        (Finset.univ.filter fun wl : (Fin n → Fin a × Bool) × (Fin a × Bool) =>
          (g * wordProd p wl.1) * letterValue p wl.2 = h).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        simpa [e, wordProd_succ, mul_assoc] using hw
      · intro w₁ _ w₂ _ hwe
        exact e.injective hwe
      · intro wl hwl
        refine ⟨e.symm wl, ?_, e.apply_symm_apply wl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwl ⊢
        have h1 : (fun i : Fin n => e.symm wl i.castSucc) = wl.1 := by
          funext i; simp [e]
        have h2 : e.symm wl (Fin.last n) = wl.2 := by simp [e]
        simpa [wordProd_succ, h1, h2, mul_assoc] using hwl
    rw [hcard_eq]
    have hbi :
        (Finset.univ.filter fun wl : (Fin n → Fin a × Bool) × (Fin a × Bool) =>
          (g * wordProd p wl.1) * letterValue p wl.2 = h) =
        Finset.univ.biUnion fun k : G =>
          (Finset.univ.filter fun w : Fin n → Fin a × Bool => g * wordProd p w = k) ×ˢ
          (Finset.univ.filter fun l : Fin a × Bool => k * letterValue p l = h) := by
      ext ⟨w, l⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_product]
      constructor
      · intro hwl
        exact ⟨g * wordProd p w, rfl, hwl⟩
      · rintro ⟨k, rfl, hkl⟩
        exact hkl
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.card_product]
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨w, l⟩ h₁ h₂
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.1.symm.trans h₂.1)

private theorem main_fintype {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (a : ℕ) (p : FreeGroup (Fin a) →* G) :
    ∃ (d v : Polynomial ℚ), d.coeff 0 = 1 ∧
      (d : PowerSeries ℚ) * cogrowthSeries p = (v : PowerSeries ℚ) := by
  let M : Matrix G G ℚ := transferMatrix p
  let φ : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom (R := ℚ)
  let A : Matrix G G (Polynomial ℚ) :=
    1 - (Polynomial.X : Polynomial ℚ) • M.map (Polynomial.C (R := ℚ))
  let S : Matrix G G (PowerSeries ℚ) :=
    Matrix.of fun g h => PowerSeries.mk fun n => (M ^ n) g h
  have hAS : A.map φ * S = 1 := by
    ext g h n
    rw [Matrix.mul_apply]
    have hentry : ∀ k : G, (A.map φ) g k =
        (if g = k then (1 : PowerSeries ℚ) else 0) - PowerSeries.X * PowerSeries.C (M g k) := by
      intro k
      simp only [Matrix.map_apply, A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, map_sub, map_mul, φ]
      have h1 : (Polynomial.coeToPowerSeries.ringHom
          (if g = k then (1 : Polynomial ℚ) else 0)) =
          if g = k then (1 : PowerSeries ℚ) else 0 := by
        split_ifs <;> simp
      rw [h1]
      simp [Polynomial.coeToPowerSeries.ringHom_apply]
    simp_rw [hentry, sub_mul]
    rw [Finset.sum_sub_distrib, map_sub]
    have hsum1 : ∑ k : G, (if g = k then (1 : PowerSeries ℚ) else 0) * S k h = S g h := by
      simp
    rw [hsum1]
    cases n with
    | zero =>
      have hzero : (PowerSeries.coeff 0)
          (∑ k : G, PowerSeries.X * PowerSeries.C (M g k) * S k h) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
      rw [hzero, sub_zero]
      simp only [S, Matrix.of_apply, PowerSeries.coeff_mk, pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ n =>
      have hsucc : (PowerSeries.coeff (n + 1))
          (∑ k : G, PowerSeries.X * PowerSeries.C (M g k) * S k h) =
          ∑ k : G, M g k * (M ^ n) k h := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]
        simp [S]
      rw [hsucc]
      have hpow : (PowerSeries.coeff (n + 1)) (S g h) = ∑ k : G, M g k * (M ^ n) k h := by
        simp only [S, Matrix.of_apply, PowerSeries.coeff_mk, pow_succ', Matrix.mul_apply]
      rw [hpow, sub_self]
      simp only [Matrix.one_apply]
      split_ifs <;> simp
  have hadj : φ A.det • S = A.adjugate.map φ := by
    have h1 := congrArg (fun X => A.adjugate.map φ * X) hAS
    simp only [Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc] at h1
    have hmul : A.adjugate.map φ * A.map φ = (A.adjugate * A).map φ := by
      ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]
    rw [hmul, Matrix.adjugate_mul] at h1
    have hsmul : (A.det • (1 : Matrix G G (Polynomial ℚ))).map φ =
        φ A.det • (1 : Matrix G G (PowerSeries ℚ)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsmul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact h1
  have hS11 : S 1 1 = cogrowthSeries p := by
    apply PowerSeries.ext
    intro n
    simp only [S, Matrix.of_apply, PowerSeries.coeff_mk, M]
    rw [transferMatrix_pow_apply p n 1 1]
    rw [cogrowthSeries, PowerSeries.coeff_mk]
    simp only [one_mul, wordProd]
    congr 2
    ext w
    simp
  have hdet0 : A.det.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change Polynomial.evalRingHom 0 A.det = 1
    rw [RingHom.map_det]
    have hA0 : A.map (Polynomial.evalRingHom 0) = (1 : Matrix G G ℚ) := by
      ext i j
      simp only [Matrix.map_apply, A, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, Polynomial.coe_evalRingHom]
      split_ifs <;> simp
    rw [RingHom.mapMatrix_apply, hA0, Matrix.det_one]
  refine ⟨A.det, A.adjugate 1 1, hdet0, ?_⟩
  have h11 := congrFun (congrFun hadj 1) 1
  simpa only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hS11, φ,
    Polynomial.coeToPowerSeries.ringHom_apply] using h11

theorem main : H1 := by
  intro G _ _ a p
  let : Fintype G := Fintype.ofFinite G
  classical
  exact main_fintype a p

end OMA.P_arxiv_2605_12793_R1_H1

theorem OMA.solution : OMA.R_arxiv_2605_12793_R1.H1 := OMA.P_arxiv_2605_12793_R1_H1.main
