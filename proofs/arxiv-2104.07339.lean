import OMAStatements.S_arxiv_2104_07339
import Mathlib

namespace OMA.S_arxiv_2104_07339

open MvPolynomial

private lemma poly_eq_zero_of_eval_nat {P : Polynomial ℚ} (h : ∀ n : ℕ, P.eval (n : ℚ) = 0) :
    P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : Function.Injective (fun n : ℕ => (n : ℚ)) := Nat.cast_injective
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  exact h n

private lemma mvpoly_eq_zero_of_eval_nat {P : MvPolynomial (Fin 2) ℚ}
    (h : ∀ x y : ℕ, MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P = 0) : P = 0 := by
  let e := MvPolynomial.finSuccEquiv ℚ 1
  suffices h0 : e P = 0 by exact e.injective (by simpa using h0)
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  let Qk : MvPolynomial (Fin 1) ℚ := (e P).coeff k
  suffices hQk : ∀ y : ℕ, MvPolynomial.eval (fun _ : Fin 1 => (y : ℚ)) Qk = 0 by
    let e0 := MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)
    have hpoly0 : e0 Qk = 0 := by
      apply poly_eq_zero_of_eval_nat
      intro y
      have hhom : (Polynomial.evalRingHom (y : ℚ)).comp e0.toRingHom =
          MvPolynomial.eval (fun _ : Fin 1 => (y : ℚ)) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [e0]
        · intro i; fin_cases i; simp [e0]
      have h1 := RingHom.congr_fun hhom Qk
      change Polynomial.eval (y : ℚ) (e0 Qk) = MvPolynomial.eval (fun _ : Fin 1 => (y : ℚ)) Qk at h1
      rw [h1]
      exact hQk y
    exact e0.injective (by simpa using hpoly0)
  intro y
  have hpoly : (e P).map (MvPolynomial.eval (fun _ : Fin 1 => (y : ℚ))) = 0 := by
    apply poly_eq_zero_of_eval_nat
    intro x
    have hhom : (Polynomial.evalRingHom (x : ℚ)).comp
        ((Polynomial.mapRingHom (MvPolynomial.eval (fun _ : Fin 1 => (y : ℚ)))).comp e.toRingHom) =
        MvPolynomial.eval ![(x : ℚ), (y : ℚ)] := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
          MvPolynomial.eval_C]
        change Polynomial.eval (x : ℚ)
            (Polynomial.map (MvPolynomial.eval fun _ : Fin 1 => (y : ℚ)) (e (C a))) = a
        have hC : e (C a) = Polynomial.C (C a) := by
          simpa [MvPolynomial.algebraMap_eq] using e.commutes a
        rw [hC, Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_C]
      · intro i
        fin_cases i
        · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
            MvPolynomial.eval_X]
          change Polynomial.eval (x : ℚ)
              (Polynomial.map (MvPolynomial.eval fun _ : Fin 1 => (y : ℚ)) (e (X 0))) = (x : ℚ)
          rw [show e (X 0) = Polynomial.X from MvPolynomial.finSuccEquiv_X_zero,
            Polynomial.map_X, Polynomial.eval_X]
        · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.coe_mapRingHom,
            MvPolynomial.eval_X]
          change Polynomial.eval (x : ℚ)
              (Polynomial.map (MvPolynomial.eval fun _ : Fin 1 => (y : ℚ))
                (MvPolynomial.finSuccEquiv ℚ 1 (X (Fin.succ (0 : Fin 1))))) = (y : ℚ)
          rw [MvPolynomial.finSuccEquiv_X_succ (R := ℚ) (n := 1) (j := (0 : Fin 1)),
            Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X]
    have h1 := RingHom.congr_fun hhom P
    change Polynomial.eval (x : ℚ) (Polynomial.map (MvPolynomial.eval fun _ : Fin 1 => (y : ℚ)) (e P)) =
      MvPolynomial.eval ![(x : ℚ), (y : ℚ)] P at h1
    rw [h1]
    exact h x y
  have := congrArg (fun p => p.coeff k) hpoly
  simpa [Qk] using this

private lemma exists_invertible_eval {α : Type*} :
    ∀ (k : ℕ) (v : Fin k → α → ℚ), LinearIndependent ℚ v →
      ∃ p : Fin k → α, Function.Injective (Matrix.of fun r c : Fin k => v c (p r)).mulVec := by
  intro k
  induction k with
  | zero =>
    intro v _
    refine ⟨Fin.elim0, fun a b _ => funext fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro v hv
    have hv' : LinearIndependent ℚ (v ∘ Fin.castSucc) :=
      hv.comp Fin.castSucc (Fin.castSucc_injective k)
    obtain ⟨p, hp⟩ := ih (v ∘ Fin.castSucc) hv'
    let A : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun r c => v c.castSucc (p r)
    have hA_surj : Function.Surjective A.mulVec := by
      have hp' : Function.Injective A.mulVecLin := hp
      exact LinearMap.injective_iff_surjective.mp hp'
    obtain ⟨c, hc⟩ := hA_surj (fun r => v (Fin.last k) (p r))
    have hne_fun : v (Fin.last k) ≠ ∑ j : Fin k, c j • v j.castSucc := by
      intro heq
      have hlin := Fintype.linearIndependent_iff.mp hv
        (Fin.snoc (fun j => -c j) 1)
        (by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul, Finset.sum_neg_distrib]
          rw [heq, neg_add_cancel])
        (Fin.last k)
      simp at hlin
    have hex : ∃ a : α, v (Fin.last k) a ≠ ∑ j : Fin k, c j * v j.castSucc a := by
      by_contra hall
      push Not at hall
      apply hne_fun
      funext a
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hall a
    obtain ⟨a₀, ha₀⟩ := hex
    refine ⟨Fin.snoc (α := fun _ => α) p a₀, ?_⟩
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
      Matrix.of fun r c => v c (Fin.snoc (α := fun _ => α) p a₀ r)
    have hker : ∀ w : Fin (k + 1) → ℚ, M.mulVec w = 0 → w = 0 := by
      intro w hw
      have hfirst : A.mulVec (fun j => w j.castSucc + c j * w (Fin.last k)) = 0 := by
        funext r
        have hr := congrFun hw r.castSucc
        simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
          Fin.snoc_castSucc, Pi.zero_apply] at hr
        have hcr := congrFun hc r
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply] at hcr ⊢
        rw [← hcr] at hr
        calc ∑ j : Fin k, v j.castSucc (p r) * (w j.castSucc + c j * w (Fin.last k))
            = (∑ j : Fin k, v j.castSucc (p r) * w j.castSucc) +
                (∑ j : Fin k, v j.castSucc (p r) * c j) * w (Fin.last k) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := hr
      have hwj : ∀ j : Fin k, w j.castSucc = -c j * w (Fin.last k) := by
        have h0 : (fun j : Fin k => w j.castSucc + c j * w (Fin.last k)) = 0 :=
          hp (by simpa [Matrix.mulVec_zero] using hfirst)
        intro j
        have := congrFun h0 j
        simp only [Pi.zero_apply] at this
        linarith
      have hlast := congrFun hw (Fin.last k)
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_castSucc,
        Fin.snoc_last, Pi.zero_apply] at hlast
      have hfac : (v (Fin.last k) a₀ - ∑ j : Fin k, c j * v j.castSucc a₀) * w (Fin.last k) = 0 := by
        calc (v (Fin.last k) a₀ - ∑ j : Fin k, c j * v j.castSucc a₀) * w (Fin.last k)
            = (∑ j : Fin k, v j.castSucc a₀ * (-c j * w (Fin.last k))) +
                v (Fin.last k) a₀ * w (Fin.last k) := by
              rw [sub_mul, Finset.sum_mul]
              have : -(∑ j : Fin k, c j * v j.castSucc a₀ * w (Fin.last k)) =
                  ∑ j : Fin k, v j.castSucc a₀ * (-c j * w (Fin.last k)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              linarith
          _ = (∑ j : Fin k, v j.castSucc a₀ * w j.castSucc) +
                v (Fin.last k) a₀ * w (Fin.last k) := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => by rw [hwj j]
          _ = 0 := hlast
      have hwlast : w (Fin.last k) = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha₀)
      funext i
      refine Fin.lastCases hwlast (fun j => ?_) i
      simp [hwj j, hwlast]
    intro w₁ w₂ h
    have hdiff : M.mulVec (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker (w₁ - w₂) hdiff)

private theorem w_main : ∀ (s : ℕ) (a : Fin s → ℝ) (Q : Fin s → MvPolynomial (Fin 2) ℚ),
    (∀ i, a i ≠ 0) → LinearIndependent ℚ Q →
    (∀ x y : ℕ, ∃ r : ℚ, ∑ i, a i * aeval ![(x : ℝ), (y : ℝ)] (Q i) = r) →
    ∀ i, ∃ r : ℚ, a i = r := by
  intro s a Q _ hQ hval
  let evLin : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] (ℕ × ℕ → ℚ) :=
    { toFun := fun P p => MvPolynomial.eval ![(p.1 : ℚ), (p.2 : ℚ)] P
      map_add' := fun P₁ P₂ => by funext p; simp
      map_smul' := fun c P => by funext p; simp }
  have hev_inj : Function.Injective evLin := by
    intro P₁ P₂ h
    have hdiff : P₁ - P₂ = 0 := by
      apply mvpoly_eq_zero_of_eval_nat
      intro x y
      have := congrFun h (x, y)
      simp only [evLin, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_sub, this, sub_self]
    exact sub_eq_zero.mp hdiff
  have hv_li : LinearIndependent ℚ (fun i => evLin (Q i)) :=
    hQ.map' evLin (LinearMap.ker_eq_bot.mpr hev_inj)
  obtain ⟨p, hp_inj⟩ := exists_invertible_eval s (fun i => evLin (Q i)) hv_li
  let M : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun r c => evLin (Q c) (p r)
  have hM_bij : Function.Bijective M.mulVecLin :=
    ⟨hp_inj, LinearMap.injective_iff_surjective.mp hp_inj⟩
  let eM := LinearEquiv.ofBijective M.mulVecLin hM_bij
  let N : Matrix (Fin s) (Fin s) ℚ := LinearMap.toMatrix' (eM.symm : (Fin s → ℚ) →ₗ[ℚ] (Fin s → ℚ))
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    funext j
    simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
    change (N.mulVecLin (M.mulVecLin v)) j = v j
    have hN : N.mulVecLin = (eM.symm : (Fin s → ℚ) →ₗ[ℚ] (Fin s → ℚ)) := by
      rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    rw [hN]
    exact congrFun (eM.symm_apply_apply v) j
  choose b hb using fun r : Fin s => hval (p r).1 (p r).2
  have hMa : (M.map (Rat.cast : ℚ → ℝ)).mulVec a = fun r => (b r : ℝ) := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, M, Matrix.of_apply, evLin,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hb r]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_comm]
    congr 1
    have haev : aeval ![((p r).1 : ℝ), ((p r).2 : ℝ)] (Q c) =
        ((MvPolynomial.eval ![((p r).1 : ℚ), ((p r).2 : ℚ)] (Q c) : ℚ) : ℝ) := by
      have harg : (![((p r).1 : ℝ), ((p r).2 : ℝ)] : Fin 2 → ℝ) =
          algebraMap ℚ ℝ ∘ ![((p r).1 : ℚ), ((p r).2 : ℚ)] := by
        funext i; fin_cases i <;> simp
      rw [harg, MvPolynomial.aeval_def]
      have hhom := MvPolynomial.eval₂_comp_left (algebraMap ℚ ℝ) (RingHom.id ℚ)
        (![((p r).1 : ℚ), ((p r).2 : ℚ)] : Fin 2 → ℚ) (Q c)
      rw [RingHom.comp_id] at hhom
      exact hhom.symm
    exact haev.symm
  have ha_eq : a = fun i => ((N.mulVec b) i : ℝ) := by
    have hNM_real : N.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) = 1 := by
      ext i j
      have hij := congrArg (fun X => (X i j : ℝ)) hNM
      simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite] using hij
    calc a = (1 : Matrix (Fin s) (Fin s) ℝ).mulVec a := (Matrix.one_mulVec a).symm
      _ = (N.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ)).mulVec a := by rw [hNM_real]
      _ = (N.map (Rat.cast : ℚ → ℝ)).mulVec ((M.map (Rat.cast : ℚ → ℝ)).mulVec a) := by
          rw [Matrix.mulVec_mulVec]
      _ = (N.map (Rat.cast : ℚ → ℝ)).mulVec (fun r => (b r : ℝ)) := by rw [hMa]
      _ = fun i => ((N.mulVec b) i : ℝ) := by
          funext i
          simp [Matrix.mulVec, dotProduct]
  intro i
  exact ⟨N.mulVec b i, congrFun ha_eq i⟩

end OMA.S_arxiv_2104_07339

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main := OMA.S_arxiv_2104_07339.w_main
