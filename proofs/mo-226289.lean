import OMAStatements.S_mo_226289

open OMA.S_mo_226289
open scoped Polynomial

open Polynomial in
private theorem coeff_of_complement {n : ℕ} (x : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (complementCoeffs x j).eval (x (σ 0)) =
      (Finset.univ.val.map (fun i : Fin n => x (σ i.succ))).esymm (j.val + 1) := by
  let r (i : Fin n) := x (σ i.succ)
  let a := x (σ 0)
  let e := Polynomial.evalRingHom a
  let F : ℂ[X][X] := ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i)))
  let D : ℂ[X][X] := Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X])
  let Q : ℂ[X] := ∏ i : Fin n, (Polynomial.X + Polynomial.C (r i))
  have hm : D.Monic := monic_X_add_C _
  have hmap : F.map e = (Polynomial.X + Polynomial.C a) * Q := by
    simp only [F, Polynomial.map_prod, Polynomial.map_add, map_X, map_C, e]
    change (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C ((Polynomial.C (x i)).eval a))) = _
    simp only [eval_C]
    have hperm := Equiv.prod_comp σ (fun i => Polynomial.X + Polynomial.C (x i))
    rw [← hperm, Fin.prod_univ_succ]
  have he : (F /ₘ D).map e = Q := by
    rw [map_divByMonic e hm, hmap]
    have hD : D.map e = Polynomial.X + Polynomial.C a := by simp [D, e]
    rw [hD, mul_divByMonic_cancel_left _ (monic_X_add_C _)]
  change e ((F /ₘ D).coeff (n - (j.val + 1))) = _
  rw [← coeff_map, he]
  simp only [Q, Finset.prod]
  rw [Multiset.prod_X_add_C_coeff' _ r]
  · simp only [Finset.card_val, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  · simp

set_option maxHeartbeats 800000 in
open Polynomial MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  classical
  intro n p hp
  let E := esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)
  let q := E.symm ⟨p, hp⟩
  have hq : MvPolynomial.aeval (fun j : Fin n => esymm (Fin n) ℂ[X] (j.val + 1)) q = p := by
    simpa only [E, esymmAlgEquiv_apply, esymmAlgHom_apply] using
      congrArg Subtype.val (E.apply_symm_apply ⟨p, hp⟩)
  refine ⟨q, fun x => ?_⟩
  let g := MvPolynomial.eval (complementCoeffs x) q
  have hx (σ : Equiv.Perm (Fin (n + 1))) :
      g.eval (x (σ 0)) =
        Polynomial.eval (x (σ 0))
            (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) := by
    let a := x (σ 0)
    let E : MvPolynomial (Fin n) ℂ[X] →+* ℂ := (Polynomial.evalRingHom a).comp
      ((MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ)))).toRingHom)
    have hE (j : Fin n) : E (esymm (Fin n) ℂ[X] (j.val + 1)) =
        (complementCoeffs x j).eval a := by
      change Polynomial.eval a (MvPolynomial.aeval
        (fun i : Fin n => Polynomial.C (x (σ i.succ))) (esymm (Fin n) ℂ[X] (j.val + 1))) = _
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm (σ := Fin n) (R := ℂ[X]) (S := ℂ[X]), coeff_of_complement]
      simp only [Finset.esymm_map_val, Polynomial.eval_finsetSum, Polynomial.eval_prod,
        Polynomial.eval_C]
    have hcomp :
        E.comp ((MvPolynomial.aeval (fun j : Fin n =>
          esymm (Fin n) ℂ[X] (j.val + 1))).toRingHom) =
          (Polynomial.evalRingHom a).comp (MvPolynomial.eval (complementCoeffs x)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [E]
      · intro j
        change E (MvPolynomial.aeval _ (MvPolynomial.X j)) =
          Polynomial.eval a (MvPolynomial.eval (complementCoeffs x) (MvPolynomial.X j))
        simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          MvPolynomial.aeval_X, MvPolynomial.eval_X] using hE j
    have hval := DFunLike.congr_fun hcomp q
    change E (MvPolynomial.aeval _ q) = (Polynomial.evalRingHom a) g at hval
    rw [hq] at hval
    exact hval.symm
  have hv : (∀ σ : Equiv.Perm (Fin (n + 1)),
       Polynomial.eval (x (σ 0))
         (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) = 0) ↔
      ∀ z ∈ Finset.univ.image x, g.eval z = 0 := by
    constructor
    · intro h z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simpa only [Equiv.swap_apply_left] using
        (hx (Equiv.swap 0 i)).trans (h (Equiv.swap 0 i))
    · intro h σ
      exact (hx σ).symm.trans (h _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
  rw [hv]
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro z _ w _ hzw
      exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hzw).isUnit
    · intro z hz
      exact dvd_iff_isRoot.mpr (h z hz)
  · intro h z hz
    have hd : Polynomial.X - Polynomial.C z ∣ g := (Finset.dvd_prod_of_mem
      (fun w => Polynomial.X - Polynomial.C w) hz).trans h
    exact dvd_iff_isRoot.mp hd
