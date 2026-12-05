import OMAStatements.S_mo_226289

/-!
# Proof for MathOverflow 226289

By the Fundamental Theorem of Symmetric Polynomials (`MvPolynomial.esymmAlgEquiv`), any
symmetric polynomial `p` in `n` variables over `ℂ[X]` can be written as `q(e_1, ..., e_n)`.
For any `x : Fin (n + 1) → ℂ` and any permutation `σ : Equiv.Perm (Fin (n + 1))`, evaluating
the outer polynomial indeterminate at `x (σ 0)` commutes with monic division by `T + X` in
`OMA.S_mo_226289.complementCoeffs`, reducing `complementCoeffs x j` to the elementary
symmetric polynomial `e_{j+1}` evaluated at `(x (σ 1), ..., x (σ n))`. Consequently, the
permutation system holds if and only if `MvPolynomial.eval (complementCoeffs x) q` vanishes
at every distinct value `z ∈ Finset.univ.image x`, which by coprimality of `(X - C z)` is
equivalent to divisibility by `∏ z ∈ Finset.univ.image x, (X - C z)`.
-/

open Polynomial MvPolynomial
open scoped Polynomial

namespace OMA.P_mo_226289

/-- Evaluating `complementCoeffs x j` at `x (σ 0)` yields the `(j + 1)`-th elementary
symmetric polynomial of `(x ∘ σ ∘ Fin.succ)`. -/
private lemma eval_complementCoeffs {n : ℕ} (x : Fin (n + 1) → ℂ)
    (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    Polynomial.eval (x (σ 0)) (OMA.S_mo_226289.complementCoeffs x j) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.val + 1), ∏ i ∈ t, x (σ i.succ) := by
  let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom (x (σ 0))
  unfold OMA.S_mo_226289.complementCoeffs
  change ev ((_ /ₘ (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X]))).coeff (n - (j.val + 1))) = _
  rw [← Polynomial.coeff_map]
  have hmon : (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X])).Monic :=
    Polynomial.monic_X_add_C _
  rw [Polynomial.map_divByMonic ev hmon]
  have hmapF : Polynomial.map ev (∏ i : Fin (n + 1),
      (Polynomial.X + Polynomial.C (Polynomial.C (x i)))) =
      (Polynomial.X + Polynomial.C (x (σ 0))) *
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (x (σ i.succ))) := by
    rw [Polynomial.map_prod]
    have hprod : (∏ i : Fin (n + 1),
        Polynomial.map ev (Polynomial.X + Polynomial.C (Polynomial.C (x i)))) =
        ∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (x i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [ev]
    rw [hprod]
    rw [← Equiv.prod_comp σ (fun i => Polynomial.X + Polynomial.C (x i))]
    exact Fin.prod_univ_succ fun i => Polynomial.X + Polynomial.C (x (σ i))
  have hmapD : Polynomial.map ev (Polynomial.X + Polynomial.C (Polynomial.X : ℂ[X])) =
      Polynomial.X + Polynomial.C (x (σ 0)) := by
    simp [ev]
  rw [hmapF, hmapD, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C _)]
  have hjle : n - (j.val + 1) ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_le n (j.val + 1)
  rw [Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) (fun i => x (σ i.succ)) hjle]
  have hsub : (Finset.univ : Finset (Fin n)).card - (n - (j.val + 1)) = j.val + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  rw [hsub]

/-- Evaluating `MvPolynomial.eval (complementCoeffs x) q` at `x (σ 0)` matches evaluating
`MvPolynomial.aeval (fun i => C (x (σ i.succ))) p` at `x (σ 0)` when `q` represents `p`
via `MvPolynomial.esymmAlgEquiv`. -/
private lemma eval_q_eq_eval_p {n : ℕ} (p q : MvPolynomial (Fin n) ℂ[X])
    (hpq : MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q = p)
    (x : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) :
    Polynomial.eval (x (σ 0)) (MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q) =
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) := by
  let ev : ℂ[X] →+* ℂ := Polynomial.evalRingHom (x (σ 0))
  let φ : MvPolynomial (Fin n) ℂ[X] →ₐ[ℂ[X]] ℂ[X] :=
    MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ)))
  have hL : ev (MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q) =
      MvPolynomial.eval₂ ev (fun j => ev (OMA.S_mo_226289.complementCoeffs x j)) q := by
    rw [MvPolynomial.eval_eq]
    exact MvPolynomial.hom_eval₂ q (RingHom.id ℂ[X]) ev (OMA.S_mo_226289.complementCoeffs x)
  have hp_eval : φ p = MvPolynomial.eval
      (fun j : Fin n => φ (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) q := by
    rw [← hpq, ← AlgHom.comp_apply]
    have hcomp : φ.comp (MvPolynomial.aeval
        (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) =
        MvPolynomial.aeval (fun j : Fin n => φ (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) := by
      ext j
      simp
    rw [hcomp, MvPolynomial.aeval_def, MvPolynomial.eval_eq]
    rfl
  have hR : ev (φ p) = MvPolynomial.eval₂ ev
      (fun j : Fin n => ev (φ (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)))) q := by
    rw [hp_eval, MvPolynomial.eval_eq]
    exact MvPolynomial.hom_eval₂ q (RingHom.id ℂ[X]) ev _
  have hgen : ∀ j : Fin n, ev (OMA.S_mo_226289.complementCoeffs x j) =
      ev (φ (MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1))) := by
    intro j
    change Polynomial.eval (x (σ 0)) (OMA.S_mo_226289.complementCoeffs x j) = _
    rw [eval_complementCoeffs x σ j]
    simp only [φ, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X, ev, coe_evalRingHom,
      Polynomial.eval_C]
  change ev (MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q) = ev (φ p)
  rw [hL, hR]
  simp_rw [hgen]

/-- Divisibility of a polynomial `g : ℂ[X]` by `∏ z ∈ s, (X - C z)` holds if and only if
`g` vanishes on every element of `s`. -/
private lemma prod_X_sub_C_dvd_iff {s : Finset ℂ} {g : ℂ[X]} :
    (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) ∣ g ↔ ∀ z ∈ s, g.eval z = 0 := by
  constructor
  · intro hdvd z hz
    have hlin : (Polynomial.X - Polynomial.C z) ∣ g :=
      dvd_trans (Finset.dvd_prod_of_mem (fun w : ℂ => Polynomial.X - Polynomial.C w) hz) hdvd
    exact (Polynomial.dvd_iff_isRoot.mp hlin).eq_zero
  · intro hroot
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (Polynomial.X - Polynomial.C a) ∣ g :=
        Polynomial.dvd_iff_isRoot.mpr (hroot a (Finset.mem_insert_self a s))
      have hs_dvd : (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) ∣ g :=
        ih fun z hz => hroot z (Finset.mem_insert_of_mem hz)
      have hcop : IsCoprime (Polynomial.X - Polynomial.C a)
          (∏ z ∈ s, (Polynomial.X - Polynomial.C z)) := by
        refine IsCoprime.prod_right fun b hb => ?_
        have hab : a ≠ b := fun h => ha (h ▸ hb)
        have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
        refine ⟨-Polynomial.C (a - b)⁻¹, Polynomial.C (a - b)⁻¹, ?_⟩
        calc
          -Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C a) +
              Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)
              = Polynomial.C ((a - b)⁻¹ * (a - b)) := by
                simp only [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      exact hcop.mul_dvd ha_dvd hs_dvd

end OMA.P_mo_226289

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  let q : MvPolynomial (Fin n) ℂ[X] :=
    (MvPolynomial.esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)).symm ⟨p, hp⟩
  have hpq : MvPolynomial.aeval
      (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) q = p := by
    have h := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin n) ℂ[X] (Fintype.card_fin n)).apply_symm_apply ⟨p, hp⟩)
    change ((MvPolynomial.symmetricSubalgebra (Fin n) ℂ[X]).val
      (MvPolynomial.aeval (fun j : Fin n =>
        (⟨MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1),
          MvPolynomial.esymm_isSymmetric (Fin n) ℂ[X] _⟩ :
          MvPolynomial.symmetricSubalgebra (Fin n) ℂ[X])) q)) = p at h
    have hval : (MvPolynomial.symmetricSubalgebra (Fin n) ℂ[X]).val.comp
        (MvPolynomial.aeval (fun j : Fin n =>
          (⟨MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1),
            MvPolynomial.esymm_isSymmetric (Fin n) ℂ[X] _⟩ :
            MvPolynomial.symmetricSubalgebra (Fin n) ℂ[X]))) =
        MvPolynomial.aeval (fun j : Fin n => MvPolynomial.esymm (Fin n) ℂ[X] (j.val + 1)) := by
      ext j
      simp
    rwa [← AlgHom.comp_apply, hval] at h
  refine ⟨q, fun x => ?_⟩
  rw [OMA.P_mo_226289.prod_X_sub_C_dvd_iff]
  constructor
  · intro hperm z hz
    rcases Finset.mem_image.mp hz with ⟨k, -, rfl⟩
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
    have h0 : σ 0 = k := Equiv.swap_apply_left 0 k
    rw [← h0, OMA.P_mo_226289.eval_q_eq_eval_p p q hpq x σ]
    exact hperm σ
  · intro hroots σ
    rw [← OMA.P_mo_226289.eval_q_eq_eval_p p q hpq x σ]
    exact hroots (x (σ 0)) (Finset.mem_image_of_mem _ (Finset.mem_univ (σ 0)))
