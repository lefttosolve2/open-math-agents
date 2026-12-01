import OMAStatements.S_mo_57324
import Mathlib

namespace OMA.MO57324Proof

open OMA.S_mo_57324

private lemma hasValue_unique {F : Type*} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {x : I → AlgebraicClosure F} {z₁ z₂ : AlgebraicClosure F}
    (h₁ : hasValue n d x z₁) (h₂ : hasValue n d x z₂) : z₁ = z₂ := by
  obtain ⟨p₁, q₁, hnq₁, hq₁, hp₁⟩ := h₁
  obtain ⟨p₂, q₂, hnq₂, hq₂, hp₂⟩ := h₂
  have hmul : p₁ * q₂ * d = p₂ * q₁ * d := by
    calc p₁ * q₂ * d = (p₁ * d) * q₂ := by ring
    _ = (n * q₁) * q₂ := by rw [hnq₁]
    _ = (n * q₂) * q₁ := by ring
    _ = (p₂ * d) * q₁ := by rw [hnq₂]
    _ = p₂ * q₁ * d := by ring
  have hpq : p₁ * q₂ = p₂ * q₁ := mul_right_cancel₀ hd hmul
  let ev := MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x
  have hev : ev p₁ * ev q₂ = ev p₂ * ev q₁ := by
    have := congrArg ev hpq
    simpa [map_mul] using this
  have hq12 : ev q₁ * ev q₂ ≠ 0 := mul_ne_zero hq₁ hq₂
  have hz : z₁ * (ev q₁ * ev q₂) = z₂ * (ev q₁ * ev q₂) := by
    calc z₁ * (ev q₁ * ev q₂) = (z₁ * ev q₁) * ev q₂ := by ring
    _ = ev p₁ * ev q₂ := by rw [← hp₁]
    _ = ev p₂ * ev q₁ := hev
    _ = (z₂ * ev q₂) * ev q₁ := by rw [hp₂]
    _ = z₂ * (ev q₁ * ev q₂) := by ring
  exact mul_right_cancel₀ hq12 hz

private lemma hasValue_comp_inv {F : Type*} [Field F] {n d : VarPoly F} (hd : d ≠ 0)
    {g : G} (hfix : fixesFraction n d g) {x : I → AlgebraicClosure F}
    {z : AlgebraicClosure F} (hval : hasValue n d x z) :
    hasValue n d (fun j => x (g⁻¹ j)) z := by
  obtain ⟨p, q, hnq, hq, hp⟩ := hval
  refine ⟨MvPolynomial.rename (fun i => g i) p, MvPolynomial.rename (fun i => g i) q, ?_, ?_, ?_⟩
  · have hr := congrArg (MvPolynomial.rename (fun i => g i)) hnq
    simp only [map_mul] at hr
    have hmul : (n * MvPolynomial.rename (fun i => g i) q) * MvPolynomial.rename (fun i => g i) d =
        (MvPolynomial.rename (fun i => g i) p * d) * MvPolynomial.rename (fun i => g i) d := by
      calc (n * MvPolynomial.rename (fun i => g i) q) * MvPolynomial.rename (fun i => g i) d
          = (n * MvPolynomial.rename (fun i => g i) d) * MvPolynomial.rename (fun i => g i) q := by ring
      _ = (MvPolynomial.rename (fun i => g i) n * d) * MvPolynomial.rename (fun i => g i) q := by rw [hfix]
      _ = (MvPolynomial.rename (fun i => g i) n * MvPolynomial.rename (fun i => g i) q) * d := by ring
      _ = (MvPolynomial.rename (fun i => g i) p * MvPolynomial.rename (fun i => g i) d) * d := by rw [hr]
      _ = (MvPolynomial.rename (fun i => g i) p * d) * MvPolynomial.rename (fun i => g i) d := by ring
    have hrd : MvPolynomial.rename (fun i => g i) d ≠ 0 := by
      intro h0
      apply hd
      have h0' : MvPolynomial.rename (fun i => g i) d = MvPolynomial.rename (fun i => g i) 0 := by
        rw [h0, map_zero]
      exact MvPolynomial.rename_injective (fun i => g i) g.injective h0'
    exact mul_right_cancel₀ hrd hmul
  · have hcomp : (fun j => x (g⁻¹ j)) ∘ (fun i => g i) = x := by
      funext i
      simp
    have hevq : MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g⁻¹ j))
        (MvPolynomial.rename (fun i => g i) q) =
        MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x q := by
      rw [MvPolynomial.eval₂Hom_rename, hcomp]
    rwa [hevq]
  · have hcomp : (fun j => x (g⁻¹ j)) ∘ (fun i => g i) = x := by
      funext i
      simp
    have hevp : MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g⁻¹ j))
        (MvPolynomial.rename (fun i => g i) p) =
        MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x p := by
      rw [MvPolynomial.eval₂Hom_rename, hcomp]
    have hevq : MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) (fun j => x (g⁻¹ j))
        (MvPolynomial.rename (fun i => g i) q) =
        MvPolynomial.eval₂Hom (algebraMap F (AlgebraicClosure F)) x q := by
      rw [MvPolynomial.eval₂Hom_rename, hcomp]
    rw [hevp, hevq]
    exact hp

end OMA.MO57324Proof

theorem OMA.solution : type_of% @OMA.S_mo_57324.main := by
  rintro ⟨F, hF, n, d, H, r, T, hd, hH_iff, _, hH_trans, _, _, hT⟩
  let ι := algebraMap F (AlgebraicClosure F)
  let P : Polynomial F := Polynomial.X ^ 5 * (Polynomial.X - 1)
  have hP_monic : P.Monic :=
    (Polynomial.monic_X_pow 5).mul (Polynomial.monic_X_sub_C 1)
  have hP_lead : P.leadingCoeff = 1 := hP_monic.leadingCoeff
  have hP_deg : P.natDegree = 6 := by
    have h1 : (Polynomial.X : Polynomial F) ^ 5 ≠ 0 := pow_ne_zero 5 Polynomial.X_ne_zero
    have h2 : (Polynomial.X - 1 : Polynomial F) ≠ 0 := (Polynomial.monic_X_sub_C 1).ne_zero
    rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_pow,
      show (1 : Polynomial F) = Polynomial.C 1 from Polynomial.C_1.symm,
      Polynomial.natDegree_X_sub_C]
  let a : OMA.S_mo_57324.I → AlgebraicClosure F := fun j => if j = 0 then 1 else 0
  have hP_roots : P.map ι = OMA.S_mo_57324.rootPoly (ι P.leadingCoeff) a := by
    rw [hP_lead, map_one, OMA.S_mo_57324.rootPoly, Fin.prod_univ_six]
    simp only [P, a, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, map_one, map_zero, ite_true, show (1 : Fin 6) ≠ 0 by decide,
      show (2 : Fin 6) ≠ 0 by decide, show (3 : Fin 6) ≠ 0 by decide,
      show (4 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 0 by decide, ite_false,
      sub_zero, one_mul]
    ring
  obtain ⟨hTP_deg, hTTP, hTP_map⟩ := hT P hP_deg
  obtain ⟨b, hb_val, hb_poly⟩ := hTP_map a hP_roots
  have hb_const : ∀ i : OMA.S_mo_57324.I, b i = b 0 := by
    intro i
    obtain ⟨h, hh⟩ := hH_trans ((r 0)⁻¹ 0) ((r i)⁻¹ 0)
    have hinv_mem : (h : OMA.S_mo_57324.G)⁻¹ ∈ H := H.inv_mem h.2
    have hfix : OMA.S_mo_57324.fixesFraction n d (h : OMA.S_mo_57324.G)⁻¹ :=
      (hH_iff _).mp hinv_mem
    have hval' := OMA.MO57324Proof.hasValue_comp_inv hd hfix (hb_val i)
    have hfun : (fun j : OMA.S_mo_57324.I => a (r i (((h : OMA.S_mo_57324.G)⁻¹)⁻¹ j))) =
        (fun j : OMA.S_mo_57324.I => a (r 0 j)) := by
      funext j
      simp only [inv_inv, a]
      have hiff : r i ((h : OMA.S_mo_57324.G) j) = 0 ↔ r 0 j = 0 := by
        constructor
        · intro h1
          have h2 : (h : OMA.S_mo_57324.G) j = (r i)⁻¹ 0 := by
            simpa using congrArg (fun x => (r i)⁻¹ x) h1
          have h3 : (h : OMA.S_mo_57324.G) j = (h : OMA.S_mo_57324.G) ((r 0)⁻¹ 0) :=
            h2.trans hh.symm
          have h4 : j = (r 0)⁻¹ 0 := (h : OMA.S_mo_57324.G).injective h3
          rw [h4]
          exact Equiv.apply_symm_apply (r 0) 0
        · intro h1
          have h2 : j = (r 0)⁻¹ 0 := by
            simpa using congrArg (fun x => (r 0)⁻¹ x) h1
          rw [h2, hh]
          exact Equiv.apply_symm_apply (r i) 0
      by_cases h0 : r 0 j = 0
      · rw [if_pos (hiff.mpr h0), if_pos h0]
      · rw [if_neg (fun h' => h0 (hiff.mp h')), if_neg h0]
    rw [hfun] at hval'
    exact OMA.MO57324Proof.hasValue_unique hd hval' (hb_val 0)
  obtain ⟨_, _, hTTP_map⟩ := hT (T P) hTP_deg
  obtain ⟨c, hc_val, hc_poly⟩ := hTTP_map b hb_poly
  rw [hTTP] at hc_poly
  have hc_const : ∀ i : OMA.S_mo_57324.I, c i = c 0 := by
    intro i
    have hfun : (fun j : OMA.S_mo_57324.I => b (r i j)) =
        (fun j : OMA.S_mo_57324.I => b (r 0 j)) := by
      funext j
      rw [hb_const (r i j), hb_const (r 0 j)]
    have hval' := hc_val i
    rw [hfun] at hval'
    exact OMA.MO57324Proof.hasValue_unique hd hval' (hc_val 0)
  have hP_eq : (Polynomial.X : Polynomial (AlgebraicClosure F)) ^ 5 * (Polynomial.X - 1) =
      (Polynomial.X - Polynomial.C (c 0)) ^ 6 := by
    rw [hP_lead, map_one, OMA.S_mo_57324.rootPoly, Fin.prod_univ_six] at hc_poly
    simp only [P, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, map_one, one_mul, hc_const] at hc_poly
    rw [hc_poly]
    ring
  have h0 : (0 : AlgebraicClosure F) = (0 - c 0) ^ 6 := by
    have := congrArg (Polynomial.eval (0 : AlgebraicClosure F)) hP_eq
    simpa using this
  have hc0 : c 0 = 0 := by
    have hneg : 0 - c 0 = 0 := eq_zero_of_pow_eq_zero h0.symm
    simpa using hneg
  have h1 : (0 : AlgebraicClosure F) = (1 - c 0) ^ 6 := by
    have := congrArg (Polynomial.eval (1 : AlgebraicClosure F)) hP_eq
    simpa using this
  rw [hc0, sub_zero, one_pow] at h1
  exact zero_ne_one h1
