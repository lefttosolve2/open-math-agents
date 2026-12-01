import OMAStatements.S_mo_485597

/-!
Constructs a primitive idempotent `e` in `ℂ[C₄]` whose real average
`(1/2) • (e + bar e)` fails to be idempotent, while `e + bar e` is the image
of a primitive idempotent `E` in `ℝ[C₄]`.
-/

namespace OMA485597

open OMA.S_mo_485597

private def g0 : G := Multiplicative.ofAdd (0 : ZMod 4)
private def g1 : G := Multiplicative.ofAdd (1 : ZMod 4)
private def g2 : G := Multiplicative.ofAdd (2 : ZMod 4)
private def g3 : G := Multiplicative.ofAdd (3 : ZMod 4)

private lemma ext_G {R : Type*} [CommRing R] {x y : MonoidAlgebra R G}
    (h0 : x.coeff g0 = y.coeff g0) (h1 : x.coeff g1 = y.coeff g1)
    (h2 : x.coeff g2 = y.coeff g2) (h3 : x.coeff g3 = y.coeff g3) : x = y := by
  apply MonoidAlgebra.ext
  ext g
  have hg : g = g0 ∨ g = g1 ∨ g = g2 ∨ g = g3 := by
    obtain ⟨t, ht⟩ : ∃ t : ZMod 4, g = Multiplicative.ofAdd t := ⟨Multiplicative.toAdd g, rfl⟩
    rw [ht]
    fin_cases t
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases hg with rfl | rfl | rfl | rfl <;> assumption

private lemma coeff_single_self {R : Type*} [CommRing R] (g : G) (r : R) :
    (MonoidAlgebra.single g r).coeff g = r := by
  simp [MonoidAlgebra.coeff_single]

private lemma coeff_single_ne {R : Type*} [CommRing R] {g g' : G} (h : g ≠ g') (r : R) :
    (MonoidAlgebra.single g r).coeff g' = 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg h]

private lemma g_ne_01 : g0 ≠ g1 := by decide
private lemma g_ne_02 : g0 ≠ g2 := by decide
private lemma g_ne_03 : g0 ≠ g3 := by decide
private lemma g_ne_10 : g1 ≠ g0 := by decide
private lemma g_ne_12 : g1 ≠ g2 := by decide
private lemma g_ne_13 : g1 ≠ g3 := by decide
private lemma g_ne_20 : g2 ≠ g0 := by decide
private lemma g_ne_21 : g2 ≠ g1 := by decide
private lemma g_ne_23 : g2 ≠ g3 := by decide
private lemma g_ne_30 : g3 ≠ g0 := by decide
private lemma g_ne_31 : g3 ≠ g1 := by decide
private lemma g_ne_32 : g3 ≠ g2 := by decide

private lemma decomp_G {R : Type*} [CommRing R] (x : MonoidAlgebra R G) :
    x = MonoidAlgebra.single g0 (x.coeff g0) + MonoidAlgebra.single g1 (x.coeff g1) +
        MonoidAlgebra.single g2 (x.coeff g2) + MonoidAlgebra.single g3 (x.coeff g3) := by
  apply ext_G <;>
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
      coeff_single_ne g_ne_01, coeff_single_ne g_ne_02, coeff_single_ne g_ne_03,
      coeff_single_ne g_ne_10, coeff_single_ne g_ne_12, coeff_single_ne g_ne_13,
      coeff_single_ne g_ne_20, coeff_single_ne g_ne_21, coeff_single_ne g_ne_23,
      coeff_single_ne g_ne_30, coeff_single_ne g_ne_31, coeff_single_ne g_ne_32,
      add_zero, zero_add]

private lemma g_mul_00 : g0 * g0 = g0 := by decide
private lemma g_mul_01 : g0 * g1 = g1 := by decide
private lemma g_mul_02 : g0 * g2 = g2 := by decide
private lemma g_mul_03 : g0 * g3 = g3 := by decide
private lemma g_mul_10 : g1 * g0 = g1 := by decide
private lemma g_mul_11 : g1 * g1 = g2 := by decide
private lemma g_mul_12 : g1 * g2 = g3 := by decide
private lemma g_mul_13 : g1 * g3 = g0 := by decide
private lemma g_mul_20 : g2 * g0 = g2 := by decide
private lemma g_mul_21 : g2 * g1 = g3 := by decide
private lemma g_mul_22 : g2 * g2 = g0 := by decide
private lemma g_mul_23 : g2 * g3 = g1 := by decide
private lemma g_mul_30 : g3 * g0 = g3 := by decide
private lemma g_mul_31 : g3 * g1 = g0 := by decide
private lemma g_mul_32 : g3 * g2 = g1 := by decide
private lemma g_mul_33 : g3 * g3 = g2 := by decide

private lemma mul_decomp_G {R : Type*} [CommRing R] (x y : MonoidAlgebra R G) :
    x * y =
      MonoidAlgebra.single g0 (x.coeff g0 * y.coeff g0 + x.coeff g1 * y.coeff g3 +
          x.coeff g2 * y.coeff g2 + x.coeff g3 * y.coeff g1) +
        MonoidAlgebra.single g1 (x.coeff g0 * y.coeff g1 + x.coeff g1 * y.coeff g0 +
          x.coeff g2 * y.coeff g3 + x.coeff g3 * y.coeff g2) +
        MonoidAlgebra.single g2 (x.coeff g0 * y.coeff g2 + x.coeff g1 * y.coeff g1 +
          x.coeff g2 * y.coeff g0 + x.coeff g3 * y.coeff g3) +
        MonoidAlgebra.single g3 (x.coeff g0 * y.coeff g3 + x.coeff g1 * y.coeff g2 +
          x.coeff g2 * y.coeff g1 + x.coeff g3 * y.coeff g0) := by
  conv_lhs => rw [decomp_G x, decomp_G y]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single,
    g_mul_00, g_mul_01, g_mul_02, g_mul_03,
    g_mul_10, g_mul_11, g_mul_12, g_mul_13,
    g_mul_20, g_mul_21, g_mul_22, g_mul_23,
    g_mul_30, g_mul_31, g_mul_32, g_mul_33]
  apply ext_G <;>
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
      coeff_single_ne g_ne_01, coeff_single_ne g_ne_02, coeff_single_ne g_ne_03,
      coeff_single_ne g_ne_10, coeff_single_ne g_ne_12, coeff_single_ne g_ne_13,
      coeff_single_ne g_ne_20, coeff_single_ne g_ne_21, coeff_single_ne g_ne_23,
      coeff_single_ne g_ne_30, coeff_single_ne g_ne_31, coeff_single_ne g_ne_32,
      add_zero, zero_add] <;> ring

private lemma coeff_mul_g0 {R : Type*} [CommRing R] (x y : MonoidAlgebra R G) :
    (x * y).coeff g0 = x.coeff g0 * y.coeff g0 + x.coeff g1 * y.coeff g3 +
      x.coeff g2 * y.coeff g2 + x.coeff g3 * y.coeff g1 := by
  rw [mul_decomp_G x y]
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_10, coeff_single_ne g_ne_20, coeff_single_ne g_ne_30, add_zero]

private lemma coeff_mul_g1 {R : Type*} [CommRing R] (x y : MonoidAlgebra R G) :
    (x * y).coeff g1 = x.coeff g0 * y.coeff g1 + x.coeff g1 * y.coeff g0 +
      x.coeff g2 * y.coeff g3 + x.coeff g3 * y.coeff g2 := by
  rw [mul_decomp_G x y]
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_01, coeff_single_ne g_ne_21, coeff_single_ne g_ne_31,
    add_zero, zero_add]

private lemma coeff_mul_g2 {R : Type*} [CommRing R] (x y : MonoidAlgebra R G) :
    (x * y).coeff g2 = x.coeff g0 * y.coeff g2 + x.coeff g1 * y.coeff g1 +
      x.coeff g2 * y.coeff g0 + x.coeff g3 * y.coeff g3 := by
  rw [mul_decomp_G x y]
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_02, coeff_single_ne g_ne_12, coeff_single_ne g_ne_32,
    add_zero, zero_add]

private lemma coeff_mul_g3 {R : Type*} [CommRing R] (x y : MonoidAlgebra R G) :
    (x * y).coeff g3 = x.coeff g0 * y.coeff g3 + x.coeff g1 * y.coeff g2 +
      x.coeff g2 * y.coeff g1 + x.coeff g3 * y.coeff g0 := by
  rw [mul_decomp_G x y]
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_03, coeff_single_ne g_ne_13, coeff_single_ne g_ne_23,
    zero_add]

private noncomputable def eC : MonoidAlgebra ℂ G :=
  MonoidAlgebra.single g0 (1 / 4) + MonoidAlgebra.single g1 (-Complex.I / 4) +
    MonoidAlgebra.single g2 (-1 / 4) + MonoidAlgebra.single g3 (Complex.I / 4)

private noncomputable def ER : MonoidAlgebra ℝ G :=
  MonoidAlgebra.single g0 (1 / 2) + MonoidAlgebra.single g2 (-1 / 2)

private lemma eC_g0 : eC.coeff g0 = 1 / 4 := by
  simp only [eC, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_10, coeff_single_ne g_ne_20, coeff_single_ne g_ne_30, add_zero]

private lemma eC_g1 : eC.coeff g1 = -Complex.I / 4 := by
  simp only [eC, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_01, coeff_single_ne g_ne_21, coeff_single_ne g_ne_31,
    add_zero, zero_add]

private lemma eC_g2 : eC.coeff g2 = -1 / 4 := by
  simp only [eC, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_02, coeff_single_ne g_ne_12, coeff_single_ne g_ne_32,
    add_zero, zero_add]

private lemma eC_g3 : eC.coeff g3 = Complex.I / 4 := by
  simp only [eC, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_03, coeff_single_ne g_ne_13, coeff_single_ne g_ne_23, zero_add]

private lemma ER_g0 : ER.coeff g0 = 1 / 2 := by
  simp only [ER, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_20, add_zero]

private lemma ER_g1 : ER.coeff g1 = 0 := by
  simp only [ER, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_single_ne g_ne_01, coeff_single_ne g_ne_21, add_zero]

private lemma ER_g2 : ER.coeff g2 = -1 / 2 := by
  simp only [ER, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
    coeff_single_ne g_ne_02, zero_add]

private lemma ER_g3 : ER.coeff g3 = 0 := by
  simp only [ER, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    coeff_single_ne g_ne_03, coeff_single_ne g_ne_23, add_zero]

private lemma bar_eC :
    bar eC = MonoidAlgebra.single g0 (1 / 4) + MonoidAlgebra.single g1 (Complex.I / 4) +
      MonoidAlgebra.single g2 (-1 / 4) + MonoidAlgebra.single g3 (-Complex.I / 4) := by
  simp only [bar, eC, map_add, MonoidAlgebra.mapRingHom_single]
  have hc0 : starRingEnd ℂ (1 / 4 : ℂ) = 1 / 4 := by
    simp [map_ofNat]
  have hc1 : starRingEnd ℂ (-Complex.I / 4 : ℂ) = Complex.I / 4 := by
    simp [map_neg, map_ofNat]
  have hc2 : starRingEnd ℂ (-1 / 4 : ℂ) = -1 / 4 := by
    simp [map_neg, map_ofNat]
  have hc3 : starRingEnd ℂ (Complex.I / 4 : ℂ) = -Complex.I / 4 := by
    simp [map_ofNat]
  rw [hc0, hc1, hc2, hc3]

private lemma eC_add_bar :
    eC + bar eC = MonoidAlgebra.single g0 (1 / 2 : ℂ) + MonoidAlgebra.single g2 (-1 / 2 : ℂ) := by
  rw [bar_eC]
  apply ext_G <;>
    simp only [eC, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_single_self,
      coeff_single_ne g_ne_01, coeff_single_ne g_ne_02, coeff_single_ne g_ne_03,
      coeff_single_ne g_ne_10, coeff_single_ne g_ne_12, coeff_single_ne g_ne_13,
      coeff_single_ne g_ne_20, coeff_single_ne g_ne_21, coeff_single_ne g_ne_23,
      coeff_single_ne g_ne_30, coeff_single_ne g_ne_31, coeff_single_ne g_ne_32,
      add_zero, zero_add] <;> ring

private lemma eC_primitive : IsPrimitiveIdempotent eC := by
  refine ⟨?_, ?_, ?_⟩
  · change eC * eC = eC
    apply ext_G <;>
      simp only [coeff_mul_g0, coeff_mul_g1, coeff_mul_g2, coeff_mul_g3,
        eC_g0, eC_g1, eC_g2, eC_g3]
    · linear_combination -(1 / 8) * Complex.I_sq
    · ring
    · linear_combination (1 / 8) * Complex.I_sq
    · ring
  · intro h0
    have h := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g0) h0
    simp only [eC_g0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    norm_num at h
  · intro a b ha _ hab _ hadd
    have hae : a * eC = a := by
      calc
        a * eC = a * (a + b) := by rw [hadd]
        _ = a * a + a * b := mul_add a a b
        _ = a := by rw [ha, hab, add_zero]
    set a0 : ℂ := a.coeff g0
    set a1 : ℂ := a.coeff g1
    set a2 : ℂ := a.coeff g2
    set a3 : ℂ := a.coeff g3
    have h0 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g0) hae
    have h1 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g1) hae
    have h2 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g2) hae
    have h3 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g3) hae
    simp only [coeff_mul_g0, coeff_mul_g1, coeff_mul_g2, coeff_mul_g3,
      eC_g0, eC_g1, eC_g2, eC_g3] at h0 h1 h2 h3
    change a0 * (1 / 4) + a1 * (Complex.I / 4) + a2 * (-1 / 4) + a3 * (-Complex.I / 4) = a0 at h0
    change a0 * (-Complex.I / 4) + a1 * (1 / 4) + a2 * (Complex.I / 4) + a3 * (-1 / 4) = a1 at h1
    change a0 * (-1 / 4) + a1 * (-Complex.I / 4) + a2 * (1 / 4) + a3 * (Complex.I / 4) = a2 at h2
    change a0 * (Complex.I / 4) + a1 * (-1 / 4) + a2 * (-Complex.I / 4) + a3 * (1 / 4) = a3 at h3
    have ha2 : a2 = -a0 := by linear_combination -(h0 + h2)
    have ha13 : a1 + a3 = 0 := by linear_combination -(h1 + h3)
    have ha3 : a3 = -a1 := eq_neg_of_add_eq_zero_right ha13
    have hI : Complex.I * a1 = a0 := by
      rw [ha2, ha3] at h0
      linear_combination 2 * h0
    have ha1 : a1 = -Complex.I * a0 := by
      calc
        a1 = -(Complex.I * Complex.I) * a1 := by rw [← sq, Complex.I_sq]; ring
        _ = -Complex.I * (Complex.I * a1) := by ring
        _ = -Complex.I * a0 := by rw [hI]
    have ha3' : a3 = Complex.I * a0 := by rw [ha3, ha1]; ring
    have haa0 := congrArg (fun x : MonoidAlgebra ℂ G => x.coeff g0) ha
    rw [coeff_mul_g0] at haa0
    change a0 * a0 + a1 * a3 + a2 * a2 + a3 * a1 = a0 at haa0
    rw [ha1, ha2, ha3'] at haa0
    have hquad : a0 * (4 * a0 - 1) = 0 := by
      linear_combination haa0 + 2 * a0 ^ 2 * Complex.I_sq
    rcases mul_eq_zero.mp hquad with hzero | hone
    · left
      apply ext_G
      · simp [a0, hzero]
      · simp [a1, ha1, hzero]
      · simp [a2, ha2, hzero]
      · simp [a3, ha3', hzero]
    · have ha0_eq : a0 = 1 / 4 := by linear_combination (1 / 4 : ℂ) * hone
      have ha_eq : a = eC := by
        apply ext_G
        · rw [eC_g0]; exact ha0_eq
        · rw [eC_g1]; change a1 = -Complex.I / 4; rw [ha1, ha0_eq]; ring
        · rw [eC_g2]; change a2 = -1 / 4; rw [ha2, ha0_eq]; norm_num
        · rw [eC_g3]; change a3 = Complex.I / 4; rw [ha3', ha0_eq]; ring
      right
      calc
        b = eC - a := eq_sub_of_add_eq' hadd
        _ = 0 := by rw [ha_eq, sub_self]

private lemma ER_primitive : IsPrimitiveIdempotent ER := by
  refine ⟨?_, ?_, ?_⟩
  · change ER * ER = ER
    apply ext_G <;>
      simp only [coeff_mul_g0, coeff_mul_g1, coeff_mul_g2, coeff_mul_g3,
        ER_g0, ER_g1, ER_g2, ER_g3] <;> norm_num
  · intro h0
    have h := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g0) h0
    simp only [ER_g0, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    norm_num at h
  · intro a b ha _ hab _ hadd
    have haE : a * ER = a := by
      calc
        a * ER = a * (a + b) := by rw [hadd]
        _ = a * a + a * b := mul_add a a b
        _ = a := by rw [ha, hab, add_zero]
    set α : ℝ := a.coeff g0
    set β : ℝ := a.coeff g1
    set γ : ℝ := a.coeff g2
    set δ : ℝ := a.coeff g3
    have h0 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g0) haE
    have h1 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g1) haE
    have h2 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g2) haE
    have h3 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g3) haE
    simp only [coeff_mul_g0, coeff_mul_g1, coeff_mul_g2, coeff_mul_g3,
      ER_g0, ER_g1, ER_g2, ER_g3] at h0 h1 h2 h3
    change α * (1 / 2) + β * 0 + γ * (-1 / 2) + δ * 0 = α at h0
    change α * 0 + β * (1 / 2) + γ * 0 + δ * (-1 / 2) = β at h1
    change α * (-1 / 2) + β * 0 + γ * (1 / 2) + δ * 0 = γ at h2
    change α * 0 + β * (-1 / 2) + γ * 0 + δ * (1 / 2) = δ at h3
    have hγ : γ = -α := by linarith
    have hδ : δ = -β := by linarith
    have haa0 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g0) ha
    have haa1 := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff g1) ha
    rw [coeff_mul_g0] at haa0
    rw [coeff_mul_g1] at haa1
    change α * α + β * δ + γ * γ + δ * β = α at haa0
    change α * β + β * α + γ * δ + δ * γ = β at haa1
    rw [hγ, hδ] at haa0 haa1
    have hre : 2 * α ^ 2 - 2 * β ^ 2 = α := by linarith
    have him : β * (4 * α - 1) = 0 := by linarith
    rcases mul_eq_zero.mp him with hβ0 | hαq
    · have hαquad : α * (2 * α - 1) = 0 := by
        rw [hβ0] at hre
        linarith
      rcases mul_eq_zero.mp hαquad with hα0 | hαhalf
      · left
        apply ext_G
        · simp [α, hα0]
        · simp [β, hβ0]
        · simp [γ, hγ, hα0]
        · simp [δ, hδ, hβ0]
      · have hα_eq : α = 1 / 2 := by linarith
        have ha_eq : a = ER := by
          apply ext_G
          · rw [ER_g0]; exact hα_eq
          · rw [ER_g1]; exact hβ0
          · rw [ER_g2]; change γ = -1 / 2; linarith
          · rw [ER_g3]; change δ = 0; linarith
        right
        calc
          b = ER - a := eq_sub_of_add_eq' hadd
          _ = 0 := by rw [ha_eq, sub_self]
    · exfalso
      have hα_eq : α = 1 / 4 := by linarith
      rw [hα_eq] at hre
      nlinarith [sq_nonneg β]

end OMA485597

theorem OMA.solution : type_of% @OMA.S_mo_485597.main := by
  refine ⟨OMA485597.eC, OMA485597.eC_primitive, ?_, OMA485597.ER, OMA485597.ER_primitive, ?_⟩
  · intro hidem
    change ((1 / 2 : ℂ) • (OMA485597.eC + OMA.S_mo_485597.bar OMA485597.eC)) *
        ((1 / 2 : ℂ) • (OMA485597.eC + OMA.S_mo_485597.bar OMA485597.eC)) =
      (1 / 2 : ℂ) • (OMA485597.eC + OMA.S_mo_485597.bar OMA485597.eC) at hidem
    rw [OMA485597.eC_add_bar] at hidem
    have h0 := congrArg (fun x : MonoidAlgebra ℂ OMA.S_mo_485597.G => x.coeff OMA485597.g0) hidem
    rw [OMA485597.coeff_mul_g0] at h0
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_add,
      Finsupp.coe_smul, Finsupp.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      OMA485597.coeff_single_self, OMA485597.coeff_single_ne OMA485597.g_ne_20,
      OMA485597.coeff_single_ne OMA485597.g_ne_01, OMA485597.coeff_single_ne OMA485597.g_ne_21,
      OMA485597.coeff_single_ne OMA485597.g_ne_02, OMA485597.coeff_single_ne OMA485597.g_ne_03,
      OMA485597.coeff_single_ne OMA485597.g_ne_23, add_zero, zero_add] at h0
    norm_num at h0
  · rw [OMA485597.eC_add_bar]
    simp only [OMA485597.ER, map_add, MonoidAlgebra.mapRingHom_single]
    apply OMA485597.ext_G <;>
      simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        OMA485597.coeff_single_self,
        OMA485597.coeff_single_ne OMA485597.g_ne_01, OMA485597.coeff_single_ne OMA485597.g_ne_02,
        OMA485597.coeff_single_ne OMA485597.g_ne_03, OMA485597.coeff_single_ne OMA485597.g_ne_20,
        OMA485597.coeff_single_ne OMA485597.g_ne_21, OMA485597.coeff_single_ne OMA485597.g_ne_23,
        add_zero, zero_add] <;> norm_num
