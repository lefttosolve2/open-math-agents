import OMAReductions.R_OeisA253187_conjecture_1_R2_H1_R2
import Mathlib

/-
The ternary representation x²+y²+3z² in the case prime to three is adapted
from §§34–35 of Kenta Kitamura's Apache-2.0 formalization at
https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen/blob/4fafb6bb0d8fb1129b11e348b7ede02330da8b5c/Submission/ConwayFifteen.lean .
Copyright 2026 Kenta Kitamura. The source project includes benchmark
scaffolding copyright 2026 Lean FRO, LLC under the same license.

A change of coordinates modulo four then gives the ordinary integral
representation required in Sun's first polygonal-number conjecture.
-/
namespace OMA.PolygonalOrdinary

open Matrix MeasureTheory
open scoped NumberTheorySymbols

private def formPsi (c b h' x y : ℤ) : ℤ := c * x ^ 2 + 2 * b * x * y + h' * y ^ 2

private theorem c_mul_formPsi {m c b h' : ℤ} (hch : c * h' = b ^ 2 + m) (x y : ℤ) :
    c * formPsi c b h' x y = (c * x + b * y) ^ 2 + m * y ^ 2 := by
  unfold formPsi
  linear_combination y ^ 2 * hch

private theorem formPsi_nonneg {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) (x y : ℤ) : 0 ≤ formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  nlinarith [sq_nonneg (c * x + b * y), sq_nonneg y]

private theorem formPsi_pos {m c b h' : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = b ^ 2 + m) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < formPsi c b h' x y := by
  have h := c_mul_formPsi hch x y
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h' | h'
      · exact h'
      · exact absurd rfl h'
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    have h2 : 0 < (c * x) ^ 2 := by
      rcases lt_or_gt_of_ne hcx with h' | h' <;> nlinarith
    nlinarith [h]
  · have hy2 : 0 < y ^ 2 := by
      rcases lt_or_gt_of_ne hy with h' | h' <;> nlinarith
    nlinarith [h, sq_nonneg (c * x + b * y), mul_pos hm hy2]

private theorem even_padicValNat_of_not_isSquare {p m : ℕ} [hp : Fact p.Prime]
    (hns : ¬ IsSquare (-(m : ZMod p))) :
    ∀ N a b : ℕ, N = a ^ 2 + m * b ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
    intro a b hN hN0
    by_cases hpN : p ∣ N
    · have hpb : p ∣ b := by
        by_contra hpb
        apply hns
        have hb0 : (b : ZMod p) ≠ 0 := fun hb0 =>
          hpb ((CharP.cast_eq_zero_iff (ZMod p) p b).mp hb0)
        have hzero : ((a : ZMod p)) ^ 2 + (m : ZMod p) * ((b : ZMod p)) ^ 2 = 0 := by
          have h1 : ((N : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff _ p N).mpr hpN
          rw [hN] at h1
          push_cast at h1
          exact h1
        refine ⟨(a : ZMod p) * ((b : ZMod p))⁻¹, ?_⟩
        field_simp
        linear_combination -hzero
      have hpa : p ∣ a := by
        have hmb : p ∣ m * b ^ 2 := Dvd.dvd.mul_left (dvd_pow hpb two_ne_zero) m
        have ha2 : p ∣ a ^ 2 := by
          have hsub := Nat.dvd_sub hpN hmb
          have heq : N - m * b ^ 2 = a ^ 2 := by omega
          rwa [heq] at hsub
        exact hp.out.dvd_of_dvd_pow ha2
      obtain ⟨a', rfl⟩ := hpa
      obtain ⟨b', rfl⟩ := hpb
      have hNfac : N = p ^ 2 * (a' ^ 2 + m * b' ^ 2) := by rw [hN]; ring
      have hN'0 : a' ^ 2 + m * b' ^ 2 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hNfac
        exact hN0 hNfac
      have hplt : 2 ≤ p := hp.out.two_le
      have hlt : a' ^ 2 + m * b' ^ 2 < N := by
        have h1 : 0 < a' ^ 2 + m * b' ^ 2 := Nat.pos_of_ne_zero hN'0
        have hp4 : 4 ≤ p ^ 2 := by nlinarith
        nlinarith [hNfac, h1, hp4]
      have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.out.pos.ne'
      have hval : padicValNat p N
          = 2 + padicValNat p (a' ^ 2 + m * b' ^ 2) := by
        rw [hNfac, padicValNat.mul hp2 hN'0, padicValNat.prime_pow]
      rw [hval]
      exact Even.add ⟨1, rfl⟩ (IH _ hlt a' b' rfl hN'0)
    · rw [padicValNat.eq_zero_of_not_dvd hpN]
      exact Even.zero

private theorem exists_int_point_of_det {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ}
    (hlam : 0 < lam)
    (hdetne : LinearMap.det (Matrix.toLin' M) ≠ 0)
    (hvol : 8 * |LinearMap.det (Matrix.toLin' M)|
        < Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) :
    ∃ v : Fin 3 → ℤ, ¬(v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
      (M.mulVec (fun i => (v i : ℝ)) 0) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 1) ^ 2
        + (M.mulVec (fun i => (v i : ℝ)) 2) ^ 2 < lam := by
  classical
  have hrpos : (0 : ℝ) < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have habs : (0 : ℝ) < |LinearMap.det (Matrix.toLin' M)| := abs_pos.mpr hdetne
  have hs₀ball : {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
          Metric.ball 0 (Real.sqrt lam) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hcoords : ∀ i : Fin 3,
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) i‖ = |v i| := fun i => rfl
    simp only [hcoords, Fin.sum_univ_three, sq_abs]
    rw [Real.sqrt_lt_sqrt_iff (by positivity)]
  have hs₀vol : volume {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam}
      = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hs₀ball]
    exact (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hs₀conv : Convex ℝ {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} := by
    rw [hs₀ball]
    exact Convex.linear_preimage
      (f := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap)
      (convex_ball 0 _)
  set S : Set (Fin 3 → ℝ) :=
    ⇑(Matrix.toLin' M) ⁻¹'
      {v : Fin 3 → ℝ | v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < lam} with hSdef
  have hSconv : Convex ℝ S := Convex.linear_preimage hs₀conv (Matrix.toLin' M)
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [hSdef, Set.mem_preimage, map_neg, Set.mem_ofPred_eq, Pi.neg_apply,
      neg_sq] at hx ⊢
    exact hx
  have hSvol : volume S
      = ENNReal.ofReal (|LinearMap.det (Matrix.toLin' M)|⁻¹)
        * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt lam)) := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hdetne, hs₀vol, abs_inv]
  have hfund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) volume
  have hvolF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.volume_fundamentalDomain]
    have hone : (Matrix.of ⇑(Pi.basisFun ℝ (Fin 3)))
        = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j
      simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [hone, Matrix.det_one]
    simp
  have hballvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt lam))
      = ENNReal.ofReal (Real.sqrt lam ^ 3
          * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1))) := by
    rw [EuclideanSpace.volume_ball]
    rw [← ENNReal.ofReal_pow hrpos.le, ← ENNReal.ofReal_mul (by positivity)]
    norm_num [Fintype.card_fin]
  have hineq : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)))
      * 2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume S := by
    rw [hvolF, one_mul, hSvol, hballvol, ← ENNReal.ofReal_mul (by positivity)]
    have hrank : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
      simp
    rw [hrank, show ((2 : ENNReal) ^ 3) = ENNReal.ofReal 8 by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ENNReal.ofReal_pow (by norm_num)]
      norm_num]
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [lt_inv_mul_iff₀ habs]
    linarith
  have : Countable
      ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))).toAddSubgroup :=
    (inferInstance :
      Countable ↥(Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      hfund hSsymm hSconv hineq
  have hxmem : (x : Fin 3 → ℝ)
      ∈ Submodule.span ℤ (Set.range ⇑(Pi.basisFun ℝ (Fin 3))) := by
    have := x.2
    rwa [Submodule.mem_toAddSubgroup] at this
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hxmem
  have hxfun : ∀ j, (x : Fin 3 → ℝ) j = (v j : ℝ) := by
    intro j
    rw [← hv]
    simp [Pi.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  have hfuneq : (fun i => ((v i : ℤ) : ℝ)) = (x : Fin 3 → ℝ) := by
    funext j
    rw [hxfun j]
  refine ⟨v, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    have hcoe : (x : Fin 3 → ℝ) = 0 := by
      funext j
      rw [hxfun j]
      fin_cases j <;> simp [h0, h1, h2]
    exact (ZeroMemClass.coe_eq_zero).mp hcoe
  · have hxS' := hxS
    rw [hSdef, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_ofPred_eq] at hxS'
    rw [hfuneq]
    exact hxS'

private def formR1 (m c B t x y z : ℤ) : ℤ := t * (c * x + B * y) + 2 * m * z

private def formQ1 (m c B h' t x y z : ℤ) : ℤ :=
  3 * formR1 m c B t x y z ^ 2 + formPsi c B h' x y

private theorem formQ1_pos {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ1 m c B h' t x y z := by
  have h12 : (0 : ℤ) < 12 * m := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ1 m c B h' t 0 0 z = 3 * (2 * m * z) ^ 2 := by
      unfold formQ1 formR1 formPsi
      ring
    rw [hQ]
    have hmz : 2 * m * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 := formPsi_pos hc h12 hch hxy'
    have h2 := sq_nonneg (formR1 m c B t x y z)
    unfold formQ1
    linarith

private theorem mu_dvd_formQ1 {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m)) (x y z : ℤ) :
    4 * m ∣ formQ1 m c B h' t x y z := by
  obtain ⟨k, hk⟩ := hmt
  have hdvd : 4 * m ∣ c * formQ1 m c B h' t x y z := by
    refine ⟨k * (c * x + B * y) ^ 2 + 3 * c * t * (c * x + B * y) * z
      + 3 * c * m * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ1 formR1 formPsi
    linear_combination ((c * x + B * y) ^ 2) * hk + y ^ 2 * hch
  exact hcm.symm.dvd_of_dvd_mul_left hdvd

private theorem eq_mu_or_two_mu {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 2 * v < 5 * μ) : v = μ ∨ v = 2 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 3 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

private theorem cQ1_eq_sq_add_three {m c B h' t : ℤ} (hch : c * h' = B ^ 2 + 12 * m)
    (x y z : ℤ) :
    c * formQ1 m c B h' t x y z
      = (c * x + B * y) ^ 2
        + 3 * (c * t ^ 2 * (c * x + B * y) ^ 2
          + 4 * c * t * (c * x + B * y) * m * z + 4 * c * m ^ 2 * z ^ 2
          + 4 * m * y ^ 2) := by
  unfold formQ1 formR1 formPsi
  linear_combination y ^ 2 * hch

private lemma zmod3_no_sq_eq_two : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide

private lemma zmod3_sq_of_ne_zero (a : ZMod 3) (ha : a ≠ 0) : a ^ 2 = 1 := by
  revert ha; revert a; decide

private theorem formQ1_ne_eight_mul {m c B h' t : ℤ}
    (hch : c * h' = B ^ 2 + 12 * m)
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0) (x y z : ℤ) :
    formQ1 m c B h' t x y z ≠ 8 * m := by
  intro hQ
  have hkey := cQ1_eq_sq_add_three (t := t) hch x y z
  rw [hQ] at hkey
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast
  -- hcast : c * (8 * m) = (c x + B y)^2  in ZMod 3
  rw [hc3] at hcast
  have h8 : (8 : ZMod 3) = 2 := by decide
  rw [h8] at hcast
  have hm2 : ((m : ℤ) : ZMod 3) ^ 2 = 1 := zmod3_sq_of_ne_zero _ hm3
  exact zmod3_no_sq_eq_two
    ((m : ZMod 3) * (x : ZMod 3) + (B : ZMod 3) * (y : ZMod 3))
    (by linear_combination -hcast + 2 * hm2)

private theorem formQ1_eq_mu {m c B h' t : ℤ} (hc : 0 < c) (hm : 0 < m)
    (hch : c * h' = B ^ 2 + 12 * m)
    (hmt : 4 * m ∣ 3 * c * t ^ 2 + 1) (hcm : IsCoprime c (4 * m))
    (hc3 : ((c : ZMod 3)) = ((m : ℤ) : ZMod 3))
    (hm3 : ((m : ℤ) : ZMod 3) ≠ 0)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ1 m c B h' t x y z < 5 * (4 * m)) :
    formQ1 m c B h' t x y z = 4 * m := by
  have hμ : (0 : ℤ) < 4 * m := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ1 hch hmt hcm x y z)
    (formQ1_pos hc hm hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ1_ne_eight_mul hch hc3 hm3 x y z (by linarith [h])

private theorem descent_I_oo {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `4 ∣ X − R`, write `X = R + 4k`
    have hk : X = R + 4 * (j - a) := by omega
    refine ⟨R + (j - a), t, j - a, ?_⟩
    have h4 : 4 * ((R + (j - a)) ^ 2 + t ^ 2 + 3 * (j - a) ^ 2) = 4 * m := by
      linear_combination h - (X + R + 4 * (j - a)) * hk
    omega
  · -- `4 ∣ X + R`, write `X = 4k − R`
    have hk : X = 4 * (j + 1) - R := by omega
    refine ⟨R - (j + 1), t, j + 1, ?_⟩
    have h4 : 4 * ((R - (j + 1)) ^ 2 + t ^ 2 + 3 * (j + 1) ^ 2) = 4 * m := by
      linear_combination h - (X - R + 4 * (j + 1)) * hk
    omega

private theorem descent_I {m R X Y : ℤ} (h : 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * m) :
    ∃ a b c : ℤ, a ^ 2 + b ^ 2 + 3 * c ^ 2 = m := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨s, t, r, ?_⟩
        have h4 : 4 * (s ^ 2 + t ^ 2 + 3 * r ^ 2) = 4 * m := by linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + 4 * s ^ 2 + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1) + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 12 * r ^ 2 + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    · -- X even: Y must be odd, swap X and Y
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (12 * r ^ 2 + 12 * r + 3) + 4 * s ^ 2 + 4 * t ^ 2 = 4 * m := by
          linear_combination h
        omega
      · exact descent_I_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_I_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (12 * r ^ 2 + 12 * r + 3) + (4 * s ^ 2 + 4 * s + 1)
            + (4 * t ^ 2 + 4 * t + 1) = 4 * m := by
          linear_combination h
        omega

private theorem core_I {m : ℕ} (hm : 0 < m) (hsf : Squarefree m) (hm3 : ¬ 3 ∣ m)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {c B h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ))
    (hmt : 4 * (m : ℤ) ∣ 3 * c * t ^ 2 + 1)
    (hcm : IsCoprime c (4 * (m : ℤ)))
    (hc3 : (c : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ)) :
    ∃ R X Y : ℤ, 3 * R ^ 2 + X ^ 2 + Y ^ 2 = 4 * (m : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hm30 : (((m : ℕ) : ℤ) : ZMod 3) ≠ 0 := by
    intro h0
    apply hm3
    have h1 : (3 : ℤ) ∣ ((m : ℕ) : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    exact_mod_cast h1
  have hQm : formQ1 (m : ℤ) c B h' t x y z = 4 * (m : ℤ) :=
    formQ1_eq_mu hc hmZ hch hmt hcm hc3 hm30 hne (by linarith)
  set v : ℤ := formPsi c B h' x y with hvd
  set R₁ : ℤ := formR1 (m : ℤ) c B t x y z with hRd
  have hv : 3 * R₁ ^ 2 + v = 4 * (m : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + B * y) ^ 2 + 12 * (m : ℤ) * y ^ 2 := by
    rw [hvd]; exact c_mul_formPsi hch x y
  have hv0 : 0 ≤ v := by
    rw [hvd]; exact formPsi_nonneg hc (by linarith) hch x y
  have hVv : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg hv0
  have h2sq : ∃ X Y : ℕ, v.toNat = X ^ 2 + Y ^ 2 := by
    rw [Nat.eq_sq_add_sq_iff]
    intro p hpmem hp43
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have : Fact p.Prime := ⟨hpp⟩
    have hpV : p ∣ v.toNat := Nat.dvd_of_mem_primeFactors hpmem
    have hV0 : v.toNat ≠ 0 := (Nat.mem_primeFactors.mp hpmem).2.2
    have hp2 : p ≠ 2 := by omega
    have hpq : p ≠ q := by intro h; rw [h] at hp43; omega
    have hppZ : Prime ((p : ℕ) : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hpvZ : ((p : ℕ) : ℤ) ∣ v := by
      have h := Int.natCast_dvd_natCast.mpr hpV
      rwa [hVv] at h
    have hpc : ¬ ((p : ℕ) : ℤ) ∣ c := by
      rw [hcq]
      intro hdvd
      have hq' : p ∣ q := by exact_mod_cast hdvd
      exact hpq ((Nat.prime_dvd_prime_iff_eq hpp hq).mp hq')
    have hp3 : p ≠ 3 := by
      intro rfl3
      subst rfl3
      have h3v : (3 : ℤ) ∣ v := by exact_mod_cast hpvZ
      have h3m : (3 : ℤ) ∣ 4 * (m : ℤ) := by
        have : (3 : ℤ) ∣ 3 * R₁ ^ 2 + v := dvd_add ⟨R₁ ^ 2, by ring⟩ h3v
        rwa [hv] at this
      have h3mN : (3 : ℤ) ∣ (m : ℤ) := by omega
      exact hm3 (by exact_mod_cast h3mN)
    by_cases hpm : p ∣ m
    · -- impossible branch: cancellation gives `c ≡ 3y²`, against `−3c` square
      exfalso
      have hpmZ : ((p : ℕ) : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.mpr hpm
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        have hp3Z : ¬ ((p : ℕ) : ℤ) ∣ (3 : ℤ) := by
          intro hd
          have h3' : p ∣ 3 := by exact_mod_cast hd
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        have hd32 : ((p : ℕ) : ℤ) ∣ 3 * R₁ ^ 2 := by
          have hRe : 3 * R₁ ^ 2 = 4 * (m : ℤ) - v := by rw [← hv]; ring
          rw [hRe]
          exact dvd_sub (Dvd.dvd.mul_left hpmZ 4) hpvZ
        rcases hppZ.dvd_mul.mp hd32 with h3 | hR2
        · exact absurd h3 hp3Z
        · exact hppZ.dvd_of_dvd_pow (n := 2) hR2
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + B * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + B * y) ^ 2 = c * v - 12 * (m : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpmZ.mul_left 12).mul_right (y ^ 2))
      obtain ⟨m₁, hm₁⟩ := hpm
      have hpm₁ : ¬ p ∣ m₁ := by
        rintro ⟨k, hk⟩
        have hu := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hm₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have hmZcast : (m : ℤ) = ((p : ℕ) : ℤ) * ((m₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hm₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((m₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (3 * c * R' ^ 2 + A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + hcpsi
          + (3 * c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + ((c * x + B * y) + ((p : ℕ) : ℤ) * A') * hA'
          + (-(4 * c - 12 * y ^ 2)) * hmZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨3 * c * R' ^ 2 + A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hm₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hm₁') hpm₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ 3 * c * t ^ 2 + 1 :=
          dvd_trans (Dvd.dvd.mul_left hpmZ 4) hmt
        have h0 : ((3 * c * t ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨3 * ((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-(3 : ZMod p) * ((c : ℤ) : ZMod p)) * h0⟩
      have h3c0 : ((3 * c : ℤ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : ((p : ℕ) : ℤ) ∣ 3 * c := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
        rcases hppZ.dvd_mul.mp hd with h3 | hc'
        · have h3' : p ∣ 3 := by exact_mod_cast h3
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3')
        · exact hpc hc'
      have hsqneg : IsSquare (-1 : ZMod p) := by
        have hmul := hsqn3c.mul hsq3c.inv
        have he : ((-(3 * c) : ℤ) : ZMod p) * (((3 * c : ℤ) : ZMod p))⁻¹ = -1 := by
          push_cast at h3c0 ⊢
          rw [neg_mul, mul_inv_cancel₀ h3c0]
        rwa [he] at hmul
      rw [ZMod.exists_sq_eq_neg_one_iff] at hsqneg
      exact hsqneg hp43
    · -- descent branch
      have hmp0 : ((12 * m : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 12 * m := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h12 | hm'
        · have h12' : p ∣ 4 * 3 := by rwa [show (4 * 3 : ℕ) = 12 by norm_num]
          rcases (Nat.Prime.dvd_mul hpp).mp h12' with h4 | h3
          · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact hp3 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h3)
        · exact hpm hm'
      have hnsm : ¬ IsSquare (-((12 * m : ℕ)) : ZMod p) := by
        intro hsq
        have hsqm : IsSquare (((12 * m : ℕ)) : ZMod p) := by
          have hveq : ((v : ℤ) : ZMod p) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨3 * ((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -3 * hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((12 * m : ℕ)) : ZMod p) * (((12 * m : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + B * y).natAbs ^ 2 + (12 * m) * y.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_nonneg hc.le, sq_abs, sq_abs, hVv]
          linarith [hcpsi]
        exact_mod_cast hcast
      have hcabs0 : c.natAbs ≠ 0 := by
        intro h0
        rw [Int.natAbs_eq_zero] at h0
        exact hc.ne' h0
      have hprod0 : c.natAbs * v.toNat ≠ 0 := Nat.mul_ne_zero hcabs0 hV0
      have heven := even_padicValNat_of_not_isSquare hnsm
        (c.natAbs * v.toNat) (c * x + B * y).natAbs y.natAbs hEqN hprod0
      have hpcabs : ¬ p ∣ c.natAbs := by
        intro hdvd
        exact hpc (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd))
      rw [padicValNat.mul hcabs0 hV0,
        padicValNat.eq_zero_of_not_dvd hpcabs, zero_add] at heven
      exact heven
  obtain ⟨X, Y, hXY⟩ := h2sq
  refine ⟨R₁, X, Y, ?_⟩
  have hvXY : v = (X : ℤ) ^ 2 + (Y : ℤ) ^ 2 := by
    rw [← hVv]
    exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hXY
  linarith [hv, hvXY]

private theorem exists_prime_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 4 * m < q ∧
      ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 ∧
      ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3) := by
  have : NeZero (4 * m) := ⟨by positivity⟩
  have : NeZero (4 * m * 3) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * m) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hm'
    · revert h4; decide
    · exact hm3 hm'
  have hcop : Nat.Coprime (4 * m) 3 := hcop3.symm
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * m)).mpr hcop3
  set w₁ : ZMod (4 * m) := -(((3 : ℕ) : ZMod (4 * m)))⁻¹ with hw₁
  have hw₁u : IsUnit w₁ := by
    rw [hw₁]
    exact (IsUnit.of_mul_eq_one _ (ZMod.inv_mul_of_unit _ h3u)).neg
  have hmu : IsUnit ((m : ℕ) : ZMod 3) := by
    refine (ZMod.isUnit_iff_coprime m 3).mpr ?_
    exact ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hm3).symm
  set e2 := ZMod.chineseRemainder hcop with he2
  set α : ZMod (4 * m * 3) := e2.symm (w₁, ((m : ℕ) : ZMod 3)) with hα
  have hunitα : IsUnit α := by
    refine IsUnit.map e2.symm ?_
    rw [Prod.isUnit_iff]
    exact ⟨hw₁u, hmu⟩
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * m)
  have hsplit : ((q : ZMod (4 * m)), (q : ZMod 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
    have h1 : e2 ((q : ℕ) : ZMod (4 * m * 3)) = (w₁, ((m : ℕ) : ZMod 3)) := by
      rw [hqeq, hα, RingEquiv.apply_symm_apply]
    rw [map_natCast] at h1
    rw [← h1, Prod.ext_iff]
    exact ⟨(Prod.fst_natCast q).symm, (Prod.snd_natCast q).symm⟩
  have hq4m : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
    have h1 : (q : ZMod (4 * m)) = w₁ := (Prod.mk.injEq _ _ _ _).mp hsplit |>.1
    have h2 : ((3 * (q : ℤ) + 1 : ℤ) : ZMod (4 * m)) = 0 := by
      push_cast
      rw [h1, hw₁]
      have hmul := ZMod.mul_inv_of_unit _ h3u
      push_cast at hmul
      ring_nf
      ring_nf at hmul
      linear_combination -hmul
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * m)).mp h2
  exact ⟨q, hqp, hqgt, hq4m, (Prod.mk.injEq _ _ _ _).mp hsplit |>.2⟩

private theorem jacobi_aux {w : ℕ} (hw2 : w % 2 = 1) (h3w : ¬ 3 ∣ w) :
    J((-1 : ℤ) | w) * J((3 : ℤ) | w) * J(((w : ℕ) : ℤ) | 3) = 1 := by
  have hoddw : Odd w := Nat.odd_iff.mpr hw2
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hneg : J((-1 : ℤ) | w) = ZMod.χ₄ w := jacobiSym.at_neg_one hoddw
  rcases Nat.even_or_odd (w / 2) with h4 | h4
  · -- w ≡ 1 (mod 4)
    have hw4 : w % 4 = 1 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hw4 (by decide)
    have hχ : ZMod.χ₄ w = 1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec, one_mul]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this
  · -- w ≡ 3 (mod 4)
    have hw4 : w % 4 = 3 := by
      rcases h4 with ⟨j, hj⟩
      omega
    have hrec : J(((w : ℕ) : ℤ) | 3) = -J(((3 : ℕ) : ℤ) | w) :=
      jacobiSym.quadratic_reciprocity_three_mod_four hw4 (by norm_num)
    have hχ : ZMod.χ₄ w = -1 := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      simp [hw2, hw4]
    rw [hneg, hχ, hrec]
    have := jacobiSym.sq_one hg3w
    push_cast
    linear_combination this

private theorem jacobi_neg_one_trick {w q : ℕ} (_hw2 : w % 2 = 1) (h3w : ¬ 3 ∣ w)
    (hdvd : ((w : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1) :
    J(((q : ℕ) : ℤ) | w) = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by
  have hg3w : Int.gcd (3 : ℤ) w = 1 := by
    have hc : Nat.Coprime 3 w := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3w
    simpa [Int.gcd] using hc
  have hmodeq : (3 * (q : ℤ)) ≡ (-1 : ℤ) [ZMOD (w : ℕ)] :=
    Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
      rw [show (3 * (q : ℤ)) - (-1) = 3 * (q : ℤ) + 1 by ring]
      exact hdvd))
  have h1 : J((3 * (q : ℤ)) | w) = J((-1 : ℤ) | w) := jacobiSym.mod_left' hmodeq
  have h2 : J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) := by
    rw [← jacobiSym.mul_left]
    exact h1
  have hsq := jacobiSym.sq_one hg3w
  calc J(((q : ℕ) : ℤ) | w)
      = J((3 : ℤ) | w) ^ 2 * J(((q : ℕ) : ℤ) | w) := by rw [hsq, one_mul]
    _ = J((3 : ℤ) | w) * (J((3 : ℤ) | w) * J(((q : ℕ) : ℤ) | w)) := by ring
    _ = J((3 : ℤ) | w) * J((-1 : ℤ) | w) := by rw [h2]

private theorem jacobi_chain_I {m q : ℕ} (_hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m)
    (hq2 : q % 2 = 1)
    (hdvd : ((4 * m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1)
    (hq3 : ((q : ℕ) : ZMod 3) = ((m : ℕ) : ZMod 3)) :
    J((-(12 * ((m : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : q % 4 = 1 := by omega
  have hg2q : Int.gcd (2 : ℤ) q = 1 := by
    have hc : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
    simpa [Int.gcd] using hc
  have e1 : J((-1 : ℤ) | q) = 1 := by
    rw [jacobiSym.at_neg_one hoddq, ZMod.χ₄_nat_eq_if_mod_four]
    simp [hq2, hq4]
  have e4 : J((4 : ℤ) | q) = 1 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
    exact jacobiSym.sq_one' hg2q
  have hsplit : J((-(12 * ((m : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * (J((3 : ℤ) | q) * J(((m : ℕ) : ℤ) | q))) := by
    rw [show (-(12 * ((m : ℕ) : ℤ))) = (-1) * (4 * (3 * ((m : ℕ) : ℤ))) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left]
  have hqmod3 : ((q : ℕ) : ℤ) % 3 = ((m : ℕ) : ℤ) % 3 := by
    have h0 : (((q : ℤ) - (m : ℤ) : ℤ) : ZMod 3) = 0 := by
      push_cast
      rw [hq3]
      ring
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    omega
  have e3 : J((3 : ℤ) | q) = J(((m : ℕ) : ℤ) | 3) := by
    have h3q : J(((q : ℕ) : ℤ) | 3) = J(((3 : ℕ) : ℤ) | q) :=
      jacobiSym.quadratic_reciprocity_one_mod_four hq4 (by decide)
    have hqm : J(((q : ℕ) : ℤ) | 3) = J(((m : ℕ) : ℤ) | 3) :=
      jacobiSym.mod_left' hqmod3
    rw [← hqm, h3q]
    norm_num
  rcases Nat.even_or_odd m with hme | hmo
  · -- even case: m = 2 m₀
    obtain ⟨m₀, hm₀⟩ := hme
    have hm₀' : m = 2 * m₀ := by omega
    have h4m : ¬ 4 ∣ m := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hm₀2 : m₀ % 2 = 1 := by omega
    have hoddm₀ : Odd m₀ := Nat.odd_iff.mpr hm₀2
    have h3m₀ : ¬ 3 ∣ m₀ := fun h => hm3 (hm₀' ▸ h.mul_left 2)
    have h8dvd : (8 : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(m₀ : ℤ), by push_cast; rw [hm₀']; push_cast; ring⟩
    have hq8 : q % 8 = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hm₀dvd : ((m₀ : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hm₀']; push_cast; ring⟩
    have hqm₀ : J(((q : ℕ) : ℤ) | m₀) = J((3 : ℤ) | m₀) * J((-1 : ℤ) | m₀) :=
      jacobi_neg_one_trick hm₀2 h3m₀ hm₀dvd
    have hrecq : J(((m₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddm₀).symm
    have hmsplit : J(((m : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((m₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have hm3split : J(((m : ℕ) : ℤ) | 3) = J((2 : ℤ) | 3) * J(((m₀ : ℕ) : ℤ) | 3) := by
      rw [← jacobiSym.mul_left]
      have : ((m : ℕ) : ℤ) = 2 * ((m₀ : ℕ) : ℤ) := by
        rw [hm₀']; push_cast; ring
      rw [this]
    have haux := jacobi_aux hm₀2 h3m₀
    rw [hsplit, e1, e4, e3, hm3split, e23, hmsplit, e2, hrecq, hqm₀]
    linear_combination haux
  · -- odd case
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hmo
    have hmdvd : ((m : ℕ) : ℤ) ∣ 3 * (q : ℤ) + 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hqm : J(((q : ℕ) : ℤ) | m) = J((3 : ℤ) | m) * J((-1 : ℤ) | m) :=
      jacobi_neg_one_trick hm2 hm3 hmdvd
    have hrecq : J(((m : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | m) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hmo).symm
    have haux := jacobi_aux hm2 hm3
    rw [hsplit, e1, e4, e3, hrecq, hqm]
    linear_combination haux

private lemma gamma_five_half' :
    Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * Real.sqrt Real.pi := by
  rw [Real.Gamma_add_one (by norm_num), show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

private lemma sqrt_ten_gt_three : (3 : ℝ) < Real.sqrt 10 := by
  rw [show (3 : ℝ) = Real.sqrt 9 by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma volume_const_113 {x : ℝ} (hx : 0 < x) :
    8 * (12 * (x * Real.sqrt x))
      < Real.sqrt (10 * x) ^ 3
        * (Real.sqrt Real.pi ^ 3 / Real.Gamma ((3 : ℝ) / 2 + 1)) := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h10x : Real.sqrt (10 * x) = Real.sqrt 10 * Real.sqrt x :=
    Real.sqrt_mul (by norm_num) x
  have hxx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have h1010 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  have hππ : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hπ3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h103 := sqrt_ten_gt_three
  have hgam : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)
      = 4 / 3 * Real.pi := by
    rw [div_eq_iff (by positivity)]
    linear_combination Real.sqrt Real.pi * hππ
  have hcube : (Real.sqrt 10 * Real.sqrt x) ^ 3
      = 10 * Real.sqrt 10 * (x * Real.sqrt x) := by
    linear_combination (Real.sqrt 10 * Real.sqrt x ^ 3) * h1010
      + (10 * Real.sqrt 10 * Real.sqrt x) * hxx
  rw [gamma_five_half', h10x, hgam, hcube,
    show 10 * Real.sqrt 10 * (x * Real.sqrt x) * (4 / 3 * Real.pi)
      = 10 * Real.sqrt 10 * (4 / 3 * Real.pi) * (x * Real.sqrt x) by ring,
    show (8 : ℝ) * (12 * (x * Real.sqrt x)) = 96 * (x * Real.sqrt x) by ring]
  refine mul_lt_mul_of_pos_right ?_ (mul_pos hx hsx)
  nlinarith [hπ3, h103, hs10, Real.pi_pos]

private noncomputable def matM1 (m c B t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.sqrt 3 * (t * c), Real.sqrt 3 * (t * B), Real.sqrt 3 * (2 * m);
     Real.sqrt c, B / Real.sqrt c, 0;
     0, Real.sqrt (12 * m / c), 0]

private lemma matM1_entries (m c B t : ℝ) (w : Fin 3 → ℝ) :
    (matM1 m c B t).mulVec w 0
        = Real.sqrt 3 * (t * c) * w 0 + Real.sqrt 3 * (t * B) * w 1
          + Real.sqrt 3 * (2 * m) * w 2
    ∧ (matM1 m c B t).mulVec w 1
        = Real.sqrt c * w 0 + B / Real.sqrt c * w 1
    ∧ (matM1 m c B t).mulVec w 2 = Real.sqrt (12 * m / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM1_det {m c B t : ℝ} (hc : 0 < c) :
    (matM1 m c B t).det = 12 * (m * Real.sqrt m) := by
  have h1 : Real.sqrt c * Real.sqrt (12 * m / c) = Real.sqrt (12 * m) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  have h2 : Real.sqrt 3 * Real.sqrt (12 * m) = 6 * Real.sqrt m := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),
      show (3 : ℝ) * (12 * m) = 36 * m by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM1, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (Real.sqrt 3 * 2 * m) * h1 + (2 * m) * h2

private lemma matM1_normsq {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) (w : Fin 3 → ℝ) :
    ((matM1 m c B t).mulVec w 0) ^ 2 + ((matM1 m c B t).mulVec w 1) ^ 2
      + ((matM1 m c B t).mulVec w 2) ^ 2
      = 3 * (t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2
        + (c * w 0 ^ 2 + 2 * B * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM1_entries m c B t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set u : ℝ := Real.sqrt (12 * m / c) with hudef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hu : u * u * c = 12 * m := by
    rw [hudef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : B / sc = B * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-B) * hsc
  rw [hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hu + ((c * w 0 + B * w 1) ^ 2) * hsc
    + (-(c * w 1 ^ 2)) * hch
    + ((t * (c * w 0 + B * w 1) + 2 * m * w 2) ^ 2 * c ^ 2) * hs3

private theorem exists_point_I_real {m c B h' t : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * m) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      3 * (t * (c * (n 0 : ℝ) + B * (n 1 : ℝ)) + 2 * m * (n 2 : ℝ)) ^ 2
        + (c * (n 0 : ℝ) ^ 2 + 2 * B * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * m := by
  have hdet : LinearMap.det (Matrix.toLin' (matM1 m c B t)) = 12 * (m * Real.sqrt m) := by
    rw [LinearMap.det_toLin']
    exact matM1_det hc
  have hdetpos : (0 : ℝ) < 12 * (m * Real.sqrt m) := by
    have := Real.sqrt_pos.mpr hm
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM1 m c B t)
    (lam := 10 * m) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hm)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM1_normsq hm hc hch] at this

private theorem exists_point_I {m : ℕ} (hm : 0 < m) {c B h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = B ^ 2 + 12 * (m : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ1 (m : ℤ) c B h' t x y z < 10 * (m : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (B : ℝ) ^ 2 + 12 * (m : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_I_real (t := (t : ℝ)) hmR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ1 (m : ℤ) c B h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (m : ℤ) : ℤ) : ℝ) := by
    unfold formQ1 formR1 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

private theorem exists_data_I (m : ℕ) (hm : 0 < m) (hm3 : ¬ 3 ∣ m) (hsf : Squarefree m) :
    ∃ (q : ℕ) (B h' : ℤ), q.Prime ∧ q % 4 = 1 ∧
      ((q : ℤ)) * h' = B ^ 2 + 12 * (m : ℤ) ∧
      (4 * (m : ℤ) ∣ 3 * (q : ℤ) * 1 ^ 2 + 1) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) ∧
      (((q : ℤ) : ℤ) : ZMod 3) = (((m : ℕ) : ℤ) : ZMod 3) := by
  obtain ⟨q, hqp, hqgt, hdvd, hq3⟩ := exists_prime_I m hm hm3
  have : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have h4dvd : (4 : ℤ) ∣ 3 * (q : ℤ) + 1 :=
    dvd_trans ⟨(m : ℤ), by push_cast; ring⟩ hdvd
  have hq4 : q % 4 = 1 := by omega
  have hJ := jacobi_chain_I hm hm3 hsf hq2 hdvd hq3
  have hsq : IsSquare ((-(12 * ((m : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 12 * (m : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * m) := by
    have hd1 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) + 1 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * m))) hdvd
    have hd2 : (Nat.gcd q (4 * m) : ℤ) ∣ 3 * (q : ℤ) :=
      Dvd.dvd.mul_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * m))) 3
    have hd3 : (Nat.gcd q (4 * m) : ℤ) ∣ 1 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd4 : (Nat.gcd q (4 * m) : ℤ) = 1 :=
      Int.eq_one_of_dvd_one (by positivity) hd3
    exact_mod_cast hd4
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (m : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (m : ℤ)) = ((4 * m : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm, ?_⟩
  · rw [one_pow, mul_one]
    exact hdvd
  · push_cast
    exact hq3

private theorem squarefree_rep {m : ℕ} (hm : 0 < m) (hs : Squarefree m) (hm3 : ¬3 ∣ m) :
    ∃ a b c : ℤ, a^2+b^2+3*c^2 = (m : ℤ) := by
  obtain ⟨q, B, h', hqp, hq4, hch, hmt, hcm, hc3⟩ := exists_data_I m hm hm3 hs
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hqp.pos
  obtain ⟨x, y, z, hn, hl⟩ := exists_point_I hm (t := 1) hc hch
  obtain ⟨R, X, Y, h⟩ := core_I hm hs hm3 hqp hq4 rfl hch hmt hcm hc3 hn hl
  exact descent_I h

private theorem squares_mod_four (a : ℤ) : a^2%4 = a%2 := by
  have h : a = 2*(a/2) + a%2 := by omega
  have e : a^2 = 4*((a/2)^2 + (a/2)*(a%2)) + (a%2)^2 := by
    conv_lhs => rw [h]
    ring
  rw [e]
  have hl : 0 ≤ a%2 := by omega
  have hr : a%2 < 2 := by omega
  interval_cases a%2 <;> simp [Int.add_emod]

private theorem ordinary (d : ℕ) (h4 : d%4 = 3) (h3 : ¬3 ∣ d) :
    ∃ a b c : ℕ, 2*a^2+2*b^2+3*c^2 = d := by
  obtain ⟨m, k, h, hs⟩ := Nat.sq_mul_squarefree d
  have hm3 : ¬3 ∣ m := fun e => h3 (h ▸ e.mul_left _)
  have hm : 0 < m := by
    by_contra! h0
    have : m = 0 := by omega
    simp [this] at h
    omega
  obtain ⟨x,y,z,he⟩ := squarefree_rep hm hs hm3
  let u := (k : ℤ)*x
  let v := (k : ℤ)*y
  let w := (k : ℤ)*z
  have hw : u^2+v^2+3*w^2 = (d : ℤ) := by
    have hk : (k : ℤ)^2*m = (d : ℤ) := by exact_mod_cast h
    dsimp only [u,v,w]
    linear_combination (k : ℤ)^2 * he + hk
  have d4 : (d : ℤ)%4 = 3 := by exact_mod_cast h4
  have hu := squares_mod_four u
  have hv := squares_mod_four v
  have hz := squares_mod_four w
  have h₁ : 2*((u+v)/2) = u+v := by omega
  have h₂ : 2*((u-v)/2) = u-v := by omega
  have hrep : 2*((u+v)/2)^2 + 2*((u-v)/2)^2 + 3*w^2 = (d:ℤ) := by
    nlinarith only [hw, congrArg (fun a : ℤ => a^2) h₁, congrArg (fun a : ℤ => a^2) h₂]
  refine ⟨((u+v)/2).natAbs, ((u-v)/2).natAbs, w.natAbs, ?_⟩
  have habs (a : ℤ) : (a.natAbs : ℤ)^2 = a^2 := by simp
  exact_mod_cast (show 2*((((u+v)/2).natAbs : ℕ):ℤ)^2 +
    2*((((u-v)/2).natAbs : ℕ):ℤ)^2 + 3*((w.natAbs : ℕ):ℤ)^2 = d by simpa only [habs] using hrep)

end OMA.PolygonalOrdinary

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2_H1_R2.H2 := by
  intro d _ h24 _ _
  exact OMA.PolygonalOrdinary.ordinary d (by omega) (by omega)
