import OMAReductions.R_OeisA253187_conjecture_2_R2_H2_R1
import Mathlib

/-!
# Dickson's ternary form on the progression 24n + 7

The squarefree representation by R² + 3X² + 3Y² below adapts the second
case of Kenta Kitamura's construction in §§34–35 of
`Submission/ConwayFifteen.lean`, revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c
of https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen .
Copyright 2026 Kenta Kitamura, licensed under the Apache License, Version 2.0.
The source project includes benchmark scaffolding copyright 2026 Lean FRO, LLC.
The imported reduction by @AlbertYe2 already supplies the binary-form lemmas.
-/

namespace OMA.DicksonPolygonal

open Matrix Ankeny MeasureTheory
open scoped NumberTheorySymbols

private def formPsi (c b h' x y : ℤ) : ℤ := c*x^2 + 2*b*x*y + h'*y^2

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

private def formR2 (u c b t x y z : ℤ) : ℤ := t * (c * x + b * y) + 2 * u * z

private def formQ2 (u c b h' t x y z : ℤ) : ℤ :=
  formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y

private theorem formQ2_pos {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u) {x y z : ℤ}
    (hxyz : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < formQ2 u c b h' t x y z := by
  have h4 : (0 : ℤ) < 4 * u := by linarith
  by_cases hxy : x = 0 ∧ y = 0
  · obtain ⟨rfl, rfl⟩ := hxy
    have hz : z ≠ 0 := fun hz => hxyz ⟨rfl, rfl, hz⟩
    have hQ : formQ2 u c b h' t 0 0 z = (2 * u * z) ^ 2 := by
      unfold formQ2 formR2 formPsi
      ring
    rw [hQ]
    have hmz : 2 * u * z ≠ 0 := mul_ne_zero (by positivity) hz
    rcases lt_or_gt_of_ne hmz with h' | h' <;> nlinarith
  · have hxy' : x ≠ 0 ∨ y ≠ 0 := by tauto
    have h1 : 0 < formPsi c b h' x y := formPsi_pos hc h4 hch hxy'
    have h2 := sq_nonneg (formR2 u c b t x y z)
    unfold formQ2
    linarith

private theorem mu_dvd_formQ2 {u c b h' t : ℤ} (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u)) (x y z : ℤ) :
    4 * u ∣ formQ2 u c b h' t x y z := by
  obtain ⟨k, hk⟩ := hut
  have hdvd : 4 * u ∣ c * formQ2 u c b h' t x y z := by
    refine ⟨k * (c * x + b * y) ^ 2 + c * t * (c * x + b * y) * z
      + c * u * z ^ 2 + 3 * y ^ 2, ?_⟩
    unfold formQ2 formR2 formPsi
    linear_combination ((c * x + b * y) ^ 2) * hk + 3 * y ^ 2 * hch
  exact hcu.symm.dvd_of_dvd_mul_left hdvd

private theorem eq_mu_or_two_mu {μ v : ℤ} (hμ : 0 < μ) (hv : μ ∣ v)
    (h0 : 0 < v) (h2 : 2 * v < 5 * μ) : v = μ ∨ v = 2 * μ := by
  obtain ⟨k, rfl⟩ := hv
  have h1 : 1 ≤ k := by nlinarith
  have hk2 : k < 3 := by nlinarith
  interval_cases k
  · exact Or.inl (by ring)
  · exact Or.inr (by ring)

private lemma zmod3_no_sq_eq_two : ∀ a : ZMod 3, a ^ 2 ≠ 2 := by decide

private theorem formQ2_ne_eight_mul {u c b h' t : ℤ}
    (hu3 : ((u : ℤ) : ZMod 3) = 1) (x y z : ℤ) :
    formQ2 u c b h' t x y z ≠ 8 * u := by
  intro hQ
  have hkey : formR2 u c b t x y z ^ 2 + 3 * formPsi c b h' x y = 8 * u := hQ
  have hcast := congrArg (fun w : ℤ => (w : ZMod 3)) hkey
  push_cast at hcast
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, add_zero] at hcast
  rw [hu3] at hcast
  have h8 : (8 : ZMod 3) * 1 = 2 := by decide
  rw [h8] at hcast
  exact zmod3_no_sq_eq_two _ hcast

private theorem formQ2_eq_mu {u c b h' t : ℤ} (hc : 0 < c) (hu : 0 < u)
    (hch : c * h' = b ^ 2 + 4 * u)
    (hut : 4 * u ∣ c * t ^ 2 + 3) (hcu : IsCoprime c (4 * u))
    (hu3 : ((u : ℤ) : ZMod 3) = 1)
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : 2 * formQ2 u c b h' t x y z < 5 * (4 * u)) :
    formQ2 u c b h' t x y z = 4 * u := by
  have hμ : (0 : ℤ) < 4 * u := by linarith
  rcases eq_mu_or_two_mu hμ (mu_dvd_formQ2 hch hut hcu x y z)
    (formQ2_pos hc hu hch (t := t) hne) hlt with h | h
  · exact h
  · exfalso
    exact formQ2_ne_eight_mul hu3 x y z (by linarith [h])

private theorem descent_II_oo {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u)
    (hR : Odd R) (hX : Odd X) (hY : Even Y) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  obtain ⟨t, rfl⟩ := hY
  obtain ⟨a, ha⟩ := hR
  obtain ⟨b, hb⟩ := hX
  rcases Int.even_or_odd (a + b) with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- `4 ∣ R − X`, write `R = X + 4k`
    have hk : R = X + 4 * (a - j) := by omega
    refine ⟨X + (a - j), a - j, t, ?_⟩
    have h4 : 4 * ((X + (a - j)) ^ 2 + 3 * (a - j) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R + X + 4 * (a - j)) * hk
    omega
  · -- `4 ∣ R + X`, write `R = 4k − X`
    have hk : R = 4 * (j + 1) - X := by omega
    refine ⟨X - (j + 1), j + 1, t, ?_⟩
    have h4 : 4 * ((X - (j + 1)) ^ 2 + 3 * (j + 1) ^ 2 + 3 * t ^ 2) = 4 * u := by
      linear_combination h - (R - X + 4 * (j + 1)) * hk
    omega

private theorem descent_II {u R X Y : ℤ} (h : R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * u) :
    ∃ a b c : ℤ, a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 = u := by
  rcases Int.even_or_odd R with ⟨r, rfl⟩ | hR
  · rcases Int.even_or_odd X with ⟨s, rfl⟩ | ⟨s, hs⟩
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · refine ⟨r, s, t, ?_⟩
        have h4 : 4 * (r ^ 2 + 3 * s ^ 2 + 3 * t ^ 2) = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + 12 * s ^ 2 + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
    · subst hs
      rcases Int.even_or_odd Y with ⟨t, rfl⟩ | ⟨t, ht⟩
      · exfalso
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3) + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exfalso
        subst ht
        have hexp : 4 * r ^ 2 + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega
  · rcases Int.even_or_odd X with ⟨s, hs⟩ | hX
    · rcases Int.even_or_odd Y with ⟨t, rfl⟩ | hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        subst hs
        have hexp : (4 * r ^ 2 + 4 * r + 1) + 12 * s ^ 2 + 12 * t ^ 2 = 4 * u := by
          linear_combination h
        omega
      · exact descent_II_oo (by linear_combination h) hR hY ⟨s, hs⟩
    · rcases Int.even_or_odd Y with hY | ⟨t, ht⟩
      · exact descent_II_oo h hR hX hY
      · exfalso
        obtain ⟨r, rfl⟩ := hR
        obtain ⟨s, rfl⟩ := hX
        subst ht
        have hexp : (4 * r ^ 2 + 4 * r + 1) + (12 * s ^ 2 + 12 * s + 3)
            + (12 * t ^ 2 + 12 * t + 3) = 4 * u := by
          linear_combination h
        omega

private theorem core_II {u : ℕ} (hu : 0 < u) (hsf : Squarefree u) (hu3 : u % 3 = 1)
    {q : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    {c b h' t : ℤ} (hcq : c = (q : ℤ))
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ))
    (hut : 4 * (u : ℤ) ∣ c * t ^ 2 + 3)
    (hcu : IsCoprime c (4 * (u : ℤ)))
    {x y z : ℤ} (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (hlt : formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ)) :
    ∃ R X Y : ℤ, R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = 4 * (u : ℤ) := by
  have huZ : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  have hc : 0 < c := by
    rw [hcq]
    exact_mod_cast hq.pos
  have hu3Z : (((u : ℕ) : ℤ) : ZMod 3) = 1 := by
    have h1 : ((u : ℕ) : ZMod 3) = ((u % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod u 3).symm
    rw [hu3] at h1
    push_cast at h1 ⊢
    rw [h1]
  have hQm : formQ2 (u : ℤ) c b h' t x y z = 4 * (u : ℤ) :=
    formQ2_eq_mu hc huZ hch hut hcu hu3Z hne (by linarith)
  set v : ℤ := formPsi c b h' x y with hvd
  set R₁ : ℤ := formR2 (u : ℤ) c b t x y z with hRd
  have hv : R₁ ^ 2 + 3 * v = 4 * (u : ℤ) := by rw [hRd, hvd]; exact hQm
  have hcpsi : c * v = (c * x + b * y) ^ 2 + 4 * (u : ℤ) * y ^ 2 := by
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
    by_cases hpu : p ∣ u
    · -- impossible branch
      exfalso
      have hp3 : p ≠ 3 := by
        rintro rfl
        obtain ⟨k, hk⟩ := hpu
        omega
      have hpuZ : ((p : ℕ) : ℤ) ∣ (u : ℤ) := Int.natCast_dvd_natCast.mpr hpu
      have hpR : ((p : ℕ) : ℤ) ∣ R₁ := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hRe : R₁ ^ 2 = 4 * (u : ℤ) - 3 * v := by rw [← hv]; ring
        rw [hRe]
        exact dvd_sub (Dvd.dvd.mul_left hpuZ 4) (Dvd.dvd.mul_left hpvZ 3)
      have hpA : ((p : ℕ) : ℤ) ∣ (c * x + b * y) := by
        refine hppZ.dvd_of_dvd_pow (n := 2) ?_
        have hAe : (c * x + b * y) ^ 2 = c * v - 4 * (u : ℤ) * y ^ 2 := by
          rw [hcpsi]; ring
        rw [hAe]
        exact dvd_sub (Dvd.dvd.mul_left hpvZ c)
          ((hpuZ.mul_left 4).mul_right (y ^ 2))
      obtain ⟨u₁, hu₁⟩ := hpu
      have hpu₁ : ¬ p ∣ u₁ := by
        rintro ⟨k, hk⟩
        have hunit := Nat.isUnit_iff.mp (hsf p ⟨k, by rw [hu₁, hk]; ring⟩)
        have h2le := hpp.two_le
        omega
      obtain ⟨R', hR'⟩ := hpR
      obtain ⟨A', hA'⟩ := hpA
      have huZcast : (u : ℤ) = ((p : ℕ) : ℤ) * ((u₁ : ℕ) : ℤ) := by
        exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) hu₁
      have hpne : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      have hcancel : 4 * ((u₁ : ℕ) : ℤ) * (c - 3 * y ^ 2)
          = ((p : ℕ) : ℤ) * (c * R' ^ 2 + 3 * A' ^ 2) := by
        refine mul_left_cancel₀ hpne ?_
        linear_combination (-c) * hv + 3 * hcpsi
          + (c * (R₁ + ((p : ℕ) : ℤ) * R')) * hR'
          + (3 * ((c * x + b * y) + ((p : ℕ) : ℤ) * A')) * hA'
          + (-(4 * c - 12 * y ^ 2)) * huZcast
      have hdvd2 : ((p : ℕ) : ℤ) ∣ (c - 3 * y ^ 2) := by
        rcases hppZ.dvd_mul.mp ⟨c * R' ^ 2 + 3 * A' ^ 2, hcancel⟩ with h | h
        · rcases hppZ.dvd_mul.mp h with h4 | hu₁'
          · exfalso
            have h4' : p ∣ 4 := by exact_mod_cast h4
            have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
              (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
          · exact absurd (Int.natCast_dvd_natCast.mp hu₁') hpu₁
        · exact h
      have hsq3c : IsSquare ((3 * c : ℤ) : ZMod p) := by
        have h0 : ((c - 3 * y ^ 2 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd2
        push_cast at h0 ⊢
        exact ⟨3 * ((y : ℤ) : ZMod p), by linear_combination 3 * h0⟩
      have hsqn3c : IsSquare ((-(3 * c) : ℤ) : ZMod p) := by
        have hpd : ((p : ℕ) : ℤ) ∣ c * t ^ 2 + 3 :=
          dvd_trans (Dvd.dvd.mul_left hpuZ 4) hut
        have h0 : ((c * t ^ 2 + 3 : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpd
        push_cast at h0 ⊢
        exact ⟨((c : ℤ) : ZMod p) * ((t : ℤ) : ZMod p),
          by linear_combination (-((c : ℤ) : ZMod p)) * h0⟩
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
    · -- descent branch (includes `p = 3`, since `3 ∤ 4u`)
      have hmp0 : ((4 * u : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have hd : p ∣ 4 * u := (CharP.cast_eq_zero_iff (ZMod p) p _).mp h0
        rcases (Nat.Prime.dvd_mul hpp).mp hd with h4 | hu'
        · have h2' : p ∣ 2 := hpp.dvd_of_dvd_pow
            (n := 2) (by rwa [show (2 : ℕ) ^ 2 = 4 by norm_num])
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp (by decide)).mp h2')
        · exact hpu hu'
      have hnsm : ¬ IsSquare (-((4 * u : ℕ)) : ZMod p) := by
        intro hsq
        have hveq : ((v : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpvZ
        have hsqm : IsSquare (((4 * u : ℕ)) : ZMod p) := by
          have hcast := congrArg (fun w : ℤ => (w : ZMod p)) hv
          push_cast at hcast
          refine ⟨((R₁ : ℤ) : ZMod p), ?_⟩
          push_cast
          linear_combination -hcast + 3 * hveq
        have hone : IsSquare (-1 : ZMod p) := by
          have hmul := hsq.mul hsqm.inv
          have he : (-((4 * u : ℕ)) : ZMod p) * (((4 * u : ℕ)) : ZMod p)⁻¹ = -1 := by
            field_simp
          rwa [he] at hmul
        rw [ZMod.exists_sq_eq_neg_one_iff] at hone
        exact hone hp43
      have hcN : ((c.natAbs : ℕ) : ℤ) = c := Int.natAbs_of_nonneg hc.le
      have hEqN : c.natAbs * v.toNat
          = (c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 := by
        have hcast : ((c.natAbs * v.toNat : ℕ) : ℤ)
            = (((c * x + b * y).natAbs ^ 2 + (4 * u) * y.natAbs ^ 2 : ℕ) : ℤ) := by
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
        (c.natAbs * v.toNat) (c * x + b * y).natAbs y.natAbs hEqN hprod0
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

private theorem exists_prime_II (u : ℕ) (hu : 0 < u) (hu3 : ¬ 3 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ 4 * u < q ∧ ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
  have : NeZero (4 * u) := ⟨by positivity⟩
  have hcop3 : Nat.Coprime 3 (4 * u) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro hd
    rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
    · revert h4; decide
    · exact hu3 hu'
  have h3u : IsUnit ((3 : ℕ) : ZMod (4 * u)) :=
    (ZMod.isUnit_iff_coprime 3 (4 * u)).mpr hcop3
  set α : ZMod (4 * u) := -(((3 : ℕ) : ZMod (4 * u))) with hα
  have hunitα : IsUnit α := by
    rw [hα]
    exact h3u.neg
  obtain ⟨q, hqgt, hqp, hqeq⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunitα (4 * u)
  have hq4u : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
    have h2 : (((q : ℤ) + 3 : ℤ) : ZMod (4 * u)) = 0 := by
      push_cast
      rw [hqeq, hα]
      push_cast
      ring
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * u)).mp h2
  exact ⟨q, hqp, hqgt, hq4u⟩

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

private theorem jacobi_chain_II {u q : ℕ} (_hu : 0 < u) (hu3 : u % 3 = 1) (hsf : Squarefree u)
    (hq2 : q % 2 = 1)
    (hdvd : ((4 * u : ℕ) : ℤ) ∣ (q : ℤ) + 3) :
    J((-(4 * ((u : ℕ) : ℤ))) | q) = 1 := by
  have hoddq : Odd q := Nat.odd_iff.mpr hq2
  have h3u : ¬ 3 ∣ u := by omega
  have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
    dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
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
  have hsplit : J((-(4 * ((u : ℕ) : ℤ))) | q)
      = J((-1 : ℤ) | q) * (J((4 : ℤ) | q) * J(((u : ℕ) : ℤ) | q)) := by
    rw [show (-(4 * ((u : ℕ) : ℤ))) = (-1) * (4 * ((u : ℕ) : ℤ)) by ring,
      jacobiSym.mul_left, jacobiSym.mul_left]
  -- `q ≡ −3 (mod w)` gives `J(q|w) = J(−3|w) = J(−1|w)·J(3|w)` for `w ∣ 4u`
  have neg3trick : ∀ w : ℕ, w % 2 = 1 → ((w : ℕ) : ℤ) ∣ (q : ℤ) + 3 →
      J(((q : ℕ) : ℤ) | w) = J((-1 : ℤ) | w) * J((3 : ℤ) | w) := by
    intro w hw2 hwdvd
    have hmodeq : ((q : ℕ) : ℤ) ≡ (-3 : ℤ) [ZMOD (w : ℕ)] :=
      Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by
        rw [show ((q : ℕ) : ℤ) - (-3) = (q : ℤ) + 3 by ring]
        exact hwdvd))
    have h1 : J(((q : ℕ) : ℤ) | w) = J((-3 : ℤ) | w) := jacobiSym.mod_left' hmodeq
    rw [h1, show (-3 : ℤ) = (-1) * 3 by ring, jacobiSym.mul_left]
  rcases Nat.even_or_odd u with hue | huo
  · -- even case: u = 2 u₀
    obtain ⟨u₀, hu₀⟩ := hue
    have hu₀' : u = 2 * u₀ := by omega
    have h4u : ¬ 4 ∣ u := by
      rintro ⟨k, hk⟩
      have := Nat.isUnit_iff.mp (hsf 2 ⟨k, by omega⟩)
      omega
    have hu₀2 : u₀ % 2 = 1 := by omega
    have hoddu₀ : Odd u₀ := Nat.odd_iff.mpr hu₀2
    have h3u₀ : ¬ 3 ∣ u₀ := fun h => h3u (hu₀' ▸ h.mul_left 2)
    have hu₀3 : u₀ % 3 = 2 := by omega
    have h8dvd : (8 : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(u₀ : ℤ), by push_cast; rw [hu₀']; push_cast; ring⟩
    have hq8 : q % 8 = 5 := by omega
    have e2 : J((2 : ℤ) | q) = -1 := by
      rw [jacobiSym.at_two hoddq, ZMod.χ₈_nat_eq_if_mod_eight]
      simp [hq2, hq8]
    have e23 : J((2 : ℤ) | 3) = -1 := by
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    have hu₀dvd : ((u₀ : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4 * 2, by push_cast; rw [hu₀']; push_cast; ring⟩
    have husplit : J(((u : ℕ) : ℤ) | q) = J((2 : ℤ) | q) * J(((u₀ : ℕ) : ℤ) | q) := by
      rw [← jacobiSym.mul_left]
      have : ((u : ℕ) : ℤ) = 2 * ((u₀ : ℕ) : ℤ) := by
        rw [hu₀']; push_cast; ring
      rw [this]
    have hrecq : J(((u₀ : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u₀) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hoddu₀).symm
    have hqu₀ := neg3trick u₀ hu₀2 hu₀dvd
    have haux := jacobi_aux hu₀2 h3u₀
    -- J(u₀|3) = J(2|3) = −1  (u₀ ≡ 2 mod 3)
    have hu₀m3 : ((u₀ : ℕ) : ℤ) % 3 = (2 : ℤ) % 3 := by omega
    have hu₀3J : J(((u₀ : ℕ) : ℤ) | 3) = -1 := by
      rw [jacobiSym.mod_left' hu₀m3]
      exact e23
    rw [hsplit, e1, e4, husplit, e2, hrecq, hqu₀]
    have haux' := haux
    rw [hu₀3J] at haux'
    linear_combination haux'
  · -- odd case
    have hu2 : u % 2 = 1 := Nat.odd_iff.mp huo
    have hudvd : ((u : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      refine dvd_trans ?_ hdvd
      exact ⟨4, by push_cast; ring⟩
    have hrecq : J(((u : ℕ) : ℤ) | q) = J(((q : ℕ) : ℤ) | u) :=
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 huo).symm
    have hqu := neg3trick u hu2 hudvd
    have haux := jacobi_aux hu2 h3u
    -- J(u|3) = J(1|3) = 1  (u ≡ 1 mod 3)
    have hum3 : ((u : ℕ) : ℤ) % 3 = (1 : ℤ) % 3 := by omega
    have hu3J : J(((u : ℕ) : ℤ) | 3) = 1 := by
      rw [jacobiSym.mod_left' hum3]
      exact jacobiSym.one_left 3
    rw [hsplit, e1, e4, hrecq, hqu]
    have haux' := haux
    rw [hu3J, mul_one] at haux'
    linear_combination haux'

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

private noncomputable def matM2 (u c b t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t * c, t * b, 2 * u;
     Real.sqrt (3 * c), Real.sqrt 3 * b / Real.sqrt c, 0;
     0, Real.sqrt (12 * u / c), 0]

private lemma matM2_entries (u c b t : ℝ) (w : Fin 3 → ℝ) :
    (matM2 u c b t).mulVec w 0 = t * c * w 0 + t * b * w 1 + 2 * u * w 2
    ∧ (matM2 u c b t).mulVec w 1
        = Real.sqrt (3 * c) * w 0 + Real.sqrt 3 * b / Real.sqrt c * w 1
    ∧ (matM2 u c b t).mulVec w 2 = Real.sqrt (12 * u / c) * w 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [matM2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matM2_det {u c b t : ℝ} (hc : 0 < c) :
    (matM2 u c b t).det = 12 * (u * Real.sqrt u) := by
  have h1 : Real.sqrt (3 * c) * Real.sqrt (12 * u / c) = 6 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by positivity : (0:ℝ) ≤ 3 * c),
      show (3 * c) * (12 * u / c) = 36 * u * (c / c) by ring,
      div_self hc.ne', mul_one,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt 36 = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 6)]]
  rw [matM2, Matrix.det_fin_three]
  simp only [Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_fin_const,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  linear_combination (2 * u) * h1

private lemma matM2_normsq {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) (w : Fin 3 → ℝ) :
    ((matM2 u c b t).mulVec w 0) ^ 2 + ((matM2 u c b t).mulVec w 1) ^ 2
      + ((matM2 u c b t).mulVec w 2) ^ 2
      = (t * (c * w 0 + b * w 1) + 2 * u * w 2) ^ 2
        + 3 * (c * w 0 ^ 2 + 2 * b * w 0 * w 1 + h' * w 1 ^ 2) := by
  obtain ⟨e0, e1, e2⟩ := matM2_entries u c b t w
  rw [e0, e1, e2]
  set sc : ℝ := Real.sqrt c with hscdef
  set s3 : ℝ := Real.sqrt 3 with hs3def
  set s3c : ℝ := Real.sqrt (3 * c) with hs3cdef
  set v : ℝ := Real.sqrt (12 * u / c) with hvdef
  have hscpos : 0 < sc := Real.sqrt_pos.mpr hc
  have hscne : sc ≠ 0 := hscpos.ne'
  have hsc : sc * sc = c := Real.mul_self_sqrt hc.le
  have hs3 : s3 * s3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3c : s3c = s3 * sc := by
    rw [hs3cdef, hs3def, hscdef, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]
  have hv : v * v * c = 12 * u := by
    rw [hvdef, Real.mul_self_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hc.ne'
  have hbs : s3 * b / sc = s3 * b * sc / c := by
    rw [div_eq_div_iff hscne hc.ne']
    linear_combination (-(s3 * b)) * hsc
  rw [hs3c, hbs]
  field_simp
  ring_nf
  linear_combination (w 1 ^ 2 * c) * hv
    + ((c * w 0 + b * w 1) ^ 2 * c) * hs3
    + ((c * w 0 + b * w 1) ^ 2 * s3 * s3) * hsc
    + (-(3 * c * w 1 ^ 2)) * hch

private theorem exists_point_II_real {u c b h' t : ℝ} (hu : 0 < u) (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * u) :
    ∃ n : Fin 3 → ℤ, ¬(n 0 = 0 ∧ n 1 = 0 ∧ n 2 = 0) ∧
      (t * (c * (n 0 : ℝ) + b * (n 1 : ℝ)) + 2 * u * (n 2 : ℝ)) ^ 2
        + 3 * (c * (n 0 : ℝ) ^ 2 + 2 * b * (n 0 : ℝ) * (n 1 : ℝ)
            + h' * (n 1 : ℝ) ^ 2) < 10 * u := by
  have hdet : LinearMap.det (Matrix.toLin' (matM2 u c b t)) = 12 * (u * Real.sqrt u) := by
    rw [LinearMap.det_toLin']
    exact matM2_det hc
  have hdetpos : (0 : ℝ) < 12 * (u * Real.sqrt u) := by
    have := Real.sqrt_pos.mpr hu
    positivity
  obtain ⟨v, hv0, hvlt⟩ := exists_int_point_of_det (M := matM2 u c b t)
    (lam := 10 * u) (by linarith)
    (by rw [hdet]; exact hdetpos.ne')
    (by rw [hdet, abs_of_pos hdetpos]; exact volume_const_113 hu)
  refine ⟨v, hv0, ?_⟩
  have := hvlt
  rwa [matM2_normsq hu hc hch] at this

private theorem exists_point_II {u : ℕ} (hu : 0 < u) {c b h' t : ℤ} (hc : 0 < c)
    (hch : c * h' = b ^ 2 + 4 * (u : ℤ)) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      formQ2 (u : ℤ) c b h' t x y z < 10 * (u : ℤ) := by
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hchR : (c : ℝ) * (h' : ℝ) = (b : ℝ) ^ 2 + 4 * (u : ℝ) := by exact_mod_cast hch
  obtain ⟨n, hn0, hnlt⟩ := exists_point_II_real (t := (t : ℝ)) huR hcR hchR
  refine ⟨n 0, n 1, n 2, hn0, ?_⟩
  have hcast : ((formQ2 (u : ℤ) c b h' t (n 0) (n 1) (n 2) : ℤ) : ℝ)
      < ((10 * (u : ℤ) : ℤ) : ℝ) := by
    unfold formQ2 formR2 formPsi
    push_cast
    ring_nf
    ring_nf at hnlt
    linarith
  exact_mod_cast hcast

private theorem exists_data_II (u : ℕ) (hu : 0 < u) (hu3 : u % 3 = 1) (hsf : Squarefree u) :
    ∃ (q : ℕ) (b h' : ℤ), q.Prime ∧ q % 4 = 1 ∧
      ((q : ℤ)) * h' = b ^ 2 + 4 * (u : ℤ) ∧
      (4 * (u : ℤ) ∣ (q : ℤ) * 1 ^ 2 + 3) ∧
      IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
  have h3u : ¬ 3 ∣ u := by omega
  obtain ⟨q, hqp, hqgt, hdvd⟩ := exists_prime_II u hu h3u
  have : Fact q.Prime := ⟨hqp⟩
  have hq2 : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
  have hJ := jacobi_chain_II hu hu3 hsf hq2 hdvd
  have hsq : IsSquare ((-(4 * ((u : ℕ) : ℤ)) : ℤ) : ZMod q) :=
    ZMod.isSquare_of_jacobiSym_eq_one hJ
  obtain ⟨r, hr⟩ := hsq
  have hb₀ : (q : ℤ) ∣ ((r.val : ℤ)) ^ 2 + 4 * (u : ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp ?_
    push_cast at hr ⊢
    rw [ZMod.natCast_rightInverse r]
    linear_combination -hr
  obtain ⟨h', hh'⟩ := hb₀
  have hcop : Nat.Coprime q (4 * u) := by
    have hd1 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q (4 * u))) hdvd
    have hd2 : (Nat.gcd q (4 * u) : ℤ) ∣ (q : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q (4 * u))
    have hd3 : (Nat.gcd q (4 * u) : ℤ) ∣ 3 := by
      have hsub := dvd_sub hd1 hd2
      simpa using hsub
    have hd3' : Nat.gcd q (4 * u) ∣ 3 := by exact_mod_cast hd3
    have hcop3 : Nat.Coprime 3 (4 * u) := by
      refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
      intro hd
      rcases (Nat.Prime.dvd_mul (by decide)).mp hd with h4 | hu'
      · revert h4; decide
      · exact h3u hu'
    have hd1' : Nat.gcd q (4 * u) ∣ Nat.gcd 3 (4 * u) :=
      Nat.dvd_gcd hd3' (Nat.gcd_dvd_right q (4 * u))
    have hgcd1 : Nat.gcd 3 (4 * u) = 1 := hcop3
    rw [hgcd1] at hd1'
    exact Nat.dvd_one.mp hd1'
  have hcm : IsCoprime ((q : ℤ) : ℤ) (4 * (u : ℤ)) := by
    rw [Int.isCoprime_iff_gcd_eq_one,
      show (4 * (u : ℤ)) = ((4 * u : ℕ) : ℤ) by push_cast; ring,
      Int.gcd_natCast_natCast]
    exact hcop
  have hq4 : q % 4 = 1 := by
    have h4dvd : (4 : ℤ) ∣ (q : ℤ) + 3 :=
      dvd_trans ⟨(u : ℤ), by push_cast; ring⟩ hdvd
    omega
  refine ⟨q, (r.val : ℤ), h', hqp, hq4, by linarith [hh'], ?_, hcm⟩
  rw [one_pow, mul_one]
  exact hdvd

private theorem squarefree_rep {u : ℕ} (hu : 0 < u) (hs : Squarefree u) (h3 : u % 3 = 1) :
    ∃ R X Y : ℤ, R ^ 2 + 3 * X ^ 2 + 3 * Y ^ 2 = (u : ℤ) := by
  obtain ⟨q, b, h', hq, hq4, hch, hut, hcu⟩ := exists_data_II u hu h3 hs
  have hc : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq.pos
  obtain ⟨x, y, z, hn, hl⟩ := exists_point_II hu (t := 1) hc hch
  obtain ⟨R, X, Y, h⟩ := core_II hu hs h3 hq hq4 rfl hch hut hcu hn hl
  exact descent_II h


private theorem square_mod_eight (x : ℤ) :
    x^2 % 8 = if x%2 = 1 then 1 else if x%4 = 2 then 4 else 0 := by
  have hx : x = 4*(x/4)+x%4 := by omega
  have eq : x^2 = 8*(2*(x/4)^2+(x/4)*(x%4))+(x%4)^2 := by
    conv_lhs => rw [hx]
    ring
  rw [eq, show x%2 = x%4%2 by omega]
  have h : 0 ≤ x%4 := by omega
  have ht : x%4 < 4 := by omega
  interval_cases x%4 <;> simp [Int.add_emod]

private theorem odd_pair {v x y z : ℤ} (hx : x%2 = 1) (hy : y%2 = 1)
    (h : z^2 + 3*x^2 + 3*y^2 = v) :
    ∃ a b c : ℤ, v = 6*a^2 + 6*b^2 + c^2 := by
  refine ⟨(x+y)/2, (x-y)/2, z, ?_⟩
  have h₁ : 2*((x+y)/2) = x+y := by omega
  have h₂ : 2*((x-y)/2) = x-y := by omega
  nlinarith only [h, congrArg (fun t : ℤ => t^2) h₁, congrArg (fun t : ℤ => t^2) h₂]

private theorem change_even_pair {v x y z : ℤ} (hy : y%2 = 1) (hx : x%2 = 0)
    (hz : z%2 = 0) (hd : (z-x)%4 = 2) (h : z^2+3*x^2+3*y^2 = v) :
    ∃ a b c : ℤ, v = 6*a^2 + 6*b^2 + c^2 := by
  let u := (z+3*x)/2
  let t := (z-x)/2
  have hu : 2*u = z+3*x := by dsimp [u]; omega
  have ht : 2*t = z-x := by dsimp [t]; omega
  apply odd_pair (x := t) (y := y) (z := u) (by dsimp [t]; omega) hy
  nlinarith only [h, congrArg (fun j : ℤ => j^2) hu, congrArg (fun j : ℤ => j^2) ht]

private theorem convert_rep {v x y z : ℤ} (hv : v%8 = 7) (h : z^2+3*x^2+3*y^2 = v) :
    ∃ a b c : ℤ, v = 6*a^2 + 6*b^2 + c^2 := by
  have hclasses := congrArg (fun t : ℤ => t%8) h
  change (z^2+3*x^2+3*y^2)%8 = v%8 at hclasses
  rw [hv] at hclasses
  have hz := square_mod_eight z
  have hx := square_mod_eight x
  have hy := square_mod_eight y
  by_cases hxo : x%2 = 1
  · by_cases hyo : y%2 = 1
    · exact odd_pair hxo hyo h
    · apply change_even_pair (x := y) (y := x) (z := z) hxo (by omega)
      · split_ifs at hz hx hy <;> omega
      · split_ifs at hz hx hy <;> omega
      · linarith only [h]
  · apply change_even_pair (x := x) (y := y) (z := z)
    · split_ifs at hz hx hy <;> omega
    · omega
    · split_ifs at hz hx hy <;> omega
    · split_ifs at hz hx hy <;> omega
    · exact h

private theorem all_from_squarefree
    (core : ∀ {u : ℕ}, 0 < u → Squarefree u → u % 3 = 1 →
      ∃ R X Y : ℤ, R^2 + 3*X^2 + 3*Y^2 = (u : ℤ)) (n : ℕ) :
    ∃ x y z : ℤ, 24*(n : ℤ)+7 = 6*x^2+6*y^2+z^2 := by
  obtain ⟨u, k, h, hs⟩ := Nat.sq_mul_squarefree (24*n+7)
  have hu3 : u%3 = 1 := by
    have hc := congrArg (fun t : ℕ => (t : ZMod 3)) h
    push_cast at hc
    rw [show (24 : ZMod 3) = 0 by decide, zero_mul, zero_add,
      show (7 : ZMod 3) = 1 by decide] at hc
    have squares : ∀ a b : ZMod 3, a^2*b = 1 → b = 1 := by decide
    have e := congrArg ZMod.val (squares k u hc)
    rw [show (1 : ZMod 3).val = 1 by decide] at e
    simpa using e
  have hup : 0 < u := by
    by_contra! h0
    have : u = 0 := by omega
    simp [this] at h
  obtain ⟨R, X, Y, hp⟩ := core hup hs hu3
  apply convert_rep (x := (k:ℤ)*X) (y := (k:ℤ)*Y) (z := (k:ℤ)*R) (by omega)
  have he : (k:ℤ)^2 * (u:ℤ) = 24*(n:ℤ)+7 := by exact_mod_cast h
  linear_combination (k:ℤ)^2 * hp + he

end OMA.DicksonPolygonal

/-- Every natural number congruent to seven modulo twenty-four has Dickson's representation. -/
theorem OMA.solution : OMA.R_OeisA253187_conjecture_2_R2_H2_R1.H4 :=
  OMA.DicksonPolygonal.all_from_squarefree OMA.DicksonPolygonal.squarefree_rep
