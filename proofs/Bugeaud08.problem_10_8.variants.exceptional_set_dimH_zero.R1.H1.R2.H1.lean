import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.Real

-- Step Bugeaud08.problem_10_8.variants.exceptional_set_dimH_zero.R1.H1.R2.H1
-- Credit: @henry200803
/-!
S-arithmetic Mahler compactness for cone orbits in `SL(2, ℝ) × SL(2, ℚ_[p]) / SL(2, ℤ[1/p])`
(Einsiedler–Kleinbock, Compositio Math. 143 (2007), Proposition 2.3).
Right-multiplying by `diag(p^m, p^(-m))` in `SL(2, ℤ[1/p])` moves the `p`-adic coordinate to `1`
and reduces the claim to 2D Gauss–Lagrange reduction in `SL(2, ℤ)` together with compactness of
`SL(2, ℤ_[p])` and bounded boxes in `SL(2, ℝ)`.
-/

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

local instance (F : Type) [CommRing F] [TopologicalSpace F] : TopologicalSpace SL(2, F) :=
  inferInstanceAs (TopologicalSpace {M : Matrix (Fin 2) (Fin 2) F // M.det = 1})

namespace BugeaudMahler

def IsLocInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (d : ℕ), x = (a : ℚ) / (p : ℚ) ^ d

def HasShortLocVec (p : ℕ) (δ ξ : ℝ) : Prop :=
  ∃ (m : ℕ) (q b : ℚ) (r : ℝ), (q ≠ 0 ∨ b ≠ 0) ∧
    IsLocInt p q ∧ IsLocInt p b ∧ 1 ≤ r ∧
    |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧
    r * |(q : ℝ) * ξ - (b : ℝ)| < δ ∧
    (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ ∧
    (padicNorm p b : ℝ) < δ

abbrev OrbGroup (p : ℕ) [Fact p.Prime] := SL(2, ℝ) × SL(2, ℚ_[p])

noncomputable def diagLat (p : ℕ) [hp : Fact p.Prime] : Subgroup (OrbGroup p) := by
  let realEmbedding : Localization.Away (p : ℤ) →+* ℝ :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  let padicEmbedding : Localization.Away (p : ℤ) →+* ℚ_[p] :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using (show (p : ℚ_[p]) ≠ 0 from Nat.cast_ne_zero.mpr hp.out.ne_zero))
  exact ((map (n := Fin 2) realEmbedding).prod (map (n := Fin 2) padicEmbedding)).range

abbrev OrbSpace (p : ℕ) [Fact p.Prime] := OrbGroup p ⧸ diagLat p

noncomputable def orbPt (p : ℕ) [hp : Fact p.Prime] (ξ : ℝ) (m : ℕ)
    (r : ℝ) (hr : 1 ≤ r) : OrbSpace p := by
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpℝ : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpℚ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hpℝ)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hpℚ
  let u : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  exact QuotientGroup.mk (s := diagLat p)
    (diag2 tScale⁻¹ (inv_ne_zero htScale) * u, diag2 padicScale⁻¹ (inv_ne_zero hPadicScale))

/-! ### Part 1: Compactness of bounded real SL(2, ℝ) box and integral SL(2, ℤ_p) image -/

def realBoundedSet (B : ℝ) : Set SL(2, ℝ) :=
  {M : SL(2, ℝ) | ∀ i j, |(M : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ B}

lemma isClosed_det_eq_one (F : Type) [CommRing F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] :
    IsClosed {A : Matrix (Fin 2) (Fin 2) F | A.det = 1} := by
  have hset : {A : Matrix (Fin 2) (Fin 2) F | A.det = 1} =
      {A : Matrix (Fin 2) (Fin 2) F | A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1} := by
    ext A; simp [Matrix.det_fin_two]
  rw [hset]
  have c00 : Continuous fun A : Matrix (Fin 2) (Fin 2) F => A 0 0 :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have c11 : Continuous fun A : Matrix (Fin 2) (Fin 2) F => A 1 1 :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  have c01 : Continuous fun A : Matrix (Fin 2) (Fin 2) F => A 0 1 :=
    (continuous_apply (1 : Fin 2)).comp (continuous_apply (0 : Fin 2))
  have c10 : Continuous fun A : Matrix (Fin 2) (Fin 2) F => A 1 0 :=
    (continuous_apply (0 : Fin 2)).comp (continuous_apply (1 : Fin 2))
  exact isClosed_eq ((c00.mul c11).sub (c01.mul c10)) continuous_const

lemma isCompact_realBoundedSet (B : ℝ) : IsCompact (realBoundedSet B) := by
  let box : Set (Matrix (Fin 2) (Fin 2) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-B) B
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hdet : IsClosed {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1} := isClosed_det_eq_one ℝ
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := box ∩ {A | A.det = 1}
  have hS : IsCompact S := hbox.inter_right hdet
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : S → SL(2, ℝ) := fun x => ⟨x.1, x.2.2⟩
  have hf : Continuous f := by
    change Continuous (fun x : S => (⟨x.1, x.2.2⟩ : {A : Matrix (Fin 2) (Fin 2) ℝ // A.det = 1}))
    exact Continuous.subtype_mk continuous_subtype_val _
  have hrange : Set.range f = realBoundedSet B := by
    ext M
    constructor
    · rintro ⟨⟨A, hAbox, hAdet⟩, rfl⟩ i j
      exact abs_le.mpr (hAbox i trivial j trivial)
    · intro hM
      refine ⟨⟨(M : Matrix (Fin 2) (Fin 2) ℝ), fun i _ j _ => abs_le.mp (hM i j), M.2⟩, ?_⟩
      ext i j; rfl
  rw [← hrange]
  exact isCompact_range hf

def padicIntegralSet (p : ℕ) [Fact p.Prime] : Set SL(2, ℚ_[p]) :=
  Set.range (Matrix.SpecialLinearGroup.map (n := Fin 2) (PadicInt.Coe.ringHom (p := p)))

lemma isCompact_padicIntegralSet (p : ℕ) [Fact p.Prime] : IsCompact (padicIntegralSet p) := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have hdet : IsClosed {A : Matrix (Fin 2) (Fin 2) ℤ_[p] | A.det = 1} := isClosed_det_eq_one ℤ_[p]
  have hSL : IsCompact ({A : Matrix (Fin 2) (Fin 2) ℤ_[p] | A.det = 1}) := hdet.isCompact
  have : CompactSpace {A : Matrix (Fin 2) (Fin 2) ℤ_[p] // A.det = 1} :=
    isCompact_iff_compactSpace.mp hSL
  have : CompactSpace SL(2, ℤ_[p]) :=
    inferInstanceAs (CompactSpace {A : Matrix (Fin 2) (Fin 2) ℤ_[p] // A.det = 1})
  have hcont : Continuous (Matrix.SpecialLinearGroup.map (n := Fin 2) (PadicInt.Coe.ringHom (p := p))) := by
    let g : {A : Matrix (Fin 2) (Fin 2) ℤ_[p] // A.det = 1} →
        {A : Matrix (Fin 2) (Fin 2) ℚ_[p] // A.det = 1} :=
      Matrix.SpecialLinearGroup.map (n := Fin 2) (PadicInt.Coe.ringHom (p := p))
    change Continuous g
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous fun a : {A : Matrix (Fin 2) (Fin 2) ℤ_[p] // A.det = 1} =>
      ((a.1 i j : ℤ_[p]) : ℚ_[p])
    exact PadicInt.isOpenEmbedding_coe.continuous.comp
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  exact isCompact_range hcont

lemma int_map_mem_padicIntegralSet (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℚ_[p]) γ ∈ padicIntegralSet p := by
  refine ⟨Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℤ_[p]) γ, ?_⟩
  ext i j
  change (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ_[p]) : ℚ_[p]) =
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℚ_[p])
  exact PadicInt.coe_intCast _

/-! ### Part 2: 2D Gauss-Lagrange reduction in SL(2, ℤ) -/

def qForm (A : SL(2, ℝ)) (v : ℤ × ℤ) : ℝ :=
  ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (v.1 : ℝ) + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (v.2 : ℝ)) ^ 2 +
  ((A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * (v.1 : ℝ) + (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 * (v.2 : ℝ)) ^ 2

lemma sl2_det_fin_two {R : Type*} [CommRing R] (A : SL(2, R)) :
    (A : Matrix (Fin 2) (Fin 2) R) 0 0 * (A : Matrix (Fin 2) (Fin 2) R) 1 1 -
    (A : Matrix (Fin 2) (Fin 2) R) 0 1 * (A : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
  rw [← Matrix.det_fin_two, Matrix.SpecialLinearGroup.det_coe]

lemma coords_sq_le_mul_qForm (A : SL(2, ℝ)) (v : ℤ × ℤ) :
    let B : Matrix (Fin 2) (Fin 2) ℝ := A
    ((v.1 : ℝ) ^ 2 ≤ (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) * qForm A v) ∧
    ((v.2 : ℝ) ^ 2 ≤ (B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2) * qForm A v) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := sl2_det_fin_two A
  set y0 : ℝ := B 0 0 * (v.1 : ℝ) + B 0 1 * (v.2 : ℝ)
  set y1 : ℝ := B 1 0 * (v.1 : ℝ) + B 1 1 * (v.2 : ℝ)
  have hq : qForm A v = y0 ^ 2 + y1 ^ 2 := rfl
  have hu : (v.1 : ℝ) = B 1 1 * y0 - B 0 1 * y1 := by
    calc (v.1 : ℝ) = (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (v.1 : ℝ) := by rw [hdet, one_mul]
      _ = B 1 1 * y0 - B 0 1 * y1 := by dsimp [y0, y1]; ring
  have hw : (v.2 : ℝ) = -B 1 0 * y0 + B 0 0 * y1 := by
    calc (v.2 : ℝ) = (B 0 0 * B 1 1 - B 0 1 * B 1 0) * (v.2 : ℝ) := by rw [hdet, one_mul]
      _ = -B 1 0 * y0 + B 0 0 * y1 := by dsimp [y0, y1]; ring
  dsimp only
  rw [hq]
  constructor
  · rw [hu]
    have hcs : 0 ≤ (B 1 1 * y1 + B 0 1 * y0) ^ 2 := sq_nonneg _
    have hextra : 0 ≤ (B 0 0 ^ 2 + B 1 0 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by positivity
    nlinarith
  · rw [hw]
    have hcs : 0 ≤ (B 1 0 * y1 + B 0 0 * y0) ^ 2 := sq_nonneg _
    have hextra : 0 ≤ (B 0 1 ^ 2 + B 1 1 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by positivity
    nlinarith

lemma exists_shortest_vec (A : SL(2, ℝ)) :
    ∃ v₁ : ℤ × ℤ, v₁ ≠ (0, 0) ∧ ∀ v : ℤ × ℤ, v ≠ (0, 0) → qForm A v₁ ≤ qForm A v := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A
  let F2 : ℝ := B 0 0 ^ 2 + B 0 1 ^ 2 + B 1 0 ^ 2 + B 1 1 ^ 2
  have hF2_nonneg : 0 ≤ F2 := by positivity
  let R0 : ℝ := qForm A (1, 0)
  let mNat : ℕ := Nat.ceil (Real.sqrt (F2 * R0)) + 1
  let M : ℤ := mNat
  have hM1 : (1 : ℤ) ≤ M := by omega
  let S : Finset (ℤ × ℤ) := (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).erase (0, 0)
  have h10_mem : ((1 : ℤ), (0 : ℤ)) ∈ S := by
    rw [Finset.mem_erase]
    refine ⟨by decide, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hM1⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
  obtain ⟨v₁, hv₁S, hv₁min⟩ := Finset.exists_min_image S (qForm A) ⟨(1, 0), h10_mem⟩
  refine ⟨v₁, (Finset.mem_erase.mp hv₁S).1, fun v hv => ?_⟩
  by_cases hle : qForm A v ≤ R0
  · apply hv₁min v
    rw [Finset.mem_erase]
    refine ⟨hv, Finset.mem_product.mpr ?_⟩
    have hc := coords_sq_le_mul_qForm A v
    have h1 : (v.1 : ℝ) ^ 2 ≤ F2 * R0 := hc.1.trans (mul_le_mul_of_nonneg_left hle hF2_nonneg)
    have h2 : (v.2 : ℝ) ^ 2 ≤ F2 * R0 := hc.2.trans (mul_le_mul_of_nonneg_left hle hF2_nonneg)
    have hceil_le : (Nat.ceil (Real.sqrt (F2 * R0)) : ℝ) ≤ (M : ℝ) := by
      change (Nat.ceil (Real.sqrt (F2 * R0)) : ℝ) ≤ ((Nat.ceil (Real.sqrt (F2 * R0)) + 1 : ℕ) : ℝ)
      push_cast; linarith
    have habs1 : |(v.1 : ℝ)| ≤ M := by
      calc |(v.1 : ℝ)| = Real.sqrt ((v.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (F2 * R0) := Real.sqrt_le_sqrt h1
        _ ≤ (Nat.ceil (Real.sqrt (F2 * R0)) : ℝ) := Nat.le_ceil _
        _ ≤ M := hceil_le
    have habs2 : |(v.2 : ℝ)| ≤ M := by
      calc |(v.2 : ℝ)| = Real.sqrt ((v.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (F2 * R0) := Real.sqrt_le_sqrt h2
        _ ≤ (Nat.ceil (Real.sqrt (F2 * R0)) : ℝ) := Nat.le_ceil _
        _ ≤ M := hceil_le
    have hi1 : -M ≤ v.1 ∧ v.1 ≤ M := by
      have := abs_le.mp habs1
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hi2 : -M ≤ v.2 ∧ v.2 ≤ M := by
      have := abs_le.mp habs2
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    exact ⟨Finset.mem_Icc.mpr hi1, Finset.mem_Icc.mpr hi2⟩
  · exact (hv₁min (1, 0) h10_mem).trans (le_of_not_ge hle)

lemma dot_shift_identity {q d : ℝ} (hq : q ≠ 0) (tr : ℝ) :
    tr * q + d = q * (tr - (-d / q)) := by
  field_simp [hq]
  ring

lemma lagrange_col_bounds {y10 y11 y20 y21 ε : ℝ} (hε : 0 < ε)
    (hQ1_le_Q2 : y10 ^ 2 + y11 ^ 2 ≤ y20 ^ 2 + y21 ^ 2)
    (hε_le : ε ^ 2 ≤ y10 ^ 2 + y11 ^ 2)
    (hdot_abs : |y10 * y20 + y11 * y21| ≤ (1 / 2 : ℝ) * (y10 ^ 2 + y11 ^ 2))
    (hcross : y10 * y21 - y11 * y20 = 1) :
    y10 ^ 2 + y11 ^ 2 ≤ (2 / ε) ^ 2 ∧ y20 ^ 2 + y21 ^ 2 ≤ (2 / ε) ^ 2 := by
  have hlagrange : (y10 ^ 2 + y11 ^ 2) * (y20 ^ 2 + y21 ^ 2) - (y10 * y20 + y11 * y21) ^ 2 = 1 := by
    calc (y10 ^ 2 + y11 ^ 2) * (y20 ^ 2 + y21 ^ 2) - (y10 * y20 + y11 * y21) ^ 2
        = (y10 * y21 - y11 * y20) ^ 2 := by ring
      _ = 1 := by rw [hcross]; ring
  have hdot_sq : (y10 * y20 + y11 * y21) ^ 2 ≤ (1 / 4 : ℝ) * (y10 ^ 2 + y11 ^ 2) ^ 2 := by
    have h1 := abs_le.mp hdot_abs
    nlinarith
  have hprod_le : (y10 ^ 2 + y11 ^ 2) * (y20 ^ 2 + y21 ^ 2) ≤ 4 := by
    nlinarith
  have hQ2_bound : y20 ^ 2 + y21 ^ 2 ≤ (2 / ε) ^ 2 := by
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    nlinarith
  exact ⟨hQ1_le_Q2.trans hQ2_bound, hQ2_bound⟩

lemma exists_sl2z_bounded (A : SL(2, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hshort : ∀ v : ℤ × ℤ, v ≠ (0, 0) → ε ^ 2 ≤ qForm A v) :
    ∃ γ : SL(2, ℤ), A * Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ) γ ∈
      realBoundedSet (2 / ε) := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := A
  obtain ⟨v₁, hv₁ne, hv₁min⟩ := exists_shortest_vec A
  have hpos₁ : 0 < qForm A v₁ := (sq_pos_of_pos hε).trans_le (hshort v₁ hv₁ne)
  -- Show Int.gcd v₁.1 v₁.2 = 1
  have hd_ne : v₁.1.gcd v₁.2 ≠ 0 := by
    intro hd0
    have := Int.gcd_eq_zero_iff.mp hd0
    exact hv₁ne (Prod.ext this.1 this.2)
  have hd1 : v₁.1.gcd v₁.2 = 1 := by
    obtain ⟨u₀, hu₀⟩ := Int.gcd_dvd_left v₁.1 v₁.2
    obtain ⟨w₀, hw₀⟩ := Int.gcd_dvd_right v₁.1 v₁.2
    have hv₀ne : (u₀, w₀) ≠ (0, 0) := by
      intro h0
      rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
      simp at hu₀ hw₀
      exact hv₁ne (Prod.ext hu₀ hw₀)
    have hscale : qForm A v₁ = ((v₁.1.gcd v₁.2 : ℕ) : ℝ) ^ 2 * qForm A (u₀, w₀) := by
      dsimp [qForm]
      have e1 : (v₁.1 : ℝ) = ((v₁.1.gcd v₁.2 : ℕ) : ℝ) * (u₀ : ℝ) := by exact_mod_cast hu₀
      have e2 : (v₁.2 : ℝ) = ((v₁.1.gcd v₁.2 : ℕ) : ℝ) * (w₀ : ℝ) := by exact_mod_cast hw₀
      rw [e1, e2]; ring
    have hmin₀ : qForm A v₁ ≤ qForm A (u₀, w₀) := hv₁min (u₀, w₀) hv₀ne
    by_contra hne1
    have hd2 : (2 : ℝ) ≤ ((v₁.1.gcd v₁.2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ v₁.1.gcd v₁.2 by omega)
    have hsq4 : (4 : ℝ) ≤ ((v₁.1.gcd v₁.2 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- Bézout companion column
  have hbez : v₁.1 * Int.gcdA v₁.1 v₁.2 + v₁.2 * Int.gcdB v₁.1 v₁.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab v₁.1 v₁.2
    rw [hd1] at h
    simpa using h.symm
  let u₂' : ℤ := -Int.gcdB v₁.1 v₁.2
  let w₂' : ℤ := Int.gcdA v₁.1 v₁.2
  set y10 : ℝ := B 0 0 * (v₁.1 : ℝ) + B 0 1 * (v₁.2 : ℝ)
  set y11 : ℝ := B 1 0 * (v₁.1 : ℝ) + B 1 1 * (v₁.2 : ℝ)
  set z0 : ℝ := B 0 0 * (u₂' : ℝ) + B 0 1 * (w₂' : ℝ)
  set z1 : ℝ := B 1 0 * (u₂' : ℝ) + B 1 1 * (w₂' : ℝ)
  have hQ1 : qForm A v₁ = y10 ^ 2 + y11 ^ 2 := rfl
  have hpos_sum : 0 < y10 ^ 2 + y11 ^ 2 := hpos₁
  let t : ℤ := round (-(y10 * z0 + y11 * z1) / (y10 ^ 2 + y11 ^ 2))
  let u₂ : ℤ := u₂' + t * v₁.1
  let w₂ : ℤ := w₂' + t * v₁.2
  have hdet_int : v₁.1 * w₂ - v₁.2 * u₂ = 1 := by
    dsimp [u₂, w₂, u₂', w₂']
    linear_combination hbez
  let γ : SL(2, ℤ) := ⟨!![v₁.1, u₂; v₁.2, w₂], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination hdet_int⟩
  refine ⟨γ, ?_⟩
  have hv₂ne : (u₂, w₂) ≠ (0, 0) := by
    intro h0
    rcases Prod.mk.inj h0 with ⟨hu0, hw0⟩
    rw [hu0, hw0] at hdet_int
    norm_num at hdet_int
  set y20 : ℝ := B 0 0 * (u₂ : ℝ) + B 0 1 * (w₂ : ℝ)
  set y21 : ℝ := B 1 0 * (u₂ : ℝ) + B 1 1 * (w₂ : ℝ)
  have hy20 : y20 = z0 + (t : ℝ) * y10 := by dsimp [y20, z0, y10, u₂, w₂]; push_cast; ring
  have hy21 : y21 = z1 + (t : ℝ) * y11 := by dsimp [y21, z1, y11, u₂, w₂]; push_cast; ring
  have hround : |-(y10 * z0 + y11 * z1) / (y10 ^ 2 + y11 ^ 2) - (t : ℝ)| ≤ 1 / 2 :=
    abs_sub_round _
  have hdot_abs : |y10 * y20 + y11 * y21| ≤ (1 / 2 : ℝ) * (y10 ^ 2 + y11 ^ 2) := by
    have hrew : y10 * y20 + y11 * y21 =
        (y10 ^ 2 + y11 ^ 2) * ((t : ℝ) - (-(y10 * z0 + y11 * z1) / (y10 ^ 2 + y11 ^ 2))) := by
      calc y10 * y20 + y11 * y21
          = (t : ℝ) * (y10 ^ 2 + y11 ^ 2) + (y10 * z0 + y11 * z1) := by
            rw [hy20, hy21]; ring
        _ = (y10 ^ 2 + y11 ^ 2) * ((t : ℝ) - (-(y10 * z0 + y11 * z1) / (y10 ^ 2 + y11 ^ 2))) :=
            dot_shift_identity hpos_sum.ne' (t : ℝ)
    rw [hrew, abs_mul, abs_of_pos hpos_sum, abs_sub_comm]
    have hmul := mul_le_mul_of_nonneg_left hround hpos_sum.le
    linarith
  have hQ1_le_Q2 : y10 ^ 2 + y11 ^ 2 ≤ y20 ^ 2 + y21 ^ 2 := hv₁min (u₂, w₂) hv₂ne
  have hdetA : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := sl2_det_fin_two A
  have hdet_real : (v₁.1 : ℝ) * (w₂ : ℝ) - (v₁.2 : ℝ) * (u₂ : ℝ) = 1 := by
    exact_mod_cast hdet_int
  have hcross : y10 * y21 - y11 * y20 = 1 := by
    calc y10 * y21 - y11 * y20
        = (B 0 0 * B 1 1 - B 0 1 * B 1 0) *
          ((v₁.1 : ℝ) * (w₂ : ℝ) - (v₁.2 : ℝ) * (u₂ : ℝ)) := by
          dsimp [y10, y11, y20, y21]; ring
      _ = 1 := by rw [hdetA, hdet_real, mul_one]
  have hε_le : ε ^ 2 ≤ y10 ^ 2 + y11 ^ 2 := hshort v₁ hv₁ne
  obtain ⟨hQ1_bound, hQ2_bound⟩ :=
    lagrange_col_bounds hε hQ1_le_Q2 hε_le hdot_abs hcross
  have hBpos : 0 ≤ 2 / ε := by positivity
  have hmat : ((A * Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ) γ : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![y10, y20; y11, y21] := by
    have hγR : ((Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ) γ : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ) = !![(v₁.1 : ℝ), (u₂ : ℝ); (v₁.2 : ℝ), (w₂ : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [Matrix.SpecialLinearGroup.coe_mul, hγR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, y10, y11, y20, y21, Matrix.mul_apply, Fin.sum_univ_two]
  intro i j
  rw [hmat]
  have hsq_le : (!![y10, y20; y11, y21] i j) ^ 2 ≤ (2 / ε) ^ 2 := by
    fin_cases i <;> fin_cases j <;> simp
    · linarith [sq_nonneg y11]
    · linarith [sq_nonneg y21]
    · linarith [sq_nonneg y10]
    · linarith [sq_nonneg y20]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le hBpos)

/-! ### Part 3: Right-multiplying `orbPt` into `(realBoundedSet B, padicIntegralSet p)` -/

lemma norm_sq_ge_of_not_short (p : ℕ) [hp : Fact p.Prime] {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : ((p : ℝ) ^ k)⁻¹ < δ)
    {ξ : ℝ} (hnot : ¬ HasShortLocVec p δ ξ)
    (m : ℕ) {r : ℝ} (hr : 1 ≤ r) (v : ℤ × ℤ) (hv : v ≠ (0, 0)) :
    (δ / (p : ℝ) ^ k) ^ 2 ≤
      (r⁻¹ * (v.1 : ℝ)) ^ 2 + (r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)) ^ 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_q_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let q : ℚ := (p : ℚ) ^ (2 * m + k) * (v.1 : ℚ)
  let b : ℚ := (p : ℚ) ^ k * ((-v.2 : ℤ) : ℚ)
  have hnz : q ≠ 0 ∨ b ≠ 0 := by
    by_cases hv1 : v.1 = 0
    · right
      have hv2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext hv1 h2)
      exact mul_ne_zero (pow_ne_zero _ hp_q_ne) (by simp [hv2])
    · left
      exact mul_ne_zero (pow_ne_zero _ hp_q_ne) (by exact_mod_cast hv1)
  have hqLoc : IsLocInt p q :=
    ⟨(p : ℤ) ^ (2 * m + k) * v.1, 0, by simp [q]⟩
  have hbLoc : IsLocInt p b :=
    ⟨(p : ℤ) ^ k * (-v.2), 0, by simp [b]⟩
  have hpow_norm : ∀ n : ℕ, padicNorm p ((p : ℚ) ^ n) = ((p : ℚ) ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, mul_inv]
  have h3 : (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ) < δ := by
    have hle_q : padicNorm p q ≤ ((p : ℚ) ^ (2 * m + k))⁻¹ := by
      dsimp [q]
      rw [padicNorm.mul, hpow_norm]
      have hint : padicNorm p (v.1 : ℚ) ≤ 1 := padicNorm.of_int v.1
      calc ((p : ℚ) ^ (2 * m + k))⁻¹ * padicNorm p (v.1 : ℚ)
          ≤ ((p : ℚ) ^ (2 * m + k))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ((p : ℚ) ^ (2 * m + k))⁻¹ := mul_one _
    have hle_r : (padicNorm p q : ℝ) ≤ (((p : ℝ) ^ (2 * m + k))⁻¹) := by
      have hcast := Rat.cast_mono (K := ℝ) hle_q
      simpa using hcast
    calc (p : ℝ) ^ (2 * m) * (padicNorm p q : ℝ)
        ≤ (p : ℝ) ^ (2 * m) * ((p : ℝ) ^ (2 * m + k))⁻¹ :=
          mul_le_mul_of_nonneg_left hle_r (by positivity)
      _ = ((p : ℝ) ^ k)⁻¹ := by
          rw [pow_add, mul_inv]
          field_simp [pow_ne_zero (2 * m) hp_pos.ne']
      _ < δ := hk
  have h4 : (padicNorm p b : ℝ) < δ := by
    have hle_b : padicNorm p b ≤ ((p : ℚ) ^ k)⁻¹ := by
      dsimp [b]
      rw [padicNorm.mul, hpow_norm]
      have hint : padicNorm p ((-v.2 : ℤ) : ℚ) ≤ 1 := padicNorm.of_int (-v.2)
      calc ((p : ℚ) ^ k)⁻¹ * padicNorm p ((-v.2 : ℤ) : ℚ)
          ≤ ((p : ℚ) ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ((p : ℚ) ^ k)⁻¹ := mul_one _
    have hle_r : (padicNorm p b : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
      have hcast := Rat.cast_mono (K := ℝ) hle_b
      simpa using hcast
    exact hle_r.trans_lt hk
  have hfail : ¬ (|(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) < δ ∧ r * |(q : ℝ) * ξ - (b : ℝ)| < δ) := by
    rintro ⟨h1, h2⟩
    exact hnot ⟨m, q, b, r, hnz, hqLoc, hbLoc, hr, h1, h2, h3, h4⟩
  rw [not_and_or, not_lt, not_lt] at hfail
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp_pos k
  have hε_pos : 0 < δ / (p : ℝ) ^ k := div_pos hδ hpk_pos
  rcases hfail with h1 | h2
  · have hq_eq : |(q : ℝ)| / (r * (p : ℝ) ^ (2 * m)) = (p : ℝ) ^ k * |r⁻¹ * (v.1 : ℝ)| := by
      have hcast : (q : ℝ) = (p : ℝ) ^ (2 * m) * ((p : ℝ) ^ k * (v.1 : ℝ)) := by
        dsimp [q]; push_cast; rw [pow_add]; ring
      have hinner : (p : ℝ) ^ (2 * m) * ((p : ℝ) ^ k * (v.1 : ℝ)) =
          (p : ℝ) ^ (2 * m) * (p : ℝ) ^ k * (v.1 : ℝ) := by ring
      rw [hcast, hinner, abs_mul, abs_of_pos (mul_pos (pow_pos hp_pos _) hpk_pos)]
      have hinv : |r⁻¹ * (v.1 : ℝ)| = r⁻¹ * |(v.1 : ℝ)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
      rw [hinv]
      field_simp [hr_pos.ne', pow_ne_zero (2 * m) hp_pos.ne']
    rw [hq_eq] at h1
    have hge : δ / (p : ℝ) ^ k ≤ |r⁻¹ * (v.1 : ℝ)| := (div_le_iff₀' hpk_pos).mpr h1
    have hsq : (δ / (p : ℝ) ^ k) ^ 2 ≤ (r⁻¹ * (v.1 : ℝ)) ^ 2 := by
      calc (δ / (p : ℝ) ^ k) ^ 2 ≤ |r⁻¹ * (v.1 : ℝ)| ^ 2 := pow_le_pow_left₀ hε_pos.le hge 2
        _ = (r⁻¹ * (v.1 : ℝ)) ^ 2 := sq_abs _
    linarith [sq_nonneg (r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ))]
  · have hb_eq : r * |(q : ℝ) * ξ - (b : ℝ)| =
        (p : ℝ) ^ k * |r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)| := by
      have hq_cast : (q : ℝ) = (p : ℝ) ^ (2 * m + k) * (v.1 : ℝ) := by dsimp [q]; push_cast; rfl
      have hb_cast : (b : ℝ) = -((p : ℝ) ^ k * (v.2 : ℝ)) := by dsimp [b]; push_cast; ring
      have hin : (q : ℝ) * ξ - (b : ℝ) =
          (p : ℝ) ^ k * ((p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + (v.2 : ℝ)) := by
        rw [hq_cast, hb_cast, pow_add]; ring
      have hr_in : r * |((p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + (v.2 : ℝ))| =
          |r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)| := by
        calc r * |((p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + (v.2 : ℝ))|
            = |r| * |((p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + (v.2 : ℝ))| := by rw [abs_of_pos hr_pos]
          _ = |r * ((p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + (v.2 : ℝ))| := (abs_mul _ _).symm
          _ = |r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)| := by ring_nf
      rw [hin, abs_mul, abs_of_pos hpk_pos, ← mul_assoc, mul_comm r ((p : ℝ) ^ k), mul_assoc, hr_in]
    rw [hb_eq] at h2
    have hge : δ / (p : ℝ) ^ k ≤ |r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)| :=
      (div_le_iff₀' hpk_pos).mpr h2
    have hsq : (δ / (p : ℝ) ^ k) ^ 2 ≤
        (r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)) ^ 2 := by
      calc (δ / (p : ℝ) ^ k) ^ 2
          ≤ |r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)| ^ 2 :=
            pow_le_pow_left₀ hε_pos.le hge 2
        _ = (r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)) ^ 2 := sq_abs _
    linarith [sq_nonneg (r⁻¹ * (v.1 : ℝ))]

theorem main_compact (p : ℕ) [hp : Fact p.Prime] (δ : ℝ) (hδ : 0 < δ) (_hδ1 : δ ≤ 1) :
    ∃ K : Set (OrbSpace p), IsCompact K ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ¬ HasShortLocVec p δ ξ →
        ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), orbPt p ξ m r hr ∈ K := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp_ne_R : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_ne_Q : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨k, hk_nat⟩ := exists_nat_gt δ⁻¹
  have hk_pow : δ⁻¹ < (p : ℝ) ^ k := by
    have hk2 : k < p ^ k := (Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hp.out.two_le k)
    exact hk_nat.trans (by exact_mod_cast hk2)
  have hk : ((p : ℝ) ^ k)⁻¹ < δ := inv_lt_of_inv_lt₀ hδ hk_pow
  let ε : ℝ := δ / (p : ℝ) ^ k
  have hε : 0 < ε := div_pos hδ (pow_pos hp_pos k)
  let B : ℝ := 2 / ε
  let K : Set (OrbSpace p) :=
    (QuotientGroup.mk (s := diagLat p)) '' (realBoundedSet B ×ˢ padicIntegralSet p)
  have hK : IsCompact K :=
    ((isCompact_realBoundedSet B).prod (isCompact_padicIntegralSet p)).image continuous_quot_mk
  refine ⟨K, hK, fun ξ _hξ hnot m r hr => ?_⟩
  have hr₀ : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  let A : SL(2, ℝ) := ⟨!![r⁻¹, 0; r * (p : ℝ) ^ (2 * m) * ξ, r], by
    simp [Matrix.det_fin_two, inv_mul_cancel₀ hr₀]⟩
  have hshortA : ∀ v : ℤ × ℤ, v ≠ (0, 0) → ε ^ 2 ≤ qForm A v := by
    intro v hv
    have h := norm_sq_ge_of_not_short p hδ hk hnot m hr v hv
    have hqA : qForm A v =
        (r⁻¹ * (v.1 : ℝ)) ^ 2 + (r * (p : ℝ) ^ (2 * m) * ξ * (v.1 : ℝ) + r * (v.2 : ℝ)) ^ 2 := by
      dsimp [qForm, A]
      ring
    rw [hqA]
    exact h
  obtain ⟨γ, hAγ⟩ := exists_sl2z_bounded A hε hshortA
  let x1 : OrbGroup p :=
    (A * Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ) γ,
     Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℚ_[p]) γ)
  refine ⟨x1, ⟨hAγ, int_map_mem_padicIntegralSet p γ⟩, ?_⟩
  let tScale : ℝ := r * (p : ℝ) ^ m
  have htScale : tScale ≠ 0 := mul_ne_zero hr₀ (pow_ne_zero _ hp_ne_R)
  let padicScale : ℚ_[p] := (p : ℚ_[p]) ^ m
  have hPadicScale : padicScale ≠ 0 := pow_ne_zero _ hp_ne_Q
  let u : SL(2, ℝ) := transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero ξ
  let x0 : OrbGroup p :=
    (diag2 tScale⁻¹ (inv_ne_zero htScale) * u, diag2 padicScale⁻¹ (inv_ne_zero hPadicScale))
  change QuotientGroup.mk (s := diagLat p) x1 = QuotientGroup.mk (s := diagLat p) x0
  symm
  rw [QuotientGroup.eq]
  let Rloc := Localization.Away (p : ℤ)
  let realEmb : Rloc →+* ℝ :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℝ) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using hp_ne_R)
  let padicEmb : Rloc →+* ℚ_[p] :=
    IsLocalization.Away.lift (p : ℤ) (g := Int.castRingHom ℚ_[p]) (by
      apply isUnit_iff_ne_zero.mpr
      simpa using hp_ne_Q)
  have hp_unit : IsUnit (algebraMap ℤ Rloc (p : ℤ)) :=
    IsLocalization.Away.algebraMap_isUnit (p : ℤ)
  let up : Rlocˣ := hp_unit.unit ^ m
  let δ_loc : SL(2, Rloc) := ⟨!![up.val, 0; 0, (up⁻¹ : Rlocˣ).val], by
    simp [Matrix.det_fin_two]⟩
  let γ_loc : SL(2, Rloc) := Matrix.SpecialLinearGroup.map (n := Fin 2) (algebraMap ℤ Rloc) γ
  let img : OrbGroup p :=
    (Matrix.SpecialLinearGroup.map (n := Fin 2) realEmb (δ_loc * γ_loc),
     Matrix.SpecialLinearGroup.map (n := Fin 2) padicEmb (δ_loc * γ_loc))
  have himg_mem : img ∈ diagLat p := ⟨δ_loc * γ_loc, rfl⟩
  suffices hmul : x0 * img = x1 by
    rw [← hmul, inv_mul_cancel_left]
    exact himg_mem
  have hup_val : up.val = (algebraMap ℤ Rloc (p : ℤ)) ^ m := by
    simp [up, Units.val_pow_eq_pow_val]
  have hreal_up : realEmb up.val = (p : ℝ) ^ m := by
    rw [hup_val, map_pow, IsLocalization.Away.lift_eq]
    simp
  have hreal_up_inv : realEmb (up⁻¹ : Rlocˣ).val = ((p : ℝ) ^ m)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hreal_up, ← map_mul, Units.mul_inv, map_one]
  have hpadic_up : padicEmb up.val = (p : ℚ_[p]) ^ m := by
    rw [hup_val, map_pow, IsLocalization.Away.lift_eq]
    simp
  have hpadic_up_inv : padicEmb (up⁻¹ : Rlocˣ).val = ((p : ℚ_[p]) ^ m)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hpadic_up, ← map_mul, Units.mul_inv, map_one]
  have hreal_γ : Matrix.SpecialLinearGroup.map (n := Fin 2) realEmb γ_loc =
      Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ) γ := by
    ext i j
    change realEmb (algebraMap ℤ (Localization.Away (p : ℤ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)) =
      Int.castRingHom ℝ ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    dsimp only [realEmb]
    exact IsLocalization.Away.lift_eq (p : ℤ) _ ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
  have hpadic_γ : Matrix.SpecialLinearGroup.map (n := Fin 2) padicEmb γ_loc =
      Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℚ_[p]) γ := by
    ext i j
    change padicEmb (algebraMap ℤ (Localization.Away (p : ℤ)) ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)) =
      Int.castRingHom ℚ_[p] ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
    dsimp only [padicEmb]
    exact IsLocalization.Away.lift_eq (p : ℤ) _ ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j)
  have hδ_real : ((Matrix.SpecialLinearGroup.map (n := Fin 2) realEmb δ_loc : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![(p : ℝ) ^ m, 0; 0, ((p : ℝ) ^ m)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hreal_up
    · exact map_zero realEmb
    · exact map_zero realEmb
    · exact hreal_up_inv
  have hδ_padic : ((Matrix.SpecialLinearGroup.map (n := Fin 2) padicEmb δ_loc : SL(2, ℚ_[p])) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) = !![(p : ℚ_[p]) ^ m, 0; 0, ((p : ℚ_[p]) ^ m)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hpadic_up
    · exact map_zero padicEmb
    · exact map_zero padicEmb
    · exact hpadic_up_inv
  have hu_mat : (u : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; ξ, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [u, transvection_coe]
  have hfst : diag2 tScale⁻¹ (inv_ne_zero htScale) * u *
      Matrix.SpecialLinearGroup.map (n := Fin 2) realEmb δ_loc = A := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      diag2_coe', hu_mat, hδ_real]
    change !![tScale⁻¹, 0; 0, (tScale⁻¹)⁻¹] * !![(1 : ℝ), 0; ξ, 1] *
      !![(p : ℝ) ^ m, 0; 0, ((p : ℝ) ^ m)⁻¹] = !![r⁻¹, 0; r * (p : ℝ) ^ (2 * m) * ξ, r]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [tScale, Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp [hr₀, pow_ne_zero m hp_ne_R]
    · rw [pow_mul']; ring
    · field_simp [hr₀, pow_ne_zero m hp_ne_R]
  have hsnd : diag2 padicScale⁻¹ (inv_ne_zero hPadicScale) *
      Matrix.SpecialLinearGroup.map (n := Fin 2) padicEmb δ_loc = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, diag2_coe', hδ_padic, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [padicScale, Matrix.mul_apply, Fin.sum_univ_two, pow_ne_zero m hp_ne_Q]
  refine Prod.ext ?_ ?_
  · dsimp [x0, img, x1]
    rw [map_mul, ← mul_assoc, hfst, hreal_γ]
  · dsimp [x0, img, x1]
    rw [map_mul, ← mul_assoc, hsnd, one_mul, hpadic_γ]

end BugeaudMahler

theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R2.H1 := by
  change ∀ (p : ℕ) [Fact p.Prime] (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ K : Set (BugeaudMahler.OrbSpace p), IsCompact K ∧
      ∀ ξ ∈ Set.Icc (0 : ℝ) 1, ¬ BugeaudMahler.HasShortLocVec p δ ξ →
        ∀ (m : ℕ) (r : ℝ) (hr : 1 ≤ r), BugeaudMahler.orbPt p ξ m r hr ∈ K
  exact BugeaudMahler.main_compact

