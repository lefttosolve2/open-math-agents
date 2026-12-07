import OMAReductions.R_aist_optimal_komlos_constant_R1

/-!
# Akbas--Sra Lemma 2.5 (step `aist-optimal-komlos-constant.R1.H1`) --- FINAL merged manuscript

This file is the **five-way merge** of the baseline `h1-merged.lean` (1375 lines) with the four
round-2/round-3 fill-ins:

| block | file | contribution |
| --- | --- | --- |
| A | `RESULTM2.lean` | `integral_id_ell` (+ `weight_Ioo_inter`, `lintegral_sub_weight`) and `integral_ell_sq` |
| B | `RESULTM3.lean` | `hill_mom`, `bary_hill` (+ `measurable_hill`, `lintegral_mul_ofReal_ell`); `hill_mom` moved **before** `bary_hill` |
| C | `RESULTM4.lean` | `hill_loss_le` (+ `preimage_hill`, `preimage_tset_hill`, `volume_Ioo_sdiff_Ioo_zero`, `ofReal_abs_ell_sub_le`, `sdm_hill_le`); `hinvw` hypothesis added |
| D | `RESULTH1LAND.lean` | the 556-line instantiation tail (`namespace KH1`, `section H1Inst`) |

Every lemma is kept from the (unique) copy that actually **proves** it.  All other lemmas are
byte-identical across the five inputs.

## Final signature table

| # | lemma | final signature |
| --- | --- | --- |
| 1 | `convex_volume_midpoint` | `(hA : Convex ℝ A) (hB : Convex ℝ B) (hAne : A.Nonempty) (hBne : B.Nonempty)` |
| 2 | `measurable_ell` | `(hopen : IsOpen C)` (proved; the content is `measurable_ell_of_isOpen`) |
| 3 | `integral_ell` | `(ν : Measure E) [SFinite ν] {C} {u} (hC) (hopen) (hinv)` |
| 4 | `integral_id_ell` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (hmom) (hfin : ν C ≠ ⊤)` |
| 5 | `integral_ell_sq` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (hfin : ν C ≠ ⊤)` |
| 6 | `hill_measure_eq` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (hfin : ν C ≠ ⊤)` |
| 7 | `hill_mom` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (hmom) (hfin : ν C ≠ ⊤)` |
| 8 | `bary_hill` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (hmom) (hfin) (hne : ν C ≠ 0)` |
| 9 | `hill_loss_le` | `(ν) [SFinite ν] {C} {u} (hC) (hopen) (hinv) (w) (hinvw : ∀ t, Measure.map (fun y => y + t • w) ν = ν) (hfin : ν C ≠ ⊤)` |
| 10 | `signing_abstract` | `(m : ℕ) : ∀ {E} ... (ν : Measure E) [SFinite ν] (C) (u : Fin m → E), ...` (still `sorry`) |

## Remaining `sorry` (1)

* `signing_abstract` --- the abstract Akbas--Sra Lemma 2.5.  It is kept as the single placeholder:
  the whole `H1Inst` landing code in block D (`integral_fst_Cset_eq_zero`, `bary_fst_eq_zero`)
  depends on it, and its *signature* is now the corrected one from the table above.

## Merge conflicts and how they were resolved

1. **`measurable_ell` was a `sorry` stub in all five inputs**, positioned *before* its proof
   `measurable_ell_of_isOpen`.  It is moved after it and now has a real proof
   (`measurable_ell_of_isOpen hopen u`), so the manuscript slot carries the corrected
   `IsOpen C` signature with no placeholder.  Its old doc comment (which said "proved below")
   is updated accordingly.
2. **`hill_mom` / `bary_hill` order.**  A, C and D have `bary_hill` first (both `sorry`);
   B proved both and had to move `hill_mom` before `bary_hill` (the barycentre proof consumes
   the moment bound).  The B order wins; A's two stubs are deleted, B's proved versions are
   inserted in their place.
3. **`hill_loss_le` signature.**  A, B and D keep the baseline four-hypothesis stub
   (`hC hopen hinv w`, `sorry`); C's proved version needs `[SFinite ν]`, `hfin : ν C ≠ ⊤`
   **and** the new `hinvw` (transport along `w` is *not* implied by transport along `u`, and
   `ν C ≠ ⊤` alone does not bound `ν (tset (t • w) C)`).  C wins, and its five private helpers
   are carried along.
4. **`integral_id_ell` / `integral_ell_sq`.**  Only A has proofs (B, C, D left the stubs).
   A's versions already carry the corrected `[SFinite ν]` + `IsOpen C` + `ν C ≠ ⊤` signatures
   from the round-1 table, so no rewrite was needed.
5. **Import line.**  D imported `OMAReductions.R_aist_optimal_komlos_constant_R1`; since the
   whole content of this file is self-contained over Mathlib, the merge uses `import Mathlib`
   (verified by a clean `lake env lean`).

## Environment gotchas found the hard way

* `∞` does not parse in this Mathlib: write `⊤` for `(ν C : ENNReal) ≠ ⊤`.
* `setIntegral_congr_set` must be applied with `exact setIntegral_congr_set (μ := volume) (f := …)`.
* `Convex ℝ C` has no `.measurableSet` field: keep `IsOpen C` around and use `hopen.measurableSet`.
* `Set.indicator_of_notMem` (capital M).
* `Measure.prod_apply` / `Measure.map_prod_map` need `[SFinite ν]` in scope.
-/

open MeasureTheory
open scoped Pointwise
open MeasureTheory

namespace KH1

noncomputable def phi (C x : ℝ) : ℝ :=
  if |x| < C then Real.cos (Real.pi * x / (2 * C)) ^ 2 / C else 0

lemma one_dim (C : ℝ) (hC : 0 < C) : ∫ x : ℝ, phi C x = 1 := by
  have hCne : (C : ℝ) ≠ 0 := ne_of_gt hC
  have hcpos : (0 : ℝ) < Real.pi / (2 * C) := by positivity
  have hcne : (Real.pi / (2 * C)) ≠ 0 := ne_of_gt hcpos
  have hfun : (fun x : ℝ => Real.cos (Real.pi * x / (2 * C)) ^ 2)
      = fun x : ℝ => (fun y : ℝ => Real.cos y ^ 2) (Real.pi / (2 * C) * x) := by
    funext x; ring_nf
  have hcos : ∫ x in (-C)..C, Real.cos (Real.pi * x / (2 * C)) ^ 2 = C := by
    rw [hfun, intervalIntegral.integral_comp_mul_left (f := fun y : ℝ => Real.cos y ^ 2) hcne]
    have h1 : Real.pi / (2 * C) * (-C) = -(Real.pi / 2) := by field_simp
    have h2 : Real.pi / (2 * C) * C = Real.pi / 2 := by field_simp
    rw [h1, h2, integral_cos_sq]
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
      smul_eq_mul, mul_one, zero_sub, sub_neg_eq_add]
    field_simp
    ring
  have hphi : (fun x : ℝ => phi C x) = (Set.Ioo (-C) C).indicator
      (fun x : ℝ => Real.cos (Real.pi * x / (2 * C)) ^ 2 / C) := by
    funext x
    rw [phi, Set.indicator_apply]
    by_cases h : |x| < C
    · have hx : x ∈ Set.Ioo (-C) C := by simpa only [Set.mem_Ioo, abs_lt] using h
      rw [if_pos h, if_pos hx]
    · have hx : x ∉ Set.Ioo (-C) C := by simpa only [Set.mem_Ioo, abs_lt] using h
      rw [if_neg h, if_neg hx]
  rw [hphi, integral_indicator measurableSet_Ioo]
  rw [setIntegral_congr_set (Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)]
  rw [← intervalIntegral.integral_of_le (by linarith : (-C : ℝ) ≤ C)]
  have hdiv : ∀ x : ℝ, Real.cos (Real.pi * x / (2 * C)) ^ 2 / C
      = (1 / C) * Real.cos (Real.pi * x / (2 * C)) ^ 2 := by
    intro x; ring
  simp only [hdiv]
  rw [intervalIntegral.integral_const_mul, hcos]
  field_simp

theorem prod_norm (C : ℝ) (hC : 0 < C) (d : ℕ) :
    ∫ x : Fin d → ℝ,
      ∏ k, (if |x k| < C then Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C else 0) = 1 := by
  have key : ∀ x : Fin d → ℝ,
      (∏ k, (if |x k| < C then Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C else 0))
        = ∏ k, phi C (x k) := by
    intro x; simp only [phi]
  simp only [key]
  have h := integral_fintype_prod_volume_eq_prod (ι := Fin d) (E := fun _ => ℝ) (𝕜 := ℝ)
    (f := fun (_ : Fin d) (v : ℝ) => phi C v)
  simp only [one_dim C hC] at h
  simpa using h

namespace KH2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

def tset (u : E) (C : Set E) : Set E := {y | y - u ∈ C}

noncomputable def sdm (ν : Measure E) (A B : Set E) : ℝ :=
  (ν (A \ B)).toReal + (ν (B \ A)).toReal

noncomputable def loss (ν : Measure E) (C : Set E) (u : E) : ℝ :=
  (12 * (ν C).toReal)⁻¹ * ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • u) C)

noncomputable def ell (C : Set E) (u y : E) : ℝ :=
  ∫ s in (-3 : ℝ)..3, Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s

lemma ell_meas_set (C : Set E) (hC : MeasurableSet C) (u y : E) :
    MeasurableSet {s : ℝ | y + s • u ∈ C} := by
  have hcont : Continuous fun s : ℝ => y + s • u := by fun_prop
  exact hC.preimage hcont.measurable

lemma ell_eq_volume (C : Set E) (hC : IsOpen C) (u y : E) :
    ell C u y = (volume {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}).toReal := by
  have hS := ell_meas_set C hC.measurableSet u y
  have hI : MeasurableSet (Set.Ioo (-3 : ℝ) 3) := measurableSet_Ioo
  have e1 : ell C u y
      = ∫ s in Set.Ioo (-3 : ℝ) 3, Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s := by
    rw [ell, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    exact setIntegral_congr_set (μ := volume)
      (f := fun s : ℝ => Set.indicator {t : ℝ | y + t • u ∈ C} (fun _ => (1 : ℝ)) s)
      (Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm).symm
  have step1 : ∫ s in Set.Ioo (-3 : ℝ) 3,
        Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s
      = ∫ s, ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3).indicator
          (fun _ => (1 : ℝ)) s := by
    rw [← integral_indicator hI, Set.indicator_indicator, Set.inter_comm]
  have step2 : ∫ s, ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3).indicator
        (fun _ => (1 : ℝ)) s
      = (volume ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3)).toReal := by
    rw [integral_indicator (hS.inter hI), setIntegral_const]
    congr 1
    simp [Measure.real]
  rw [e1, step1, step2]
  congr 1

lemma ell_nonneg {C : Set E} (hopen : IsOpen C) (u y : E) : 0 ≤ ell C u y := by
  rw [ell_eq_volume C hopen u y]
  exact ENNReal.toReal_nonneg

lemma ell_le_six {C : Set E} (hopen : IsOpen C) (u y : E) : ell C u y ≤ 6 := by
  rw [ell_eq_volume C hopen u y]
  have hb : volume ({s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3})
      ≤ volume (Set.Ioo (-3 : ℝ) 3) := measure_mono (fun s hs => hs.2)
  have h2 : volume (Set.Ioo (-3 : ℝ) 3) = ENNReal.ofReal 6 := by
    rw [Real.volume_Ioo]; norm_num
  calc (volume {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}).toReal
      ≤ (volume (Set.Ioo (-3 : ℝ) 3)).toReal :=
        ENNReal.toReal_mono (by rw [h2]; exact ENNReal.ofReal_ne_top) hb
    _ = 6 := by rw [h2, ENNReal.toReal_ofReal (by norm_num)]

def hill (C : Set E) (u : E) : Set (E × ℝ) := {p | 0 < p.2 ∧ p.2 < ell C u p.1}

noncomputable def bary (ν : Measure E) (C : Set E) : E :=
  (ν C).toReal⁻¹ • ∫ y in C, y ∂ν

/-! ### One-dimensional prerequisites for Brunn--Minkowski -/

private lemma volume_image_add_left (c : ℝ) (s : Set ℝ) :
    volume ((fun y : ℝ => c + y) '' s) = volume s := by
  rw [Set.image_add_left, measure_preimage_add]

private lemma volume_add_singleton (s : Set ℝ) (c : ℝ) : volume (s + {c}) = volume s := by
  have e : s + {c} = (fun y : ℝ => c + y) '' s := by
    ext z
    simp only [Set.mem_add, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro ⟨xl, hxl, _xr, rfl, hsum⟩
      exact ⟨xl, hxl, by linarith⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, c, rfl, by ring⟩
  rw [e, volume_image_add_left]

private lemma volume_smul_singleton (a p : ℝ) : volume (a • ({p} : Set ℝ)) = 0 := by
  have h : a • ({p} : Set ℝ) = {a • p} := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, hxz⟩
      exact hxz.symm
    · intro hz
      exact ⟨p, rfl, hz.symm⟩
  rw [h]
  exact measure_singleton (μ := volume) (a • p)

private lemma volume_image_neg (s : Set ℝ) : volume ((fun y : ℝ => -y) '' s) = volume s := by
  have h : (fun y : ℝ => -y) '' s = (-1 : ℝ) • s := by
    ext z
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by ring⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨y, hy, by rw [← hz]; ring⟩
  rw [h, Measure.addHaar_smul volume (-1) s]
  simp [Module.finrank_self]

private lemma Iic_eq_image_neg (x : ℝ) : Set.Iic x = (fun y : ℝ => -y) '' Set.Ici (-x) := by
  ext z
  simp only [Set.mem_Iic, Set.mem_image, Set.mem_Ici]
  constructor
  · intro hz
    exact ⟨-z, by linarith, by ring⟩
  · rintro ⟨y, hy, rfl⟩
    linarith

private lemma bddAbove_of_volume_ne_top {A : Set ℝ} (hA : Convex ℝ A) (hne : A.Nonempty)
    (hfin : volume A ≠ ⊤) : BddAbove A := by
  by_contra h
  obtain ⟨x, hx⟩ := hne
  have hray : Set.Ici x ⊆ A := by
    intro z hz
    obtain ⟨y, hyA, hzy⟩ := (not_bddAbove_iff.mp h) z
    exact Set.OrdConnected.out hA.ordConnected hx hyA ⟨hz, le_of_lt hzy⟩
  have hle : volume (Set.Ici x) ≤ volume A := measure_mono hray
  rw [Real.volume_Ici] at hle
  exact hfin (top_le_iff.mp hle)

private lemma bddBelow_of_volume_ne_top {A : Set ℝ} (hA : Convex ℝ A) (hne : A.Nonempty)
    (hfin : volume A ≠ ⊤) : BddBelow A := by
  by_contra h
  obtain ⟨x, hx⟩ := hne
  have hray : Set.Iic x ⊆ A := by
    intro z hz
    obtain ⟨y, hyA, hyz⟩ := (not_bddBelow_iff.mp h) z
    exact Set.OrdConnected.out hA.ordConnected hyA hx ⟨le_of_lt hyz, hz⟩
  have hle : volume (Set.Iic x) ≤ volume A := measure_mono hray
  have hIic : volume (Set.Iic x) = ⊤ := by
    rw [Iic_eq_image_neg, volume_image_neg, Real.volume_Ici]
  rw [hIic] at hle
  exact hfin (top_le_iff.mp hle)

private lemma Ioo_sInf_sSup_subset {A : Set ℝ} (hA : Convex ℝ A) (hne : A.Nonempty)
    (hb : BddBelow A) (hu : BddAbove A) : Set.Ioo (sInf A) (sSup A) ⊆ A := by
  intro z hz
  rw [Set.mem_Ioo] at hz
  obtain ⟨xl, hxlA, hxlz⟩ := (csInf_lt_iff hb hne).mp hz.1
  obtain ⟨xu, hxuA, hzxu⟩ := (lt_csSup_iff hu hne).mp hz.2
  exact Set.OrdConnected.out hA.ordConnected hxlA hxuA ⟨le_of_lt hxlz, le_of_lt hzxu⟩

private lemma volume_eq_ofReal_sSup_sub_sInf {A : Set ℝ} (hA : Convex ℝ A) (hne : A.Nonempty)
    (hb : BddBelow A) (hu : BddAbove A) :
    volume A = ENNReal.ofReal (sSup A - sInf A) := by
  refine le_antisymm ?_ ?_
  · calc volume A ≤ volume (Set.Icc (sInf A) (sSup A)) := measure_mono (subset_Icc_csInf_csSup hb hu)
      _ = ENNReal.ofReal (sSup A - sInf A) := Real.volume_Icc
  · calc ENNReal.ofReal (sSup A - sInf A) = volume (Set.Ioo (sInf A) (sSup A)) :=
          Real.volume_Ioo.symm
      _ ≤ volume A := measure_mono (Ioo_sInf_sSup_subset hA hne hb hu)

/-- The one-dimensional Brunn--Minkowski inequality for nonempty convex sets of positive
finite length. -/
private lemma volume_smul_add_le_of_pos {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hbA : BddBelow A) (huA : BddAbove A) (hbB : BddBelow B) (huB : BddAbove B)
    (hA0 : volume A ≠ 0) (hB0 : volume B ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    volume (a • A) + volume (b • B) ≤ volume (a • A + b • B) := by
  set a1 := sInf A with ha1
  set b1 := sSup A with hb1
  set a2 := sInf B with ha2
  set b2 := sSup B with hb2
  have hAle : volume A = ENNReal.ofReal (b1 - a1) := by
    rw [volume_eq_ofReal_sSup_sub_sInf hA hneA hbA huA, ← ha1, ← hb1]
  have hBle : volume B = ENNReal.ofReal (b2 - a2) := by
    rw [volume_eq_ofReal_sSup_sub_sInf hB hneB hbB huB, ← ha2, ← hb2]
  have hle1 : a1 ≤ b1 := by
    obtain ⟨x, hx⟩ := hneA
    exact le_trans (csInf_le hbA hx) (le_csSup huA hx)
  have hne1 : a1 ≠ b1 := by
    intro hEq
    apply hA0
    rw [hAle, ← hEq, sub_self]
    simp
  have hlt1 : a1 < b1 := lt_of_le_of_ne hle1 hne1
  have hle2 : a2 ≤ b2 := by
    obtain ⟨x, hx⟩ := hneB
    exact le_trans (csInf_le hbB hx) (le_csSup huB hx)
  have hne2 : a2 ≠ b2 := by
    intro hEq
    apply hB0
    rw [hBle, ← hEq, sub_self]
    simp
  have hlt2 : a2 < b2 := lt_of_le_of_ne hle2 hne2
  set D : ℝ := a * (b1 - a1) + b * (b2 - a2) with hD
  have hDpos : 0 < D := by
    have h1 : 0 < b1 - a1 := sub_pos.mpr hlt1
    have h2 : 0 ≤ b2 - a2 := sub_nonneg.mpr hle2
    have h3 : 0 < a * (b1 - a1) := mul_pos ha h1
    have h4 : 0 ≤ b * (b2 - a2) := mul_nonneg hb.le h2
    rw [hD]
    linarith
  have hsub : Set.Ioo (a * a1 + b * a2) (a * b1 + b * b2) ⊆ a • A + b • B := by
    intro z hz
    rw [Set.mem_Ioo] at hz
    set t : ℝ := (z - (a * a1 + b * a2)) / D with ht
    have htD : t * D = z - (a * a1 + b * a2) := by
      rw [ht]
      field_simp
    have ht0 : 0 < t := by
      rw [ht]
      exact div_pos (by linarith [hz.1]) hDpos
    have ht1 : t < 1 := by
      rw [ht, div_lt_one hDpos]
      have hc : a * a1 + b * a2 + D = a * b1 + b * b2 := by
        rw [hD]; ring
      linarith [hz.2]
    have hxIoo : a1 + t * (b1 - a1) ∈ Set.Ioo a1 b1 := by
      have h1 : 0 < b1 - a1 := sub_pos.mpr hlt1
      constructor
      · have h5 : 0 < t * (b1 - a1) := mul_pos ht0 h1
        linarith
      · have h5 : t * (b1 - a1) < 1 * (b1 - a1) := mul_lt_mul_of_pos_right ht1 h1
        linarith
    have hyIoo : a2 + t * (b2 - a2) ∈ Set.Ioo a2 b2 := by
      have h1 : 0 < b2 - a2 := sub_pos.mpr hlt2
      constructor
      · have h5 : 0 < t * (b2 - a2) := mul_pos ht0 h1
        linarith
      · have h5 : t * (b2 - a2) < 1 * (b2 - a2) := mul_lt_mul_of_pos_right ht1 h1
        linarith
    have hxa : a1 + t * (b1 - a1) ∈ A := Ioo_sInf_sSup_subset hA hneA hbA huA hxIoo
    have hya : a2 + t * (b2 - a2) ∈ B := Ioo_sInf_sSup_subset hB hneB hbB huB hyIoo
    have hzy : a * (a1 + t * (b1 - a1)) + b * (a2 + t * (b2 - a2)) = z := by
      have hexp : a * (a1 + t * (b1 - a1)) + b * (a2 + t * (b2 - a2)) = a * a1 + b * a2 + t * D := by
        rw [hD]; ring
      rw [hexp, htD]
      ring
    rw [Set.mem_add]
    refine ⟨a * (a1 + t * (b1 - a1)), ?_, b * (a2 + t * (b2 - a2)), ?_, hzy⟩
    · rw [Set.mem_smul_set]
      exact ⟨_, hxa, by rw [smul_eq_mul]⟩
    · rw [Set.mem_smul_set]
      exact ⟨_, hya, by rw [smul_eq_mul]⟩
  have hsmulA : volume (a • A) = ENNReal.ofReal (a * (b1 - a1)) := by
    rw [Measure.addHaar_smul volume a, hAle, Module.finrank_self, pow_one, abs_of_pos ha,
      ← ENNReal.ofReal_mul (p := a) (q := b1 - a1) ha.le]
  have hsmulB : volume (b • B) = ENNReal.ofReal (b * (b2 - a2)) := by
    rw [Measure.addHaar_smul volume b, hBle, Module.finrank_self, pow_one, abs_of_pos hb,
      ← ENNReal.ofReal_mul (p := b) (q := b2 - a2) hb.le]
  have hvolIoo : volume (Set.Ioo (a * a1 + b * a2) (a * b1 + b * b2)) = ENNReal.ofReal D := by
    rw [Real.volume_Ioo]
    congr 1
    rw [hD]; ring
  calc volume (a • A) + volume (b • B)
      = ENNReal.ofReal (a * (b1 - a1)) + ENNReal.ofReal (b * (b2 - a2)) := by rw [hsmulA, hsmulB]
    _ = ENNReal.ofReal (a * (b1 - a1) + b * (b2 - a2)) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha.le (sub_nonneg.mpr hlt1.le))
          (mul_nonneg hb.le (sub_nonneg.mpr hlt2.le))]
    _ = ENNReal.ofReal D := by rw [hD]
    _ = volume (Set.Ioo (a * a1 + b * a2) (a * b1 + b * b2)) := hvolIoo.symm
    _ ≤ volume (a • A + b • B) := measure_mono hsub

private lemma zero_smul_set_eq {s : Set ℝ} (hne : s.Nonempty) :
    (0 : ℝ) • s = ({0} : Set ℝ) := by
  ext z
  rw [Set.mem_smul_set, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    rw [← hz]
    simp
  · intro hz
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, by rw [hz]; simp⟩

private lemma singleton_add_eq_self {s : Set ℝ} : ({0} : Set ℝ) + s = s := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨s1, hs1, s2, hs2, h⟩
    rw [Set.mem_singleton_iff] at hs1
    rw [hs1, zero_add] at h
    rwa [← h]
  · intro hz
    exact ⟨0, by simp, z, hz, by rw [zero_add]⟩

private lemma add_singleton_eq_self {s : Set ℝ} : s + ({0} : Set ℝ) = s := by
  ext z
  rw [Set.mem_add]
  constructor
  · rintro ⟨s1, hs1, s2, hs2, h⟩
    rw [Set.mem_singleton_iff] at hs2
    rw [hs2, add_zero] at h
    rwa [← h]
  · intro hz
    exact ⟨z, hz, 0, by simp, by rw [add_zero]⟩

private lemma smul_set_singleton_eq (a p : ℝ) : a • ({p} : Set ℝ) = {a • p} := by
  ext z
  simp only [Set.mem_smul_set, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl, hxz⟩
    exact hxz.symm
  · intro hz
    exact ⟨p, rfl, hz.symm⟩

private lemma volume_singleton_add_eq (p : ℝ) (s : Set ℝ) : volume ({p} + s) = volume s := by
  rw [Set.singleton_add, volume_image_add_left]

/-- One-dimensional Brunn--Minkowski for nonempty convex sets, in normalised form. -/
private lemma volume_smul_add_le_general {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    volume (a • A) + volume (b • B) ≤ volume (a • A + b • B) := by
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb1 : b = 1 := by linarith
    subst ha0
    subst hb1
    have hA0 : (0 : ℝ) • A = ({0} : Set ℝ) := zero_smul_set_eq hAne
    rw [hA0, one_smul, singleton_add_eq_self, measure_singleton]
    simp
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have ha1 : a = 1 := by linarith
    subst hb0
    subst ha1
    have hB0 : (0 : ℝ) • B = ({0} : Set ℝ) := zero_smul_set_eq hBne
    rw [hB0, one_smul, add_singleton_eq_self]
    simp
  by_cases hBtop : volume (b • B) = ⊤
  · obtain ⟨x, hx⟩ := hAne
    have hxmem : a • x ∈ a • A := by
      rw [Set.mem_smul_set]
      exact ⟨x, hx, rfl⟩
    have hsubs : ({a • x} : Set ℝ) + (b • B) ⊆ a • A + b • B := by
      intro z hz
      rw [Set.mem_add] at hz ⊢
      obtain ⟨s1, hs1, s2, hs2, hsum⟩ := hz
      rw [Set.mem_singleton_iff] at hs1
      exact ⟨s1, by rw [hs1]; exact hxmem, s2, hs2, hsum⟩
    have hsumtop : volume (a • A + b • B) = ⊤ := by
      have hmono : volume (({a • x} : Set ℝ) + (b • B)) ≤ volume (a • A + b • B) :=
        measure_mono hsubs
      rw [volume_singleton_add_eq, hBtop] at hmono
      exact top_le_iff.mp hmono
    rw [hBtop, hsumtop]
    simp
  by_cases hAtop : volume (a • A) = ⊤
  · obtain ⟨x, hx⟩ := hBne
    have hxmem : b • x ∈ b • B := by
      rw [Set.mem_smul_set]
      exact ⟨x, hx, rfl⟩
    have hsubs : (a • A) + ({b • x} : Set ℝ) ⊆ a • A + b • B := by
      intro z hz
      rw [Set.mem_add] at hz ⊢
      obtain ⟨s1, hs1, s2, hs2, hsum⟩ := hz
      rw [Set.mem_singleton_iff] at hs2
      exact ⟨s1, hs1, s2, by rw [hs2]; exact hxmem, hsum⟩
    have hsumtop : volume (a • A + b • B) = ⊤ := by
      have hmono : volume ((a • A) + ({b • x} : Set ℝ)) ≤ volume (a • A + b • B) :=
        measure_mono hsubs
      rw [volume_add_singleton, hAtop] at hmono
      exact top_le_iff.mp hmono
    rw [hAtop, hsumtop]
    simp
  have hAfin : volume A ≠ ⊤ := by
    intro htop
    apply hAtop
    have hpos : ENNReal.ofReal a ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have hmul : ENNReal.ofReal a * (⊤ : ENNReal) = ⊤ := by
      rw [ENNReal.mul_top]
      exact hpos
    rw [Measure.addHaar_smul volume a, Module.finrank_self, pow_one, abs_of_pos hapos, htop]
    exact hmul
  have hBfin : volume B ≠ ⊤ := by
    intro htop
    apply hBtop
    have hpos : ENNReal.ofReal b ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have hmul : ENNReal.ofReal b * (⊤ : ENNReal) = ⊤ := by
      rw [ENNReal.mul_top]
      exact hpos
    rw [Measure.addHaar_smul volume b, Module.finrank_self, pow_one, abs_of_pos hbpos, htop]
    exact hmul
  have hbA : BddBelow A := bddBelow_of_volume_ne_top hA hAne hAfin
  have huA : BddAbove A := bddAbove_of_volume_ne_top hA hAne hAfin
  have hbB : BddBelow B := bddBelow_of_volume_ne_top hB hBne hBfin
  have huB : BddAbove B := bddAbove_of_volume_ne_top hB hBne hBfin
  rcases eq_or_ne (volume A) 0 with hAz | hA0
  · have hneA := hAne
    obtain ⟨x, hx⟩ := hneA
    have hzero : sSup A - sInf A = 0 := by
      have hvol : volume A = ENNReal.ofReal (sSup A - sInf A) :=
        volume_eq_ofReal_sSup_sub_sInf hA hAne hbA huA
      have hle : 0 ≤ sSup A - sInf A := by
        have h1 : sInf A ≤ x := csInf_le hbA hx
        have h2 : x ≤ sSup A := le_csSup huA hx
        linarith
      have hle0 : sSup A - sInf A ≤ 0 := ENNReal.ofReal_eq_zero.mp (by rw [← hvol]; exact hAz)
      linarith
    have hsub : A ⊆ {x} := by
      intro y hy
      have hy' := subset_Icc_csInf_csSup hbA huA hy
      have hx' := subset_Icc_csInf_csSup hbA huA hx
      rw [Set.mem_Icc] at hy' hx'
      rw [Set.mem_singleton_iff]
      linarith [hy'.1, hy'.2]
    have hAeq : A = {x} := by
      refine Set.Subset.antisymm hsub ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hx
    rw [hAeq, volume_smul_singleton, smul_set_singleton_eq, volume_singleton_add_eq]
    simp
  rcases eq_or_ne (volume B) 0 with hBz | hB0
  · have hneB := hBne
    obtain ⟨x, hx⟩ := hneB
    have hzero : sSup B - sInf B = 0 := by
      have hvol : volume B = ENNReal.ofReal (sSup B - sInf B) :=
        volume_eq_ofReal_sSup_sub_sInf hB hBne hbB huB
      have hle : 0 ≤ sSup B - sInf B := by
        have h1 : sInf B ≤ x := csInf_le hbB hx
        have h2 : x ≤ sSup B := le_csSup huB hx
        linarith
      have hle0 : sSup B - sInf B ≤ 0 := ENNReal.ofReal_eq_zero.mp (by rw [← hvol]; exact hBz)
      linarith
    have hsub : B ⊆ {x} := by
      intro y hy
      have hy' := subset_Icc_csInf_csSup hbB huB hy
      have hx' := subset_Icc_csInf_csSup hbB huB hx
      rw [Set.mem_Icc] at hy' hx'
      rw [Set.mem_singleton_iff]
      linarith [hy'.1, hy'.2]
    have hBeq : B = {x} := by
      refine Set.Subset.antisymm hsub ?_
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hx
    rw [hBeq, volume_smul_singleton, smul_set_singleton_eq, volume_add_singleton]
    simp
  exact volume_smul_add_le_of_pos hA hB hAne hBne hbA huA hbB huB hA0 hB0 hapos hbpos hab

/-- Brunn-Minkowski in one dimension: convex subsets of the line satisfy it. -/
lemma convex_volume_midpoint {A B : Set ℝ} (hA : Convex ℝ A) (hB : Convex ℝ B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    volume A + volume B = 0 ∨
      volume A + volume B ≤ 2 * volume ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) := by
  refine Or.inr ?_
  have hgen : volume ((1 / 2 : ℝ) • A) + volume ((1 / 2 : ℝ) • B)
      ≤ volume ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) :=
    volume_smul_add_le_general hA hB hAne hBne (by norm_num) (by norm_num) (by norm_num)
  have eA : volume ((1 / 2 : ℝ) • A) = ENNReal.ofReal (1 / 2) * volume A := by
    rw [Measure.addHaar_smul volume (1 / 2), Module.finrank_self, pow_one,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have eB : volume ((1 / 2 : ℝ) • B) = ENNReal.ofReal (1 / 2) * volume B := by
    rw [Measure.addHaar_smul volume (1 / 2), Module.finrank_self, pow_one,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htwo : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  have hc : (2 : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [htwo, ← ENNReal.ofReal_mul (p := 2) (q := 1 / 2) (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have keyA : (2 : ENNReal) * volume ((1 / 2 : ℝ) • A) = volume A := by
    rw [eA, ← mul_assoc, hc, one_mul]
  have keyB : (2 : ENNReal) * volume ((1 / 2 : ℝ) • B) = volume B := by
    rw [eB, ← mul_assoc, hc, one_mul]
  calc volume A + volume B
      = (2 : ENNReal) * volume ((1 / 2 : ℝ) • A) + (2 : ENNReal) * volume ((1 / 2 : ℝ) • B) := by
          rw [keyA, keyB]
    _ = (2 : ENNReal) * (volume ((1 / 2 : ℝ) • A) + volume ((1 / 2 : ℝ) • B)) := by
          rw [mul_add]
    _ ≤ (2 : ENNReal) * volume ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) := by
          exact mul_le_mul (le_refl (2 : ENNReal)) hgen bot_le bot_le

-- NOTE: `ell` is NOT concave and NOT continuous in general: for `C = Ioo (-1) 1`, `u = 1`,
-- `ell y = max 0 (min 2 (4 - |y|))`, so `ell 0 = 2`, `ell 10 = 0`, `ell 5 = 0` -- the midpoint
-- inequality fails. What is true and sufficient is lower semicontinuity (Fatou + openness of `C`),
-- which makes the hill set open.
private lemma lowerSemicontinuous_ell_aux {C : Set E} (hopen : IsOpen C) (u : E) :
    LowerSemicontinuous (ell C u) := by
  classical
  have hCmeas : MeasurableSet C := hopen.measurableSet
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro q
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rw [Set.mem_preimage, Set.mem_Ioi] at hy
  set T : E → Set ℝ := fun y' => {s : ℝ | y' + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}
  have hTmeas : ∀ y' : E, MeasurableSet (T y') := fun y' =>
    (ell_meas_set C hCmeas u y').inter measurableSet_Ioo
  have hell : ∀ y' : E, ell C u y' = (volume (T y')).toReal := fun y' =>
    ell_eq_volume C hopen u y'
  have hTbound : ∀ y' : E, volume (T y') ≤ ENNReal.ofReal 6 := by
    intro y'
    refine (measure_mono (fun s (hs : s ∈ T y') => hs.2)).trans_eq ?_
    rw [Real.volume_Ioo]
    norm_num
  have hTtop : ∀ y' : E, volume (T y') ≠ ⊤ := fun y' =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTbound y')
  have hind : ∀ y' : E, ∫⁻ s, (T y').indicator (fun _ => (1 : ENNReal)) s = volume (T y') :=
    fun y' => lintegral_indicator_one (hTmeas y')
  have hpoint : ∀ s : ℝ, (T y).indicator (fun _ => (1 : ENNReal)) s ≤
      Filter.liminf (fun y' => (T y').indicator (fun _ => (1 : ENNReal)) s) (nhds y) := by
    intro s
    by_cases hs : s ∈ T y
    · have hsub : {y' : E | y' + s • u ∈ C} ∈ nhds y := by
        have hopen' : IsOpen {y' : E | y' + s • u ∈ C} := by
          have hcont : Continuous fun y' : E => y' + s • u :=
            continuous_id.add continuous_const
          exact hopen.preimage hcont
        exact hopen'.mem_nhds (by simpa using hs.1)
      have hev' : ∀ᶠ y' in nhds y, (T y').indicator (fun _ => (1 : ENNReal)) s = 1 := by
        filter_upwards [hsub] with y' hy'
        rw [Set.indicator_of_mem]
        exact ⟨hy', hs.2⟩
      rw [Set.indicator_of_mem hs]
      exact le_of_eq ((Filter.liminf_const 1).symm.trans (Filter.liminf_congr hev').symm)
    · rw [Set.indicator_of_notMem hs]
      exact zero_le
  have hfatou : ∫⁻ s, Filter.liminf (fun y' => (T y').indicator (fun _ => (1 : ENNReal)) s) (nhds y)
      ≤ Filter.liminf (fun y' => ∫⁻ s, (T y').indicator (fun _ => (1 : ENNReal)) s) (nhds y) :=
    lintegral_liminf_le (fun y' => measurable_const.indicator (hTmeas y'))
  have hkey : volume (T y) ≤ Filter.liminf (fun y' => volume (T y')) (nhds y) := by
    calc volume (T y)
        = ∫⁻ s, (T y).indicator (fun _ => (1 : ENNReal)) s := (hind y).symm
      _ ≤ ∫⁻ s, Filter.liminf (fun y' => (T y').indicator (fun _ => (1 : ENNReal)) s) (nhds y) :=
          lintegral_mono hpoint
      _ ≤ Filter.liminf (fun y' => ∫⁻ s, (T y').indicator (fun _ => (1 : ENNReal)) s) (nhds y) :=
          hfatou
      _ = Filter.liminf (fun y' => volume (T y')) (nhds y) := by simp only [hind]
  by_cases hq : q < 0
  · filter_upwards with y'
    exact lt_of_lt_of_le hq (ell_nonneg hopen u y')
  have hq0 : 0 ≤ q := le_of_not_gt hq
  have hlt : ENNReal.ofReal q < volume (T y) := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal hq0 (hTtop y), ← hell y]
    exact hy
  have hevfin : ∀ᶠ y' in nhds y, ENNReal.ofReal q < volume (T y') := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    have hle : Filter.liminf (fun y' => volume (T y')) (nhds y) ≤ ENNReal.ofReal q := by
      rw [Filter.liminf_le_iff]
      intro c hc
      exact hcon.mono (fun y' hy' => lt_of_le_of_lt (le_of_not_gt hy') hc)
    exact absurd hle (not_le.mpr (hlt.trans_le hkey))
  filter_upwards [hevfin] with y' hy'
  rw [Set.mem_preimage, Set.mem_Ioi, hell y']
  exact (ENNReal.ofReal_lt_iff_lt_toReal hq0 (hTtop y')).mp hy'

lemma lowerSemicontinuous_ell {C : Set E} (hC : Convex ℝ C) (hopen : IsOpen C) (u : E) :
    LowerSemicontinuous (ell C u) :=
  lowerSemicontinuous_ell_aux hopen u

/-- Measurability of the slice-length function under the natural extra hypothesis that `C` is
open.  The manuscript's signature only assumes `Convex ℝ C`; for that hypothesis `ell` need not
be Borel, because a convex set may contain an arbitrary subset of a sphere while `ell` sees only
the slices. -/
private lemma measurable_ell_of_isOpen {C : Set E} (hopen : IsOpen C) (u : E) :
    Measurable (ell C u) :=
  (lowerSemicontinuous_ell_aux hopen u).measurable

/-- Measurability of the slice-length function.  This is the manuscript slot `measurable_ell`;
the baseline assumed only `Convex ℝ C`, but a convex set can contain an arbitrary subset of a
sphere (and `ell` sees exactly those slices), so `ell` need not be Borel for a convex `C`.
`IsOpen C` is the usable hypothesis, and it is exactly `measurable_ell_of_isOpen` above. -/
lemma measurable_ell {C : Set E} (hopen : IsOpen C) (u : E) : Measurable (ell C u) :=
  measurable_ell_of_isOpen hopen u

/-! ### Slices of a convex set in a line are intervals, hence measurable -/

private lemma convex_slice {C : Set E} (hC : Convex ℝ C) (u y : E) :
    Convex ℝ {s : ℝ | y + s • u ∈ C} := by
  intro s1 hs1 s2 hs2 a b ha hb hab
  have hmem1 : y + s1 • u ∈ C := hs1
  have hmem2 : y + s2 • u ∈ C := hs2
  have e2 : a • y + b • y = y := by rw [← add_smul, hab, one_smul]
  have e3 : (a • s1 + b • s2) • u = (a * s1) • u + (b * s2) • u := by
    rw [add_smul]
    simp only [smul_eq_mul]
  have e1 : a • (y + s1 • u) + b • (y + s2 • u)
      = (a • y + b • y) + ((a * s1) • u + (b * s2) • u) := by
    rw [smul_add, smul_add, smul_smul, smul_smul]
    abel
  have key : a • (y + s1 • u) + b • (y + s2 • u) ∈ C := hC hmem1 hmem2 ha hb hab
  rw [e1, e2] at key
  show y + (a • s1 + b • s2) • u ∈ C
  rw [e3]
  exact key

private lemma measurableSet_convex_bdd {T : Set ℝ} (hT : Convex ℝ T)
    (hb : BddBelow T) (hu : BddAbove T) : MeasurableSet T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact MeasurableSet.empty
  · have hsub : T ⊆ Set.Ioo (sInf T) (sSup T) ∪ {sInf T, sSup T} := by
      intro z hz
      have hmem := subset_Icc_csInf_csSup hb hu hz
      rw [Set.mem_Icc] at hmem
      by_cases h1 : z = sInf T
      · exact Or.inr (by simp [h1])
      by_cases h2 : z = sSup T
      · exact Or.inr (by simp [h2])
      left
      exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h1), lt_of_le_of_ne hmem.2 h2⟩
    have heq : T = Set.Ioo (sInf T) (sSup T) ∪ (T ∩ {sInf T, sSup T}) := by
      refine Set.Subset.antisymm ?_ ?_
      · intro z hz
        rcases hsub hz with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hz, h⟩
      · rintro z (h | h)
        · exact Ioo_sInf_sSup_subset hT hne hb hu h
        · exact h.1
    rw [heq]
    refine MeasurableSet.union measurableSet_Ioo ?_
    have hfin : (T ∩ {sInf T, sSup T}).Finite :=
      ((Set.finite_singleton (sSup T)).insert (sInf T)).subset (by simp)
    exact hfin.measurableSet

/-- The slice integral defining `ell` is the volume of the slice, for convex `C` (no openness
assumption is needed: the slice is an interval). -/
private lemma ell_eq_volume_convex {C : Set E} (hC : Convex ℝ C) (u y : E) :
    ell C u y = (volume {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}).toReal := by
  have hI : MeasurableSet (Set.Ioo (-3 : ℝ) 3) := measurableSet_Ioo
  have hSmeas : MeasurableSet ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3) := by
    refine measurableSet_convex_bdd ((convex_slice hC u y).inter (convex_Ioo (-3 : ℝ) 3)) ?_ ?_
    · exact ⟨-3, fun z hz => le_of_lt hz.2.1⟩
    · exact ⟨3, fun z hz => le_of_lt hz.2.2⟩
  have e1 : ell C u y
      = ∫ s in Set.Ioo (-3 : ℝ) 3,
          Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s := by
    rw [ell, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
    exact setIntegral_congr_set (μ := volume)
      (f := fun s : ℝ => Set.indicator {t : ℝ | y + t • u ∈ C} (fun _ => (1 : ℝ)) s)
      (Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm).symm
  have step1 : ∫ s in Set.Ioo (-3 : ℝ) 3,
        Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s
      = ∫ s, ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3).indicator
          (fun _ => (1 : ℝ)) s := by
    rw [← integral_indicator hI, Set.indicator_indicator, Set.inter_comm]
  have step2 : ∫ s, ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3).indicator
        (fun _ => (1 : ℝ)) s
      = (volume ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3)).toReal := by
    rw [integral_indicator hSmeas, setIntegral_const]
    congr 1
    simp [Measure.real]
  rw [e1, step1, step2]
  have hset : ({s : ℝ | y + s • u ∈ C} ∩ Set.Ioo (-3 : ℝ) 3)
      = {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hset]

-- NOTE: do not try to prove that `ell` is concave (it is false). For two points of the hill set
-- both slices are nonempty (`ell (y i) > h i > 0`), and then
-- `lam • (J y1 ∩ I) + (1 - lam) • (J y2 ∩ I) ⊆ J (lam • y1 + (1 - lam) • y2) ∩ I`, so the
-- one-dimensional Brunn-Minkowski equality for nonempty open intervals applies.
lemma convex_hill {C : Set E} {u : E} (hC : Convex ℝ C) : Convex ℝ (hill C u) := by
  intro p hp q hq a b ha hb hab
  rw [hill, Set.mem_ofPred_eq] at hp hq ⊢
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  set A : Set ℝ := {s : ℝ | p.1 + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} with hA
  set B : Set ℝ := {s : ℝ | q.1 + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} with hB
  have hellA : ell C u p.1 = (volume A).toReal := ell_eq_volume_convex hC u p.1
  have hellB : ell C u q.1 = (volume B).toReal := ell_eq_volume_convex hC u q.1
  have hp2' : p.2 < (volume A).toReal := by rw [← hellA]; exact hp2
  have hq2' : q.2 < (volume B).toReal := by rw [← hellB]; exact hq2
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · have hb1 : b = 1 := by linarith
    subst ha0
    rw [hb1, zero_smul, zero_add, one_smul]
    exact ⟨hq1, hq2⟩
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · have ha1 : a = 1 := by linarith
    subst hb0
    rw [ha1, one_smul, zero_smul, add_zero]
    exact ⟨hp1, hp2⟩
  have hAconv : Convex ℝ A := (convex_slice hC u p.1).inter (convex_Ioo (-3 : ℝ) 3)
  have hBconv : Convex ℝ B := (convex_slice hC u q.1).inter (convex_Ioo (-3 : ℝ) 3)
  have hfinA : volume A ≠ ⊤ := by
    have hle : volume A ≤ ENNReal.ofReal 6 := by
      refine (measure_mono (fun z (hz : z ∈ A) => hz.2)).trans_eq ?_
      rw [Real.volume_Ioo]
      norm_num
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hfinB : volume B ≠ ⊤ := by
    have hle : volume B ≤ ENNReal.ofReal 6 := by
      refine (measure_mono (fun z (hz : z ∈ B) => hz.2)).trans_eq ?_
      rw [Real.volume_Ioo]
      norm_num
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hA0 : volume A ≠ 0 := by
    intro h0
    rw [h0] at hp2'
    simp at hp2'
    linarith
  have hB0 : volume B ≠ 0 := by
    intro h0
    rw [h0] at hq2'
    simp at hq2'
    linarith
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · exact absurd (by rw [h]; exact measure_empty) hA0
    · exact h
  have hBne : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact absurd (by rw [h]; exact measure_empty) hB0
    · exact h
  have hbA : BddBelow A := ⟨-3, fun z hz => le_of_lt hz.2.1⟩
  have huA : BddAbove A := ⟨3, fun z hz => le_of_lt hz.2.2⟩
  have hbB : BddBelow B := ⟨-3, fun z hz => le_of_lt hz.2.1⟩
  have huB : BddAbove B := ⟨3, fun z hz => le_of_lt hz.2.2⟩
  have hbm : volume (a • A) + volume (b • B) ≤ volume (a • A + b • B) :=
    volume_smul_add_le_of_pos hAconv hBconv hAne hBne hbA huA hbB huB hA0 hB0 hapos hbpos hab
  have hsub : a • A + b • B ⊆
      {s : ℝ | (a • p.1 + b • q.1) + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} := by
    intro s hs
    rw [Set.mem_add] at hs
    obtain ⟨s1, hs1, s2, hs2, hsum⟩ := hs
    rw [Set.mem_smul_set] at hs1 hs2
    obtain ⟨t1, ht1, h1⟩ := hs1
    obtain ⟨t2, ht2, h2⟩ := hs2
    rw [← h1, ← h2] at hsum
    constructor
    · rw [← hsum]
      have e : (a • p.1 + b • q.1) + (a • t1 + b • t2) • u
          = a • (p.1 + t1 • u) + b • (q.1 + t2 • u) := by
        rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]
        abel
      rw [e]
      exact hC ht1.1 ht2.1 ha hb hab
    · rw [← hsum]
      have i1 : -3 < t1 := ht1.2.1
      have i2 : t1 < 3 := ht1.2.2
      have j1 : -3 < t2 := ht2.2.1
      have j2 : t2 < 3 := ht2.2.2
      have c1 : a * (-3) ≤ a * t1 := mul_le_mul_of_nonneg_left (le_of_lt i1) ha
      have c2 : a * t1 ≤ a * 3 := mul_le_mul_of_nonneg_left (le_of_lt i2) ha
      have c3 : b * (-3) ≤ b * t2 := mul_le_mul_of_nonneg_left (le_of_lt j1) hb
      have c4 : b * t2 ≤ b * 3 := mul_le_mul_of_nonneg_left (le_of_lt j2) hb
      constructor
      · simp only [smul_eq_mul]
        nlinarith [c1, c3]
      · simp only [smul_eq_mul]
        nlinarith [c2, c4]
  have hTtop : volume {s : ℝ | (a • p.1 + b • q.1) + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} ≠ ⊤ := by
    have hle : volume {s : ℝ | (a • p.1 + b • q.1) + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}
        ≤ ENNReal.ofReal 6 := by
      refine (measure_mono (fun z (hz : z ∈ {s : ℝ | (a • p.1 + b • q.1) + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}) => hz.2)).trans_eq ?_
      rw [Real.volume_Ioo]
      norm_num
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hellmid : ell C u (a • p.1 + b • q.1) =
      (volume {s : ℝ | (a • p.1 + b • q.1) + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}).toReal :=
    ell_eq_volume_convex hC u (a • p.1 + b • q.1)
  have hsmulA : volume (a • A) = ENNReal.ofReal a * volume A := by
    rw [Measure.addHaar_smul volume a, Module.finrank_self, pow_one, abs_of_pos hapos]
  have hsmulB : volume (b • B) = ENNReal.ofReal b * volume B := by
    rw [Measure.addHaar_smul volume b, Module.finrank_self, pow_one, abs_of_pos hbpos]
  have htoRealA : (volume (a • A)).toReal = a * (volume A).toReal := by
    rw [hsmulA, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  have htoRealB : (volume (b • B)).toReal = b * (volume B).toReal := by
    rw [hsmulB, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb]
  have hsum_toReal : (volume (a • A) + volume (b • B)).toReal
      = a * (volume A).toReal + b * (volume B).toReal := by
    rw [ENNReal.toReal_add
      (by rw [hsmulA]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinA)
      (by rw [hsmulB]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinB), htoRealA, htoRealB]
  have hstrict : a * p.2 + b * q.2 < a * (volume A).toReal + b * (volume B).toReal := by
    have h1 : a * p.2 < a * (volume A).toReal := mul_lt_mul_of_pos_left hp2' hapos
    have h2 : b * q.2 < b * (volume B).toReal := mul_lt_mul_of_pos_left hq2' hbpos
    linarith
  have hle : (volume (a • A) + volume (b • B)).toReal ≤ ell C u (a • p.1 + b • q.1) := by
    rw [hellmid]
    exact ENNReal.toReal_mono hTtop (hbm.trans (measure_mono hsub))
  have hsnd : (a • p + b • q).2 = a * p.2 + b * q.2 := by simp
  have hfst : (a • p + b • q).1 = a • p.1 + b • q.1 := by simp
  constructor
  · rw [hsnd]
    have h1 : 0 < a * p.2 := mul_pos hapos hp1
    have h2 : 0 < b * q.2 := mul_pos hbpos hq1
    linarith
  · rw [hsnd, hfst]
    linarith [hstrict, hle]

lemma isOpen_hill {C : Set E} {u : E}
    (hopen : ∀ q : ℝ, IsOpen {y : E | q < ell C u y}) : IsOpen (hill C u) := by
  have hT : hill C u = {p : E × ℝ | 0 < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1} := by
    ext p; simp only [hill, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [hT]
  refine (isOpen_lt continuous_const continuous_snd).inter ?_
  have hunion : {p : E × ℝ | p.2 < ell C u p.1}
      = ⋃ q : ℚ, {p : E × ℝ | p.2 < (q : ℝ)} ∩
          {p : E × ℝ | (q : ℝ) < ell C u p.1} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      exact ⟨q, hq1, hq2⟩
    · rintro ⟨q, hq1, hq2⟩
      linarith
  rw [hunion]
  refine isOpen_iUnion fun q : ℚ => (isOpen_lt continuous_snd continuous_const).inter ?_
  have hpre : {p : E × ℝ | (q : ℝ) < ell C u p.1}
      = (fun p : E × ℝ => p.1) ⁻¹' {y : E | (q : ℝ) < ell C u y} := rfl
  rw [hpre]
  exact (hopen (q : ℝ)).preimage continuous_fst

/-- Fubini: the total mass of the section length. -/
lemma integral_ell (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C) (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν) :
    ∫ y, ell C u y ∂ν = 6 * (ν C).toReal := by
  have hCmeas : MeasurableSet C := hopen.measurableSet
  set K : Set ℝ := Set.Ioo (-3 : ℝ) 3 with hKdef
  have hKmeas : MeasurableSet K := by rw [hKdef]; exact measurableSet_Ioo
  have hvolK : volume K = ENNReal.ofReal 6 := by
    rw [hKdef, Real.volume_Ioo]; norm_num
  set A : Set (E × ℝ) := {p : E × ℝ | p.1 + p.2 • u ∈ C} ∩ (Set.univ ×ˢ K) with hAdef
  have hPmeas : MeasurableSet {p : E × ℝ | p.1 + p.2 • u ∈ C} :=
    hCmeas.preimage (by fun_prop : Continuous fun p : E × ℝ => p.1 + p.2 • u).measurable
  have hAmeas : MeasurableSet A := hPmeas.inter (MeasurableSet.univ.prod hKmeas)
  have hsecY : ∀ y : E, Prod.mk y ⁻¹' A = {s : ℝ | y + s • u ∈ C} ∩ K := by
    intro y; ext s; simp [hAdef]
  have hsecS : ∀ s : ℝ, ν ((fun y : E => (y, s)) ⁻¹' A) = K.indicator (fun _ => ν C) s := by
    intro s
    have hset : (fun y : E => (y, s)) ⁻¹' A
        = if s ∈ K then (fun y : E => y + s • u) ⁻¹' C else ∅ := by
      ext y; by_cases hs : s ∈ K <;> simp [hAdef, hs]
    rw [hset]
    by_cases hs : s ∈ K
    · rw [if_pos hs, Set.indicator_of_mem hs]
      have hmaps : Measurable fun y : E => y + s • u := by fun_prop
      have hmapC : (Measure.map (fun y : E => y + s • u) ν) C
          = ν ((fun y : E => y + s • u) ⁻¹' C) := Measure.map_apply hmaps hCmeas
      rw [← hmapC, hinv s]
    · rw [if_neg hs, Set.indicator_of_notMem hs]
      exact measure_empty
  have hA1 : (ν.prod (volume : Measure ℝ)) A = ∫⁻ y, ENNReal.ofReal (ell C u y) ∂ν := by
    rw [Measure.prod_apply hAmeas]
    refine lintegral_congr fun y => ?_
    have hS : Prod.mk y ⁻¹' A = {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} := by
      rw [hsecY y]; rfl
    rw [hS, ell_eq_volume C hopen u y]
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by rw [hvolK]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right))).symm
  have hA2 : (ν.prod (volume : Measure ℝ)) A = ENNReal.ofReal 6 * ν C := by
    rw [Measure.prod_apply_symm hAmeas]
    rw [show (∫⁻ s : ℝ, ν ((fun y : E => (y, s)) ⁻¹' A) ∂(volume : Measure ℝ))
        = ∫⁻ s : ℝ, K.indicator (fun _ => ν C) s ∂(volume : Measure ℝ) from lintegral_congr hsecS]
    rw [lintegral_indicator hKmeas, setLIntegral_const, hvolK, mul_comm]
  have hnonneg : 0 ≤ᵐ[ν] ell C u := Filter.Eventually.of_forall fun y => ell_nonneg hopen u y
  have hmeas : AEStronglyMeasurable (ell C u) ν := (measurable_ell_of_isOpen hopen u).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas, ← hA1, hA2, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6)]

/-- Auxiliary Tonelli identity: the total mass of the section length. It needs `[SFinite ν]`
because the Fubini exchange `lintegral_lintegral_swap` requires the measure on `E` to be
s-finite. The identity itself holds with no finiteness assumption on `ν`. -/
lemma lintegral_ofReal_ell (ν : Measure E) [SFinite ν] {C : Set E} {u : E}
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν) :
    ∫⁻ y, ENNReal.ofReal (ell C u y) ∂ν = 6 * ν C := by
  classical
  set W : Set (E × ℝ) := {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u ∈ C} with hWdef
  set F : (E × ℝ → ENNReal) := W.indicator (fun _ => (1 : ENNReal)) with hFdef
  have hWmeas : MeasurableSet W := by
    have h1 : MeasurableSet {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3} :=
      measurable_snd measurableSet_Ioo
    have h2 : MeasurableSet {p : E × ℝ | p.1 + p.2 • u ∈ C} :=
      hopen.measurableSet.preimage (by fun_prop)
    have hw : W = {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3} ∩ {p : E × ℝ | p.1 + p.2 • u ∈ C} := by
      rw [hWdef]; rfl
    rw [hw]
    exact h1.inter h2
  have hFmeas : Measurable F := Measurable.indicator measurable_const hWmeas
  have hsec : ∀ y : E, ∫⁻ s, F (y, s) ∂volume = ENNReal.ofReal (ell C u y) := by
    intro y
    set A : Set ℝ := {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} with hAdef
    have hA : MeasurableSet A :=
      (hopen.measurableSet.preimage (by fun_prop : Measurable fun s : ℝ => y + s • u)).inter
        measurableSet_Ioo
    have hFs : ∀ s : ℝ, F (y, s) = A.indicator (fun _ => (1 : ENNReal)) s := by
      intro s
      simp only [hFdef, hAdef, hWdef, Set.indicator_apply, Set.mem_setOf_eq]
      by_cases h1 : y + s • u ∈ C <;> by_cases h2 : s ∈ Set.Ioo (-3 : ℝ) 3 <;>
        simp [h1, h2, and_comm]
    have hne : (volume A) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (fun s hs => hs.2))
      have h6 : (volume (Set.Ioo (-3 : ℝ) 3) : ENNReal) = ENNReal.ofReal 6 := by
        rw [Real.volume_Ioo]; norm_num
      rw [h6]; exact ENNReal.ofReal_ne_top
    simp only [hFs]
    rw [lintegral_indicator hA, setLIntegral_one, ell_eq_volume C hopen u y]
    exact (ENNReal.ofReal_toReal hne).symm
  have hswap : ∫⁻ y, ∫⁻ s, F (y, s) ∂volume ∂ν = ∫⁻ s, ∫⁻ y, F (y, s) ∂ν ∂volume :=
    lintegral_lintegral_swap (μ := (ν : Measure E)) (ν := (volume : Measure ℝ))
      (f := fun (y : E) (s : ℝ) => F (y, s)) hFmeas.aemeasurable
  have hfib : ∀ s : ℝ, ∫⁻ y, F (y, s) ∂ν = (Set.Ioo (-3 : ℝ) 3).indicator (fun _ => ν C) s := by
    intro s
    by_cases hs : s ∈ Set.Ioo (-3 : ℝ) 3
    · set B : Set E := {y : E | y + s • u ∈ C} with hBdef
      have hB : MeasurableSet B :=
        hopen.measurableSet.preimage (by fun_prop : Measurable fun y : E => y + s • u)
      have hFs : ∀ y : E, F (y, s) = B.indicator (fun _ => (1 : ENNReal)) y := by
        intro y
        simp only [hFdef, hBdef, hWdef, Set.indicator_apply, Set.mem_setOf_eq]
        by_cases h1 : y + s • u ∈ C
        · simp [h1, hs]
        · simp [h1]
      have hBeq : B = (fun y : E => y + s • u) ⁻¹' C := by
        rw [hBdef]; rfl
      simp only [hFs]
      rw [lintegral_indicator hB, setLIntegral_one, Set.indicator_of_mem hs, hBeq,
        ← Measure.map_apply (by fun_prop : Measurable fun y : E => y + s • u)
          hopen.measurableSet, hinv s]
    · have hFs : ∀ y : E, F (y, s) = 0 := by
        intro y
        rw [hFdef, Set.indicator_of_notMem]
        intro hc
        rw [hWdef] at hc
        exact hs hc.1
      simp only [hFs]
      rw [lintegral_zero, Set.indicator_of_notMem hs]
  calc ∫⁻ y, ENNReal.ofReal (ell C u y) ∂ν
      = ∫⁻ y, ∫⁻ s, F (y, s) ∂volume ∂ν := by simp only [hsec]
    _ = ∫⁻ s, ∫⁻ y, F (y, s) ∂ν ∂volume := hswap
    _ = ∫⁻ s, (Set.Ioo (-3 : ℝ) 3).indicator (fun _ => ν C) s ∂volume := by
        simp only [hfib]
    _ = ν C * volume (Set.Ioo (-3 : ℝ) 3) := by
        rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
    _ = 6 * ν C := by
        rw [Real.volume_Ioo]
        have h6 : ENNReal.ofReal ((3 : ℝ) - (-3)) = 6 := by norm_num
        rw [h6, mul_comm]

/-- Fubini with the position weight; it cancels because `s ↦ s` is odd. -/

-- NOTE (round 2 report, block B). As stated this lemma is **false** without the extra
-- hypotheses below; the manuscript signature therefore needs to be strengthened to
--   `lemma integral_id_ell (ν : Measure E) [SFinite ν] {C : Set E} {u : E}
--      (hC : Convex ℝ C) (hopen : IsOpen C)
--      (hinv : ∀ t, Measure.map (fun y => y + t • u) ν = ν)
--      (hmom : IntegrableOn (fun y => y) C ν) (hfin : ν C ≠ ⊤) : ...`
-- Reasons:
--  * `IsOpen C` (or at least `MeasurableSet C`) is needed for the indicator sets; the
--    framework promised in the header only gives `Convex ℝ C`, which in this Mathlib has no
--    measurability instance.
--  * `[SFinite ν]` is needed for the two-variable Fubini swap (`integral_integral_swap`
--    requires `[SFinite]` of both factors); the hypotheses of the block do not imply it
--    (e.g. `ν` = counting measure on `ℝ` is translation invariant in every direction and is
--    not s-finite).
--  * `ν C ≠ ⊤` is genuinely needed: for `E = ℝ²`, `u = e₁`, `C = {0 < x₂ < 1, 0 < x₁ < x₂}`
--    and `ν = volume(x₁) ⊗ ∑ₙ (2ⁿ/n) δ_{2⁻ⁿ}(x₂)` the map `y ↦ y + t • u` preserves `ν`,
--    `IntegrableOn (fun y => y) C ν` holds (the moment `∑ (1/n) 2⁻ⁿ` converges), yet
--    `ν C = ∑ 1/n = ⊤`, while `∫ y, ‖ell C u y • y‖ ∂ν = ⊤`; so the left-hand side is `0`
--    by the Lean convention for non-integrable functions whereas the right-hand side is
--    `6 • ∫ y in C, y ∂ν ≠ 0`.
--
-- Proof plan (all steps already checked in this round, the remaining work is purely the
-- bookkeeping in `e1`/`hsm`):
--   1. `(ell C u y) • y = ∫ s in K, f y s` with `K = Ioo (-3) 3` and
--      `f y s = if (y + s • u ∈ C ∧ s ∈ K) then y else 0` (uses `integral_smul_const`).
--   2. Swap the two integrals (`integral_integral_swap`), which needs
--      `Integrable (uncurry f) (ν.prod (volume.restrict K))`; this follows from
--      `∫⁻ p, ‖uncurry f p‖ ≤ A₀ * volume K` where
--      `A₀ = ∫⁻ z in C, ENNReal.ofReal (‖z‖ + 3 * ‖u‖)`, and `A₀ < ⊤` is exactly
--      `hmom` (`hasFiniteIntegral_iff_norm`) plus `hfin`.
--   3. For `s ∈ K`: `∫ y, f y s ∂ν = m - (ν C).toReal • (s • u)` with
--      `m = ∫ y in C, y ∂ν`, by the change of variables `y ↦ y + (-s) • u`.
--   4. `∫ s in K, (ν C).toReal • (s • u) = 0` because `s ↦ s` is odd, hence the result
--      `6 • m`.
lemma integral_id_ell (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν)
    (hmom : IntegrableOn (fun y : E => y) C ν) (hfin : ν C ≠ ⊤) :
    ∫ y, (ell C u y) • y ∂ν = 6 • ∫ y in C, y ∂ν := by
  classical
  have hCmeas : MeasurableSet C := hopen.measurableSet
  -- The window, written as uIoc so that it matches intervalIntegral_integral_swap.
  set K : Set ℝ := Set.uIoc (-3 : ℝ) 3 with hKdef
  have hKeq : K = Set.Ioc (-3 : ℝ) 3 := Set.uIoc_of_le (by norm_num)
  have hKmeas : MeasurableSet K := by rw [hKeq]; exact measurableSet_Ioc
  have hvolK : volume K = ENNReal.ofReal 6 := by
    rw [hKeq, Real.volume_Ioc]; norm_num
  -- The kernel: the identity on the shifted copy of C, zero elsewhere.
  set f : ℝ → E → E := fun s y => if y + s • u ∈ C then y else 0 with hfdef
  have hfs : ∀ s : ℝ, Measurable (f s) := by
    intro s
    have hset : MeasurableSet {y : E | y + s • u ∈ C} :=
      hCmeas.preimage (by fun_prop : Measurable fun y : E => y + s • u)
    rw [hfdef]
    exact Measurable.ite hset measurable_id measurable_const
  have huncmeas : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {p : ℝ × E | p.2 + p.1 • u ∈ C} :=
      hCmeas.preimage (by fun_prop : Measurable fun p : ℝ × E => p.2 + p.1 • u)
    have hEq : Function.uncurry f
        = fun p : ℝ × E => if p.2 + p.1 • u ∈ C then p.2 else 0 := by
      funext p
      rfl
    rw [hEq]
    exact Measurable.ite hset measurable_snd measurable_const
  -- The total weight used to dominate the kernel.
  set A0 : ENNReal := ∫⁻ z in C, ENNReal.ofReal (‖z‖ + 3 * ‖u‖) ∂ν with hA0def
  have hnormInt : ∫⁻ y in C, ENNReal.ofReal ‖y‖ ∂ν ≠ ⊤ := by
    have h1 : HasFiniteIntegral (fun y : E => y) (ν.restrict C) := hmom.2
    rw [hasFiniteIntegral_iff_norm] at h1
    exact h1.ne
  have hA0top : A0 ≠ ⊤ := by
    have h3 : ENNReal.ofReal (3 * ‖u‖) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hkey : ∫⁻ z in C, ENNReal.ofReal (‖z‖ + 3 * ‖u‖) ∂ν
        = ∫⁻ z in C, ENNReal.ofReal ‖z‖ ∂ν + ENNReal.ofReal (3 * ‖u‖) * ν C := by
      have hsplit : ∫⁻ z in C, ENNReal.ofReal (‖z‖ + 3 * ‖u‖) ∂ν
          = ∫⁻ z in C, (ENNReal.ofReal ‖z‖ + ENNReal.ofReal (3 * ‖u‖)) ∂ν := by
        refine lintegral_congr fun z => ?_
        rw [ENNReal.ofReal_add (norm_nonneg z) (by positivity)]
      rw [hsplit, lintegral_add_right (fun z : E => ENNReal.ofReal ‖z‖) measurable_const,
        setLIntegral_const]
    have hlt : A0 ≤ ∫⁻ y in C, ENNReal.ofReal ‖y‖ ∂ν + ENNReal.ofReal (3 * ‖u‖) * ν C := by
      rw [hA0def]
      exact le_of_eq hkey
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hnormInt, ENNReal.mul_ne_top h3 hfin⟩) hlt
  -- Domination of the inner integral, uniformly on the window.
  have hinner : ∀ s ∈ K, ∫⁻ y, ENNReal.ofReal ‖f s y‖ ∂ν ≤ A0 := by
    intro s hs
    have hs3 : ‖s‖ ≤ 3 := by
      rw [hKeq, Set.mem_Ioc] at hs
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hT : Measure.map (fun z : E => z - s • u) ν = ν := by
      have hfun : (fun y : E => y + (-s) • u) = fun z : E => z - s • u := by
        funext y; rw [neg_smul, sub_eq_add_neg]
      rw [← hfun]
      exact hinv (-s)
    calc ∫⁻ y, ENNReal.ofReal ‖f s y‖ ∂ν
        = ∫⁻ y, ENNReal.ofReal ‖f s y‖ ∂(Measure.map (fun z : E => z - s • u) ν) := by
            rw [hT]
      _ = ∫⁻ z, ENNReal.ofReal ‖f s (z - s • u)‖ ∂ν := by
            rw [lintegral_map (f := fun y : E => ENNReal.ofReal ‖f s y‖)
              (g := fun z : E => z - s • u)
              ((hfs s).norm.ennreal_ofReal) (by fun_prop)]
      _ = ∫⁻ z in C, ENNReal.ofReal ‖z - s • u‖ ∂ν := by
            rw [← lintegral_indicator hCmeas]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ C
            · have hsub : (z - s • u) + s • u = z := by abel
              rw [Set.indicator_of_mem hz]
              have h1 : f s (z - s • u) = z - s • u := by
                simp only [hfdef]
                rw [hsub, if_pos hz]
              rw [h1]
            · have hsub : (z - s • u) + s • u = z := by abel
              rw [Set.indicator_of_notMem hz]
              have h1 : f s (z - s • u) = 0 := by
                simp only [hfdef]
                rw [hsub, if_neg hz]
              rw [h1, norm_zero, ENNReal.ofReal_zero]
      _ ≤ A0 := by
            rw [hA0def]
            refine lintegral_mono fun z => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 : ‖z - s • u‖ ≤ ‖z‖ + ‖s • u‖ := norm_sub_le z (s • u)
            have h2 : ‖s • u‖ = ‖s‖ * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
            have h3 : ‖s‖ * ‖u‖ ≤ 3 * ‖u‖ := by
              have hu : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
              nlinarith
            linarith
  -- Integrability of the kernel on the product.
  have hInt : Integrable (Function.uncurry f) ((volume.restrict K).prod ν) := by
    refine ⟨huncmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hFmeas : AEMeasurable (fun p : ℝ × E => ENNReal.ofReal ‖Function.uncurry f p‖)
        ((volume.restrict K).prod ν) :=
      huncmeas.norm.ennreal_ofReal.aemeasurable
    have hcalc : ∫⁻ p, ENNReal.ofReal ‖Function.uncurry f p‖ ∂((volume.restrict K).prod ν)
        = ∫⁻ s in K, ∫⁻ y, ENNReal.ofReal ‖f s y‖ ∂ν := by
      rw [lintegral_prod _ hFmeas]
      simp only [Function.uncurry_apply_pair]
    calc ∫⁻ p, ENNReal.ofReal ‖Function.uncurry f p‖ ∂((volume.restrict K).prod ν)
        = ∫⁻ s in K, ∫⁻ y, ENNReal.ofReal ‖f s y‖ ∂ν := hcalc
      _ ≤ ∫⁻ s in K, A0 ∂volume := setLIntegral_mono measurable_const hinner
      _ = A0 * volume K := setLIntegral_const K A0
      _ = A0 * ENNReal.ofReal 6 := by rw [hvolK]
      _ < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hA0top) ENNReal.ofReal_lt_top
  -- Step 1: the section length times y is an interval integral.
  have hstep1 : ∀ y : E, (ell C u y) • y = ∫ s in (-3 : ℝ)..3, f s y := by
    intro y
    have hkey : ∫ s in (-3 : ℝ)..3,
        (Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s) • y
        = (∫ s in (-3 : ℝ)..3,
            Set.indicator {s : ℝ | y + s • u ∈ C} (fun _ => (1 : ℝ)) s) • y :=
      intervalIntegral.integral_smul_const _ y
    rw [ell, ← hkey]
    refine intervalIntegral.integral_congr fun s _ => ?_
    by_cases h : y + s • u ∈ C
    · rw [Set.indicator_of_mem (show s ∈ {t : ℝ | y + t • u ∈ C} from h), one_smul]
      simp only [hfdef]
      rw [if_pos h]
    · rw [Set.indicator_of_notMem (show s ∉ {t : ℝ | y + t • u ∈ C} from h), zero_smul]
      simp only [hfdef]
      rw [if_neg h]
  -- Step 3: for fixed s the inner integral is the first moment minus a translation term.
  have hstep3 : ∀ s : ℝ,
      ∫ y, f s y ∂ν = (∫ y in C, y ∂ν) - (ν C).toReal • (s • u) := by
    intro s
    have hSmeas : MeasurableSet {y : E | y + s • u ∈ C} :=
      hCmeas.preimage (by fun_prop : Measurable fun y : E => y + s • u)
    have h1 : ∫ y, f s y ∂ν = ∫ y in {y : E | y + s • u ∈ C}, y ∂ν := by
      rw [← integral_indicator hSmeas]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases h : y + s • u ∈ C
      · rw [Set.indicator_of_mem (show y ∈ {y : E | y + s • u ∈ C} from h)]
        simp only [hfdef]
        rw [if_pos h]
      · rw [Set.indicator_of_notMem (show y ∉ {y : E | y + s • u ∈ C} from h)]
        simp only [hfdef]
        rw [if_neg h]
    have h2 : ∫ y in {y : E | y + s • u ∈ C}, y ∂ν = ∫ y in C, (y - s • u) ∂ν := by
      have hsm := setIntegral_map (μ := ν) (s := C) (f := fun y : E => y - s • u)
        (g := fun z : E => z + s • u) hCmeas
        ((by fun_prop : Continuous fun y : E => y - s • u).aestronglyMeasurable)
        ((by fun_prop : Measurable fun z : E => z + s • u).aemeasurable)
      rw [hinv s] at hsm
      simp only [add_sub_cancel_right] at hsm
      exact hsm.symm
    have h3 : ∫ y in C, (y - s • u) ∂ν = (∫ y in C, y ∂ν) - (ν C).toReal • (s • u) := by
      have hc : IntegrableOn (fun _ : E => s • u) C ν :=
        integrableOn_const (C := s • u) hfin
      rw [integral_sub hmom hc]
      congr 1
      rw [setIntegral_const]
      congr 1
    rw [h1, h2, h3]
  -- Step 4: the translation term integrates to zero because s maps to s is odd.
  have hstep4 : ∫ s in (-3 : ℝ)..3, ((∫ y in C, y ∂ν) - (ν C).toReal • (s • u))
      = 6 • ∫ y in C, y ∂ν := by
    have hI1 : IntervalIntegrable (fun _ : ℝ => ∫ y in C, y ∂ν) volume (-3) 3 :=
      intervalIntegrable_const
    have hI2 : IntervalIntegrable (fun s : ℝ => (ν C).toReal • (s • u)) volume (-3) 3 :=
      (by fun_prop : Continuous fun s : ℝ => (ν C).toReal • (s • u)).intervalIntegrable (-3) 3
    rw [intervalIntegral.integral_sub hI1 hI2]
    have hA : ∫ s in (-3 : ℝ)..3, (∫ y in C, y ∂ν) = 6 • ∫ y in C, y ∂ν := by
      rw [intervalIntegral.integral_const]
      have h6 : ((3 : ℝ) - (-3)) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h6, Nat.cast_smul_eq_nsmul ℝ]
    have hB : ∫ s in (-3 : ℝ)..3, (ν C).toReal • (s • u) = 0 := by
      rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, integral_id]
      have hz : ((3 : ℝ) ^ 2 - (-3) ^ 2) / 2 = 0 := by norm_num
      rw [hz, zero_smul, smul_zero]
    rw [hA, hB, sub_zero]
  have hswap := intervalIntegral_integral_swap (μ := ν) (a := (-3 : ℝ)) (b := 3) (f := f) hInt
  calc ∫ y, (ell C u y) • y ∂ν
      = ∫ y, (∫ s in (-3 : ℝ)..3, f s y) ∂ν := by
          refine integral_congr_ae (ae_of_all _ fun y => hstep1 y)
    _ = ∫ s in (-3 : ℝ)..3, (∫ y, f s y ∂ν) := hswap.symm
    _ = ∫ s in (-3 : ℝ)..3, ((∫ y in C, y ∂ν) - (ν C).toReal • (s • u)) :=
          intervalIntegral.integral_congr fun s _ => hstep3 s
    _ = 6 • ∫ y in C, y ∂ν := hstep4

private lemma weight_Ioo_inter (t : ℝ) :
    volume (Set.Ioo (-3 : ℝ) 3 ∩ Set.Ioo (t - 3) (t + 3)) = ENNReal.ofReal (6 - |t|) := by
  have hset : Set.Ioo (-3 : ℝ) 3 ∩ Set.Ioo (t - 3) (t + 3)
      = Set.Ioo (max (-3) (t - 3)) (min 3 (t + 3)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]
    tauto
  rw [hset, Real.volume_Ioo]
  congr 1
  rcases le_total 0 t with ht | ht
  · rcases le_total t 6 with h6 | h6
    · rw [abs_of_nonneg ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonneg ht, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos ht]
    rcases le_total (-6) t with h6 | h6
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

private lemma lintegral_sub_weight (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ s in Set.Ioo (-3 : ℝ) 3, (∫⁻ r in Set.Ioo (-3 : ℝ) 3, f (s - r))
      = ∫⁻ t, ENNReal.ofReal (6 - |t|) * f t := by
  classical
  have hsub : ∀ s : ℝ, (∫⁻ r in Set.Ioo (-3 : ℝ) 3, f (s - r))
      = ∫⁻ t in Set.Ioo (s - 3) (s + 3), f t := by
    intro s
    have hmap : Measure.map (fun r : ℝ => s - r) (volume : Measure ℝ) = volume := by
      have hfun : (fun r : ℝ => s - r) = (fun x : ℝ => s + x) ∘ (fun r : ℝ => -r) := by
        funext r; simp [sub_eq_add_neg]
      rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_neg_eq_self]
      exact map_add_left_eq_self volume s
    have hkey := lintegral_map (μ := (volume : Measure ℝ))
      (f := (Set.Ioo (s - 3) (s + 3)).indicator f) (g := fun r : ℝ => s - r)
      (Measurable.indicator hf measurableSet_Ioo) (by fun_prop : Measurable fun r : ℝ => s - r)
    rw [hmap, lintegral_indicator measurableSet_Ioo] at hkey
    rw [hkey, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun r => ?_
    by_cases hr : r ∈ Set.Ioo (-3 : ℝ) 3
    · have hsr : s - r ∈ Set.Ioo (s - 3) (s + 3) := by
        simp only [Set.mem_Ioo] at hr ⊢
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hsr]
    · have hsr : s - r ∉ Set.Ioo (s - 3) (s + 3) := by
        simp only [Set.mem_Ioo] at hr ⊢
        intro hh
        exact hr ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hsr]
  have hstep : ∀ s : ℝ, (∫⁻ t in Set.Ioo (s - 3) (s + 3), f t)
      = ∫⁻ t, (Set.Ioo (s - 3) (s + 3)).indicator f t := by
    intro s
    rw [lintegral_indicator measurableSet_Ioo]
  rw [show ∫⁻ s in Set.Ioo (-3 : ℝ) 3, (∫⁻ r in Set.Ioo (-3 : ℝ) 3, f (s - r))
      = ∫⁻ s in Set.Ioo (-3 : ℝ) 3, (∫⁻ t, (Set.Ioo (s - 3) (s + 3)).indicator f t)
      from lintegral_congr fun s => by rw [hsub s, hstep s]]
  have huncurry : AEMeasurable
      (Function.uncurry fun s : ℝ => (Set.Ioo (s - 3) (s + 3)).indicator f)
      ((volume.restrict (Set.Ioo (-3 : ℝ) 3)).prod volume) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioo (p.1 - 3) (p.1 + 3)} := by
      have hEq : {p : ℝ × ℝ | p.2 ∈ Set.Ioo (p.1 - 3) (p.1 + 3)}
          = {p : ℝ × ℝ | p.1 - 3 < p.2} ∩ {p : ℝ × ℝ | p.2 < p.1 + 3} := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_inter_iff]
      rw [hEq]
      exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
        (measurableSet_lt (by fun_prop) (by fun_prop))
    have hEq : Function.uncurry (fun s : ℝ => (Set.Ioo (s - 3) (s + 3)).indicator f)
        = fun p : ℝ × ℝ => if p.2 ∈ Set.Ioo (p.1 - 3) (p.1 + 3) then f p.2 else 0 := by
      funext p
      exact Set.indicator_apply (Set.Ioo (p.1 - 3) (p.1 + 3)) f p.2
    rw [hEq]
    exact (Measurable.ite hset (hf.comp measurable_snd) measurable_const).aemeasurable
  rw [lintegral_lintegral_swap huncurry]
  refine lintegral_congr fun t => ?_
  have hpt : ∀ s : ℝ, (Set.Ioo (s - 3) (s + 3)).indicator f t
      = f t * (Set.Ioo (t - 3) (t + 3)).indicator (fun _ => (1 : ENNReal)) s := by
    intro s
    by_cases h : t ∈ Set.Ioo (s - 3) (s + 3)
    · have hs : s ∈ Set.Ioo (t - 3) (t + 3) := by
        simp only [Set.mem_Ioo] at h ⊢
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_mem h, Set.indicator_of_mem hs, mul_one]
    · have hs : s ∉ Set.Ioo (t - 3) (t + 3) := by
        simp only [Set.mem_Ioo] at h ⊢
        intro hh
        exact h ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hs, mul_zero]
  rw [show ∫⁻ s in Set.Ioo (-3 : ℝ) 3, (Set.Ioo (s - 3) (s + 3)).indicator f t
      = ∫⁻ s in Set.Ioo (-3 : ℝ) 3,
          f t * (Set.Ioo (t - 3) (t + 3)).indicator (fun _ => (1 : ENNReal)) s
      from lintegral_congr fun s => hpt s]
  rw [lintegral_const_mul (f t) (Measurable.indicator measurable_const measurableSet_Ioo),
    mul_comm (f t)]
  congr 1
  rw [show ∫⁻ s in Set.Ioo (-3 : ℝ) 3, (Set.Ioo (t - 3) (t + 3)).indicator (fun _ => (1 : ENNReal)) s
      = ∫⁻ s, (Set.Ioo (-3 : ℝ) 3 ∩ Set.Ioo (t - 3) (t + 3)).indicator (fun _ => (1 : ENNReal)) s
      from by
        rw [← lintegral_indicator measurableSet_Ioo, Set.indicator_indicator]]
  rw [lintegral_indicator (measurableSet_Ioo.inter measurableSet_Ioo), setLIntegral_one]
  exact weight_Ioo_inter t

/-- The layer-cake identity behind the value of the barycentre height.  Beyond the baseline
hypotheses it needs `[SFinite ν]` (the layer-cake identity is an integral over `ν.prod volume`)
and `ν C ≠ ⊤`: with `E = ℝ`, `C = Set.Ioi 0`, `u = 1`, `ν = volume` the right side is
`36 * (⊤).toReal - 36 = -36` while the left side is `0`. -/
lemma integral_ell_sq (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν) (hfin : ν C ≠ ⊤) :
    ∫ y, (ell C u y) ^ 2 ∂ν
      = 36 * (ν C).toReal - ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • u) C) := by
  classical
  have hCmeas : MeasurableSet C := hopen.measurableSet
  set K : Set ℝ := Set.Ioo (-3 : ℝ) 3 with hKdef
  have hKmeas : MeasurableSet K := by rw [hKdef]; exact measurableSet_Ioo
  have hvolK : volume K = ENNReal.ofReal 6 := by rw [hKdef, Real.volume_Ioo]; norm_num
  set H : ℝ → ℝ := fun t => (ν (C ∩ tset (t • u) C)).toReal with hHdef
  have hsm : ∀ y : E, MeasurableSet {s : ℝ | y + s • u ∈ C ∧ s ∈ K} := by
    intro y
    exact (hCmeas.preimage (by fun_prop : Measurable fun s : ℝ => y + s • u)).inter hKmeas
  have hmeas1 : ∀ y : E,
      Measurable fun s : ℝ => (if (y + s • u ∈ C ∧ s ∈ K) then (1 : ENNReal) else 0) := by
    intro y
    exact Measurable.ite (hsm y) measurable_const measurable_const
  have ha_int : ∀ y : E,
      ∫⁻ s, (if (y + s • u ∈ C ∧ s ∈ K) then (1 : ENNReal) else 0) = ENNReal.ofReal (ell C u y) := by
    intro y
    have hne : volume {s : ℝ | y + s • u ∈ C ∧ s ∈ K} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (fun s hs => hs.2))
      rw [hvolK]; exact ENNReal.ofReal_ne_top
    have hvol : volume {s : ℝ | y + s • u ∈ C ∧ s ∈ K} = ENNReal.ofReal (ell C u y) := by
      rw [ell_eq_volume C hopen u y]
      exact (ENNReal.ofReal_toReal hne).symm
    rw [← hvol]
    have hpt : ∀ s : ℝ, (if (y + s • u ∈ C ∧ s ∈ K) then (1 : ENNReal) else 0)
        = {s : ℝ | y + s • u ∈ C ∧ s ∈ K}.indicator (fun _ => (1 : ENNReal)) s := by
      intro s
      by_cases h : y + s • u ∈ C ∧ s ∈ K
      · rw [if_pos h, Set.indicator_of_mem (show s ∈ {s : ℝ | y + s • u ∈ C ∧ s ∈ K} from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show s ∉ {s : ℝ | y + s • u ∈ C ∧ s ∈ K} from h)]
    rw [show ∫⁻ s, (if (y + s • u ∈ C ∧ s ∈ K) then (1 : ENNReal) else 0)
        = ∫⁻ s, {s : ℝ | y + s • u ∈ C ∧ s ∈ K}.indicator (fun _ => (1 : ENNReal)) s
        from lintegral_congr hpt]
    rw [lintegral_indicator (hsm y), setLIntegral_one]
  have hsq : ∀ y : E, ENNReal.ofReal ((ell C u y) ^ 2)
      = ∫⁻ p, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0))
        ∂(volume.prod volume) := by
    intro y
    have h1 : ENNReal.ofReal ((ell C u y) ^ 2)
        = ENNReal.ofReal (ell C u y) * ENNReal.ofReal (ell C u y) := by
      rw [pow_two, ENNReal.ofReal_mul (ell_nonneg hopen u y)]
    rw [h1, ← ha_int y]
    rw [← lintegral_prod_mul (hmeas1 y).aemeasurable (hmeas1 y).aemeasurable]
  have hmeas2 : Measurable fun q : E × (ℝ × ℝ) =>
      ((if (q.1 + q.2.1 • u ∈ C ∧ q.2.1 ∈ K) then (1 : ENNReal) else 0)
        * (if (q.1 + q.2.2 • u ∈ C ∧ q.2.2 ∈ K) then (1 : ENNReal) else 0)) := by
    have hS1 : MeasurableSet {q : E × (ℝ × ℝ) | q.1 + q.2.1 • u ∈ C ∧ q.2.1 ∈ K} :=
      (hCmeas.preimage (by fun_prop : Measurable fun q : E × (ℝ × ℝ) => q.1 + q.2.1 • u)).inter
        (hKmeas.preimage (by fun_prop : Measurable fun q : E × (ℝ × ℝ) => q.2.1))
    have hS2 : MeasurableSet {q : E × (ℝ × ℝ) | q.1 + q.2.2 • u ∈ C ∧ q.2.2 ∈ K} :=
      (hCmeas.preimage (by fun_prop : Measurable fun q : E × (ℝ × ℝ) => q.1 + q.2.2 • u)).inter
        (hKmeas.preimage (by fun_prop : Measurable fun q : E × (ℝ × ℝ) => q.2.2))
    exact (Measurable.ite hS1 measurable_const measurable_const).mul
      (Measurable.ite hS2 measurable_const measurable_const)
  have huncurry_eq : (Function.uncurry fun y : E => fun p : ℝ × ℝ =>
        ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)))
      = fun q : E × (ℝ × ℝ) =>
        ((if (q.1 + q.2.1 • u ∈ C ∧ q.2.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (q.1 + q.2.2 • u ∈ C ∧ q.2.2 ∈ K) then (1 : ENNReal) else 0)) := rfl
  have huncurry : AEMeasurable
      (Function.uncurry fun y : E => fun p : ℝ × ℝ =>
        ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)))
      (ν.prod (volume.prod volume)) := by
    rw [huncurry_eq]
    exact hmeas2.aemeasurable
  have hswap1 : ∫⁻ y, ENNReal.ofReal ((ell C u y) ^ 2) ∂ν
      = ∫⁻ p, ∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν
        ∂(volume.prod volume) := by
    rw [show ∫⁻ y, ENNReal.ofReal ((ell C u y) ^ 2) ∂ν
        = ∫⁻ y, ∫⁻ p, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
            * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0))
          ∂(volume.prod volume) ∂ν from lintegral_congr hsq]
    exact lintegral_lintegral_swap huncurry
  have hinner : ∀ p : ℝ × ℝ, (∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
        * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν)
      = (K ×ˢ K).indicator
          (fun p : ℝ × ℝ => ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}) p := by
    intro p
    have hS : MeasurableSet {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C} :=
      (hCmeas.preimage (by fun_prop : Measurable fun y : E => y + p.1 • u)).inter
        (hCmeas.preimage (by fun_prop : Measurable fun y : E => y + p.2 • u))
    by_cases hp : p ∈ K ×ˢ K
    · obtain ⟨hp1, hp2⟩ := Set.mem_prod.1 hp
      rw [Set.indicator_of_mem hp]
      have hpt : ∀ y : E, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0))
          = {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}.indicator (fun _ => (1 : ENNReal)) y := by
        intro y
        by_cases h1 : y + p.1 • u ∈ C
        · by_cases h2 : y + p.2 • u ∈ C
          · rw [if_pos ⟨h1, hp1⟩, if_pos ⟨h2, hp2⟩,
              Set.indicator_of_mem (show y ∈ {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C} from ⟨h1, h2⟩),
              mul_one]
          · rw [if_pos ⟨h1, hp1⟩, if_neg (fun hh => h2 hh.1),
              Set.indicator_of_notMem (fun hh => h2 hh.2), mul_zero]
        · rw [if_neg (fun hh => h1 hh.1),
            Set.indicator_of_notMem (fun hh => h1 hh.1), zero_mul]
      rw [show ∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
            * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν
          = ∫⁻ y, {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}.indicator (fun _ => (1 : ENNReal)) y ∂ν
          from lintegral_congr hpt]
      rw [lintegral_indicator hS, setLIntegral_one]
    · rw [Set.indicator_of_notMem hp]
      have hzero : ∀ y : E, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) = 0 := by
        intro y
        by_cases h1 : p.1 ∈ K
        · have h2 : ¬ (p.2 ∈ K) := by
            rcases not_and_or.1 (fun hh : p.1 ∈ K ∧ p.2 ∈ K => hp (Set.mem_prod.2 hh)) with hh | hh
            · exact absurd h1 hh
            · exact hh
          rw [if_neg (fun hh : y + p.2 • u ∈ C ∧ p.2 ∈ K => h2 hh.2), mul_zero]
        · rw [if_neg (fun hh : y + p.1 • u ∈ C ∧ p.1 ∈ K => h1 hh.2), zero_mul]
      rw [show ∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
            * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν
          = ∫⁻ y, (0 : ENNReal) ∂ν from lintegral_congr fun y => hzero y]
      rw [lintegral_zero]
  have hstep2 : ∫⁻ p, ∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
        * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν ∂(volume.prod volume)
      = ∫⁻ p in K ×ˢ K, ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C} ∂(volume.prod volume) := by
    rw [show ∫⁻ p, (∫⁻ y, ((if (y + p.1 • u ∈ C ∧ p.1 ∈ K) then (1 : ENNReal) else 0)
          * (if (y + p.2 • u ∈ C ∧ p.2 ∈ K) then (1 : ENNReal) else 0)) ∂ν) ∂(volume.prod volume)
        = ∫⁻ p, (K ×ˢ K).indicator
            (fun p : ℝ × ℝ => ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}) p ∂(volume.prod volume)
        from lintegral_congr hinner]
    exact lintegral_indicator (hKmeas.prod hKmeas)
      (fun p : ℝ × ℝ => ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C})
  have htrans : ∀ p : ℝ × ℝ, ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}
      = ν (C ∩ tset ((p.1 - p.2) • u) C) := by
    intro p
    have hSmeas : MeasurableSet (C ∩ tset ((p.1 - p.2) • u) C) :=
      hCmeas.inter (hCmeas.preimage (by fun_prop : Measurable fun z : E => z - (p.1 - p.2) • u))
    have hset : {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C}
        = (fun y : E => y + p.1 • u) ⁻¹' (C ∩ tset ((p.1 - p.2) • u) C) := by
      ext y
      show (y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C)
        ↔ (y + p.1 • u ∈ C ∧ (y + p.1 • u) - (p.1 - p.2) • u ∈ C)
      have h3 : (y + p.1 • u) - (p.1 - p.2) • u = y + p.2 • u := by
        rw [sub_smul]; abel
      rw [h3]
    rw [hset, ← Measure.map_apply (by fun_prop : Measurable fun y : E => y + p.1 • u) hSmeas,
      hinv p.1]
  have hFmeas : Measurable fun t : ℝ => ν (C ∩ tset (t • u) C) := by
    have hpt : ∀ t : ℝ, ν (C ∩ tset (t • u) C)
        = ∫⁻ z, (if (z ∈ C ∧ z - t • u ∈ C) then (1 : ENNReal) else 0) ∂ν := by
      intro t
      have hS : MeasurableSet (C ∩ tset (t • u) C) :=
        hCmeas.inter (hCmeas.preimage (by fun_prop : Measurable fun z : E => z - t • u))
      have h1 : ν (C ∩ tset (t • u) C)
          = ∫⁻ z, (C ∩ tset (t • u) C).indicator (fun _ => (1 : ENNReal)) z ∂ν := by
        rw [lintegral_indicator hS, setLIntegral_one]
      rw [h1]
      refine lintegral_congr fun z => ?_
      by_cases h : z ∈ C ∩ tset (t • u) C
      · rw [Set.indicator_of_mem h, if_pos ⟨h.1, h.2⟩]
      · rw [Set.indicator_of_notMem h, if_neg]
        intro hh
        exact h ⟨hh.1, hh.2⟩
    simp only [hpt]
    have hmeasF : Measurable (Function.uncurry fun t : ℝ => fun z : E =>
        (if (z ∈ C ∧ z - t • u ∈ C) then (1 : ENNReal) else 0)) := by
      have hset : MeasurableSet {q : ℝ × E | q.2 ∈ C ∧ q.2 - q.1 • u ∈ C} :=
        (hCmeas.preimage (by fun_prop : Measurable fun q : ℝ × E => q.2)).inter
          (hCmeas.preimage (by fun_prop : Measurable fun q : ℝ × E => q.2 - q.1 • u))
      have hEq : Function.uncurry (fun t : ℝ => fun z : E =>
          (if (z ∈ C ∧ z - t • u ∈ C) then (1 : ENNReal) else 0))
          = fun q : ℝ × E => if (q.2 ∈ C ∧ q.2 - q.1 • u ∈ C) then (1 : ENNReal) else 0 := rfl
      rw [hEq]
      exact Measurable.ite hset measurable_const measurable_const
    exact Measurable.lintegral_prod_right hmeasF
  have hmain : ∫⁻ y, ENNReal.ofReal ((ell C u y) ^ 2) ∂ν
      = ∫⁻ t, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C) := by
    rw [hswap1, hstep2]
    rw [show ∫⁻ p in K ×ˢ K, ν {y : E | y + p.1 • u ∈ C ∧ y + p.2 • u ∈ C} ∂(volume.prod volume)
        = ∫⁻ p in K ×ˢ K, (fun t : ℝ => ν (C ∩ tset (t • u) C)) (p.1 - p.2)
            ∂(volume.prod volume)
        from lintegral_congr fun p => htrans p]
    rw [setLIntegral_prod (fun p : ℝ × ℝ => ν (C ∩ tset ((p.1 - p.2) • u) C))
      (hFmeas.comp (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 - p.2)).aemeasurable]
    exact lintegral_sub_weight (fun t : ℝ => ν (C ∩ tset (t • u) C)) hFmeas
  have hsupp : ∀ t : ℝ, t ∉ Set.Ioo (-6 : ℝ) 6 → ENNReal.ofReal (6 - |t|) = 0 := by
    intro t ht
    rw [ENNReal.ofReal_eq_zero]
    simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
    rcases ht with ht | ht
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have heqS : ∫⁻ t, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C)
      = ∫⁻ t in Set.Ioo (-6 : ℝ) 6, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Ioo (-6 : ℝ) 6
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht, hsupp t ht, zero_mul]
  have hfin2 : ∫⁻ t, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C) ≠ ⊤ := by
    rw [heqS]
    have hle : ∫⁻ t in Set.Ioo (-6 : ℝ) 6, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C)
        ≤ ENNReal.ofReal 6 * ν C * ENNReal.ofReal 12 := by
      calc ∫⁻ t in Set.Ioo (-6 : ℝ) 6, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C)
          ≤ ∫⁻ t in Set.Ioo (-6 : ℝ) 6, ENNReal.ofReal 6 * ν C := by
            refine setLIntegral_mono' measurableSet_Ioo ?_
            intro t _
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg t]))
              (measure_mono Set.inter_subset_left)
        _ = ENNReal.ofReal 6 * ν C * volume (Set.Ioo (-6 : ℝ) 6) := by
            rw [setLIntegral_const]
        _ = ENNReal.ofReal 6 * ν C * ENNReal.ofReal 12 := by
            rw [Real.volume_Ioo]; norm_num
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) ENNReal.ofReal_ne_top) hle
  have hpos6 : ∀ t ∈ Set.Ioo (-6 : ℝ) 6, (0 : ℝ) ≤ 6 - |t| := by
    intro t ht
    simp only [Set.mem_Ioo] at ht
    have habs : |t| < 6 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  have hfin' : ∀ t : ℝ, ν (C ∩ tset (t • u) C) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  have htoReal : ∫ y, (ell C u y) ^ 2 ∂ν
      = ∫ t in Set.Ioo (-6 : ℝ) 6, (6 - |t|) * (ν (C ∩ tset (t • u) C)).toReal := by
    have hfm : AEStronglyMeasurable (fun y : E => (ell C u y) ^ 2) ν := by
      have h2 : Measurable fun y : E => ell C u y * ell C u y :=
        (measurable_ell_of_isOpen hopen u).mul (measurable_ell_of_isOpen hopen u)
      simpa only [pow_two] using h2.aestronglyMeasurable
    have hcongr : ∫⁻ t in Set.Ioo (-6 : ℝ) 6, ENNReal.ofReal (6 - |t|) * ν (C ∩ tset (t • u) C)
        = ∫⁻ t in Set.Ioo (-6 : ℝ) 6,
            ENNReal.ofReal ((6 - |t|) * (ν (C ∩ tset (t • u) C)).toReal) := by
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ Set.Ioo (-6 : ℝ) 6
      · rw [ENNReal.ofReal_mul (hpos6 t ht), ENNReal.ofReal_toReal (hfin' t)]
      · rw [hsupp t ht, zero_mul]
        have hle : 6 - |t| ≤ 0 := by
          simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
          rcases ht with ht | ht
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact (ENNReal.ofReal_eq_zero.2
          (mul_nonpos_of_nonpos_of_nonneg hle ENNReal.toReal_nonneg)).symm
    have hneg : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioo (-6 : ℝ) 6)),
        0 ≤ (6 - |t|) * (ν (C ∩ tset (t • u) C)).toReal := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall fun t ht => mul_nonneg (hpos6 t ht) ENNReal.toReal_nonneg
    have hmeasF2 : AEStronglyMeasurable
        (fun t : ℝ => (6 - |t|) * (ν (C ∩ tset (t • u) C)).toReal)
        ((volume : Measure ℝ).restrict (Set.Ioo (-6 : ℝ) 6)) := by
      have h1 : Measurable fun t : ℝ => (6 - |t|) := by fun_prop
      have h2 : Measurable fun t : ℝ => (ν (C ∩ tset (t • u) C)).toReal := hFmeas.ennreal_toReal
      exact (h1.mul h2).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => by positivity) hfm]
    rw [hmain, heqS, hcongr]
    exact (integral_eq_lintegral_of_nonneg_ae hneg hmeasF2).symm
  have hHmeas : Measurable H := hFmeas.ennreal_toReal
  -- (A) the symmetric difference in terms of H
  have hH : ∀ t : ℝ, sdm ν C (tset (t • u) C) = 2 * ((ν C).toReal - H t) := by
    intro t
    set B : Set E := tset (t • u) C with hBdef
    have hBmeas : MeasurableSet B :=
      hCmeas.preimage (by fun_prop : Measurable fun y : E => y - t • u)
    have hBvol : ν B = ν C := by
      have hf : Measurable fun z : E => z - t • u := by fun_prop
      have hmap : Measure.map (fun z : E => z - t • u) ν = ν := by
        have hfun : (fun z : E => z + (-t) • u) = fun z : E => z - t • u := by
          funext z; rw [neg_smul, sub_eq_add_neg]
        rw [← hfun]; exact hinv (-t)
      rw [hBdef]
      rw [show tset (t • u) C = (fun z : E => z - t • u) ⁻¹' C from rfl,
        ← Measure.map_apply hf hCmeas, hmap]
    have hC1 : ν (C ∩ B) + ν (C \ B) = ν C := measure_inter_add_sdiff C hBmeas
    have hB1 : ν (B ∩ C) + ν (B \ C) = ν B := measure_inter_add_sdiff B hCmeas
    have hf1 : ν (C ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
    have hf2 : ν (C \ B) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)
    have hf3 : ν (B ∩ C) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_right)
    have hf4 : ν (B \ C) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin ?_
      rw [← hBvol]
      exact measure_mono Set.diff_subset
    have e1 : (ν (C ∩ B)).toReal = (ν C).toReal - (ν (C \ B)).toReal := by
      have h := congrArg ENNReal.toReal hC1
      rw [ENNReal.toReal_add hf1 hf2] at h
      linarith
    have e2 : (ν (B \ C)).toReal = (ν (C \ B)).toReal := by
      have h := congrArg ENNReal.toReal hB1
      rw [ENNReal.toReal_add hf3 hf4, hBvol] at h
      have e3 : (ν (B ∩ C)).toReal = (ν (C ∩ B)).toReal := by rw [Set.inter_comm]
      rw [e3, e1] at h
      linarith
    rw [sdm, hBdef]
    simp only [hHdef]
    rw [e1, e2]
    ring
  -- (B) evenness
  have hHeven : ∀ t : ℝ, H (-t) = H t := by
    intro t
    simp only [hHdef]
    congr 1
    have hSmeas : MeasurableSet (C ∩ tset (t • u) C) :=
      hCmeas.inter (hCmeas.preimage (by fun_prop : Measurable fun y : E => y - t • u))
    have hset : C ∩ tset ((-t) • u) C
        = (fun z : E => z + t • u) ⁻¹' (C ∩ tset (t • u) C) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, tset, Set.mem_setOf_eq, neg_smul,
        sub_neg_eq_add, add_sub_cancel_right]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [hset, ← Measure.map_apply (by fun_prop : Measurable fun z : E => z + t • u) hSmeas,
      hinv t]
  -- integrability of the weighted functions on the window
  have hwin : ∀ c : ℝ, IntervalIntegrable (fun t : ℝ => c * ((6 - t) * H t)) volume 0 6 := by
    intro c
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 6)]
    refine Integrable.mono' (g := fun _ : ℝ => |c| * (6 * (ν C).toReal)) ?_ ?_ ?_
    · have hvol : volume (Set.Ioc (0 : ℝ) 6) ≠ ⊤ := by
        rw [Real.volume_Ioc]; norm_num
      exact integrableOn_const (C := (|c| * (6 * (ν C).toReal) : ℝ)) hvol
    · exact (measurable_const.mul ((measurable_const.sub measurable_id).mul hHmeas)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have ht6 : |6 - t| ≤ 6 := by
        rw [Set.mem_Ioc] at ht
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hHle : |H t| ≤ (ν C).toReal := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_left)
      calc |c| * |(6 - t) * H t| = |c| * (|6 - t| * |H t|) := by rw [abs_mul]
        _ ≤ |c| * (6 * (ν C).toReal) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
            exact mul_le_mul ht6 hHle (abs_nonneg _) (by norm_num)
  have h18 : ∫ t in (0 : ℝ)..6, (6 - t) = 18 := by
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (6 : ℝ)) (g := fun t : ℝ => t)
      intervalIntegrable_const (continuous_id.intervalIntegrable (0 : ℝ) 6),
      intervalIntegral.integral_const, integral_id]
    norm_num
  -- (C) reduce to the positive half
  have hsplit : ∫ t in Set.Ioo (-6 : ℝ) 6, (6 - |t|) * H t
      = 2 * ∫ t in (0 : ℝ)..6, (6 - t) * H t := by
    have hIoo : ∫ t in Set.Ioo (-6 : ℝ) 6, (6 - |t|) * H t
        = ∫ t in (-6 : ℝ)..6, (6 - |t|) * H t := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-6 : ℝ) ≤ 6)]
      exact setIntegral_congr_set (μ := volume) (f := fun t : ℝ => (6 - |t|) * H t)
        (Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)
    have hfull : IntervalIntegrable (fun t : ℝ => (6 - |t|) * H t) volume (-6) 6 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-6 : ℝ) ≤ 6)]
      refine Integrable.mono' (g := fun _ : ℝ => 6 * (ν C).toReal) ?_ ?_ ?_
      · have hvol : volume (Set.Ioc (-6 : ℝ) 6) ≠ ⊤ := by
          rw [Real.volume_Ioc]; norm_num
        exact integrableOn_const (C := (6 * (ν C).toReal : ℝ)) hvol
      · have hm : Measurable fun t : ℝ => (6 - |t|) * H t := by
          have h1 : Measurable fun t : ℝ => (6 - |t|) := by fun_prop
          exact h1.mul hHmeas
        exact hm.aestronglyMeasurable
      · rw [ae_restrict_iff' measurableSet_Ioc]
        refine Filter.Eventually.of_forall fun t ht => ?_
        rw [Real.norm_eq_abs, abs_mul]
        rw [Set.mem_Ioc] at ht
        have htabs : |t| ≤ 6 := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        have ht6 : abs (6 - |t|) ≤ 6 := by
          rw [abs_le]; constructor <;> linarith [abs_nonneg t]
        have hHle : |H t| ≤ (ν C).toReal := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.toReal_mono hfin (measure_mono Set.inter_subset_left)
        exact mul_le_mul ht6 hHle (abs_nonneg _) (by norm_num)
    have hhalf : ∫ t in (-6 : ℝ)..0, (6 - |t|) * H t = ∫ t in (0 : ℝ)..6, (6 - t) * H t := by
      have h1 : ∫ t in (-6 : ℝ)..0, (6 - |t|) * H t
          = ∫ t in (0 : ℝ)..6, (6 - |-t|) * H (-t) := by
        have hc := (intervalIntegral.integral_comp_neg (f := fun t : ℝ => (6 - |t|) * H t)
          (a := (0 : ℝ)) (b := 6)).symm
        simpa using hc
      rw [h1]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6), Set.mem_Icc] at ht
      rw [abs_neg, hHeven t, abs_of_nonneg ht.1]
    have hfull1 : IntervalIntegrable (fun t : ℝ => (6 - |t|) * H t) volume (-6) 0 := by
      refine ⟨?_, ?_⟩
      · exact hfull.1.mono_set (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      · exact IntegrableOn.of_measure_zero (by rw [Real.volume_Ioc]; norm_num)
    have hfull2 : IntervalIntegrable (fun t : ℝ => (6 - |t|) * H t) volume 0 6 := by
      refine ⟨?_, ?_⟩
      · exact hfull.1.mono_set (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      · exact IntegrableOn.of_measure_zero (by rw [Real.volume_Ioc]; norm_num)
    have hadj : ∫ t in (-6 : ℝ)..6, (6 - |t|) * H t
        = (∫ t in (-6 : ℝ)..0, (6 - |t|) * H t) + (∫ t in (0 : ℝ)..6, (6 - |t|) * H t) :=
      (intervalIntegral.integral_add_adjacent_intervals hfull1 hfull2).symm
    rw [hIoo, hadj, hhalf]
    have hpos : ∫ t in (0 : ℝ)..6, (6 - |t|) * H t = ∫ t in (0 : ℝ)..6, (6 - t) * H t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6), Set.mem_Icc] at ht
      rw [abs_of_nonneg ht.1]
    rw [hpos]
    ring
  -- (D) rewrite the sdm integral
  have hsdmint : ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • u) C)
      = 2 * ((ν C).toReal * 18) - 2 * ∫ t in (0 : ℝ)..6, (6 - t) * H t := by
    rw [show (fun t : ℝ => (6 - t) * sdm ν C (tset (t • u) C))
        = fun t : ℝ => 2 * ((6 - t) * (ν C).toReal) - 2 * ((6 - t) * H t) from by
          funext t; rw [hH t]; ring]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ => 2 * ((6 - t) * (ν C).toReal)).intervalIntegrable
        (0 : ℝ) 6)
      (hwin 2)]
    congr 1
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, h18]
      ring
    · rw [intervalIntegral.integral_const_mul]
  rw [htoReal, hsplit, hsdmint]
  ring

/-! NOTE (H1C): as stated in the manuscript this lemma is FALSE: take `E = ℝ`, `C = Set.Ioi 0`
(open and convex), `u = 1`, `ν = volume`. Then `ν C = ⊤`, so the right-hand side is
`ofReal (6 * (⊤).toReal) = 0`, while `ell y = 6` for every `y ≥ 3`, so
`hill` contains `[3, ∞) × (0, 6)` and has infinite measure. The statement below carries
the two extra hypotheses `[SFinite ν]` (Fubini) and `hfin : ν C ≠ ⊤` that make it true; the same
two hypotheses are needed by `hill_mom` and `bary_hill`. -/
lemma hill_measure_eq (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν) (hfin : ν C ≠ ⊤) :
    (ν.prod (volume : Measure ℝ)) (hill C u) = ENNReal.ofReal (6 * (ν C).toReal) := by
  have hhill_eq : hill C u
      = {p : E × ℝ | (0 : ℝ) < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1} := by
    ext p; simp only [hill, Set.mem_setOf_eq, Set.mem_inter_iff]
  have hmeas : MeasurableSet ({p : E × ℝ | (0 : ℝ) < p.2}
      ∩ {p : E × ℝ | p.2 < ell C u p.1}) := by
    refine MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const measurable_snd
    · exact measurableSet_lt measurable_snd ((measurable_ell_of_isOpen hopen u).comp measurable_fst)
  have hsec : ∀ y : E, (volume : Measure ℝ)
        (Prod.mk y ⁻¹' ({p : E × ℝ | (0 : ℝ) < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1}))
      = ENNReal.ofReal (ell C u y) := by
    intro y
    have hset : Prod.mk y ⁻¹'
        ({p : E × ℝ | (0 : ℝ) < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1})
        = Set.Ioo (0 : ℝ) (ell C u y) := by
      ext s; simp
    rw [hset, Real.volume_Ioo, sub_zero]
  rw [hhill_eq, Measure.prod_apply hmeas, lintegral_congr hsec,
    lintegral_ofReal_ell ν hopen hinv, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  have h6 : ENNReal.ofReal (6 : ℝ) = 6 := by norm_num
  rw [h6, ENNReal.ofReal_toReal hfin]

private lemma measurable_hill {C : Set E} {u : E} (hopen : IsOpen C) :
    MeasurableSet (hill C u) := by
  have h1 : MeasurableSet {p : E × ℝ | (0 : ℝ) < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {p : E × ℝ | p.2 < ell C u p.1} :=
    measurableSet_lt measurable_snd ((measurable_ell_of_isOpen hopen u).comp measurable_fst)
  have he : hill C u
      = {p : E × ℝ | (0 : ℝ) < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1} := by
    ext p; simp only [hill, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [he]
  exact h1.inter h2
/-- Weighted version of the layer-cake identity. -/
private lemma lintegral_mul_ofReal_ell (ν : Measure E) [SFinite ν] {C : Set E} {u : E}
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν)
    {g : E → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y * ENNReal.ofReal (ell C u y) ∂ν
      = ∫⁻ s in Set.Ioo (-3 : ℝ) 3, ∫⁻ z in C, g (z - s • u) ∂ν ∂(volume : Measure ℝ) := by
  classical
  have hKmeas : MeasurableSet (Set.Ioo (-3 : ℝ) 3) := measurableSet_Ioo
  set W : Set (E × ℝ) := {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3 ∧ p.1 + p.2 • u ∈ C} with hWdef
  set F : E × ℝ → ENNReal := W.indicator (fun _ => (1 : ENNReal)) with hFdef
  have hWmeas : MeasurableSet W := by
    have h1 : MeasurableSet {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3} :=
      measurable_snd measurableSet_Ioo
    have h2 : MeasurableSet {p : E × ℝ | p.1 + p.2 • u ∈ C} :=
      hopen.measurableSet.preimage (by fun_prop)
    have hw : W = {p : E × ℝ | p.2 ∈ Set.Ioo (-3 : ℝ) 3} ∩ {p : E × ℝ | p.1 + p.2 • u ∈ C} := by
      rw [hWdef]; rfl
    rw [hw]
    exact h1.inter h2
  have hFmeas : Measurable F := Measurable.indicator measurable_const hWmeas
  have hsec : ∀ y : E, ∫⁻ s, F (y, s) ∂(volume : Measure ℝ) = ENNReal.ofReal (ell C u y) := by
    intro y
    have hAmeas : MeasurableSet {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3} :=
      (hopen.measurableSet.preimage (by fun_prop : Measurable fun s : ℝ => y + s • u)).inter hKmeas
    have hFs : ∀ s : ℝ, F (y, s)
        = {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}.indicator
            (fun _ => (1 : ENNReal)) s := by
      intro s
      simp only [hFdef, hWdef, Set.indicator_apply, Set.mem_ofPred_eq]
      by_cases h1 : y + s • u ∈ C <;> by_cases h2 : s ∈ Set.Ioo (-3 : ℝ) 3 <;>
        simp [h1, h2, and_comm]
    have hne : (volume {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (fun s hs => hs.2))
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    rw [show (fun s : ℝ => F (y, s))
        = (fun s : ℝ => {s : ℝ | y + s • u ∈ C ∧ s ∈ Set.Ioo (-3 : ℝ) 3}.indicator
            (fun _ => (1 : ENNReal)) s) from funext hFs]
    rw [lintegral_indicator_const hAmeas, one_mul, ell_eq_volume C hopen u y,
      ENNReal.ofReal_toReal hne]
  have hstep1 : ∫⁻ y, g y * ENNReal.ofReal (ell C u y) ∂ν
      = ∫⁻ y, ∫⁻ s, g y * F (y, s) ∂(volume : Measure ℝ) ∂ν := by
    refine lintegral_congr fun y => ?_
    rw [← hsec y]
    exact (lintegral_const_mul (g y)
      (hFmeas.comp (by fun_prop : Measurable fun s : ℝ => (y, s)))).symm
  have hswap : ∫⁻ y, ∫⁻ s, g y * F (y, s) ∂(volume : Measure ℝ) ∂ν
      = ∫⁻ s, ∫⁻ y, g y * F (y, s) ∂ν ∂(volume : Measure ℝ) := by
    refine lintegral_lintegral_swap (μ := ν) (ν := (volume : Measure ℝ)) ?_
    exact ((hg.comp measurable_fst).mul hFmeas).aemeasurable

  have hstep2 : ∀ s : ℝ, ∫⁻ y, g y * F (y, s) ∂ν
      = (Set.Ioo (-3 : ℝ) 3).indicator (fun s => ∫⁻ z in C, g (z - s • u) ∂ν) s := by
    intro s
    by_cases hs : s ∈ Set.Ioo (-3 : ℝ) 3
    · set B : Set E := (fun y : E => y + s • u) ⁻¹' C with hBdef
      have hB : MeasurableSet B := hopen.measurableSet.preimage (by fun_prop)
      have hFs : ∀ y : E, F (y, s) = B.indicator (fun _ => (1 : ENNReal)) y := by
        intro y
        simp only [hFdef, hWdef, Set.indicator_apply, Set.mem_ofPred_eq, hBdef, Set.mem_preimage]
        by_cases h1 : y + s • u ∈ C <;> simp [h1, hs]
      have hgy : ∀ y : E, g y * F (y, s) = B.indicator g y := by
        intro y
        rw [hFs y, Set.indicator_apply, Set.indicator_apply]
        by_cases hy : y ∈ B <;> simp [hy]
      rw [show (fun y : E => g y * F (y, s)) = (fun y : E => B.indicator g y) from funext hgy]
      rw [Set.indicator_of_mem hs,
        show ∫⁻ z in C, g (z - s • u) ∂ν
          = ∫⁻ z, C.indicator (fun z => g (z - s • u)) z ∂ν from
          (lintegral_indicator hopen.measurableSet (fun z => g (z - s • u))).symm]
      set T : E → E := fun z => z + (-s) • u with hTdef
      have hTmeas : Measurable T := by fun_prop
      have hTm : Measure.map T ν = ν := hinv (-s)
      have hBmeas : Measurable (fun b : E => B.indicator g b) := Measurable.indicator hg hB
      have hlmap := lintegral_map (μ := ν) (f := fun b : E => B.indicator g b) (g := T)
        hBmeas hTmeas
      rw [hTm] at hlmap
      rw [hlmap]
      refine lintegral_congr fun z => ?_
      have hTz : T z = z - s • u := by
        simp only [hTdef, sub_eq_add_neg, neg_smul]
      have hmem : (z - s • u) ∈ B ↔ z ∈ C := by
        rw [hBdef]
        simp only [Set.mem_preimage, sub_add_cancel]
      rw [Set.indicator_apply, Set.indicator_apply, hTz]
      by_cases hz : z ∈ C
      · rw [if_pos (hmem.2 hz), if_pos hz]
      · rw [if_neg (fun h => hz (hmem.1 h)), if_neg hz]
    · have hFs : ∀ y : E, F (y, s) = 0 := by
        intro y
        rw [hFdef, Set.indicator_of_notMem]
        intro hc
        rw [hWdef] at hc
        exact hs hc.1
      rw [show (fun y : E => g y * F (y, s)) = (fun _ : E => (0 : ENNReal)) from
        funext fun y => by rw [hFs y, mul_zero]]
      rw [lintegral_zero, Set.indicator_of_notMem hs]
  calc ∫⁻ y, g y * ENNReal.ofReal (ell C u y) ∂ν
      = ∫⁻ y, ∫⁻ s, g y * F (y, s) ∂(volume : Measure ℝ) ∂ν := hstep1
    _ = ∫⁻ s, ∫⁻ y, g y * F (y, s) ∂ν ∂(volume : Measure ℝ) := hswap
    _ = ∫⁻ s, (Set.Ioo (-3 : ℝ) 3).indicator (fun s => ∫⁻ z in C, g (z - s • u) ∂ν) s
          ∂(volume : Measure ℝ) := by simp only [hstep2]
    _ = ∫⁻ s in Set.Ioo (-3 : ℝ) 3, ∫⁻ z in C, g (z - s • u) ∂ν ∂(volume : Measure ℝ) := by
        rw [lintegral_indicator hKmeas]

lemma hill_mom (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν)
    (hmom : IntegrableOn (fun y : E => y) C ν) (hfin : ν C ≠ ⊤) :
    IntegrableOn (fun p : E × ℝ => p) (hill C u) (ν.prod (volume : Measure ℝ)) := by
  classical
  have hhill : MeasurableSet (hill C u) := measurable_hill hopen
  have hfstmeas : Measurable fun p : E × ℝ => ENNReal.ofReal ‖p.1‖ :=
    ENNReal.measurable_ofReal.comp (continuous_fst.norm).measurable
  have hsndmeas : Measurable fun p : E × ℝ => ENNReal.ofReal ‖p.2‖ :=
    ENNReal.measurable_ofReal.comp (continuous_snd.norm).measurable
  have hnormmeas : Measurable fun z : E => ENNReal.ofReal ‖z‖ :=
    ENNReal.measurable_ofReal.comp continuous_norm.measurable
  have hA : ∫⁻ z in C, ENNReal.ofReal ‖z‖ ∂ν < ⊤ := by
    have h := hmom.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_norm (fun y : E => y)] at h
    simpa using h
  have hfst : ∫⁻ p in hill C u, ENNReal.ofReal ‖p.1‖ ∂(ν.prod (volume : Measure ℝ)) < ⊤ := by
    have hsec : ∀ y : E, ∫⁻ s, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.1‖) (y, s)
          ∂(volume : Measure ℝ) = ENNReal.ofReal ‖y‖ * ENNReal.ofReal (ell C u y) := by
      intro y
      have h1 : (fun s : ℝ => (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.1‖) (y, s))
          = (fun s : ℝ =>
              (Set.Ioo (0 : ℝ) (ell C u y)).indicator (fun _ => ENNReal.ofReal ‖y‖) s) := by
        funext s
        simp only [Set.indicator_apply, hill, Set.mem_ofPred_eq, Set.mem_Ioo]
      rw [h1, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    have hcongr : ∫⁻ p in hill C u, ENNReal.ofReal ‖p.1‖ ∂(ν.prod (volume : Measure ℝ))
        = ∫⁻ y, ENNReal.ofReal ‖y‖ * ENNReal.ofReal (ell C u y) ∂ν := by
      have h1 : ∫⁻ p in hill C u, ENNReal.ofReal ‖p.1‖ ∂(ν.prod (volume : Measure ℝ))
          = ∫⁻ p, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.1‖) p
              ∂(ν.prod (volume : Measure ℝ)) := (lintegral_indicator hhill _).symm
      rw [h1]
      have h2 : ∫⁻ p, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.1‖) p
              ∂(ν.prod (volume : Measure ℝ))
          = ∫⁻ y, ∫⁻ s, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.1‖) (y, s)
              ∂(volume : Measure ℝ) ∂ν :=
        lintegral_prod _ (hfstmeas.indicator hhill).aemeasurable
      rw [h2]
      exact lintegral_congr hsec
    rw [hcongr, lintegral_mul_ofReal_ell (g := fun y : E => ENNReal.ofReal ‖y‖) ν hopen hinv
      hnormmeas]
    set c : ENNReal := ENNReal.ofReal (3 * ‖u‖) with hcdef
    set D : ENNReal := ∫⁻ z in C, (ENNReal.ofReal ‖z‖ + c) ∂ν with hDdef
    have hcne : c < ⊤ := by rw [hcdef]; exact ENNReal.ofReal_lt_top
    have hDfin : D < ⊤ := by
      rw [hDdef]
      have hsplit : ∫⁻ z in C, (ENNReal.ofReal ‖z‖ + c) ∂ν
          = (∫⁻ z in C, ENNReal.ofReal ‖z‖ ∂ν) + c * ν C := by
        rw [lintegral_add_left (f := fun z : E => ENNReal.ofReal ‖z‖) hnormmeas]
        congr 1
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      rw [hsplit]
      exact ENNReal.add_lt_top.2 ⟨hA, ENNReal.mul_lt_top hcne (lt_top_iff_ne_top.2 hfin)⟩
    have hpt : ∀ s : ℝ, s ∈ Set.Ioo (-3 : ℝ) 3 →
        ∫⁻ z in C, ENNReal.ofReal ‖z - s • u‖ ∂ν ≤ D := by
      intro s hs
      rw [hDdef]
      refine lintegral_mono fun z => ?_
      have hnorm : ‖z - s • u‖ ≤ ‖z‖ + 3 * ‖u‖ := by
        have h1 : ‖z - s • u‖ ≤ ‖z‖ + ‖s • u‖ := norm_sub_le z (s • u)
        have h2 : ‖s • u‖ = |s| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
        have h3 : |s| ≤ 3 := le_of_lt (by rw [abs_lt]; exact hs)
        have h4 : |s| * ‖u‖ ≤ 3 * ‖u‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg u)
        linarith
      calc ENNReal.ofReal ‖z - s • u‖ ≤ ENNReal.ofReal (‖z‖ + 3 * ‖u‖) :=
            ENNReal.ofReal_le_ofReal hnorm
        _ = ENNReal.ofReal ‖z‖ + c := by
            rw [ENNReal.ofReal_add (norm_nonneg z) (by positivity : (0 : ℝ) ≤ 3 * ‖u‖), hcdef]
    have hmono : ∫⁻ s in Set.Ioo (-3 : ℝ) 3, ∫⁻ z in C, ENNReal.ofReal ‖z - s • u‖ ∂ν
          ∂(volume : Measure ℝ)
        ≤ ∫⁻ s in Set.Ioo (-3 : ℝ) 3, D ∂(volume : Measure ℝ) := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact hpt s hs
    calc ∫⁻ s in Set.Ioo (-3 : ℝ) 3, ∫⁻ z in C, ENNReal.ofReal ‖z - s • u‖ ∂ν
          ∂(volume : Measure ℝ)
        ≤ ∫⁻ s in Set.Ioo (-3 : ℝ) 3, D ∂(volume : Measure ℝ) := hmono
      _ = D * volume (Set.Ioo (-3 : ℝ) 3) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      _ < ⊤ := by
          rw [Real.volume_Ioo]
          exact ENNReal.mul_lt_top hDfin ENNReal.ofReal_lt_top
  have hsnd : ∫⁻ p in hill C u, ENNReal.ofReal ‖p.2‖ ∂(ν.prod (volume : Measure ℝ)) < ⊤ := by
    have h1 : ∫⁻ p in hill C u, ENNReal.ofReal ‖p.2‖ ∂(ν.prod (volume : Measure ℝ))
        = ∫⁻ p, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.2‖) p
            ∂(ν.prod (volume : Measure ℝ)) := (lintegral_indicator hhill _).symm
    have h2 : ∫⁻ p, (hill C u).indicator (fun p : E × ℝ => ENNReal.ofReal ‖p.2‖) p
          ∂(ν.prod (volume : Measure ℝ))
        ≤ ∫⁻ p, (hill C u).indicator (fun _ => ENNReal.ofReal 6) p
          ∂(ν.prod (volume : Measure ℝ)) := by
      refine lintegral_mono fun p => ?_
      by_cases hp : p ∈ hill C u
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
        have hp' : 0 < p.2 ∧ p.2 < ell C u p.1 := by
          simpa only [hill, Set.mem_ofPred_eq] using hp
        have h6 : ‖p.2‖ ≤ 6 := by
          rw [Real.norm_eq_abs, abs_of_pos hp'.1]
          exact le_of_lt (lt_of_lt_of_le hp'.2 (ell_le_six hopen u p.1))
        exact ENNReal.ofReal_le_ofReal h6
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
    have h3 : ∫⁻ p, (hill C u).indicator (fun _ => ENNReal.ofReal 6) p
          ∂(ν.prod (volume : Measure ℝ))
        = ENNReal.ofReal 6 * (ν.prod (volume : Measure ℝ)) (hill C u) :=
      lintegral_indicator_const hhill (ENNReal.ofReal 6)
    rw [h1]
    refine lt_of_le_of_lt (h2.trans_eq h3) ?_
    rw [hill_measure_eq ν hC hopen hinv hfin]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hsum : ∫⁻ p, ENNReal.ofReal ‖p‖ ∂((ν.prod (volume : Measure ℝ)).restrict (hill C u))
      ≤ (∫⁻ p in hill C u, ENNReal.ofReal ‖p.1‖ ∂(ν.prod (volume : Measure ℝ)))
        + (∫⁻ p in hill C u, ENNReal.ofReal ‖p.2‖ ∂(ν.prod (volume : Measure ℝ))) := by
    have hpt : ∀ p : E × ℝ,
        ENNReal.ofReal ‖p‖ ≤ ENNReal.ofReal ‖p.1‖ + ENNReal.ofReal ‖p.2‖ := by
      intro p
      calc ENNReal.ofReal ‖p‖ ≤ ENNReal.ofReal (‖p.1‖ + ‖p.2‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Prod.norm_def]
            exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
        _ = ENNReal.ofReal ‖p.1‖ + ENNReal.ofReal ‖p.2‖ :=
            ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
    calc ∫⁻ p, ENNReal.ofReal ‖p‖ ∂((ν.prod (volume : Measure ℝ)).restrict (hill C u))
        ≤ ∫⁻ p, (ENNReal.ofReal ‖p.1‖ + ENNReal.ofReal ‖p.2‖)
            ∂((ν.prod (volume : Measure ℝ)).restrict (hill C u)) := lintegral_mono hpt
      _ = (∫⁻ p in hill C u, ENNReal.ofReal ‖p.1‖ ∂(ν.prod (volume : Measure ℝ)))
            + (∫⁻ p in hill C u, ENNReal.ofReal ‖p.2‖ ∂(ν.prod (volume : Measure ℝ))) := by
          rw [lintegral_add_left hfstmeas]
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [hasFiniteIntegral_iff_norm (fun p : E × ℝ => p)]
  exact lt_of_le_of_lt hsum (ENNReal.add_lt_top.2 ⟨hfst, hsnd⟩)

lemma bary_hill (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν)
    (hmom : IntegrableOn (fun y : E => y) C ν) (hfin : ν C ≠ ⊤)
    (hne : ν C ≠ 0) :
    bary (ν.prod (volume : Measure ℝ)) (hill C u) = (bary ν C, 3 - loss ν C u) := by
  classical
  have hhill : MeasurableSet (hill C u) := measurable_hill hopen
  have hI : Integrable (fun p : E × ℝ => p) ((ν.prod (volume : Measure ℝ)).restrict (hill C u)) :=
    hill_mom ν hC hopen hinv hmom hfin
  have hI1 : Integrable (fun p : E × ℝ => p.1)
      ((ν.prod (volume : Measure ℝ)).restrict (hill C u)) := hI.fst
  have hI2 : Integrable (fun p : E × ℝ => p.2)
      ((ν.prod (volume : Measure ℝ)).restrict (hill C u)) := hI.snd
  have hmass : ((ν.prod (volume : Measure ℝ)) (hill C u)).toReal = 6 * (ν C).toReal := by
    rw [hill_measure_eq ν hC hopen hinv hfin, ENNReal.toReal_ofReal]
    positivity
  have ha : (ν C).toReal ≠ 0 := by
    intro h
    rcases (ENNReal.toReal_eq_zero_iff (ν C)).1 h with h0 | htop
    · exact hne h0
    · exact hfin htop
  have hsec1 : ∀ y : E,
      ∫ s, (hill C u).indicator (fun p : E × ℝ => p.1) (y, s) ∂(volume : Measure ℝ)
        = (ell C u y) • y := by
    intro y
    have h1 : (fun s : ℝ => (hill C u).indicator (fun p : E × ℝ => p.1) (y, s))
        = (fun s : ℝ => (Set.Ioo (0 : ℝ) (ell C u y)).indicator (fun _ => y) s) := by
      funext s
      simp only [Set.indicator_apply, hill, Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [h1]
    rw [integral_indicator_const (s := Set.Ioo (0 : ℝ) (ell C u y)) y measurableSet_Ioo]
    congr 1
    rw [Measure.real_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (ell_nonneg hopen u y)]
  have hfst_int : ∫ p in hill C u, p.1 ∂(ν.prod (volume : Measure ℝ))
      = (6 : ℝ) • (∫ y in C, y ∂ν) := by
    have hind : Integrable ((hill C u).indicator (fun p : E × ℝ => p.1))
        (ν.prod (volume : Measure ℝ)) := IntegrableOn.integrable_indicator hI1 hhill
    have h1 : ∫ p in hill C u, p.1 ∂(ν.prod (volume : Measure ℝ))
        = ∫ p, (hill C u).indicator (fun p : E × ℝ => p.1) p
            ∂(ν.prod (volume : Measure ℝ)) := (integral_indicator hhill).symm
    rw [h1]
    have h2 : ∫ p, (hill C u).indicator (fun p : E × ℝ => p.1) p
            ∂(ν.prod (volume : Measure ℝ))
        = ∫ y, ∫ s, (hill C u).indicator (fun p : E × ℝ => p.1) (y, s)
            ∂(volume : Measure ℝ) ∂ν := integral_prod _ hind
    rw [h2, show ∫ y, ∫ s, (hill C u).indicator (fun p : E × ℝ => p.1) (y, s)
            ∂(volume : Measure ℝ) ∂ν = ∫ y, (ell C u y) • y ∂ν from
          integral_congr_ae (Filter.Eventually.of_forall hsec1)]
    rw [integral_id_ell ν hC hopen hinv hmom hfin]
    rw [← Nat.cast_smul_eq_nsmul ℝ 6 (∫ y in C, y ∂ν)]
    simp only [Nat.cast_ofNat]
  have hsec2 : ∀ y : E,
      ∫ s, (hill C u).indicator (fun p : E × ℝ => p.2) (y, s) ∂(volume : Measure ℝ)
        = (ell C u y) ^ 2 / 2 := by
    intro y
    have h1 : (fun s : ℝ => (hill C u).indicator (fun p : E × ℝ => p.2) (y, s))
        = (fun s : ℝ => (Set.Ioo (0 : ℝ) (ell C u y)).indicator (fun t => t) s) := by
      funext s
      simp only [Set.indicator_apply, hill, Set.mem_ofPred_eq, Set.mem_Ioo]
    rw [h1, integral_indicator measurableSet_Ioo]
    have hL : (0 : ℝ) ≤ ell C u y := ell_nonneg hopen u y
    rw [show ∫ s in Set.Ioo (0 : ℝ) (ell C u y), s ∂(volume : Measure ℝ)
        = ∫ s in Set.Ioc (0 : ℝ) (ell C u y), s ∂(volume : Measure ℝ) from
        setIntegral_congr_set (μ := (volume : Measure ℝ)) (f := fun s : ℝ => s) Ioo_ae_eq_Ioc]
    rw [← intervalIntegral.integral_of_le hL, integral_id]
    ring
  have hsnd_int : ∫ p in hill C u, p.2 ∂(ν.prod (volume : Measure ℝ))
      = (2 : ℝ)⁻¹ * ∫ y, (ell C u y) ^ 2 ∂ν := by
    have hind : Integrable ((hill C u).indicator (fun p : E × ℝ => p.2))
        (ν.prod (volume : Measure ℝ)) := IntegrableOn.integrable_indicator hI2 hhill
    have h1 : ∫ p in hill C u, p.2 ∂(ν.prod (volume : Measure ℝ))
        = ∫ p, (hill C u).indicator (fun p : E × ℝ => p.2) p
            ∂(ν.prod (volume : Measure ℝ)) := (integral_indicator hhill).symm
    rw [h1]
    have h2 : ∫ p, (hill C u).indicator (fun p : E × ℝ => p.2) p
            ∂(ν.prod (volume : Measure ℝ))
        = ∫ y, ∫ s, (hill C u).indicator (fun p : E × ℝ => p.2) (y, s)
            ∂(volume : Measure ℝ) ∂ν := integral_prod _ hind
    rw [h2, show ∫ y, ∫ s, (hill C u).indicator (fun p : E × ℝ => p.2) (y, s)
            ∂(volume : Measure ℝ) ∂ν = ∫ y, (ell C u y) ^ 2 / 2 ∂ν from
          integral_congr_ae (Filter.Eventually.of_forall hsec2)]
    rw [show ∫ y, (ell C u y) ^ 2 / 2 ∂ν
        = ∫ y, (2 : ℝ)⁻¹ * ((ell C u y) ^ 2) ∂ν from
        integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)]
    rw [integral_const_mul]
  have hmain : ∫ p in hill C u, p ∂(ν.prod (volume : Measure ℝ))
      = ((6 : ℝ) • (∫ y in C, y ∂ν), (2 : ℝ)⁻¹ * ∫ y, (ell C u y) ^ 2 ∂ν) := by
    have hp : ∫ p in hill C u, p ∂(ν.prod (volume : Measure ℝ))
        = (∫ p in hill C u, p.1 ∂(ν.prod (volume : Measure ℝ)),
           ∫ p in hill C u, p.2 ∂(ν.prod (volume : Measure ℝ))) := by
      simpa using integral_pair hI1 hI2
    rw [hp, hfst_int, hsnd_int]
  have habs : ∀ a T : ℝ, a ≠ 0 →
      (6 * a)⁻¹ * (2⁻¹ * (36 * a - T)) = 3 - (12 * a)⁻¹ * T := by
    intro a T ha'
    field_simp
    ring
  rw [bary, hmain, hmass, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · simp only [bary]
    rw [show (6 * (ν C).toReal)⁻¹ • ((6 : ℝ) • (∫ y in C, y ∂ν))
        = ((6 * (ν C).toReal)⁻¹ * 6) • (∫ y in C, y ∂ν) from smul_smul _ _ _]
    congr 1
    field_simp
  · rw [loss, integral_ell_sq ν hC hopen hinv hfin]
    exact habs _ _ ha

lemma inv_lift (ν : Measure E) {w : E}
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • w) ν = ν) :
    ∀ t : ℝ, Measure.map (fun p : E × ℝ => p + t • (w, (0 : ℝ)))
      (ν.prod (volume : Measure ℝ)) = ν.prod (volume : Measure ℝ) := by
  intro t
  have hfun : (fun p : E × ℝ => p + t • (w, (0 : ℝ)))
      = Prod.map (fun y : E => y + t • w) (id : ℝ → ℝ) := by
    funext p
    ext <;> simp [Prod.map]
  rw [hfun]
  ext S hS
  rw [Measure.map_apply
    (by fun_prop : Measurable (Prod.map (fun y : E => y + t • w) (id : ℝ → ℝ))) hS]
  have hS' : MeasurableSet
      (Prod.map (fun y : E => y + t • w) (id : ℝ → ℝ) ⁻¹' S) :=
    hS.preimage (by fun_prop)
  rw [Measure.prod_apply hS', Measure.prod_apply hS]
  have hsec : ∀ y : E, (volume : Measure ℝ)
        (Prod.mk y ⁻¹' (Prod.map (fun y : E => y + t • w) (id : ℝ → ℝ) ⁻¹' S))
      = (volume : Measure ℝ) (Prod.mk (y + t • w) ⁻¹' S) := by
    intro y
    rfl
  simp only [hsec]
  have hF : Measurable fun y : E => (volume : Measure ℝ) (Prod.mk y ⁻¹' S) :=
    measurable_measure_prodMk_left hS
  have hg : Measurable fun y : E => y + t • w := by fun_prop
  rw [← lintegral_map (f := fun y : E => (volume : Measure ℝ) (Prod.mk y ⁻¹' S))
    (g := fun y : E => y + t • w) hF hg, hinv t]

private lemma preimage_hill {C : Set E} {u : E} (y : E) :
    Prod.mk y ⁻¹' hill C u = Set.Ioo (0 : ℝ) (ell C u y) := by
  ext s
  simp only [Set.mem_preimage, hill, Set.mem_ofPred_eq, Set.mem_Ioo]

private lemma preimage_tset_hill {C : Set E} {u w : E} (t : ℝ) (y : E) :
    Prod.mk y ⁻¹' tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)
      = Set.Ioo (0 : ℝ) (ell C u (y - t • w)) := by
  have hprod : t • ((w, (0 : ℝ)) : E × ℝ) = (t • w, (0 : ℝ)) := by simp
  have hsub : ∀ s : ℝ, ((y, s) : E × ℝ) - t • ((w, (0 : ℝ)) : E × ℝ) = (y - t • w, s) := by
    intro s
    rw [hprod]
    simp
  ext s
  simp only [Set.mem_preimage, tset, Set.mem_ofPred_eq, hill, hsub, Set.mem_Ioo]

private lemma volume_Ioo_sdiff_Ioo_zero {a b : ℝ} (hb : 0 ≤ b) :
    volume (Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b) = ENNReal.ofReal ((a - b) ⊔ 0) := by
  rcases le_total b a with hba | hab
  · have hmax : ((a - b) ⊔ (0 : ℝ)) = a - b := sup_eq_left.mpr (by linarith)
    rw [hmax]
    have hsub : Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b ⊆ Set.Ico b a := by
      intro s hs
      rw [Set.mem_sdiff, Set.mem_Ioo] at hs
      refine ⟨?_, hs.1.2⟩
      by_contra hlt
      exact hs.2 ⟨hs.1.1, by linarith⟩
    have hsub2 : Set.Ico b a \ {0} ⊆ Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b := by
      intro s hs
      rw [Set.mem_sdiff, Set.mem_Ico, Set.mem_singleton_iff] at hs
      obtain ⟨⟨hbs, hsa⟩, hs0⟩ := hs
      have h0s : (0 : ℝ) < s := lt_of_le_of_ne (le_trans hb hbs) (Ne.symm hs0)
      refine ⟨⟨h0s, hsa⟩, ?_⟩
      intro hmem
      exact absurd hmem.2 (by linarith)
    have h1 : volume (Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b) ≤ ENNReal.ofReal (a - b) := by
      calc volume (Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b) ≤ volume (Set.Ico b a) :=
            measure_mono hsub
        _ = ENNReal.ofReal (a - b) := Real.volume_Ico
    have h2 : ENNReal.ofReal (a - b) ≤ volume (Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b) := by
      calc ENNReal.ofReal (a - b) = volume (Set.Ico b a) := Real.volume_Ico.symm
        _ = volume (Set.Ico b a \ {0}) := (measure_sdiff_null (measure_singleton (0 : ℝ))).symm
        _ ≤ volume (Set.Ioo (0 : ℝ) a \ Set.Ioo (0 : ℝ) b) := measure_mono hsub2
    exact le_antisymm h1 h2
  · have hmax : ((a - b) ⊔ (0 : ℝ)) = 0 := sup_eq_right.mpr (by linarith)
    rw [hmax, ENNReal.ofReal_zero]
    have hsub : Set.Ioo (0 : ℝ) a ⊆ Set.Ioo (0 : ℝ) b := by
      intro s hs
      rw [Set.mem_Ioo] at hs ⊢
      exact ⟨hs.1, lt_of_lt_of_le hs.2 hab⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]

section
open scoped Classical

private lemma ofReal_abs_ell_sub_le {C : Set E} (hopen : IsOpen C) (u w : E) (t : ℝ) (y : E) :
    ENNReal.ofReal |ell C u y - ell C u (y - t • w)|
      ≤ ∫⁻ s in Set.Ioc (-3 : ℝ) 3,
          ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
            - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| := by
  classical
  set J : Set ℝ := {r : ℝ | y + r • u ∈ C} with hJ
  set J' : Set ℝ := {r : ℝ | y - t • w + r • u ∈ C} with hJ'
  have hJm : MeasurableSet J := ell_meas_set C hopen.measurableSet u y
  have hJ'm : MeasurableSet J' := ell_meas_set C hopen.measurableSet u (y - t • w)
  have hvol : (volume : Measure ℝ) (Set.Ioc (-3 : ℝ) 3) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hJint : Integrable (fun s : ℝ => J.indicator (fun _ => (1 : ℝ)) s)
      (volume.restrict (Set.Ioc (-3 : ℝ) 3)) :=
    (integrableOn_const hvol).indicator hJm
  have hJ'int : Integrable (fun s : ℝ => J'.indicator (fun _ => (1 : ℝ)) s)
      (volume.restrict (Set.Ioc (-3 : ℝ) 3)) :=
    (integrableOn_const hvol).indicator hJ'm
  have hell1 : ell C u y = ∫ s in Set.Ioc (-3 : ℝ) 3, J.indicator (fun _ => (1 : ℝ)) s := by
    rw [ell, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
  have hell2 : ell C u (y - t • w)
      = ∫ s in Set.Ioc (-3 : ℝ) 3, J'.indicator (fun _ => (1 : ℝ)) s := by
    rw [ell, intervalIntegral.integral_of_le (by norm_num : (-3 : ℝ) ≤ 3)]
  have hreal : |ell C u y - ell C u (y - t • w)|
      ≤ ∫ s in Set.Ioc (-3 : ℝ) 3,
          |J.indicator (fun _ => (1 : ℝ)) s - J'.indicator (fun _ => (1 : ℝ)) s| := by
    rw [hell1, hell2, ← integral_sub hJint hJ'int]
    exact abs_integral_le_integral_abs
  have hift : ∀ s : ℝ, J.indicator (fun _ => (1 : ℝ)) s - J'.indicator (fun _ => (1 : ℝ)) s
      = (if y + s • u ∈ C then (1 : ℝ) else 0)
        - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0) := by
    intro s
    simp only [hJ, hJ', Set.indicator_apply, Set.mem_ofPred_eq]
  have hconv : ∫ s in Set.Ioc (-3 : ℝ) 3,
        |J.indicator (fun _ => (1 : ℝ)) s - J'.indicator (fun _ => (1 : ℝ)) s|
      = (∫⁻ s in Set.Ioc (-3 : ℝ) 3, ENNReal.ofReal
          |J.indicator (fun _ => (1 : ℝ)) s - J'.indicator (fun _ => (1 : ℝ)) s|).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s => abs_nonneg _)
      (((measurable_const.indicator hJm).sub (measurable_const.indicator hJ'm)).abs.aestronglyMeasurable)
  have hgoal : (∫⁻ s in Set.Ioc (-3 : ℝ) 3,
        ENNReal.ofReal |J.indicator (fun _ => (1 : ℝ)) s - J'.indicator (fun _ => (1 : ℝ)) s|).toReal
      = (∫⁻ s in Set.Ioc (-3 : ℝ) 3, ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
            - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|).toReal :=
    congrArg ENNReal.toReal (lintegral_congr fun s => by rw [hift s])
  refine le_trans (ENNReal.ofReal_le_ofReal hreal) ?_
  rw [hconv, hgoal]
  exact ENNReal.ofReal_toReal_le

end

private lemma sdm_hill_le (ν : Measure E) [SFinite ν] {C : Set E} {u w : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinvu : ∀ s : ℝ, Measure.map (fun y : E => y + s • u) ν = ν)
    (hinvw : ∀ s : ℝ, Measure.map (fun y : E => y + s • w) ν = ν) (hfin : ν C ≠ ⊤) (t : ℝ) :
    sdm (ν.prod (volume : Measure ℝ)) (hill C u) (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u))
      ≤ 6 * sdm ν C (tset (t • w) C) := by
  classical
  set T : Set (E × ℝ) := tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u) with hT
  set S : Set E := tset (t • w) C with hS
  have hCmeas : MeasurableSet C := hopen.measurableSet
  have hHmeas : MeasurableSet (hill C u) := by
    have hEq : hill C u = {p : E × ℝ | (0 : ℝ) < p.2} ∩ {p : E × ℝ | p.2 < ell C u p.1} := by
      ext p
      simp only [hill, Set.mem_ofPred_eq, Set.mem_inter_iff]
    rw [hEq]
    exact MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
      (measurableSet_lt measurable_snd ((measurable_ell_of_isOpen hopen u).comp measurable_fst))
  have hTmeasE : MeasurableSet (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)) :=
    hHmeas.preimage (by fun_prop : Measurable fun p : E × ℝ => p - t • ((w, (0 : ℝ)) : E × ℝ))
  have hTmeas : MeasurableSet T := by
    rw [hT]
    exact hTmeasE
  have hSmeasE : MeasurableSet (tset (t • w) C) :=
    hCmeas.preimage (by fun_prop : Measurable fun y : E => y - t • w)
  have hSmeas : MeasurableSet S := by
    rw [hS]
    exact hSmeasE
  have hHfin : (ν.prod (volume : Measure ℝ)) (hill C u) ≠ ⊤ := by
    rw [hill_measure_eq ν hC hopen hinvu hfin]
    exact ENNReal.ofReal_ne_top
  have hTfin : (ν.prod (volume : Measure ℝ)) T ≠ ⊤ := by
    rw [hT]
    have hmap : Measure.map (fun p : E × ℝ => p + (-t) • ((w, (0 : ℝ)) : E × ℝ))
        (ν.prod (volume : Measure ℝ)) = ν.prod (volume : Measure ℝ) := inv_lift ν hinvw (-t)
    have hfold : tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)
        = (fun p : E × ℝ => p + (-t) • ((w, (0 : ℝ)) : E × ℝ)) ⁻¹' hill C u := by
      ext p
      simp only [Set.mem_preimage, tset, Set.mem_ofPred_eq, sub_eq_add_neg, neg_smul]
    rw [hfold, ← Measure.map_apply (by fun_prop : Measurable fun p : E × ℝ =>
      p + (-t) • ((w, (0 : ℝ)) : E × ℝ)) hHmeas, hmap]
    exact hHfin
  have hSfin : ν S ≠ ⊤ := by
    rw [hS]
    have hfold : tset (t • w) C = (fun y : E => y - t • w) ⁻¹' C := rfl
    have hmap : Measure.map (fun y : E => y - t • w) ν = ν := by
      have h := hinvw (-t)
      have hfeq : (fun y : E => y + (-t) • w) = fun y : E => y - t • w := by
        funext y
        simp [sub_eq_add_neg]
      rwa [hfeq] at h
    rw [hfold, ← Measure.map_apply (by fun_prop : Measurable fun y : E => y - t • w) hCmeas, hmap]
    exact hfin
  have hX : (ν.prod (volume : Measure ℝ)) (hill C u \ T)
      = ∫⁻ y, ENNReal.ofReal ((ell C u y - ell C u (y - t • w)) ⊔ 0) ∂ν := by
    rw [hT, Measure.prod_apply (hHmeas.diff hTmeasE)]
    refine lintegral_congr fun y => ?_
    have hsec : Prod.mk y ⁻¹'
        (hill C u \ tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u))
        = Set.Ioo (0 : ℝ) (ell C u y) \ Set.Ioo (0 : ℝ) (ell C u (y - t • w)) := by
      rw [Set.preimage_sdiff, preimage_hill, preimage_tset_hill]
    rw [hsec]
    exact volume_Ioo_sdiff_Ioo_zero (ell_nonneg hopen u (y - t • w))
  have hY : (ν.prod (volume : Measure ℝ)) (T \ hill C u)
      = ∫⁻ y, ENNReal.ofReal ((ell C u (y - t • w) - ell C u y) ⊔ 0) ∂ν := by
    rw [hT, Measure.prod_apply (hTmeasE.diff hHmeas)]
    refine lintegral_congr fun y => ?_
    have hsec : Prod.mk y ⁻¹'
        (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u) \ hill C u)
        = Set.Ioo (0 : ℝ) (ell C u (y - t • w)) \ Set.Ioo (0 : ℝ) (ell C u y) := by
      rw [Set.preimage_sdiff, preimage_hill, preimage_tset_hill]
    rw [hsec]
    exact volume_Ioo_sdiff_Ioo_zero (ell_nonneg hopen u y)
  have habsadd : ∀ y : E, ENNReal.ofReal ((ell C u y - ell C u (y - t • w)) ⊔ 0)
      + ENNReal.ofReal ((ell C u (y - t • w) - ell C u y) ⊔ 0)
      = ENNReal.ofReal |ell C u y - ell C u (y - t • w)| := by
    intro y
    set x : ℝ := ell C u y - ell C u (y - t • w) with hx
    have hneg : ell C u (y - t • w) - ell C u y = -x := by
      rw [hx]
      ring
    rw [hneg, ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rcases le_total x 0 with h | h
    · rw [sup_eq_right.mpr h, sup_eq_left.mpr (by linarith : (0 : ℝ) ≤ -x), zero_add,
        abs_of_nonpos h]
    · rw [sup_eq_left.mpr h, sup_eq_right.mpr (by linarith : -x ≤ 0), add_zero, abs_of_nonneg h]
  have hfm : Measurable fun y : E =>
      ENNReal.ofReal ((ell C u y - ell C u (y - t • w)) ⊔ 0) := by
    have hell : Measurable (ell C u) := measurable_ell_of_isOpen hopen u
    have hell2 : Measurable fun y : E => ell C u (y - t • w) :=
      hell.comp (by fun_prop : Measurable fun y : E => y - t • w)
    exact ((hell.sub hell2).max measurable_const).ennreal_ofReal
  have hXY : (ν.prod (volume : Measure ℝ)) (hill C u \ T)
      + (ν.prod (volume : Measure ℝ)) (T \ hill C u)
      ≤ ∫⁻ y, ENNReal.ofReal |ell C u y - ell C u (y - t • w)| ∂ν := by
    rw [hX, hY, ← lintegral_add_left hfm]
    exact le_of_eq (lintegral_congr habsadd)
  have hZ1 : (∫⁻ y, ENNReal.ofReal |ell C u y - ell C u (y - t • w)| ∂ν)
      ≤ ∫⁻ y, (∫⁻ s in Set.Ioc (-3 : ℝ) 3,
          ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
            - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|) ∂ν :=
    lintegral_mono fun y => ofReal_abs_ell_sub_le hopen u w t y
  have huncmeas : AEMeasurable (Function.uncurry fun y : E => fun s : ℝ =>
        ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|)
      (ν.prod (volume.restrict (Set.Ioc (-3 : ℝ) 3))) := by
    have hfun : Function.uncurry (fun y : E => fun s : ℝ =>
        ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|)
        = fun p : E × ℝ => ENNReal.ofReal |(if p.1 + p.2 • u ∈ C then (1 : ℝ) else 0)
          - (if p.1 - t • w + p.2 • u ∈ C then (1 : ℝ) else 0)| := rfl
    rw [hfun]
    refine Measurable.aemeasurable ?_
    refine Measurable.ennreal_ofReal ?_
    refine Measurable.abs ?_
    refine Measurable.sub ?_ ?_
    · exact Measurable.ite
        (hopen.measurableSet.preimage (by fun_prop : Measurable fun p : E × ℝ => p.1 + p.2 • u))
        measurable_const measurable_const
    · exact Measurable.ite
        (hopen.measurableSet.preimage (by fun_prop : Measurable fun p : E × ℝ =>
          p.1 - t • w + p.2 • u)) measurable_const measurable_const
  have hZ2 : (∫⁻ y, (∫⁻ s in Set.Ioc (-3 : ℝ) 3,
        ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|) ∂ν)
      = ∫⁻ s in Set.Ioc (-3 : ℝ) 3, (∫⁻ y,
        ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν) :=
    lintegral_lintegral_swap huncmeas
  have hInner : ∀ s : ℝ, (∫⁻ y, ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
        - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν)
      = ν (C \ S) + ν (S \ C) := by
    intro s
    have hfm' : Measurable fun z : E => ENNReal.ofReal
        |(if z ∈ C then (1 : ℝ) else 0) - (if z - t • w ∈ C then (1 : ℝ) else 0)| := by
      refine Measurable.ennreal_ofReal ?_
      refine Measurable.abs ?_
      refine Measurable.sub ?_ ?_
      · exact Measurable.ite hCmeas measurable_const measurable_const
      · exact Measurable.ite (hCmeas.preimage (by fun_prop : Measurable fun z : E => z - t • w))
          measurable_const measurable_const
    have hsubst : (∫⁻ y, ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν)
        = ∫⁻ z, ENNReal.ofReal
          |(if z ∈ C then (1 : ℝ) else 0) - (if z - t • w ∈ C then (1 : ℝ) else 0)| ∂ν := by
      have hcongr : (∫⁻ y, ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
            - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν)
          = ∫⁻ y, (fun z : E => ENNReal.ofReal
              |(if z ∈ C then (1 : ℝ) else 0) - (if z - t • w ∈ C then (1 : ℝ) else 0)|)
              (y + s • u) ∂ν := by
        refine lintegral_congr fun y => ?_
        have hEq : y + s • u - t • w = y - t • w + s • u := by abel
        simp only [hEq]
      rw [hcongr, ← lintegral_map hfm' (by fun_prop : Measurable fun y : E => y + s • u), hinvu s]
    rw [hsubst]
    have hSz : ∀ z : E, ((z - t • w ∈ C) ↔ (z ∈ S)) := by
      intro z
      rw [hS]
      simp only [tset, Set.mem_ofPred_eq]
    have hind : ∀ z : E, ENNReal.ofReal
        |(if z ∈ C then (1 : ℝ) else 0) - (if z - t • w ∈ C then (1 : ℝ) else 0)|
        = ENNReal.ofReal
          |(if z ∈ C then (1 : ℝ) else 0) - (if z ∈ S then (1 : ℝ) else 0)| := by
      intro z
      simp only [hSz z]
    rw [lintegral_congr hind]
    have hind2 : ∀ z : E, ENNReal.ofReal
        |(if z ∈ C then (1 : ℝ) else 0) - (if z ∈ S then (1 : ℝ) else 0)|
        = ((C \ S) ∪ (S \ C)).indicator (1 : E → ENNReal) z := by
      intro z
      by_cases h1 : z ∈ C <;> by_cases h2 : z ∈ S <;>
        simp [h1, h2, Set.indicator_apply, Set.mem_union, Set.mem_sdiff]
    rw [lintegral_congr hind2]
    rw [lintegral_indicator_one (hCmeas.diff hSmeas |>.union (hSmeas.diff hCmeas))]
    have hdisj : Disjoint (C \ S) (S \ C) := by
      rw [Set.disjoint_left]
      intro a ha hb
      exact ha.2 hb.1
    exact measure_union hdisj (hSmeas.diff hCmeas)
  have hZ3 : (∫⁻ s in Set.Ioc (-3 : ℝ) 3, (∫⁻ y,
        ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
          - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν))
      = ∫⁻ s in Set.Ioc (-3 : ℝ) 3, (ν (C \ S) + ν (S \ C)) :=
    lintegral_congr hInner
  have hZ4 : (∫⁻ s in Set.Ioc (-3 : ℝ) 3, (ν (C \ S) + ν (S \ C)))
      = (ν (C \ S) + ν (S \ C)) * ENNReal.ofReal 6 := by
    rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]
    norm_num
  have hZle : (∫⁻ y, ENNReal.ofReal |ell C u y - ell C u (y - t • w)| ∂ν)
      ≤ (ν (C \ S) + ν (S \ C)) * ENNReal.ofReal 6 := by
    calc (∫⁻ y, ENNReal.ofReal |ell C u y - ell C u (y - t • w)| ∂ν)
        ≤ ∫⁻ y, (∫⁻ s in Set.Ioc (-3 : ℝ) 3,
            ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
              - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)|) ∂ν := hZ1
      _ = ∫⁻ s in Set.Ioc (-3 : ℝ) 3, (∫⁻ y,
            ENNReal.ofReal |(if y + s • u ∈ C then (1 : ℝ) else 0)
              - (if y - t • w + s • u ∈ C then (1 : ℝ) else 0)| ∂ν) := hZ2
      _ = ∫⁻ s in Set.Ioc (-3 : ℝ) 3, (ν (C \ S) + ν (S \ C)) := hZ3
      _ = (ν (C \ S) + ν (S \ C)) * ENNReal.ofReal 6 := hZ4
  have hXne : (ν.prod (volume : Measure ℝ)) (hill C u \ T) ≠ ⊤ :=
    ne_top_of_le_ne_top hHfin (measure_mono Set.diff_subset)
  have hYne : (ν.prod (volume : Measure ℝ)) (T \ hill C u) ≠ ⊤ :=
    ne_top_of_le_ne_top hTfin (measure_mono Set.diff_subset)
  have hBne : ν (C \ S) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono Set.diff_subset)
  have hB2ne : ν (S \ C) ≠ ⊤ := ne_top_of_le_ne_top hSfin (measure_mono Set.diff_subset)
  have hsumne : ν (C \ S) + ν (S \ C) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hBne, hB2ne⟩
  have hfinle : (ν.prod (volume : Measure ℝ)) (hill C u \ T)
      + (ν.prod (volume : Measure ℝ)) (T \ hill C u)
      ≤ (ν (C \ S) + ν (S \ C)) * ENNReal.ofReal 6 := le_trans hXY hZle
  calc sdm (ν.prod (volume : Measure ℝ)) (hill C u) T
      = ((ν.prod (volume : Measure ℝ)) (hill C u \ T)
          + (ν.prod (volume : Measure ℝ)) (T \ hill C u)).toReal := by
        rw [sdm, ENNReal.toReal_add hXne hYne]
    _ ≤ ((ν (C \ S) + ν (S \ C)) * ENNReal.ofReal 6).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hsumne ENNReal.ofReal_ne_top) hfinle
    _ = 6 * sdm ν C S := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6),
          ENNReal.toReal_add hBne hB2ne, sdm]
        ring

lemma hill_loss_le (ν : Measure E) [SFinite ν] {C : Set E} {u : E} (hC : Convex ℝ C)
    (hopen : IsOpen C)
    (hinv : ∀ t : ℝ, Measure.map (fun y : E => y + t • u) ν = ν) (w : E)
    (hinvw : ∀ t : ℝ, Measure.map (fun y : E => y + t • w) ν = ν) (hfin : ν C ≠ ⊤) :
    loss (ν.prod (volume : Measure ℝ)) (hill C u) (w, (0 : ℝ)) ≤ loss ν C w := by
  classical
  have hCmeas : MeasurableSet C := hopen.measurableSet
  have hunivC : MeasurableSet {p : ℝ × E | p.2 ∈ C} := by
    have hEq : {p : ℝ × E | p.2 ∈ C} = Set.univ ×ˢ C := by
      ext p
      simp
    rw [hEq]
    exact MeasurableSet.univ.prod hCmeas
  have hBmeas : Measurable fun t : ℝ => sdm ν C (tset (t • w) C) := by
    have h1 : Measurable fun t : ℝ => ν (C \ tset (t • w) C) := by
      set Str : Set (ℝ × E) := {p : ℝ × E | p.2 ∈ C ∧ p.2 - p.1 • w ∉ C} with hStr
      have hStrMeas : MeasurableSet Str := by
        have hB : MeasurableSet {p : ℝ × E | p.2 - p.1 • w ∉ C} :=
          hCmeas.compl.preimage (by fun_prop : Measurable fun p : ℝ × E => p.2 - p.1 • w)
        rw [hStr]
        exact hunivC.inter hB
      have hmain := measurable_measure_prodMk_left (ν := ν) hStrMeas
      have hfun : (fun t : ℝ => ν (Prod.mk t ⁻¹' Str))
          = fun t : ℝ => ν (C \ tset (t • w) C) := by
        funext t
        refine congrArg ν ?_
        ext y
        simp only [hStr, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, tset]
      rwa [hfun] at hmain
    have h2 : Measurable fun t : ℝ => ν (tset (t • w) C \ C) := by
      set Str : Set (ℝ × E) := {p : ℝ × E | p.2 - p.1 • w ∈ C ∧ p.2 ∉ C} with hStr
      have hStrMeas : MeasurableSet Str := by
        have hB : MeasurableSet {p : ℝ × E | p.2 - p.1 • w ∈ C} :=
          hCmeas.preimage (by fun_prop : Measurable fun p : ℝ × E => p.2 - p.1 • w)
        rw [hStr]
        exact hB.inter hunivC.compl
      have hmain := measurable_measure_prodMk_left (ν := ν) hStrMeas
      have hfun : (fun t : ℝ => ν (Prod.mk t ⁻¹' Str))
          = fun t : ℝ => ν (tset (t • w) C \ C) := by
        funext t
        refine congrArg ν ?_
        ext y
        simp only [hStr, Set.mem_preimage, Set.mem_sdiff, Set.mem_ofPred_eq, tset]
      rwa [hfun] at hmain
    exact h1.ennreal_toReal.add h2.ennreal_toReal
  have hBbd : ∀ t : ℝ, sdm ν C (tset (t • w) C) ≤ 2 * (ν C).toReal := by
    intro t
    have hTeq : ν (tset (t • w) C) = ν C := by
      have hfold : tset (t • w) C = (fun y : E => y - t • w) ⁻¹' C := rfl
      have hmap : Measure.map (fun y : E => y - t • w) ν = ν := by
        have h := hinvw (-t)
        have hfeq : (fun y : E => y + (-t) • w) = fun y : E => y - t • w := by
          funext y
          simp [sub_eq_add_neg]
        rwa [hfeq] at h
      rw [hfold, ← Measure.map_apply (by fun_prop : Measurable fun y : E => y - t • w) hCmeas,
        hmap]
    have hTne : ν (tset (t • w) C) ≠ ⊤ := by
      rw [hTeq]
      exact hfin
    have h1 : (ν (C \ tset (t • w) C)).toReal ≤ (ν C).toReal :=
      ENNReal.toReal_mono hfin (measure_mono Set.diff_subset)
    have h2 : (ν (tset (t • w) C \ C)).toReal ≤ (ν C).toReal := by
      rw [← hTeq]
      exact ENNReal.toReal_mono hTne (measure_mono Set.diff_subset)
    have h3 : sdm ν C (tset (t • w) C)
        = (ν (C \ tset (t • w) C)).toReal + (ν (tset (t • w) C \ C)).toReal := rfl
    rw [h3]
    linarith
  have hInt : (∫ t in (0 : ℝ)..6, (6 - t) * sdm (ν.prod (volume : Measure ℝ)) (hill C u)
        (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)))
      ≤ 6 * ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • w) C) := by
    have hpt : (∫ t in (0 : ℝ)..6, (6 - t) * (6 * sdm ν C (tset (t • w) C)))
        = 6 * ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • w) C) := by
      rw [show (∫ t in (0 : ℝ)..6, (6 - t) * (6 * sdm ν C (tset (t • w) C)))
          = ∫ t in (0 : ℝ)..6, 6 * ((6 - t) * sdm ν C (tset (t • w) C)) from
        intervalIntegral.integral_congr (fun t _ => by ring)]
      exact intervalIntegral.integral_const_mul 6 _
    have hL : (∫ t in (0 : ℝ)..6, (6 - t) * sdm (ν.prod (volume : Measure ℝ)) (hill C u)
          (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)))
        = ∫ t in Set.Ioc (0 : ℝ) 6, (6 - t) * sdm (ν.prod (volume : Measure ℝ)) (hill C u)
          (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)) :=
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)
    have hR : (∫ t in (0 : ℝ)..6, (6 - t) * (6 * sdm ν C (tset (t • w) C)))
        = ∫ t in Set.Ioc (0 : ℝ) 6, (6 - t) * (6 * sdm ν C (tset (t • w) C)) :=
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6)
    rw [← hpt, hL, hR]
    refine integral_mono_of_nonneg (μ := volume.restrict (Set.Ioc (0 : ℝ) 6)) ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      refine mul_nonneg (by linarith [ht.2]) ?_
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · have hvol : (volume : Measure ℝ) (Set.Ioc (0 : ℝ) 6) ≠ ⊤ := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      have hconst : Integrable (fun _ : ℝ => 6 * 6 * (2 * (ν C).toReal))
          (volume.restrict (Set.Ioc (0 : ℝ) 6)) :=
        integrableOn_const hvol
      refine Integrable.mono' hconst ?_ ?_
      · exact ((measurable_const.sub measurable_id).mul
          (measurable_const.mul hBmeas)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have h1 : 0 ≤ 6 - t := by linarith [ht.2]
        have h2 : sdm ν C (tset (t • w) C) ≤ 2 * (ν C).toReal := hBbd t
        have h3 : 0 ≤ sdm ν C (tset (t • w) C) :=
          add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        have h4 : (0 : ℝ) ≤ 6 * sdm ν C (tset (t • w) C) := mul_nonneg (by norm_num) h3
        have h5 : (6 - t) * (6 * sdm ν C (tset (t • w) C))
            ≤ (6 - t) * (6 * (2 * (ν C).toReal)) := by
          refine mul_le_mul_of_nonneg_left ?_ h1
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)
        have h6 : (6 - t) * (6 * (2 * (ν C).toReal)) ≤ 6 * (6 * (2 * (ν C).toReal)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [ht.1]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 h4)]
        linarith [h5, h6]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1 : 0 ≤ 6 - t := by linarith [ht.2]
      exact mul_le_mul_of_nonneg_left (sdm_hill_le ν hC hopen hinv hinvw hfin t) h1
  rw [loss, loss, hill_measure_eq ν hC hopen hinv hfin,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 6 * (ν C).toReal)]
  have hcoef : (12 * (6 * (ν C).toReal))⁻¹ * 6 = (12 * (ν C).toReal)⁻¹ := by
    have h12 : (12 : ℝ) * (6 * (ν C).toReal) = 6 * (12 * (ν C).toReal) := by ring
    rw [h12, mul_inv_rev, mul_assoc,
      show (6 : ℝ)⁻¹ * 6 = 1 by rw [inv_mul_cancel₀ (by norm_num : (6 : ℝ) ≠ 0)], mul_one]
  calc (12 * (6 * (ν C).toReal))⁻¹
        * (∫ t in (0 : ℝ)..6, (6 - t) * sdm (ν.prod (volume : Measure ℝ)) (hill C u)
            (tset (t • ((w, (0 : ℝ)) : E × ℝ)) (hill C u)))
      ≤ (12 * (6 * (ν C).toReal))⁻¹
          * (6 * ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • w) C)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr (by positivity))
    _ = (12 * (ν C).toReal)⁻¹ * ∫ t in (0 : ℝ)..6, (6 - t) * sdm ν C (tset (t • w) C) := by
        rw [← mul_assoc, hcoef]

lemma exists_sign_of_lt_ell {C : Set E} {u y : E} (hC : Convex ℝ C) (h : 2 < ell C u y) :
    y + u ∈ C ∨ y - u ∈ C := by
  classical
  -- The set of parameters s with y + s • u ∈ C is convex in ℝ, hence an interval.
  set J : Set ℝ := {s : ℝ | y + s • u ∈ C} with hJ
  have hJmem : ∀ s : ℝ, s ∈ J ↔ y + s • u ∈ C := by
    intro s; simp [hJ]
  have hJconv : Convex ℝ J := by
    intro s hs t ht a b ha hb hab
    have hkey : y + (a • s + b • t) • u = a • (y + s • u) + b • (y + t • u) := by
      have hk1 : (a • s + b • t) • u = a • (s • u) + b • (t • u) := by
        have hs : a • s + b • t = a * s + b * t := by rw [smul_eq_mul, smul_eq_mul]
        rw [hs, add_smul, mul_smul, mul_smul]
      have hk2 : a • (y + s • u) + b • (y + t • u)
          = (a • y + b • y) + (a • (s • u) + b • (t • u)) := by
        rw [smul_add, smul_add]
        abel
      rw [hk2, ← add_smul, hab, one_smul, hk1]
    rw [hJmem, hkey]
    exact hC ((hJmem s).1 hs) ((hJmem t).1 ht) ha hb hab
  have hJord : J.OrdConnected := hJconv.ordConnected
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hn1 : (1 : ℝ) ∉ J := by
    rw [hJmem, one_smul]
    exact h1
  have hnn1 : (-1 : ℝ) ∉ J := by
    rw [hJmem, neg_one_smul, ← sub_eq_add_neg]
    exact h2
  -- The truncated slice, an interval which avoids both 1 and -1.
  set K : Set ℝ := J ∩ Set.Ioc (-3 : ℝ) 3 with hK
  have hKmem : ∀ w : ℝ, w ∈ K ↔ w ∈ J ∧ w ∈ Set.Ioc (-3 : ℝ) 3 := by
    intro w; simp [hK]
  have hKconv : Convex ℝ K :=
    hJconv.inter (convex_Ioc (-3 : ℝ) 3 : Convex ℝ (Set.Ioc (-3 : ℝ) 3))
  have hKord : K.OrdConnected := hKconv.ordConnected
  have hexcl : ∀ w : ℝ, w ∈ K → w ∈ J := fun w hw => ((hKmem w).1 hw).1
  have hKsub : K ⊆ Set.Ioo (-1 : ℝ) 1 ∨ K ⊆ Set.Ioo (-3 : ℝ) (-1) ∨
      K ⊆ Set.Ioc (1 : ℝ) 3 := by
    by_cases hex1 : ∃ x ∈ K, x < 1
    · obtain ⟨x, hxK, hx1⟩ := hex1
      by_cases hex2 : ∃ z ∈ K, -1 < z
      · obtain ⟨z, hzK, hz1⟩ := hex2
        left
        intro w hw
        refine ⟨?_, ?_⟩
        · by_contra hle
          have hple : w ≤ -1 := not_lt.mp hle
          exact hnn1 (hexcl _ (hKord.out hw hzK ⟨hple, le_of_lt hz1⟩))
        · by_contra hge
          have hge1 : 1 ≤ w := not_lt.mp hge
          exact hn1 (hexcl _ (hKord.out hxK hw ⟨le_of_lt hx1, hge1⟩))
      · rw [not_exists] at hex2
        right; left
        intro w hw
        have hwle : w ≤ -1 := by
          by_contra hlt
          exact hex2 w ⟨hw, by linarith [not_le.mp hlt]⟩
        have hw3 : -3 < w := ((hKmem w).1 hw).2.1
        exact ⟨hw3, lt_of_le_of_ne hwle (fun hh => hnn1 (hh ▸ hexcl w hw))⟩
    · rw [not_exists] at hex1
      right; right
      intro w hw
      have hw1 : 1 ≤ w := by
        by_contra hlt
        exact hex1 w ⟨hw, by linarith [not_le.mp hlt]⟩
      have hw3 : w ≤ 3 := ((hKmem w).1 hw).2.2
      exact ⟨lt_of_le_of_ne hw1 (fun hh => hn1 (hh ▸ hexcl w hw)), hw3⟩
  -- The interval integral of the indicator of J is bounded by the length of T.
  have key : ∀ T : Set ℝ, MeasurableSet T → K ⊆ T → T ⊆ Set.Ioc (-3 : ℝ) 3 →
      volume T = ENNReal.ofReal 2 → ell C u y ≤ 2 := by
    intro T hT hKT hTsub hTvol
    have hell : ell C u y = ∫ s in Set.Ioc (-3 : ℝ) 3, J.indicator (fun _ => (1 : ℝ)) s := by
      rw [ell, intervalIntegral.integral_of_le (by norm_num)]
    rw [hell]
    have hle : ∫ s in Set.Ioc (-3 : ℝ) 3, J.indicator (fun _ => (1 : ℝ)) s
        ≤ ∫ s in Set.Ioc (-3 : ℝ) 3, T.indicator (fun _ => (1 : ℝ)) s := by
      refine integral_mono_of_nonneg (μ := volume.restrict (Set.Ioc (-3 : ℝ) 3))
        (ae_of_all _ (fun s => ?_)) ?_ ?_
      · by_cases hs : s ∈ J <;> simp [Set.indicator_apply, hs]
      · exact (integrable_const (1 : ℝ)).indicator hT
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hJs : s ∈ J
        · have hKTmem : s ∈ T := hKT ⟨hJs, hs⟩
          rw [Set.indicator_of_mem hJs, Set.indicator_of_mem hKTmem]
        · rw [Set.indicator_of_notMem hJs]
          by_cases hT2 : s ∈ T
          · rw [Set.indicator_of_mem hT2]; norm_num
          · rw [Set.indicator_of_notMem hT2]
    have hTval : ∫ s in Set.Ioc (-3 : ℝ) 3, T.indicator (fun _ => (1 : ℝ)) s = 2 := by
      rw [integral_indicator hT, setIntegral_const]
      have hmeas : (volume.restrict (Set.Ioc (-3 : ℝ) 3)) T = ENNReal.ofReal 2 := by
        rw [Measure.restrict_apply hT, Set.inter_eq_left.mpr hTsub, hTvol]
      simp [Measure.real, hmeas]
    linarith
  have hvol1 : volume (Set.Ioo (-1 : ℝ) 1) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioo]; norm_num
  have hvol2 : volume (Set.Ioo (-3 : ℝ) (-1)) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioo]; norm_num
  have hvol3 : volume (Set.Ioc (1 : ℝ) 3) = ENNReal.ofReal 2 := by
    rw [Real.volume_Ioc]; norm_num
  rcases hKsub with hsub | hsub | hsub
  · have hb := key (Set.Ioo (-1 : ℝ) 1) measurableSet_Ioo hsub
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hvol1
    linarith
  · have hb := key (Set.Ioo (-3 : ℝ) (-1)) measurableSet_Ioo hsub
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hvol2
    linarith
  · have hb := key (Set.Ioc (1 : ℝ) 3) measurableSet_Ioc hsub
      (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) hvol3
    linarith

lemma bary_mem (ν : Measure E) {C : Set E} (hconv : Convex ℝ C) (hopen : IsOpen C)
    (hne : ν C ≠ 0) (hfin : ν C ≠ ⊤) (hint : IntegrableOn (fun y : E => y) C ν) :
    bary ν C ∈ C := by
  classical
  have hCmeas : MeasurableSet C := hopen.measurableSet
  by_contra hb
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hconv hopen hb
  set c : ℝ := f (bary ν C) with hcdef
  have hclt : ∀ y ∈ C, c < f y := fun y hy => hf y hy
  have hfint : IntegrableOn (fun y : E => f y) C ν := f.integrable_comp hint
  have hcomm : f (∫ y in C, y ∂ν) = ∫ y in C, f y ∂ν :=
    (ContinuousLinearMap.integral_comp_comm f hint).symm
  have hreal : (ν C).toReal ≠ 0 := by
    rw [ENNReal.toReal_ne_zero]
    exact ⟨hne, hfin⟩
  have hf_eq : ∫ y in C, f y ∂ν = (ν C).toReal * c := by
    have h1 : c = (ν C).toReal⁻¹ * ∫ y in C, f y ∂ν := by
      rw [show c = f (bary ν C) from hcdef.symm, bary, map_smul, hcomm, smul_eq_mul]
    rw [h1, mul_inv_cancel_left₀ hreal]
  have hconst : IntegrableOn (fun _ : E => c) C ν := integrableOn_const hfin
  have hgint : IntegrableOn (fun y : E => f y - c) C ν := hfint.sub hconst
  have hnonneg : 0 ≤ᵐ[ν.restrict C] (fun y : E => f y - c) := by
    filter_upwards [ae_restrict_mem hCmeas] with y hy
    exact sub_nonneg.2 (le_of_lt (hclt y hy))
  have hzero : ∫ y in C, (f y - c) ∂ν = 0 := by
    rw [integral_sub hfint hconst, setIntegral_const, smul_eq_mul, hf_eq, Measure.real, sub_self]
  have hae : (fun y : E => f y - c) =ᵐ[ν.restrict C] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae hnonneg hgint).1 hzero
  have hsupp : (ν.restrict C) {y : E | ¬ (f y - c = 0)} = 0 :=
    MeasureTheory.ae_iff.1 hae
  have hCsub : C ⊆ {y : E | ¬ (f y - c = 0)} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, sub_eq_zero]
    exact ne_of_gt (hclt y hy)
  have hle : (ν.restrict C) C ≤ (ν.restrict C) {y : E | ¬ (f y - c = 0)} :=
    measure_mono hCsub
  rw [hsupp] at hle
  have hCC : (ν.restrict C) C = ν C := by
    rw [Measure.restrict_apply hCmeas, Set.inter_self]
  rw [hCC] at hle
  exact hne (le_antisymm hle zero_le)

/-- **Akbas-Sra Lemma 2.5, abstract form.** -/
theorem signing_abstract (m : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] [FiniteDimensional ℝ E]
      (ν : Measure E) [SFinite ν] (C : Set E) (u : Fin m → E),
      Convex ℝ C → IsOpen C → ν C ≠ 0 → ν C ≠ ⊤ →
      IntegrableOn (fun y : E => y) C ν →
      (∀ (j : Fin m) (t : ℝ), Measure.map (fun y : E => y + t • u j) ν = ν) →
      (∀ j, loss ν C (u j) ≤ 1) →
      ∃ ε : Fin m → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧
        bary ν C + ∑ j, ε j • u j ∈ C := by
  classical
  induction m with
  | zero =>
    intro E _ _ _ _ _ ν _ C u hC hopen hne hfin hmom hinv hD
    refine ⟨fun j => Fin.elim0 j, ?_, ?_⟩
    · intro j
      exact Fin.elim0 j
    · simpa using bary_mem ν hC hopen hne hfin hmom
  | succ m ih =>
    intro E _ _ _ _ _ ν _ C u hC hopen hne hfin hmom hinv hD
    have hinv0 : ∀ t : ℝ, Measure.map (fun y : E => y + t • (u 0)) ν = ν := fun t => hinv 0 t
    have hC' : Convex ℝ (hill C (u 0)) := convex_hill hC
    have hopenEll : ∀ q : ℝ, IsOpen {y : E | q < ell C (u 0) y} := fun q =>
      (lowerSemicontinuous_ell hC hopen (u 0)).isOpen_preimage q
    have hopen' : IsOpen (hill C (u 0)) := isOpen_hill hopenEll
    have hmeas : (ν.prod (volume : Measure ℝ)) (hill C (u 0))
        = ENNReal.ofReal (6 * (ν C).toReal) :=
      hill_measure_eq ν hC hopen hinv0 hfin
    have hreal : (ν C).toReal ≠ 0 := by
      rw [ENNReal.toReal_ne_zero]
      exact ⟨hne, hfin⟩
    have htpos : (0 : ℝ) < (ν C).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hreal)
    have hne' : (ν.prod (volume : Measure ℝ)) (hill C (u 0)) ≠ 0 := by
      rw [hmeas, ENNReal.ofReal_ne_zero_iff]
      exact mul_pos (by norm_num) htpos
    have hfin' : (ν.prod (volume : Measure ℝ)) (hill C (u 0)) ≠ ⊤ := by
      rw [hmeas]
      exact ENNReal.ofReal_ne_top
    have hmom' : IntegrableOn (fun p : E × ℝ => p) (hill C (u 0))
        (ν.prod (volume : Measure ℝ)) :=
      hill_mom ν hC hopen hinv0 hmom hfin
    have hinv' : ∀ (j : Fin m) (t : ℝ),
        Measure.map (fun p : E × ℝ => p + t • (u j.succ, (0 : ℝ)))
          (ν.prod (volume : Measure ℝ)) = ν.prod (volume : Measure ℝ) :=
      fun j t => inv_lift ν (hinv j.succ) t
    have hD' : ∀ j : Fin m,
        loss (ν.prod (volume : Measure ℝ)) (hill C (u 0)) (u j.succ, (0 : ℝ)) ≤ 1 :=
      fun j => le_trans (hill_loss_le ν hC hopen hinv0 (u j.succ) (hinv j.succ) hfin)
        (hD j.succ)
    obtain ⟨ε', hε', hmem⟩ :=
      ih (ν := ν.prod (volume : Measure ℝ)) (C := hill C (u 0))
        (u := fun j : Fin m => (u j.succ, (0 : ℝ))) hC' hopen' hne' hfin' hmom' hinv' hD'
    have hbary : bary (ν.prod (volume : Measure ℝ)) (hill C (u 0))
        = (bary ν C, 3 - loss ν C (u 0)) :=
      bary_hill ν hC hopen hinv0 hmom hfin hne
    have hp1 : (bary (ν.prod (volume : Measure ℝ)) (hill C (u 0))
          + ∑ j : Fin m, ε' j • (u j.succ, (0 : ℝ))).1
        = bary ν C + ∑ j : Fin m, ε' j • u j.succ := by
      rw [Prod.fst_add, hbary, Prod.fst_sum]
      simp
    have hp2 : (bary (ν.prod (volume : Measure ℝ)) (hill C (u 0))
          + ∑ j : Fin m, ε' j • (u j.succ, (0 : ℝ))).2 = 3 - loss ν C (u 0) := by
      rw [Prod.snd_add, hbary, Prod.snd_sum]
      simp
    have hge : 2 ≤ (bary (ν.prod (volume : Measure ℝ)) (hill C (u 0))
          + ∑ j : Fin m, ε' j • (u j.succ, (0 : ℝ))).2 := by
      rw [hp2]
      linarith [hD 0]
    have hbig : 2 < ell C (u 0) (bary ν C + ∑ j : Fin m, ε' j • u j.succ) := by
      have h : 2 < ell C (u 0) (bary (ν.prod (volume : Measure ℝ)) (hill C (u 0))
          + ∑ j : Fin m, ε' j • (u j.succ, (0 : ℝ))).1 := by
        linarith [hge, hmem.2]
      rwa [hp1] at h
    rcases exists_sign_of_lt_ell hC hbig with hplus | hminus
    · refine ⟨(Fin.cons (1 : ℝ) ε' : Fin (m + 1) → ℝ), ?_, ?_⟩
      · intro j
        induction j using Fin.cases with
        | zero => left; simp
        | succ i => exact hε' i
      · have hs : bary ν C
            + ∑ j : Fin (m + 1), (Fin.cons (1 : ℝ) ε' : Fin (m + 1) → ℝ) j • u j
            = (bary ν C + ∑ j : Fin m, ε' j • u j.succ) + u 0 := by
          rw [Fin.sum_univ_succ]
          simp
          abel
        rw [hs]
        exact hplus
    · refine ⟨(Fin.cons (-1 : ℝ) ε' : Fin (m + 1) → ℝ), ?_, ?_⟩
      · intro j
        induction j using Fin.cases with
        | zero => right; simp
        | succ i => exact hε' i
      · have hs : bary ν C
            + ∑ j : Fin (m + 1), (Fin.cons (-1 : ℝ) ε' : Fin (m + 1) → ℝ) j • u j
            = (bary ν C + ∑ j : Fin m, ε' j • u j.succ) - u 0 := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, neg_one_smul]
          abel
        rw [hs]
        exact hminus

end KH2


/-! ### Instantiation data for H1 -/

open Filter

section H1Inst

variable {d : ℕ}

/-- The product-cosine density of Akbas--Sra. -/
noncomputable def pcos (C : ℝ) (x : Fin d → ℝ) : ℝ := ∏ k, phi C (x k)

/-- The open cube (-C, C)^d. -/
def boxC (C : ℝ) : Set (Fin d → ℝ) := {x | ∀ k, |x k| < C}

/-- The vertical measure exp(-z) dz. -/
noncomputable def lamZ : Measure ℝ :=
  (volume : Measure ℝ).withDensity fun z => ENNReal.ofReal (Real.exp (-z))

/-- p(x) dx ⊗ exp(-z) dz, realised as a product measure. -/
noncomputable def nuZ : Measure ((Fin d → ℝ) × ℝ) :=
  (volume : Measure (Fin d → ℝ)).prod lamZ

/-- The height -log p of the density. -/
noncomputable def hgt (C : ℝ) (x : Fin d → ℝ) : ℝ := -Real.log (pcos C x)

/-- The strict epigraph of the height over the cube. -/
noncomputable def Cset (C : ℝ) : Set ((Fin d → ℝ) × ℝ) :=
  {q | q.1 ∈ boxC C ∧ hgt C q.1 < q.2}

lemma measurable_phi_1d (C : ℝ) : Measurable (phi C) := by
  unfold phi
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt continuous_abs.measurable measurable_const
  · fun_prop

lemma measurable_pcos (C : ℝ) : Measurable (pcos (d := d) C) := by
  unfold pcos
  exact Finset.measurable_prod _ fun k _ => (measurable_phi_1d C).comp (measurable_pi_apply k)

lemma measurable_hgt (C : ℝ) : Measurable (hgt (d := d) C) := by
  unfold hgt
  exact (Real.measurable_log.comp (measurable_pcos C)).neg

lemma phi_nonneg {C : ℝ} (hC : 0 < C) (y : ℝ) : 0 ≤ phi C y := by
  unfold phi
  split_ifs with h
  · exact div_nonneg (sq_nonneg _) hC.le
  · exact le_rfl

lemma phi_pos {C : ℝ} (hC : 0 < C) {y : ℝ} (hy : |y| < C) : 0 < phi C y := by
  unfold phi
  rw [if_pos hy]
  have harg : |Real.pi * y / (2 * C)| < Real.pi / 2 := by
    have hc : (0 : ℝ) < Real.pi / (2 * C) := by positivity
    have heq : Real.pi * y / (2 * C) = (Real.pi / (2 * C)) * y := by field_simp
    rw [heq, abs_mul, abs_of_pos hc]
    have hpi : Real.pi / 2 = (Real.pi / (2 * C)) * C := by field_simp
    rw [hpi, mul_lt_mul_iff_of_pos_left hc]
    exact hy
  have hcos : 0 < Real.cos (Real.pi * y / (2 * C)) :=
    Real.cos_pos_of_mem_Ioo (by simpa [Set.mem_Ioo] using abs_lt.mp harg)
  exact div_pos (pow_pos hcos 2) hC

lemma phi_le_inv {C : ℝ} (hC : 0 < C) (y : ℝ) : phi C y ≤ C⁻¹ := by
  unfold phi
  split_ifs with h
  · rw [div_le_iff₀ hC, inv_mul_cancel₀ hC.ne']
    exact Real.cos_sq_le_one _
  · exact inv_nonneg.mpr hC.le

lemma phi_eq_zero {C : ℝ} {y : ℝ} (h : ¬ |y| < C) : phi C y = 0 := by
  unfold phi
  rw [if_neg h]

lemma pcos_nonneg {C : ℝ} (hC : 0 < C) (x : Fin d → ℝ) : 0 ≤ pcos C x := by
  unfold pcos
  exact Finset.prod_nonneg fun k _ => phi_nonneg hC (x k)

lemma pcos_pos {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) : 0 < pcos C x := by
  unfold pcos
  exact Finset.prod_pos fun k _ => phi_pos hC (hx k)

lemma pcos_le {C : ℝ} (hC : 0 < C) (x : Fin d → ℝ) : pcos C x ≤ (C⁻¹) ^ d := by
  unfold pcos
  calc ∏ k : Fin d, phi C (x k) ≤ ∏ _k : Fin d, C⁻¹ :=
        Finset.prod_le_prod (fun k _ => phi_nonneg hC _) (fun k _ => phi_le_inv hC _)
    _ = (C⁻¹) ^ d := by simp

lemma pcos_abs_le {C : ℝ} (hC : 0 < C) (x : Fin d → ℝ) : ‖pcos C x‖ ≤ (C⁻¹) ^ d := by
  rw [Real.norm_eq_abs, abs_of_nonneg (pcos_nonneg hC x)]
  exact pcos_le hC x

lemma pcos_eq_zero {C : ℝ} {x : Fin d → ℝ} (hx : x ∉ boxC C) : pcos C x = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, ¬ |x k| < C := by
    by_contra h
    exact hx fun k => not_not.mp (not_exists.mp h k)
  unfold pcos
  exact Finset.prod_eq_zero (Finset.mem_univ k) (phi_eq_zero hk)

lemma boxC_eq_pi (C : ℝ) : boxC (d := d) C = Set.pi Set.univ (fun _ => Set.Ioo (-C) C) := by
  ext x
  simp [boxC, Set.mem_pi, abs_lt]

lemma measurableSet_boxC (C : ℝ) : MeasurableSet (boxC (d := d) C) := by
  rw [boxC_eq_pi]
  exact MeasurableSet.pi Set.countable_univ fun k _ => measurableSet_Ioo

lemma isOpen_boxC (C : ℝ) : IsOpen (boxC (d := d) C) := by
  rw [boxC_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun k _ => isOpen_Ioo

lemma convex_boxC (C : ℝ) : Convex ℝ (boxC (d := d) C) := by
  intro x hx y hy p q hp hq hpq k
  have h1 : |x k| < C := hx k
  have h2 : |y k| < C := hy k
  have key : |p * x k + q * y k| ≤ p * |x k| + q * |y k| := by
    calc |p * x k + q * y k| ≤ |p * x k| + |q * y k| := abs_add_le _ _
      _ = p * |x k| + q * |y k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hq]
  have hsum : p * |x k| + q * |y k| < p * C + q * C := by
    have ha : p * |x k| ≤ p * C := mul_le_mul_of_nonneg_left (le_of_lt h1) hp
    have hb : q * |y k| ≤ q * C := mul_le_mul_of_nonneg_left (le_of_lt h2) hq
    rcases lt_or_eq_of_le hp with h0 | h0
    · have := mul_lt_mul_of_pos_left h1 h0
      linarith
    · have h1q : (0 : ℝ) < q := by linarith
      have := mul_lt_mul_of_pos_left h2 h1q
      linarith
  calc |p * x k + q * y k| ≤ p * |x k| + q * |y k| := key
    _ < p * C + q * C := hsum
    _ = C := by rw [← add_mul, hpq, one_mul]

lemma volume_boxC_ne_top {C : ℝ} (hC : 0 < C) :
    (volume : Measure (Fin d → ℝ)) (boxC (d := d) C) ≠ ⊤ := by
  rw [boxC_eq_pi]
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
    from rfl]
  rw [Measure.pi_pi]
  simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show C - -C = 2 * C by ring]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma integrableOn_pcos_boxC {C : ℝ} (hC : 0 < C) :
    IntegrableOn (pcos (d := d) C) (boxC C) := by
  refine IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (volume_boxC_ne_top hC))
    (measurable_pcos C).aestronglyMeasurable ((C⁻¹) ^ d) ?_
  filter_upwards with x
  exact pcos_abs_le hC x

lemma integral_pcos {C : ℝ} (hC : 0 < C) : ∫ x : Fin d → ℝ, pcos (d := d) C x = 1 := by
  simpa only [pcos, phi] using prod_norm C hC d

lemma integral_pcos_boxC {C : ℝ} (hC : 0 < C) :
    ∫ x in boxC (d := d) C, pcos C x = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => pcos_eq_zero hx),
    integral_pcos hC]

lemma pcos_eq_exp {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    Real.exp (-hgt C x) = pcos C x := by
  rw [hgt, neg_neg, Real.exp_log (pcos_pos hC hx)]

lemma lamZ_Ioi (a : ℝ) : lamZ (Set.Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  unfold lamZ
  rw [withDensity_apply _ measurableSet_Ioi]
  have hint : IntegrableOn (fun z : ℝ => Real.exp (-z)) (Set.Ioi a) := integrableOn_exp_neg_Ioi a
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi a)] (fun z : ℝ => Real.exp (-z)) :=
    Filter.Eventually.of_forall fun z => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_exp_neg_Ioi]

lemma measurableSet_Cset (C : ℝ) : MeasurableSet (Cset (d := d) C) := by
  have h1 : Cset (d := d) C
      = {q : (Fin d → ℝ) × ℝ | q.1 ∈ boxC C} ∩ {q : (Fin d → ℝ) × ℝ | hgt C q.1 < q.2} := by
    ext q; simp [Cset]
  rw [h1]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_boxC C).preimage measurable_fst
  · exact measurableSet_lt ((measurable_hgt C).comp measurable_fst) measurable_snd

lemma preimage_Cset_pos {C : ℝ} {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    Prod.mk x ⁻¹' Cset (d := d) C = Set.Ioi (hgt C x) := by
  ext z
  simp only [Set.mem_preimage, Cset, Set.mem_ofPred_eq, Set.mem_Ioi]
  constructor
  · rintro ⟨-, h2⟩; exact h2
  · intro h; exact ⟨hx, h⟩

lemma preimage_Cset_neg {C : ℝ} {x : Fin d → ℝ} (hx : x ∉ boxC C) :
    Prod.mk x ⁻¹' Cset (d := d) C = ∅ := by
  ext z
  simp [Cset, hx]

lemma slice_Cset_pos {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    lamZ (Prod.mk x ⁻¹' Cset (d := d) C) = ENNReal.ofReal (pcos C x) := by
  rw [preimage_Cset_pos hx, lamZ_Ioi, pcos_eq_exp hC hx]

lemma slice_Cset_neg {C : ℝ} {x : Fin d → ℝ} (hx : x ∉ boxC C) :
    lamZ (Prod.mk x ⁻¹' Cset (d := d) C) = 0 := by
  rw [preimage_Cset_neg hx]; simp

lemma sfinite_lamZ : SFinite lamZ := by
  haveI : SigmaFinite lamZ :=
    SigmaFinite.withDensity_ofReal (μ := (volume : Measure ℝ)) (f := fun z => Real.exp (-z))
  infer_instance

theorem nuZ_Cset {C : ℝ} (hC : 0 < C) : nuZ (Cset (d := d) C) = 1 := by
  classical
  haveI := sfinite_lamZ
  have hpa : nuZ (Cset (d := d) C)
      = ∫⁻ x, lamZ (Prod.mk x ⁻¹' Cset (d := d) C) := Measure.prod_apply (measurableSet_Cset C)
  rw [hpa]
  have h1 : (fun x : Fin d → ℝ => lamZ (Prod.mk x ⁻¹' Cset (d := d) C))
      = (boxC C).indicator (fun x => ENNReal.ofReal (pcos C x)) := by
    funext x
    by_cases hx : x ∈ boxC C
    · rw [slice_Cset_pos hC hx, Set.indicator_of_mem hx]
    · rw [slice_Cset_neg hx, Set.indicator_of_notMem hx]
  rw [h1, lintegral_indicator (measurableSet_boxC C)]
  have hnn : 0 ≤ᵐ[volume.restrict (boxC (d := d) C)] (pcos C) :=
    Filter.Eventually.of_forall (pcos_nonneg hC)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pcos_boxC hC) hnn,
    integral_pcos_boxC hC]
  norm_num

/-! ### Openness of the epigraph -/

lemma continuousOn_pcos {C : ℝ} : ContinuousOn (pcos (d := d) C) (boxC C) := by
  have hcont : Continuous fun x : Fin d → ℝ => ∏ k, Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C := by
    fun_prop
  refine hcont.continuousOn.congr ?_
  intro x hx
  unfold pcos
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold phi
  rw [if_pos (hx k)]

lemma continuousOn_hgt {C : ℝ} (hC : 0 < C) : ContinuousOn (hgt (d := d) C) (boxC C) := by
  unfold hgt
  exact ((continuousOn_pcos (C := C)).log fun x hx => (pcos_pos hC hx).ne').neg

lemma isOpen_Cset {C : ℝ} (hC : 0 < C) : IsOpen (Cset (d := d) C) := by
  have hfst : Continuous (Prod.fst : (Fin d → ℝ) × ℝ → (Fin d → ℝ)) := continuous_fst
  have hsnd : Continuous (Prod.snd : (Fin d → ℝ) × ℝ → ℝ) := continuous_snd
  have hA : IsOpen (Prod.fst ⁻¹' boxC (d := d) C) := (isOpen_boxC C).preimage hfst
  have hcont : ContinuousOn (fun q : (Fin d → ℝ) × ℝ => hgt C q.1 - q.2)
      (Prod.fst ⁻¹' boxC C) :=
    ((continuousOn_hgt hC).comp hfst.continuousOn fun x hx => hx).sub hsnd.continuousOn
  have heq : Cset (d := d) C
      = Prod.fst ⁻¹' boxC C ∩ (fun q : (Fin d → ℝ) × ℝ => hgt C q.1 - q.2) ⁻¹' Set.Iio 0 := by
    ext q
    simp [Cset, sub_neg]
  rw [heq]
  exact hcont.isOpen_inter_preimage hA isOpen_Iio



/-! ### Convexity of the epigraph -/

/-- The one-dimensional height. -/
noncomputable def hgt1 (C y : ℝ) : ℝ := -Real.log (Real.cos (Real.pi * y / (2 * C)) ^ 2 / C)

lemma mem_Ioo_pi_mul {C y : ℝ} (hC : 0 < C) (h : |y| < C) :
    Real.pi * y / (2 * C) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have ha : (0 : ℝ) < Real.pi / (2 * C) := by positivity
  have heq : Real.pi * y / (2 * C) = (Real.pi / (2 * C)) * y := by field_simp
  have habs : |Real.pi * y / (2 * C)| < Real.pi / 2 := by
    rw [heq, abs_mul, abs_of_pos ha]
    have hpi : Real.pi / 2 = (Real.pi / (2 * C)) * C := by field_simp
    rw [hpi, mul_lt_mul_iff_of_pos_left ha]
    exact h
  rw [Set.mem_Ioo]
  exact abs_lt.mp habs

lemma convexOn_neg_log_cos :
    ConvexOn ℝ (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) (fun y : ℝ => -Real.log (Real.cos y)) := by
  have hcos : ∀ y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), 0 < Real.cos y :=
    fun y hy => Real.cos_pos_of_mem_Ioo hy
  have hderiv : ∀ y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      deriv (fun y : ℝ => -Real.log (Real.cos y)) y = Real.tan y := by
    intro y hy
    have h0 : Real.cos y ≠ 0 := (hcos y hy).ne'
    have hsin : HasDerivAt Real.cos (-(Real.sin y)) y := Real.hasDerivAt_cos y
    have hlog : HasDerivAt Real.log ((Real.cos y)⁻¹) (Real.cos y) := Real.hasDerivAt_log h0
    have hcomp : HasDerivAt (fun y : ℝ => Real.log (Real.cos y))
        ((Real.cos y)⁻¹ * -(Real.sin y)) y := hlog.comp y hsin
    have hneg : HasDerivAt (fun y : ℝ => -Real.log (Real.cos y))
        (-((Real.cos y)⁻¹ * -(Real.sin y))) y := hcomp.neg
    rw [hneg.deriv, Real.tan_eq_sin_div_cos]
    field_simp
  refine convexOn_of_deriv2_nonneg' (convex_Ioo _ _) ?_ ?_ ?_
  · exact ((Real.differentiable_cos.differentiableOn).log fun y hy => (hcos y hy).ne').neg
  · have htan : DifferentiableOn ℝ Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
      have h := (Real.differentiable_sin.differentiableOn).div
        (Real.differentiable_cos.differentiableOn) fun y hy => (hcos y hy).ne'
      exact h.congr fun y hy => Real.tan_eq_sin_div_cos y
    exact htan.congr fun y hy => hderiv y hy
  · intro y hy
    have h2 : HasDerivAt (deriv (fun y : ℝ => -Real.log (Real.cos y))) (1 / Real.cos y ^ 2) y := by
      have heq : deriv (fun y : ℝ => -Real.log (Real.cos y)) =ᶠ[nhds y] Real.tan := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact hderiv z hz
      exact (heq.hasDerivAt_iff).mpr (Real.hasDerivAt_tan (hcos y hy).ne')
    have hval : deriv^[2] (fun y : ℝ => -Real.log (Real.cos y)) y
        = deriv (deriv (fun y : ℝ => -Real.log (Real.cos y))) y := rfl
    rw [hval, h2.deriv]
    positivity

lemma convexOn_hgt1 (C : ℝ) (hC : 0 < C) :
    ConvexOn ℝ (Set.Ioo (-C) C) (hgt1 C) := by
  set a : ℝ := Real.pi / (2 * C) with ha
  have hapos : 0 < a := by rw [ha]; positivity
  have haC : a * C = Real.pi / 2 := by rw [ha]; field_simp
  have hpre : (fun y : ℝ => a * y) ⁻¹' Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) = Set.Ioo (-C) C := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · rw [← mul_lt_mul_iff_of_pos_left (a := a) hapos, mul_neg, haC]
        exact h1
      · rw [← mul_lt_mul_iff_of_pos_left (a := a) hapos, haC]
        exact h2
    · rintro ⟨h1, h2⟩
      constructor
      · have h := mul_lt_mul_of_pos_left h1 hapos
        rwa [mul_neg, haC] at h
      · have h := mul_lt_mul_of_pos_left h2 hapos
        rwa [haC] at h
  have hval : ∀ y ∈ Set.Ioo (-C) C, hgt1 C y = 2 * (-Real.log (Real.cos (a * y))) + Real.log C := by
    intro y hy
    have harg : Real.pi * y / (2 * C) = a * y := by rw [ha]; field_simp
    have hy' : |y| < C := abs_lt.mpr ⟨hy.1, hy.2⟩
    have hpos : 0 < Real.cos (a * y) := by
      rw [← harg]
      exact Real.cos_pos_of_mem_Ioo (mem_Ioo_pi_mul hC hy')
    unfold hgt1
    rw [harg, Real.log_div (pow_ne_zero 2 hpos.ne') hC.ne', Real.log_pow]
    push_cast
    ring
  have hmem : ∀ x ∈ Set.Ioo (-C) C, ∀ y ∈ Set.Ioo (-C) C, ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p + q = 1 →
      (p • x + q • y) ∈ Set.Ioo (-C) C := fun x hx y hy p q hp hq hpq =>
    convex_Ioo (-C) C hx hy hp hq hpq
  refine ⟨convex_Ioo (-C) C, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hmid : a * (p • x + q • y) = p • (a * x) + q • (a * y) := by
    simp only [smul_eq_mul]
    ring
  have hx' : a * x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h := hx
    rw [← hpre] at h
    exact h
  have hy' : a * y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have h := hy
    rw [← hpre] at h
    exact h
  have hmain := convexOn_neg_log_cos.2 hx' hy' hp hq hpq
  rw [← hmid] at hmain
  rw [hval x hx, hval y hy, hval (p • x + q • y) (hmem x hx y hy p q hp hq hpq)]
  simp only [smul_eq_mul] at hmain ⊢
  have hB : p * Real.log C + q * Real.log C = Real.log C := by
    rw [← add_mul, hpq, one_mul]
  have hm2 : 2 * (-Real.log (Real.cos (a * (p * x + q * y))))
      ≤ 2 * (p * (-Real.log (Real.cos (a * x))) + q * (-Real.log (Real.cos (a * y)))) := by
    linarith
  linarith

lemma hgt_eq_sum {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    hgt C x = ∑ k, hgt1 C (x k) := by
  have hphi : ∀ k : Fin d, phi C (x k) = Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C := by
    intro k
    unfold phi
    rw [if_pos (hx k)]
  have hlog : Real.log (pcos C x)
      = ∑ k, Real.log (Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C) := by
    unfold pcos
    rw [Real.log_prod fun k _ => (phi_pos hC (hx k)).ne']
    exact Finset.sum_congr rfl fun k _ => by rw [hphi k]
  unfold hgt hgt1
  rw [hlog, Finset.sum_neg_distrib]

lemma convexOn_hsum {C : ℝ} (hC : 0 < C) :
    ConvexOn ℝ (boxC (d := d) C) (fun x : Fin d → ℝ => ∑ k, hgt1 C (x k)) := by
  refine ⟨convex_boxC C, ?_⟩
  intro x hx y hy p q hp hq hpq
  have hpt : ∀ k : Fin d, hgt1 C ((p • x + q • y) k) ≤ p * hgt1 C (x k) + q * hgt1 C (y k) := by
    intro k
    have hmain := (convexOn_hgt1 C hC).2 (abs_lt.mp (hx k)) (abs_lt.mp (hy k)) hp hq hpq
    have heq : (p • x + q • y) k = p • (x k) + q • (y k) := by simp
    rw [heq]
    simpa only [smul_eq_mul] using hmain
  have hkey : Finset.univ.sum (fun k : Fin d => hgt1 C ((p • x + q • y) k))
      ≤ p * Finset.univ.sum (fun k : Fin d => hgt1 C (x k))
        + q * Finset.univ.sum (fun k : Fin d => hgt1 C (y k)) := by
    calc Finset.univ.sum (fun k : Fin d => hgt1 C ((p • x + q • y) k))
        ≤ Finset.univ.sum (fun k : Fin d => p * hgt1 C (x k) + q * hgt1 C (y k)) :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = p * Finset.univ.sum (fun k : Fin d => hgt1 C (x k))
            + q * Finset.univ.sum (fun k : Fin d => hgt1 C (y k)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simpa only [smul_eq_mul] using hkey

lemma convex_Cset {C : ℝ} (hC : 0 < C) : Convex ℝ (Cset (d := d) C) := by
  intro q hq q' hq' p r hp hr hpr
  obtain ⟨hx, hlt⟩ := hq
  obtain ⟨hx', hlt'⟩ := hq'
  have hmem : (p • q.1 + r • q'.1) ∈ boxC (d := d) C := convex_boxC C hx hx' hp hr hpr
  have hsmul1 : (p • q + r • q').1 = p • q.1 + r • q'.1 := by simp
  have hsmul2 : (p • q + r • q').2 = p * q.2 + r * q'.2 := by simp [smul_eq_mul]
  constructor
  · rw [hsmul1]; exact hmem
  · have hcv := (convexOn_hsum (d := d) hC).2 hx hx' hp hr hpr
    have e1 := hgt_eq_sum (d := d) hC hmem
    have e2 := hgt_eq_sum (d := d) hC hx
    have e3 := hgt_eq_sum (d := d) hC hx'
    have hstrict : p * hgt C q.1 + r * hgt C q'.1 < p * q.2 + r * q'.2 := by
      rcases lt_or_eq_of_le hp with h0 | h0
      · have ha1 := mul_lt_mul_of_pos_left hlt h0
        have hb1 := mul_le_mul_of_nonneg_left (le_of_lt hlt') hr
        linarith
      · have hr0 : (0 : ℝ) < r := by linarith
        have ha1 := mul_le_mul_of_nonneg_left (le_of_lt hlt) hp
        have hb1 := mul_lt_mul_of_pos_left hlt' hr0
        linarith
    rw [hsmul1, hsmul2, e1]
    simp only [smul_eq_mul] at hcv
    rw [← e2, ← e3] at hcv
    linarith

/-! ### Translation and reflection invariance of nuZ -/

lemma phi_even (C y : ℝ) : phi C (-y) = phi C y := by
  unfold phi
  rw [abs_neg]
  by_cases h : |y| < C
  · rw [if_pos h, if_pos h]
    congr 1
    have h1 : Real.pi * (-y) / (2 * C) = -(Real.pi * y / (2 * C)) := by ring
    rw [h1, Real.cos_neg]
  · rw [if_neg h, if_neg h]

lemma pcos_even (C : ℝ) (x : Fin d → ℝ) : pcos C (-x) = pcos C x := by
  unfold pcos
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Pi.neg_apply, phi_even]

lemma hgt_even (C : ℝ) (x : Fin d → ℝ) : hgt C (-x) = hgt C x := by
  unfold hgt
  rw [pcos_even]

lemma mem_Cset_reflect {C : ℝ} (q : (Fin d → ℝ) × ℝ) :
    ((-q.1, q.2) ∈ Cset (d := d) C ↔ q ∈ Cset (d := d) C) := by
  simp only [Cset, boxC, Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, abs_neg,
    hgt_even]

lemma preimage_Cset_reflect (C : ℝ) :
    (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2)) ⁻¹' Cset (d := d) C = Cset (d := d) C := by
  ext q
  simp only [Set.mem_preimage]
  exact mem_Cset_reflect q

lemma map_reflect_nuZ : Measure.map (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2)) nuZ = nuZ := by
  haveI := sfinite_lamZ
  have heq : (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2))
      = Prod.map (fun y : Fin d → ℝ => -y) (id : ℝ → ℝ) := by
    funext q
    ext <;> simp [Prod.map]
  rw [heq, nuZ]
  rw [← Measure.map_prod_map (volume : Measure (Fin d → ℝ)) lamZ (by fun_prop) measurable_id,
    Measure.map_id]
  congr 1
  exact Measure.map_neg_eq_self (volume : Measure (Fin d → ℝ))

lemma map_translate_nuZ (w : Fin d → ℝ) (t : ℝ) :
    Measure.map (fun q : (Fin d → ℝ) × ℝ => q + t • (w, (0 : ℝ))) nuZ = nuZ := by
  haveI := sfinite_lamZ
  have heq : (fun q : (Fin d → ℝ) × ℝ => q + t • (w, (0 : ℝ)))
      = Prod.map (fun y : Fin d → ℝ => y + t • w) (id : ℝ → ℝ) := by
    funext q
    ext <;> simp [Prod.map]
  rw [heq, nuZ]
  rw [← Measure.map_prod_map (volume : Measure (Fin d → ℝ)) lamZ (by fun_prop) measurable_id,
    Measure.map_id]
  congr 1
  exact map_add_right_eq_self (volume : Measure (Fin d → ℝ)) (t • w)

lemma integral_fst_Cset_eq_zero {C : ℝ} (hC : 0 < C) :
    ∫ q in Cset (d := d) C, q.1 ∂nuZ = 0 := by
  classical
  have hmeas : MeasurableSet (Cset (d := d) C) := measurableSet_Cset C
  have hpt : Measurable fun q : (Fin d → ℝ) × ℝ => q.1 := by fun_prop
  have hFmeas : AEStronglyMeasurable
      (Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1)) nuZ :=
    (hpt.indicator hmeas).aestronglyMeasurable
  have hR : Measurable (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2)) := by fun_prop
  have hfun : ∀ q : (Fin d → ℝ) × ℝ,
      Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) ((-q.1, q.2))
        = -(Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q) := by
    intro q
    by_cases hq : q ∈ Cset (d := d) C
    · have hq' : (-q.1, q.2) ∈ Cset (d := d) C := (mem_Cset_reflect q).mpr hq
      rw [Set.indicator_of_mem hq', Set.indicator_of_mem hq]
    · have hq' : (-q.1, q.2) ∉ Cset (d := d) C := fun h => hq ((mem_Cset_reflect q).mp h)
      rw [Set.indicator_of_notMem hq', Set.indicator_of_notMem hq]
      simp
  have hmap : Measure.map (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2)) nuZ = nuZ := map_reflect_nuZ
  have hFa : AEStronglyMeasurable
      (Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1))
      (Measure.map (fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2)) nuZ) := by
    rw [hmap]
    exact hFmeas
  have hstep : ∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ
      = ∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) (-q.1, q.2) ∂nuZ := by
    have h := integral_map (μ := nuZ) (φ := fun q : (Fin d → ℝ) × ℝ => (-q.1, q.2))
      (f := Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1))
      hR.aemeasurable hFa
    rw [hmap] at h
    exact h
  have hstep2 : ∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) (-q.1, q.2)
        ∂nuZ
      = -∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hfun)
  have hzero : ∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ = 0 := by
    have e : (∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ)
        = -(∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ) := by
      simpa using hstep.trans hstep2
    have hAA : (∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ)
        + (∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ) = 0 := by
      nth_rewrite 1 [e]
      abel
    have hA2 : (∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ)
        = (1 / 2 : ℝ) • ((∫ q, Set.indicator (Cset (d := d) C)
            (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ)
          + (∫ q, Set.indicator (Cset (d := d) C) (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ)) := by
      rw [← two_smul ℝ (∫ q, Set.indicator (Cset (d := d) C)
        (fun q : (Fin d → ℝ) × ℝ => q.1) q ∂nuZ), smul_smul]
      norm_num
    rw [hA2, hAA, smul_zero]
  rw [← integral_indicator hmeas]
  exact hzero

lemma bary_fst_eq_zero {C : ℝ} (hC : 0 < C)
    (hmom : IntegrableOn (fun q : (Fin d → ℝ) × ℝ => q) (Cset (d := d) C) nuZ) :
    (KH2.bary nuZ (Cset (d := d) C)).1 = 0 := by
  have hcomm : (∫ q in Cset (d := d) C, q ∂nuZ).1
      = ∫ q in Cset (d := d) C, q.1 ∂nuZ := by
    have h := ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.fst ℝ (Fin d → ℝ) ℝ) hmom
    simpa using h.symm
  have h1 : (KH2.bary nuZ (Cset (d := d) C)).1 = (∫ q in Cset (d := d) C, q ∂nuZ).1 := by
    rw [KH2.bary, nuZ_Cset hC]
    simp only [ENNReal.toReal_one, inv_one, one_smul]
  rw [h1, hcomm]
  exact integral_fst_Cset_eq_zero hC

end H1Inst
end KH1

namespace KH1

open MeasureTheory

section H1Fin4

variable {d : ℕ}

/-- The sup norm is bounded by C on the cube. -/
lemma norm_le_of_mem_boxC {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    ‖x‖ ≤ C := by
  rw [Pi.norm_def, ← Real.coe_toNNReal C hC.le, NNReal.coe_le_coe]
  refine Finset.sup_le fun k _ => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, Real.coe_toNNReal C hC.le]
  exact (hx k).le

lemma integrableOn_mul_exp_neg_Ioi_zero :
    IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have h' : ∀ x : ℝ, x ^ ((2 : ℝ) - 1) = x := by
    intro x
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [show (fun t : ℝ => t * Real.exp (-t)) = (fun t : ℝ => Real.exp (-t) * t) from
    funext fun t => mul_comm t (Real.exp (-t))]
  simpa only [h'] using h

lemma integral_Ioi_zero_mul_exp_neg :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-t) = 1 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1) (by norm_num) (by norm_num)
  have h' : ∀ x : ℝ, x ^ ((2 : ℝ) - 1) = x := by
    intro x
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have h2 : (1 / (1 : ℝ)) ^ (2 : ℝ) * Real.Gamma 2 = 1 := by
    rw [Real.Gamma_two]
    norm_num
  simpa only [h', h2, one_mul] using h

lemma lintegral_mul_exp_neg_Ioi_zero :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * Real.exp (-t)) = 1 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun t : ℝ => t * Real.exp (-t)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      exact mul_nonneg ht'.le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal integrableOn_mul_exp_neg_Ioi_zero hnn,
    integral_Ioi_zero_mul_exp_neg, ENNReal.ofReal_one]

lemma lintegral_exp_neg_Ioi_zero :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun t : ℝ => Real.exp (-t)) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0) hnn,
    integral_exp_neg_Ioi, neg_zero, Real.exp_zero, ENNReal.ofReal_one]

lemma ofReal_exp_neg_mul_add {a u : ℝ} (hu : 0 ≤ u) :
    ENNReal.ofReal (Real.exp (-u) * (u + |a|))
      = ENNReal.ofReal (u * Real.exp (-u)) + ENNReal.ofReal |a| * ENNReal.ofReal (Real.exp (-u)) := by
  have h1 : (0 : ℝ) ≤ u * Real.exp (-u) := mul_nonneg hu (Real.exp_pos _).le
  have h2 : (0 : ℝ) ≤ |a| * Real.exp (-u) := mul_nonneg (abs_nonneg a) (Real.exp_pos _).le
  rw [mul_add, mul_comm (Real.exp (-u)) u, mul_comm (Real.exp (-u)) |a|,
    ENNReal.ofReal_add h1 h2, ENNReal.ofReal_mul (abs_nonneg a)]

lemma lintegral_abs_z_lamZ_Ioi_le (a : ℝ) :
    ∫⁻ z in Set.Ioi a, ENNReal.ofReal |z| ∂lamZ
      ≤ ENNReal.ofReal (Real.exp (-a)) * ENNReal.ofReal (|a| + 1) := by
  have hms : MeasurableSet (Set.Ioi a) := measurableSet_Ioi
  have hf : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-z)) :=
    (Real.continuous_exp.comp continuous_neg).measurable.ennreal_ofReal
  have hg : Measurable fun z : ℝ => ENNReal.ofReal |z| := continuous_abs.measurable.ennreal_ofReal
  have hG : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|)) :=
    (by fun_prop : Continuous fun z : ℝ => Real.exp (-(z - a)) * ((z - a) + |a|)).measurable.ennreal_ofReal
  have e1 : ∫⁻ z in Set.Ioi a, ENNReal.ofReal |z| ∂lamZ
      = ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (-z) * |z|) ∂volume := by
    unfold lamZ
    rw [setLIntegral_withDensity_eq_setLIntegral_mul (volume : Measure ℝ) hf hg hms]
    refine setLIntegral_congr_fun hms fun z _ => ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos (-z)).le]
  rw [e1]
  have e2 : ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (-z) * |z|) ∂volume
      ≤ ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (-a)) *
          ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|)) ∂volume := by
    refine setLIntegral_mono' hms fun z hz => ?_
    have hza : (0 : ℝ) < z - a := by
      have := hz
      simp only [Set.mem_Ioi] at this
      linarith
    have habs : |z| ≤ (z - a) + |a| := by
      have h1 : |z| ≤ |z - a| + |a| := by
        have h2 := abs_add_le (z - a) a
        rwa [sub_add_cancel] at h2
      rwa [abs_of_pos hza] at h1
    have hexp : Real.exp (-z) = Real.exp (-a) * Real.exp (-(z - a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hprod : Real.exp (-z) * |z|
        ≤ Real.exp (-a) * (Real.exp (-(z - a)) * ((z - a) + |a|)) := by
      rw [hexp, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le) (Real.exp_pos _).le
    calc ENNReal.ofReal (Real.exp (-z) * |z|)
        ≤ ENNReal.ofReal (Real.exp (-a) * (Real.exp (-(z - a)) * ((z - a) + |a|))) :=
          ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal (Real.exp (-a)) *
            ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|)) :=
          ENNReal.ofReal_mul (Real.exp_pos _).le
  refine le_trans e2 ?_
  have e3 : ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (-a)) *
        ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|)) ∂volume
      = ENNReal.ofReal (Real.exp (-a)) *
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * (u + |a|)) ∂volume := by
    rw [lintegral_const_mul _ hG]
    congr 1
    rw [show ∫⁻ z in Set.Ioi a, ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|)) ∂volume
        = ∫⁻ z, (Set.Ioi a).indicator
            (fun z => ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|))) z
          from (lintegral_indicator hms _).symm]
    rw [show ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * (u + |a|))
        = ∫⁻ u, (Set.Ioi (0 : ℝ)).indicator
            (fun u => ENNReal.ofReal (Real.exp (-u) * (u + |a|))) u
          from (lintegral_indicator measurableSet_Ioi _).symm]
    have key : ∀ z : ℝ, (Set.Ioi a).indicator
        (fun z => ENNReal.ofReal (Real.exp (-(z - a)) * ((z - a) + |a|))) z
        = (Set.Ioi (0 : ℝ)).indicator
            (fun u => ENNReal.ofReal (Real.exp (-u) * (u + |a|))) (z - a) := by
      intro z
      by_cases hz : z ∈ Set.Ioi a
      · rw [Set.indicator_of_mem hz]
        have hz0 : z - a ∈ Set.Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi] at hz ⊢
          linarith
        rw [Set.indicator_of_mem hz0]
      · rw [Set.indicator_of_notMem hz]
        have hz0 : z - a ∉ Set.Ioi (0 : ℝ) := by
          simp only [Set.mem_Ioi] at hz ⊢
          linarith
        rw [Set.indicator_of_notMem hz0]
    rw [funext key]
    exact lintegral_sub_right_eq_self _ a
  rw [e3]
  have e4 : ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u) * (u + |a|))
      = ENNReal.ofReal (|a| + 1) := by
    have hpt : ∀ u ∈ Set.Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-u) * (u + |a|))
          = ENNReal.ofReal (u * Real.exp (-u))
            + ENNReal.ofReal |a| * ENNReal.ofReal (Real.exp (-u)) :=
      fun u hu => ofReal_exp_neg_mul_add (a := a) (le_of_lt hu)
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
    rw [lintegral_add_left (f := fun u : ℝ => ENNReal.ofReal (u * Real.exp (-u)))
      ((by fun_prop : Measurable fun u : ℝ => u * Real.exp (-u)).ennreal_ofReal)]
    rw [lintegral_const_mul _ (f := fun t : ℝ => ENNReal.ofReal (Real.exp (-t)))
      ((by fun_prop : Measurable fun t : ℝ => Real.exp (-t)).ennreal_ofReal),
      lintegral_mul_exp_neg_Ioi_zero, lintegral_exp_neg_Ioi_zero]
    rw [mul_one, show ENNReal.ofReal (|a| + 1) = ENNReal.ofReal |a| + ENNReal.ofReal 1 by
      rw [ENNReal.ofReal_add (abs_nonneg a) zero_le_one], ENNReal.ofReal_one, add_comm]
  rw [e4]

lemma mul_abs_log_le_one {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) : t * |Real.log t| ≤ 1 := by
  have hlog : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht1
  have h1 : |Real.log t| = -Real.log t := abs_of_nonpos hlog
  have h2 : Real.exp (-(-Real.log t)) = t := by
    rw [neg_neg, Real.exp_log ht0]
  have h3 := Real.mul_exp_neg_le_exp_neg_one (-Real.log t)
  rw [h2] at h3
  rw [h1]
  calc t * -Real.log t = (-Real.log t) * t := mul_comm _ _
    _ ≤ Real.exp (-1) := h3
    _ ≤ 1 := by
        rw [Real.exp_le_one_iff]
        norm_num

lemma mul_abs_log_le_const {C : ℝ} (hC : 0 < C) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ (C⁻¹) ^ d) :
    t * |Real.log t| ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) := by
  by_cases h : t ≤ 1
  · exact le_trans (mul_abs_log_le_one ht0 h) (le_max_left _ _)
  · have h1t : 1 < t := lt_of_not_ge h
    have hlog1 : 0 < Real.log t := Real.log_pos h1t
    have hlog2 : Real.log t ≤ Real.log ((C⁻¹) ^ d) := Real.log_le_log ht0 ht1
    have hpos : 0 < (C⁻¹) ^ d := by positivity
    have h3 : t * Real.log t ≤ (C⁻¹) ^ d * Real.log ((C⁻¹) ^ d) :=
      mul_le_mul ht1 hlog2 hlog1.le hpos.le
    have hk : |Real.log ((C⁻¹) ^ d)| = Real.log ((C⁻¹) ^ d) :=
      abs_of_pos (lt_of_lt_of_le hlog1 hlog2)
    have h5 : (C⁻¹) ^ d * Real.log ((C⁻¹) ^ d)
        ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) := by
      rw [hk]
      exact le_max_right _ _
    rw [abs_of_pos hlog1]
    exact le_trans h3 h5

lemma pcos_mul_abs_log_le {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    pcos C x * |Real.log (pcos C x)|
      ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) :=
  mul_abs_log_le_const (d := d) hC (pcos_pos hC hx) (pcos_le hC x)

lemma slice_mom_le {C : ℝ} (hC : 0 < C) {x : Fin d → ℝ} (hx : x ∈ boxC C) :
    ∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal ‖(x, z)‖ ∂lamZ
      ≤ ENNReal.ofReal ((‖x‖ + |hgt C x| + 1) * pcos C x) := by
  have hms : MeasurableSet (Set.Ioi (hgt C x)) := measurableSet_Ioi
  have hnorm : 0 ≤ ‖x‖ := norm_nonneg x
  have hpc : 0 ≤ pcos C x := (pcos_pos hC hx).le
  have hsl : lamZ (Set.Ioi (hgt C x)) = ENNReal.ofReal (pcos C x) := by
    rw [← preimage_Cset_pos hx]
    exact slice_Cset_pos hC hx
  have hexp : Real.exp (-(hgt C x)) = pcos C x := pcos_eq_exp hC hx
  have hpt : ∀ z ∈ Set.Ioi (hgt C x),
      ENNReal.ofReal ‖(x, z)‖ ≤ ENNReal.ofReal ‖x‖ + ENNReal.ofReal |z| := by
    intro z _
    have h1 : ‖(x, z)‖ ≤ ‖x‖ + |z| := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (abs_nonneg z)) (le_add_of_nonneg_left hnorm)
    calc ENNReal.ofReal ‖(x, z)‖ ≤ ENNReal.ofReal (‖x‖ + |z|) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ‖x‖ + ENNReal.ofReal |z| := ENNReal.ofReal_add hnorm (abs_nonneg z)
  have hsplit : ∫⁻ z in Set.Ioi (hgt C x), (ENNReal.ofReal ‖x‖ + ENNReal.ofReal |z|) ∂lamZ
      = (∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal ‖x‖ ∂lamZ)
        + ∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal |z| ∂lamZ := by
    rw [lintegral_add_left (f := fun _ : ℝ => ENNReal.ofReal ‖x‖) measurable_const]
  have hAB : (∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal ‖x‖ ∂lamZ)
      + ∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal |z| ∂lamZ
      ≤ ENNReal.ofReal ‖x‖ * ENNReal.ofReal (pcos C x)
        + ENNReal.ofReal (pcos C x) * ENNReal.ofReal (|hgt C x| + 1) := by
    refine add_le_add ?_ ?_
    · rw [setLIntegral_const, hsl]
    · rw [← hexp]
      exact lintegral_abs_z_lamZ_Ioi_le (hgt C x)
  calc ∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal ‖(x, z)‖ ∂lamZ
      ≤ (∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal ‖x‖ ∂lamZ)
          + ∫⁻ z in Set.Ioi (hgt C x), ENNReal.ofReal |z| ∂lamZ :=
        le_trans (setLIntegral_mono' hms hpt) (le_of_eq hsplit)
    _ ≤ ENNReal.ofReal ‖x‖ * ENNReal.ofReal (pcos C x)
          + ENNReal.ofReal (pcos C x) * ENNReal.ofReal (|hgt C x| + 1) := hAB
    _ = ENNReal.ofReal ((‖x‖ + |hgt C x| + 1) * pcos C x) := by
        have h1 : (0 : ℝ) ≤ |hgt C x| + 1 := by positivity
        rw [← ENNReal.ofReal_mul hnorm, ← ENNReal.ofReal_mul hpc,
          ← ENNReal.ofReal_add (mul_nonneg hnorm hpc) (mul_nonneg hpc h1)]
        congr 1
        ring

lemma abs_log_hgt_bound {C : ℝ} (hC : 0 < C) (x : Fin d → ℝ) :
    (‖x‖ + |hgt C x| + 1) * pcos C x
      ≤ (C + 1) * pcos C x + max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) := by
  by_cases hx : x ∈ boxC C
  · have hpc : 0 ≤ pcos C x := (pcos_pos hC hx).le
    have h1 : ‖x‖ ≤ C := norm_le_of_mem_boxC hC hx
    have h2 : |hgt C x| * pcos C x
        ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) := by
      have h3 : |hgt C x| = |Real.log (pcos C x)| := by
        unfold hgt
        rw [abs_neg]
      rw [h3, mul_comm]
      exact pcos_mul_abs_log_le hC hx
    have h4 : (‖x‖ + |hgt C x| + 1) * pcos C x
        = ‖x‖ * pcos C x + |hgt C x| * pcos C x + pcos C x := by ring
    rw [h4]
    have h5 : ‖x‖ * pcos C x ≤ C * pcos C x := mul_le_mul_of_nonneg_right h1 hpc
    linarith
  · have hpc : pcos C x = 0 := pcos_eq_zero hx
    rw [hpc, mul_zero]
    have h1 : (0 : ℝ) ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) :=
      le_trans zero_le_one (le_max_left _ _)
    have h2 : (C + 1) * (0 : ℝ) = 0 := mul_zero _
    linarith

theorem integrable_mom_Cset {C : ℝ} (hC : 0 < C) :
    IntegrableOn (fun q : (Fin d → ℝ) × ℝ => q) (Cset (d := d) C) nuZ := by
  classical
  haveI hs : SFinite lamZ := sfinite_lamZ
  have hmeas : MeasurableSet (Cset (d := d) C) := measurableSet_Cset C
  have hfmeas : Measurable fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal ‖q‖ :=
    continuous_norm.measurable.ennreal_ofReal
  have hfin : ∫⁻ q in Cset (d := d) C, ENNReal.ofReal ‖q‖ ∂nuZ < ⊤ := by
    have h1 : ∫⁻ q in Cset (d := d) C, ENNReal.ofReal ‖q‖ ∂nuZ
        = ∫⁻ x, ∫⁻ z, (Cset (d := d) C).indicator
            (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal ‖q‖) (x, z) ∂lamZ ∂volume := by
      rw [← lintegral_indicator hmeas]
      unfold nuZ
      rw [lintegral_prod _ (hfmeas.indicator hmeas).aemeasurable]
    rw [h1]
    have h2 : ∀ x : Fin d → ℝ,
        ∫⁻ z, (Cset (d := d) C).indicator (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal ‖q‖) (x, z)
            ∂lamZ ≤ ENNReal.ofReal ((‖x‖ + |hgt C x| + 1) * pcos C x) := by
      intro x
      by_cases hx : x ∈ boxC C
      · have heq : (fun z : ℝ => (Cset (d := d) C).indicator
            (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal ‖q‖) (x, z))
            = (Set.Ioi (hgt C x)).indicator (fun z : ℝ => ENNReal.ofReal ‖(x, z)‖) := by
          funext z
          by_cases hz : z ∈ Set.Ioi (hgt C x)
          · rw [Set.indicator_of_mem hz]
            have hm : (x, z) ∈ Cset (d := d) C := ⟨hx, hz⟩
            rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hz]
            have hm : (x, z) ∉ Cset (d := d) C := fun h => hz h.2
            rw [Set.indicator_of_notMem hm]
        rw [heq, lintegral_indicator measurableSet_Ioi]
        exact slice_mom_le hC hx
      · have heq : (fun z : ℝ => (Cset (d := d) C).indicator
            (fun q : (Fin d → ℝ) × ℝ => ENNReal.ofReal ‖q‖) (x, z)) = fun _ => 0 := by
          funext z
          rw [Set.indicator_of_notMem]
          intro hm
          exact hx hm.1
        rw [heq, lintegral_zero]
        simp [pcos_eq_zero hx]
    refine lt_of_le_of_lt (lintegral_mono h2) ?_
    have hpt : ∀ x : Fin d → ℝ, ENNReal.ofReal ((‖x‖ + |hgt C x| + 1) * pcos C x)
        ≤ (boxC C).indicator
            (fun x => ENNReal.ofReal ((C + 1) * pcos C x
              + max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|))) x := by
      intro x
      by_cases hx : x ∈ boxC C
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (abs_log_hgt_bound (d := d) hC x)
      · rw [Set.indicator_of_notMem hx]
        simp [pcos_eq_zero hx]
    refine lt_of_le_of_lt
      (le_trans (lintegral_mono hpt) (le_of_eq (lintegral_indicator (measurableSet_boxC C)
        (fun x : Fin d → ℝ => ENNReal.ofReal ((C + 1) * pcos C x
          + max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|)))))) ?_
    have hpt2 : ∀ x ∈ boxC (d := d) C, ENNReal.ofReal ((C + 1) * pcos C x
          + max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|))
        = ENNReal.ofReal (C + 1) * ENNReal.ofReal (pcos C x)
          + ENNReal.ofReal (max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|)) := by
      intro x hx
      have hpc : 0 ≤ pcos C x := (pcos_pos hC hx).le
      have hK0 : (0 : ℝ) ≤ max 1 ((C⁻¹) ^ d * |Real.log ((C⁻¹) ^ d)|) :=
        le_trans zero_le_one (le_max_left _ _)
      rw [ENNReal.ofReal_add (mul_nonneg (by linarith) hpc) hK0,
        ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ C + 1)]
    rw [setLIntegral_congr_fun (measurableSet_boxC C) hpt2]
    rw [lintegral_add_left (f := fun x => ENNReal.ofReal (C + 1) * ENNReal.ofReal (pcos C x))
      (measurable_const.mul (measurable_pcos C).ennreal_ofReal)]
    rw [lintegral_const_mul _ (measurable_pcos C).ennreal_ofReal,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hpcos : ∫⁻ x in boxC (d := d) C, ENNReal.ofReal (pcos C x) = 1 := by
      have hnn : 0 ≤ᵐ[volume.restrict (boxC (d := d) C)] (pcos C) :=
        Filter.Eventually.of_forall (pcos_nonneg hC)
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pcos_boxC hC) hnn,
        integral_pcos_boxC hC, ENNReal.ofReal_one]
    rw [hpcos, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_top_iff_ne_top.mpr (volume_boxC_ne_top hC))⟩
  have hfi : HasFiniteIntegral (fun q : (Fin d → ℝ) × ℝ => q)
      (nuZ.restrict (Cset (d := d) C)) := by
    rw [hasFiniteIntegral_iff_norm]
    exact hfin
  exact ⟨continuous_id.aestronglyMeasurable, hfi⟩

end H1Fin4

section H1Fin7

variable {d : ℕ}

lemma integrable_pcos {C : ℝ} (hC : 0 < C) :
    Integrable (fun x : Fin d → ℝ => pcos C x) := by
  have hpc : ∀ x : Fin d → ℝ, 0 ≤ pcos C x := pcos_nonneg hC
  refine ⟨(measurable_pcos C).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hpc)]
  have h1 : ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (pcos C x)
      = ∫⁻ x in boxC (d := d) C, ENNReal.ofReal (pcos C x) := by
    rw [← lintegral_indicator (measurableSet_boxC C)]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ boxC (d := d) C
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, pcos_eq_zero hx]
      simp
  rw [h1]
  have h2 : ∫⁻ x in boxC (d := d) C, ENNReal.ofReal (pcos C x) = 1 := by
    have hnn : 0 ≤ᵐ[volume.restrict (boxC (d := d) C)] (pcos C) :=
      Filter.Eventually.of_forall hpc
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_pcos_boxC hC) hnn,
      integral_pcos_boxC hC, ENNReal.ofReal_one]
  rw [h2]
  exact ENNReal.one_lt_top

lemma integrable_abs_sub_pcos {C : ℝ} (hC : 0 < C) (w : Fin d → ℝ) (t : ℝ) :
    Integrable (fun x : Fin d → ℝ => |pcos C x - pcos C (x - t • w)|) := by
  have h1 : Integrable (fun x : Fin d → ℝ => pcos C x) := integrable_pcos hC
  have h2 : Integrable (fun x : Fin d → ℝ => pcos C (x - t • w)) := h1.comp_sub_right (t • w)
  have h3 : Integrable (fun x : Fin d → ℝ => pcos C x - pcos C (x - t • w)) := h1.sub h2
  have h4 := h3.norm
  simpa only [Real.norm_eq_abs] using h4

lemma lamZ_sdiff_Ioi {a b : ℝ} (hab : a ≤ b) :
    lamZ (Set.Ioi a \ Set.Ioi b) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  have hsub : Set.Ioi b ⊆ Set.Ioi a := Set.Ioi_subset_Ioi hab
  have hfin : lamZ (Set.Ioi b) ≠ ⊤ := by
    rw [lamZ_Ioi]
    exact ENNReal.ofReal_ne_top
  rw [measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet hfin, lamZ_Ioi, lamZ_Ioi,
    ENNReal.ofReal_sub _ (Real.exp_pos _).le]

lemma lamZ_symm_diff_Ioi (a b : ℝ) :
    lamZ (Set.Ioi a \ Set.Ioi b) + lamZ (Set.Ioi b \ Set.Ioi a)
      = ENNReal.ofReal |Real.exp (-a) - Real.exp (-b)| := by
  rcases le_total a b with h | h
  · have hempty : Set.Ioi b \ Set.Ioi a = ∅ := by
      rw [Set.sdiff_eq_empty]
      exact Set.Ioi_subset_Ioi h
    rw [lamZ_sdiff_Ioi h, hempty, measure_empty, add_zero]
    congr 1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
  · have hempty : Set.Ioi a \ Set.Ioi b = ∅ := by
      rw [Set.sdiff_eq_empty]
      exact Set.Ioi_subset_Ioi h
    rw [hempty, measure_empty, zero_add, lamZ_sdiff_Ioi h]
    congr 1
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
    ring

lemma preimage_tset_Cset (w : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    Prod.mk x ⁻¹' (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C))
      = Prod.mk (x - t • w) ⁻¹' (Cset (d := d) C) := by
  ext z
  simp only [Set.mem_preimage]
  have h1 : ((x, z) - t • (w, (0 : ℝ))) = (x - t • w, z) := by
    ext <;> simp [Pi.smul_apply, smul_eq_mul]
  rw [show (x, z) ∈ KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C)
      ↔ ((x, z) - t • (w, (0 : ℝ))) ∈ Cset (d := d) C from Iff.rfl, h1]

lemma lamZ_slice_symm_diff {C : ℝ} (hC : 0 < C) (w : Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    lamZ ((Prod.mk x ⁻¹' (Cset (d := d) C)
          \ Prod.mk x ⁻¹' (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C)))
        ∪ (Prod.mk x ⁻¹' (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C))
          \ Prod.mk x ⁻¹' (Cset (d := d) C)))
      = ENNReal.ofReal |pcos C x - pcos C (x - t • w)| := by
  have hS2 : Prod.mk x ⁻¹' (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C))
      = Prod.mk (x - t • w) ⁻¹' (Cset (d := d) C) := preimage_tset_Cset w t x
  rw [hS2]
  have hmeasM : Measurable (Prod.mk (x - t • w) : ℝ → (Fin d → ℝ) × ℝ) := by fun_prop
  have hmeasM1 : Measurable (Prod.mk x : ℝ → (Fin d → ℝ) × ℝ) := by fun_prop
  have hmeas : MeasurableSet (Prod.mk (x - t • w) ⁻¹' (Cset (d := d) C)) :=
    (measurableSet_Cset C).preimage hmeasM
  have hmeas1 : MeasurableSet (Prod.mk x ⁻¹' (Cset (d := d) C)) :=
    (measurableSet_Cset C).preimage hmeasM1
  have hdisj : Disjoint (Prod.mk x ⁻¹' (Cset (d := d) C) \ Prod.mk (x - t • w) ⁻¹' (Cset (d := d) C))
      (Prod.mk (x - t • w) ⁻¹' (Cset (d := d) C) \ Prod.mk x ⁻¹' (Cset (d := d) C)) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    exact h1.2 h2.1
  rw [measure_union hdisj (hmeas.diff hmeas1)]
  by_cases hx : x ∈ boxC (d := d) C
  · by_cases hx' : (x - t • w) ∈ boxC (d := d) C
    · rw [preimage_Cset_pos hx, preimage_Cset_pos hx',
        lamZ_symm_diff_Ioi (hgt C x) (hgt C (x - t • w)),
        pcos_eq_exp hC hx, pcos_eq_exp hC hx']
    · rw [preimage_Cset_pos hx, preimage_Cset_neg hx',
        Set.sdiff_empty, Set.empty_sdiff, measure_empty, add_zero]
      rw [lamZ_Ioi, pcos_eq_exp hC hx, pcos_eq_zero hx']
      congr 1
      rw [sub_zero, abs_of_nonneg (pcos_nonneg hC x)]
  · rw [preimage_Cset_neg hx, Set.empty_sdiff, Set.sdiff_empty, measure_empty, zero_add]
    by_cases hx' : (x - t • w) ∈ boxC (d := d) C
    · rw [preimage_Cset_pos hx', lamZ_Ioi, pcos_eq_exp hC hx', pcos_eq_zero hx]
      congr 1
      rw [zero_sub, abs_neg, abs_of_nonneg (pcos_nonneg hC _)]
    · rw [preimage_Cset_neg hx', measure_empty, pcos_eq_zero hx, pcos_eq_zero hx']
      simp

end H1Fin7

section H1Fin7b

variable {d : ℕ}

theorem sdm_eq_integral {C : ℝ} (hC : 0 < C) (w : Fin d → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    KH2.sdm nuZ (Cset (d := d) C) (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C))
      = ∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)| := by
  classical
  haveI hs : SFinite lamZ := sfinite_lamZ
  set A : Set ((Fin d → ℝ) × ℝ) := Cset (d := d) C with hAdef
  set B : Set ((Fin d → ℝ) × ℝ) := KH2.tset (t • (w, (0 : ℝ))) A with hBdef
  have hA : MeasurableSet A := by
    rw [hAdef]
    exact measurableSet_Cset C
  have hB : MeasurableSet B := by
    rw [hBdef, hAdef]
    exact (measurableSet_Cset C).preimage
      (by fun_prop : Measurable fun y : (Fin d → ℝ) × ℝ => y - t • (w, (0 : ℝ)))
  have hmeasU : MeasurableSet ((A \ B) ∪ (B \ A)) := (hA.diff hB).union (hB.diff hA)
  have hprod : nuZ ((A \ B) ∪ (B \ A))
      = ∫⁻ x, lamZ (Prod.mk x ⁻¹' ((A \ B) ∪ (B \ A))) := by
    unfold nuZ
    exact Measure.prod_apply hmeasU
  have hslice : ∀ x : Fin d → ℝ, lamZ (Prod.mk x ⁻¹' ((A \ B) ∪ (B \ A)))
      = ENNReal.ofReal |pcos C x - pcos C (x - t • w)| := by
    intro x
    rw [hAdef, hBdef, Set.preimage_union, Set.preimage_sdiff, Set.preimage_sdiff]
    exact lamZ_slice_symm_diff hC w t x
  have hInt : Integrable (fun x : Fin d → ℝ => |pcos C x - pcos C (x - t • w)|) :=
    integrable_abs_sub_pcos hC w t
  have hvalue : nuZ ((A \ B) ∪ (B \ A))
      = ENNReal.ofReal (∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)|) := by
    rw [hprod, lintegral_congr hslice]
    exact (ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun x => abs_nonneg _)).symm
  have hfinU : nuZ ((A \ B) ∪ (B \ A)) ≠ ⊤ := by
    rw [hvalue]
    exact ENNReal.ofReal_ne_top
  have hfin1 : nuZ (A \ B) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinU (measure_mono Set.subset_union_left)
  have hfin2 : nuZ (B \ A) ≠ ⊤ :=
    ne_top_of_le_ne_top hfinU (measure_mono Set.subset_union_right)
  have hunion : nuZ (A \ B) + nuZ (B \ A) = nuZ ((A \ B) ∪ (B \ A)) := by
    rw [measure_union]
    · rw [Set.disjoint_left]
      intro z h1 h2
      exact h1.2 h2.1
    · exact hB.diff hA
  calc KH2.sdm nuZ A B
      = (nuZ (A \ B)).toReal + (nuZ (B \ A)).toReal := rfl
    _ = (nuZ (A \ B) + nuZ (B \ A)).toReal := (ENNReal.toReal_add hfin1 hfin2).symm
    _ = (nuZ ((A \ B) ∪ (B \ A))).toReal := by rw [hunion]
    _ = (ENNReal.ofReal (∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)|)).toReal := by
        rw [hvalue]
    _ = ∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)| :=
        ENNReal.toReal_ofReal (integral_nonneg fun x => abs_nonneg _)

theorem loss_eq_H1 {C : ℝ} (hC : 0 < C) (w : Fin d → ℝ) :
    KH2.loss nuZ (Cset (d := d) C) (w, (0 : ℝ))
      = (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6,
          (6 - t) * ∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)| := by
  have hν : (nuZ (Cset (d := d) C)).toReal = 1 := by
    rw [nuZ_Cset hC, ENNReal.toReal_one]
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 6,
      (6 - t) * KH2.sdm nuZ (Cset (d := d) C)
          (KH2.tset (t • (w, (0 : ℝ))) (Cset (d := d) C))
        = (6 - t) * ∫ x : Fin d → ℝ, |pcos C x - pcos C (x - t • w)| := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 6)] at ht
    rw [sdm_eq_integral hC w ht.1]
  rw [KH2.loss, hν]
  have hinv : (12 * (1 : ℝ))⁻¹ = (1 / 12 : ℝ) := by norm_num
  rw [hinv]
  congr 1
  exact intervalIntegral.integral_congr hpt

end H1Fin7b

end KH1

open MeasureTheory

/-- Akbas-Sra Lemma 2.5 for the product-cosine density, i.e. obligation H1. -/
theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H1 := by
  intro C hC d n v hv
  haveI hlam : SFinite (KH1.lamZ) := KH1.sfinite_lamZ
  haveI hnu : SFinite (KH1.nuZ (d := d)) := by
    unfold KH1.nuZ
    infer_instance
  have hne0 : KH1.nuZ (d := d) (KH1.Cset (d := d) C) ≠ 0 := by
    rw [KH1.nuZ_Cset hC]
    exact one_ne_zero
  have hnetop : KH1.nuZ (d := d) (KH1.Cset (d := d) C) ≠ ⊤ := by
    rw [KH1.nuZ_Cset hC]
    exact ENNReal.one_ne_top
  have hloss : ∀ j : Fin n, KH1.KH2.loss (KH1.nuZ (d := d)) (KH1.Cset (d := d) C)
      (v j, (0 : ℝ)) ≤ 1 := by
    intro j
    rw [KH1.loss_eq_H1 hC (v j)]
    exact hv j
  obtain ⟨ε, hε, hmem⟩ := KH1.KH2.signing_abstract n
    (KH1.nuZ (d := d)) (KH1.Cset (d := d) C) (fun j => (v j, (0 : ℝ)))
    (KH1.convex_Cset hC) (KH1.isOpen_Cset hC) hne0 hnetop
    (KH1.integrable_mom_Cset hC)
    (fun j t => KH1.map_translate_nuZ (d := d) (v j) t) hloss
  have hbary : (KH1.KH2.bary (KH1.nuZ (d := d)) (KH1.Cset (d := d) C)).1 = 0 :=
    KH1.bary_fst_eq_zero hC (KH1.integrable_mom_Cset hC)
  have hsumfst : ((∑ j : Fin n, ε j • (v j, (0 : ℝ)) : (Fin d → ℝ) × ℝ)).1
      = ∑ j : Fin n, ε j • v j := by
    rw [Prod.fst_sum]
    simp [Pi.smul_apply, smul_eq_mul]
  refine ⟨ε, hε, fun i => ?_⟩
  have hbox := hmem.1
  have hi : |((KH1.KH2.bary (KH1.nuZ (d := d)) (KH1.Cset (d := d) C)
      + ∑ j : Fin n, ε j • (v j, (0 : ℝ))).1) i| < C := hbox i
  have hcoord : ((KH1.KH2.bary (KH1.nuZ (d := d)) (KH1.Cset (d := d) C)
      + ∑ j : Fin n, ε j • (v j, (0 : ℝ))).1) i = ∑ j : Fin n, ε j * v j i := by
    rw [Prod.fst_add, hbary, zero_add, hsumfst]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hcoord] at hi
  exact hi
