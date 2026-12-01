import OMAStatements.S_mo_357041
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
Proof of `OMA.S_mo_357041.main`.

For any parallelogram `Q` of area `1` and any triangle `T` of area `1` in `ℝ²`, the convex hull
`K = conv(Q ∪ T)` has area at least `√2`, and this bound is sharp.

Proof outline:
* Apply an area-preserving affine map (`|det| = 1`) sending the unit-area parallelogram `Q` onto
  the unit square `[0, 1]²`.
* Let `[xL, xR] × [yB, yT]` be the axis-aligned bounding box of `[0, 1]² ∪ T`, of width
  `W = xR - xL ≥ 1` and height `H = yT - yB ≥ 1`, and pick extreme points `pL, pR, pB, pT ∈ K`
  attaining `xL, xR, yB, yT`.
* Attach four open triangles `TL, TR, TB, TT ⊆ K` to the four sides of `[0, 1]²` with apexes
  `pL, pR, pB, pT`. Because `pL, pR, pB, pT` lie inside `[xL, xR] × [yB, yT]`, the five open
  pieces `(0, 1)²`, `TL`, `TR`, `TB`, `TT` are pairwise disjoint subsets of `K`, giving
  `Area(K) ≥ 1 + (0 - xL)/2 + (xR - 1)/2 + (0 - yB)/2 + (yT - 1)/2 = (W + H)/2`.
* Every triangle inside `[xL, xR] × [yB, yT]` has area at most `W * H / 2`, so `W * H ≥ 2`, and
  AM-GM yields `Area(K) ≥ (W + H)/2 ≥ √(W * H) ≥ √2`.
* Equality is attained by `[0, 1]²` and `conv{(0, 0), (√2, 0), (0, √2)}`, whose union is contained
  in the convex kite `{0 ≤ x, 0 ≤ y, (√2 - 1)x + y ≤ √2, x + (√2 - 1)y ≤ √2}` of area `√2`.
-/

namespace MO357041Proof

open MeasureTheory Set
open OMA.S_mo_357041

/-- Linear map sending `(s, t)` to `s • u + t • v`. -/
def lin2 (u v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 * u.1 + p.2 * v.1, p.1 * u.2 + p.2 * v.2)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' c x := by ext <;> dsimp <;> ring

lemma lin2_apply (u v p : ℝ × ℝ) : lin2 u v p = p.1 • u + p.2 • v := by
  ext <;> simp [lin2]

/-- Standard basis of `ℝ × ℝ` indexed by `Fin 2`. -/
noncomputable def stdBasis : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  Module.Basis.ofEquivFun
    { toFun := fun p => ![p.1, p.2]
      invFun := fun f => (f 0, f 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun c x => by ext i; fin_cases i <;> rfl }

lemma det_lin2 (u v : ℝ × ℝ) : LinearMap.det (lin2 u v) = u.1 * v.2 - u.2 * v.1 := by
  rw [← LinearMap.det_toMatrix stdBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, stdBasis, lin2]
  ring

/-- Translation invariance of 2D Lebesgue measure on `ℝ × ℝ`. -/
lemma volume_image_add_left (p : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun q => p + q) '' s) = volume s := by
  have h1 : (fun q => p + q) '' s = (fun q => (-p) + q) ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have : -p + (p + q) = q := by ext <;> simp
      change -p + (p + q) ∈ s; rwa [this]
    · intro hx
      refine ⟨(-p) + x, hx, ?_⟩; ext <;> simp
  rw [h1]
  change (volume.prod volume) ((fun q => (-p) + q) ⁻¹' s) = (volume.prod volume) s
  exact measure_preimage_add (volume.prod volume) (-p) s

/-- Affine image of a set under `q ↦ p + lin2 u v q`. -/
lemma volume_aff_image (p u v : ℝ × ℝ) (s : Set (ℝ × ℝ)) :
    volume ((fun q => p + lin2 u v q) '' s) = ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| * volume s := by
  have h1 : (fun q => p + lin2 u v q) '' s = (fun q => p + q) '' (lin2 u v '' s) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨lin2 u v q, ⟨q, hq, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩; exact ⟨q, hq, rfl⟩
  rw [h1, volume_image_add_left]
  change (volume.prod volume) (lin2 u v '' s) =
    ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| * (volume.prod volume) s
  rw [Measure.addHaar_image_linearMap, det_lin2]

/-- The closed unit square `[0, 1] × [0, 1]`. -/
def unitSq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The open unit square `(0, 1) × (0, 1)`. -/
def openSq : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- The closed standard simplex `{(s, t) | 0 ≤ s ∧ 0 ≤ t ∧ s + t ≤ 1}`. -/
def stdTri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The open standard simplex `{(s, t) | 0 < s ∧ 0 < t ∧ s + t < 1}`. -/
def openStdTri : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

lemma volume_unitSq : volume unitSq = 1 := by
  change (volume.prod volume) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1
  rw [Measure.prod_prod, Real.volume_Icc]
  norm_num

lemma volume_openSq : volume openSq = 1 := by
  change (volume.prod volume) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = 1
  rw [Measure.prod_prod, Real.volume_Ioo]
  norm_num

lemma volume_diag_zero : volume ({p : ℝ × ℝ | p.1 + p.2 = 1} : Set (ℝ × ℝ)) = 0 := by
  change (volume.prod volume) {p : ℝ × ℝ | p.1 + p.2 = 1} = 0
  rw [Measure.prod_apply]
  · have hzero : ∀ x : ℝ, volume {a : ℝ | x + a = 1} = 0 := by
      intro x
      have hset : ({a : ℝ | x + a = 1} : Set ℝ) = {1 - x} := by
        ext y; simp; constructor <;> intro h <;> linarith
      rw [hset, Real.volume_singleton]
    have hfun : (fun x : ℝ => volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1})) = fun _ => 0 := by
      ext x; exact hzero x
    rw [hfun, lintegral_zero]
  · exact measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const

lemma isOpen_openStdTri : IsOpen openStdTri := by
  have : openStdTri =
      {p : ℝ × ℝ | 0 < p.1} ∩ ({p : ℝ × ℝ | 0 < p.2} ∩ {p : ℝ × ℝ | p.1 + p.2 < 1}) := by
    ext p; rfl
  rw [this]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

lemma volume_openStdTri : volume openStdTri = ENNReal.ofReal (1 / 2) := by
  let T1 : Set (ℝ × ℝ) := openStdTri
  let T2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 ∧ p.2 < 1 ∧ 1 < p.1 + p.2}
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = 1}
  have hT2_open : IsOpen T2 := by
    have : T2 = {p : ℝ × ℝ | p.1 < 1} ∩ ({p : ℝ × ℝ | p.2 < 1} ∩ {p : ℝ × ℝ | 1 < p.1 + p.2}) := by
      ext p; rfl
    rw [this]
    exact (isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
  have hsub1 : T1 ⊆ openSq := fun p hp =>
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hsub2 : T2 ⊆ openSq := fun p hp =>
    ⟨⟨by linarith [hp.2.1, hp.2.2], hp.1⟩, ⟨by linarith [hp.1, hp.2.2], hp.2.1⟩⟩
  have hcov : openSq ⊆ T1 ∪ T2 ∪ D := by
    intro p hp
    rcases lt_trichotomy (p.1 + p.2) 1 with h | h | h
    · left; left; exact ⟨hp.1.1, hp.2.1, h⟩
    · right; exact h
    · left; right; exact ⟨hp.1.2, hp.2.2, h⟩
  have hdisj : Disjoint T1 T2 := by
    rw [Set.disjoint_left]
    intro p h1 h2; linarith [h1.2.2, h2.2.2]
  have hvol_eq : volume T2 = volume T1 := by
    have himg : (fun q : ℝ × ℝ => (1, 1) + lin2 (-1, 0) (0, -1) q) '' T1 = T2 := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, h⟩
        have hx : 1 + -s = x := by simpa [lin2] using congrArg Prod.fst h
        have hy : 1 + -t = y := by simpa [lin2] using congrArg Prod.snd h
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨hx, hy, hxy⟩
        refine ⟨(1 - x, 1 - y), ⟨by linarith, by linarith, by linarith⟩, ?_⟩
        ext <;> simp [lin2]
    rw [← himg, volume_aff_image]
    norm_num
  have hle1 : volume (T1 ∪ T2) ≤ volume openSq := measure_mono (union_subset hsub1 hsub2)
  have hle2 : volume openSq ≤ volume (T1 ∪ T2) := by
    calc volume openSq ≤ volume (T1 ∪ T2 ∪ D) := measure_mono hcov
      _ ≤ volume (T1 ∪ T2) + volume D := measure_union_le _ _
      _ = volume (T1 ∪ T2) := by rw [volume_diag_zero, add_zero]
  have heq : volume (T1 ∪ T2) = 1 := by
    rw [← volume_openSq]; exact le_antisymm hle1 hle2
  rw [measure_union hdisj hT2_open.measurableSet, hvol_eq] at heq
  have hfin : volume T1 ≠ ⊤ := by
    intro htop; rw [htop] at heq; simp at heq
  have hreal : (volume T1).toReal + (volume T1).toReal = 1 := by
    have := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add hfin hfin] at this
    simpa using this
  have hval : (volume T1).toReal = 1 / 2 := by linarith
  rw [← ENNReal.ofReal_toReal hfin, hval]

lemma volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  have hsub : openStdTri ⊆ stdTri := fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩
  let L1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0}
  let L2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = 0}
  let L3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 = 1}
  have hcov : stdTri ⊆ openStdTri ∪ (L1 ∪ L2 ∪ L3) := by
    intro p hp
    by_cases h1 : p.1 = 0
    · right; left; left; exact h1
    · by_cases h2 : p.2 = 0
      · right; left; right; exact h2
      · by_cases h3 : p.1 + p.2 = 1
        · right; right; exact h3
        · left; exact ⟨lt_of_le_of_ne hp.1 (Ne.symm h1), lt_of_le_of_ne hp.2.1 (Ne.symm h2),
            lt_of_le_of_ne hp.2.2 h3⟩
  have hL1 : volume L1 = 0 := by
    have : L1 = {0} ×ˢ univ := by ext p; simp [L1]
    rw [this]; change (volume.prod volume) ({0} ×ˢ univ) = 0
    rw [Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hL2 : volume L2 = 0 := by
    have : L2 = univ ×ˢ {0} := by ext p; simp [L2]
    rw [this]; change (volume.prod volume) (univ ×ˢ {0}) = 0
    rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hL3 : volume L3 = 0 := volume_diag_zero
  apply le_antisymm
  · calc volume stdTri ≤ volume (openStdTri ∪ (L1 ∪ L2 ∪ L3)) := measure_mono hcov
      _ ≤ volume openStdTri + volume (L1 ∪ L2 ∪ L3) := measure_union_le _ _
      _ ≤ volume openStdTri + (volume (L1 ∪ L2) + volume L3) := by
          gcongr; exact measure_union_le _ _
      _ ≤ volume openStdTri + (volume L1 + volume L2 + volume L3) := by
          gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (1 / 2) := by rw [volume_openStdTri, hL1, hL2, hL3]; simp
  · rw [← volume_openStdTri]; exact measure_mono hsub

lemma parallelogram_eq_image (p u v : ℝ × ℝ) :
    parallelogram p u v = (fun q => p + lin2 u v q) '' unitSq := by
  ext x
  constructor
  · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
    refine ⟨(s, t), ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, ?_⟩
    dsimp only; rw [lin2_apply, add_assoc]
  · rintro ⟨⟨s, t⟩, ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, rfl⟩
    refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
    dsimp only; rw [lin2_apply, add_assoc]

lemma volume_parallelogram (p u v : ℝ × ℝ) :
    volume (parallelogram p u v) = ENNReal.ofReal |u.1 * v.2 - u.2 * v.1| := by
  rw [parallelogram_eq_image, volume_aff_image, volume_unitSq, mul_one]

lemma convex_stdTri : Convex ℝ stdTri := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ a * x.1 + b * y.1; nlinarith [hx.1, hy.1]
  · change 0 ≤ a * x.2 + b * y.2; nlinarith [hx.2.1, hy.2.1]
  · change a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ 1
    nlinarith [hx.2.2, hy.2.2]

lemma convex_aff_image {s : Set (ℝ × ℝ)} (hs : Convex ℝ s) (p u v : ℝ × ℝ) :
    Convex ℝ ((fun q => p + lin2 u v q) '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hs hx hy ha hb hab, ?_⟩
  have h1 : a * p.1 + b * p.1 = p.1 := by rw [← add_mul, hab, one_mul]
  have h2 : a * p.2 + b * p.2 = p.2 := by rw [← add_mul, hab, one_mul]
  ext <;> dsimp [lin2] <;> linarith [h1, h2]

lemma triangle_eq_image (a b c : ℝ × ℝ) :
    triangle a b c = (fun q => a + lin2 (b - a) (c - a) q) '' stdTri := by
  apply le_antisymm
  · refine convexHull_min ?_ (convex_aff_image convex_stdTri a (b - a) (c - a))
    rintro x (rfl | rfl | rfl)
    · refine ⟨(0, 0), ⟨le_rfl, le_rfl, by norm_num⟩, ?_⟩
      ext <;> simp [lin2]
    · refine ⟨(1, 0), ⟨by norm_num, le_rfl, by norm_num⟩, ?_⟩
      ext <;> simp [lin2]
    · refine ⟨(0, 1), ⟨le_rfl, by norm_num, by norm_num⟩, ?_⟩
      ext <;> simp [lin2]
  · rintro _ ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
    have ha : a ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ triangle a b c := subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (triangle a b c) := convex_convexHull ℝ _
    by_cases h0 : s + t = 0
    · have hs0 : s = 0 := by linarith
      have ht0 : t = 0 := by linarith
      convert ha using 1
      ext <;> simp [lin2, hs0, ht0]
    · have hpos : 0 < s + t := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hm : (s / (s + t)) • b + (t / (s + t)) • c ∈ triangle a b c :=
        hconv hb hc (div_nonneg hs (le_of_lt hpos)) (div_nonneg ht (le_of_lt hpos))
          (by field_simp)
      have hpt : (1 - (s + t)) • a + (s + t) • ((s / (s + t)) • b + (t / (s + t)) • c) ∈
          triangle a b c :=
        hconv ha hm (by linarith) (le_of_lt hpos) (by ring)
      convert hpt using 1
      ext <;> dsimp [lin2] <;> field_simp <;> ring

lemma volume_triangle (a b c : ℝ × ℝ) :
    volume (triangle a b c) =
      ENNReal.ofReal (|(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2) := by
  rw [triangle_eq_image, volume_aff_image, volume_stdTri]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; ring

/-- The open triangle image of `openStdTri` with vertices `a, b, c`. -/
def openTri (a b c : ℝ × ℝ) : Set (ℝ × ℝ) :=
  (fun q => a + lin2 (b - a) (c - a) q) '' openStdTri

lemma openTri_subset_triangle (a b c : ℝ × ℝ) : openTri a b c ⊆ triangle a b c := by
  rw [triangle_eq_image]
  exact image_mono (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩)

lemma volume_openTri (a b c : ℝ × ℝ) :
    volume (openTri a b c) =
      ENNReal.ofReal (|(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2) := by
  rw [openTri, volume_aff_image, volume_openStdTri]
  rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; simp only [Prod.fst_sub, Prod.snd_sub]; ring

lemma isOpen_openTri (a b c : ℝ × ℝ)
    (hd : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) ≠ 0) :
    IsOpen (openTri a b c) := by
  set d := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
  let inv : (ℝ × ℝ) → (ℝ × ℝ) := fun p =>
    (((p.1 - a.1) * (c.2 - a.2) - (p.2 - a.2) * (c.1 - a.1)) / d,
     (-(p.1 - a.1) * (b.2 - a.2) + (p.2 - a.2) * (b.1 - a.1)) / d)
  have hcont : Continuous inv := by
    apply Continuous.prodMk <;> fun_prop
  have hpre : openTri a b c = inv ⁻¹' openStdTri := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs0, ht0, hst0⟩, h⟩
      have hx : a.1 + (s * (b.1 - a.1) + t * (c.1 - a.1)) = x := by
        simpa [lin2] using congrArg Prod.fst h
      have hy : a.2 + (s * (b.2 - a.2) + t * (c.2 - a.2)) = y := by
        simpa [lin2] using congrArg Prod.snd h
      have hs : (inv (x, y)).1 = s := by
        dsimp [inv]; rw [← hx, ← hy]; field_simp [hd]; ring
      have ht : (inv (x, y)).2 = t := by
        dsimp [inv]; rw [← hx, ← hy]; field_simp [hd]; ring
      exact ⟨by linarith, by linarith, by linarith⟩
    · intro h
      refine ⟨inv (x, y), h, ?_⟩
      ext <;> dsimp [lin2, inv] <;> field_simp [hd] <;> ring
  rw [hpre]
  exact isOpen_openStdTri.preimage hcont

/-- Determinant bound for a triangle inside an axis-aligned box `[xL, xR] × [yB, yT]`. -/
lemma det_le_box_sorted {xL xR yB yT : ℝ} {a b c : ℝ × ℝ}
    (ha : xL ≤ a.1 ∧ a.1 ≤ xR ∧ yB ≤ a.2 ∧ a.2 ≤ yT)
    (hb : xL ≤ b.1 ∧ b.1 ≤ xR ∧ yB ≤ b.2 ∧ b.2 ≤ yT)
    (hc : xL ≤ c.1 ∧ c.1 ≤ xR ∧ yB ≤ c.2 ∧ c.2 ≤ yT)
    (hab : a.1 ≤ b.1) (hbc : b.1 ≤ c.1) :
    |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| ≤ (xR - xL) * (yT - yB) := by
  have heq : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) =
      (b.1 - a.1) * (c.2 - b.2) - (c.1 - b.1) * (b.2 - a.2) := by ring
  rw [heq, abs_le]
  have h1 : 0 ≤ b.1 - a.1 := by linarith
  have h2 : 0 ≤ c.1 - b.1 := by linarith
  have h3 : (b.1 - a.1) + (c.1 - b.1) ≤ xR - xL := by linarith [ha.1, hc.2.1]
  have h4 : b.1 - a.1 ≤ xR - xL := by linarith
  have h5 : c.1 - b.1 ≤ xR - xL := by linarith
  have hcb_lo : -(yT - yB) ≤ c.2 - b.2 := by linarith [hb.2.2.2, hc.2.2.1]
  have hcb_hi : c.2 - b.2 ≤ yT - yB := by linarith [hb.2.2.1, hc.2.2.2]
  have hba_lo : -(yT - yB) ≤ b.2 - a.2 := by linarith [ha.2.2.2, hb.2.2.1]
  have hba_hi : b.2 - a.2 ≤ yT - yB := by linarith [ha.2.2.1, hb.2.2.2]
  constructor
  · by_cases hs1 : 0 ≤ c.2 - b.2 <;> by_cases hs2 : 0 ≤ b.2 - a.2 <;>
      nlinarith only [h1, h2, h3, h4, h5, hcb_lo, hcb_hi, hba_lo, hba_hi, hs1, hs2]
  · by_cases hs1 : 0 ≤ c.2 - b.2 <;> by_cases hs2 : 0 ≤ b.2 - a.2 <;>
      nlinarith only [h1, h2, h3, h4, h5, hcb_lo, hcb_hi, hba_lo, hba_hi, hs1, hs2]

lemma det_le_box {xL xR yB yT : ℝ} {a b c : ℝ × ℝ}
    (ha : xL ≤ a.1 ∧ a.1 ≤ xR ∧ yB ≤ a.2 ∧ a.2 ≤ yT)
    (hb : xL ≤ b.1 ∧ b.1 ≤ xR ∧ yB ≤ b.2 ∧ b.2 ≤ yT)
    (hc : xL ≤ c.1 ∧ c.1 ≤ xR ∧ yB ≤ c.2 ∧ c.2 ≤ yT) :
    |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| ≤ (xR - xL) * (yT - yB) := by
  rcases le_total a.1 b.1 with hab | hba
  · rcases le_total b.1 c.1 with hbc | hcb
    · exact det_le_box_sorted ha hb hc hab hbc
    · rcases le_total a.1 c.1 with hac | hca
      · have h := det_le_box_sorted ha hc hb hac hcb
        convert h using 1; rw [← abs_neg]; congr 1; ring
      · have h := det_le_box_sorted hc ha hb hca hab
        convert h using 1; congr 1; ring
  · rcases le_total a.1 c.1 with hac | hca
    · have h := det_le_box_sorted hb ha hc hba hac
      convert h using 1; rw [← abs_neg]; congr 1; ring
    · rcases le_total b.1 c.1 with hbc | hcb
      · have h := det_le_box_sorted hb hc ha hbc hca
        convert h using 1; congr 1; ring
      · have h := det_le_box_sorted hc hb ha hcb hba
        convert h using 1; rw [← abs_neg]; congr 1; ring

/-- Key lower bound when the parallelogram is the unit square `[0, 1]²`. -/
lemma unitSq_lower_bound (a b c : ℝ × ℝ) (hvol : volume (triangle a b c) = 1) :
    Real.sqrt 2 ≤ (volume (convexHull ℝ (unitSq ∪ triangle a b c))).toReal := by
  set K := convexHull ℝ (unitSq ∪ triangle a b c)
  have hconvK : Convex ℝ K := convex_convexHull ℝ _
  have hQ_sub : unitSq ⊆ K := subset_trans subset_union_left (subset_convexHull ℝ _)
  have hT_sub : triangle a b c ⊆ K := subset_trans subset_union_right (subset_convexHull ℝ _)
  have haK : a ∈ K := hT_sub (subset_convexHull ℝ _ (by simp))
  have hbK : b ∈ K := hT_sub (subset_convexHull ℝ _ (by simp))
  have hcK : c ∈ K := hT_sub (subset_convexHull ℝ _ (by simp))
  have h00K : ((0 : ℝ), (0 : ℝ)) ∈ K := hQ_sub ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h10K : ((1 : ℝ), (0 : ℝ)) ∈ K := hQ_sub ⟨⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h01K : ((0 : ℝ), (1 : ℝ)) ∈ K := hQ_sub ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩
  have h11K : ((1 : ℝ), (1 : ℝ)) ∈ K := hQ_sub ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩
  set xL := min 0 (min a.1 (min b.1 c.1))
  set xR := max 1 (max a.1 (max b.1 c.1))
  set yB := min 0 (min a.2 (min b.2 c.2))
  set yT := max 1 (max a.2 (max b.2 c.2))
  have hxL0 : xL ≤ 0 := min_le_left _ _
  have hxR1 : 1 ≤ xR := le_max_left _ _
  have hyB0 : yB ≤ 0 := min_le_left _ _
  have hyT1 : 1 ≤ yT := le_max_left _ _
  have ha_box : xL ≤ a.1 ∧ a.1 ≤ xR ∧ yB ≤ a.2 ∧ a.2 ≤ yT :=
    ⟨le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (le_max_left _ _) (le_max_right _ _),
     le_trans (min_le_right _ _) (min_le_left _ _),
     le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hb_box : xL ≤ b.1 ∧ b.1 ≤ xR ∧ yB ≤ b.2 ∧ b.2 ≤ yT :=
    ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
     le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _),
     le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)),
     le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)⟩
  have hc_box : xL ≤ c.1 ∧ c.1 ≤ xR ∧ yB ≤ c.2 ∧ c.2 ≤ yT :=
    ⟨le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
     le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
     le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)),
     le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)⟩
  have hK_fin : volume K ≠ ⊤ := by
    let Box : Set (ℝ × ℝ) := Icc xL xR ×ˢ Icc yB yT
    have hBox_conv : Convex ℝ Box := (convex_Icc xL xR).prod (convex_Icc yB yT)
    have hK_sub_Box : K ⊆ Box := by
      refine convexHull_min (union_subset ?_ ?_) hBox_conv
      · rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
        exact ⟨⟨le_trans hxL0 hx0, le_trans hx1 hxR1⟩, ⟨le_trans hyB0 hy0, le_trans hy1 hyT1⟩⟩
      · refine convexHull_min ?_ hBox_conv
        rintro p (rfl | rfl | rfl)
        · exact ⟨⟨ha_box.1, ha_box.2.1⟩, ⟨ha_box.2.2.1, ha_box.2.2.2⟩⟩
        · exact ⟨⟨hb_box.1, hb_box.2.1⟩, ⟨hb_box.2.2.1, hb_box.2.2.2⟩⟩
        · exact ⟨⟨hc_box.1, hc_box.2.1⟩, ⟨hc_box.2.2.1, hc_box.2.2.2⟩⟩
    have hBox_lt : volume Box < ⊤ := by
      change (volume.prod volume) (Icc xL xR ×ˢ Icc yB yT) < ⊤
      rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hK_sub_Box) hBox_lt)
  have hexL : ∃ pL ∈ K, pL.1 = xL ∧ yB ≤ pL.2 ∧ pL.2 ≤ yT := by
    have hcases : xL = 0 ∨ xL = a.1 ∨ xL = b.1 ∨ xL = c.1 := by
      rcases min_choice 0 (min a.1 (min b.1 c.1)) with h | h
      · left; exact h
      · right; rcases min_choice a.1 (min b.1 c.1) with h2 | h2
        · left; exact h.trans h2
        · right; rcases min_choice b.1 c.1 with h3 | h3
          · left; exact (h.trans h2).trans h3
          · right; exact (h.trans h2).trans h3
    rcases hcases with h | h | h | h
    · exact ⟨(0, 0), h00K, h.symm, hyB0, le_trans zero_le_one hyT1⟩
    · exact ⟨a, haK, h.symm, ha_box.2.2.1, ha_box.2.2.2⟩
    · exact ⟨b, hbK, h.symm, hb_box.2.2.1, hb_box.2.2.2⟩
    · exact ⟨c, hcK, h.symm, hc_box.2.2.1, hc_box.2.2.2⟩
  have hexR : ∃ pR ∈ K, pR.1 = xR ∧ yB ≤ pR.2 ∧ pR.2 ≤ yT := by
    have hcases : xR = 1 ∨ xR = a.1 ∨ xR = b.1 ∨ xR = c.1 := by
      rcases max_choice 1 (max a.1 (max b.1 c.1)) with h | h
      · left; exact h
      · right; rcases max_choice a.1 (max b.1 c.1) with h2 | h2
        · left; exact h.trans h2
        · right; rcases max_choice b.1 c.1 with h3 | h3
          · left; exact (h.trans h2).trans h3
          · right; exact (h.trans h2).trans h3
    rcases hcases with h | h | h | h
    · exact ⟨(1, 0), h10K, h.symm, hyB0, le_trans zero_le_one hyT1⟩
    · exact ⟨a, haK, h.symm, ha_box.2.2.1, ha_box.2.2.2⟩
    · exact ⟨b, hbK, h.symm, hb_box.2.2.1, hb_box.2.2.2⟩
    · exact ⟨c, hcK, h.symm, hc_box.2.2.1, hc_box.2.2.2⟩
  have hexB : ∃ pB ∈ K, pB.2 = yB ∧ xL ≤ pB.1 ∧ pB.1 ≤ xR := by
    have hcases : yB = 0 ∨ yB = a.2 ∨ yB = b.2 ∨ yB = c.2 := by
      rcases min_choice 0 (min a.2 (min b.2 c.2)) with h | h
      · left; exact h
      · right; rcases min_choice a.2 (min b.2 c.2) with h2 | h2
        · left; exact h.trans h2
        · right; rcases min_choice b.2 c.2 with h3 | h3
          · left; exact (h.trans h2).trans h3
          · right; exact (h.trans h2).trans h3
    rcases hcases with h | h | h | h
    · exact ⟨(0, 0), h00K, h.symm, hxL0, le_trans zero_le_one hxR1⟩
    · exact ⟨a, haK, h.symm, ha_box.1, ha_box.2.1⟩
    · exact ⟨b, hbK, h.symm, hb_box.1, hb_box.2.1⟩
    · exact ⟨c, hcK, h.symm, hc_box.1, hc_box.2.1⟩
  have hexT : ∃ pT ∈ K, pT.2 = yT ∧ xL ≤ pT.1 ∧ pT.1 ≤ xR := by
    have hcases : yT = 1 ∨ yT = a.2 ∨ yT = b.2 ∨ yT = c.2 := by
      rcases max_choice 1 (max a.2 (max b.2 c.2)) with h | h
      · left; exact h
      · right; rcases max_choice a.2 (max b.2 c.2) with h2 | h2
        · left; exact h.trans h2
        · right; rcases max_choice b.2 c.2 with h3 | h3
          · left; exact (h.trans h2).trans h3
          · right; exact (h.trans h2).trans h3
    rcases hcases with h | h | h | h
    · exact ⟨(0, 1), h01K, h.symm, hxL0, le_trans zero_le_one hxR1⟩
    · exact ⟨a, haK, h.symm, ha_box.1, ha_box.2.1⟩
    · exact ⟨b, hbK, h.symm, hb_box.1, hb_box.2.1⟩
    · exact ⟨c, hcK, h.symm, hc_box.1, hc_box.2.1⟩
  rcases hexL with ⟨pL, hpLK, hpL1, hpL2lo, hpL2hi⟩
  rcases hexR with ⟨pR, hpRK, hpR1, hpR2lo, hpR2hi⟩
  rcases hexB with ⟨pB, hpBK, hpB2, hpB1lo, hpB1hi⟩
  rcases hexT with ⟨pT, hpTK, hpT2, hpT1lo, hpT1hi⟩
  let TL : Set (ℝ × ℝ) := if xL < 0 then openTri (0, 0) (0, 1) pL else ∅
  let TR : Set (ℝ × ℝ) := if 1 < xR then openTri (1, 0) (1, 1) pR else ∅
  let TB : Set (ℝ × ℝ) := if yB < 0 then openTri (0, 0) (1, 0) pB else ∅
  let TT : Set (ℝ × ℝ) := if 1 < yT then openTri (0, 1) (1, 1) pT else ∅
  have hsq_K : openSq ⊆ K := fun p hp =>
    hQ_sub ⟨⟨le_of_lt hp.1.1, le_of_lt hp.1.2⟩, ⟨le_of_lt hp.2.1, le_of_lt hp.2.2⟩⟩
  have hTL_K : TL ⊆ K := by
    dsimp [TL]; split_ifs with h
    · exact subset_trans (openTri_subset_triangle _ _ _)
        (convexHull_min (by rintro p (rfl | rfl | rfl) <;> assumption) hconvK)
    · exact empty_subset _
  have hTR_K : TR ⊆ K := by
    dsimp [TR]; split_ifs with h
    · exact subset_trans (openTri_subset_triangle _ _ _)
        (convexHull_min (by rintro p (rfl | rfl | rfl) <;> assumption) hconvK)
    · exact empty_subset _
  have hTB_K : TB ⊆ K := by
    dsimp [TB]; split_ifs with h
    · exact subset_trans (openTri_subset_triangle _ _ _)
        (convexHull_min (by rintro p (rfl | rfl | rfl) <;> assumption) hconvK)
    · exact empty_subset _
  have hTT_K : TT ⊆ K := by
    dsimp [TT]; split_ifs with h
    · exact subset_trans (openTri_subset_triangle _ _ _)
        (convexHull_min (by rintro p (rfl | rfl | rfl) <;> assumption) hconvK)
    · exact empty_subset _
  have hTL_m : MeasurableSet TL := by
    dsimp [TL]; split_ifs with h
    · exact (isOpen_openTri _ _ _ (by rw [hpL1]; dsimp; linarith)).measurableSet
    · exact MeasurableSet.empty
  have hTR_m : MeasurableSet TR := by
    dsimp [TR]; split_ifs with h
    · exact (isOpen_openTri _ _ _ (by rw [hpR1]; dsimp; linarith)).measurableSet
    · exact MeasurableSet.empty
  have hTB_m : MeasurableSet TB := by
    dsimp [TB]; split_ifs with h
    · exact (isOpen_openTri _ _ _ (by rw [hpB2]; dsimp; linarith)).measurableSet
    · exact MeasurableSet.empty
  have hTT_m : MeasurableSet TT := by
    dsimp [TT]; split_ifs with h
    · exact (isOpen_openTri _ _ _ (by rw [hpT2]; dsimp; linarith)).measurableSet
    · exact MeasurableSet.empty
  have hTL_prop : ∀ q ∈ TL, q.1 < 0 ∧ (q.2 - 1) * xL > (pL.2 - 1) * q.1 ∧ q.2 * xL < pL.2 * q.1 := by
    intro q hq; dsimp [TL] at hq; split_ifs at hq with h
    · rcases hq with ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      dsimp [lin2]; rw [hpL1]
      exact ⟨by nlinarith only [ht, h], by nlinarith only [hs, ht, hst, h], by nlinarith only [hs, ht, h]⟩
    · exact hq.elim
  have hTR_prop : ∀ q ∈ TR, 1 < q.1 ∧ (q.2 - 1) * (xR - 1) < (pR.2 - 1) * (q.1 - 1) ∧ q.2 * (xR - 1) > pR.2 * (q.1 - 1) := by
    intro q hq; dsimp [TR] at hq; split_ifs at hq with h
    · rcases hq with ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      dsimp [lin2]; rw [hpR1]
      exact ⟨by nlinarith only [ht, h], by nlinarith only [hs, ht, hst, h], by nlinarith only [hs, ht, h]⟩
    · exact hq.elim
  have hTB_prop : ∀ q ∈ TB, q.2 < 0 ∧ (q.1 - 1) * yB > (pB.1 - 1) * q.2 ∧ q.1 * yB < pB.1 * q.2 := by
    intro q hq; dsimp [TB] at hq; split_ifs at hq with h
    · rcases hq with ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      dsimp [lin2]; rw [hpB2]
      exact ⟨by nlinarith only [ht, h], by nlinarith only [hs, ht, hst, h], by nlinarith only [hs, ht, h]⟩
    · exact hq.elim
  have hTT_prop : ∀ q ∈ TT, 1 < q.2 ∧ (q.1 - 1) * (yT - 1) < (pT.1 - 1) * (q.2 - 1) ∧ q.1 * (yT - 1) > pT.1 * (q.2 - 1) := by
    intro q hq; dsimp [TT] at hq; split_ifs at hq with h
    · rcases hq with ⟨⟨s, t⟩, ⟨hs, ht, hst⟩, rfl⟩
      dsimp [lin2]; rw [hpT2]
      exact ⟨by nlinarith only [ht, h], by nlinarith only [hs, ht, hst, h], by nlinarith only [hs, ht, h]⟩
    · exact hq.elim
  have hd_sq_L : Disjoint openSq TL := disjoint_left.mpr fun q h1 h2 => by linarith only [h1.1.1, (hTL_prop q h2).1]
  have hd_sq_R : Disjoint openSq TR := disjoint_left.mpr fun q h1 h2 => by linarith only [h1.1.2, (hTR_prop q h2).1]
  have hd_sq_B : Disjoint openSq TB := disjoint_left.mpr fun q h1 h2 => by linarith only [h1.2.1, (hTB_prop q h2).1]
  have hd_sq_T : Disjoint openSq TT := disjoint_left.mpr fun q h1 h2 => by linarith only [h1.2.2, (hTT_prop q h2).1]
  have hd_L_R : Disjoint TL TR := disjoint_left.mpr fun q h1 h2 => by linarith only [(hTL_prop q h1).1, (hTR_prop q h2).1]
  have hd_B_T : Disjoint TB TT := disjoint_left.mpr fun q h1 h2 => by linarith only [(hTB_prop q h1).1, (hTT_prop q h2).1]
  have hd_R_T : Disjoint TR TT := disjoint_left.mpr fun q h1 h2 => by
    have ⟨hx, hR, _⟩ := hTR_prop q h1
    have ⟨hy, hT, _⟩ := hTT_prop q h2
    have hA : (q.2 - 1) * (xR - 1) < (yT - 1) * (q.1 - 1) := by nlinarith only [hx, hR, hpR2hi]
    have hB : (q.1 - 1) * (yT - 1) < (xR - 1) * (q.2 - 1) := by nlinarith only [hy, hT, hpT1hi]
    linarith only [hA, hB]
  have hd_R_B : Disjoint TR TB := disjoint_left.mpr fun q h1 h2 => by
    have ⟨hx, _, hR⟩ := hTR_prop q h1
    have ⟨hy, hB, _⟩ := hTB_prop q h2
    have hA : q.2 * (xR - 1) > yB * (q.1 - 1) := by nlinarith only [hx, hR, hpR2lo]
    have hB' : (q.1 - 1) * yB > (xR - 1) * q.2 := by nlinarith only [hy, hB, hpB1hi]
    linarith only [hA, hB']
  have hd_L_T : Disjoint TL TT := disjoint_left.mpr fun q h1 h2 => by
    have ⟨hx, hL, _⟩ := hTL_prop q h1
    have ⟨hy, _, hT⟩ := hTT_prop q h2
    have hA : (q.2 - 1) * xL > (yT - 1) * q.1 := by nlinarith only [hx, hL, hpL2hi]
    have hB' : q.1 * (yT - 1) > xL * (q.2 - 1) := by nlinarith only [hy, hT, hpT1lo]
    linarith only [hA, hB']
  have hd_L_B : Disjoint TL TB := disjoint_left.mpr fun q h1 h2 => by
    have ⟨hx, _, hL⟩ := hTL_prop q h1
    have ⟨hy, _, hB⟩ := hTB_prop q h2
    have hA : q.2 * xL < yB * q.1 := by nlinarith only [hx, hL, hpL2lo]
    have hB' : q.1 * yB < xL * q.2 := by nlinarith only [hy, hB, hpB1lo]
    linarith only [hA, hB']
  have hvL : volume TL = ENNReal.ofReal ((0 - xL) / 2) := by
    dsimp [TL]; split_ifs with h
    · rw [volume_openTri, hpL1]; congr 1
      have : |((0 : ℝ) - 0) * (pL.2 - 0) - ((1 : ℝ) - 0) * (xL - 0)| = 0 - xL := by
        rw [abs_of_nonneg (by linarith only [h])]; ring
      rw [this]
    · have : xL = 0 := by linarith only [hxL0, h]
      simp [this]
  have hvR : volume TR = ENNReal.ofReal ((xR - 1) / 2) := by
    dsimp [TR]; split_ifs with h
    · rw [volume_openTri, hpR1]; congr 1
      have : |((1 : ℝ) - 1) * (pR.2 - 0) - ((1 : ℝ) - 0) * (xR - 1)| = xR - 1 := by
        rw [abs_of_nonpos (by linarith only [h])]; ring
      rw [this]
    · have : xR = 1 := by linarith only [hxR1, h]
      simp [this]
  have hvB : volume TB = ENNReal.ofReal ((0 - yB) / 2) := by
    dsimp [TB]; split_ifs with h
    · rw [volume_openTri, hpB2]; congr 1
      have : |((1 : ℝ) - 0) * (yB - 0) - ((0 : ℝ) - 0) * (pB.1 - 0)| = 0 - yB := by
        rw [abs_of_nonpos (by linarith only [h])]; ring
      rw [this]
    · have : yB = 0 := by linarith only [hyB0, h]
      simp [this]
  have hvT : volume TT = ENNReal.ofReal ((yT - 1) / 2) := by
    dsimp [TT]; split_ifs with h
    · rw [volume_openTri, hpT2]; congr 1
      have : |((1 : ℝ) - 0) * (yT - 1) - ((1 : ℝ) - 1) * (pT.1 - 0)| = yT - 1 := by
        rw [abs_of_nonneg (by linarith only [h])]; ring
      rw [this]
    · have : yT = 1 := by linarith only [hyT1, h]
      simp [this]
  have hsum_le : volume openSq + volume TL + volume TR + volume TB + volume TT ≤ volume K := by
    have hsubU : openSq ∪ TL ∪ TR ∪ TB ∪ TT ⊆ K :=
      union_subset (union_subset (union_subset (union_subset hsq_K hTL_K) hTR_K) hTB_K) hTT_K
    have hmu : volume (openSq ∪ TL ∪ TR ∪ TB ∪ TT) =
        volume openSq + volume TL + volume TR + volume TB + volume TT := by
      rw [measure_union (by simp [disjoint_union_left, hd_sq_T, hd_L_T, hd_R_T, hd_B_T]) hTT_m]
      rw [measure_union (by simp [disjoint_union_left, hd_sq_B, hd_L_B, hd_R_B]) hTB_m]
      rw [measure_union (by simp [disjoint_union_left, hd_sq_R, hd_L_R]) hTR_m]
      rw [measure_union hd_sq_L hTL_m]
    rw [← hmu]
    exact measure_mono hsubU
  have hLHS : volume openSq + volume TL + volume TR + volume TB + volume TT =
      ENNReal.ofReal (((xR - xL) + (yT - yB)) / 2) := by
    rw [volume_openSq, hvL, hvR, hvB, hvT, ← ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_add zero_le_one (by linarith only [hxL0])]
    rw [← ENNReal.ofReal_add (by linarith only [hxL0]) (by linarith only [hxR1])]
    rw [← ENNReal.ofReal_add (by linarith only [hxL0, hxR1]) (by linarith only [hyB0])]
    rw [← ENNReal.ofReal_add (by linarith only [hxL0, hxR1, hyB0]) (by linarith only [hyT1])]
    congr 1; ring
  rw [hLHS] at hsum_le
  have hdet2 : |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| = 2 := by
    rw [volume_triangle] at hvol
    have h2 : ENNReal.toReal (ENNReal.ofReal (|(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2)) = 1 := by
      rw [hvol]; simp
    rw [ENNReal.toReal_ofReal (by positivity)] at h2
    linarith only [h2]
  have hWH : 2 ≤ (xR - xL) * (yT - yB) := by
    rw [← hdet2]; exact det_le_box ha_box hb_box hc_box
  have hK_ge : ((xR - xL) + (yT - yB)) / 2 ≤ (volume K).toReal := by
    have := ENNReal.toReal_mono hK_fin hsum_le
    rwa [ENNReal.toReal_ofReal (by linarith only [hxL0, hxR1, hyB0, hyT1])] at this
  have hsq2 : Real.sqrt 2 ≤ ((xR - xL) + (yT - yB)) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith only [hxL0, hxR1, hyB0, hyT1], ?_⟩
    nlinarith only [hWH, sq_nonneg ((xR - xL) - (yT - yB))]
  linarith only [hsq2, hK_ge]

/-- Lower bound for ANY unit-area parallelogram and ANY unit-area triangle. -/
lemma general_lower_bound (p u v a b c : ℝ × ℝ)
    (hP : volume (parallelogram p u v) = 1)
    (hT : volume (triangle a b c) = 1) :
    Real.sqrt 2 ≤ (volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal := by
  set d := u.1 * v.2 - u.2 * v.1
  have habsd : |d| = 1 := by
    rw [volume_parallelogram] at hP
    have h1 := congrArg ENNReal.toReal hP
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_one] at h1
    exact h1
  have hd0 : d ≠ 0 := by intro h; rw [h, abs_zero] at habsd; norm_num at habsd
  let u' : ℝ × ℝ := (v.2 / d, -u.2 / d)
  let v' : ℝ × ℝ := (-v.1 / d, u.1 / d)
  let p' : ℝ × ℝ := lin2 u' v' (-p)
  let Φ : (ℝ × ℝ) → (ℝ × ℝ) := fun q => p' + lin2 u' v' q
  have hdet' : |u'.1 * v'.2 - u'.2 * v'.1| = 1 := by
    have h1 : u'.1 * v'.2 - u'.2 * v'.1 = 1 / d := by
      dsimp [u', v']; field_simp [hd0]; ring
    rw [h1, abs_div, abs_one, habsd, div_one]
  have hvol_Φ : ∀ s : Set (ℝ × ℝ), volume (Φ '' s) = volume s := by
    intro s
    rw [volume_aff_image, hdet', ENNReal.ofReal_one, one_mul]
  have hΦ_aff : ∀ q : ℝ × ℝ, Φ (p + lin2 u v q) = q := by
    intro ⟨s, t⟩
    ext <;> dsimp [Φ, p', lin2, u', v'] <;> field_simp [hd0] <;> ring
  have hΦ_P : Φ '' parallelogram p u v = unitSq := by
    rw [parallelogram_eq_image, ← Set.image_comp]
    have : Φ ∘ (fun q => p + lin2 u v q) = id := funext hΦ_aff
    rw [this, Set.image_id]
  have hΦ_hull : ∀ s : Set (ℝ × ℝ), Φ '' convexHull ℝ s = convexHull ℝ (Φ '' s) := by
    intro s
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hsub : s ⊆ Φ ⁻¹' convexHull ℝ (Φ '' s) := fun y hy => subset_convexHull ℝ _ ⟨y, hy, rfl⟩
      have hconv_pre : Convex ℝ (Φ ⁻¹' convexHull ℝ (Φ '' s)) := by
        intro y hy z hz α β hα hβ hαβ
        have hlin : Φ (α • y + β • z) = α • Φ y + β • Φ z := by
          have hp1 : α * p'.1 + β * p'.1 = p'.1 := by rw [← add_mul, hαβ, one_mul]
          have hp2 : α * p'.2 + β * p'.2 = p'.2 := by rw [← add_mul, hαβ, one_mul]
          ext <;> dsimp [Φ, lin2] <;> linarith [hp1, hp2]
        change Φ (α • y + β • z) ∈ convexHull ℝ (Φ '' s)
        rw [hlin]
        exact (convex_convexHull ℝ _) hy hz hα hβ hαβ
      exact convexHull_min hsub hconv_pre hx
    · refine convexHull_min (image_mono (subset_convexHull ℝ s)) (convex_aff_image (convex_convexHull ℝ s) p' u' v')
  have hΦ_T : Φ '' triangle a b c = triangle (Φ a) (Φ b) (Φ c) := by
    rw [triangle, hΦ_hull, triangle]; simp [Set.image_insert_eq]
  have hvol_T' : volume (triangle (Φ a) (Φ b) (Φ c)) = 1 := by
    rw [← hΦ_T, hvol_Φ, hT]
  have hvol_K' : volume (convexHull ℝ (unitSq ∪ triangle (Φ a) (Φ b) (Φ c))) =
      volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c)) := by
    rw [← hΦ_P, ← hΦ_T, ← Set.image_union, ← hΦ_hull, hvol_Φ]
  rw [← hvol_K']
  exact unitSq_lower_bound (Φ a) (Φ b) (Φ c) hvol_T'

/-- Sharpness: the unit square `[0, 1]²` and the right triangle `(0, 0), (√2, 0), (0, √2)`
both have area `1` and their union has convex hull of area `√2`. -/
lemma attainment :
    ∃ (p u v a b c : ℝ × ℝ),
      volume (parallelogram p u v) = 1 ∧
      volume (triangle a b c) = 1 ∧
      (volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal = Real.sqrt 2 := by
  let s2 := Real.sqrt 2
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < s2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < s2 := by linarith
  refine ⟨(0, 0), (1, 0), (0, 1), (0, 0), (s2, 0), (0, s2), ?_, ?_, ?_⟩
  · rw [volume_parallelogram]; norm_num
  · rw [volume_triangle]
    have hdet : |(s2 - 0) * (s2 - 0) - ((0 : ℝ) - 0) * (0 - 0)| = 2 := by
      have : (s2 - 0) * (s2 - 0) - ((0 : ℝ) - 0) * (0 - 0) = s2 ^ 2 := by ring
      rw [this, hs2_sq]; norm_num
    rw [hdet]; norm_num
  · apply le_antisymm
    · let Kstar : Set (ℝ × ℝ) :=
        {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (s2 - 1) * q.1 + q.2 ≤ s2 ∧ q.1 + (s2 - 1) * q.2 ≤ s2}
      have hKstar_conv : Convex ℝ Kstar := by
        intro x hx y hy α β hα hβ hαβ
        refine ⟨?_, ?_, ?_, ?_⟩
        · change 0 ≤ α * x.1 + β * y.1; nlinarith [hx.1, hy.1]
        · change 0 ≤ α * x.2 + β * y.2; nlinarith [hx.2.1, hy.2.1]
        · change (s2 - 1) * (α * x.1 + β * y.1) + (α * x.2 + β * y.2) ≤ s2
          nlinarith [hx.2.2.1, hy.2.2.1]
        · change (α * x.1 + β * y.1) + (s2 - 1) * (α * x.2 + β * y.2) ≤ s2
          nlinarith [hx.2.2.2, hy.2.2.2]
      have hP_eq : parallelogram (0, 0) (1, 0) (0, 1) = unitSq := by
        rw [parallelogram_eq_image]; ext ⟨x, y⟩; simp [lin2, unitSq]
      have hsub : convexHull ℝ (parallelogram (0, 0) (1, 0) (0, 1) ∪ triangle (0, 0) (s2, 0) (0, s2)) ⊆ Kstar := by
        refine convexHull_min (union_subset ?_ ?_) hKstar_conv
        · rw [hP_eq]; rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
          exact ⟨hx0, hy0, by nlinarith, by nlinarith⟩
        · refine convexHull_min ?_ hKstar_conv
          rintro q (rfl | rfl | rfl)
          · exact ⟨le_rfl, le_rfl, by nlinarith, by nlinarith⟩
          · exact ⟨le_of_lt hs2_pos, le_rfl, by nlinarith, by nlinarith⟩
          · exact ⟨le_rfl, le_of_lt hs2_pos, by nlinarith, by nlinarith⟩
      let TR := triangle (1, 0) (1, 1) (s2, 0)
      let TT := triangle (0, 1) (1, 1) (0, s2)
      have hcov : Kstar ⊆ unitSq ∪ TR ∪ TT := by
        rintro ⟨x, y⟩ ⟨hx0, hy0, h1, h2⟩
        by_cases hx1 : x ≤ 1
        · by_cases hy1 : y ≤ 1
          · left; left; exact ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
          · right
            dsimp [TT]; rw [triangle_eq_image]
            refine ⟨(x, (y - 1) / (s2 - 1)), ⟨hx0, div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
            · have hpos : 0 < s2 - 1 := by linarith
              rw [← mul_le_mul_iff_left₀ hpos, add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
              dsimp at h1; linarith
            · ext <;> dsimp [lin2] <;> field_simp [show s2 - 1 ≠ 0 by linarith] <;> ring
        · left; right
          dsimp [TR]; rw [triangle_eq_image]
          refine ⟨(y, (x - 1) / (s2 - 1)), ⟨hy0, div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
          · have hpos : 0 < s2 - 1 := by linarith
            rw [← mul_le_mul_iff_left₀ hpos, add_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
            dsimp at h2; linarith
          · ext <;> dsimp [lin2] <;> field_simp [show s2 - 1 ≠ 0 by linarith] <;> ring
      have hvTR : volume TR = ENNReal.ofReal ((s2 - 1) / 2) := by
        rw [volume_triangle]; congr 1
        have : |((1 : ℝ) - 1) * (0 - 0) - ((1 : ℝ) - 0) * (s2 - 1)| = s2 - 1 := by
          rw [abs_of_nonpos (by linarith)]; ring
        rw [this]
      have hvTT : volume TT = ENNReal.ofReal ((s2 - 1) / 2) := by
        rw [volume_triangle]; congr 1
        have : |((1 : ℝ) - 0) * (s2 - 1) - ((1 : ℝ) - 1) * (0 - 0)| = s2 - 1 := by
          rw [abs_of_nonneg (by linarith)]; ring
        rw [this]
      have hvol_le : volume (convexHull ℝ (parallelogram (0, 0) (1, 0) (0, 1) ∪ triangle (0, 0) (s2, 0) (0, s2))) ≤
          ENNReal.ofReal s2 := by
        calc volume (convexHull ℝ (parallelogram (0, 0) (1, 0) (0, 1) ∪ triangle (0, 0) (s2, 0) (0, s2)))
            ≤ volume Kstar := measure_mono hsub
          _ ≤ volume (unitSq ∪ TR ∪ TT) := measure_mono hcov
          _ ≤ volume (unitSq ∪ TR) + volume TT := measure_union_le _ _
          _ ≤ volume unitSq + volume TR + volume TT := by gcongr; exact measure_union_le _ _
          _ = ENNReal.ofReal s2 := by
              rw [volume_unitSq, hvTR, hvTT, ← ENNReal.ofReal_one]
              rw [← ENNReal.ofReal_add zero_le_one (by linarith)]
              rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
              congr 1; ring
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rwa [ENNReal.toReal_ofReal (le_of_lt hs2_pos)] at this
    · exact general_lower_bound (0, 0) (1, 0) (0, 1) (0, 0) (s2, 0) (0, s2)
        (by rw [volume_parallelogram]; norm_num)
        (by
          rw [volume_triangle]
          have hdet : |(s2 - 0) * (s2 - 0) - ((0 : ℝ) - 0) * (0 - 0)| = 2 := by
            have : (s2 - 0) * (s2 - 0) - ((0 : ℝ) - 0) * (0 - 0) = s2 ^ 2 := by ring
            rw [this, hs2_sq]; norm_num
          rw [hdet]; norm_num)

theorem solution :
    IsLeast
      { r : ℝ | ∃ (p u v a b c : ℝ × ℝ),
        volume (parallelogram p u v) = 1 ∧
        volume (triangle a b c) = 1 ∧
        r = (volume (convexHull ℝ (parallelogram p u v ∪ triangle a b c))).toReal }
      (Real.sqrt 2) := by
  refine ⟨?_, ?_⟩
  · rcases attainment with ⟨p, u, v, a, b, c, hP, hT, hK⟩
    exact ⟨p, u, v, a, b, c, hP, hT, hK.symm⟩
  · rintro r ⟨p, u, v, a, b, c, hP, hT, rfl⟩
    exact general_lower_bound p u v a b c hP hT

end MO357041Proof

theorem OMA.solution : type_of% @OMA.S_mo_357041.main :=
  MO357041Proof.solution
