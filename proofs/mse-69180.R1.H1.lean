import OMAReductions.R_mse_69180_R1
import Mathlib

/-!
# A golden realization of the Perkel graph

Index the vertices by 19 times the layer plus the least nonnegative residue.
Use the graph distance from index zero. Fix that vertex at the origin, put
the six neighbors on distinct fivefold axes, and place the twenty farthest
vertices on a dodecahedron. Each remaining vertex lies on two lines through
its dodecahedral neighbors. Choose their directions independently to avoid
coincidences. The resulting coordinates are triples of pairs representing
a + bτ with a,b integers. Only these exact pairs enter the proof.

The geometry checks below certify all node and segment incidences. The
direction checks use twice each rotation matrix, so its columns have
squared length four, and an explicit index for each image of a red tip.
Everything finite is reduced in the kernel.
-/

open OMA.S_mse_69180

namespace Perkel
abbrev ZG := ℤ × ℤ
abbrev Vec := ZG × ZG × ZG

noncomputable def val (x : ZG) : ℝ := (x.1 : ℝ) + x.2 * tau
noncomputable def point (v : Vec) : Point := ![val v.1, val v.2.1, val v.2.2]
def add (x y : ZG) : ZG := (x.1 + y.1, x.2 + y.2)
def neg (x : ZG) : ZG := (-x.1,-x.2)
def sub (x y : ZG) : ZG := (x.1 - y.1, x.2 - y.2)
def mul (x y : ZG) : ZG :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)
def minus (x y : Vec) : Vec := (sub x.1 y.1, sub x.2.1 y.2.1, sub x.2.2 y.2.2)
def positive (x : ZG) : Bool :=
  let z := 2*x.1+x.2
  let w := 5*x.2*x.2
  if x.2 ≥ 0 then decide (z > 0 ∨ z*z < w) else decide (z > 0 ∧ w < z*z)

lemma val_add (x y : ZG) : val (add x y) = val x + val y := by
  simp [val, add]
  ring
lemma val_sub (x y : ZG) : val (sub x y) = val x - val y := by
  simp [val, sub]
  ring
lemma val_neg (x : ZG) : val (neg x) = -val x := by
  simp [val, neg]
  ring
lemma val_mul (x y : ZG) : val (mul x y) = val x * val y := by
  have ht : tau^2 = tau+1 := by
    unfold tau
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  simp only [val, mul, Int.cast_add, Int.cast_mul]
  linear_combination -(x.2:ℝ)*y.2 * ht
lemma point_minus (x y : Vec) : point (minus x y) = point x - point y := by
  funext i
  fin_cases i <;> simp [point,minus,val_sub]
lemma point_lattice (v : Vec) : inLattice (point v) := by
  intro i
  fin_cases i
  · exact ⟨v.1.1,v.1.2,rfl⟩
  · exact ⟨v.2.1.1,v.2.1.2,rfl⟩
  · exact ⟨v.2.2.1,v.2.2.2,rfl⟩

lemma val_injective : Function.Injective val := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [val,tau] at h
  by_cases hb : b = d
  · subst d
    have hh : (a:ℝ) = c := by linarith
    have ha : a = c := by exact_mod_cast hh
    subst c
    rfl
  have hi : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (p := 5) (by decide)
  exfalso
  apply hi.ne_rat ((2*((c:ℚ)-a)+d-b)/(b-d))
  push_cast
  have hn : (b:ℝ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb)
  rw [eq_div_iff hn]
  linarith

lemma point_injective : Function.Injective point := by
  intro x y h
  exact Prod.ext (val_injective (congrFun h 0))
    (Prod.ext (val_injective (congrFun h 1)) (val_injective (congrFun h 2)))

lemma positive_iff (x : ZG) : positive x = true ↔ 0 < val x := by
  obtain ⟨a,b⟩ := x
  let y : ℝ := (b:ℝ)*Real.sqrt 5
  let z : ℝ := 2*(a:ℝ)+b
  have hsq : 5*(b:ℝ)*b = y*y := by
    dsimp [y]
    linear_combination -(b:ℝ)^2 * Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hv : 0 < val (a,b) ↔ 0 < z + y := by
    simp only [val,tau,z,y]
    constructor <;> intro h <;> linarith
  rw [hv]
  simp only [positive,ge_iff_le]
  split
  · rename_i h
    have hb : (0:ℝ) ≤ b := by exact_mod_cast h
    have hy : 0 ≤ y := by unfold y; positivity
    rw [decide_eq_true_eq]
    have ht : (2*a+b > 0 ∨ (2*a+b)*(2*a+b)<5*b*b) ↔ (0 < z ∨ z*z < 5*(b:ℝ)*b) := by
      unfold z
      norm_cast
    rw [ht,hsq]
    by_cases hz : 0 < z
    · exact iff_of_true (Or.inl hz) (by linarith)
    have hh := sq_lt_sq₀ (show 0 ≤ -z by linarith) hy
    rw [neg_sq,sq,sq] at hh
    rw [or_iff_right hz,hh]
    constructor <;> intro h' <;> linarith
  · rename_i h
    have hb : (b:ℝ) < 0 := by exact_mod_cast lt_of_not_ge h
    have hy : y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb.le (Real.sqrt_nonneg _)
    rw [decide_eq_true_eq]
    have ht : (2*a+b > 0 ∧ 5*b*b<(2*a+b)*(2*a+b)) ↔ (0 < z ∧ 5*(b:ℝ)*b < z*z) := by
      unfold z
      norm_cast
    rw [ht,hsq]
    by_cases hz : 0 < z
    · have hh := sq_lt_sq₀ (show 0 ≤ -y by linarith) hz.le
      rw [neg_sq,sq,sq] at hh
      rw [and_iff_right hz,hh]
      constructor <;> intro h' <;> linarith
    exact iff_of_false (fun h' => hz h'.1) (by linarith)
end Perkel


namespace Perkel

private abbrev RP := Fin 3 → ℝ

private def realMinor (i j : Fin 3) (u v : RP) : ℝ :=
  u i * v j - u j * v i

private def realTriple (u v w : RP) : ℝ :=
  realMinor 1 2 u v * w 0 + realMinor 2 0 u v * w 1 + realMinor 0 1 u v * w 2

private theorem segment_param {a b x : RP} (hx : x ∈ segment ℝ a b) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ i, x i = a i + s * (b i - a i) := by
  rw [segment_eq_image'] at hx
  obtain ⟨s, hs, h⟩ := hx
  exact ⟨s, hs, fun i => (congrFun h i).symm⟩

private theorem segment_offset {a b c d x : RP}
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      c - a = fun i => s * (b - a) i - t * (d - c) i := by
  obtain ⟨s, hs, hxs⟩ := segment_param hx
  obtain ⟨t, ht, hxt⟩ := segment_param hy
  refine ⟨s, hs, t, ht, ?_⟩
  funext i
  simp only [Pi.sub_apply]
  linarith [hxs i, hxt i]

private theorem realMinor_left (i j : Fin 3) (u v : RP) (s t : ℝ) :
    realMinor i j (fun k => s * u k - t * v k) v = s * realMinor i j u v := by
  unfold realMinor
  ring

private theorem realMinor_right (i j : Fin 3) (u v : RP) (s t : ℝ) :
    realMinor i j (fun k => s * u k - t * v k) u = t * realMinor i j u v := by
  unfold realMinor
  ring

private theorem prod_param_nonpos {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (m : ℝ) :
    (s * m) * (s * m - m) ≤ 0 := by
  calc
    (s * m) * (s * m - m) = (s * (s - 1)) * (m * m) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hs.1 (sub_nonpos.mpr hs.2)) (mul_self_nonneg m)

private theorem no_inter_triple {a b c d x : RP}
    (h : realTriple (b - a) (d - c) (c - a) ≠ 0)
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) : False := by
  obtain ⟨s, _, t, _, hw⟩ := segment_offset hx hy
  apply h
  rw [hw]
  unfold realTriple realMinor
  ring

private theorem no_inter_left {a b c d x : RP} (i j : Fin 3)
    (h : 0 < realMinor i j (c - a) (d - c) *
      (realMinor i j (c - a) (d - c) - realMinor i j (b - a) (d - c)))
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) : False := by
  obtain ⟨s, hs, t, _, hw⟩ := segment_offset hx hy
  have hn : realMinor i j (c - a) (d - c) = s * realMinor i j (b - a) (d - c) :=
    (congrArg (fun w => realMinor i j w (d - c)) hw).trans (realMinor_left i j _ _ s t)
  rw [hn] at h
  exact (not_lt_of_ge (prod_param_nonpos hs _)) h

private theorem no_inter_right {a b c d x : RP} (i j : Fin 3)
    (h : 0 < realMinor i j (c - a) (b - a) *
      (realMinor i j (c - a) (b - a) - realMinor i j (b - a) (d - c)))
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) : False := by
  obtain ⟨s, _, t, ht, hw⟩ := segment_offset hx hy
  have hn : realMinor i j (c - a) (b - a) = t * realMinor i j (b - a) (d - c) :=
    (congrArg (fun w => realMinor i j w (b - a)) hw).trans (realMinor_right i j _ _ s t)
  rw [hn] at h
  exact (not_lt_of_ge (prod_param_nonpos ht _)) h

private theorem coord_between {a b x : RP} (i : Fin 3) (hx : x ∈ segment ℝ a b) :
    min (a i) (b i) ≤ x i ∧ x i ≤ max (a i) (b i) := by
  obtain ⟨s, hs, h⟩ := segment_param hx
  rw [h i]
  constructor
  · have ha := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (min_le_left (a i) (b i)))
    have hb := mul_nonneg hs.1 (sub_nonneg.mpr (min_le_right (a i) (b i)))
    nlinarith only [ha, hb]
  · have ha := mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr (le_max_left (a i) (b i)))
    have hb := mul_nonneg hs.1 (sub_nonneg.mpr (le_max_right (a i) (b i)))
    nlinarith only [ha, hb]

private theorem no_inter_coord {a b c d x : RP} (i : Fin 3)
    (h : max (a i) (b i) < min (c i) (d i))
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) : False :=
  not_lt_of_ge ((coord_between i hy).1.trans (coord_between i hx).2) h

private theorem not_mem_minor {a b c : RP} (i j : Fin 3)
    (h : realMinor i j (c - a) (b - a) ≠ 0) : c ∉ segment ℝ a b := by
  intro hc
  obtain ⟨s, _, hs⟩ := segment_param hc
  have hw : c - a = fun k => s * (b - a) k := by
    funext k
    simp only [Pi.sub_apply]
    rw [hs k]
    ring
  apply h
  rw [hw]
  unfold realMinor
  ring

private theorem not_mem_coord {a b c : RP} (i : Fin 3)
    (h : 0 < (c i - a i) * (c i - b i)) : c ∉ segment ℝ a b := by
  intro hc
  obtain ⟨s, hs, hsx⟩ := segment_param hc
  have he : c i - a i = s * (b i - a i) := by rw [hsx i]; ring
  have hf : c i - b i = s * (b i - a i) - (b i - a i) := by rw [hsx i]; ring
  rw [he, hf] at h
  exact (not_lt_of_ge (prod_param_nonpos hs _)) h

private theorem inter_shared_minor {a b c x : RP} (i j : Fin 3)
    (h : realMinor i j (b - a) (c - a) ≠ 0)
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ a c) : x = a := by
  obtain ⟨s, _, hs⟩ := segment_param hx
  obtain ⟨t, _, ht⟩ := segment_param hy
  have hw : a - a = fun k => s * (b - a) k - t * (c - a) k := by
    funext k
    simp only [Pi.sub_apply]
    linarith [hs k, ht k]
  have hz : s * realMinor i j (b - a) (c - a) = 0 := calc
    _ = realMinor i j (fun k => s * (b - a) k - t * (c - a) k) (c - a) :=
      (realMinor_left i j _ _ s t).symm
    _ = _ := by rw [← hw]; simp [realMinor]
  have hs0 : s = 0 := (mul_eq_zero.mp hz).resolve_right h
  funext k
  simp [hs k, hs0]

private theorem inter_shared_opposite {a b c x : RP} (i : Fin 3)
    (h : (b i - a i) * (c i - a i) < 0)
    (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ a c) : x = a := by
  obtain ⟨s, hs, hsx⟩ := segment_param hx
  obtain ⟨t, ht, htx⟩ := segment_param hy
  have he : s * (b i - a i) = t * (c i - a i) := by linarith [hsx i, htx i]
  have hs0 : s = 0 := by
    by_contra hn
    have hneg : (s * (b i - a i)) * (c i - a i) < 0 := by
      rw [mul_assoc]
      exact mul_neg_of_pos_of_neg (lt_of_le_of_ne hs.1 (Ne.symm hn)) h
    rw [he, mul_assoc] at hneg
    exact (not_lt_of_ge (mul_nonneg ht.1 (mul_self_nonneg (c i - a i)))) hneg
  funext k
  simp [hsx k, hs0]

end Perkel

namespace Perkel

private def geomCross (u v : Vec) : Vec :=
  (sub (mul u.2.1 v.2.2) (mul u.2.2 v.2.1),
   sub (mul u.2.2 v.1) (mul u.1 v.2.2),
   sub (mul u.1 v.2.1) (mul u.2.1 v.1))

private def geomDot (u v : Vec) : ZG :=
  add (add (mul u.1 v.1) (mul u.2.1 v.2.1)) (mul u.2.2 v.2.2)

private def geomNonzero (a : ZG) : Bool := decide (a ≠ (0, 0))

private def geomSomeNonzero (v : Vec) : Bool :=
  geomNonzero v.1 || geomNonzero v.2.1 || geomNonzero v.2.2

private def geomOutside (x y : ZG) : Bool := positive (mul x (sub x y))

private def geomParamOutside (x y : Vec) : Bool :=
  geomOutside x.1 y.1 || geomOutside x.2.1 y.2.1 || geomOutside x.2.2 y.2.2

private def geomBefore (a b c d : ZG) : Bool :=
  positive (sub c a) && positive (sub c b) && positive (sub d a) && positive (sub d b)

private def geomBeforeCoord (a b c d : Vec) : Bool :=
  geomBefore a.1 b.1 c.1 d.1 || geomBefore a.2.1 b.2.1 c.2.1 d.2.1 ||
    geomBefore a.2.2 b.2.2 c.2.2 d.2.2

/-- Sufficient test for disjoint closed segments. -/
def apart (a b c d : Vec) : Bool :=
  let u := minus b a
  let v := minus d c
  let w := minus c a
  let normal := geomCross u v
  geomNonzero (geomDot normal w) || geomParamOutside (geomCross w v) normal ||
    geomParamOutside (geomCross w u) normal || geomBeforeCoord a b c d || geomBeforeCoord c d a b

private def geomSameSign (x y : ZG) : Bool := positive (mul x y)

/-- Sufficient test that the third point misses the closed segment. -/
def off (a b c : Vec) : Bool :=
  let w := minus c a
  let z := minus c b
  geomSomeNonzero (geomCross w (minus b a)) ||
    geomSameSign w.1 z.1 || geomSameSign w.2.1 z.2.1 || geomSameSign w.2.2 z.2.2

private def geomOpposite (x y : ZG) : Bool := positive (neg (mul x y))

/-- Sufficient test that two closed segments with a common endpoint only meet there. -/
def adjacentOK (a b c : Vec) : Bool :=
  let u := minus b a
  let v := minus c a
  geomSomeNonzero (geomCross u v) ||
    geomOpposite u.1 v.1 || geomOpposite u.2.1 v.2.1 || geomOpposite u.2.2 v.2.2

end Perkel

namespace Perkel

private theorem geomNonzero_iff {x : ZG} : geomNonzero x = true ↔ val x ≠ 0 := by
  have hz : val (0, 0) = 0 := by simp [val]
  rw [geomNonzero, decide_eq_true_eq, ← hz]
  exact not_congr val_injective.eq_iff.symm

private theorem val_cross₀ (u v : Vec) :
    val (geomCross u v).1 = realMinor 1 2 (point u) (point v) := by
  simp [geomCross, realMinor, point, val_sub, val_mul]

private theorem val_cross₁ (u v : Vec) :
    val (geomCross u v).2.1 = realMinor 2 0 (point u) (point v) := by
  simp [geomCross, realMinor, point, val_sub, val_mul]

private theorem val_cross₂ (u v : Vec) :
    val (geomCross u v).2.2 = realMinor 0 1 (point u) (point v) := by
  simp [geomCross, realMinor, point, val_sub, val_mul]

private theorem val_triple (u v w : Vec) :
    val (geomDot (geomCross u v) w) = realTriple (point u) (point v) (point w) := by
  simp only [geomDot, val_add, val_mul, val_cross₀, val_cross₁, val_cross₂, realTriple]
  rfl

private theorem geomSomeNonzero_sound {u v : Vec} (h : geomSomeNonzero (geomCross u v) = true) :
    ∃ i j, realMinor i j (point u) (point v) ≠ 0 := by
  simp only [geomSomeNonzero, Bool.or_eq_true, geomNonzero_iff,
    val_cross₀, val_cross₁, val_cross₂] at h
  rcases h with (h | h) | h
  · exact ⟨1, 2, h⟩
  · exact ⟨2, 0, h⟩
  · exact ⟨0, 1, h⟩

private theorem geomOutside_iff {x y : ZG} :
    geomOutside x y = true ↔ 0 < val x * (val x - val y) := by
  rw [geomOutside, positive_iff, val_mul, val_sub]

private theorem geomParamOutside_sound {u v a b : Vec}
    (h : geomParamOutside (geomCross u v) (geomCross a b) = true) :
    ∃ i j, 0 < realMinor i j (point u) (point v) *
      (realMinor i j (point u) (point v) - realMinor i j (point a) (point b)) := by
  simp only [geomParamOutside, Bool.or_eq_true, geomOutside_iff,
    val_cross₀, val_cross₁, val_cross₂] at h
  rcases h with (h | h) | h
  · exact ⟨1, 2, h⟩
  · exact ⟨2, 0, h⟩
  · exact ⟨0, 1, h⟩

private theorem geom_positive_sub {x y : ZG} :
    positive (sub x y) = true ↔ val y < val x := by
  rw [positive_iff, val_sub, sub_pos]

private theorem geomBefore_sound {a b c d : ZG} (h : geomBefore a b c d = true) :
    max (val a) (val b) < min (val c) (val d) := by
  simp only [geomBefore, Bool.and_eq_true, geom_positive_sub] at h
  rcases h with ⟨⟨⟨hac, hbc⟩, had⟩, hbd⟩
  exact lt_min (max_lt hac hbc) (max_lt had hbd)

private theorem geomBeforeCoord_sound {a b c d : Vec} (h : geomBeforeCoord a b c d = true) :
    ∃ i, max (point a i) (point b i) < min (point c i) (point d i) := by
  simp only [geomBeforeCoord, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact ⟨0, geomBefore_sound h⟩
  · exact ⟨1, geomBefore_sound h⟩
  · exact ⟨2, geomBefore_sound h⟩

theorem apart_sound {a b c d : Vec} (h : apart a b c d = true) :
    Disjoint (segment ℝ (point a) (point b)) (segment ℝ (point c) (point d)) := by
  refine Set.disjoint_left.2 fun x hx hy => ?_
  simp only [apart, Bool.or_eq_true] at h
  rcases h with (((h | h) | h) | h) | h
  · have hn := geomNonzero_iff.mp h
    rw [val_triple, point_minus, point_minus, point_minus] at hn
    exact no_inter_triple hn hx hy
  · obtain ⟨i, j, hn⟩ := geomParamOutside_sound h
    simp only [point_minus] at hn
    exact no_inter_left i j hn hx hy
  · obtain ⟨i, j, hn⟩ := geomParamOutside_sound h
    simp only [point_minus] at hn
    exact no_inter_right i j hn hx hy
  · obtain ⟨i, hn⟩ := geomBeforeCoord_sound h
    exact no_inter_coord i hn hx hy
  · obtain ⟨i, hn⟩ := geomBeforeCoord_sound h
    exact no_inter_coord i hn hy hx

private theorem geomSameSign_sound {x y : ZG} (h : geomSameSign x y = true) :
    0 < val x * val y := by
  simpa only [geomSameSign, positive_iff, val_mul] using h

theorem off_sound {a b c : Vec} (h : off a b c = true) :
    point c ∉ segment ℝ (point a) (point b) := by
  simp only [off, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨i, j, hn⟩ := geomSomeNonzero_sound h
    simp only [point_minus] at hn
    exact not_mem_minor i j hn
  · have hn : 0 < point (minus c a) 0 * point (minus c b) 0 := geomSameSign_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact not_mem_coord 0 hn
  · have hn : 0 < point (minus c a) 1 * point (minus c b) 1 := geomSameSign_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact not_mem_coord 1 hn
  · have hn : 0 < point (minus c a) 2 * point (minus c b) 2 := geomSameSign_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact not_mem_coord 2 hn

private theorem geomOpposite_sound {x y : ZG} (h : geomOpposite x y = true) :
    val x * val y < 0 := by
  simpa only [geomOpposite, positive_iff, val_neg, val_mul, neg_pos] using h

theorem adjacent_sound {a b c : Vec} (h : adjacentOK a b c = true) {x : Fin 3 → ℝ}
    (hx : x ∈ segment ℝ (point a) (point b)) (hy : x ∈ segment ℝ (point a) (point c)) :
    x = point a := by
  simp only [adjacentOK, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · obtain ⟨i, j, hn⟩ := geomSomeNonzero_sound h
    simp only [point_minus] at hn
    exact inter_shared_minor i j hn hx hy
  · have hn : point (minus b a) 0 * point (minus c a) 0 < 0 := geomOpposite_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact inter_shared_opposite 0 hn hx hy
  · have hn : point (minus b a) 1 * point (minus c a) 1 < 0 := geomOpposite_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact inter_shared_opposite 1 hn hx hy
  · have hn : point (minus b a) 2 * point (minus c a) 2 < 0 := geomOpposite_sound h
    simp only [point_minus, Pi.sub_apply] at hn
    exact inter_shared_opposite 2 hn hx hy

end Perkel

namespace Perkel

private def graphVec (a b c d e f : ℤ) : Vec := ((a,b),(c,d),(e,f))

def nodes : List Vec := [
  graphVec 0 0 0 0 0 0,
  graphVec 1 (-1) 1 (-1) (-1) 1,
  graphVec (-2) 0 (-1) 1 0 (-1),
  graphVec 1 (-1) (-2) 2 3 (-2),
  graphVec 1 (-2) 2 (-2) 0 (-1),
  graphVec 2 (-2) 0 (-1) (-3) 0,
  graphVec 2 (-2) 2 (-1) (-1) 2,
  graphVec (-2) 1 1 0 0 0,
  graphVec (-1) 1 1 (-1) 1 (-1),
  graphVec 0 (-1) 0 0 1 (-1),
  graphVec 0 1 0 1 0 (-1),
  graphVec 1 0 0 0 2 (-1),
  graphVec 0 0 2 (-1) (-1) 0,
  graphVec 0 0 (-4) 2 0 0,
  graphVec (-1) 1 (-4) 2 (-1) 0,
  graphVec (-2) 1 (-5) 2 0 0,
  graphVec 0 2 (-2) 1 (-1) 0,
  graphVec 0 0 3 (-2) 1 (-1),
  graphVec 1 (-1) 1 (-1) 1 (-1),
  graphVec (-2) 1 0 0 (-3) 1,
  graphVec (-2) 1 1 (-1) 3 (-2),
  graphVec 0 0 0 (-1) (-1) 0,
  graphVec (-1) 0 0 0 2 (-1),
  graphVec (-3) 1 (-1) 0 (-2) 1,
  graphVec (-1) 0 0 0 0 (-1),
  graphVec (-2) 1 (-1) 0 0 0,
  graphVec 1 0 0 0 0 (-1),
  graphVec 0 (-1) (-1) 0 2 0,
  graphVec 3 (-3) 0 0 (-1) 0,
  graphVec 2 (-2) (-2) 1 1 (-2),
  graphVec 0 0 2 (-1) 1 0,
  graphVec 2 (-1) 1 0 0 0,
  graphVec 1 0 0 0 (-2) 1,
  graphVec 1 (-1) (-1) 1 1 (-1),
  graphVec (-1) 1 2 (-2) (-1) 0,
  graphVec 4 (-2) (-2) 1 1 0,
  graphVec 1 (-1) (-3) 2 (-2) 1,
  graphVec (-1) 1 1 (-1) (-1) 1,
  graphVec (-2) 1 1 (-1) (-1) 0,
  graphVec 0 0 (-1) 0 3 (-3),
  graphVec 2 0 (-1) 1 0 1,
  graphVec (-1) 1 0 0 1 0,
  graphVec 0 0 (-2) 1 (-1) 0,
  graphVec 0 (-1) (-1) 0 0 0,
  graphVec 0 0 (-2) 1 1 0,
  graphVec (-1) 1 (-1) 1 (-1) 1,
  graphVec (-1) 1 (-1) 1 1 (-1),
  graphVec 4 (-3) 3 (-2) (-4) 2,
  graphVec (-1) 0 0 0 (-2) 1,
  graphVec 0 0 0 (-1) 1 0,
  graphVec 2 (-1) (-1) 2 (-2) 0,
  graphVec 2 (-1) (-1) 0 0 0,
  graphVec 0 0 1 0 (-3) 1,
  graphVec 0 (-1) 1 0 0 0,
  graphVec 3 (-2) 1 (-1) 0 0,
  graphVec 2 (-2) 2 (-1) 1 (-2),
  graphVec 1 (-1) (-1) 1 (-1) 1
]

private def graphStruts0 : List (Vec × Vec) := [
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec 0 0 0 (-1) (-1) 0),
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec (-1) 0 0 0 0 (-1)),
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec 1 0 0 0 0 (-1)),
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec 0 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec 0 0 0 0 0 0) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec (-1) 0 0 0 2 (-1)),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec (-2) 1 (-1) 0 0 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec 0 (-1) (-1) 0 2 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) (-1) 1) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec (-3) 1 (-1) 0 (-2) 1),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec 1 0 0 0 0 (-1)),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec 3 (-3) 0 0 (-1) 0),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec (-2) 0 (-1) 1 0 (-1)) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec (-1) 0 0 0 0 (-1)),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec 0 (-1) (-1) 0 2 0),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec 2 (-2) (-2) 1 1 (-2)),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec 0 0 1 0 (-3) 1),
  Prod.mk (graphVec 1 (-1) (-2) 2 3 (-2)) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec (-2) 1 (-1) 0 0 0),
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec 3 (-3) 0 0 (-1) 0),
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec 0 0 2 (-1) 1 0),
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec 4 (-3) 3 (-2) (-4) 2)
]

private def graphStruts1 : List (Vec × Vec) := [
  Prod.mk (graphVec 1 (-2) 2 (-2) 0 (-1)) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec 1 0 0 0 0 (-1)),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec 2 (-2) (-2) 1 1 (-2)),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec 2 (-1) 1 0 0 0),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec 0 0 (-1) 0 3 (-3)),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec 2 (-2) 0 (-1) (-3) 0) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 0 (-1) (-1) 0 2 0),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 0 0 2 (-1) 1 0),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 1 0 0 0 (-2) 1),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec 2 (-2) 2 (-1) (-1) 2) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec 3 (-3) 0 0 (-1) 0),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec 2 (-1) 1 0 0 0),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec 1 (-1) (-1) 1 1 (-1)),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec (-2) 1 1 0 0 0) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec 2 (-2) (-2) 1 1 (-2)),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec 1 0 0 0 (-2) 1),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec (-1) 1 2 (-2) (-1) 0),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec (-1) 1 1 (-1) 1 (-1)) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 0 0 2 (-1) 1 0),
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 1 (-1) (-1) 1 1 (-1)),
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 4 (-2) (-2) 1 1 0),
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 0 0 (-1) 0 3 (-3))
]

private def graphStruts2 : List (Vec × Vec) := [
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 0 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 0 (-1) 0 0 1 (-1)) (graphVec 0 0 1 0 (-3) 1),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec 2 (-1) 1 0 0 0),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec (-1) 1 2 (-2) (-1) 0),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec 1 (-1) (-3) 2 (-2) 1),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec 0 1 0 1 0 (-1)) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec 1 0 0 0 (-2) 1),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec 4 (-2) (-2) 1 1 0),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec (-1) 1 1 (-1) (-1) 1),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec 1 0 0 0 2 (-1)) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec (-2) 1 0 0 (-3) 1),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec 1 (-1) (-1) 1 1 (-1)),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec 1 (-1) (-3) 2 (-2) 1),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec 0 0 2 (-1) (-1) 0) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec (-2) 1 1 (-1) 3 (-2)),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec (-1) 1 2 (-2) (-1) 0),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec (-1) 1 1 (-1) (-1) 1),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec 0 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec 4 (-3) 3 (-2) (-4) 2),
  Prod.mk (graphVec 0 0 (-4) 2 0 0) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec (-2) 1 0 0 (-3) 1),
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec 0 0 0 (-1) (-1) 0),
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec 4 (-2) (-2) 1 1 0)
]

private def graphStruts3 : List (Vec × Vec) := [
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec (-1) 1 (-4) 2 (-1) 0) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec (-2) 1 1 (-1) 3 (-2)),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec (-1) 0 0 0 2 (-1)),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec 1 (-1) (-3) 2 (-2) 1),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec 0 0 (-1) 0 3 (-3)),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec (-2) 1 (-5) 2 0 0) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec 0 0 0 (-1) (-1) 0),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec (-3) 1 (-1) 0 (-2) 1),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec (-1) 1 1 (-1) (-1) 1),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec 0 2 (-2) 1 (-1) 0) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec (-2) 1 0 0 (-3) 1),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec (-1) 0 0 0 2 (-1)),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec (-1) 0 0 0 0 (-1)),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec 4 (-3) 3 (-2) (-4) 2),
  Prod.mk (graphVec 0 0 3 (-2) 1 (-1)) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec (-2) 1 1 (-1) 3 (-2)),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec (-3) 1 (-1) 0 (-2) 1),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec (-2) 1 (-1) 0 0 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec 1 (-1) 1 (-1) 1 (-1)) (graphVec 0 0 1 0 (-3) 1),
  Prod.mk (graphVec (-2) 1 0 0 (-3) 1) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec (-2) 1 0 0 (-3) 1) (graphVec 0 0 1 0 (-3) 1)
]

private def graphStruts4 : List (Vec × Vec) := [
  Prod.mk (graphVec (-2) 1 0 0 (-3) 1) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec (-2) 1 1 (-1) 3 (-2)) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec (-2) 1 1 (-1) 3 (-2)) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec (-2) 1 1 (-1) 3 (-2)) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec 0 0 0 (-1) (-1) 0) (graphVec 4 (-3) 3 (-2) (-4) 2),
  Prod.mk (graphVec 0 0 0 (-1) (-1) 0) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec 0 0 0 (-1) (-1) 0) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec (-1) 0 0 0 2 (-1)) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec (-1) 0 0 0 2 (-1)) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec (-1) 0 0 0 2 (-1)) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec (-3) 1 (-1) 0 (-2) 1) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec (-3) 1 (-1) 0 (-2) 1) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec (-3) 1 (-1) 0 (-2) 1) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec (-1) 0 0 0 0 (-1)) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec (-1) 0 0 0 0 (-1)) (graphVec 0 0 (-1) 0 3 (-3)),
  Prod.mk (graphVec (-1) 0 0 0 0 (-1)) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec (-2) 1 (-1) 0 0 0) (graphVec 0 0 (-1) 0 3 (-3)),
  Prod.mk (graphVec (-2) 1 (-1) 0 0 0) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec (-2) 1 (-1) 0 0 0) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 1 0 0 0 0 (-1)) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec 1 0 0 0 0 (-1)) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec 1 0 0 0 0 (-1)) (graphVec 0 0 1 0 (-3) 1),
  Prod.mk (graphVec 0 (-1) (-1) 0 2 0) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec 0 (-1) (-1) 0 2 0) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec 0 (-1) (-1) 0 2 0) (graphVec 0 (-1) 1 0 0 0),
  Prod.mk (graphVec 3 (-3) 0 0 (-1) 0) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec 3 (-3) 0 0 (-1) 0) (graphVec 0 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 3 (-3) 0 0 (-1) 0) (graphVec 3 (-2) 1 (-1) 0 0),
  Prod.mk (graphVec 2 (-2) (-2) 1 1 (-2)) (graphVec 0 (-1) (-1) 0 0 0)
]

private def graphStruts5 : List (Vec × Vec) := [
  Prod.mk (graphVec 2 (-2) (-2) 1 1 (-2)) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec 2 (-2) (-2) 1 1 (-2)) (graphVec 2 (-2) 2 (-1) 1 (-2)),
  Prod.mk (graphVec 0 0 2 (-1) 1 0) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec 0 0 2 (-1) 1 0) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec 0 0 2 (-1) 1 0) (graphVec 1 (-1) (-1) 1 (-1) 1),
  Prod.mk (graphVec 2 (-1) 1 0 0 0) (graphVec (-2) 1 1 (-1) (-1) 0),
  Prod.mk (graphVec 2 (-1) 1 0 0 0) (graphVec (-1) 1 (-1) 1 (-1) 1),
  Prod.mk (graphVec 2 (-1) 1 0 0 0) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec 1 0 0 0 (-2) 1) (graphVec 0 0 (-1) 0 3 (-3)),
  Prod.mk (graphVec 1 0 0 0 (-2) 1) (graphVec (-1) 1 (-1) 1 1 (-1)),
  Prod.mk (graphVec 1 0 0 0 (-2) 1) (graphVec 4 (-3) 3 (-2) (-4) 2),
  Prod.mk (graphVec 1 (-1) (-1) 1 1 (-1)) (graphVec 2 0 (-1) 1 0 1),
  Prod.mk (graphVec 1 (-1) (-1) 1 1 (-1)) (graphVec 4 (-3) 3 (-2) (-4) 2),
  Prod.mk (graphVec 1 (-1) (-1) 1 1 (-1)) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec (-1) 1 2 (-2) (-1) 0) (graphVec (-1) 1 0 0 1 0),
  Prod.mk (graphVec (-1) 1 2 (-2) (-1) 0) (graphVec (-1) 0 0 0 (-2) 1),
  Prod.mk (graphVec (-1) 1 2 (-2) (-1) 0) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec 4 (-2) (-2) 1 1 0) (graphVec 0 0 (-2) 1 (-1) 0),
  Prod.mk (graphVec 4 (-2) (-2) 1 1 0) (graphVec 0 0 0 (-1) 1 0),
  Prod.mk (graphVec 4 (-2) (-2) 1 1 0) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec 1 (-1) (-3) 2 (-2) 1) (graphVec 0 (-1) (-1) 0 0 0),
  Prod.mk (graphVec 1 (-1) (-3) 2 (-2) 1) (graphVec 2 (-1) (-1) 2 (-2) 0),
  Prod.mk (graphVec 1 (-1) (-3) 2 (-2) 1) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec (-1) 1 1 (-1) (-1) 1) (graphVec 0 0 (-2) 1 1 0),
  Prod.mk (graphVec (-1) 1 1 (-1) (-1) 1) (graphVec 2 (-1) (-1) 0 0 0),
  Prod.mk (graphVec (-1) 1 1 (-1) (-1) 1) (graphVec 0 0 1 0 (-3) 1)
]

def struts : List (Vec × Vec) := graphStruts0 ++ graphStruts1 ++ graphStruts2 ++ graphStruts3 ++ graphStruts4 ++ graphStruts5

def checkInjective : Bool := decide nodes.Nodup

def checkNode (e : Vec × Vec) (w : Vec) : Bool :=
  if w = e.1 ∨ w = e.2 then true else off e.1 e.2 w

def checkNodes : Bool := struts.all (fun e => nodes.all (checkNode e))

def checkPair (e f : Vec × Vec) : Bool :=
  if e.1 = f.1 then adjacentOK e.1 e.2 f.2
  else if e.1 = f.2 then adjacentOK e.1 e.2 f.1
  else if e.2 = f.1 then adjacentOK e.2 e.1 f.2
  else if e.2 = f.2 then adjacentOK e.2 e.1 f.1
  else apart e.1 e.2 f.1 f.2

def checkPairs : List (Vec × Vec) → Bool
  | [] => true
  | e :: es => es.all (checkPair e) && checkPairs es

def checkStruts : Bool := checkPairs struts

end Perkel

namespace Perkel

private theorem nodes_length : nodes.length = 57 := rfl

private def vertexIndex (w : Vertex) : Fin nodes.length :=
  ⟨w.1.val * 19 + w.2.val, by
    rw [nodes_length]
    have := w.1.isLt
    have := ZMod.val_lt w.2
    omega⟩

private def coord (w : Vertex) : Vec := nodes.get (vertexIndex w)

private theorem coord_mem (w : Vertex) : coord w ∈ nodes := nodes.get_mem _

private theorem vertexIndex_injective : Function.Injective vertexIndex := by
  intro u v huv
  have h : u.1.val * 19 + u.2.val = v.1.val * 19 + v.2.val := congrArg Fin.val huv
  have := ZMod.val_lt u.2
  have := ZMod.val_lt v.2
  exact Prod.ext (Fin.ext (by omega)) (ZMod.val_injective 19 (by omega))

private theorem coord_injective (h : checkInjective = true) : Function.Injective coord := by
  have hn : nodes.Nodup := of_decide_eq_true h
  exact hn.injective_get.comp vertexIndex_injective

local instance : DecidableRel edge := fun u v => by
  unfold edge
  infer_instance

private def graphEdges : List (ℕ × ℕ) := [
  (0, 21), (0, 24), (0, 26), (0, 43), (0, 49), (0, 53), (1, 22), (1, 25), (1, 27),
  (1, 44), (1, 50), (1, 54), (2, 23), (2, 26), (2, 28), (2, 45), (2, 51), (2, 55),
  (3, 24), (3, 27), (3, 29), (3, 46), (3, 52), (3, 56), (4, 25), (4, 28), (4, 30),
  (4, 38), (4, 47), (4, 53), (5, 26), (5, 29), (5, 31), (5, 39), (5, 48), (5, 54),
  (6, 27), (6, 30), (6, 32), (6, 40), (6, 49), (6, 55), (7, 28), (7, 31), (7, 33),
  (7, 41), (7, 50), (7, 56), (8, 29), (8, 32), (8, 34), (8, 38), (8, 42), (8, 51),
  (9, 30), (9, 33), (9, 35), (9, 39), (9, 43), (9, 52), (10, 31), (10, 34), (10, 36),
  (10, 40), (10, 44), (10, 53), (11, 32), (11, 35), (11, 37), (11, 41), (11, 45), (11, 54),
  (12, 19), (12, 33), (12, 36), (12, 42), (12, 46), (12, 55), (13, 20), (13, 34), (13, 37),
  (13, 43), (13, 47), (13, 56), (14, 19), (14, 21), (14, 35), (14, 38), (14, 44), (14, 48),
  (15, 20), (15, 22), (15, 36), (15, 39), (15, 45), (15, 49), (16, 21), (16, 23), (16, 37),
  (16, 40), (16, 46), (16, 50), (17, 19), (17, 22), (17, 24), (17, 41), (17, 47), (17, 51),
  (18, 20), (18, 23), (18, 25), (18, 42), (18, 48), (18, 52), (19, 45), (19, 52), (19, 53),
  (20, 46), (20, 53), (20, 54), (21, 47), (21, 54), (21, 55), (22, 48), (22, 55), (22, 56),
  (23, 38), (23, 49), (23, 56), (24, 38), (24, 39), (24, 50), (25, 39), (25, 40), (25, 51),
  (26, 40), (26, 41), (26, 52), (27, 41), (27, 42), (27, 53), (28, 42), (28, 43), (28, 54),
  (29, 43), (29, 44), (29, 55), (30, 44), (30, 45), (30, 56), (31, 38), (31, 45), (31, 46),
  (32, 39), (32, 46), (32, 47), (33, 40), (33, 47), (33, 48), (34, 41), (34, 48), (34, 49),
  (35, 42), (35, 49), (35, 50), (36, 43), (36, 50), (36, 51), (37, 44), (37, 51), (37, 52)
]

private def indexedCoord (i : ℕ) : Vec := nodes[i]!

private theorem indexedCoord_index (u : Vertex) : indexedCoord (vertexIndex u).val = coord u := by
  unfold indexedCoord coord
  rw [getElem!_pos nodes _ (vertexIndex u).isLt]
  rfl

private theorem struts_eq : struts = graphEdges.map (fun e => (indexedCoord e.1, indexedCoord e.2)) := by
  decide +kernel

private def indexedStrut (u v : Vertex) : Prop :=
  edge u v → ((vertexIndex u).val, (vertexIndex v).val) ∈ graphEdges

local instance (u v : Vertex) : Decidable (indexedStrut u v) := by
  unfold indexedStrut
  infer_instance

local instance (u : Vertex) : Decidable (∀ v : Vertex, indexedStrut u v) :=
  Fintype.decidableForallFintype

local instance : Decidable (∀ u v : Vertex, indexedStrut u v) := Fintype.decidableForallFintype

private theorem graphEdges_correct : ∀ u v : Vertex, indexedStrut u v := by
  decide +kernel

private theorem strut_mem_all (u v : Vertex) (h : edge u v) : (coord u, coord v) ∈ struts := by
  rw [struts_eq]
  exact List.mem_map.mpr ⟨_, graphEdges_correct u v h,
    Prod.ext (indexedCoord_index u) (indexedCoord_index v)⟩

private def pairSafe (e f : Vec × Vec) : Prop :=
  ∀ x, x ∈ segment ℝ (point e.1) (point e.2) → x ∈ segment ℝ (point f.1) (point f.2) →
    ∃ w : Vec, (w = e.1 ∨ w = e.2) ∧ (w = f.1 ∨ w = f.2) ∧ x = point w

private instance : Std.Symm pairSafe where
  symm _ _ h x h₁ h₂ := by
    obtain ⟨w, r, s, t⟩ := h x h₂ h₁
    exact ⟨w, s, r, t⟩

private theorem checkPair_sound {e f : Vec × Vec} (he : checkPair e f = true) : pairSafe e f := by
  rcases e with ⟨a,b⟩
  rcases f with ⟨c,d⟩
  intro x h₁ h₂
  simp only [checkPair] at he
  split at he
  · rename_i h
    subst c
    exact ⟨a, Or.inl rfl, Or.inl rfl, adjacent_sound he h₁ h₂⟩
  split at he
  · rename_i h
    subst d
    rw [segment_symm] at h₂
    exact ⟨a, Or.inl rfl, Or.inr rfl, adjacent_sound he h₁ h₂⟩
  split at he
  · rename_i h
    subst c
    rw [segment_symm] at h₁
    exact ⟨b, Or.inr rfl, Or.inl rfl, adjacent_sound he h₁ h₂⟩
  split at he
  · rename_i h
    subst d
    rw [segment_symm] at h₁ h₂
    exact ⟨b, Or.inr rfl, Or.inr rfl, adjacent_sound he h₁ h₂⟩
  · exact False.elim ((Set.disjoint_left.mp (apart_sound he)) h₁ h₂)

private theorem checkPairs_sound {es : List (Vec × Vec)} (h : checkPairs es = true) :
    es.Pairwise pairSafe := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e es ih =>
    simp only [checkPairs, Bool.and_eq_true] at h
    exact List.pairwise_cons.mpr
      ⟨fun f hf => checkPair_sound (List.all_eq_true.mp h.1 f hf), ih h.2⟩

theorem graph_solution (hi : checkInjective = true) (hn : checkNodes = true)
    (he : checkStruts = true) (hp : ∀ e ∈ struts, allowed (point e.2 - point e.1)) :
    ∃ p : Vertex → Point, Function.Injective p ∧ (∀ v, inLattice (p v)) ∧
      (∀ u v, edge u v → allowed (p v - p u)) ∧ clean p := by
  have hc := coord_injective hi
  refine ⟨point ∘ coord, point_injective.comp hc, fun v => point_lattice (coord v),
    ?_, ?_, ?_⟩
  · intro u v huv
    exact hp (coord u, coord v) (strut_mem_all u v huv)
  · intro u v huv w hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    by_cases hwv : w = v
    · exact Or.inr hwv
    have hcheck : nodes.all (checkNode (coord u, coord v)) = true :=
      (List.all_eq_true (l := struts) (p := fun e => nodes.all (checkNode e))).mp hn _
        (strut_mem_all u v huv)
    have h := List.all_eq_true.mp hcheck _ (coord_mem w)
    have hne : ¬ (coord w = coord u ∨ coord w = coord v) := by
      rintro (h' | h')
      · exact hwu (hc h')
      · exact hwv (hc h')
    have ok : off (coord u) (coord v) (coord w) = true := by simpa [checkNode, hne] using h
    exact False.elim (off_sound ok hw)
  · intro u v s t huv hst hneq x hx hy
    have hneq' : (coord u, coord v) ≠ (coord s, coord t) := fun h =>
      hneq (Prod.ext (hc (congrArg Prod.fst h)) (hc (congrArg Prod.snd h)))
    obtain ⟨z, h₁, h₂, h₃⟩ := (checkPairs_sound (es := struts) he).forall
      (strut_mem_all u v huv) (strut_mem_all s t hst) hneq' x hx hy
    obtain ⟨w, hw, hwz⟩ : ∃ w : Vertex, (w = u ∨ w = v) ∧ coord w = z := by
      rcases h₁ with h₁ | h₁
      · exact ⟨u, Or.inl rfl, h₁.symm⟩
      · exact ⟨v, Or.inr rfl, h₁.symm⟩
    exact ⟨w, hw, h₂.imp (fun h => hc (hwz.trans h)) (fun h => hc (hwz.trans h)),
      h₃.trans (congrArg point hwz).symm⟩

end Perkel

namespace Perkel

abbrev paletteRotationCount : ℕ := 37

def paletteRotations : Fin paletteRotationCount → Fin 3 → Fin 3 → ZG :=

  ![![![(-1, 1), (1, 0), (0, 1)], ![(-1, 0), (0, 1), (1, -1)], ![(0, -1), (1, -1), (1, 0)]],
  ![![(0, 0), (-2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)], ![(-2, 0), (0, 0), (0, 0)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, 1), (1, -1), (1, 0)], ![(1, -1), (1, 0), (0, 1)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, -1), (1, -1), (1, 0)], ![(-1, 1), (1, 0), (0, 1)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(1, -1), (-1, 0), (0, 1)], ![(-1, 0), (0, 1), (-1, 1)]],
  ![![(0, 0), (0, 0), (-2, 0)], ![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)]],
  ![![(0, 1), (1, -1), (-1, 0)], ![(1, -1), (1, 0), (0, -1)], ![(1, 0), (0, 1), (-1, 1)]],
  ![![(0, 1), (1, -1), (1, 0)], ![(1, -1), (1, 0), (0, 1)], ![(-1, 0), (0, -1), (-1, 1)]],
  ![![(-1, 1), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (-1, 1)], ![(0, -1), (-1, 1), (-1, 0)]],
  ![![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)], ![(-2, 0), (0, 0), (0, 0)]],
  ![![(1, -1), (-1, 0), (0, 1)], ![(-1, 0), (0, 1), (-1, 1)], ![(0, -1), (1, -1), (-1, 0)]],
  ![![(2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)]],
  ![![(-1, 1), (-1, 0), (0, 1)], ![(-1, 0), (0, -1), (1, -1)], ![(0, 1), (1, -1), (-1, 0)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(1, 0), (0, -1), (1, -1)], ![(0, -1), (1, -1), (-1, 0)]],
  ![![(1, 0), (0, -1), (-1, 1)], ![(0, -1), (1, -1), (1, 0)], ![(1, -1), (-1, 0), (0, -1)]],
  ![![(1, 0), (0, -1), (-1, 1)], ![(0, 1), (-1, 1), (-1, 0)], ![(-1, 1), (1, 0), (0, 1)]],
  ![![(-1, 0), (0, -1), (-1, 1)], ![(0, -1), (-1, 1), (-1, 0)], ![(-1, 1), (-1, 0), (0, -1)]],
  ![![(-1, 1), (1, 0), (0, -1)], ![(-1, 0), (0, 1), (-1, 1)], ![(0, 1), (-1, 1), (1, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(1, -1), (1, 0), (0, 1)], ![(1, 0), (0, 1), (1, -1)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(-1, 1), (1, 0), (0, 1)], ![(-1, 0), (0, 1), (1, -1)]],
  ![![(1, -1), (1, 0), (0, -1)], ![(-1, 0), (0, -1), (1, -1)], ![(0, -1), (-1, 1), (1, 0)]],
  ![![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (-2, 0)]],
  ![![(-1, 1), (-1, 0), (0, 1)], ![(1, 0), (0, 1), (-1, 1)], ![(0, -1), (-1, 1), (1, 0)]],
  ![![(0, -1), (1, -1), (-1, 0)], ![(-1, 1), (1, 0), (0, -1)], ![(1, 0), (0, -1), (1, -1)]],
  ![![(1, -1), (-1, 0), (0, 1)], ![(1, 0), (0, -1), (1, -1)], ![(0, 1), (-1, 1), (1, 0)]],
  ![![(1, 0), (0, -1), (1, -1)], ![(0, -1), (1, -1), (-1, 0)], ![(-1, 1), (1, 0), (0, -1)]],
  ![![(1, 0), (0, 1), (-1, 1)], ![(0, -1), (-1, 1), (1, 0)], ![(-1, 1), (-1, 0), (0, 1)]],
  ![![(-1, 0), (0, -1), (1, -1)], ![(0, 1), (1, -1), (-1, 0)], ![(-1, 1), (-1, 0), (0, 1)]],
  ![![(-1, 0), (0, 1), (1, -1)], ![(0, 1), (-1, 1), (-1, 0)], ![(1, -1), (-1, 0), (0, -1)]],
  ![![(-1, 1), (1, 0), (0, 1)], ![(1, 0), (0, -1), (-1, 1)], ![(0, 1), (-1, 1), (-1, 0)]],
  ![![(0, -1), (-1, 1), (-1, 0)], ![(-1, 1), (-1, 0), (0, -1)], ![(-1, 0), (0, -1), (-1, 1)]],
  ![![(0, -1), (1, -1), (1, 0)], ![(1, -1), (-1, 0), (0, -1)], ![(1, 0), (0, -1), (-1, 1)]],
  ![![(0, 0), (0, 0), (-2, 0)], ![(2, 0), (0, 0), (0, 0)], ![(0, 0), (-2, 0), (0, 0)]],
  ![![(0, 0), (0, 0), (2, 0)], ![(-2, 0), (0, 0), (0, 0)], ![(0, 0), (-2, 0), (0, 0)]],
  ![![(0, 0), (2, 0), (0, 0)], ![(0, 0), (0, 0), (2, 0)], ![(2, 0), (0, 0), (0, 0)]],
  ![![(1, -1), (1, 0), (0, -1)], ![(1, 0), (0, 1), (-1, 1)], ![(0, 1), (1, -1), (-1, 0)]],
  ![![(1, 0), (0, 1), (1, -1)], ![(0, -1), (-1, 1), (-1, 0)], ![(1, -1), (1, 0), (0, 1)]]]

def paletteTipsImage : Fin paletteRotationCount → Fin 12 → Fin 12 :=

  ![![8, 0, 3, 10, 4, 2, 1, 7, 11, 5, 9, 6],
  ![11, 6, 4, 8, 9, 1, 5, 0, 10, 2, 3, 7],
  ![6, 5, 1, 4, 9, 2, 7, 0, 11, 3, 8, 10],
  ![7, 2, 5, 9, 3, 1, 0, 6, 10, 4, 11, 8],
  ![9, 5, 6, 11, 7, 1, 2, 4, 10, 0, 8, 3],
  ![7, 5, 9, 10, 2, 6, 1, 11, 3, 4, 8, 0],
  ![2, 5, 7, 3, 1, 9, 6, 10, 0, 11, 8, 4],
  ![8, 4, 0, 3, 11, 1, 6, 2, 10, 5, 7, 9],
  ![10, 9, 11, 8, 7, 6, 5, 4, 3, 1, 0, 2],
  ![8, 3, 10, 11, 0, 7, 2, 9, 4, 5, 6, 1],
  ![11, 4, 8, 10, 6, 0, 1, 3, 9, 2, 7, 5],
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  ![7, 10, 3, 2, 9, 8, 11, 0, 5, 4, 1, 6],
  ![8, 10, 11, 4, 3, 9, 7, 6, 0, 5, 1, 2],
  ![10, 11, 8, 3, 9, 4, 6, 0, 7, 1, 2, 5],
  ![1, 5, 2, 0, 6, 7, 9, 3, 4, 10, 8, 11],
  ![9, 11, 10, 7, 6, 8, 4, 3, 5, 0, 2, 1],
  ![2, 1, 5, 7, 0, 6, 4, 9, 3, 11, 10, 8],
  ![5, 1, 6, 9, 2, 4, 0, 11, 7, 8, 10, 3],
  ![6, 1, 4, 11, 5, 0, 2, 8, 9, 3, 10, 7],
  ![10, 7, 9, 11, 3, 5, 2, 6, 8, 1, 4, 0],
  ![6, 4, 11, 9, 1, 8, 0, 10, 5, 3, 7, 2],
  ![4, 1, 0, 8, 6, 2, 5, 3, 11, 7, 10, 9],
  ![6, 11, 9, 5, 4, 10, 8, 7, 1, 3, 2, 0],
  ![5, 7, 2, 1, 9, 3, 10, 0, 6, 8, 4, 11],
  ![7, 9, 10, 3, 5, 11, 6, 8, 2, 4, 0, 1],
  ![3, 0, 2, 7, 8, 1, 4, 5, 10, 6, 9, 11],
  ![6, 9, 5, 1, 11, 7, 10, 2, 4, 3, 0, 8],
  ![4, 8, 11, 6, 0, 10, 3, 9, 1, 7, 5, 2],
  ![2, 3, 0, 1, 7, 8, 10, 4, 5, 11, 6, 9],
  ![11, 10, 9, 6, 8, 7, 3, 5, 4, 2, 1, 0],
  ![9, 10, 7, 5, 11, 3, 8, 2, 6, 0, 1, 4],
  ![4, 11, 6, 1, 8, 9, 10, 5, 0, 7, 2, 3],
  ![10, 8, 3, 7, 11, 0, 4, 2, 9, 1, 5, 6],
  ![2, 0, 1, 5, 3, 4, 8, 6, 7, 11, 9, 10],
  ![1, 4, 6, 5, 0, 11, 8, 9, 2, 10, 7, 3],
  ![3, 2, 7, 10, 0, 5, 1, 9, 8, 6, 11, 4]]

def palettePrototypes : Fin 23 → Vec :=

  ![((1, 0), (0, 0), (0, 0)),
  ((0, 1), (1, 0), (0, 0)),
  ((1, 1), (0, 0), (-1, 0)),
  ((1, 0), (1, 0), (0, 0)),
  ((1, 0), (0, 1), (0, 0)),
  ((1, 1), (1, 0), (0, 0)),
  ((0, 1), (1, 0), (1, -1)),
  ((2, -1), (0, 1), (2, -1)),
  ((0, 1), (0, 1), (2, -1)),
  ((-1, 1), (3, -1), (1, -1)),
  ((2, -1), (-1, 2), (0, 0)),
  ((-1, 2), (1, 1), (0, 0)),
  ((2, 0), (2, -1), (-3, 2)),
  ((-3, 3), (0, 0), (1, 0)),
  ((-3, 3), (2, -1), (0, 0)),
  ((-2, 2), (-2, 2), (2, 0)),
  ((5, -3), (1, 0), (0, 1)),
  ((5, -3), (2, -1), (2, 0)),
  ((-3, 2), (-3, 2), (5, -2)),
  ((-19, 11), (17, -10), (-28, 17)),
  ((-22, 14), (942, -582), (40, -24)),
  ((22, -14), (-40, 24), (942, -582)),
  ((10, -7), (0, 0), (5, -3))]

def paletteTips : Fin 12 → Vec :=

  ![((0, 1), (1, 0), (0, 0)),
  ((0, 0), (0, 1), (1, 0)),
  ((1, 0), (0, 0), (0, 1)),
  ((0, 1), (-1, 0), (0, 0)),
  ((0, 0), (0, 1), (-1, 0)),
  ((-1, 0), (0, 0), (0, 1)),
  ((0, -1), (1, 0), (0, 0)),
  ((0, 0), (0, -1), (1, 0)),
  ((1, 0), (0, 0), (0, -1)),
  ((0, -1), (-1, 0), (0, 0)),
  ((0, 0), (0, -1), (-1, 0)),
  ((-1, 0), (0, 0), (0, -1))]

def paletteCertificates : Fin 171 → Fin paletteRotationCount × Fin 23 × ZG × ℕ :=

  ![(8, 1, (1, 0), 2),
  (1, 1, (1, 0), 2),
  (0, 1, (1, 0), 2),
  (4, 1, (1, 0), 2),
  (3, 1, (1, 0), 2),
  (2, 1, (1, 0), 2),
  (2, 0, (2, -1), 1),
  (0, 0, (2, -1), 1),
  (0, 3, (1, -1), 1),
  (4, 0, (-2, 1), 1),
  (12, 6, (-1, 0), 1),
  (0, 1, (2, -1), 2),
  (3, 11, (-1, 1), 2),
  (21, 14, (0, -1), 2),
  (3, 8, (2, -1), 2),
  (1, 11, (-1, 0), 2),
  (35, 17, (0, -1), 2),
  (19, 9, (1, -1), 2),
  (20, 14, (1, 0), 2),
  (22, 12, (0, -1), 2),
  (6, 9, (0, -1), 2),
  (2, 8, (1, -1), 2),
  (0, 5, (-3, 2), 1),
  (7, 7, (1, -1), 2),
  (10, 6, (1, -1), 1),
  (8, 8, (1, -1), 2),
  (17, 4, (1, 0), 1),
  (4, 12, (-1, 0), 2),
  (26, 16, (1, 0), 2),
  (14, 3, (-1, 0), 1),
  (26, 16, (0, 1), 2),
  (8, 1, (-2, 1), 1),
  (16, 15, (0, -1), 2),
  (13, 18, (-1, 0), 2),
  (11, 16, (0, 1), 2),
  (10, 12, (0, -1), 2),
  (8, 4, (2, -1), 1),
  (9, 3, (-1, 1), 1),
  (7, 5, (-1, 1), 1),
  (5, 17, (0, -1), 2),
  (9, 15, (1, 0), 2),
  (1, 0, (-1, 2), 1),
  (22, 17, (-1, 0), 2),
  (11, 0, (2, -1), 1),
  (10, 0, (2, -1), 1),
  (2, 2, (1, -1), 2),
  (13, 0, (-2, 2), 1),
  (13, 0, (-2, 1), 1),
  (17, 6, (1, -1), 1),
  (15, 0, (2, -1), 1),
  (8, 1, (2, -1), 2),
  (6, 2, (-2, 1), 2),
  (6, 0, (-2, 1), 1),
  (13, 0, (-2, 1), 1),
  (34, 8, (1, 0), 2),
  (4, 1, (1, -1), 2),
  (8, 18, (0, -1), 2),
  (15, 10, (-1, 0), 2),
  (3, 1, (-1, 1), 2),
  (31, 12, (-1, 0), 2),
  (0, 11, (1, -1), 2),
  (7, 16, (0, -1), 2),
  (20, 18, (0, 1), 2),
  (13, 13, (0, -1), 2),
  (4, 10, (0, 1), 2),
  (2, 10, (0, 1), 2),
  (1, 0, (2, -1), 1),
  (13, 0, (-2, 1), 1),
  (3, 0, (2, -1), 1),
  (0, 1, (-2, 1), 2),
  (14, 0, (-2, 1), 1),
  (16, 8, (-1, 1), 2),
  (4, 2, (-3, 2), 2),
  (7, 0, (-2, 1), 1),
  (0, 8, (-2, 1), 2),
  (5, 0, (2, -1), 1),
  (4, 0, (-2, 1), 1),
  (1, 3, (-1, 1), 1),
  (6, 0, (3, -2), 1),
  (0, 12, (-1, 1), 2),
  (34, 8, (2, -1), 2),
  (2, 9, (1, 0), 2),
  (24, 17, (1, -1), 2),
  (21, 9, (1, 0), 2),
  (23, 11, (2, -1), 2),
  (8, 7, (-1, 1), 2),
  (11, 17, (1, 0), 2),
  (16, 9, (-1, 1), 2),
  (18, 11, (-1, 1), 2),
  (23, 14, (1, 0), 2),
  (5, 14, (1, -1), 2),
  (18, 16, (1, 0), 2),
  (32, 12, (1, 0), 2),
  (14, 17, (1, 0), 2),
  (25, 15, (-1, 0), 2),
  (6, 3, (2, -1), 1),
  (11, 5, (1, -1), 1),
  (5, 18, (1, 1), 2),
  (5, 16, (0, 1), 2),
  (0, 14, (0, -1), 2),
  (2, 3, (1, 0), 1),
  (27, 6, (1, 0), 1),
  (10, 8, (2, -1), 2),
  (9, 8, (1, -1), 2),
  (1, 8, (-1, 1), 2),
  (6, 3, (-1, 1), 1),
  (1, 10, (2, -1), 2),
  (10, 7, (1, -1), 2),
  (1, 1, (3, -2), 2),
  (4, 8, (2, -1), 2),
  (12, 0, (2, -1), 1),
  (18, 0, (-2, 1), 1),
  (14, 0, (-2, 1), 1),
  (3, 14, (-1, 0), 2),
  (17, 8, (1, 0), 2),
  (3, 2, (-2, 1), 2),
  (14, 13, (-1, 0), 2),
  (12, 9, (-1, 0), 2),
  (36, 12, (-1, 0), 2),
  (1, 1, (-5, 3), 2),
  (12, 15, (1, -1), 2),
  (15, 8, (-1, 1), 2),
  (1, 15, (1, 0), 2),
  (1, 0, (2, -1), 1),
  (28, 15, (1, 0), 2),
  (15, 0, (2, -1), 1),
  (18, 0, (1, -1), 1),
  (6, 12, (1, 0), 2),
  (15, 12, (1, 0), 2),
  (2, 2, (-2, 1), 2),
  (19, 8, (1, -1), 2),
  (20, 15, (-1, 0), 2),
  (9, 14, (1, 0), 2),
  (22, 17, (0, 1), 2),
  (11, 0, (2, -1), 1),
  (6, 11, (1, 0), 2),
  (30, 9, (0, -1), 2),
  (19, 8, (-1, 1), 2),
  (9, 9, (0, 1), 2),
  (13, 5, (-1, 1), 1),
  (5, 3, (-1, 0), 1),
  (21, 14, (-1, 0), 2),
  (3, 8, (-1, 1), 2),
  (6, 0, (1, 0), 1),
  (7, 4, (1, -1), 1),
  (1, 5, (1, -1), 1),
  (5, 0, (-2, 1), 1),
  (5, 0, (2, -1), 1),
  (18, 0, (-2, 1), 1),
  (6, 0, (-2, 1), 1),
  (15, 12, (-1, 0), 2),
  (12, 0, (2, -1), 1),
  (0, 0, (2, -1), 1),
  (26, 17, (-1, 0), 2),
  (2, 0, (2, -1), 1),
  (0, 16, (-1, 0), 2),
  (1, 11, (-1, 0), 2),
  (8, 4, (-3, 2), 1),
  (3, 0, (2, -1), 1),
  (33, 4, (1, -1), 1),
  (19, 11, (-1, 1), 2),
  (7, 11, (1, -1), 2),
  (1, 5, (2, -1), 1),
  (11, 4, (-2, 1), 1),
  (25, 6, (-1, 0), 1),
  (12, 9, (1, 0), 2),
  (24, 7, (0, -1), 2),
  (3, 9, (1, 0), 2),
  (7, 0, (-2, 1), 1),
  (10, 0, (2, -1), 1),
  (29, 9, (0, -1), 2)]

end Perkel

namespace Perkel

open OMA.S_mse_69180

abbrev PaletteMatrix := Fin 3 → Fin 3 → ZG

def paletteCoord (v : Vec) : Fin 3 → ZG := ![v.1, v.2.1, v.2.2]

def paletteDot (x y : Fin 3 → ZG) : ZG :=
  add (mul (x 0) (y 0)) (add (mul (x 1) (y 1)) (mul (x 2) (y 2)))

def paletteAct (R : PaletteMatrix) (v : Vec) : Vec :=
  (paletteDot (R 0) (paletteCoord v), paletteDot (R 1) (paletteCoord v),
    paletteDot (R 2) (paletteCoord v))

def paletteScale (k : ZG) (v : Vec) : Vec := (mul k v.1, mul k v.2.1, mul k v.2.2)

noncomputable def paletteReal (R : PaletteMatrix) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => val (R i j) / 2

private lemma palette_point_coord (v : Vec) (i : Fin 3) : point v i = val (paletteCoord v i) := by
  fin_cases i <;> rfl

private lemma palette_coord_scale (k : ZG) (v : Vec) (i : Fin 3) :
    paletteCoord (paletteScale k v) i = mul k (paletteCoord v i) := by
  fin_cases i <;> rfl

private lemma palette_coord_act (R : PaletteMatrix) (v : Vec) (i : Fin 3) :
    paletteCoord (paletteAct R v) i = paletteDot (R i) (paletteCoord v) := by
  fin_cases i <;> rfl

private lemma palette_val_dot (x y : Fin 3 → ZG) :
    val (paletteDot x y) = ∑ i : Fin 3, val (x i) * val (y i) := by
  simp [paletteDot, val_add, val_mul, Fin.sum_univ_succ]

private lemma palette_matrix_orthogonal (R : PaletteMatrix)
    (h : ∀ i j : Fin 3, paletteDot (fun k => R k i) (fun k => R k j) =
      if i = j then (4, 0) else (0, 0)) : (paletteReal R).transpose * paletteReal R = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, paletteReal, Matrix.of_apply]
  calc
    _ = (∑ k : Fin 3, val (R k i) * val (R k j)) / 4 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [← palette_val_dot (fun k => R k i) (fun k => R k j), h]
      split_ifs with he <;> simp [he, Matrix.one_apply, val]

private lemma palette_matrix_act (R : PaletteMatrix) (v : Vec) (i : Fin 3) :
    (paletteReal R).mulVec (point v) i = val (paletteCoord (paletteAct R v) i) / 2 := by
  rw [palette_coord_act, palette_val_dot, Finset.sum_div]
  simp only [Matrix.mulVec, dotProduct, paletteReal, Matrix.of_apply, palette_point_coord]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma palette_tip_mem (i : Fin 12) : redTips (point (paletteTips i)) := by
  fin_cases i
  all_goals first
  | solve | refine ⟨1, 1, by simp, by simp, ?_⟩; norm_num [paletteTips, point, val]
  | solve | refine ⟨1, -1, by simp, by simp, ?_⟩; norm_num [paletteTips, point, val]
  | solve | refine ⟨-1, 1, by simp, by simp, ?_⟩; norm_num [paletteTips, point, val]
  | solve | refine ⟨-1, -1, by simp, by simp, ?_⟩; norm_num [paletteTips, point, val]

private lemma palette_red_tip {x : Point} (h : redTips x) : ∃ i : Fin 12, x = point (paletteTips i) := by
  obtain ⟨a, b, ha, hb, hx⟩ := h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hx with rfl | rfl | rfl
  · exact ⟨⟨0, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨1, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨2, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨3, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨4, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨5, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨6, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨7, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨8, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨9, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨10, by decide⟩, by norm_num [paletteTips, point, val]⟩
  · exact ⟨⟨11, by decide⟩, by norm_num [paletteTips, point, val]⟩

private lemma palette_prototype_mem (i : Fin 23) : point (palettePrototypes i) ∈ prototypes := by
  fin_cases i
  · change point ((1, 0), (0, 0), (0, 0)) ∈ prototypes
    have he : point ((1, 0), (0, 0), (0, 0)) = ![1, 0, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨0, by decide⟩
  · change point ((0, 1), (1, 0), (0, 0)) ∈ prototypes
    have he : point ((0, 1), (1, 0), (0, 0)) = ![tau, 1, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨1, by decide⟩
  · change point ((1, 1), (0, 0), (-1, 0)) ∈ prototypes
    have he : point ((1, 1), (0, 0), (-1, 0)) = ![1+tau, 0, -1] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨2, by decide⟩
  · change point ((1, 0), (1, 0), (0, 0)) ∈ prototypes
    have he : point ((1, 0), (1, 0), (0, 0)) = ![1, 1, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨3, by decide⟩
  · change point ((1, 0), (0, 1), (0, 0)) ∈ prototypes
    have he : point ((1, 0), (0, 1), (0, 0)) = ![1, tau, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨4, by decide⟩
  · change point ((1, 1), (1, 0), (0, 0)) ∈ prototypes
    have he : point ((1, 1), (1, 0), (0, 0)) = ![1+tau, 1, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val]
    rw [he]
    exact List.get_mem prototypes ⟨5, by decide⟩
  · change point ((0, 1), (1, 0), (1, -1)) ∈ prototypes
    have he : point ((0, 1), (1, 0), (1, -1)) = ![tau, 1, 1-tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨6, by decide⟩
  · change point ((2, -1), (0, 1), (2, -1)) ∈ prototypes
    have he : point ((2, -1), (0, 1), (2, -1)) = ![2-tau, tau, 2-tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨7, by decide⟩
  · change point ((0, 1), (0, 1), (2, -1)) ∈ prototypes
    have he : point ((0, 1), (0, 1), (2, -1)) = ![tau, tau, 2-tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨8, by decide⟩
  · change point ((-1, 1), (3, -1), (1, -1)) ∈ prototypes
    have he : point ((-1, 1), (3, -1), (1, -1)) = ![tau-1, 3-tau, 1-tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨9, by decide⟩
  · change point ((2, -1), (-1, 2), (0, 0)) ∈ prototypes
    have he : point ((2, -1), (-1, 2), (0, 0)) = ![2-tau, 2*tau-1, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨10, by decide⟩
  · change point ((-1, 2), (1, 1), (0, 0)) ∈ prototypes
    have he : point ((-1, 2), (1, 1), (0, 0)) = ![2*tau-1, 1+tau, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨11, by decide⟩
  · change point ((2, 0), (2, -1), (-3, 2)) ∈ prototypes
    have he : point ((2, 0), (2, -1), (-3, 2)) = ![2, 2-tau, 2*tau-3] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨12, by decide⟩
  · change point ((-3, 3), (0, 0), (1, 0)) ∈ prototypes
    have he : point ((-3, 3), (0, 0), (1, 0)) = ![3*tau-3, 0, 1] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨13, by decide⟩
  · change point ((-3, 3), (2, -1), (0, 0)) ∈ prototypes
    have he : point ((-3, 3), (2, -1), (0, 0)) = ![3*tau-3, 2-tau, 0] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨14, by decide⟩
  · change point ((-2, 2), (-2, 2), (2, 0)) ∈ prototypes
    have he : point ((-2, 2), (-2, 2), (2, 0)) = ![2*tau-2, 2*tau-2, 2] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨15, by decide⟩
  · change point ((5, -3), (1, 0), (0, 1)) ∈ prototypes
    have he : point ((5, -3), (1, 0), (0, 1)) = ![5-3*tau, 1, tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨16, by decide⟩
  · change point ((5, -3), (2, -1), (2, 0)) ∈ prototypes
    have he : point ((5, -3), (2, -1), (2, 0)) = ![5-3*tau, 2-tau, 2] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨17, by decide⟩
  · change point ((-3, 2), (-3, 2), (5, -2)) ∈ prototypes
    have he : point ((-3, 2), (-3, 2), (5, -2)) = ![2*tau-3, 2*tau-3, 5-2*tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨18, by decide⟩
  · change point ((-19, 11), (17, -10), (-28, 17)) ∈ prototypes
    have he : point ((-19, 11), (17, -10), (-28, 17)) = ![11*tau-19, 17-10*tau, 17*tau-28] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨19, by decide⟩
  · change point ((-22, 14), (942, -582), (40, -24)) ∈ prototypes
    have he : point ((-22, 14), (942, -582), (40, -24)) = ![14*tau-22, 942-582*tau, 40-24*tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨20, by decide⟩
  · change point ((22, -14), (-40, 24), (942, -582)) ∈ prototypes
    have he : point ((22, -14), (-40, 24), (942, -582)) = ![22-14*tau, 24*tau-40, 942-582*tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨21, by decide⟩
  · change point ((10, -7), (0, 0), (5, -3)) ∈ prototypes
    have he : point ((10, -7), (0, 0), (5, -3)) = ![10-7*tau, 0, 5-3*tau] := by
      funext j
      fin_cases j <;> norm_num [point, val] <;> ring
    rw [he]
    exact List.get_mem prototypes ⟨22, by decide⟩

private lemma palette_preserves_tips (R : PaletteMatrix) (m : Fin 12 → Fin 12)
    (h : ∀ i, paletteAct R (paletteTips i) = paletteScale (2, 0) (paletteTips (m i)))
    (x : Point) (hx : redTips x) : redTips ((paletteReal R).mulVec x) := by
  obtain ⟨i, rfl⟩ := palette_red_tip hx
  have he : (paletteReal R).mulVec (point (paletteTips i)) = point (paletteTips (m i)) := by
    funext j
    rw [palette_matrix_act, h, palette_coord_scale, val_mul, palette_point_coord]
    simp [val]
  rw [he]
  exact palette_tip_mem _

private theorem palette_allowed_of_cert (R : PaletteMatrix) (m : Fin 12 → Fin 12)
    (ortho : ∀ i j : Fin 3, paletteDot (fun k => R k i) (fun k => R k j) =
      if i = j then (4, 0) else (0, 0))
    (preserves : ∀ i, paletteAct R (paletteTips i) = paletteScale (2, 0) (paletteTips (m i)))
    (v : Vec) (k : Fin 23) (num : ZG) (den : ℕ)
    (hnum : num ≠ (0, 0)) (hden : den ≠ 0)
    (hvec : paletteScale ((den : ℤ), 0) v = paletteScale num (paletteAct R (palettePrototypes k))) :
    allowed (point v) := by
  refine ⟨point (palettePrototypes k), palette_prototype_mem k, paletteReal R,
    palette_matrix_orthogonal R ortho, palette_preserves_tips R m preserves,
    2 * (num.1 : ℚ) / (den : ℚ), 2 * (num.2 : ℚ) / (den : ℚ), ?_⟩
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast hden
  have hs : ((↑(2 * (num.1 : ℚ) / (den : ℚ)) : ℝ) +
      (↑(2 * (num.2 : ℚ) / (den : ℚ)) : ℝ) * tau) = 2 * val num / den := by
    push_cast
    unfold val
    ring
  dsimp only
  rw [hs]
  constructor
  · have hv : val num ≠ 0 := by
      intro hz
      apply hnum
      apply val_injective
      simpa [val] using hz
    exact div_ne_zero (mul_ne_zero (by norm_num) hv) hd
  · funext i
    have hh := congrArg (fun v => val (paletteCoord v i)) hvec
    simp only [palette_coord_scale, val_mul] at hh
    have hdenval : val ((den : ℤ), 0) = (den : ℝ) := by simp [val]
    rw [hdenval] at hh
    rw [Pi.smul_apply, smul_eq_mul, palette_matrix_act, palette_point_coord]
    calc
      _ = (val num * val (paletteCoord (paletteAct R (palettePrototypes k)) i)) / den :=
        (eq_div_iff hd).2 (by simpa [mul_comm] using hh)
      _ = _ := by ring

end Perkel

namespace Perkel

open OMA.S_mse_69180

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem palette_rotation_orthogonal : ∀ r : Fin paletteRotationCount, ∀ i j : Fin 3,
    paletteDot (fun k => paletteRotations r k i) (fun k => paletteRotations r k j) =
      if i = j then (4, 0) else (0, 0) := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem palette_rotation_red : ∀ r : Fin paletteRotationCount, ∀ i : Fin 12,
    paletteAct (paletteRotations r) (paletteTips i) =
      paletteScale (2, 0) (paletteTips (paletteTipsImage r i)) := by
  decide +kernel

private def palette_strut (i : Fin 171) : Vec × Vec := struts.get i

private abbrev paletteWitness (i : Fin 171) : Prop :=
  let e := palette_strut i
  let w := paletteCertificates i
  let R := paletteRotations w.1
  let p := palettePrototypes w.2.1
  let num := w.2.2.1
  let den := w.2.2.2
  num ≠ (0, 0) ∧ den ≠ 0 ∧
    paletteScale ((den : ℤ), 0) (minus e.2 e.1) = paletteScale num (paletteAct R p)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem palette_witness_correct : ∀ i : Fin 171, paletteWitness i := by
  decide +kernel

/-- Every directed edge of the exact model uses one of the permitted prototype axes. -/
theorem palette_ok : ∀ e ∈ struts, allowed (point e.2 - point e.1) := by
  intro e he
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  change allowed (point (palette_strut i).2 - point (palette_strut i).1)
  let w := paletteCertificates i
  have hw := palette_witness_correct i
  rw [← point_minus]
  exact palette_allowed_of_cert _ _ (palette_rotation_orthogonal w.1) (palette_rotation_red w.1)
    _ w.2.1 w.2.2.1 w.2.2.2 hw.1 hw.2.1 hw.2.2

end Perkel

namespace Perkel

private theorem verifyInjective : checkInjective = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem verifyNodes : checkNodes = true := by decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private theorem verifyStruts : checkStruts = true := by decide +kernel

theorem model_exists : ∃ p : Vertex → Point, Function.Injective p ∧ (∀ v, inLattice (p v)) ∧
    (∀ u v, edge u v → allowed (p v - p u)) ∧ clean p :=
  graph_solution verifyInjective verifyNodes verifyStruts palette_ok

end Perkel

/-!
## Integer separating planes

For disjoint segments use strict separation, then perturb the normal to a
rational normal before clearing denominators. At a shared endpoint apply the
same argument to zero and a segment of displacement vectors. This forces
strict inequalities on both sides of the common point. The lower of the two
heights on the second strut supplies a golden offset in either case.
-/
namespace Perkel

open OMA.S_mse_69180

noncomputable def height (a : Fin 3 → ℤ) : Point →ₗ[ℝ] ℝ := ∑ i, (a i : ℝ) • LinearMap.proj i

private noncomputable def heightReal (a x : Point) : ℝ := ∑ i, a i * x i

private theorem height_apply (a : Fin 3 → ℤ) (x : Point) :
    height a x = heightReal (fun i => (a i : ℝ)) x := by
  simp [height, heightReal, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

private theorem heightReal_continuous (x : Point) : Continuous (fun a => heightReal a x) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const

private theorem heightReal_repr (f : StrongDual ℝ Point) (x : Point) :
    f x = heightReal (fun i => f (Pi.single i (1 : ℝ))) x := by
  unfold heightReal
  calc
    f x = ∑ i, f (Pi.single i (x i)) := by
      rw [← map_sum, Finset.univ_sum_single]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
        funext j
        by_cases hji : j = i <;> simp [hji]
      rw [h, map_smul, smul_eq_mul, mul_comm]

private theorem segment_isCompact (x y : Point) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private theorem height_clear_denominators (q : Fin 3 → ℚ) :
    ∃ (a : Fin 3 → ℤ) (D : ℝ), 0 < D ∧ ∀ x, height a x = D * heightReal (fun i => (q i : ℝ)) x := by
  let d : ℕ := ∏ i, (q i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have hscale (i : Fin 3) : ∃ z : ℤ, (z : ℝ) = (d : ℝ) * (q i : ℝ) := by
    have hdiv : (q i).den ∣ d := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨(q i).num * (k : ℤ), ?_⟩
    have hq : ((q i).den : ℝ) * (q i : ℝ) = ((q i).num : ℝ) := by
      exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [hk]
    push_cast
    rw [← hq]
    ring
  choose a ha using hscale
  refine ⟨a, d, by exact_mod_cast hd, ?_⟩
  intro x
  rw [height_apply, heightReal, heightReal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha]
  ring

/-- Disjoint real segments in three dimensions admit strict endpoint separation by an
integer normal in the coordinate convention of R1.H1. -/
theorem sep (u v s t : Point) (h : Disjoint (segment ℝ u v) (segment ℝ s t)) :
    ∃ a : Fin 3 → ℤ, height a u < height a s ∧ height a u < height a t ∧
      height a v < height a s ∧ height a v < height a t := by
  obtain ⟨f, l, r, hl, hlr, hr⟩ := geometric_hahn_banach_compact_closed
    (convex_segment (𝕜 := ℝ) u v) (segment_isCompact u v) (convex_segment (𝕜 := ℝ) s t)
    (segment_isCompact s t).isClosed h
  let good : Set Point := {a | heightReal a u < heightReal a s ∧ heightReal a u < heightReal a t ∧
    heightReal a v < heightReal a s ∧ heightReal a v < heightReal a t}
  have hopen : IsOpen good :=
    (isOpen_lt (heightReal_continuous u) (heightReal_continuous s)).inter
      ((isOpen_lt (heightReal_continuous u) (heightReal_continuous t)).inter
        ((isOpen_lt (heightReal_continuous v) (heightReal_continuous s)).inter
          (isOpen_lt (heightReal_continuous v) (heightReal_continuous t))))
  have hnon : good.Nonempty := by
    refine ⟨(fun i => f (Pi.single i (1 : ℝ))), ?_⟩
    change heightReal _ u < heightReal _ s ∧ heightReal _ u < heightReal _ t ∧
      heightReal _ v < heightReal _ s ∧ heightReal _ v < heightReal _ t
    simp_rw [← heightReal_repr f]
    have hu := hl u (left_mem_segment ℝ u v)
    have hv := hl v (right_mem_segment ℝ u v)
    have hs := hr s (left_mem_segment ℝ s t)
    have ht := hr t (right_mem_segment ℝ s t)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hrat : DenseRange (fun (q : Fin 3 → ℚ) i => (q i : ℝ)) :=
    DenseRange.piMap (fun (_ : Fin 3) => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := hrat.exists_mem_open hopen hnon
  obtain ⟨a, D, hD, ha⟩ := height_clear_denominators q
  have hgood : heightReal (fun i => (q i : ℝ)) u < heightReal (fun i => (q i : ℝ)) s ∧
      heightReal (fun i => (q i : ℝ)) u < heightReal (fun i => (q i : ℝ)) t ∧
      heightReal (fun i => (q i : ℝ)) v < heightReal (fun i => (q i : ℝ)) s ∧
      heightReal (fun i => (q i : ℝ)) v < heightReal (fun i => (q i : ℝ)) t := hq
  refine ⟨a, ?_⟩
  simp_rw [ha]
  exact ⟨mul_lt_mul_of_pos_left hgood.1 hD, mul_lt_mul_of_pos_left hgood.2.1 hD,
    mul_lt_mul_of_pos_left hgood.2.2.1 hD, mul_lt_mul_of_pos_left hgood.2.2.2 hD⟩

end Perkel
namespace Perkel

theorem share (p q r : Point) (hpq : p ≠ q) (hpr : p ≠ r)
    (h : ∀ x ∈ segment ℝ p q, x ∈ segment ℝ p r → x = p) :
    ∃ a : Fin 3 → ℤ, height a q < height a p ∧ height a p < height a r := by
  have hzero : (0 : Point) ∉ segment ℝ (p - q) (r - p) := by
    rintro ⟨a, b, ha, hb, hab, he⟩
    have ha0 : a ≠ 0 := by
      intro haz
      have hb1 : b = 1 := by linarith
      have hsub : r - p = 0 := by simpa [haz, hb1] using he
      exact hpr (sub_eq_zero.mp hsub).symm
    let x : Point := (1 - a) • p + a • q
    have hq : x ∈ segment ℝ p q := ⟨1 - a, a, by linarith, ha, by ring, rfl⟩
    have heq : (1 - b) • p + b • r = x := by
      funext i
      have hi := congrFun he i
      change a * (p i - q i) + b * (r i - p i) = 0 at hi
      change (1 - b) * p i + b * r i = (1 - a) * p i + a * q i
      linarith
    have hr : x ∈ segment ℝ p r := ⟨1 - b, b, by linarith, hb, by ring, heq⟩
    have hx : (1 - a) • p + a • q = p := h x hq hr
    have hc : (1 - a) • p + a • q = (1 - a) • p + a • p := by
      rw [hx, ← add_smul, sub_add_cancel, one_smul]
    exact hpq ((smul_right_injective _ ha0) (add_left_cancel hc)).symm
  have hd : Disjoint (segment ℝ (0 : Point) 0) (segment ℝ (p - q) (r - p)) := by
    rw [segment_same]
    exact Set.disjoint_singleton_left.mpr hzero
  obtain ⟨a, hq, hr, _, _⟩ := sep 0 0 (p - q) (r - p) hd
  simp only [map_zero, map_sub, sub_pos] at hq hr
  exact ⟨a, hq, hr⟩

end Perkel
namespace Perkel

/-- A convenient orientation-independent test for a weak separator
with strict inequality at some endpoint of the first segment. -/
private def cut (u v s t : Point) : Prop :=
  ∃ a : Fin 3 → ℤ,
    max (height a u) (height a v) ≤ min (height a s) (height a t) ∧
    min (height a u) (height a v) < min (height a s) (height a t)

private theorem flipFirst {u v s t : Point} (h : cut u v s t) : cut v u s t := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact ⟨a, max_comm (height a v) (height a u) ▸ h₁,
    min_comm (height a v) (height a u) ▸ h₂⟩

private theorem flipLast {u v s t : Point} (h : cut u v s t) : cut u v t s := by
  obtain ⟨a,h₁,h₂⟩ := h
  refine ⟨a, ?_, ?_⟩ <;> rw [min_comm (height a t) (height a s)] <;> assumption

private theorem cut_shared (p q r : Point) (hpq : p ≠ q) (hpr : p ≠ r)
    (h : ∀ x ∈ segment ℝ p q, x ∈ segment ℝ p r → x = p) :
    cut p q p r := by
  obtain ⟨a,h₁,h₂⟩ := share p q r hpq hpr h
  refine ⟨a, ?_⟩
  rw [max_eq_left h₁.le, min_eq_right h₁.le, min_eq_left h₂.le]
  exact ⟨le_rfl, h₁⟩

private theorem cut_disjoint {u v s t : Point}
    (h : Disjoint (segment ℝ u v) (segment ℝ s t)) : cut u v s t := by
  obtain ⟨a,h₁,h₂,h₃,h₄⟩ := sep u v s t h
  exact ⟨a, (max_lt (lt_min h₁ h₂) (lt_min h₃ h₄)).le,
    lt_of_le_of_lt (min_le_left _ _) (lt_min h₁ h₂)⟩

private theorem edge_lt {u v : Vertex} (e : edge u v) : u.1 < v.1 := by
  rcases e with ⟨h,k,_⟩ | ⟨h,k,_⟩ | ⟨h,k,_⟩ <;> rw [h,k] <;> decide

private theorem cut_struts {p : Vertex → Point} (hp : Function.Injective p) (hc : clean p)
    (u v s t : Vertex) (huv : edge u v) (hst : edge s t) (hne : (u,v) ≠ (s,t)) :
    cut (p u) (p v) (p s) (p t) := by
  by_cases hd : Disjoint (segment ℝ (p u) (p v)) (segment ℝ (p s) (p t))
  · exact cut_disjoint hd
  obtain ⟨x, hx, hy⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨w,hw,hw',_⟩ := hc.2 u v s t huv hst hne x hx hy
  have huv' := edge_lt huv
  have hst' := edge_lt hst
  have hrev : (u,v) ≠ (t,s) := by
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (not_lt_of_ge huv'.le) hst'
  have hp₁ : p u ≠ p v := hp.ne (fun h => huv'.ne (congrArg Prod.fst h))
  have hp₂ : p s ≠ p t := hp.ne (fun h => hst'.ne (congrArg Prod.fst h))
  have only : ∀ y ∈ segment ℝ (p u) (p v), y ∈ segment ℝ (p s) (p t) → y = p w := by
    intro y h₁ h₂
    obtain ⟨z,hz,hz',rfl⟩ := hc.2 u v s t huv hst hne y h₁ h₂
    congr 1
    grind
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact cut_shared _ _ _ hp₁ hp₂ only
  · rw [segment_symm ℝ (p s)] at only
    exact flipLast (cut_shared _ _ _ hp₁ hp₂.symm only)
  · rw [segment_symm ℝ (p u)] at only
    exact flipFirst (cut_shared _ _ _ hp₁.symm hp₂ only)
  · rw [segment_symm ℝ (p u),segment_symm ℝ (p s)] at only
    exact flipLast (flipFirst (cut_shared _ _ _ hp₁.symm hp₂.symm only))

private theorem height_lattice (a : Fin 3 → ℤ) (p : Point) (hp : inLattice p) :
    ∃ b : ℚ × ℚ, height a p = (b.1 : ℝ) + b.2 * tau := by
  choose m n hm using hp
  refine ⟨(↑(∑ i, a i * m i), ↑(∑ i, a i * n i)), ?_⟩
  simp only [height, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, hm]
  push_cast
  simp only [Finset.sum_mul, Finset.sum_add_distrib, mul_add, mul_assoc]

theorem planes (p : Vertex → Point) (hi : Function.Injective p) (hl : ∀ v, inLattice (p v))
    (ha : ∀ u v, edge u v → allowed (p v - p u)) (hc : clean p) :
    OMA.R_mse_69180_R1.H1 := by
  refine ⟨p,hi,hl,ha,?_,?_⟩
  · intro u v w huv hw h'w
    have h : Disjoint (segment ℝ (p u) (p v)) (segment ℝ (p w) (p w)) := by
      rw [segment_same, Set.disjoint_singleton_right]
      exact fun hm => (hc.1 u v huv w hm).elim hw h'w
    obtain ⟨a,h₁,_,h₂,_⟩ := sep _ _ _ _ h
    exact ⟨a,h₁,h₂⟩
  · intro u v s t huv hst hne
    obtain ⟨a,h₁,h₂⟩ := cut_struts hi hc u v s t huv hst hne
    have ho : ∃ b : ℚ × ℚ, min (height a (p s)) (height a (p t)) =
        (b.1 : ℝ) + b.2 * tau := by
      rcases le_total (height a (p s)) (height a (p t)) with h | h
      · rw [min_eq_left h]
        exact height_lattice a _ (hl s)
      · rw [min_eq_right h]
        exact height_lattice a _ (hl t)
    obtain ⟨b,hb⟩ := ho
    refine ⟨a,b, ?_⟩
    change height a (p u) ≤ (b.1 : ℝ) + b.2 * tau ∧ height a (p v) ≤ (b.1 : ℝ) + b.2 * tau ∧
      (b.1 : ℝ) + b.2 * tau ≤ height a (p s) ∧ (b.1 : ℝ) + b.2 * tau ≤ height a (p t) ∧
      (height a (p u) < (b.1 : ℝ) + b.2 * tau ∨ height a (p v) < (b.1 : ℝ) + b.2 * tau)
    rw [← hb]
    exact ⟨(max_le_iff.mp h₁).1, (max_le_iff.mp h₁).2,
      min_le_left _ _, min_le_right _ _, min_lt_iff.mp h₂⟩

end Perkel

theorem OMA.solution : OMA.R_mse_69180_R1.H1 := by
  obtain ⟨p, hi, hl, ha, hc⟩ := Perkel.model_exists
  exact Perkel.planes p hi hl ha hc
