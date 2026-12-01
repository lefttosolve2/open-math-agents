import OMAStatements.S_mo_337315
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity

namespace RectCertificate

structure Bounds (α : Type) where
  x₀ : α
  x₁ : α
  y₀ : α
  y₁ : α

abbrev IB := Bounds ℤ
abbrev RB := Bounds ℝ

def good (r : RB) : Prop := r.x₀ ≤ r.x₁ ∧ r.y₀ ≤ r.y₁
def vol (r : RB) : ℝ := (r.x₁ - r.x₀) * (r.y₁ - r.y₀)
def fits (r : RB) (s : IB) : Prop :=
  r.x₀ ≤ s.x₁ ∧ (s.x₀ : ℝ) ≤ r.x₁ ∧ r.y₀ ≤ s.y₁ ∧ (s.y₀ : ℝ) ≤ r.y₁

def meet (s a : IB) : IB := ⟨max s.x₀ a.x₀, min s.x₁ a.x₁, max s.y₀ a.y₀, min s.y₁ a.y₁⟩
def fitsOpt (r : RB) (s : Option IB) : Prop := s.elim True (fits r)
def add (s : Option IB) (a : IB) : Option IB := some (s.elim a (meet a))
def cost (s : Option IB) : ℤ := s.elim 0 fun a => max 0 (a.x₀ - a.x₁) * max 0 (a.y₀ - a.y₁)

theorem fits_add {r : RB} {s : Option IB} {a : IB} (hs : fitsOpt r s) (ha : fits r a) :
    fitsOpt r (add s a) := by
  cases s with
  | none => exact ha
  | some b =>
    rcases ha with ⟨h₁, h₂, h₃, h₄⟩; rcases (hs : fits r b) with ⟨h₅, h₆, h₇, h₈⟩
    simp only [add, fitsOpt, fits, meet, Option.elim_some, Int.cast_max, Int.cast_min, le_min_iff, max_le_iff]
    exact ⟨⟨h₁, h₅⟩, ⟨h₂, h₆⟩, ⟨h₃, h₇⟩, h₄, h₈⟩

theorem cost_le {r : RB} (hr : good r) {s : Option IB} (hs : fitsOpt r s) : (cost s : ℝ) ≤ vol r := by
  rcases hr with ⟨hx, hy⟩
  cases s with
  | none => simpa [cost, vol] using mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  | some a =>
    rcases (hs : fits r a) with ⟨h₁, h₂, h₃, h₄⟩
    simp [cost, vol]
    exact mul_le_mul (max_le (sub_nonneg.mpr hx) (by linarith)) (max_le (sub_nonneg.mpr hy) (by linarith))
      (le_max_left _ _) (sub_nonneg.mpr hx)

def zle (a b : ℤ) : Bool := decide (a ≤ b)

theorem zle_iff {a b : ℤ} : zle a b = true ↔ a ≤ b := decide_eq_true_iff

def has (s : Option IB) (a : IB) : Bool :=
  match s with
  | none => false
  | some b => zle a.x₀ b.x₀ && zle b.x₁ a.x₁ && zle a.y₀ b.y₀ && zle b.y₁ a.y₁

def check (q goal : ℤ) (s t : Option IB) : List IB → Bool
  | [] => zle (goal + 1) (q * (cost s + cost t))
  | a :: as => zle (goal + 1) (q * (cost s + cost t)) ||
      (if has s a || has t a then check q goal s t as
       else check q goal (add s a) t as && check q goal s (add t a) as)

theorem early {q goal : ℤ} (hq : 0 ≤ q) {A B : RB} (hA : good A) (hB : good B)
    {s t : Option IB} (hs : fitsOpt A s) (ht : fitsOpt B t) (h : goal < q * (cost s + cost t)) :
    (goal : ℝ) < q * (vol A + vol B) :=
  (mod_cast h : (goal : ℝ) < q * (cost s + cost t)).trans_le
    (mul_le_mul_of_nonneg_left (add_le_add (cost_le hA hs) (cost_le hB ht)) (mod_cast hq))

theorem check_sound {q goal : ℤ} (hq : 0 ≤ q) {A B : RB}
    (hA : good A) (hB : good B) (xs : List IB) (s t : Option IB)
    (hs : fitsOpt A s) (ht : fitsOpt B t)
    (hcov : ∀ p ∈ xs, fits A p ∨ fits B p) (hc : check q goal s t xs = true) :
    (goal : ℝ) < q * (vol A + vol B) := by
  induction xs generalizing s t with
  | nil => rw [check, zle_iff] at hc; exact early hq hA hB hs ht (by omega)
  | cons p ps ih =>
    simp only [check, Bool.or_eq_true, zle_iff] at hc
    rcases hc with hh | hh
    · exact early hq hA hB hs ht (by omega)
    · have htail := fun a (ha : a ∈ ps) => hcov a (List.mem_cons_of_mem _ ha)
      split at hh
      · exact ih s t hs ht htail hh
      · obtain ⟨h₁, h₂⟩ := Eq.mp (Bool.and_eq_true _ _) hh
        exact (hcov p List.mem_cons_self).elim
          (fun hp => ih (add s p) t (fits_add hs hp) ht htail h₁)
          fun hp => ih s (add t p) hs (fits_add ht hp) htail h₂

abbrev Pt := ℤ × ℤ

def projected (d k : ℤ) (p : Pt) : IB :=
  let x := d * p.1 + k * p.2
  let y := d * p.2 - k * p.1
  ⟨min x (x + p.2), max x (x + p.2), min y (y - p.1), max y (y - p.1)⟩

theorem between {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) (a b : ℤ) :
    (min a (a + b) : ℤ) ≤ (a : ℝ) + u * b ∧ (a : ℝ) + u * b ≤ (max a (a + b) : ℤ) := by
  rcases le_total 0 b with hb | hb
  · have hb' : (0 : ℝ) ≤ b := mod_cast hb
    simp only [min_eq_left (show a ≤ a + b by omega), max_eq_right (show a ≤ a + b by omega), Int.cast_add]
    exact ⟨by nlinarith, by nlinarith⟩
  · have hb' : (b : ℝ) ≤ 0 := mod_cast hb
    simp only [min_eq_right (show a + b ≤ a by omega), max_eq_left (show a + b ≤ a by omega), Int.cast_add]
    exact ⟨by nlinarith, by nlinarith⟩

def scale (d : ℝ) (r : RB) : RB := ⟨d * r.x₀, d * r.x₁, d * r.y₀, d * r.y₁⟩

def inside (r : RB) (t x y : ℝ) : Prop :=
  r.x₀ ≤ x + t * y ∧ x + t * y ≤ r.x₁ ∧ r.y₀ ≤ y - t * x ∧ y - t * x ≤ r.y₁

theorem proj_fits {r : RB} {d k : ℤ} (hd : (0 : ℝ) ≤ d) {t : ℝ}
    (hk : (k : ℝ) ≤ d * t) (hl : d * t ≤ (k : ℝ) + 1) (p : Pt)
    (hi : inside r t p.1 p.2) : fits (scale d r) (projected d k p) := by
  rcases hi with ⟨h₁, h₂, h₃, h₄⟩
  have hu : 0 ≤ (d : ℝ) * t - k := by linarith
  have hv : (d : ℝ) * t - k ≤ 1 := by linarith
  have hx := between hu hv (d * p.1 + k * p.2) p.2
  have hy := between hu hv (d * p.2 - k * p.1) (-p.1)
  dsimp [fits, scale, projected]; push_cast at hx hy ⊢; simp only [sub_eq_add_neg] at hx hy ⊢
  exact ⟨by nlinarith only [hx.2, mul_le_mul_of_nonneg_left h₁ hd],
    by nlinarith only [hx.1, mul_le_mul_of_nonneg_left h₂ hd],
    by nlinarith only [hy.2, mul_le_mul_of_nonneg_left h₃ hd],
    by nlinarith only [hy.1, mul_le_mul_of_nonneg_left h₄ hd]⟩

def slopeCheck (ps : List Pt) (D q num k : ℤ) : Bool :=
  check q (num * (D ^ 2 + max (k ^ 2) ((k + 1) ^ 2))) none none (ps.map (projected D k))

theorem slope_sound {ps : List Pt} {D q num k : ℤ} (hd : 0 < D) (hq : 0 ≤ q)
    (hn : 0 ≤ num) {A B : RB} (ha : good A) (hb : good B) {t : ℝ}
    (hk : (k : ℝ) ≤ D * t) (hl : D * t ≤ (k : ℝ) + 1)
    (hc : ∀ p ∈ ps, inside A t p.1 p.2 ∨ inside B t p.1 p.2)
    (hs : slopeCheck ps D q num k = true) :
    (num : ℝ) * (1 + t ^ 2) < q * (vol A + vol B) := by
  have hd' : (0 : ℝ) < D := mod_cast hd
  have sc (r : RB) (h : good r) : good (scale D r) :=
    ⟨mul_le_mul_of_nonneg_left h.1 hd'.le, mul_le_mul_of_nonneg_left h.2 hd'.le⟩
  have scaled := check_sound hq (sc A ha) (sc B hb) _ none none trivial trivial
    (fun z hz => let ⟨p, hp, e⟩ := List.mem_map.mp hz
      e ▸ (hc p hp).imp (proj_fits hd'.le hk hl p) (proj_fits hd'.le hk hl p)) hs
  have sqbd : ((D : ℝ) * t) ^ 2 ≤ max ((k : ℝ) ^ 2) (((k : ℝ) + 1) ^ 2) := by
    rcases le_total 0 ((D : ℝ) * t) with h | h
    · exact le_trans (by nlinarith only [h, hl]) (le_max_right _ _)
    · exact le_trans (by nlinarith only [h, hk]) (le_max_left _ _)
  push_cast at scaled
  have bound := mul_le_mul_of_nonneg_left (add_le_add (le_refl ((D : ℝ) ^ 2)) sqbd) (mod_cast hn : (0 : ℝ) ≤ num)
  refine lt_of_mul_lt_mul_left (a := (D : ℝ) ^ 2) ?_ (sq_nonneg _)
  calc (D : ℝ) ^ 2 * ((num : ℝ) * (1 + t ^ 2))
      = (num : ℝ) * ((D : ℝ) ^ 2 + (D * t) ^ 2) := by ring
    _ < (q : ℝ) * (vol (scale D A) + vol (scale D B)) := bound.trans_lt scaled
    _ = (D : ℝ) ^ 2 * ((q : ℝ) * (vol A + vol B)) := by unfold vol scale; dsimp; ring

def valid (ps : List Pt) (q n d k : ℤ) : Prop :=
  ∀ (A B : RB), good A → good B → ∀ (t : ℝ), (k : ℝ) ≤ d * t → d * t ≤ (k : ℝ) + 1 →
    (∀ p ∈ ps, inside A t p.1 p.2 ∨ inside B t p.1 p.2) →
    (n : ℝ) * (1 + t ^ 2) < q * (vol A + vol B)

theorem leaf {ps : List Pt} {q n d k : ℤ} (hd : 0 < d) (hq : 0 ≤ q) (hn : 0 ≤ n)
    (hs : slopeCheck ps d q n k = true) : valid ps q n d k :=
  fun _ _ hA hB _ hl hr hc => slope_sound hd hq hn hA hB hl hr hc hs

theorem node {ps : List Pt} {q n d k : ℤ}
    (h₁ : valid ps q n (2 * d) (2 * k)) (h₂ : valid ps q n (2 * d) (2 * k + 1)) :
    valid ps q n d k := fun A B hA hB t hl hr hc => by
  by_cases h : (2 : ℝ) * d * t ≤ 2 * k + 1
  · exact h₁ A B hA hB t (by push_cast; linarith) (by push_cast; linarith) hc
  · exact h₂ A B hA hB t (by push_cast; linarith) (by push_cast; linarith) hc

def evalTree (ps : List Pt) (q num : ℤ) (mask : ℕ) : ℕ → ℕ → ℤ → ℤ → Bool × ℕ
  | 0, pos, _, _ => (false, pos)
  | fuel + 1, pos, d, k =>
    if mask.testBit pos then
      match evalTree ps q num mask fuel (pos + 1) (2 * d) (2 * k) with
      | (true, p1) => evalTree ps q num mask fuel p1 (2 * d) (2 * k + 1)
      | (false, p1) => (false, p1)
    else (slopeCheck ps d q num k, pos + 1)

theorem evalTree_sound {ps : List Pt} {q num : ℤ} (hq : 0 ≤ q) (hn : 0 ≤ num) (mask : ℕ) :
    ∀ (fuel pos : ℕ) {d : ℤ}, 0 < d → ∀ (k : ℤ),
      (evalTree ps q num mask fuel pos d k).1 = true → valid ps q num d k
  | 0, _, _, _, _, hc => by simp [evalTree] at hc
  | fuel + 1, pos, d, hd, k, hc => by
    simp only [evalTree] at hc
    split_ifs at hc with hb
    · revert hc
      cases h1 : evalTree ps q num mask fuel (pos + 1) (2 * d) (2 * k) with
      | mk b1 p1 =>
        cases b1
        · simp
        · intro hc
          exact node (evalTree_sound hq hn mask fuel (pos + 1) (by omega) (2 * k) (by simp [h1]))
            (evalTree_sound hq hn mask fuel p1 (by omega) (2 * k + 1) hc)
    · exact leaf hd hq hn hc

def witnesses : List Pt := [(0,512), (1792,1536), (3072,3584), (768,3328), (1794,3442), (2432,2560), (384,1920), (896,1024), (243,1403), (1386,1304), (448,768), (534,2470), (2361,3505), (2787,3128), (2147,2104), (1162,1176), (171,1139), (1589,1420), (1452,3404), (2118,3478), (312,1656), (714,920), (2292,2336), (287,676), (1029,1100), (2597,2824), (1274,1240), (459,2195), (123,963), (2028,3468), (1992,1856), (623,868), (1687,1476), (1686,3430), (1491,1364), (182,616), (1920,3456), (1119,3367), (2253,3493), (1099,1140), (1605,3421), (1218,1208), (805,972), (1330,1272), (560,832), (1272,3384), (2073,3473), (225,1337), (1435,1332), (966,1064), (348,1788)]

def maskNeg : ℕ := 492173649750522622380400078984936371354501597247533103886145855
def maskPos : ℕ := 421591743303921777862143795681599

set_option maxHeartbeats 2000000 in
theorem trees_ok :
    (evalTree witnesses 100 (9501 * 256 ^ 2) maskNeg 250 0 1 (-1)).1 = true ∧
    (evalTree witnesses 100 (9501 * 256 ^ 2) maskPos 250 0 1 0).1 = true := by decide +kernel

theorem lowerNeg : valid witnesses 100 (9501 * 256 ^ 2) 1 (-1) :=
  evalTree_sound (by decide) (by decide) maskNeg 250 0 (by decide) (-1) trees_ok.1

theorem lowerPos : valid witnesses 100 (9501 * 256 ^ 2) 1 0 :=
  evalTree_sound (by decide) (by decide) maskPos 250 0 (by decide) 0 trees_ok.2

theorem common_lower {A B : RB} (ha : good A) (hb : good B) {t : ℝ}
    (ht₀ : -1 ≤ t) (ht₁ : t ≤ 1)
    (hc : ∀ p ∈ witnesses, inside A t ((p.1 : ℝ) / 256) ((p.2 : ℝ) / 256) ∨
      inside B t ((p.1 : ℝ) / 256) ((p.2 : ℝ) / 256)) :
    (95.01 : ℝ) * (1 + t ^ 2) < vol A + vol B := by
  let S : RB → RB := scale 256
  have sg (r : RB) (h : good r) : good (S r) :=
    ⟨mul_le_mul_of_nonneg_left h.1 (by norm_num), mul_le_mul_of_nonneg_left h.2 (by norm_num)⟩
  have si (r : RB) (p : Pt) (h : inside r t ((p.1 : ℝ) / 256) ((p.2 : ℝ) / 256)) :
      inside (S r) t p.1 p.2 := by
    rcases h with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨by dsimp [S, scale]; linarith, by dsimp [S, scale]; linarith,
      by dsimp [S, scale]; linarith, by dsimp [S, scale]; linarith⟩
  have hc' : ∀ p ∈ witnesses, inside (S A) t p.1 p.2 ∨ inside (S B) t p.1 p.2 :=
    fun p hp => (hc p hp).imp (si A p) (si B p)
  have hlarge : ((9501 * 256 ^ 2 : ℤ) : ℝ) * (1 + t ^ 2) < 100 * (vol (S A) + vol (S B)) := by
    by_cases h : t ≤ 0
    · exact lowerNeg (S A) (S B) (sg A ha) (sg B hb) t (by norm_num; linarith) (by norm_num; linarith) hc'
    · exact lowerPos (S A) (S B) (sg A ha) (sg B hb) t (by norm_num; linarith) (by norm_num; linarith) hc'
  norm_num [S, scale, vol] at hlarge ⊢; linarith

end RectCertificate

namespace Mixed337315
open OMA.S_mo_337315 RectCertificate

def half (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 ≤ c}
def box : Set (ℝ × ℝ) := Set.Icc (0, 2) (12, 14)
def body : Set (ℝ × ℝ) := (((box ∩ half 4 (-7) (-14)) ∩ half 8 (-5) 26)
    ∩ half (-1) 9 114) ∩ half (-11) 3 6

theorem half_closed (a b c : ℝ) : IsClosed (half a b c) := isClosed_le (by fun_prop) continuous_const

theorem half_convex (a b c : ℝ) : Convex ℝ (half a b c) := fun x hx y hy u v hu hv huv => by
  change a * x.1 + b * x.2 ≤ c at hx; change a * y.1 + b * y.2 ≤ c at hy
  show a * (u * x.1 + v * y.1) + b * (u * x.2 + v * y.2) ≤ c
  calc a * (u * x.1 + v * y.1) + b * (u * x.2 + v * y.2)
      = u * (a * x.1 + b * x.2) + v * (a * y.1 + b * y.2) := by ring
    _ ≤ u * c + v * c := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    _ = c := by linear_combination c * huv

theorem body_compact : IsCompact body :=
  (isCompact_Icc : IsCompact box).of_isClosed_subset
    ((((isClosed_Icc.inter (half_closed _ _ _)).inter (half_closed _ _ _)).inter
      (half_closed _ _ _)).inter (half_closed _ _ _))
    fun _ hp => hp.1.1.1.1

theorem box_convex : Convex ℝ box := fun x ⟨⟨hx₀, hx₁⟩, hx₂, hx₃⟩ y ⟨⟨hy₀, hy₁⟩, hy₂, hy₃⟩ u v hu hv huv => by
  change 0 ≤ x.1 at hx₀; change 2 ≤ x.2 at hx₁; change x.1 ≤ 12 at hx₂; change x.2 ≤ 14 at hx₃
  change 0 ≤ y.1 at hy₀; change 2 ≤ y.2 at hy₁; change y.1 ≤ 12 at hy₂; change y.2 ≤ 14 at hy₃
  exact ⟨⟨by change 0 ≤ u * x.1 + v * y.1; nlinarith, by change 2 ≤ u * x.2 + v * y.2; nlinarith⟩,
    by change u * x.1 + v * y.1 ≤ 12; nlinarith, by change u * x.2 + v * y.2 ≤ 14; nlinarith⟩

theorem body_convex : Convex ℝ body :=
  (((box_convex.inter (half_convex _ _ _)).inter (half_convex _ _ _)).inter
    (half_convex _ _ _)).inter (half_convex _ _ _)

theorem body_open_part : (interior body).Nonempty := by
  let U : Set (ℝ × ℝ) := Set.Ioo (3 : ℝ) 4 ×ˢ Set.Ioo (6 : ℝ) 7
  have hsub : U ⊆ body := fun ⟨_, _⟩ ⟨⟨_, _⟩, _, _⟩ => by
    refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [half, Set.mem_ofPred_eq] <;> linarith
  exact ⟨(7 / 2, 13 / 2), interior_maximal hsub (isOpen_Ioo.prod isOpen_Ioo) (by norm_num [U])⟩

noncomputable def angled : Fin 2 → Rectangle := ![
  ⟨-5 / 8, -307 / 256, 13 / 4, 811 / 104, 43 / 2⟩,
  ⟨-3 / 11, -6 / 11, 39 / 11, 2, 247 / 16⟩]

theorem angled_covers : Covers body angled := by
  refine ⟨fun i => by fin_cases i <;> norm_num [angled, Rectangle.valid, Matrix.cons_val_zero, Matrix.cons_val_one], ?_⟩
  rintro ⟨x, y⟩ ⟨⟨⟨⟨_, h₁⟩, h₂⟩, h₃⟩, h₄⟩
  change 4 * x + -7 * y ≤ -14 at h₁; change 8 * x + -5 * y ≤ 26 at h₂
  change -1 * x + 9 * y ≤ 114 at h₃; change -11 * x + 3 * y ≤ 6 at h₄
  by_cases cut : -11 * x + 3 * y + 39 ≤ 0
  · refine ⟨0, ?_⟩; norm_num [Rectangle.contains, angled]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨1, ?_⟩; norm_num [Rectangle.contains, angled]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem angled_area : (∑ i, (angled i).area) = (109920 : ℝ) / 1157 := by
  norm_num [Fin.sum_univ_two, angled, Rectangle.area]

def inScaledBody (p : Pt) : Bool :=
  decide (0 ≤ p.1 ∧ 512 ≤ p.2 ∧ p.1 ≤ 3072 ∧ p.2 ≤ 3584 ∧
    4 * p.1 - 7 * p.2 ≤ -3584 ∧ 8 * p.1 - 5 * p.2 ≤ 6656 ∧
    -p.1 + 9 * p.2 ≤ 29184 ∧ -11 * p.1 + 3 * p.2 ≤ 1536)

theorem all_scaled : witnesses.all inScaledBody = true := by decide +kernel

theorem witness_mem {p : Pt} (hp : p ∈ witnesses) : ((p.1 : ℝ) / 256, (p.2 : ℝ) / 256) ∈ body := by
  have h := List.all_eq_true.mp all_scaled p hp
  simp only [inScaledBody, decide_eq_true_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have q0 : (0 : ℝ) ≤ p.1 := mod_cast h0; have q1 : (512 : ℝ) ≤ p.2 := mod_cast h1
  have q2 : (p.1 : ℝ) ≤ 3072 := mod_cast h2; have q3 : (p.2 : ℝ) ≤ 3584 := mod_cast h3
  have q4 : 4 * (p.1 : ℝ) - 7 * (p.2 : ℝ) ≤ -3584 := mod_cast h4
  have q5 : 8 * (p.1 : ℝ) - 5 * (p.2 : ℝ) ≤ 6656 := mod_cast h5
  have q6 : -(p.1 : ℝ) + 9 * (p.2 : ℝ) ≤ 29184 := mod_cast h6
  have q7 : -11 * (p.1 : ℝ) + 3 * (p.2 : ℝ) ≤ 1536 := mod_cast h7
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> simp only [half, Set.mem_ofPred_eq] <;> linarith

end Mixed337315

open OMA.S_mo_337315 Mixed337315

private def measuredBounds (r : Rectangle) : RectCertificate.RB := ⟨r.left, r.right, r.bottom, r.top⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337315.main) := fun claim => by
  obtain ⟨r, hr, hparallel, _, hbest⟩ := claim body body_compact body_convex body_open_part 2 (by decide)
  let t := (r 0).slope
  have heq : (r 1).slope = (r 0).slope := hparallel 1 0
  have gr (i : Fin 2) : RectCertificate.good (measuredBounds (r i)) := ⟨(hr.1 i).2.2.1.le, (hr.1 i).2.2.2.le⟩
  have hc (p : RectCertificate.Pt) (hp : p ∈ RectCertificate.witnesses) :
      RectCertificate.inside (measuredBounds (r 0)) t ((p.1 : ℝ) / 256) ((p.2 : ℝ) / 256) ∨
      RectCertificate.inside (measuredBounds (r 1)) t ((p.1 : ℝ) / 256) ((p.2 : ℝ) / 256) := by
    obtain ⟨i, hi⟩ := hr.2 _ (witness_mem hp)
    fin_cases i
    · exact Or.inl hi
    · change (r 1).contains ((p.1 : ℝ) / 256, (p.2 : ℝ) / 256) at hi
      exact Or.inr (by simpa only [Rectangle.contains, heq, t, measuredBounds, RectCertificate.inside] using hi)
  have hlow := RectCertificate.common_lower (gr 0) (gr 1) (hr.1 0).1 (hr.1 0).2.1 hc
  have htop := hbest angled angled_covers
  rw [angled_area, Fin.sum_univ_two] at htop; unfold Rectangle.area at htop; rw [heq, ← add_div] at htop
  have hbound := (div_le_iff₀ (by positivity : 0 < 1 + (r 0).slope ^ 2)).mp htop
  dsimp [t, measuredBounds, RectCertificate.vol] at hlow
  nlinarith [sq_nonneg (r 0).slope]
