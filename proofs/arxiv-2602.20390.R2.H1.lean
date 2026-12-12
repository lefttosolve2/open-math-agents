import OMAReductions.R_arxiv_2602_20390_R2
import Mathlib

namespace PivotFive
noncomputable section
open OMA.S_arxiv_2602_20390
private def ev (a : List ℤ) (x : ℝ) := a.foldr (fun c v => (c : ℝ) + x * v) 0
private theorem ev_cons (c : ℤ) (a : List ℤ) (x : ℝ) :
    ev (c :: a) x = c + x * ev a x := rfl

private def add : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x+y) :: add a b

private theorem ev_add (a b : List ℤ) (t : ℝ) : ev (add a b) t = ev a t + ev b t := by
  induction a generalizing b with
  | nil => simp [add, ev]
  | cons x a ih =>
    cases b with
    | nil => simp [add, ev]
    | cons y b => simp only [add, ev_cons, Int.cast_add, ih]; ring

private def scale (c : ℤ) (a : List ℤ) := a.map (c * ·)
private theorem ev_scale (c : ℤ) (a : List ℤ) (t : ℝ) :
    ev (scale c a) t = c * ev a t := by
  induction a with
  | nil => simp [ev, scale]
  | cons x a ih =>
    change (↑(c*x) : ℝ) + t * ev (scale c a) t = c * (x + t * ev a t)
    rw [Int.cast_mul, ih]; ring

private def linear (c d : ℤ) (a : List ℤ) := add (scale c a) (0 :: scale d a)
private theorem ev_linear (c d : ℤ) (a : List ℤ) (t : ℝ) :
    ev (linear c d a) t = (c + d*t) * ev a t := by
  simp only [linear, ev_add, ev_cons, Int.cast_zero, zero_add, ev_scale]; ring

/-- Homogenized Horner evaluation at (4+5t)/(1+t). -/
private def transform : List ℤ → List ℤ × List ℤ
  | [] => ([], [1])
  | c :: a =>
    let (p,q) := transform a
    let d := linear 1 1 q
    (add (scale c d) (linear 4 5 p), d)

private theorem transformed (a : List ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ev (transform a).2 t > 0 ∧
    ev (transform a).1 t = ev (transform a).2 t * ev a ((4+5*t)/(1+t)) := by
  induction a with
  | nil => simp [transform, ev]
  | cons c a ih =>
    obtain ⟨hq,hp⟩ := ih
    change 0 < ev (linear 1 1 (transform a).2) t ∧
      ev (add (scale c (linear 1 1 (transform a).2)) (linear 4 5 (transform a).1)) t =
        ev (linear 1 1 (transform a).2) t * ev (c :: a) ((4+5*t)/(1+t))
    simp only [ev_add, ev_scale, ev_linear, Int.cast_one, one_mul, Int.cast_ofNat, ev_cons, hp]
    constructor
    · positivity
    · field_simp [show 1+t ≠ 0 by linarith]

private def shape : List ℤ → Bool
  | [] => true
  | c :: a => if c < 0 then shape a else a.all (fun v => decide (0 ≤ v))

private theorem all_mono (a : List ℤ) (ha : ∀ c ∈ a, 0 ≤ c)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ ev a x ∧ ev a x ≤ ev a y := by
  induction a with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons c a ih =>
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast ha c (by simp)
    obtain ⟨hs,hm⟩ := ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    simp only [ev_cons]
    exact ⟨by positivity, add_le_add_right (mul_le_mul hxy hm hs (hx.trans hxy)) _⟩

private theorem shape_mono (a : List ℤ) (ha : shape a = true)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hval : 0 ≤ ev a x) : ev a x ≤ ev a y := by
  induction a with
  | nil => rfl
  | cons c a ih =>
    by_cases hc : c < 0
    · have hn : (c : ℝ) < 0 := by exact_mod_cast hc
      rw [ev_cons] at hval
      have hp : 0 < ev a x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le h]
      have hm := ih (by simpa [shape, hc] using ha) hp.le
      simp only [ev_cons]
      exact add_le_add_right (mul_le_mul hxy.le hm hp.le (hx.le.trans hxy.le)) _
    · have hrest : ∀ k ∈ a, 0 ≤ k := by simpa [shape, hc, List.all_eq_true] using ha
      exact (all_mono (c :: a) (by simpa using And.intro (le_of_not_gt hc) hrest) hx.le hxy.le).2

private theorem one_crossing (c : ℤ) (a : List ℤ) (hc : c < 0) (ha : shape a = true)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hz : ev (c :: a) x = 0) :
    0 < ev (c :: a) y := by
  have hneg : (c : ℝ) < 0 := by exact_mod_cast hc
  rw [ev_cons] at hz ⊢
  have hp : 0 < ev a x := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le h]
  have hm := shape_mono a ha hx hxy hp.le
  nlinarith [mul_lt_mul_of_pos_right hxy hp, mul_le_mul_of_nonneg_left hm (hx.le.trans hxy.le)]

private def crossingShape : List ℤ → Bool
  | [] => false
  | c :: a => decide (c < 0) && shape a

set_option maxRecDepth 8192 in
private theorem computed_shape : crossingShape (transform coefficients).1 = true := by decide +kernel

private theorem separated {x y : ℝ} (hx : 4 < x) (hy : y < 5) (hlt : x < y)
    (hroot : pivotPolynomial x = 0) : pivotPolynomial y ≠ 0 := by
  let u := (x-4)/(5-x)
  let v := (y-4)/(5-y)
  have hdx : 0 < 5-x := by linarith
  have hdy : 0 < 5-y := by linarith
  have hu : 0 < u := div_pos (by linarith) hdx
  have huv : u < v := by
    dsimp [u,v]
    apply (div_lt_div_iff₀ hdx hdy).2
    nlinarith
  have coord (w : ℝ) (hw : w < 5) : (4+5*((w-4)/(5-w)))/(1+(w-4)/(5-w)) = w := by
    have hd : (5-w) ≠ 0 := by linarith
    field_simp [hd]; ring
  have h1 := (transformed coefficients u hu.le).2
  have h2 := (transformed coefficients v (hu.trans huv).le).2
  change ev coefficients x = 0 at hroot
  rw [show (4+5*u)/(1+u) = x from coord x (hlt.trans hy), hroot, mul_zero] at h1
  intro hz
  change ev coefficients y = 0 at hz
  rw [show (4+5*v)/(1+v) = y from coord y hy, hz, mul_zero] at h2
  have h := computed_shape
  cases he : (transform coefficients).1 with
  | nil => simp [he, crossingShape] at h
  | cons c a =>
    simp only [he, crossingShape, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [he] at h1 h2
    exact (one_crossing c a h.1 h.2 hu huv h1).ne' h2

private def ratEval (p q : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: a =>
    let (v,d) := ratEval p q a
    (c * (q*d) + p*v, q*d)

private theorem ratEval_spec (p q : ℤ) (hq : 0 < q) (a : List ℤ) :
    0 < ((ratEval p q a).2 : ℝ) ∧
    ((ratEval p q a).1 : ℝ) = ((ratEval p q a).2 : ℝ) * ev a (p / (q : ℝ)) := by
  induction a with
  | nil => simp [ratEval, ev]
  | cons c a ih =>
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    simp only [ratEval, Int.cast_add, Int.cast_mul, ev_cons]
    constructor
    · exact mul_pos hqr ih.1
    · rw [ih.2]; field_simp [ne_of_gt hqr]

private theorem continuous_ev (a : List ℤ) : Continuous (ev a) := by
  induction a with
  | nil => exact continuous_const
  | cons c a ih => exact continuous_const.add (continuous_id.mul ih)

set_option maxRecDepth 8192 in
private theorem negative_at (p q : ℤ) (hq : 0 < q)
    (h : (ratEval p q coefficients).1 < 0) : pivotPolynomial (p / (q : ℝ)) < 0 := by
  obtain ⟨hd,he⟩ := ratEval_spec p q hq coefficients
  have hh : (((ratEval p q coefficients).1 : ℤ) : ℝ) < 0 := by exact_mod_cast h
  rw [he] at hh
  by_contra! h; exact (not_lt_of_ge (mul_nonneg hd.le (show 0 ≤ ev coefficients (p / (q : ℝ)) from h))) hh

set_option maxRecDepth 8192 in
private theorem positive_at (p q : ℤ) (hq : 0 < q)
    (h : 0 < (ratEval p q coefficients).1) : 0 < pivotPolynomial (p / (q : ℝ)) := by
  obtain ⟨hd,he⟩ := ratEval_spec p q hq coefficients
  have hh : (0 : ℝ) < ((ratEval p q coefficients).1 : ℤ) := by exact_mod_cast h
  rw [he] at hh
  exact (mul_pos_iff_of_pos_left hd).1 hh

set_option maxRecDepth 8192 in
theorem isolated :
    ∃ g : ℝ, g ∈ Set.Ioo (4132517078632472854 / 1000000000000000000) (4132517078632472855 / 1000000000000000000) ∧
      pivotPolynomial g = 0 ∧ ∀ x ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial x = 0 → x = g := by
  have lo := negative_at 4132517078632472854 1000000000000000000 (by decide) (by decide +kernel)
  have hi := positive_at 4132517078632472855 1000000000000000000 (by decide) (by decide +kernel)
  have left := negative_at 4 1 (by decide) (by decide +kernel)
  have right := positive_at 5 1 (by decide) (by decide +kernel)
  push_cast at lo hi left right
  simp only [div_one] at left right
  have hc : Continuous pivotPolynomial := continuous_ev coefficients
  obtain ⟨g,hg,hz⟩ := intermediate_value_Ioo (by norm_num : (4132517078632472854/1000000000000000000:ℝ) ≤ 4132517078632472855/1000000000000000000)
    hc.continuousOn (show 0 ∈ Set.Ioo _ _ from ⟨lo,hi⟩)
  refine ⟨g,hg,hz,?_⟩
  intro x hx he
  have h4 : 4 < x := lt_of_le_of_ne hx.1 (by intro h; subst x; linarith)
  have h5 : x < 5 := lt_of_le_of_ne hx.2 (by intro h; subst x; linarith)
  obtain ⟨hl,hr⟩ := hg
  rcases lt_trichotomy x g with h|h|h
  · exact False.elim (separated h4 (by linarith) h he hz)
  · exact h
  · exact False.elim (separated (by linarith) h5 h hz he)

theorem positive_after {g x : ℝ} (h4 : 4 < g)
    (hu : ∀ y ∈ Set.Icc (4 : ℝ) 5, pivotPolynomial y = 0 → y = g)
    (hx : g < x) (hx5 : x ≤ 5) : 0 < pivotPolynomial x := by
  have h5 := positive_at 5 1 (by decide) (by decide +kernel)
  norm_num only [Int.cast_ofNat, Int.cast_one, div_one] at h5
  by_contra! hn
  have hc : Continuous pivotPolynomial := continuous_ev coefficients
  obtain ⟨y,hy,hz⟩ := intermediate_value_Icc hx5 hc.continuousOn
    (show 0 ∈ Set.Icc _ _ from ⟨hn,h5.le⟩)
  have he := hu y ⟨(h4.trans hx).le.trans hy.1,hy.2⟩ hz
  linarith [hy.1]

end
end PivotFive

theorem OMA.solution : OMA.R_arxiv_2602_20390_R2.H1 := by
  obtain ⟨g,hg,hz,hu⟩ := PivotFive.isolated
  exact ⟨g,hg,hz,hu,fun _ hx h5 => PivotFive.positive_after (lt_trans (by norm_num) hg.1) hu hx h5⟩
