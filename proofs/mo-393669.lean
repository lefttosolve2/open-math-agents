import OMAStatements.S_mo_393669
import Mathlib

namespace H393669
open OMA.S_mo_393669 EuclideanGeometry

def Nf (p q r s : ℂ) : ℂ := q * r * (p - s)
def Mf (p q r s : ℂ) : ℂ := p - s
def Df (p q r s : ℂ) : ℂ := p * r - q * s

def row (N M D N' M' D' : ℂ) : Fin 3 → ℂ :=
  ![M * D' - M' * D, -(N * D' - N' * D), N * M' - M * N']

theorem core (a0 a1 a2 a3 a4 a5 : ℂ) :
    Matrix.det (Matrix.of ![
      row (Nf a4 a5 a0 a1) (Mf a4 a5 a0 a1) (Df a4 a5 a0 a1) (Nf a1 a2 a3 a4) (Mf a1 a2 a3 a4) (Df a1 a2 a3 a4),
      row (Nf a5 a0 a1 a2) (Mf a5 a0 a1 a2) (Df a5 a0 a1 a2) (Nf a2 a3 a4 a5) (Mf a2 a3 a4 a5) (Df a2 a3 a4 a5),
      row (Nf a0 a1 a2 a3) (Mf a0 a1 a2 a3) (Df a0 a1 a2 a3) (Nf a3 a4 a5 a0) (Mf a3 a4 a5 a0) (Df a3 a4 a5 a0)]) = 0 := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, row, Nf, Mf, Df, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
  ring

noncomputable def zc (c : Pl) (R : ℝ) (P : Pl) : ℂ := (⟨P 0 - c 0, P 1 - c 1⟩ : ℂ) / (R : ℂ)

lemma dist_sq (P Q : Pl) : dist P Q ^ 2 = (P 0 - Q 0) ^ 2 + (P 1 - Q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma zc_sub (c : Pl) (R : ℝ) (P Q : Pl) :
    zc c R P - zc c R Q = (⟨P 0 - Q 0, P 1 - Q 1⟩ : ℂ) / (R : ℂ) := by
  unfold zc
  rw [← sub_div]
  congr 1
  apply Complex.ext <;> simp

lemma dist_zc (c : Pl) (R : ℝ) (hR : 0 < R) (P Q : Pl) :
    (zc c R P - zc c R Q) * (starRingEnd ℂ) (zc c R P - zc c R Q) = ((dist P Q / R) ^ 2 : ℝ) := by
  rw [Complex.mul_conj, zc_sub, map_div₀, Complex.normSq_ofReal, Complex.normSq_mk, div_pow, dist_sq]
  have : R ≠ 0 := hR.ne'
  push_cast
  field_simp

lemma zc_inv (c : Pl) (R : ℝ) (hR : 0 < R) (x : Pl) (hx : x ≠ c) :
    zc c R (inversion c R x) = ((starRingEnd ℂ) (zc c R x))⁻¹ := by
  have hd : dist x c ≠ 0 := dist_ne_zero.2 hx
  have hd2 := dist_sq x c
  have hR0 : R ≠ 0 := hR.ne'
  unfold zc
  rw [map_div₀, Complex.conj_ofReal]
  have e0 : (inversion c R x) 0 = (R / dist x c) ^ 2 * (x 0 - c 0) + c 0 := by
    simp [inversion]
  have e1 : (inversion c R x) 1 = (R / dist x c) ^ 2 * (x 1 - c 1) + c 1 := by
    simp [inversion]
  rw [e0, e1, inv_div]
  have hne : (starRingEnd ℂ) (⟨x 0 - c 0, x 1 - c 1⟩ : ℂ) ≠ 0 := by
    intro h
    rw [map_eq_zero] at h
    apply hd
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    have : dist x c ^ 2 = 0 := by rw [hd2, h0, h1]; ring
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  rw [eq_div_iff hne]
  apply Complex.ext <;> simp <;> field_simp <;> nlinarith [hd2]

lemma line_param (L : AffineSubspace ℝ Pl) (hL : Module.finrank ℝ L.direction = 1)
    (A B X : Pl) (hA : A ∈ L) (hB : B ∈ L) (hX : X ∈ L) (hAB : A ≠ B) :
    ∃ t : ℝ, X -ᵥ A = t • (B -ᵥ A) := by
  have hv : B -ᵥ A ∈ L.direction := AffineSubspace.vsub_mem_direction hB hA
  have hw : X -ᵥ A ∈ L.direction := AffineSubspace.vsub_mem_direction hX hA
  have hnz : (⟨B -ᵥ A, hv⟩ : L.direction) ≠ 0 := by
    intro h
    apply hAB
    have := congrArg Subtype.val h
    simp only [ZeroMemClass.coe_zero] at this
    exact (vsub_eq_zero_iff_eq.1 this).symm
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hL ⟨X -ᵥ A, hw⟩
  exact ⟨t, (congrArg Subtype.val ht).symm⟩

lemma zc_param (c : Pl) (R : ℝ) (A B X : Pl) (t : ℝ) (h : X -ᵥ A = t • (B -ᵥ A)) :
    zc c R X = zc c R A + t * (zc c R B - zc c R A) := by
  have h0 := congrArg (fun v : Pl => v 0) h
  have h1 := congrArg (fun v : Pl => v 1) h
  simp at h0 h1
  rw [zc_sub]
  unfold zc
  rw [mul_div_assoc', ← add_div]
  congr 1
  apply Complex.ext <;> simp <;> linarith

lemma line_eq (p q x : ℂ) (t : ℝ) (hp : p * (starRingEnd ℂ) p = 1) (hq : q * (starRingEnd ℂ) q = 1)
    (hx : x = p + t * (q - p)) : x + p * q * (starRingEnd ℂ) x = p + q := by
  have hcx : (starRingEnd ℂ) x = (starRingEnd ℂ) p + t * ((starRingEnd ℂ) q - (starRingEnd ℂ) p) := by
    rw [hx]; simp [map_add, map_mul, map_sub, Complex.conj_ofReal]
  rw [hcx, hx]
  linear_combination (q - t * q) * hp + (t * p) * hq

lemma zc_center (c : Pl) (R : ℝ) : zc c R c = 0 := by
  unfold zc
  have : (⟨c 0 - c 0, c 1 - c 1⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  rw [this, zero_div]

lemma unit_of_dist (c : Pl) (R : ℝ) (hR : 0 < R) (P : Pl) (h : dist P c = R) :
    zc c R P * (starRingEnd ℂ) (zc c R P) = 1 := by
  have := dist_zc c R hR P c
  rw [zc_center, sub_zero, h, div_self hR.ne'] at this
  simpa using this

lemma line_eq_span (L : AffineSubspace ℝ Pl) (hL : Module.finrank ℝ L.direction = 1)
    (A B : Pl) (hA : A ∈ L) (hB : B ∈ L) (hAB : A ≠ B) : line[ℝ, A, B] = L := by
  have hle : line[ℝ, A, B] ≤ L := by
    apply affineSpan_le.2
    intro x hx
    rcases hx with rfl | hx
    · exact hA
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hB
  have hi : AffineIndependent ℝ ![A, B] := affineIndependent_of_ne ℝ hAB
  have hf : Module.finrank ℝ (vectorSpan ℝ (Set.range ![A, B])) = 1 := by
    have := hi.finrank_vectorSpan (n := 1) (by simp)
    exact this
  have hr : Set.range ![A, B] = {A, B} := by
    ext x; simp [eq_comm, or_comm]
  rw [hr] at hf
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ ⟨A, left_mem_affineSpan_pair ℝ A B⟩ hle
  apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
  rw [direction_affineSpan, hf, hL]

/-- Pure algebra: the center of the inverted circle. Variables with b are the conjugates. -/
lemma solve_o (p q r s pb qb rb sb w wb o ob : ℂ)
    (hp : p * pb = 1) (hq : q * qb = 1) (hr : r * rb = 1) (hs : s * sb = 1)
    (hw1 : w + p * q * wb = p + q) (hw2 : w + r * s * wb = r + s)
    (hD : p * q - r * s ≠ 0) (hw0 : wb ≠ 0) (hw0' : w ≠ 0)
    (hqr : q ≠ r) (hqs : q ≠ s) (hpr : p ≠ r)
    (h1 : (o - q) * (ob - qb) = (o - r) * (ob - rb))
    (h2 : (o - q) * (ob - qb) = (o - wb⁻¹) * (ob - w⁻¹)) :
    p * r - q * s ≠ 0 ∧ ob = (p - s) / (p * r - q * s) ∧ o = q * r * ((p - s) / (p * r - q * s)) := by
  have hq0 : q ≠ 0 := left_ne_zero_of_mul_eq_one hq
  have hr0 : r ≠ 0 := left_ne_zero_of_mul_eq_one hr
  have hqb : qb = q⁻¹ := eq_inv_of_mul_eq_one_right hq
  have hrb : rb = r⁻¹ := eq_inv_of_mul_eq_one_right hr
  subst hqb hrb
  have e1 : (q - r) * (o - q * r * ob) = 0 := by
    field_simp at h1
    linear_combination h1
  have ho : o = q * r * ob := by
    have := mul_eq_zero.1 e1
    rcases this with h | h
    · exact absurd (sub_eq_zero.1 h) hqr
    · exact sub_eq_zero.1 h
  subst ho
  have hwb : wb = (p + q - r - s) / (p * q - r * s) := by
    field_simp; linear_combination hw1 - hw2
  have hw : w = (p * q * (r + s) - r * s * (p + q)) / (p * q - r * s) := by
    field_simp; linear_combination p * q * hw2 - r * s * hw1
  have h3 : w * wb * ((r * ob - 1) * (q * ob - 1)) = (q * r * ob * wb - 1) * (ob * w - 1) := by
    field_simp at h2
    linear_combination h2
  have e2 : (q - s) * (q - r) * (p - r) * ((p * r - q * s) * ob - (p - s)) = 0 := by
    rw [hw, hwb] at h3
    field_simp at h3
    linear_combination h3
  have hf : (p * r - q * s) * ob - (p - s) = 0 := by
    rcases mul_eq_zero.1 e2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd (sub_eq_zero.1 h) hqs
        · exact absurd (sub_eq_zero.1 h) hqr
      · exact absurd (sub_eq_zero.1 h) hpr
    · exact h
  have hE : p * r - q * s ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_sub, neg_eq_zero, sub_eq_zero] at hf
    subst hf
    apply hqr
    have : p * (r - q) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (left_ne_zero_of_mul_eq_one hp)
    · exact (sub_eq_zero.1 h).symm
  have hob : ob = (p - s) / (p * r - q * s) := by
    rw [eq_div_iff hE]; linear_combination hf
  exact ⟨hE, hob, by rw [hob]⟩

lemma zc_inj (c : Pl) (R : ℝ) (hR : 0 < R) (P Q : Pl) (h : zc c R P = zc c R Q) : P = Q := by
  have := dist_zc c R hR P Q
  rw [h, sub_self, zero_mul] at this
  have h2 : (dist P Q / R) ^ 2 = 0 := by exact_mod_cast this.symm
  have : dist P Q / R = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  rw [div_eq_zero_iff] at this
  rcases this with h | h
  · exact dist_eq_zero.1 h
  · exact absurd h hR.ne'

lemma line_of_image (c o : Pl) (R r : ℝ) (hR : 0 < R) (hco : dist c o = r) (x : Pl)
    (hx : dist x o = r) (hxc : x ≠ c) :
    (starRingEnd ℂ) (zc c R o) * zc c R (inversion c R x) +
      zc c R o * (starRingEnd ℂ) (zc c R (inversion c R x)) = 1 := by
  rw [zc_inv c R hR x hxc]
  have h1 := dist_zc c R hR x o
  have h2 := dist_zc c R hR c o
  rw [hx] at h1
  rw [hco, zc_center] at h2
  have hX : zc c R x ≠ 0 := by
    intro h; apply hxc; apply zc_inj c R hR; rw [h, zc_center]
  have hXb : (starRingEnd ℂ) (zc c R x) ≠ 0 := by rwa [map_ne_zero]
  simp only [map_sub, map_inv₀, Complex.conj_conj, map_zero] at h1 h2 ⊢
  field_simp
  linear_combination h2 - h1

noncomputable def pt (O : Pl) (a b : ℝ) : Pl := WithLp.toLp 2 ![O 0 + a, O 1 + b]

lemma pt_dist (O : Pl) (a b : ℝ) : dist (pt O a b) O ^ 2 = a ^ 2 + b ^ 2 := by
  rw [dist_sq]; simp [pt]

lemma pt_zc (c O : Pl) (R : ℝ) (a b : ℝ) :
    zc c R (pt O a b) = zc c R O + (⟨a, b⟩ : ℂ) / (R : ℂ) := by
  unfold zc; rw [← add_div]; congr 1; apply Complex.ext <;> simp [pt] <;> ring

lemma no_sphere_in_line (c O : Pl) (R s : ℝ) (hR : 0 < R) (hs : 0 < s) (U : ℂ) (hU : U ≠ 0)
    (h : ∀ y ∈ Metric.sphere O s, y = c ∨
      (starRingEnd ℂ) U * zc c R y + U * (starRingEnd ℂ) (zc c R y) = 1) : False := by
  have mem : ∀ a b : ℝ, a ^ 2 + b ^ 2 = s ^ 2 → pt O a b ∈ Metric.sphere O s := by
    intro a b hab
    rw [Metric.mem_sphere]
    have := pt_dist O a b
    rw [hab] at this
    exact (sq_eq_sq₀ dist_nonneg hs.le).1 this
  have conv : ∀ a b : ℝ, (pt O a b = c ∨
      (starRingEnd ℂ) U * zc c R (pt O a b) + U * (starRingEnd ℂ) (zc c R (pt O a b)) = 1) →
      ((zc c R O).re + a / R = 0 ∧ (zc c R O).im + b / R = 0) ∨
      U.re * ((zc c R O).re + a / R) + U.im * ((zc c R O).im + b / R) = 1 / 2 := by
    intro a b hy
    rcases hy with hy | hy
    · left
      have := congrArg (zc c R) hy
      rw [zc_center, pt_zc] at this
      have h0 := congrArg Complex.re this
      have h1 := congrArg Complex.im this
      simp [Complex.div_re, Complex.div_im] at h0 h1
      constructor
      · field_simp at h0 ⊢; linarith
      · field_simp at h1 ⊢; linarith
    · right
      rw [pt_zc] at hy
      have h0 := congrArg Complex.re hy
      simp [Complex.div_re, Complex.div_im] at h0
      field_simp at h0 ⊢
      linarith
  have e1 := conv s 0 (h _ (mem s 0 (by ring)))
  have e2 := conv (-s) 0 (h _ (mem (-s) 0 (by ring)))
  have e3 := conv 0 s (h _ (mem 0 s (by ring)))
  have e4 := conv 0 (-s) (h _ (mem 0 (-s) (by ring)))
  have ht : 0 < s / R := div_pos hs hR
  have hU' : U.re ≠ 0 ∨ U.im ≠ 0 := by
    by_contra hc; push Not at hc; apply hU; apply Complex.ext <;> simp [hc.1, hc.2]
  simp only [neg_div, zero_div, add_zero] at e1 e2 e3 e4
  set t := s / R
  set x := (zc c R O).re
  set y := (zc c R O).im
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
    rcases e4 with e4 | e4 <;>
    first
    | (exfalso; linarith [e1.1, e1.2, e2.1, e2.2])
    | (exfalso; linarith [e1.1, e1.2, e3.1, e3.2])
    | (exfalso; linarith [e1.1, e1.2, e4.1, e4.2])
    | (exfalso; linarith [e2.1, e2.2, e3.1, e3.2])
    | (exfalso; linarith [e2.1, e2.2, e4.1, e4.2])
    | (exfalso; linarith [e3.1, e3.2, e4.1, e4.2])
    | skip
  all_goals exfalso
  all_goals rcases hU' with hu | hu
  all_goals apply hu
  all_goals first
    | (have k1 : U.re * t = 0 := by nlinarith
       rcases mul_eq_zero.1 k1 with k | k
       · exact k
       · linarith)
    | (have k1 : U.im * t = 0 := by nlinarith
       rcases mul_eq_zero.1 k1 with k | k
       · exact k
       · linarith)

/-- Per triangle: the complex coordinate of O k. -/
lemma center_formula (L : Fin 6 → AffineSubspace ℝ Pl) (V W O : Fin 6 → Pl) (c : Pl) (R : ℝ)
    (hL : ∀ k, Module.finrank ℝ (L k).direction = 1)
    (hne : ∀ i j, i ≠ j → L i ≠ L j)
    (hV : ∀ k, V k ∈ L k ∧ V k ∈ L (k + 1))
    (hW : ∀ k, W k ∈ L (k - 1) ∧ W k ∈ L (k + 1))
    (hR : 0 < R) (hc : ∀ k, dist (V k) c = R)
    (hai : ∀ k, AffineIndependent ℝ ![V (k - 1), V k, W k])
    (hO : ∀ k, ∃ (o : Pl) (r : ℝ), dist (V (k - 1)) o = r ∧ dist (V k) o = r ∧ dist (W k) o = r ∧
        ∃ s : ℝ, inversion c R '' Metric.sphere o r = Metric.sphere (O k) s) (k : Fin 6) :
    let a := fun j => zc c R (V j)
    a (k - 2) * a k - a (k - 1) * a (k + 1) ≠ 0 ∧
      zc c R (O k) = a (k - 1) * a k * ((a (k - 2) - a (k + 1)) /
        (a (k - 2) * a k - a (k - 1) * a (k + 1))) ∧
      (starRingEnd ℂ) (zc c R (O k)) = (a (k - 2) - a (k + 1)) /
        (a (k - 2) * a k - a (k - 1) * a (k + 1)) := by
  intro a
  have hk1 : k - 2 + 1 = k - 1 := by fin_cases k <;> rfl
  have hk2 : k - 1 + 1 = k := by fin_cases k <;> rfl
  have hk3 : k + 1 - 1 = k := by fin_cases k <;> rfl
  have hk4 : k - 1 - 1 = k - 2 := by fin_cases k <;> rfl
  have unit : ∀ j, a j * (starRingEnd ℂ) (a j) = 1 := fun j => unit_of_dist c R hR (V j) (hc j)
  have hai1 := (hai k).injective
  have hai2 := (hai (k - 1)).injective
  have hai3 := (hai (k + 1)).injective
  have n01 : V (k - 1) ≠ V k := fun h => by
    have := @hai1 0 1 (by simpa using h); exact absurd this (by decide)
  have nW0 : W k ≠ V (k - 1) := fun h => by
    have := @hai1 2 0 (by simpa using h); exact absurd this (by decide)
  have nW1 : W k ≠ V k := fun h => by
    have := @hai1 2 1 (by simpa using h); exact absurd this (by decide)
  have n21 : V (k - 2) ≠ V (k - 1) := fun h => by
    have := @hai2 0 1 (by simp [hk4]; exact h); exact absurd this (by decide)
  have n12 : V k ≠ V (k + 1) := fun h => by
    have := @hai3 0 1 (by simp [hk3]; exact h); exact absurd this (by decide)
  have nqs : V (k - 1) ≠ V (k + 1) := by
    intro h
    have m1 : V (k - 1) ∈ L k := by have := (hV (k - 1)).2; rwa [hk2] at this
    have m2 : V k ∈ L k := (hV k).1
    have m3 : V k ∈ L (k + 1) := (hV k).2
    have m4 : V (k - 1) ∈ L (k + 1) := by rw [h]; exact (hV (k + 1)).1
    have e1 := line_eq_span (L k) (hL k) _ _ m1 m2 n01
    have e2 := line_eq_span (L (k + 1)) (hL (k + 1)) _ _ m4 m3 n01
    exact hne k (k + 1) (by fin_cases k <;> decide) (e1.symm.trans e2)
  have npr : V (k - 2) ≠ V k := by
    intro h
    have m1 : V (k - 2) ∈ L (k - 1) := by have := (hV (k - 2)).2; rwa [hk1] at this
    have m2 : V (k - 1) ∈ L (k - 1) := (hV (k - 1)).1
    have m3 : V (k - 1) ∈ L k := by have := (hV (k - 1)).2; rwa [hk2] at this
    have m4 : V (k - 2) ∈ L k := by rw [h]; exact (hV k).1
    have e1 := line_eq_span (L (k - 1)) (hL _) _ _ m1 m2 n21
    have e2 := line_eq_span (L k) (hL k) _ _ m4 m3 n21
    exact hne (k - 1) k (by fin_cases k <;> decide) (e1.symm.trans e2)
  have hWc : W k ≠ c := by
    intro hWc
    obtain ⟨o, r, hr1, hr2, hr3, s, hs⟩ := hO k
    rw [hWc] at hr3
    have img : ∀ x ∈ Metric.sphere o r, dist (inversion c R x) (O k) = s := by
      intro x hx
      have : inversion c R x ∈ inversion c R '' Metric.sphere o r := ⟨x, hx, rfl⟩
      rw [hs] at this
      exact this
    have d1 := img (V (k - 1)) hr1
    have d2 := img (V k) hr2
    rw [inversion_of_mem_sphere (Metric.mem_sphere.2 (hc (k - 1)))] at d1
    rw [inversion_of_mem_sphere (Metric.mem_sphere.2 (hc k))] at d2
    have hspos : 0 < s := by
      rcases (dist_nonneg.trans_eq d1).lt_or_eq with h | h
      · exact h
      · exfalso; apply n01
        have a1 : V (k - 1) = O k := dist_eq_zero.1 (d1.trans h.symm)
        have a2 : V k = O k := dist_eq_zero.1 (d2.trans h.symm)
        rw [a1, a2]
    have hrpos : 0 < r := by
      rcases (dist_nonneg.trans_eq hr1).lt_or_eq with h | h
      · exact h
      · exfalso; apply n01
        have a1 : V (k - 1) = o := dist_eq_zero.1 (hr1.trans h.symm)
        have a2 : V k = o := dist_eq_zero.1 (hr2.trans h.symm)
        rw [a1, a2]
    have hU : zc c R o ≠ 0 := by
      intro h
      have : c = o := zc_inj c R hR c o (by rw [h, zc_center])
      rw [this, dist_self] at hr3
      linarith
    apply no_sphere_in_line c (O k) R s hR hspos (zc c R o) hU
    intro y hy
    rw [← hs] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hxc : x = c
    · left; rw [hxc, inversion_self]
    · right; exact line_of_image c o R r hR hr3 x (Metric.mem_sphere.1 hx) hxc
  have mA : V (k - 2) ∈ L (k - 1) := by have := (hV (k - 2)).2; rwa [hk1] at this
  have mB : V (k - 1) ∈ L (k - 1) := (hV (k - 1)).1
  obtain ⟨t1, ht1⟩ := line_param (L (k - 1)) (hL _) _ _ _ mA mB (hW k).1 n21
  have mC : V k ∈ L (k + 1) := (hV k).2
  have mD : V (k + 1) ∈ L (k + 1) := (hV (k + 1)).1
  obtain ⟨t2, ht2⟩ := line_param (L (k + 1)) (hL _) _ _ _ mC mD (hW k).2 n12
  have hw1 := line_eq _ _ _ t1 (unit _) (unit _) (zc_param c R _ _ _ t1 ht1)
  have hw2 := line_eq _ _ _ t2 (unit _) (unit _) (zc_param c R _ _ _ t2 ht2)
  obtain ⟨o, r, hr1, hr2, hr3, s, hs⟩ := hO k
  have img : ∀ x ∈ Metric.sphere o r, dist (inversion c R x) (O k) = s := by
    intro x hx
    have : inversion c R x ∈ inversion c R '' Metric.sphere o r := ⟨x, hx, rfl⟩
    rw [hs] at this
    exact this
  have d1 := img (V (k - 1)) hr1
  have d2 := img (V k) hr2
  have d3 := img (W k) hr3
  rw [inversion_of_mem_sphere (Metric.mem_sphere.2 (hc (k - 1)))] at d1
  rw [inversion_of_mem_sphere (Metric.mem_sphere.2 (hc k))] at d2
  have z1 := dist_zc c R hR (V (k - 1)) (O k)
  have z2 := dist_zc c R hR (V k) (O k)
  have z3 := dist_zc c R hR (inversion c R (W k)) (O k)
  rw [d1] at z1
  rw [d2] at z2
  rw [d3, zc_inv c R hR (W k) hWc] at z3
  have hw0' : zc c R (W k) ≠ 0 := by
    intro h; apply hWc; apply zc_inj c R hR; rw [h, zc_center]
  have hwb0 : (starRingEnd ℂ) (zc c R (W k)) ≠ 0 := by
    rwa [map_ne_zero]
  have hqr : a (k - 1) ≠ a k := fun h => n01 (zc_inj c R hR _ _ h)
  have hqs : a (k - 1) ≠ a (k + 1) := fun h => nqs (zc_inj c R hR _ _ h)
  have hpr : a (k - 2) ≠ a k := fun h => npr (zc_inj c R hR _ _ h)
  have hD : a (k - 2) * a (k - 1) - a k * a (k + 1) ≠ 0 := by
    intro hD
    have e : a (k - 2) + a (k - 1) = a k + a (k + 1) := by
      linear_combination (starRingEnd ℂ) (zc c R (W k)) * hD - hw1 + hw2
    have : (a k - a (k - 2)) * (a k - a (k - 1)) = 0 := by
      linear_combination (-(a k)) * e + hD
    rcases mul_eq_zero.1 this with h | h
    · exact hpr (sub_eq_zero.1 h).symm
    · exact hqr (sub_eq_zero.1 h).symm
  have res := solve_o (a (k - 2)) (a (k - 1)) (a k) (a (k + 1))
    ((starRingEnd ℂ) (a (k - 2))) ((starRingEnd ℂ) (a (k - 1))) ((starRingEnd ℂ) (a k))
    ((starRingEnd ℂ) (a (k + 1))) (zc c R (W k)) ((starRingEnd ℂ) (zc c R (W k)))
    (zc c R (O k)) ((starRingEnd ℂ) (zc c R (O k)))
    (unit _) (unit _) (unit _) (unit _) hw1 hw2 hD hwb0 hw0' hqr hqs hpr
    (by simp only [map_sub] at z1 z2; simp only [a]; linear_combination z1 - z2)
    (by
      simp only [map_sub, map_inv₀, Complex.conj_conj] at z1 z3
      simp only [a]; linear_combination z1 - z3)
  exact ⟨res.1, res.2.2, res.2.1⟩


def lA (u v : ℂ) : ℝ := u.im - v.im
def lB (u v : ℂ) : ℝ := v.re - u.re
def lC (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def det3 {K : Type} [CommRing K] (a1 b1 c1 a2 b2 c2 a3 b3 c3 : K) : K :=
  a1 * (b2 * c3 - b3 * c2) - b1 * (a2 * c3 - a3 * c2) + c1 * (a2 * b3 - a3 * b2)

lemma on_line (u v z : ℂ) (huv : u ≠ v) (h : lA u v * z.re + lB u v * z.im + lC u v = 0) :
    ∃ t : ℝ, z = u + t * (v - u) := by
  have hd : (v - u).re ^ 2 + (v - u).im ^ 2 ≠ 0 := by
    intro h0
    apply huv
    have h1 : (v - u).re = 0 := by nlinarith [sq_nonneg (v - u).re, sq_nonneg (v - u).im]
    have h2 : (v - u).im = 0 := by nlinarith [sq_nonneg (v - u).re, sq_nonneg (v - u).im]
    have : v - u = 0 := Complex.ext h1 h2
    exact (sub_eq_zero.1 this).symm
  refine ⟨((z - u).re * (v - u).re + (z - u).im * (v - u).im) / ((v - u).re ^ 2 + (v - u).im ^ 2), ?_⟩
  unfold lA lB lC at h
  simp only [Complex.sub_re, Complex.sub_im] at hd ⊢
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, sub_zero]
    field_simp
    linear_combination (u.im - v.im) * h
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, zero_mul, add_zero]
    field_simp
    linear_combination (v.re - u.re) * h

lemma meet_real (A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℝ) (hd : A1 * B2 - A2 * B1 ≠ 0)
    (hdet : A3 * (B1 * C2 - B2 * C1) - B3 * (A1 * C2 - A2 * C1) + C3 * (A1 * B2 - A2 * B1) = 0) :
    ∃ X Y : ℝ, A1 * X + B1 * Y + C1 = 0 ∧ A2 * X + B2 * Y + C2 = 0 ∧ A3 * X + B3 * Y + C3 = 0 := by
  refine ⟨(B1 * C2 - B2 * C1) / (A1 * B2 - A2 * B1), (A2 * C1 - A1 * C2) / (A1 * B2 - A2 * B1),
    ?_, ?_, ?_⟩
  · have hinv := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv]
    linear_combination (-C1) * hinv
  · have hinv := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv]
    linear_combination (-C2) * hinv
  · have hinv := mul_inv_cancel₀ hd
    simp only [div_eq_mul_inv]
    linear_combination (A1 * B2 - A2 * B1)⁻¹ * hdet + (-C3) * hinv

lemma pt_zc_center (c : Pl) (R : ℝ) (hR : 0 < R) (X Y : ℝ) :
    zc c R (pt c (R * X) (R * Y)) = ⟨X, Y⟩ := by
  rw [pt_zc, zc_center, zero_add]
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [div_eq_iff this]
  apply Complex.ext <;> simp <;> ring

lemma mem_line (c : Pl) (R : ℝ) (hR : 0 < R) (P Q : Pl) (hPQ : P ≠ Q) (X Y : ℝ)
    (h : lA (zc c R P) (zc c R Q) * X + lB (zc c R P) (zc c R Q) * Y + lC (zc c R P) (zc c R Q) = 0) :
    pt c (R * X) (R * Y) ∈ line[ℝ, P, Q] := by
  have huv : zc c R P ≠ zc c R Q := fun h => hPQ (zc_inj c R hR _ _ h)
  obtain ⟨t, ht⟩ := on_line (zc c R P) (zc c R Q) ⟨X, Y⟩ huv h
  have e : pt c (R * X) (R * Y) = AffineMap.lineMap P Q t := by
    apply zc_inj c R hR
    rw [pt_zc_center c R hR, ht]
    rw [zc_param c R P Q (AffineMap.lineMap P Q t) t (AffineMap.lineMap_vsub_left P Q t)]
  rw [e]
  exact AffineMap.lineMap_mem_affineSpan_pair t P Q

lemma vec_eq (c : Pl) (R : ℝ) (hR : 0 < R) (P Q P' Q' : Pl) (t : ℝ)
    (h : zc c R Q - zc c R P = t * (zc c R Q' - zc c R P')) : Q -ᵥ P = t • (Q' -ᵥ P') := by
  rw [zc_sub, zc_sub] at h
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [mul_div_assoc', div_left_inj' hR'] at h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp at h0 h1
  ext i
  fin_cases i
  · simp; linarith
  · simp; linarith

lemma par_line (c : Pl) (R : ℝ) (hR : 0 < R) (P1 Q1 P2 Q2 : Pl) (h1 : P1 ≠ Q1) (h2 : P2 ≠ Q2)
    (h : lA (zc c R P1) (zc c R Q1) * lB (zc c R P2) (zc c R Q2) -
      lA (zc c R P2) (zc c R Q2) * lB (zc c R P1) (zc c R Q1) = 0) :
    (line[ℝ, P1, Q1]).Parallel (line[ℝ, P2, Q2]) := by
  have hd1 : (0 : ℂ) ≠ zc c R Q1 - zc c R P1 := by
    intro h0; apply h1; apply zc_inj c R hR; exact (sub_eq_zero.1 h0.symm).symm
  obtain ⟨t, ht⟩ := on_line 0 (zc c R Q1 - zc c R P1) (zc c R Q2 - zc c R P2) hd1 (by
    simp only [lA, lB, lC] at h ⊢
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im] at h ⊢
    linear_combination h)
  rw [zero_add, sub_zero] at ht
  have hv := vec_eq c R hR P2 Q2 P1 Q1 t ht
  have ht0 : t ≠ 0 := by
    intro h0; apply h2; rw [h0, zero_smul] at hv; exact (vsub_eq_zero_iff_eq.1 hv).symm
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
  have hv' : P2 -ᵥ Q2 = t • (P1 -ᵥ Q1) := by
    rw [← neg_vsub_eq_vsub_rev Q2 P2, hv, ← smul_neg, neg_vsub_eq_vsub_rev]
  rw [hv', Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht0)]


lemma concur (c : Pl) (R : ℝ) (hR : 0 < R) (P1 Q1 P2 Q2 P3 Q3 : Pl)
    (h1 : P1 ≠ Q1) (h2 : P2 ≠ Q2) (h3 : P3 ≠ Q3)
    (hdet : det3 (lA (zc c R P1) (zc c R Q1)) (lB (zc c R P1) (zc c R Q1)) (lC (zc c R P1) (zc c R Q1))
      (lA (zc c R P2) (zc c R Q2)) (lB (zc c R P2) (zc c R Q2)) (lC (zc c R P2) (zc c R Q2))
      (lA (zc c R P3) (zc c R Q3)) (lB (zc c R P3) (zc c R Q3)) (lC (zc c R P3) (zc c R Q3)) = 0) :
    (∃ X : Pl, X ∈ line[ℝ, P1, Q1] ∧ X ∈ line[ℝ, P2, Q2] ∧ X ∈ line[ℝ, P3, Q3]) ∨
      ((line[ℝ, P1, Q1]).Parallel (line[ℝ, P2, Q2]) ∧ (line[ℝ, P1, Q1]).Parallel (line[ℝ, P3, Q3])) := by
  unfold det3 at hdet
  set A1 := lA (zc c R P1) (zc c R Q1)
  set B1 := lB (zc c R P1) (zc c R Q1)
  set C1 := lC (zc c R P1) (zc c R Q1)
  set A2 := lA (zc c R P2) (zc c R Q2)
  set B2 := lB (zc c R P2) (zc c R Q2)
  set C2 := lC (zc c R P2) (zc c R Q2)
  set A3 := lA (zc c R P3) (zc c R Q3)
  set B3 := lB (zc c R P3) (zc c R Q3)
  set C3 := lC (zc c R P3) (zc c R Q3)
  by_cases d12 : lA (zc c R P1) (zc c R Q1) * lB (zc c R P2) (zc c R Q2) -
      lA (zc c R P2) (zc c R Q2) * lB (zc c R P1) (zc c R Q1) = 0
  · by_cases d13 : lA (zc c R P1) (zc c R Q1) * lB (zc c R P3) (zc c R Q3) -
        lA (zc c R P3) (zc c R Q3) * lB (zc c R P1) (zc c R Q1) = 0
    · right
      exact ⟨par_line c R hR P1 Q1 P2 Q2 h1 h2 d12, par_line c R hR P1 Q1 P3 Q3 h1 h3 d13⟩
    · left
      obtain ⟨X, Y, e1, e3, e2⟩ := meet_real A1 B1 C1 A3 B3 C3 A2 B2 C2 d13 (by linear_combination -hdet)
      exact ⟨pt c (R * X) (R * Y), mem_line c R hR P1 Q1 h1 X Y e1, mem_line c R hR P2 Q2 h2 X Y e2,
        mem_line c R hR P3 Q3 h3 X Y e3⟩
  · left
    obtain ⟨X, Y, e1, e2, e3⟩ := meet_real A1 B1 C1 A2 B2 C2 A3 B3 C3 d12 (by linear_combination hdet)
    exact ⟨pt c (R * X) (R * Y), mem_line c R hR P1 Q1 h1 X Y e1, mem_line c R hR P2 Q2 h2 X Y e2,
      mem_line c R hR P3 Q3 h3 X Y e3⟩

lemma bridge (u v : ℂ) :
    (starRingEnd ℂ) u - (starRingEnd ℂ) v = -(lB u v : ℂ) - Complex.I * (lA u v : ℂ) ∧
    -(u - v) = (lB u v : ℂ) - Complex.I * (lA u v : ℂ) ∧
    u * (starRingEnd ℂ) v - (starRingEnd ℂ) u * v = -2 * Complex.I * (lC u v : ℂ) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> simp [lA, lB, lC] <;> ring

lemma det_bridge (A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℝ) :
    det3 (-(B1 : ℂ) - Complex.I * A1) ((B1 : ℂ) - Complex.I * A1) (-2 * Complex.I * C1)
      (-(B2 : ℂ) - Complex.I * A2) ((B2 : ℂ) - Complex.I * A2) (-2 * Complex.I * C2)
      (-(B3 : ℂ) - Complex.I * A3) ((B3 : ℂ) - Complex.I * A3) (-2 * Complex.I * C3) =
      -4 * ((det3 A1 B1 C1 A2 B2 C2 A3 B3 C3 : ℝ) : ℂ) := by
  simp only [det3]
  push_cast
  linear_combination (4 * ((A1 : ℂ) * (B2 * C3 - B3 * C2) - B1 * (A2 * C3 - A3 * C2) +
    C1 * (A2 * B3 - A3 * B2))) * Complex.I_sq

lemma scaled (N M D N' M' D' : ℂ) (hD : D ≠ 0) (hD' : D' ≠ 0) :
    M / D - M' / D' = (M * D' - M' * D) * (D * D')⁻¹ ∧
    -(N / D - N' / D') = -(N * D' - N' * D) * (D * D')⁻¹ ∧
    N / D * (M' / D') - M / D * (N' / D') = (N * M' - M * N') * (D * D')⁻¹ := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma det3_scale (x1 y1 z1 x2 y2 z2 x3 y3 z3 t1 t2 t3 : ℂ) :
    det3 (x1 * t1) (y1 * t1) (z1 * t1) (x2 * t2) (y2 * t2) (z2 * t2) (x3 * t3) (y3 * t3) (z3 * t3) =
      t1 * t2 * t3 * det3 x1 y1 z1 x2 y2 z2 x3 y3 z3 := by
  simp only [det3]; ring

lemma core' (a0 a1 a2 a3 a4 a5 : ℂ) :
    det3 (Mf a4 a5 a0 a1 * Df a1 a2 a3 a4 - Mf a1 a2 a3 a4 * Df a4 a5 a0 a1)
      (-(Nf a4 a5 a0 a1 * Df a1 a2 a3 a4 - Nf a1 a2 a3 a4 * Df a4 a5 a0 a1))
      (Nf a4 a5 a0 a1 * Mf a1 a2 a3 a4 - Mf a4 a5 a0 a1 * Nf a1 a2 a3 a4)
      (Mf a5 a0 a1 a2 * Df a2 a3 a4 a5 - Mf a2 a3 a4 a5 * Df a5 a0 a1 a2)
      (-(Nf a5 a0 a1 a2 * Df a2 a3 a4 a5 - Nf a2 a3 a4 a5 * Df a5 a0 a1 a2))
      (Nf a5 a0 a1 a2 * Mf a2 a3 a4 a5 - Mf a5 a0 a1 a2 * Nf a2 a3 a4 a5)
      (Mf a0 a1 a2 a3 * Df a3 a4 a5 a0 - Mf a3 a4 a5 a0 * Df a0 a1 a2 a3)
      (-(Nf a0 a1 a2 a3 * Df a3 a4 a5 a0 - Nf a3 a4 a5 a0 * Df a0 a1 a2 a3))
      (Nf a0 a1 a2 a3 * Mf a3 a4 a5 a0 - Mf a0 a1 a2 a3 * Nf a3 a4 a5 a0) = 0 := by
  simp only [det3, Nf, Mf, Df]
  ring

end H393669

theorem OMA.solution : type_of% @OMA.S_mo_393669.main := by
  intro L V W O c R hL hne hV hW hR hc hai hO h03 h14 h25
  have cf : ∀ k p q s : Fin 6, k - 2 = p → k - 1 = q → k + 1 = s →
      H393669.Df (H393669.zc c R (V p)) (H393669.zc c R (V q)) (H393669.zc c R (V k))
        (H393669.zc c R (V s)) ≠ 0 ∧
      H393669.zc c R (O k) = H393669.Nf (H393669.zc c R (V p)) (H393669.zc c R (V q))
        (H393669.zc c R (V k)) (H393669.zc c R (V s)) / H393669.Df (H393669.zc c R (V p))
        (H393669.zc c R (V q)) (H393669.zc c R (V k)) (H393669.zc c R (V s)) ∧
      (starRingEnd ℂ) (H393669.zc c R (O k)) = H393669.Mf (H393669.zc c R (V p))
        (H393669.zc c R (V q)) (H393669.zc c R (V k)) (H393669.zc c R (V s)) /
        H393669.Df (H393669.zc c R (V p)) (H393669.zc c R (V q)) (H393669.zc c R (V k))
        (H393669.zc c R (V s)) := by
    intro k p q s hp hq hs
    subst hp hq hs
    obtain ⟨h1, h2, h3⟩ := H393669.center_formula L V W O c R hL hne hV hW hR hc hai hO k
    refine ⟨h1, ?_, h3⟩
    rw [h2]; unfold H393669.Nf H393669.Df; ring
  obtain ⟨d0, o0, b0⟩ := cf 0 4 5 1 rfl rfl rfl
  obtain ⟨d1, o1, b1⟩ := cf 1 5 0 2 rfl rfl rfl
  obtain ⟨d2, o2, b2⟩ := cf 2 0 1 3 rfl rfl rfl
  obtain ⟨d3, o3, b3⟩ := cf 3 1 2 4 rfl rfl rfl
  obtain ⟨d4, o4, b4⟩ := cf 4 2 3 5 rfl rfl rfl
  obtain ⟨d5, o5, b5⟩ := cf 5 3 4 0 rfl rfl rfl
  set u0 := H393669.zc c R (O 0)
  set u1 := H393669.zc c R (O 1)
  set u2 := H393669.zc c R (O 2)
  set v0 := H393669.zc c R (O 3)
  set v1 := H393669.zc c R (O 4)
  set v2 := H393669.zc c R (O 5)
  have key : H393669.det3 (-(H393669.lB u0 v0 : ℂ) - Complex.I * H393669.lA u0 v0) ((H393669.lB u0 v0 : ℂ) - Complex.I * H393669.lA u0 v0) (-2 * Complex.I * H393669.lC u0 v0) (-(H393669.lB u1 v1 : ℂ) - Complex.I * H393669.lA u1 v1) ((H393669.lB u1 v1 : ℂ) - Complex.I * H393669.lA u1 v1) (-2 * Complex.I * H393669.lC u1 v1) (-(H393669.lB u2 v2 : ℂ) - Complex.I * H393669.lA u2 v2) ((H393669.lB u2 v2 : ℂ) - Complex.I * H393669.lA u2 v2) (-2 * Complex.I * H393669.lC u2 v2) = 0 := by
    rw [← (H393669.bridge u0 v0).1, ← (H393669.bridge u0 v0).2.1, ← (H393669.bridge u0 v0).2.2,
      ← (H393669.bridge u1 v1).1, ← (H393669.bridge u1 v1).2.1, ← (H393669.bridge u1 v1).2.2,
      ← (H393669.bridge u2 v2).1, ← (H393669.bridge u2 v2).2.1, ← (H393669.bridge u2 v2).2.2]
    rw [b0, b1, b2, b3, b4, b5, o0, o1, o2, o3, o4, o5]
    obtain ⟨s1, s2, s3⟩ := H393669.scaled _ _ _ _ _ _ d0 d3
    obtain ⟨t1, t2, t3⟩ := H393669.scaled _ _ _ _ _ _ d1 d4
    obtain ⟨r1, r2, r3⟩ := H393669.scaled _ _ _ _ _ _ d2 d5
    rw [s1, s2, s3, t1, t2, t3, r1, r2, r3, H393669.det3_scale, H393669.core', mul_zero]
  rw [H393669.det_bridge] at key
  have hreal := key
  simp only [mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.ofReal_eq_zero] at hreal
  exact H393669.concur c R hR (O 0) (O 3) (O 1) (O 4) (O 2) (O 5) h03 h14 h25 hreal
