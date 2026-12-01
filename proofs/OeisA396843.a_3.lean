import FormalConjectures.OEIS.«396843»

/-! Retain an integral witness for the epsilon-defined w, then compare the
low coefficients of its defining equation with explicit normalized truncations. -/

namespace A396843Proof
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

/-- The inner b in Hanna's functional equation. -/
def b (f : PowerSeries R) : PowerSeries R := X * f - 3 * X * f ^ 2

/-- The left side of Hanna's functional equation. -/
def i (f : PowerSeries R) : PowerSeries R := f.subst (b f)

lemma r (f : PowerSeries R) : constantCoeff (b f) = 0 := by
  simp [b]

lemma c (f : PowerSeries R) : HasSubst (b f) :=
  .of_constantCoeff_zero' (r f)

lemma y {f : PowerSeries R} (h : constantCoeff f = 0) :
    (X : PowerSeries R) ^ 2 ∣ b f := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.mpr h
  refine ⟨q - 3 * X * q ^ 2, ?_⟩
  dsimp [b]
  ring

lemma o {f g : PowerSeries R} {d n : ℕ}
    (h : (X : PowerSeries R) ^ d ∣ f - g) (hn : n < d) : coeff n f = coeff n g := by
  have := X_pow_dvd_iff.mp h n hn
  simpa only [map_sub, sub_eq_zero] using this

lemma E {u v : PowerSeries R} {e k : ℕ}
    (hu : (X : PowerSeries R) ^ 2 ∣ u) (hv : (X : PowerSeries R) ^ 2 ∣ v)
    (H : (X : PowerSeries R) ^ e ∣ u - v) (hk : 2 ≤ k) :
    (X : PowerSeries R) ^ (e + 2) ∣ u ^ k - v ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction k with
  | zero =>
      have h := mul_dvd_mul H (dvd_add hu hv)
      rw [← pow_add] at h
      convert h using 1
      all_goals ring
  | succ k ih =>
      have a0 : X ^ 2 ∣ v ^ (k + 2) := hv.trans (dvd_pow_self v (by omega))
      have U : X ^ (e + 2) ∣ (u - v) * v ^ (k + 2) := by
        simpa only [pow_add] using mul_dvd_mul H a0
      have h := dvd_add (dvd_mul_of_dvd_right ih u) U
      convert h using 1
      all_goals ring

lemma K {f g u : PowerSeries R} {d : ℕ}
    (hu : constantCoeff u = 0) (hu2 : (X : PowerSeries R) ^ 2 ∣ u)
    (h : (X : PowerSeries R) ^ d ∣ f - g) :
    (X : PowerSeries R) ^ (2 * d) ∣ f.subst u - g.subst u := by
  have I : HasSubst u := .of_constantCoeff_zero' hu
  obtain ⟨q, hq⟩ := h
  have H := congrArg (fun p : PowerSeries R => p.subst u) hq
  rw [subst_sub I, subst_mul I, subst_pow I, subst_X I] at H
  rw [H]
  have hp : X ^ (2 * d) ∣ u ^ d := by
    simpa only [pow_mul] using pow_dvd_pow_of_dvd hu2 d
  exact hp.mul_right _

lemma M {f u v : PowerSeries R} {e : ℕ}
    (hf : coeff 1 f = 1) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hu2 : (X : PowerSeries R) ^ 2 ∣ u) (hv2 : (X : PowerSeries R) ^ 2 ∣ v)
    (H : (X : PowerSeries R) ^ e ∣ u - v) :
    (X : PowerSeries R) ^ (e + 2) ∣ f.subst u - f.subst v - (u - v) := by
  have W : HasSubst u := .of_constantCoeff_zero' hu
  have Y : HasSubst v := .of_constantCoeff_zero' hv
  apply X_pow_dvd_iff.mpr
  intro n hn
  have h : coeff n ((f - X).subst u) = coeff n ((f - X).subst v) := by
    rw [coeff_subst' W, coeff_subst' Y]
    apply finsum_congr
    intro k
    rcases k with _ | k
    · simp
    rcases k with _ | k
    · simp [hf]
    · rw [o (E hu2 hv2 H (by omega : 2 ≤ k + 2)) hn]
  rw [subst_sub W, subst_sub Y, subst_X W, subst_X Y] at h
  simp only [map_sub] at h ⊢
  linear_combination h

/-- Changing a normalized input in degree $d$ changes its i in degree $d+1$
by the same amount, with error divisible by $X^{d+2}$. -/
lemma s {f g : PowerSeries R} {d : ℕ} (S : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : (X : PowerSeries R) ^ d ∣ f - g) :
    (X : PowerSeries R) ^ (d + 2) ∣ i f - i g - X * (f - g) := by
  have ha : X ^ (d + 1) ∣ b f - b g := by
    have V := mul_dvd_mul (dvd_refl (X : PowerSeries R)) h
    rw [← pow_succ'] at V
    convert V.mul_right (1 - 3 * (f + g)) using 1
    all_goals (dsimp [b]; ring)
  have hb : X ^ (d + 2) ∣ b f - b g - X * (f - g) := by
    have hz : X ∣ f + g := X_dvd_iff.mpr (by simp [hf, hg])
    have T := mul_dvd_mul (mul_dvd_mul (dvd_refl (X : PowerSeries R)) h) hz
    rw [show X * X ^ d * X = (X : PowerSeries R) ^ (d + 2) by ring] at T
    convert T.mul_left (-3) using 1
    all_goals (dsimp [b]; ring)
  have ho := K (r g) (y hg) h
  have a1 : X ^ (d + 2) ∣ f.subst (b g) - g.subst (b g) :=
    (pow_dvd_pow X (by omega : d + 2 ≤ 2 * d)).trans ho
  have hi := M hf1 (r f) (r g)
    (y hf) (y hg) ha
  have a2 : X ^ (d + 2) ∣
      f.subst (b f) - f.subst (b g) - (b f - b g) :=
    (pow_dvd_pow X (by omega : d + 2 ≤ d + 1 + 2)).trans hi
  convert dvd_add (dvd_add a2 a1) hb using 1
  all_goals (dsimp [i]; ring)

lemma B {f g : PowerSeries R}
    (h0 : constantCoeff f = constantCoeff g) (h1 : coeff 1 f = coeff 1 g) :
    (X : PowerSeries R) ^ 2 ∣ f - g := by
  apply X_pow_dvd_iff.mpr
  intro n hn
  interval_cases n <;> simp_all [coeff_zero_eq_constantCoeff]

lemma O {f g : PowerSeries R} {d : ℕ} (S : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : (X : PowerSeries R) ^ d ∣ f - g) :
    (X : PowerSeries R) ^ (d + 1) ∣ i f - i g := by
  have V := s S hf hg hf1 h
  have I : X ^ (d + 1) ∣ X * (f - g) := by
    simpa only [pow_succ'] using mul_dvd_mul (dvd_refl (X : PowerSeries R)) h
  have T := (pow_dvd_pow X (by omega : d + 1 ≤ d + 2)).trans V
  convert dvd_add T I using 1
  all_goals ring

lemma J {f g : PowerSeries R} {d : ℕ} (S : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : (X : PowerSeries R) ^ d ∣ f - g) :
    coeff (d + 1) (i f) - coeff (d + 1) (i g) = coeff d f - coeff d g := by
  have V := X_pow_dvd_iff.mp (s S hf hg hf1 h) (d + 1) (by omega)
  simpa only [map_sub, coeff_succ_X_mul, sub_eq_zero] using V

/-- The division-free correction sequence, beginning with $X$. -/
def l : ℕ → PowerSeries R
  | 0 => X
  | n + 1 => l n - monomial (n + 2) (coeff (n + 3) (i (l n)))

@[simp] lemma x (n : ℕ) : constantCoeff (l n : PowerSeries R) = 0 := by
  induction n with
  | zero => simp [l]
  | succ n ih =>
      rw [l, map_sub, ih, zero_sub, neg_eq_zero]
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_monomial]
      simp

@[simp] lemma Q (n : ℕ) : coeff 1 (l n : PowerSeries R) = 1 := by
  induction n with
  | zero => simp [l]
  | succ n ih => simp [l, coeff_monomial, ih]

lemma F (n : ℕ) :
    (X : PowerSeries R) ^ (n + 2) ∣ l (n + 1) - l n := by
  refine ⟨- C (coeff (n + 3) (i (l n))), ?_⟩
  rw [l, monomial_eq_C_mul_X_pow]
  ring

lemma N (n : ℕ) :
    (X : PowerSeries R) ^ (n + 3) ∣ i (l n) - X ^ 2 := by
  induction n with
  | zero =>
      refine ⟨-3, ?_⟩
      change X.subst (b X) - X ^ 2 = X ^ 3 * (-3 : PowerSeries R)
      rw [subst_X (c _)]
      dsimp [b]
      ring
  | succ n ih =>
      have S := F (R := R) n
      have hl := s (by omega : 2 ≤ n + 2)
        (x (n + 1)) (x n) (Q (n + 1)) S
      apply X_pow_dvd_iff.mpr
      intro j hj
      have H := X_pow_dvd_iff.mp hl j (by omega)
      simp only [map_sub] at H
      have hc : coeff j (X * (l (n + 1) - l n) : PowerSeries R) =
          if j = n + 3 then -coeff (n + 3) (i (l n) : PowerSeries R) else 0 := by
        cases j with
        | zero => simp
        | succ j =>
            rw [coeff_succ_X_mul]
            simp only [l, sub_sub_cancel_left, map_neg, coeff_monomial]
            split_ifs <;> simp_all
      rw [hc] at H
      by_cases hj' : j < n + 3
      · rw [if_neg (by omega)] at H
        have hi := X_pow_dvd_iff.mp ih j hj'
        simp only [map_sub] at hi ⊢
        linear_combination H + hi
      · have a3 : j = n + 3 := by omega
        subst j
        rw [if_pos rfl] at H
        simp only [map_sub, coeff_X_pow, show ¬ n + 3 = 2 by omega, ite_false]
        linear_combination H

lemma G {m n k : ℕ} (hmn : m ≤ n) (hk : k < m + 2) :
    coeff k (l n : PowerSeries R) = coeff k (l m : PowerSeries R) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      exact (o (F n) (by omega)).trans ih

/-- The integral w obtained by stabilizing each coefficient. -/
def w : PowerSeries R := mk fun n => coeff n (l n)

lemma t (n : ℕ) :
    (X : PowerSeries R) ^ (n + 2) ∣ w - l n := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  simp only [map_sub, coeff_mk, w, sub_eq_zero]
  exact (G (m := k) (n := max n k) (by omega) (by omega)).symm.trans
    (G (m := n) (n := max n k) (by omega) hk)

@[simp] lemma z : constantCoeff (w : PowerSeries R) = 0 := by
  simpa using o (t (R := R) 0) (by omega : 0 < 0 + 2)

@[simp] lemma D : coeff 1 (w : PowerSeries R) = 1 := by
  simpa using o (t (R := R) 0) (by omega : 1 < 0 + 2)

/-- Existence of an integral solution of the OEIS generating-function equation. -/
theorem L : i (w : PowerSeries R) = X ^ 2 := by
  ext n
  have h := O (R := R) (by omega : 2 ≤ n + 2) z (x n)
    D (t n)
  exact (o h (by omega)).trans
    (o (N n) (by omega))

end
end A396843Proof

open PowerSeries A396843Proof in
theorem OMA.solution : type_of% @OeisA396843.a_3 := by
  have I : OeisA396843.SourceEquation OeisA396843.series :=
    Classical.epsilon_spec (show ∃ A, OeisA396843.SourceEquation A from
      ⟨series, z, D, series_equation⟩)
  have H : i OeisA396843.series = X ^ 2 := I.2.2
  have h2 : coeff 2 OeisA396843.series = 3 := by
    have hx : i (X : PowerSeries ℤ) = X ^ 2 - 3 * X ^ 3 := by
      rw [i, subst_X (c _)]
      dsimp [b]
      ring
    have h := J (d := 2) (by decide) I.1
      (by simp : constantCoeff (X : PowerSeries ℤ) = 0) I.2.1
      (B (by simpa using I.1) (by simpa using I.2.1))
    rw [H, hx] at h
    norm_num at h
    simpa [coeff_X, coeff_mul_X_pow', map_ofNat] using h.symm
  let P : PowerSeries ℤ := X + C 3 * X ^ 2
  have S : (X : PowerSeries ℤ) ^ 3 ∣ OeisA396843.series - P := by
    apply X_pow_dvd_iff.2
    intro n hn
    interval_cases n <;>
      simp only [P, map_sub, map_add, coeff_X, coeff_C_mul_X_pow,
        coeff_zero_eq_constantCoeff_apply, I.1, I.2.1, h2] <;> norm_num
  have Z : i P = b P + C 3 * b P ^ 2 := by
    change (X + C (3 : ℤ) * X ^ 2).subst (b P) = _
    rw [subst_add (c _), subst_mul (c _),
      subst_pow (c _), subst_X (c _), subst_C]
    rfl
  have hp : coeff 4 (i P) = -15 := by
    rw [Z]
    conv_lhs => arg 2; simp only [P, b, map_ofNat]; ring_nf
    norm_num [coeff_mul_X_pow', coeff_X_pow_mul', coeff_X, map_ofNat]
  have h := J (d := 3) (by decide) I.1
    (by simp [P] : constantCoeff P = 0) I.2.1 S
  rw [H, hp] at h
  simp only [P, map_add, coeff_X, coeff_X_pow, coeff_C_mul_X_pow] at h
  norm_num at h
  simpa [OeisA396843.a] using h.symm
