import OMAStatements.S_mo_404710

open OMA.S_mo_404710

def PP (p q r : ℝ) : ℝ := 1 + p + q + p * q + 2 * p * r - 2 * p * q * r - r ^ 2 + p * r ^ 2 - q * r ^ 2 + p * q * r ^ 2

def QQ (p q r : ℝ) : ℝ := 1 + p - q - p * q + 2 * r + 2 * q * r + r ^ 2 - p * r ^ 2 - q * r ^ 2 + p * q * r ^ 2

theorem nn_eq (p q r : ℝ) : Nn p q r = (q - 1) * PP p q r := by
  unfold Nn PP
  ring

theorem dd_eq (p q r : ℝ) : Dd p q r = (q + 1) * QQ p q r := by
  unfold Dd QQ
  ring

theorem nn_alt (p q r : ℝ) : Nn p q r = r * QQ r p q - PP r p q := by
  unfold Nn QQ PP
  ring

theorem dd_alt (p q r : ℝ) : Dd p q r = r * QQ r p q + PP r p q := by
  unfold Dd QQ PP
  ring

theorem gn_eq (p q r : ℝ) :
    ((Nn p q r) ^ 2 - (Dd p q r) ^ 2) * ((Nn q r p) ^ 2 - (Dd q r p) ^ 2) *
      ((Nn r p q) ^ 2 - (Dd r p q) ^ 2) +
      8 * (Nn p q r * Dd p q r) * (Nn q r p * Dd q r p) * (Nn r p q * Dd r p q) =
    8 * ((p ^ 2 - 1) * (q ^ 2 - 1) * (r ^ 2 - 1) - 8 * p * q * r) *
      (PP p q r * QQ p q r * (PP q r p * QQ q r p) * (PP r p q * QQ r p q)) := by
  have a1 : (Nn p q r) ^ 2 - (Dd p q r) ^ 2 = -4 * r * (QQ r p q * PP r p q) := by
    rw [nn_alt, dd_alt]; ring
  have a2 : (Nn q r p) ^ 2 - (Dd q r p) ^ 2 = -4 * p * (QQ p q r * PP p q r) := by
    rw [nn_alt, dd_alt]; ring
  have a3 : (Nn r p q) ^ 2 - (Dd r p q) ^ 2 = -4 * q * (QQ q r p * PP q r p) := by
    rw [nn_alt, dd_alt]; ring
  have b1 : Nn p q r * Dd p q r = (q ^ 2 - 1) * (PP p q r * QQ p q r) := by
    rw [nn_eq, dd_eq]; ring
  have b2 : Nn q r p * Dd q r p = (r ^ 2 - 1) * (PP q r p * QQ q r p) := by
    rw [nn_eq, dd_eq]; ring
  have b3 : Nn r p q * Dd r p q = (p ^ 2 - 1) * (PP r p q * QQ r p q) := by
    rw [nn_eq, dd_eq]; ring
  rw [a1, a2, a3, b1, b2, b3]
  ring

theorem pres (p q r : ℝ) (h1 : Dd p q r ≠ 0) (h2 : Dd q r p ≠ 0) (h3 : Dd r p q ≠ 0)
    (h : (p ^ 2 - 1) * (q ^ 2 - 1) * (r ^ 2 - 1) = 8 * p * q * r) :
    ((F p q r) ^ 2 - 1) * ((F q r p) ^ 2 - 1) * ((F r p q) ^ 2 - 1)
        = 8 * F p q r * F q r p * F r p q := by
  have e : ((F p q r) ^ 2 - 1) * ((F q r p) ^ 2 - 1) * ((F r p q) ^ 2 - 1)
        - 8 * F p q r * F q r p * F r p q =
      (((Nn p q r) ^ 2 - (Dd p q r) ^ 2) * ((Nn q r p) ^ 2 - (Dd q r p) ^ 2) *
      ((Nn r p q) ^ 2 - (Dd r p q) ^ 2) +
      8 * (Nn p q r * Dd p q r) * (Nn q r p * Dd q r p) * (Nn r p q * Dd r p q)) /
        (Dd p q r * Dd q r p * Dd r p q) ^ 2 := by
    simp only [F]
    field_simp
    ring
  have h0 : (p ^ 2 - 1) * (q ^ 2 - 1) * (r ^ 2 - 1) - 8 * p * q * r = 0 := by linarith
  rw [gn_eq, h0] at e
  simp at e
  linarith

theorem core (p q M1 K1 M2 K2 : ℝ)
    (hb : (q + 1) * K1 * K2 * M2 - M2 ^ 2 * (p * K1 + M1) - q * K2 ^ 2 * (p * K1 - M1)
      + p * (q - 1) * K2 * M2 * M1 = 0)
    (hd1 : (q + 1) * K1 ≠ 0) (hd2 : p * K1 + M1 ≠ 0) (hd3 : q * K2 + M2 ≠ 0) :
    K1 * PP (-((q - 1) * M1) / ((q + 1) * K1)) ((M1 - p * K1) / (p * K1 + M1))
        ((M2 - q * K2) / (q * K2 + M2)) =
      M1 * QQ (-((q - 1) * M1) / ((q + 1) * K1)) ((M1 - p * K1) / (p * K1 + M1))
        ((M2 - q * K2) / (q * K2 + M2)) := by
  have e : K1 * PP (-((q - 1) * M1) / ((q + 1) * K1)) ((M1 - p * K1) / (p * K1 + M1))
        ((M2 - q * K2) / (q * K2 + M2)) -
      M1 * QQ (-((q - 1) * M1) / ((q + 1) * K1)) ((M1 - p * K1) / (p * K1 + M1))
        ((M2 - q * K2) / (q * K2 + M2)) =
      8 * K1 * M1 * q * ((q + 1) * K1 * K2 * M2 - M2 ^ 2 * (p * K1 + M1) - q * K2 ^ 2 * (p * K1 - M1)
      + p * (q - 1) * K2 * M2 * M1) / (((q + 1) * K1) * (p * K1 + M1) * (q * K2 + M2) ^ 2) := by
    have hq1 : q + 1 ≠ 0 := left_ne_zero_of_mul hd1
    have hk1 : K1 ≠ 0 := right_ne_zero_of_mul hd1
    have hd2' : K1 * p + M1 ≠ 0 := by rw [mul_comm K1 p]; exact hd2
    have hd3' : K2 * q + M2 ≠ 0 := by rw [mul_comm K2 q]; exact hd3
    unfold PP QQ
    field_simp
    ring
  rw [hb, mul_zero, zero_div] at e
  linarith

theorem bracket (p q r : ℝ) :
    (q + 1) * QQ p q r * QQ q r p * PP q r p - PP q r p ^ 2 * (p * QQ p q r + PP p q r)
      - q * QQ q r p ^ 2 * (p * QQ p q r - PP p q r)
      + p * (q - 1) * QQ q r p * PP q r p * PP p q r = 0 := by
  unfold PP QQ
  ring

theorem inv1 (p q r : ℝ) (h1 : Dd p q r ≠ 0) (h2 : Dd q r p ≠ 0) (h3 : Dd r p q ≠ 0)
    (g : Dd (F p q r) (F q r p) (F r p q) ≠ 0) :
    F (F p q r) (F q r p) (F r p q) = p := by
  have hP : F p q r = -((q - 1) * PP p q r) / ((q + 1) * QQ p q r) := by
    unfold F
    rw [nn_eq, dd_eq]
  have hQ : F q r p = (PP p q r - p * QQ p q r) / (p * QQ p q r + PP p q r) := by
    unfold F
    rw [nn_alt, dd_alt]
    ring
  have hR : F r p q = (PP q r p - q * QQ q r p) / (q * QQ q r p + PP q r p) := by
    unfold F
    rw [nn_alt, dd_alt]
    ring
  have hd1 : (q + 1) * QQ p q r ≠ 0 := by rw [← dd_eq]; exact h1
  have hd2 : p * QQ p q r + PP p q r ≠ 0 := by rw [← dd_alt]; exact h2
  have hd3 : q * QQ q r p + PP q r p ≠ 0 := by rw [← dd_alt]; exact h3
  have kc := core p q (PP p q r) (QQ p q r) (PP q r p) (QQ q r p) (bracket p q r) hd1 hd2 hd3
  rw [hP, hQ, hR] at g
  rw [hP, hQ, hR]
  unfold F
  rw [div_eq_iff (by unfold Dd at g ⊢; exact g)]
  rw [nn_eq, dd_eq]
  have q1 : (PP p q r - p * QQ p q r) / (p * QQ p q r + PP p q r) - 1
      = -(2 * p * QQ p q r) / (p * QQ p q r + PP p q r) := by
    field_simp
    ring
  have q2 : (PP p q r - p * QQ p q r) / (p * QQ p q r + PP p q r) + 1
      = 2 * PP p q r / (p * QQ p q r + PP p q r) := by
    field_simp
    ring
  rw [q1, q2]
  generalize PP (-((q - 1) * PP p q r) / ((q + 1) * QQ p q r))
    ((PP p q r - p * QQ p q r) / (p * QQ p q r + PP p q r))
    ((PP q r p - q * QQ q r p) / (q * QQ q r p + PP q r p)) = A at kc ⊢
  generalize QQ (-((q - 1) * PP p q r) / ((q + 1) * QQ p q r))
    ((PP p q r - p * QQ p q r) / (p * QQ p q r + PP p q r))
    ((PP q r p - q * QQ q r p) / (q * QQ q r p + PP q r p)) = B at kc ⊢
  have e1 : -(-(2 * p * QQ p q r) / (p * QQ p q r + PP p q r) * A)
      = 2 * p / (p * QQ p q r + PP p q r) * (QQ p q r * A) := by
    ring
  have e2 : p * (2 * PP p q r / (p * QQ p q r + PP p q r) * B)
      = 2 * p / (p * QQ p q r + PP p q r) * (PP p q r * B) := by
    ring
  rw [e1, e2, kc]

theorem OMA.solution : type_of% @OMA.S_mo_404710.main := by
  intro p q r h1 h2 h3
  refine ⟨pres p q r h1 h2 h3, ?_⟩
  intro g1 g2 g3
  exact ⟨inv1 p q r h1 h2 h3 g1, inv1 q r p h2 h3 h1 g2, inv1 r p q h3 h1 h2 g3⟩
