import OMAStatements.S_mo_219837

namespace OMA.S_mo_219837.CE

open Finset

instance fact_one_le_four : Fact (1 ≤ (4 : ENNReal)) := ⟨by norm_num⟩

noncomputable def S {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, y i ^ 4
noncomputable def E2 {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, y i ^ 2
noncomputable def F {n : ℕ} (y : Fin n → ℝ) : ℝ := Real.sqrt (S y) + 1/8 * E2 y
noncomputable def f {n : ℕ} (y : Fin n → ℝ) : ℝ := Real.sqrt (F y)

lemma S_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ S y :=
  Finset.sum_nonneg (fun i _ => by positivity)
lemma E2_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ E2 y :=
  Finset.sum_nonneg (fun i _ => by positivity)
lemma F_nonneg {n : ℕ} (y : Fin n → ℝ) : 0 ≤ F y := by
  unfold F; have := E2_nonneg y; positivity
lemma f_sq {n : ℕ} (y : Fin n → ℝ) : f y ^ 2 = F y := Real.sq_sqrt (F_nonneg y)

lemma S_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < S y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have : 0 < y i ^ 4 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => y i ^ 4)
    (fun j _ => by positivity) (Finset.mem_univ i))

lemma E2_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < E2 y := by
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra h; push Not at h; exact hy (funext h)
  have : 0 < y i ^ 2 := by positivity
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => y i ^ 2)
    (fun j _ => by positivity) (Finset.mem_univ i))

lemma sqrtS_eq {n : ℕ} (y : Fin n → ℝ) :
    Real.sqrt (S y) = ‖WithLp.toLp 4 y‖ ^ 2 := by
  rw [PiLp.norm_eq_sum (by norm_num)]
  have h4 : ((4 : ENNReal).toReal) = ((4:ℕ):ℝ) := by norm_num
  rw [h4]
  simp only [Real.rpow_natCast, Real.norm_eq_abs, pow_abs]
  have : ∀ i, |y i ^ 4| = y i ^ 4 := fun i => abs_of_nonneg (by positivity)
  simp only [this]
  rw [← Real.rpow_natCast]
  change √(S y) = (S y ^ _) ^ _
  rw [← Real.rpow_mul (S_nonneg y), Real.sqrt_eq_rpow]
  norm_num

lemma E2_eq {n : ℕ} (y : Fin n → ℝ) :
    E2 y = ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [E2]


lemma F_eq {n : ℕ} (y : Fin n → ℝ) :
    F y = ‖WithLp.toLp 4 y‖ ^ 2 + 1/8 * ‖WithLp.toLp 2 y‖ ^ 2 := by
  rw [F, sqrtS_eq, E2_eq]

lemma f_eq {n : ℕ} (y : Fin n → ℝ) :
    f y = Real.sqrt (‖WithLp.toLp 4 y‖ ^ 2 + 1/8 * ‖WithLp.toLp 2 y‖ ^ 2) := by
  rw [f, F_eq]

lemma key_cs (a1 a2 b1 b2 : ℝ) :
    Real.sqrt ((a1 + a2) ^ 2 + 1/8 * (b1 + b2) ^ 2) ≤
      Real.sqrt (a1 ^ 2 + 1/8 * b1 ^ 2) + Real.sqrt (a2 ^ 2 + 1/8 * b2 ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  set u := Real.sqrt (a1 ^ 2 + 1/8 * b1 ^ 2)
  set v := Real.sqrt (a2 ^ 2 + 1/8 * b2 ^ 2)
  have hu : u ^ 2 = a1 ^ 2 + 1/8 * b1 ^ 2 := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = a2 ^ 2 + 1/8 * b2 ^ 2 := Real.sq_sqrt (by positivity)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have h1 : (a1 * a2 + 1/8 * b1 * b2) ^ 2 ≤ (u * v) ^ 2 := by
    rw [mul_pow, hu, hv]; nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h2 : a1 * a2 + 1/8 * b1 * b2 ≤ u * v :=
    abs_le_of_sq_le_sq' h1 (by positivity) |>.2
  nlinarith

lemma f_add {n : ℕ} (x y : Fin n → ℝ) : f (x + y) ≤ f x + f y := by
  rw [f_eq, f_eq, f_eq]
  calc Real.sqrt (‖WithLp.toLp 4 (x + y)‖ ^ 2 + 1/8 * ‖WithLp.toLp 2 (x + y)‖ ^ 2)
      ≤ Real.sqrt ((‖WithLp.toLp 4 x‖ + ‖WithLp.toLp 4 y‖) ^ 2
          + 1/8 * (‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have h4 : ‖WithLp.toLp 4 (x + y)‖ ≤ ‖WithLp.toLp 4 x‖ + ‖WithLp.toLp 4 y‖ := by
          rw [WithLp.toLp_add]; exact norm_add_le _ _
        have h2 : ‖WithLp.toLp 2 (x + y)‖ ≤ ‖WithLp.toLp 2 x‖ + ‖WithLp.toLp 2 y‖ := by
          rw [WithLp.toLp_add]; exact norm_add_le _ _
        have h4' : (0:ℝ) ≤ ‖WithLp.toLp 4 (x + y)‖ := norm_nonneg _
        have h2' : (0:ℝ) ≤ ‖WithLp.toLp 2 (x + y)‖ := norm_nonneg _
        gcongr
    _ ≤ _ := key_cs _ _ _ _

lemma S_smul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : S (c • y) = c ^ 4 * S y := by
  simp [S, mul_pow, Finset.mul_sum]
lemma E2_smul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : E2 (c • y) = c ^ 2 * E2 y := by
  simp [E2, mul_pow, Finset.mul_sum]

lemma f_smul {n : ℕ} (c : ℝ) (y : Fin n → ℝ) : f (c • y) = |c| * f y := by
  rw [f, f, F, F, S_smul, E2_smul]
  have : c ^ 4 = (c ^ 2) ^ 2 := by ring
  rw [this, Real.sqrt_mul' _ (S_nonneg y), Real.sqrt_sq (by positivity)]
  rw [show c ^ 2 * Real.sqrt (S y) + 1/8 * (c ^ 2 * E2 y) = c ^ 2 * F y by rw [F]; ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  rfl

lemma f_zero {n : ℕ} : f (0 : Fin n → ℝ) = 0 := by
  simp [f, F, S, E2]

lemma f_pos {n : ℕ} {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < f y := by
  unfold f F; have := E2_pos hy; have := S_nonneg y
  apply Real.sqrt_pos.2; positivity

lemma f_strict {n : ℕ} (x y : Fin n → ℝ) (hx : f x ≤ 1) (hy : f y ≤ 1) (hxy : x ≠ y) :
    f ((1 / 2 : ℝ) • (x + y)) < 1 := by
  have h0x : 0 ≤ f x := Real.sqrt_nonneg _
  have h0y : 0 ≤ f y := Real.sqrt_nonneg _
  have hx2 : F x ≤ 1 := by rw [← f_sq]; nlinarith
  have hy2 : F y ≤ 1 := by rw [← f_sq]; nlinarith
  have hE : E2 ((1 / 2 : ℝ) • (x + y)) = (E2 x + E2 y) / 2 - E2 (x - y) / 4 := by
    have : ∀ i, ((1/2:ℝ) * (x i + y i))^2 = (x i^2 + y i^2)/2 - (x i - y i)^2/4 := by
      intro i; ring
    simp only [E2, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, this,
      Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
  have hpos : 0 < E2 (x - y) := E2_pos (sub_ne_zero.2 hxy)
  have hN : ‖WithLp.toLp 4 ((1 / 2 : ℝ) • (x + y))‖ ≤
      (‖WithLp.toLp 4 x‖ + ‖WithLp.toLp 4 y‖) / 2 := by
    rw [WithLp.toLp_smul, norm_smul, WithLp.toLp_add]
    have := norm_add_le (WithLp.toLp 4 x) (WithLp.toLp 4 y)
    norm_num; linarith
  have hN0 : (0:ℝ) ≤ ‖WithLp.toLp 4 ((1 / 2 : ℝ) • (x + y))‖ := norm_nonneg _
  have hFx := F_eq x
  have hFy := F_eq y
  rw [F, sqrtS_eq] at hFx hFy
  have hFm : F ((1 / 2 : ℝ) • (x + y)) < 1 := by
    rw [F, sqrtS_eq, hE]
    have ha : (0:ℝ) ≤ ‖WithLp.toLp 4 x‖ := norm_nonneg _
    have hb : (0:ℝ) ≤ ‖WithLp.toLp 4 y‖ := norm_nonneg _
    rw [F, sqrtS_eq] at hx2 hy2
    nlinarith [sq_nonneg (‖WithLp.toLp 4 x‖ - ‖WithLp.toLp 4 y‖)]
  unfold f
  rw [Real.sqrt_lt' one_pos]; simpa using hFm

lemma S_contDiff {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (S : (Fin n → ℝ) → ℝ) := by
  unfold S
  apply ContDiff.sum; intro i _
  exact (contDiff_apply ℝ ℝ i).pow 4

lemma E2_contDiff {n : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (E2 : (Fin n → ℝ) → ℝ) := by
  unfold E2
  apply ContDiff.sum; intro i _
  exact (contDiff_apply ℝ ℝ i).pow 2

lemma f_contDiffOn {n : ℕ} : ContDiffOn ℝ (⊤ : ℕ∞) (f : (Fin n → ℝ) → ℝ) {0}ᶜ := by
  intro y hy
  have hy' : y ≠ 0 := hy
  apply ContDiffAt.contDiffWithinAt
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => Real.sqrt (S z)) y :=
    S_contDiff.contDiffAt.sqrt (S_pos hy').ne'
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (F : (Fin n → ℝ) → ℝ) y :=
    h1.add (contDiffAt_const.mul E2_contDiff.contDiffAt)
  have hF : F y ≠ 0 := by
    unfold F; have := E2_pos hy'; have := Real.sqrt_nonneg (S y); positivity
  exact h2.sqrt hF

lemma quad_add_sub {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x h : Fin n → ℝ) (t : ℝ) :
    quad M (x + t • h) + quad M (x - t • h) = 2 * quad M x + 2 * t ^ 2 * quad M h := by
  simp only [quad, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
    sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

lemma quad_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    quad A y - quad B y = quad (A - B) y := by
  simp [quad, Matrix.sub_mulVec, dotProduct_sub]

lemma quad_unique {n : ℕ} (g : (Fin n → ℝ) → ℝ) (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ)
    (hA : (fun y => g y - quad A y) =o[nhds x] (fun y => ‖y - x‖ ^ 2))
    (hB : (fun y => g y - quad B y) =o[nhds x] (fun y => ‖y - x‖ ^ 2)) :
    ∀ h, quad A h = quad B h := by
  have hQ : (fun y => quad (A - B) y) =o[nhds x] (fun y => ‖y - x‖ ^ 2) := by
    have := hB.sub hA
    refine this.congr_left (fun y => ?_)
    rw [← quad_sub]; ring
  set M := A - B
  have hx : quad M x = 0 := by
    have := (hQ.def one_pos).self_of_nhds
    simpa using this
  intro h
  rw [← sub_eq_zero]
  rw [quad_sub]
  change quad M h = 0
  by_contra hne
  have hpos : 0 < |quad M h| := abs_pos.2 hne
  set δ := |quad M h| / (2 * (‖h‖ ^ 2 + 1))
  have hδ : 0 < δ := by positivity
  have hev := hQ.def hδ
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hball⟩ := hev
  set t := r / (2 * (‖h‖ + 1))
  have ht : 0 < t := by positivity
  have htn : ‖t • h‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have : t * ‖h‖ < r := by
      have h1 : t * (‖h‖ + 1) = r / 2 := by
        simp only [t]; field_simp
      nlinarith [norm_nonneg h]
    exact this
  have e1 := hball (y := x + t • h) (by simpa [dist_eq_norm] using htn)
  have e2 := hball (y := x - t • h) (by simpa [dist_eq_norm, norm_neg] using htn)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg ht.le, Real.norm_eq_abs] at e1 e2
  rw [abs_of_nonneg (sq_nonneg (t * ‖h‖))] at e1 e2
  have key := quad_add_sub M x h t
  rw [hx] at key
  have : 2 * t ^ 2 * |quad M h| ≤ 2 * δ * (t * ‖h‖) ^ 2 := by
    calc 2 * t ^ 2 * |quad M h| = |2 * t ^ 2 * quad M h| := by
          rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * t ^ 2)]
      _ = |quad M (x + t • h) + quad M (x - t • h)| := by rw [key]; ring_nf
      _ ≤ |quad M (x + t • h)| + |quad M (x - t • h)| := abs_add_le _ _
      _ ≤ 2 * δ * (t * ‖h‖) ^ 2 := by linarith
  have h3 : |quad M h| ≤ δ * ‖h‖ ^ 2 := by
    have : 0 < 2 * t ^ 2 := by positivity
    nlinarith
  have h4 : δ * ‖h‖ ^ 2 < |quad M h| := by
    simp only [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖h‖]
  linarith

noncomputable def sig {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (S x)
noncomputable def Lx {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i ^ 3 * y i
noncomputable def Px {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i, x i ^ 2 * y i ^ 2
noncomputable def qx {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  3 / sig x * Px x y - 2 / sig x ^ 3 * Lx x y ^ 2

noncomputable def A0 {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then 1/8 + 3 / sig x * x i ^ 2 else 0)
    - 2 / sig x ^ 3 * (x i ^ 3 * x j ^ 3)

lemma quad_A0 {n : ℕ} (x y : Fin n → ℝ) : quad (A0 x) y = 1/8 * E2 y + qx x y := by
  simp only [quad, A0, dotProduct, Matrix.mulVec, Matrix.of_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_sub]
  simp only [qx, E2, Px, Lx, sq, Finset.mul_sum, Finset.sum_mul]
  have h1 : ∑ x_1, y x_1 * ((1 / 8 + 3 / sig x * (x x_1 * x x_1)) * y x_1) =
      ∑ i, 1 / 8 * (y i * y i) + ∑ i, 3 / sig x * (x i * x i * (y i * y i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h2 : ∑ x_1, ∑ i, y x_1 * (2 / sig x ^ 3 * (x x_1 ^ 3 * x i ^ 3) * y i) =
      ∑ x_1, ∑ i, 2 / sig x ^ 3 * (x i ^ 3 * y i * (x x_1 ^ 3 * y x_1)) :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
  rw [h1, h2]; ring

lemma cs_L {n : ℕ} (x y : Fin n → ℝ) : Lx x y ^ 2 ≤ S x * Px x y := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => x i ^ 2) (fun i => x i * y i)
  have e1 : Lx x y = ∑ i, x i ^ 2 * (x i * y i) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  have e2 : S x = ∑ i, (x i ^ 2) ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)
  have e3 : Px x y = ∑ i, (x i * y i) ^ 2 := Finset.sum_congr rfl (fun i _ => by ring)
  rw [e1, e2, e3]; exact this

lemma sig_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < sig x := Real.sqrt_pos.2 (S_pos hx)
lemma sig_sq {n : ℕ} (x : Fin n → ℝ) : sig x ^ 2 = S x := Real.sq_sqrt (S_nonneg x)

lemma Px_nonneg {n : ℕ} (x y : Fin n → ℝ) : 0 ≤ Px x y :=
  Finset.sum_nonneg (fun i _ => by positivity)

lemma qx_ge {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (y : Fin n → ℝ) :
    Px x y / sig x ≤ qx x y := by
  have hs := sig_pos hx
  have hcs := cs_L x y
  rw [← sig_sq] at hcs
  unfold qx
  have : 2 / sig x ^ 3 * Lx x y ^ 2 ≤ 2 / sig x * Px x y := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hs]
    have : sig x ^ 3 = sig x * sig x ^ 2 := by ring
    rw [this]; nlinarith
  have : 3 / sig x * Px x y - 2 / sig x * Px x y = Px x y / sig x := by ring
  linarith

lemma qx_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (y : Fin n → ℝ) : 0 ≤ qx x y :=
  le_trans (div_nonneg (Px_nonneg x y) (sig_pos hx).le) (qx_ge hx y)

lemma A0_posDef {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : (A0 x).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, A0, Matrix.of_apply, star_trivial]
    by_cases h : i = j
    · subst h; ring
    · simp [h, Ne.symm h]; ring_nf; simp
  · intro y hy
    have := quad_A0 x y
    simp only [quad] at this
    simp only [star_trivial]
    rw [this]
    have := E2_pos hy; have := qx_nonneg hx y
    positivity

noncomputable def C3 {n : ℕ} (x h : Fin n → ℝ) : ℝ := ∑ i, x i * h i ^ 3
noncomputable def H4 {n : ℕ} (h : Fin n → ℝ) : ℝ := ∑ i, h i ^ 4

lemma S_expand {n : ℕ} (x h : Fin n → ℝ) :
    S (x + h) = S x + 4 * Lx x h + 6 * Px x h + 4 * C3 x h + H4 h := by
  simp only [S, Lx, Px, C3, H4, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma Px_expand {n : ℕ} (x h : Fin n → ℝ) :
    Px x (x + h) = S x + 2 * Lx x h + Px x h := by
  simp only [S, Lx, Px, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma Lx_expand {n : ℕ} (x h : Fin n → ℝ) :
    Lx x (x + h) = S x + Lx x h := by
  simp only [S, Lx, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma qx_expand {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (h : Fin n → ℝ) :
    qx x (x + h) = sig x + 2 * Lx x h / sig x + qx x h := by
  have hs := sig_pos hx
  have h2 := sig_sq x
  unfold qx; rw [Px_expand, Lx_expand, ← h2]
  field_simp; ring

lemma P_identity {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (h : Fin n → ℝ) :
    S (x + h) - qx x (x + h) ^ 2 =
      4 * C3 x h + H4 h - 4 * Lx x h * qx x h / sig x - qx x h ^ 2 := by
  have hs := sig_pos hx
  rw [S_expand, qx_expand hx]
  have h2 := sig_sq x
  have hq : qx x h = 3 / sig x * Px x h - 2 / sig x ^ 3 * Lx x h ^ 2 := rfl
  rw [← h2]
  rw [hq]
  field_simp; ring

lemma sum_pow_bound {n : ℕ} (a h : Fin n → ℝ) (k : ℕ) :
    |∑ i, a i * h i ^ k| ≤ (∑ i, |a i|) * ‖h‖ ^ k := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul, abs_pow]
  gcongr
  exact norm_le_pi_norm h i

lemma P_bound {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : ∃ C, ∀ h : Fin n → ℝ, ‖h‖ ≤ 1 →
    |S (x + h) - qx x (x + h) ^ 2| ≤ C * ‖h‖ ^ 3 := by
  have hs := sig_pos hx
  set s := sig x
  set a := ∑ i, |x i ^ 3|
  set b := ∑ i, |x i ^ 2|
  set c := ∑ i, |x i|
  set K := 3 / s * b + 2 / s ^ 3 * a ^ 2
  have ha : 0 ≤ a := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hc : 0 ≤ c := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hK : 0 ≤ K := by positivity
  refine ⟨4 * c + n + 4 * a * K / s + K ^ 2, fun h hr => ?_⟩
  set r := ‖h‖
  have hr0 : 0 ≤ r := norm_nonneg h
  rw [P_identity hx]
  have hL : |Lx x h| ≤ a * r := by
    have := sum_pow_bound (fun i => x i ^ 3) h 1
    simp only [pow_one] at this
    exact this
  have hQ : |Px x h| ≤ b * r ^ 2 := sum_pow_bound (fun i => x i ^ 2) h 2
  have hC : |C3 x h| ≤ c * r ^ 3 := sum_pow_bound (fun i => x i) h 3
  have hH : |H4 h| ≤ n * r ^ 4 := by
    have := sum_pow_bound (fun _ => (1:ℝ)) h 4
    simpa [H4] using this
  have hq : |qx x h| ≤ K * r ^ 2 := by
    unfold qx
    calc |3 / s * Px x h - 2 / s ^ 3 * Lx x h ^ 2|
        ≤ |3 / s * Px x h| + |2 / s ^ 3 * Lx x h ^ 2| := abs_sub _ _
      _ = 3 / s * |Px x h| + 2 / s ^ 3 * |Lx x h| ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 3 / s),
            abs_of_pos (by positivity : (0:ℝ) < 2 / s ^ 3), abs_pow]
      _ ≤ 3 / s * (b * r ^ 2) + 2 / s ^ 3 * (a * r) ^ 2 := by
          gcongr
      _ = K * r ^ 2 := by simp only [K]; ring
  have hr3 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr (by norm_num)
  have hq0 : 0 ≤ |qx x h| := abs_nonneg _
  have hL0 : 0 ≤ |Lx x h| := abs_nonneg _
  calc |4 * C3 x h + H4 h - 4 * Lx x h * qx x h / s - qx x h ^ 2|
      ≤ 4 * |C3 x h| + |H4 h| + 4 * |Lx x h| * |qx x h| / s + |qx x h| ^ 2 := by
        have e : |4 * Lx x h * qx x h / s| = 4 * |Lx x h| * |qx x h| / s := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hs]; norm_num
        have e2 : |qx x h ^ 2| = |qx x h| ^ 2 := abs_pow _ _
        have e3 : |4 * C3 x h| = 4 * |C3 x h| := by rw [abs_mul]; norm_num
        calc _ ≤ |4 * C3 x h + H4 h - 4 * Lx x h * qx x h / s| + |qx x h ^ 2| := abs_sub _ _
          _ ≤ |4 * C3 x h + H4 h| + |4 * Lx x h * qx x h / s| + |qx x h ^ 2| := by
              gcongr; exact abs_sub _ _
          _ ≤ |4 * C3 x h| + |H4 h| + |4 * Lx x h * qx x h / s| + |qx x h ^ 2| := by
              gcongr; exact abs_add_le _ _
          _ = _ := by rw [e, e2, e3]
    _ ≤ 4 * (c * r ^ 3) + n * r ^ 4 + 4 * (a * r) * (K * r ^ 2) / s + (K * r ^ 2) ^ 2 := by
        gcongr
    _ ≤ (4 * c + n + 4 * a * K / s + K ^ 2) * r ^ 3 := by
        have e4 : (K * r ^ 2) ^ 2 = K ^ 2 * r ^ 4 := by ring
        have e5 : 4 * (a * r) * (K * r ^ 2) / s = 4 * a * K / s * r ^ 3 := by ring
        rw [e4, e5]
        have : (n:ℝ) * r ^ 4 ≤ n * r ^ 3 := by gcongr
        have : K ^ 2 * r ^ 4 ≤ K ^ 2 * r ^ 3 := by gcongr
        nlinarith

lemma osc_A0 {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    (fun y => f y ^ 2 - quad (A0 x) y) =o[nhds x] (fun y => ‖y - x‖ ^ 2) := by
  have hs := sig_pos hx
  obtain ⟨C, hC⟩ := P_bound hx
  have hcont : Continuous (fun y : Fin n → ℝ => Real.sqrt (S y)) :=
    S_contDiff.continuous.sqrt
  have ev1 : ∀ᶠ y in nhds x, sig x / 2 < Real.sqrt (S y) :=
    (hcont.tendsto x).eventually (lt_mem_nhds (by have h' := hs; unfold sig at h' ⊢; linarith))
  have ev2 : ∀ᶠ y in nhds x, ‖y - x‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    simpa [dist_eq_norm] using hy
  have hO : (fun y => f y ^ 2 - quad (A0 x) y) =O[nhds x] (fun y => ‖y - x‖ ^ 3) := by
    apply Asymptotics.IsBigO.of_bound (2 * C / sig x)
    filter_upwards [ev1, ev2] with y h1 h2
    rw [f_sq, quad_A0]
    have e : F y - (1/8 * E2 y + qx x y) = Real.sqrt (S y) - qx x y := by unfold F; ring
    rw [e]
    have hy : y = x + (y - x) := by abel
    have hP := hC (y - x) h2
    rw [← hy] at hP
    have hq := qx_nonneg hx y
    have hden : 0 < Real.sqrt (S y) + qx x y := by linarith
    have hid : Real.sqrt (S y) - qx x y = (S y - qx x y ^ 2) / (Real.sqrt (S y) + qx x y) := by
      rw [eq_div_iff hden.ne']
      have := Real.sq_sqrt (S_nonneg y)
      nlinarith
    rw [hid, Real.norm_eq_abs, abs_div, abs_of_pos hden, div_le_iff₀ hden]
    simp only [norm_pow, norm_norm]
    have hr : 0 ≤ ‖y - x‖ ^ 3 := by positivity
    have hC0 : 0 ≤ C * ‖y - x‖ ^ 3 := le_trans (abs_nonneg _) hP
    calc |S y - qx x y ^ 2| ≤ C * ‖y - x‖ ^ 3 := hP
      _ = 2 * C / sig x * ‖y - x‖ ^ 3 * (sig x / 2) := by field_simp
      _ ≤ 2 * C / sig x * ‖y - x‖ ^ 3 * (Real.sqrt (S y) + qx x y) := by
          have : 0 ≤ 2 * C / sig x * ‖y - x‖ ^ 3 := by
            have : 2 * C / sig x * ‖y - x‖ ^ 3 = 2 / sig x * (C * ‖y - x‖ ^ 3) := by ring
            rw [this]; positivity
          gcongr; linarith
  exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_sub_pow_sub x (by norm_num))

lemma amgm {n : ℕ} (hn : n ≠ 0) (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / n) ^ n := by
  have hnr : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) (fun _ => (n:ℝ)⁻¹) z
    (fun i _ => by positivity) (by simp [Finset.card_univ]; field_simp) (fun i _ => hz i)
  rw [Real.finsetProd_rpow _ _ (fun i _ => hz i)] at h
  have hP : 0 ≤ ∏ i, z i := Finset.prod_nonneg (fun i _ => hz i)
  have h2 : (∑ i, (n:ℝ)⁻¹ * z i) = (∑ i, z i) / n := by
    rw [← Finset.mul_sum]; field_simp
  rw [h2] at h
  calc ∏ i, z i = ((∏ i, z i) ^ ((n:ℝ)⁻¹)) ^ n := (Real.rpow_inv_natCast_pow hP hn).symm
    _ ≤ ((∑ i, z i) / n) ^ n := by gcongr

lemma f_le_one_coord {n : ℕ} (z : Fin n → ℝ) (hz : f z ≤ 1) (i : Fin n) : z i ^ 2 ≤ 1 := by
  have h0 : 0 ≤ f z := Real.sqrt_nonneg _
  have hF : F z ≤ 1 := by rw [← f_sq]; nlinarith
  have hS : Real.sqrt (S z) ≤ 1 := by
    unfold F at hF; have := E2_nonneg z; linarith
  have hS1 : S z ≤ 1 := by
    have := Real.sq_sqrt (S_nonneg z); nlinarith [Real.sqrt_nonneg (S z)]
  have : z i ^ 4 ≤ S z := Finset.single_le_sum (f := fun i => z i ^ 4)
    (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [sq_nonneg (z i ^ 2)]

/-- Hadamard-type bound: if a determinant-one `T` maps the ellipsoid `∑ c_j y_j² ≤ 1` into
the cube, then `∏ c_j ≥ 1`. -/
lemma cube_det {n : ℕ} (hn : n ≠ 0) (c : Fin n → ℝ) (hc : ∀ j, 0 < c j)
    (T : Matrix (Fin n) (Fin n) ℝ) (hT : T.det = 1)
    (hcube : ∀ y : Fin n → ℝ, ∑ j, c j * y j ^ 2 ≤ 1 → ∀ i, (T.mulVec y) i ^ 2 ≤ 1) :
    1 ≤ ∏ j, c j := by
  set g : Fin n → ℝ := fun i => ∑ j, T i j ^ 2 / c j
  have hg0 : ∀ i, 0 ≤ g i := fun i => Finset.sum_nonneg (fun j _ => by
    have := hc j; positivity)
  have hg1 : ∀ i, g i ≤ 1 := by
    intro i
    rcases (hg0 i).eq_or_lt with h | h
    · rw [← h]; norm_num
    set y : Fin n → ℝ := fun j => T i j / (c j * Real.sqrt (g i))
    have hsq : Real.sqrt (g i) ^ 2 = g i := Real.sq_sqrt (hg0 i)
    have hsp : 0 < Real.sqrt (g i) := Real.sqrt_pos.2 h
    have hy1 : ∑ j, c j * y j ^ 2 = 1 := by
      have : ∀ j, c j * y j ^ 2 = (T i j ^ 2 / c j) / g i := by
        intro j; simp only [y]; have := hc j; rw [div_pow, mul_pow, hsq]; field_simp
      simp only [this, ← Finset.sum_div]
      exact div_self h.ne'
    have hTy : (T.mulVec y) i = Real.sqrt (g i) := by
      simp only [Matrix.mulVec, dotProduct, y]
      have : ∀ j, T i j * (T i j / (c j * Real.sqrt (g i))) =
          (T i j ^ 2 / c j) / Real.sqrt (g i) := by
        intro j; have := hc j; field_simp
      simp only [this, ← Finset.sum_div]
      change g i / Real.sqrt (g i) = _
      rw [div_eq_iff hsp.ne', ← sq, hsq]
    have := hcube y hy1.le i
    rw [hTy, hsq] at this
    exact this
  set D := Matrix.diagonal (fun j => (c j)⁻¹)
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun j => by have := hc j; simp; positivity)
  set G := T * D * T.conjTranspose
  have hG : G.PosSemidef := hD.mul_mul_conjTranspose_same T
  have hGii : ∀ i, G i i = g i := by
    intro i
    simp only [G, g]
    rw [Matrix.mul_apply]
    simp only [D, Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hdet : G.det = ∏ j, (c j)⁻¹ := by
    simp only [G, D, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_diagonal, hT,
      star_trivial]; ring
  have htr : G.trace = ∑ i, g i := by
    simp only [Matrix.trace, Matrix.diag, hGii]
  have hev := hG.1.det_eq_prod_eigenvalues
  have hte := hG.1.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hev hte
  have hnn : ∀ i, 0 ≤ hG.1.eigenvalues i := hG.eigenvalues_nonneg
  have hsum : ∑ i, hG.1.eigenvalues i ≤ n := by
    rw [← hte, htr]
    calc ∑ i, g i ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum (fun i _ => hg1 i)
      _ = n := by simp
  have hprod : ∏ j, (c j)⁻¹ ≤ 1 := by
    rw [← hdet, hev]
    refine (amgm hn _ hnn).trans ?_
    have hnr : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    apply pow_le_one₀ (div_nonneg (Finset.sum_nonneg (fun i _ => hnn i)) hnr.le)
    rw [div_le_one hnr]; exact hsum
  rw [Finset.prod_inv_distrib] at hprod
  have hpos : 0 < ∏ j, c j := Finset.prod_pos (fun j _ => hc j)
  rwa [inv_le_one₀ hpos] at hprod

lemma no_T (x : Fin 16 → ℝ) (hx1 : f x = 1) (A : Matrix (Fin 16) (Fin 16) ℝ)
    (hA : IsOsculating f A x) (T : Matrix.SpecialLinearGroup (Fin 16) ℝ)
    (hT : ∀ y : Fin 16 → ℝ, quad A y ≤ 1 → f ((T : Matrix (Fin 16) (Fin 16) ℝ).mulVec y) ≤ 1) :
    False := by
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [f_zero] at hx1; norm_num at hx1
  have hs := sig_pos hx0
  have hq : ∀ y, quad A y = quad (A0 x) y :=
    quad_unique (fun y => f y ^ 2) A (A0 x) x hA.2 (osc_A0 hx0)
  set c : Fin 16 → ℝ := fun j => 1/8 + 3 / sig x * x j ^ 2
  have hc : ∀ j, 0 < c j := fun j => by simp only [c]; positivity
  have hcube : ∀ y : Fin 16 → ℝ, ∑ j, c j * y j ^ 2 ≤ 1 →
      ∀ i, ((T : Matrix (Fin 16) (Fin 16) ℝ).mulVec y) i ^ 2 ≤ 1 := by
    intro y hy i
    apply f_le_one_coord
    apply hT
    rw [hq, quad_A0]
    have e : ∑ j, c j * y j ^ 2 = 1/8 * E2 y + 3 / sig x * Px x y := by
      simp only [c, E2, Px, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have : qx x y ≤ 3 / sig x * Px x y := by
      unfold qx; have : 0 ≤ 2 / sig x ^ 3 * Lx x y ^ 2 := by positivity
      linarith
    linarith
  have h1 := cube_det (by norm_num) c hc (T : Matrix (Fin 16) (Fin 16) ℝ) T.prop hcube
  have h2 := amgm (by norm_num) c (fun j => (hc j).le)
  have hsx : ∑ j, x j ^ 2 ≤ 4 * sig x := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => x j ^ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have e : ∑ j, (x j ^ 2) ^ 2 = sig x ^ 2 := by
      rw [sig_sq]; exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e] at h
    have h0 : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun j _ => by positivity)
    norm_num at h
    nlinarith
  have hsum : ∑ j, c j ≤ 14 := by
    have e : ∑ j, c j = 2 + 3 / sig x * ∑ j, x j ^ 2 := by
      simp only [c, Finset.sum_add_distrib, ← Finset.mul_sum]; simp; norm_num
    rw [e]
    have : 3 / sig x * ∑ j, x j ^ 2 ≤ 12 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hs]; linarith
    linarith
  have h3 : ((∑ j, c j) / ((16 : ℕ) : ℝ)) ^ 16 ≤ (14 / 16 : ℝ) ^ 16 := by
    have h0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg (fun j _ => (hc j).le)
    gcongr
    norm_num <;> linarith
  have : (14 / 16 : ℝ) ^ 16 < 1 := by norm_num
  linarith

end OMA.S_mo_219837.CE

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219837.main) := by
  intro hmain
  obtain ⟨x, hx1, A, hA, T, hT⟩ := hmain 16 (by norm_num) OMA.S_mo_219837.CE.f
    OMA.S_mo_219837.CE.f_contDiffOn (fun y hy => OMA.S_mo_219837.CE.f_pos hy)
    OMA.S_mo_219837.CE.f_zero OMA.S_mo_219837.CE.f_smul OMA.S_mo_219837.CE.f_add
    OMA.S_mo_219837.CE.f_strict
    (fun x hx => ⟨OMA.S_mo_219837.CE.A0 x,
      OMA.S_mo_219837.CE.A0_posDef (by
        rintro rfl; rw [OMA.S_mo_219837.CE.f_zero] at hx; norm_num at hx),
      OMA.S_mo_219837.CE.osc_A0 (by
        rintro rfl; rw [OMA.S_mo_219837.CE.f_zero] at hx; norm_num at hx)⟩)
  exact OMA.S_mo_219837.CE.no_T x hx1 A hA T hT
