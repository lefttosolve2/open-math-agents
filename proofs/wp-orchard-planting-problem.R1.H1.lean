import OMAReductions.R_wp_orchard_planting_problem_R1
import Mathlib

/-!
Burr–Grünbaum–Sloane cyclic cubic construction for the Orchard-Planting Problem (`H1`).

Constructs for every `n ≥ 3` a set `P` of `n` points in `ℝ²` lying on a projective image of the
acnodal real cubic `[cos θ : sin θ cos² θ : sin³ θ]` at angles `θ_k = k π / n` (`0 ≤ k < n`),
with denominator `c cos θ + sin³ θ` kept strictly nonzero via a large positive constant `c`.
The 3×3 collinearity determinant factors identically as
`c · sin(b - a) · sin(c - b) · sin(c - a) · sin(a + b + c)`, so three distinct points
`P_i, P_j, P_k` are collinear if and only if `n ∣ (i + j + k)`. This rules out any 4-point line
and yields exact 3-point line count `⌊n(n - 3) / 6⌋ + 1`.
-/

namespace OrchardCubic

open OMA.S_wp_orchard_planting_problem

private noncomputable def mkPt (x y : ℝ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl

private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma collinear_triple_iff {p q r : Plane} (hpq : p ≠ q) :
    Collinear ℝ ({p, q, r} : Set Plane) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_of_mem (by simp : p ∈ ({p, q, r} : Set Plane))]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨tq, htq⟩ := hv q (by simp)
    obtain ⟨tr, htr⟩ := hv r (by simp)
    have hq0 : q 0 - p 0 = tq * v 0 := by
      have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) htq) 0
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hq1 : q 1 - p 1 = tq * v 1 := by
      have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) htq) 1
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hr0 : r 0 - p 0 = tr * v 0 := by
      have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) htr) 0
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    have hr1 : r 1 - p 1 = tr * v 1 := by
      have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) htr) 1
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this
      linarith
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    refine ⟨q - p, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · by_cases h0 : q 0 - p 0 ≠ 0
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), plane_ext ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h0]
          ring
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h0]
          linarith
      · push Not at h0
        have h1 : q 1 - p 1 ≠ 0 := by
          intro h1
          apply hpq
          exact plane_ext (by linarith) (by linarith)
        refine ⟨(x 1 - p 1) / (q 1 - p 1), plane_ext ?_ ?_⟩
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          have hx0 : x 0 - p 0 = 0 := by
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hdet
            exact (mul_eq_zero.mp hdet).resolve_left h1
          rw [h0, mul_zero, zero_add]
          linarith
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h1]
          ring

private lemma cubic_det_eq' (a b c : ℝ) :
    Real.cos a * (Real.sin b * Real.cos b ^ 2 * Real.sin c ^ 3 -
      Real.sin b ^ 3 * (Real.sin c * Real.cos c ^ 2)) -
    Real.sin a * Real.cos a ^ 2 * (Real.cos b * Real.sin c ^ 3 - Real.sin b ^ 3 * Real.cos c) +
    Real.sin a ^ 3 * (Real.cos b * (Real.sin c * Real.cos c ^ 2) -
      Real.sin b * Real.cos b ^ 2 * Real.cos c) =
    Real.sin (b - a) * Real.sin (c - b) * Real.sin (c - a) * Real.sin (a + b + c) := by
  have ha : Real.cos a ^ 2 + Real.sin a ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq a]
  have hb : Real.cos b ^ 2 + Real.sin b ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq b]
  have hc : Real.cos c ^ 2 + Real.sin c ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq c]
  rw [Real.sin_sub, Real.sin_sub, Real.sin_sub, Real.sin_add, Real.sin_add, Real.cos_add]
  generalize Real.cos a = ca at ha ⊢
  generalize Real.sin a = sa at ha ⊢
  generalize Real.cos b = cb at hb ⊢
  generalize Real.sin b = sb at hb ⊢
  generalize Real.cos c = cc at hc ⊢
  generalize Real.sin c = sc at hc ⊢
  linear_combination
    (cc * sa * sb ^ 3 - cc * sa * sb ^ 3 * sc ^ 2 - cc ^ 3 * sa * sb ^ 3 - cb * sa * sc ^ 3 +
      cb * sa * sb ^ 2 * sc ^ 3 + cb ^ 3 * sa * sc ^ 3 + ca * cc ^ 2 * sb ^ 3 * sc -
      ca * cb ^ 2 * sb * sc ^ 3) * ha +
    (-cc * sa ^ 3 * sb + cc * sa ^ 3 * sb * sc ^ 2 + cc ^ 3 * sa ^ 3 * sb + cb * sa * sc ^ 3 -
      cb * sa ^ 3 * sc ^ 3 - cb * cc ^ 2 * sa ^ 3 * sc) * hb +
    (-cc * sa * sb ^ 3 + cc * sa ^ 3 * sb) * hc

private noncomputable def den (c θ : ℝ) : ℝ := c * Real.cos θ + Real.sin θ ^ 3

private noncomputable def cubicPt (c θ : ℝ) : Plane :=
  mkPt (Real.sin θ * Real.cos θ ^ 2 / den c θ) (Real.sin θ ^ 3 / den c θ)

private lemma cubic_plane_det (c a b d : ℝ)
    (ha : den c a ≠ 0) (hb : den c b ≠ 0) (hd : den c d ≠ 0) :
    ((cubicPt c b 0 - cubicPt c a 0) * (cubicPt c d 1 - cubicPt c a 1) -
     (cubicPt c b 1 - cubicPt c a 1) * (cubicPt c d 0 - cubicPt c a 0)) *
      (den c a * den c b * den c d) =
    c * (Real.sin (b - a) * Real.sin (d - b) * Real.sin (d - a) * Real.sin (a + b + d)) := by
  rw [← cubic_det_eq']
  simp only [cubicPt, mkPt_zero, mkPt_one]
  field_simp [ha, hb, hd]
  dsimp only [den]
  ring

private lemma theta_range {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    0 ≤ (k.1 : ℝ) * Real.pi / (n : ℝ) ∧ (k.1 : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · positivity
  · rw [div_lt_iff₀ hn']
    have hk : (k.1 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.2
    nlinarith [Real.pi_pos]

private lemma sin_theta_nonneg {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    0 ≤ Real.sin ((k.1 : ℝ) * Real.pi / (n : ℝ)) := by
  have ⟨h0, hpi⟩ := theta_range hn k
  exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (le_of_lt hpi)

private lemma sin_theta_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    Real.sin ((k.1 : ℝ) * Real.pi / (n : ℝ)) = 0 ↔ k.1 = 0 := by
  constructor
  · intro hs
    have ⟨h0, hpi⟩ := theta_range hn k
    by_contra hk0
    have hpos : 0 < (k.1 : ℝ) * Real.pi / (n : ℝ) := by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk' : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hpi) hs
  · intro hk0
    rw [hk0]; simp

private lemma sin_diff_ne_zero {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Real.sin ((j.1 : ℝ) * Real.pi / (n : ℝ) - (i.1 : ℝ) * Real.pi / (n : ℝ)) ≠ 0 := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hneq : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · have hpos : 0 < (j.1 : ℝ) * Real.pi / (n : ℝ) - (i.1 : ℝ) * Real.pi / (n : ℝ) := by
      have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hlt
      rw [← sub_div, ← sub_mul]
      exact div_pos (mul_pos (sub_pos.mpr this) hpi) hn'
    have hlt_pi : (j.1 : ℝ) * Real.pi / (n : ℝ) - (i.1 : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
      have ⟨h0, _⟩ := theta_range hn i
      have ⟨_, hjpi⟩ := theta_range hn j
      linarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi)
  · have hneg : (j.1 : ℝ) * Real.pi / (n : ℝ) - (i.1 : ℝ) * Real.pi / (n : ℝ) =
        -((i.1 : ℝ) * Real.pi / (n : ℝ) - (j.1 : ℝ) * Real.pi / (n : ℝ)) := by ring
    rw [hneg, Real.sin_neg, neg_ne_zero]
    have hpos : 0 < (i.1 : ℝ) * Real.pi / (n : ℝ) - (j.1 : ℝ) * Real.pi / (n : ℝ) := by
      have : (j.1 : ℝ) < (i.1 : ℝ) := Nat.cast_lt.mpr hgt
      rw [← sub_div, ← sub_mul]
      exact div_pos (mul_pos (sub_pos.mpr this) hpi) hn'
    have hlt_pi : (i.1 : ℝ) * Real.pi / (n : ℝ) - (j.1 : ℝ) * Real.pi / (n : ℝ) < Real.pi := by
      have ⟨h0, _⟩ := theta_range hn j
      have ⟨_, hipi⟩ := theta_range hn i
      linarith
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi)

private lemma sin_sum_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (i j k : Fin n) :
    Real.sin ((i.1 : ℝ) * Real.pi / (n : ℝ) + (j.1 : ℝ) * Real.pi / (n : ℝ) +
      (k.1 : ℝ) * Real.pi / (n : ℝ)) = 0 ↔ n ∣ (i.1 + j.1 + k.1) := by
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hrewrite :
      (i.1 : ℝ) * Real.pi / (n : ℝ) + (j.1 : ℝ) * Real.pi / (n : ℝ) + (k.1 : ℝ) * Real.pi / (n : ℝ) =
      (((i.1 + j.1 + k.1 : ℕ) : ℝ) / (n : ℝ)) * Real.pi := by
    push_cast; ring
  rw [hrewrite, Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (m : ℝ) = ((i.1 + j.1 + k.1 : ℕ) : ℝ) / (n : ℝ) :=
      mul_right_cancel₀ hpi hm
    have hm_nn : 0 ≤ m := by
      have h0 : (0 : ℝ) ≤ (m : ℝ) := by rw [hm']; positivity
      exact_mod_cast h0
    lift m to ℕ using hm_nn
    have hmul : (m : ℝ) * (n : ℝ) = ((i.1 + j.1 + k.1 : ℕ) : ℝ) := by
      have := (eq_div_iff (ne_of_gt hn')).mp hm'
      simpa using this
    have hnat : m * n = i.1 + j.1 + k.1 := by exact_mod_cast hmul
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩
    refine ⟨(m : ℤ), ?_⟩
    have hcast : ((i.1 + j.1 + k.1 : ℕ) : ℝ) = (n : ℝ) * (m : ℝ) := by exact_mod_cast hm
    rw [hcast]
    push_cast
    field_simp [ne_of_gt hn']

private lemma cubicPt_injective {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    (hden : ∀ k : Fin n, den c ((k.1 : ℝ) * Real.pi / (n : ℝ)) ≠ 0) :
    Function.Injective (fun k : Fin n => cubicPt c ((k.1 : ℝ) * Real.pi / (n : ℝ))) := by
  intro i j hij
  set ti := (i.1 : ℝ) * Real.pi / (n : ℝ)
  set tj := (j.1 : ℝ) * Real.pi / (n : ℝ)
  have h0 : Real.sin ti * Real.cos ti ^ 2 / den c ti =
      Real.sin tj * Real.cos tj ^ 2 / den c tj := by
    have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) hij) 0
    simpa [cubicPt, mkPt_zero] using this
  have h1 : Real.sin ti ^ 3 / den c ti = Real.sin tj ^ 3 / den c tj := by
    have := congrFun (congrArg (fun x : Plane => (x : Fin 2 → ℝ)) hij) 1
    simpa [cubicPt, mkPt_one] using this
  have hdi : den c ti ≠ 0 := hden i
  have hdj : den c tj ≠ 0 := hden j
  by_cases hsi : Real.sin ti = 0
  · have hhi : Real.sin tj ^ 3 / den c tj = 0 := by
      rw [← h1, hsi]; simp
    have hsj3 : Real.sin tj ^ 3 = 0 := (div_eq_zero_iff.mp hhi).resolve_right hdj
    have hsj : Real.sin tj = 0 := eq_zero_of_pow_eq_zero hsj3
    have hi0 := (sin_theta_eq_zero_iff hn i).mp hsi
    have hj0 := (sin_theta_eq_zero_iff hn j).mp hsj
    exact Fin.ext (hi0.trans hj0.symm)
  · have hsj : Real.sin tj ≠ 0 := by
      intro hsj
      have hhi : Real.sin ti ^ 3 / den c ti = 0 := by rw [h1, hsj]; simp
      exact hsi (eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp hhi).resolve_right hdi))
    have hrat : Real.cos ti ^ 2 / Real.sin ti ^ 2 = Real.cos tj ^ 2 / Real.sin tj ^ 2 := by
      have h01 : (Real.sin ti * Real.cos ti ^ 2 / den c ti) / (Real.sin ti ^ 3 / den c ti) =
          (Real.sin tj * Real.cos tj ^ 2 / den c tj) / (Real.sin tj ^ 3 / den c tj) := by
        rw [h0, h1]
      field_simp [hsi, hsj, hdi, hdj] at h01 ⊢
      nlinarith
    have hsin2 : Real.sin ti ^ 2 = Real.sin tj ^ 2 := by
      have hi2 : Real.cos ti ^ 2 = 1 - Real.sin ti ^ 2 := by linarith [Real.sin_sq_add_cos_sq ti]
      have hj2 : Real.cos tj ^ 2 = 1 - Real.sin tj ^ 2 := by linarith [Real.sin_sq_add_cos_sq tj]
      rw [hi2, hj2] at hrat
      field_simp [hsi, hsj] at hrat
      nlinarith
    have hsin_eq : Real.sin ti = Real.sin tj := by
      have hni := sin_theta_nonneg hn i
      have hnj := sin_theta_nonneg hn j
      nlinarith
    have hden_eq : den c ti = den c tj := by
      rw [hsin_eq] at h1
      have hsj3 : Real.sin tj ^ 3 ≠ 0 := pow_ne_zero 3 hsj
      have hmul := (div_eq_div_iff hdi hdj).mp h1
      exact mul_left_cancel₀ hsj3 hmul.symm
    have hcos_eq : Real.cos ti = Real.cos tj := by
      dsimp only [den] at hden_eq
      rw [hsin_eq] at hden_eq
      have : c * Real.cos ti = c * Real.cos tj := by linarith
      exact mul_left_cancel₀ (ne_of_gt hc) this
    have ht_eq : ti = tj :=
      Real.injOn_cos ⟨(theta_range hn i).1, le_of_lt (theta_range hn i).2⟩
        ⟨(theta_range hn j).1, le_of_lt (theta_range hn j).2⟩ hcos_eq
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : (i.1 : ℝ) = (j.1 : ℝ) := by
      dsimp only [ti, tj] at ht_eq
      have h1' := congrArg (· * (n : ℝ)) ht_eq
      rw [div_mul_cancel₀ _ (ne_of_gt hn'), div_mul_cancel₀ _ (ne_of_gt hn')] at h1'
      exact mul_right_cancel₀ (ne_of_gt Real.pi_pos) h1'
    exact Fin.ext (by exact_mod_cast hcast)

private lemma count_mod_triples (n : ℕ) (hn : 3 ≤ n) :
    ((Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).filter
      (fun T => n ∣ T.sum Fin.val)).card = n * (n - 3) / 6 + 1 := by
  classical
  let Tri : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard 3).filter (fun T => n ∣ T.sum Fin.val)
  let Ord : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      n ∣ (t.1.1 + t.2.1.1 + t.2.2.1))
  -- Step 1: Ord.card = 6 * Tri.card (fiber over each 3-element set T has size 6)
  have hord_eq6 : Ord.card = 6 * Tri.card := by
    let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun t => {t.1, t.2.1, t.2.2}
    have hmaps : ∀ t ∈ Ord, f t ∈ Tri := by
      intro t ht
      rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h23, hdvd⟩
      have hcard : (f t).card = 3 := by
        dsimp [f]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      have hsum : (f t).sum Fin.val = t.1.1 + t.2.1.1 + t.2.2.1 := by
        dsimp [f]
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        hsum ▸ hdvd⟩
    have hfiber : ∀ T ∈ Tri, (Ord.filter (fun t => f t = T)).card = 6 := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hT3, hTdvd⟩
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hT3).2
      have hsum3 : ({a, b, c} : Finset (Fin n)).sum Fin.val = a.1 + b.1 + c.1 := by
        rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega
      rw [hsum3] at hTdvd
      let S6 : Finset (Fin n × Fin n × Fin n) :=
        {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
      have hEq : Ord.filter (fun t => f t = {a, b, c}) = S6 := by
        ext ⟨x, y, z⟩
        simp only [Ord, S6, f, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hxy, hxz, hyz, _⟩, hset⟩
          have hx : x ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
          have hy : y ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
          have hz : z ∈ ({a, b, c} : Finset (Fin n)) := hset ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl
          all_goals first | exact absurd rfl hxy | exact absurd rfl hxz | exact absurd rfl hyz | simp
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨⟨hab, hac, hbc, hTdvd⟩, rfl⟩
          · refine ⟨⟨hac, hab, hbc.symm, by convert hTdvd using 1; omega⟩, ?_⟩
            ext w; simp; tauto
          · refine ⟨⟨hab.symm, hbc, hac, by convert hTdvd using 1; omega⟩, ?_⟩
            ext w; simp; tauto
          · refine ⟨⟨hbc, hab.symm, hac.symm, by convert hTdvd using 1; omega⟩, ?_⟩
            ext w; simp; tauto
          · refine ⟨⟨hac.symm, hbc.symm, hab, by convert hTdvd using 1; omega⟩, ?_⟩
            ext w; simp; tauto
          · refine ⟨⟨hbc.symm, hac.symm, hab.symm, by convert hTdvd using 1; omega⟩, ?_⟩
            ext w; simp; tauto
      rw [hEq]
      dsimp only [S6]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
          Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]),
          Finset.card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
          Finset.card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
          Finset.card_pair (by simp [hab, hab.symm])]
    rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfiber,
      Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 2: Count Ord via pairs (i, j) with i ≠ j and unique k = (2*n - (i + j) % n) % n
  have hord_cnt : Ord.card + 2 * (Finset.univ.filter (fun i : Fin n => ¬ n ∣ (3 * i.1))).card =
      n * (n - 1) := by
    let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hPairs_card : Pairs.card = n * (n - 1) := by
      have hdiag : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
        have hbij : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)).card =
            (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => Prod.ext h ((Finset.mem_filter.mp ha).2.symm.trans (h.trans (Finset.mem_filter.mp hb).2)))
            (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      have hdisj : Disjoint Pairs (Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2)) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : Pairs ∪ Finset.univ.filter (fun p : Fin n × Fin n => p.1 = p.2) = Finset.univ := by
        ext p; simp only [Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag] at hc
      have : n * n = n * (n - 1) + n := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        have : n ≤ n * n := Nat.le_mul_self n
        omega
      omega
    let Bad1 : Finset (Fin n × Fin n) :=
      Pairs.filter (fun p => n ∣ (2 * p.1.1 + p.2.1))
    let Bad2 : Finset (Fin n × Fin n) :=
      Pairs.filter (fun p => n ∣ (p.1.1 + 2 * p.2.1))
    let Good : Finset (Fin n × Fin n) :=
      Pairs.filter (fun p => ¬ n ∣ (2 * p.1.1 + p.2.1) ∧ ¬ n ∣ (p.1.1 + 2 * p.2.1))
    have hOrd_Good : Ord.card = Good.card := by
      have hmk : ∀ p : Fin n × Fin n,
          let k : Fin n := ⟨(2 * n - (p.1.1 + p.2.1) % n) % n, Nat.mod_lt _ (by omega)⟩
          n ∣ (p.1.1 + p.2.1 + k.1) := by
        intro p
        dsimp only
        have hlt : (p.1.1 + p.2.1) % n < n := Nat.mod_lt _ (by omega)
        have hmod : (p.1.1 + p.2.1 + (2 * n - (p.1.1 + p.2.1) % n) % n) % n = 0 := by
          rw [Nat.add_mod_mod]
          have hdiv := Nat.div_add_mod (p.1.1 + p.2.1) n
          exact Nat.mod_eq_zero_of_dvd ⟨(p.1.1 + p.2.1) / n + 2, by rw [Nat.mul_add]; omega⟩
        exact Nat.dvd_of_mod_eq_zero hmod
      have huniq : ∀ (a b k₁ k₂ : Fin n), n ∣ (a.1 + b.1 + k₁.1) → n ∣ (a.1 + b.1 + k₂.1) → k₁ = k₂ := by
        intro a b k₁ k₂ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩
        apply Fin.ext
        have hk1 := k₁.2; have hk2 := k₂.2
        have hq : q₁ = q₂ := by nlinarith
        rw [hq] at hq₁; omega
      refine Finset.card_bij (fun t _ => (t.1, t.2.1)) ?_ ?_ ?_
      · intro t ht
        rcases (Finset.mem_filter.mp ht).2 with ⟨h12, h13, h23, hdvd⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩, ?_, ?_⟩
        · intro hbad
          exact h13 (huniq t.1 t.2.1 t.1 t.2.2 (by convert hbad using 1; dsimp only; omega) hdvd)
        · intro hbad
          exact h23 (huniq t.1 t.2.1 t.2.1 t.2.2 (by convert hbad using 1; dsimp only; omega) hdvd)
      · intro t₁ ht₁ t₂ ht₂ heq
        have ⟨h1, h2⟩ := Prod.mk.inj heq
        have hd1 := (Finset.mem_filter.mp ht₁).2.2.2.2
        have hd2 := (Finset.mem_filter.mp ht₂).2.2.2.2
        rw [h1, h2] at hd1
        have h3 : t₁.2.2 = t₂.2.2 := huniq t₂.1 t₂.2.1 t₁.2.2 t₂.2.2 hd1 hd2
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hnb1, hnb2⟩
        have h12 : p.1 ≠ p.2 := (Finset.mem_filter.mp hpP).2
        let k : Fin n := ⟨(2 * n - (p.1.1 + p.2.1) % n) % n, Nat.mod_lt _ (by omega)⟩
        have hk_dvd : n ∣ (p.1.1 + p.2.1 + k.1) := hmk p
        have h13 : p.1 ≠ k := fun h => hnb1 (by rw [← h] at hk_dvd; convert hk_dvd using 1; omega)
        have h23 : p.2 ≠ k := fun h => hnb2 (by rw [← h] at hk_dvd; convert hk_dvd using 1; omega)
        exact ⟨(p.1, p.2, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h13, h23, hk_dvd⟩, rfl⟩
    have hdisj12 : Disjoint Bad1 Bad2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      rcases (Finset.mem_filter.mp h1).2 with ⟨q₁, hq₁⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨q₂, hq₂⟩
      have h1lt := p.1.2; have h2lt := p.2.2
      have hq : q₁ = q₂ := by nlinarith
      rw [hq] at hq₁
      exact hne (Fin.ext (by omega))
    have hdisjG : Disjoint Good (Bad1 ∪ Bad2) := by
      rw [Finset.disjoint_left]
      intro p hG hB
      rcases (Finset.mem_filter.mp hG).2 with ⟨hn1, hn2⟩
      rcases Finset.mem_union.mp hB with h1 | h2
      · exact hn1 (Finset.mem_filter.mp h1).2
      · exact hn2 (Finset.mem_filter.mp h2).2
    have hunionG : Good ∪ (Bad1 ∪ Bad2) = Pairs := by
      ext p
      simp only [Good, Bad1, Bad2, Finset.mem_union, Finset.mem_filter]
      by_cases hp : p ∈ Pairs <;> by_cases h1 : n ∣ (2 * p.1.1 + p.2.1) <;>
        by_cases h2 : n ∣ (p.1.1 + 2 * p.2.1) <;> simp [hp, h1, h2]
    have hBad1_eq : Bad1.card = (Finset.univ.filter (fun i : Fin n => ¬ n ∣ (3 * i.1))).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpP).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h3 => ?_⟩
        rcases hdvd with ⟨q₁, hq₁⟩; rcases h3 with ⟨q₂, hq₂⟩
        have h1lt := p.1.2; have h2lt := p.2.2
        have hq : q₁ = q₂ := by nlinarith
        rw [hq] at hq₁
        exact hne (Fin.ext (by omega))
      · intro p₁ hp₁ p₂ hp₂ heq
        rcases (Finset.mem_filter.mp hp₁).2 with ⟨q₁, hq₁⟩
        rcases (Finset.mem_filter.mp hp₂).2 with ⟨q₂, hq₂⟩
        rw [heq] at hq₁
        have h1lt := p₁.2.2; have h2lt := p₂.2.2
        have hq : q₁ = q₂ := by nlinarith
        rw [hq] at hq₁
        exact Prod.ext heq (Fin.ext (by omega))
      · intro i hi
        have hn3 : ¬ n ∣ (3 * i.1) := (Finset.mem_filter.mp hi).2
        let j : Fin n := ⟨(2 * n - (2 * i.1) % n) % n, Nat.mod_lt _ (by omega)⟩
        have hlt : (2 * i.1) % n < n := Nat.mod_lt _ (by omega)
        have hdvd : n ∣ (2 * i.1 + j.1) := by
          dsimp only [j]
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod_mod]
          have hdiv := Nat.div_add_mod (2 * i.1) n
          exact Nat.mod_eq_zero_of_dvd ⟨(2 * i.1) / n + 2, by rw [Nat.mul_add]; omega⟩
        have hne : i ≠ j := fun h => hn3 (by rw [← h] at hdvd; convert hdvd using 1; omega)
        exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, hdvd⟩, rfl⟩
    have hBad2_eq : Bad2.card = Bad1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hpP).2.symm⟩, by convert hdvd using 1; dsimp only; omega⟩
      · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hpP).2.symm⟩, by convert hdvd using 1; dsimp only; omega⟩, rfl⟩
    have hc1 := Finset.card_union_of_disjoint hdisjG
    rw [hunionG, Finset.card_union_of_disjoint hdisj12, hPairs_card, ← hOrd_Good, hBad2_eq, hBad1_eq] at hc1
    omega
  -- Step 3: Count {i : Fin n | n ∣ 3 * i} = if 3 ∣ n then 3 else 1
  have hdiv3_cnt : (Finset.univ.filter (fun i : Fin n => n ∣ (3 * i.1))).card =
      if 3 ∣ n then 3 else 1 := by
    split_ifs with h3
    · obtain ⟨m, rfl⟩ := h3
      have hm : 1 ≤ m := by omega
      let S3 : Finset (Fin (3 * m)) := {⟨0, by omega⟩, ⟨m, by omega⟩, ⟨2 * m, by omega⟩}
      have hEq : Finset.univ.filter (fun i : Fin (3 * m) => (3 * m) ∣ (3 * i.1)) = S3 := by
        ext i
        simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨q, hq⟩
          have hi := i.2
          have hq_lt : q < 3 := by nlinarith
          have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
          rcases hq_cases with rfl | rfl | rfl <;> omega
        · rintro (h0 | h1 | h2)
          · exact ⟨0, by omega⟩
          · exact ⟨1, by omega⟩
          · exact ⟨2, by omega⟩
      rw [hEq]
      dsimp only [S3]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
          Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    · have hEq : Finset.univ.filter (fun i : Fin n => n ∣ (3 * i.1)) = {⟨0, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        constructor
        · rintro ⟨q, hq⟩
          have hi := i.2
          have hq_lt : q < 3 := by nlinarith
          have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
          rcases hq_cases with rfl | rfl | rfl
          · omega
          · exfalso; exact h3 ⟨i.1, by omega⟩
          · exfalso
            have h2 : 3 ∣ 2 * n := ⟨i.1, by omega⟩
            have hcop : Nat.Coprime 3 2 := by decide
            exact h3 (hcop.dvd_of_dvd_mul_left h2)
        · intro h0; exact ⟨0, by omega⟩
      rw [hEq, Finset.card_singleton]
  have hcomp : (Finset.univ.filter (fun i : Fin n => ¬ n ∣ (3 * i.1))).card +
      (Finset.univ.filter (fun i : Fin n => n ∣ (3 * i.1))).card = n := by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => ¬ n ∣ (3 * i.1)))
        (Finset.univ.filter (fun i : Fin n => n ∣ (3 * i.1))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
    rw [← Finset.card_union_of_disjoint hdisj, Finset.union_comm, Finset.filter_union_filter_not_eq,
      Finset.card_univ, Fintype.card_fin]
  -- Step 4: Finish in 5 lines from 6 * Tri.card = n * (n - 3) + (if 3 ∣ n then 6 else 2)!
  change Tri.card = n * (n - 3) / 6 + 1
  have hmul : n * (n - 1) = n * (n - 3) + 2 * n := by
    have h1 : n - 1 = (n - 3) + 2 := by omega
    rw [h1, Nat.mul_add]; ring
  have h6eq : 6 * Tri.card = n * (n - 3) + (if 3 ∣ n then 6 else 2) := by
    split_ifs at hdiv3_cnt ⊢ <;> omega
  split_ifs at h6eq <;> omega

private lemma orchard_construction (n : ℕ) (hn : 3 ≤ n) :
    ∃ P : Finset Plane, P.card = n ∧ threePointLines P = n * (n - 3) / 6 + 1 := by
  classical
  have hn1 : 1 ≤ n := by omega
  let θ : Fin n → ℝ := fun k => (k.1 : ℝ) * Real.pi / (n : ℝ)
  let c : ℝ := 1 + ∑ k : Fin n, |Real.sin (θ k) ^ 3 / Real.cos (θ k)|
  have hc_pos : 0 < c := by
    have hnn : 0 ≤ ∑ k : Fin n, |Real.sin (θ k) ^ 3 / Real.cos (θ k)| :=
      Finset.sum_nonneg fun k _ => abs_nonneg _
    dsimp [c]; linarith
  have hden : ∀ k : Fin n, den c (θ k) ≠ 0 := by
    intro k
    dsimp [den]
    by_cases hcos : Real.cos (θ k) = 0
    · rw [hcos, mul_zero, zero_add]
      have hsq : Real.sin (θ k) ^ 2 = 1 := by
        have h := Real.sin_sq_add_cos_sq (θ k); rw [hcos] at h; linarith
      exact pow_ne_zero 3 (fun hs => by rw [hs] at hsq; norm_num at hsq)
    · have hle : |Real.sin (θ k) ^ 3 / Real.cos (θ k)| ≤
          ∑ j : Fin n, |Real.sin (θ j) ^ 3 / Real.cos (θ j)| :=
        Finset.single_le_sum (f := fun j : Fin n => |Real.sin (θ j) ^ 3 / Real.cos (θ j)|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ k)
      have hlt : |Real.sin (θ k) ^ 3 / Real.cos (θ k)| < c := by dsimp [c]; linarith
      rw [abs_div] at hlt
      have hcos_pos : 0 < |Real.cos (θ k)| := abs_pos.mpr hcos
      have hlt2 : |Real.sin (θ k) ^ 3| < c * |Real.cos (θ k)| := (div_lt_iff₀ hcos_pos).mp hlt
      have hlt3 : |Real.sin (θ k) ^ 3| < |c * Real.cos (θ k)| := by
        rwa [abs_mul, abs_of_pos hc_pos]
      intro hzero
      have hEq : c * Real.cos (θ k) = -(Real.sin (θ k) ^ 3) := by linarith
      rw [hEq, abs_neg] at hlt3
      exact lt_irrefl _ hlt3
  let f : Fin n → Plane := fun k => cubicPt c (θ k)
  have hf_inj : Function.Injective f := cubicPt_injective hn1 c hc_pos hden
  let P : Finset Plane := Finset.univ.image f
  have hP_card : P.card = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcol_iff : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      (Collinear ℝ ({f i, f j, f k} : Set Plane) ↔ n ∣ (i.1 + j.1 + k.1)) := by
    intro i j k hij hik hjk
    have hpq : f i ≠ f j := fun h => hij (hf_inj h)
    rw [collinear_triple_iff hpq, ← sin_sum_eq_zero_iff hn1 i j k]
    have hdet := cubic_plane_det c (θ i) (θ j) (θ k) (hden i) (hden j) (hden k)
    have hprod_ne : den c (θ i) * den c (θ j) * den c (θ k) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hden i) (hden j)) (hden k)
    have h1 : Real.sin (θ j - θ i) ≠ 0 := sin_diff_ne_zero hn1 hij
    have h2 : Real.sin (θ k - θ j) ≠ 0 := sin_diff_ne_zero hn1 hjk
    have h3 : Real.sin (θ k - θ i) ≠ 0 := sin_diff_ne_zero hn1 hik
    have hcoeff_ne : c * (Real.sin (θ j - θ i) * Real.sin (θ k - θ j) * Real.sin (θ k - θ i)) ≠ 0 :=
      mul_ne_zero (ne_of_gt hc_pos) (mul_ne_zero (mul_ne_zero h1 h2) h3)
    have hdet' : ((f j 0 - f i 0) * (f k 1 - f i 1) - (f j 1 - f i 1) * (f k 0 - f i 0)) *
        (den c (θ i) * den c (θ j) * den c (θ k)) =
        (c * (Real.sin (θ j - θ i) * Real.sin (θ k - θ j) * Real.sin (θ k - θ i))) *
          Real.sin (θ i + θ j + θ k) := by
      dsimp only [f]; linarith
    constructor
    · intro h0
      rw [h0, zero_mul] at hdet'
      exact (mul_eq_zero.mp hdet'.symm).resolve_left hcoeff_ne
    · intro hs
      rw [hs, mul_zero] at hdet'
      exact (mul_eq_zero.mp hdet').resolve_right hprod_ne
  -- No 4 points of P are collinear
  have hno4 : ∀ (i j k l : Fin n), i ≠ j → i ≠ k → j ≠ k →
      Collinear ℝ ({f l, f i, f j, f k} : Set Plane) → l = i ∨ l = j ∨ l = k := by
    intro i j k l hij hik hjk hcol4
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hli, hlj, hlk⟩
    have hcol_ijk : Collinear ℝ ({f i, f j, f k} : Set Plane) :=
      hcol4.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
    have hcol_ijl : Collinear ℝ ({f i, f j, f l} : Set Plane) :=
      hcol4.subset (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto)
    obtain ⟨q₁, hq₁⟩ := (hcol_iff i j k hij hik hjk).mp hcol_ijk
    obtain ⟨q₂, hq₂⟩ := (hcol_iff i j l hij hli.symm hlj.symm).mp hcol_ijl
    have hk := k.2; have hl := l.2
    have hq : q₁ = q₂ := by nlinarith
    rw [hq] at hq₁
    exact hlk (Fin.ext (by omega))
  -- Identify the set of exact 3-point lines of P with the image of mod-n triples
  let Tri : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard 3).filter (fun T => n ∣ T.sum Fin.val)
  let Lines : Finset (Finset Plane) := Tri.image (fun T => T.image f)
  have hLines_eq :
      {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} = (Lines : Set (Finset Plane)) := by
    ext T
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Lines, Tri, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hTP, hT3, hTcol, _⟩
      obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT3
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hTP (by simp : p ∈ ({p, q, r} : Finset Plane)))
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hTP (by simp : q ∈ ({f i, q, r} : Finset Plane)))
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hTP (by simp : r ∈ ({f i, f j, r} : Finset Plane)))
      have hij : i ≠ j := fun h => hpq (congrArg f h)
      have hik : i ≠ k := fun h => hpr (congrArg f h)
      have hjk : j ≠ k := fun h => hqr (congrArg f h)
      refine ⟨{i, j, k}, ⟨?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
      · rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
        have hcol' : Collinear ℝ ({f i, f j, f k} : Set Plane) := by
          simpa [Finset.coe_insert, Finset.coe_singleton] using hTcol
        have hd := (hcol_iff i j k hij hik hjk).mp hcol'
        convert hd using 1; omega
      · ext x; simp
    · rintro ⟨S, ⟨hS3, hSdvd⟩, rfl⟩
      obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hS3
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hSdvd
      have hdvd : n ∣ (i.1 + j.1 + k.1) := by convert hSdvd using 1; omega
      have hcol : Collinear ℝ ({f i, f j, f k} : Set Plane) := (hcol_iff i j k hij hik hjk).mpr hdvd
      have himg : ({i, j, k} : Finset (Fin n)).image f = {f i, f j, f k} := by ext x; simp
      rw [himg]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem f (Finset.mem_univ _)
      · rw [Finset.card_insert_of_notMem (by simp [hf_inj.ne hij, hf_inj.ne hik]),
            Finset.card_pair (hf_inj.ne hjk)]
      · simpa [Finset.coe_insert, Finset.coe_singleton] using hcol
      · intro p hpP hcolp
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hpP
        have hcol4 : Collinear ℝ ({f l, f i, f j, f k} : Set Plane) := by
          simpa [Finset.coe_insert, Finset.coe_singleton] using hcolp
        rcases hno4 i j k l hij hik hjk hcol4 with rfl | rfl | rfl <;> simp
  refine ⟨P, hP_card, ?_⟩
  dsimp only [threePointLines]
  rw [hLines_eq, Set.ncard_coe_finset]
  have himg_inj : Function.Injective (fun T : Finset (Fin n) => T.image f) := by
    intro S₁ S₂ hEq
    ext k
    have := congrArg (fun S => f k ∈ S) hEq
    simp only [Finset.mem_image, hf_inj.eq_iff, exists_eq_right] at this
    exact iff_of_eq this
  rw [Finset.card_image_of_injective _ himg_inj]
  exact count_mod_triples n hn

end OrchardCubic

theorem OMA.solution : OMA.R_wp_orchard_planting_problem_R1.H1 :=
  OrchardCubic.orchard_construction
