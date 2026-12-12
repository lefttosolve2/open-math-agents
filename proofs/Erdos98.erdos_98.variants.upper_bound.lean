import FormalConjectures.ErdosProblems.«98»

/-!
# Erdős Problem 98 (upper bound)

Erdős–Füredi–Pach (1993): project a dense norm shell in `{0, ..., M-1}^d` into ℝ² preserving
non-collinearity, then apply a shear avoiding the finitely many parameters that make any
non-collinear quadruple cocircular. Differences come from `{-M, ..., M}^d`, giving `≤ (2M)^d` distances.
-/

open Finset Filter Real EuclideanGeometry
open scoped Affine

namespace DistanceShell

private theorem separating_form {d : ℕ} (S : Finset (Fin d → ℝ)) (hs : ∀ v ∈ S, v ≠ 0) :
    ∃ g : (Fin d → ℝ) →ₗ[ℝ] ℝ, ∀ v ∈ S, g v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert w S _ ih =>
    obtain ⟨g, hg⟩ := ih fun v h => hs v (mem_insert_of_mem h)
    obtain ⟨i, hi⟩ : ∃ i : Fin d, w i ≠ 0 := by
      by_contra! h; exact hs w (mem_insert_self _ _) (funext h)
    let h : (Fin d → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    obtain ⟨t, ht⟩ := ((insert w S).image fun v => -g v / h v).finite_toSet.exists_notMem
    refine ⟨g + t • h, fun v hv hz => ?_⟩
    change g v + t * h v = 0 at hz
    by_cases h0 : h v = 0
    · rcases mem_insert.mp hv with rfl | hv'
      · exact hi h0
      · exact hg v hv' (by simpa [h0] using hz)
    · exact ht (mem_coe.mpr (mem_image.mpr ⟨v, hv, ((eq_div_iff h0).mpr (by linarith)).symm⟩))

private noncomputable def lift (d k : ℕ) (a : Fin d → Fin k) : Fin d → ℝ := fun i => (a i).val

private theorem lift_inj (d k : ℕ) : Function.Injective (lift d k) := fun a b h =>
  funext fun i => Fin.ext (by have hi : ((a i).val : ℝ) = (b i).val := congrFun h i; exact_mod_cast hi)

private theorem line_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {p q r : V} :
    r ∈ line[ℝ, p, q] ↔ ∃ a : ℝ, a • (q - p) + p = r := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

private theorem exists_projection (d k : ℕ) :
    ∃ F : (Fin d → ℝ) →ₗ[ℝ] ℝ², Function.Injective (F ∘ lift d k) ∧
      ∀ a b c, a ≠ b → F (lift d k c) ∈ line[ℝ, F (lift d k a), F (lift d k b)] →
        lift d k c ∈ line[ℝ, lift d k a, lift d k b] := by
  classical
  let A := Fin d → Fin k
  let L := lift d k
  obtain ⟨f, hf⟩ := separating_form ((univ.image fun ab : A × A => L ab.2 - L ab.1).filter (· ≠ 0))
    fun _ hv => (mem_filter.mp hv).2
  have hf' {a b : A} (hne : a ≠ b) : f (L b - L a) ≠ 0 := hf _ <| mem_filter.mpr
    ⟨mem_image.mpr ⟨(a, b), mem_univ _, rfl⟩, sub_ne_zero.mpr fun h => hne (lift_inj d k h).symm⟩
  let wedge (abc : A × A × A) :=
    f (L abc.2.1 - L abc.1) • (L abc.2.2 - L abc.1) - f (L abc.2.2 - L abc.1) • (L abc.2.1 - L abc.1)
  obtain ⟨g, hg⟩ := separating_form ((univ.image wedge).filter (· ≠ 0)) fun _ hv => (mem_filter.mp hv).2
  let F : (Fin d → ℝ) →ₗ[ℝ] ℝ² :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap ∘ₗ LinearMap.pi ![f, g]
  refine ⟨F, fun a b he => by_contra fun hab => hf' hab ?_, fun a b c hab hc => ?_⟩
  · rw [map_sub, sub_eq_zero]; exact congrArg (fun p : ℝ² => p 0) he.symm
  · obtain ⟨r, hr⟩ := line_iff.mp hc
    have hV : F (L c - L a) = r • F (L b - L a) := by rw [map_sub, map_sub, ← hr, add_sub_cancel_right]
    have hF : f (L c - L a) = r * f (L b - L a) := congrArg (fun p : ℝ² => p 0) hV
    have hG : g (L c - L a) = r * g (L b - L a) := congrArg (fun p : ℝ² => p 1) hV
    have hw : wedge (a, b, c) = 0 := by_contra fun hne =>
      hg (wedge (a, b, c)) (mem_filter.mpr ⟨mem_image.mpr ⟨(a, b, c), mem_univ _, rfl⟩, hne⟩) <| by
        dsimp [wedge]; rw [map_sub, map_smul, map_smul, hF, hG]; simp only [smul_eq_mul]; ring
    have hz : f (L b - L a) • ((L c - L a) - r • (L b - L a)) = 0 := by
      rw [smul_sub, smul_smul, mul_comm (f (L b - L a)), ← hF]; exact hw
    have hv := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (hf' hab))
    exact line_iff.mpr ⟨r, by rw [← hv, sub_add_cancel]⟩

private noncomputable def sqSum {D : ℕ} (p : Fin D → ℝ) : ℝ := ∑ i, p i ^ 2

private theorem sphere_line_endpoints {D : ℕ} {p q r : Fin D → ℝ} (hpq : p ≠ q)
    (hq : sqSum q = sqSum p) (hr : sqSum r = sqSum p) (hline : r ∈ line[ℝ, p, q]) :
    r = p ∨ r = q := by
  obtain ⟨a, ha⟩ := line_iff.mp hline
  have hcombo : sqSum (a • (q - p) + p) =
      (1 - a) * sqSum p + a * sqSum q - a * (1 - a) * sqSum (q - p) := by
    simp only [sqSum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < sqSum (q - p) := by
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by by_contra! h; exact hpq (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi.symm))
      (single_le_sum (fun j _ => sq_nonneg ((q - p) j)) (mem_univ i))
  rw [ha, hq, hr] at hcombo
  have hab := (mul_eq_zero.mp (by nlinarith only [hcombo] : a * (1 - a) * sqSum (q - p) = 0)).resolve_right hpos.ne'
  rcases mul_eq_zero.mp hab with ha₀ | ha₁
  · exact Or.inl (by simpa [ha₀] using ha.symm)
  · exact Or.inr (by simpa [(sub_eq_zero.mp ha₁).symm] using ha.symm)

private noncomputable def shear (t : ℝ) : ℝ² →ₗ[ℝ] ℝ² where
  toFun p := WithLp.toLp 2 ![p 0 + t * p 1, p 1]
  map_add' p q := by
    ext i; fin_cases i
    · change p 0 + q 0 + t * (p 1 + q 1) = p 0 + t * p 1 + (q 0 + t * q 1); ring
    · rfl
  map_smul' r p := by
    ext i; fin_cases i
    · change r * p 0 + t * (r * p 1) = r * (p 0 + t * p 1); ring
    · rfl

private theorem shear_inj (t : ℝ) : Function.Injective (shear t) := fun p q h => by
  have h1 := congrArg (fun x : ℝ² => x 1) h; change p 1 = q 1 at h1
  have h0 : p 0 + t * p 1 = q 0 + t * q 1 := congrArg (fun x : ℝ² => x 0) h
  ext i; fin_cases i
  · simpa [h1] using h0
  · exact h1

private noncomputable def cross (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

private theorem cross_ne_of_not_mem {p q r : ℝ²} (hpq : p ≠ q) (hr : r ∉ line[ℝ, p, q]) :
    cross (q - p) (r - p) ≠ 0 := fun h => by
  have hprop : ∃ a : ℝ, a • (q - p) = r - p := by
    let u := q - p; let v := r - p
    have hu : u ≠ 0 := sub_ne_zero.mpr hpq.symm
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := fun he => hu (by ext i; fin_cases i <;> assumption)
      have hv0 : v 0 = 0 := (mul_eq_zero.mp (by unfold cross at h; rw [h0, zero_mul] at h; linarith only [h])).resolve_left h1
      refine ⟨v 1 / u 1, ?_⟩
      ext i; fin_cases i
      · change v 1 / u 1 * u 0 = v 0; simp [h0, hv0]
      · exact div_mul_cancel₀ _ h1
    · refine ⟨v 0 / u 0, ?_⟩
      ext i; fin_cases i
      · exact div_mul_cancel₀ _ h0
      · change v 0 / u 0 * u 1 = v 1; field_simp [h0]; unfold cross at h; linarith only [h]
  obtain ⟨a, ha⟩ := hprop
  exact hr (line_iff.mpr ⟨a, by rw [ha, sub_add_cancel]⟩)

private noncomputable def qPoly (u v w : ℝ²) (t : ℝ) : ℝ :=
  cross u v * ((w 0 + t * w 1) ^ 2 + w 1 ^ 2) -
    cross w v * ((u 0 + t * u 1) ^ 2 + u 1 ^ 2) -
    cross u w * ((v 0 + t * v 1) ^ 2 + v 1 ^ 2)

private theorem finite_quad_roots {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := by tauto
      exact Set.finite_empty.subset fun t (ht : a * t ^ 2 + b * t + c = 0) => hc (by simpa [ha, hb] using ht)
    · exact (Set.finite_singleton (-c / b)).subset fun t (ht : a * t ^ 2 + b * t + c = 0) =>
        eq_div_of_mul_eq hb (by linarith only [ht, show a * t ^ 2 = 0 by simp [ha]])
  · by_cases hne : ∃ t₀, a * t₀ ^ 2 + b * t₀ + c = 0
    · obtain ⟨t₀, ht₀⟩ := hne
      refine ((Set.finite_singleton (-t₀ - b / a)).insert t₀).subset fun t (ht : a * t ^ 2 + b * t + c = 0) => ?_
      rcases mul_eq_zero.mp (by linear_combination ht - ht₀ : (t - t₀) * (a * (t + t₀) + b) = 0) with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (by show t = -t₀ - b / a; field_simp [ha]; linear_combination h2)
    · push Not at hne; exact Set.finite_empty.subset fun t ht => (hne t ht).elim

private theorem qPoly_finite {u v w : ℝ²}
    (hD : cross u v ≠ 0) (hE : cross w v ≠ 0) (hF : cross u w ≠ 0) :
    {t : ℝ | qPoly u v w t = 0}.Finite := by
  let M (f : ℝ² → ℝ) := cross u v * f w ^ 2 - cross w v * f u ^ 2 - cross u w * f v ^ 2
  let A := M (fun p => p 1); let C₀ := M (fun p => p 0)
  let B := cross u v * (w 0 * w 1) - cross w v * (u 0 * u 1) - cross u w * (v 0 * v 1)
  have hpoly (t : ℝ) : qPoly u v w t = A * t ^ 2 + (2 * B) * t + (A + C₀) := by dsimp [qPoly, M, A, B, C₀]; ring
  simp_rw [hpoly]
  apply finite_quad_roots
  by_contra! h0
  obtain ⟨ha, hb2, hac⟩ := h0
  have hb : B = 0 := by linarith only [hb2]
  have hc : C₀ = 0 := by linarith only [ha, hac]
  have hz (g : ℝ²) : M (cross g) = 0 := by
    have : M (cross g) = (g 0) ^ 2 * A - 2 * g 0 * g 1 * B + (g 1) ^ 2 * C₀ := by
      dsimp [M, A, B, C₀, cross]; ring
    rw [this, ha, hb, hc]; ring
  have c0 (x : ℝ²) : cross x x = 0 := by unfold cross; ring
  have csw (x y : ℝ²) : cross y x = -cross x y := by unfold cross; ring
  have ca (a b x : ℝ²) : cross (a + b) x = cross a x + cross b x := by unfold cross; simp; ring
  have hf : cross u w = cross u v := by
    have hd := hz u; dsimp [M] at hd; rw [c0] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith only [hd] :
      (cross u v * cross u w) * (cross u w - cross u v) = 0)).resolve_left (mul_ne_zero hD hF))
  have he : cross w v = cross u v := by
    have hd := hz v; dsimp [M] at hd; rw [c0, csw w v, csw u v] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by nlinarith only [hd] :
      (cross u v * cross w v) * (cross w v - cross u v) = 0)).resolve_left (mul_ne_zero hD hE))
  have hs := hz (u + v); dsimp [M] at hs
  rw [ca, ca, ca, c0, c0, csw u v, csw w v, he, hf] at hs
  exact (pow_ne_zero 3 hD) (by nlinarith only [hs] : cross u v ^ 3 = 0)

private theorem circle_condition (t : ℝ) (p q r s c : ℝ²)
    (hq : dist (shear t q) c = dist (shear t p) c)
    (hr : dist (shear t r) c = dist (shear t p) c)
    (hs : dist (shear t s) c = dist (shear t p) c) :
    qPoly (q - p) (r - p) (s - p) t = 0 := by
  let u := q - p; let v := r - p; let w := s - p
  have halg : cross u v • w = cross w v • u + cross u w • v := by
    ext i; fin_cases i
    · change cross u v * w 0 = cross w v * u 0 + cross u w * v 0; unfold cross; ring
    · change cross u v * w 1 = cross w v * u 1 + cross u w * v 1; unfold cross; ring
  have hlin := congrArg (shear t) halg
  simp only [map_add, map_smul] at hlin
  have h0 : cross u v * shear t w 0 = cross w v * shear t u 0 + cross u w * shear t v 0 :=
    congrArg (fun x : ℝ² => x 0) hlin
  have h1 : cross u v * shear t w 1 = cross w v * shear t u 1 + cross u w * shear t v 1 :=
    congrArg (fun x : ℝ² => x 1) hlin
  have eqc (y : ℝ²) (hy : dist (shear t y) c = dist (shear t p) c) :
      (shear t (y - p) 0) ^ 2 + (shear t (y - p) 1) ^ 2 =
        2 * ((c 0 - shear t p 0) * shear t (y - p) 0 + (c 1 - shear t p 1) * shear t (y - p) 1) := by
    have hsq := congrArg (fun a : ℝ => a ^ 2) hy
    simp only [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two, Real.dist_eq, sq_abs] at hsq
    simp only [map_sub, PiLp.sub_apply]; nlinarith only [hsq]
  have heval : qPoly u v w t = cross u v * ((shear t w 0) ^ 2 + (shear t w 1) ^ 2) -
      cross w v * ((shear t u 0) ^ 2 + (shear t u 1) ^ 2) -
      cross u w * ((shear t v 0) ^ 2 + (shear t v 1) ^ 2) := by dsimp [qPoly, shear]
  rw [heval, show (shear t w 0) ^ 2 + (shear t w 1) ^ 2 = _ from eqc s hs,
    show (shear t u 0) ^ 2 + (shear t u 1) ^ 2 = _ from eqc q hq,
    show (shear t v 0) ^ 2 + (shear t v 1) ^ 2 = _ from eqc r hr]
  linear_combination 2 * (c 0 - shear t p 0) * h0 + 2 * (c 1 - shear t p 1) * h1

private theorem shear_general_position (S : Finset ℝ²)
    (hS : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → q ≠ r → p ≠ r → r ∉ line[ℝ, p, q]) :
    ∃ t : ℝ, InGeneralPosition (S.image (shear t) : Finset ℝ²) := by
  classical
  let Q := (S.product (S.product (S.product S))).filter fun z =>
    cross (z.2.1 - z.1) (z.2.2.1 - z.1) ≠ 0 ∧
      cross (z.2.2.2 - z.1) (z.2.2.1 - z.1) ≠ 0 ∧ cross (z.2.1 - z.1) (z.2.2.2 - z.1) ≠ 0
  obtain ⟨t, ht⟩ := (Q.finite_toSet.biUnion fun z hz => by
    obtain ⟨hD, hE, hF⟩ := (mem_filter.mp (mem_coe.mp hz)).2
    exact qPoly_finite hD hE hF).exists_notMem
  have hne {a b : ℝ²} (h : shear t a ≠ shear t b) : a ≠ b := fun e => h (congrArg _ e)
  refine ⟨t, fun p hp q hq r hr hpq hqr hpr hc => ?_, fun T hT hcard ⟨c, _, ha⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    apply hS x hx y hy z hz (hne hpq) (hne hqr) (hne hpr)
    obtain ⟨a, ha'⟩ := line_iff.mp (hc.mem_affineSpan_of_mem_of_ne
      (by simp : shear t x ∈ _) (by simp : shear t y ∈ _) (by simp : shear t z ∈ _) hpq)
    refine line_iff.mpr ⟨a, shear_inj t ?_⟩
    simpa only [map_add, map_smul, map_sub] using ha'
  · obtain ⟨p, q, r, s, hpq, hpr, hps, hqr, hqs, hrs, rfl⟩ := Set.ncard_eq_four.mp hcard
    have hTp := hT (by simp : p ∈ _); have hTq := hT (by simp : q ∈ _)
    have hTr := hT (by simp : r ∈ _); have hTs := hT (by simp : s ∈ _)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hTp; obtain ⟨y, hy, rfl⟩ := mem_image.mp hTq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hTr; obtain ⟨w, hw, rfl⟩ := mem_image.mp hTs
    have hD := cross_ne_of_not_mem (hne hpq) (hS x hx y hy z hz (hne hpq) (hne hqr) (hne hpr))
    have hE := cross_ne_of_not_mem (hne hps) (hS x hx w hw z hz (hne hps) (hne hrs).symm (hne hpr))
    have hF := cross_ne_of_not_mem (hne hpq) (hS x hx y hy w hw (hne hpq) (hne hqs) (hne hps))
    have hx' := ha _ (by simp : shear t x ∈ _)
    have hmem : (x, y, z, w) ∈ (Q : Set (ℝ² × ℝ² × ℝ² × ℝ²)) := by simp [Q, hx, hy, hz, hw, hD, hE, hF]
    have hcir := circle_condition t x y z w c ((ha _ (by simp)).trans hx'.symm)
      ((ha _ (by simp)).trans hx'.symm) ((ha _ (by simp)).trans hx'.symm)
    exact ht (Set.mem_biUnion hmem hcir)

private theorem distance_upper_of_shell (d M n : ℕ) (hn : (d * M ^ 2 + 1) * n ≤ M ^ d) :
    Erdos98.h n ≤ (2 * M) ^ d := by
  classical
  let normNat (x : Fin d → Fin M) : ℕ := ∑ j, (x j).val ^ 2
  have hbnd (u : Fin d → Fin M) : normNat u ∈ Finset.range (d * M ^ 2 + 1) := mem_range.mpr <|
    Nat.lt_succ_of_le <| (sum_le_sum fun j _ => Nat.pow_le_pow_left (u j).isLt.le 2).trans_eq (by simp)
  have hcard : (Finset.range (d * M ^ 2 + 1)).card * n ≤ (univ : Finset (Fin d → Fin M)).card := by
    simpa [card_range] using hn
  obtain ⟨R, -, hR⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s := (univ : Finset (Fin d → Fin M)))
    (fun u _ => hbnd u) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ hcard
  obtain ⟨A, hAS, hA⟩ := exists_subset_card_eq hR
  obtain ⟨F, hF, href⟩ := exists_projection d M
  let φ := F ∘ lift d M
  let P := A.image φ
  have hnorm (a : Fin d → Fin M) (ha : a ∈ A) : sqSum (lift d M a) = (R : ℝ) := by
    have := (mem_filter.mp (hAS ha)).2; unfold sqSum lift; exact_mod_cast this
  obtain ⟨t, ht⟩ := shear_general_position P fun p hp q hq r hr hpq hqr hpr hs => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp; obtain ⟨b, hb, rfl⟩ := mem_image.mp hq; obtain ⟨c, hc, rfl⟩ := mem_image.mp hr
    have hab : a ≠ b := fun h => hpq (congrArg φ h)
    rcases sphere_line_endpoints (fun h => hab (lift_inj d M h))
      ((hnorm b hb).trans (hnorm a ha).symm) ((hnorm c hc).trans (hnorm a ha).symm) (href a b c hab hs) with he | he
    · exact hpr (congrArg F he.symm)
    · exact hqr (congrArg F he.symm)
  have hPc : (P.image (shear t)).card = n := by
    rw [card_image_of_injective _ (shear_inj t), card_image_of_injective _ hF, hA]
  let enc (u v : Fin d → Fin M) : Fin d → Fin (2 * M) := fun i => ⟨(u i).val + M - (v i).val, by have := (u i).isLt; omega⟩
  let dec (w : Fin d → Fin (2 * M)) : Fin d → ℝ := fun i => (w i).val - (M : ℝ)
  have hde (u v : Fin d → Fin M) : dec (enc u v) = lift d M u - lift d M v := by
    funext i; change (((u i).val + M - (v i).val : ℕ) : ℝ) - M = (u i).val - (v i).val
    rw [Nat.cast_sub (by have := (v i).isLt; omega), Nat.cast_add]; ring
  have hd : distinctDistances (P.image (shear t)) ≤ (2 * M) ^ d := by
    refine (card_le_card (t := (univ : Finset (Fin d → Fin (2 * M))).image fun z => ‖(shear t) (F (dec z))‖) fun r hr => ?_).trans
      (card_image_le.trans (by simp))
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp hr; obtain ⟨hx, hy, _⟩ := mem_offDiag.mp hxy
    obtain ⟨px, hpx, rfl⟩ := mem_image.mp hx; obtain ⟨py, hpy, rfl⟩ := mem_image.mp hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hpx; obtain ⟨b, _, rfl⟩ := mem_image.mp hpy
    exact mem_image.mpr ⟨enc a b, mem_univ _, by simp only [hde, φ, map_sub, Function.comp_apply, dist_eq_norm]⟩
  exact (Nat.sInf_le ⟨P.image (shear t), hPc, ht, rfl⟩ : Erdos98.h n ≤ _).trans hd

theorem eventual_upper : ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (Erdos98.h n : ℝ) < (n : ℝ) * exp (c * √(log n)) := by
  refine ⟨13, by norm_num, ?_⟩
  filter_upwards [(tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop (8 : ℝ)),
    eventually_ge_atTop (2 : ℕ)] with n ht hn
  dsimp at ht
  let t := √(log (n : ℝ))
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < (n : ℝ) := by positivity
  have htsq : t ^ 2 = log (n : ℝ) := sq_sqrt (log_natCast_nonneg n)
  let d := ⌊t⌋₊; let M := ⌈exp (t + 10)⌉₊
  have hd : (d : ℝ) ≤ t := Nat.floor_le ht0.le
  have hdLo : t - 1 ≤ (d : ℝ) := by have := Nat.lt_floor_add_one t; change t < (d : ℝ) + 1 at this; linarith
  have hMlo : exp (t + 10) ≤ (M : ℝ) := Nat.le_ceil _
  have hM0 : 0 < (M : ℝ) := (exp_pos _).trans_le hMlo
  have hM1 : 1 ≤ (M : ℝ) := (one_le_exp (by linarith : (0 : ℝ) ≤ t + 10)).trans hMlo
  have hMLo : t + 10 ≤ log (M : ℝ) := log_exp (t + 10) ▸ (log_le_log_iff (exp_pos _) hM0).mpr hMlo
  have hcap : (d * M ^ 2 + 1) * n ≤ M ^ d := by
    have hCL : log ((d : ℝ) * M ^ 2 + 1) ≤ log (d + 1 : ℝ) + 2 * log (M : ℝ) := by
      have h := (log_le_log_iff (by positivity) (by positivity)).mpr
        (by nlinarith only [hM1, sq_nonneg ((M : ℝ) - 1)] : (d : ℝ) * M ^ 2 + 1 ≤ ((d : ℝ) + 1) * M ^ 2)
      rw [log_mul (by positivity) (by positivity), log_pow] at h; simpa only [Nat.cast_ofNat] using h
    have hDLog : log ((d : ℝ) + 1) ≤ t := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hML : (t - 3) * (t + 10) ≤ ((d : ℝ) - 2) * log (M : ℝ) :=
      mul_le_mul (by linarith only [hdLo]) hMLo (by linarith only [ht]) (by linarith only [hdLo, ht])
    exact_mod_cast ((log_le_log_iff (by positivity) (by positivity)).mp <| by
      rw [log_mul (by positivity) hn0.ne', log_pow, ← htsq]; nlinarith only [hCL, hML, hDLog, ht] :
      ((d : ℝ) * M ^ 2 + 1) * n ≤ M ^ d)
  have hMup : (M : ℝ) ≤ exp (t + 11) := by
    have := (Nat.ceil_lt_add_one (exp_pos (t + 10)).le).le
    have := one_le_exp (by linarith : (0 : ℝ) ≤ t + 10)
    have h3 := mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) (exp_pos (t + 10)).le
    rw [← exp_add, show 1 + (t + 10) = t + 11 by ring] at h3; linarith
  have hMLog : log (M : ℝ) ≤ t + 11 := log_exp (t + 11) ▸ (log_le_log_iff hM0 (exp_pos _)).mpr hMup
  have hLog2 := Real.log_two_lt_d9
  refine (show (Erdos98.h n : ℝ) ≤ (2 * (M : ℝ)) ^ d by exact_mod_cast distance_upper_of_shell d M n hcap).trans_lt ?_
  change (2 * (M : ℝ)) ^ d < (n : ℝ) * exp (13 * t)
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_mul (by norm_num) hM0.ne', log_mul hn0.ne' (exp_pos _).ne', log_exp, ← htsq]
  calc (d : ℝ) * (log 2 + log (M : ℝ)) ≤ (d : ℝ) * (t + 12) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)
    _ ≤ t * (t + 12) := mul_le_mul_of_nonneg_right hd (by linarith)
    _ < t ^ 2 + 13 * t := by nlinarith only [ht0]

end DistanceShell

theorem OMA.solution : type_of% @Erdos98.erdos_98.variants.upper_bound :=
  DistanceShell.eventual_upper
