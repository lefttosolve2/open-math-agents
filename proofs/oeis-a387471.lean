import OMAStatements.S_oeis_a387471
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Squarefree

section
open Polynomial OMA.S_oeis_a387471 Real

private def gMod : ℕ := 4562284561
private def gMon (u : ℤ) : ℤ := ((2 : ℕ) ^ (u % 120).toNat : ℕ)
private def gSin (u : ℤ) : ℤ := gMon u - gMon (-u)
private def gTest (a b c : ℕ) : Bool :=
  let x : ℤ := (a : ℤ) - 10; let y : ℤ := (b : ℤ) - 10; let z : ℤ := (c : ℤ) - 10
  (gSin (x + y - z) + gSin (y + z - x) + gSin (z + x - y)) % gMod == 0

private def gCand : List (ℕ × ℕ × ℕ) :=
  (List.range 20).flatMap fun a => (List.range 20).flatMap fun b =>
    ((List.range 20).filter fun c => 0 < a && 0 < b && 0 < c && a != 10 && b != 10 && c != 10 && gTest a b c).map fun c => (a, b, c)

private def gList : List (ℕ × ℕ × ℕ) :=
  [(2, 14, 16), (2, 16, 14), (4, 6, 18), (4, 18, 6), (6, 4, 18), (6, 18, 4),
   (14, 2, 16), (14, 16, 2), (16, 2, 14), (16, 14, 2), (18, 4, 6), (18, 6, 4)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem gCand_eq : gCand = gList := by decide +kernel

private theorem eval_c120 : (cyclotomic 120 ℤ).eval 2 = 4562284561 := by
  have e (d n : ℕ) (s : Finset ℕ) (h : d ∣ n ∧ n ≠ 0 ∧ n.divisors \ d.divisors = s) :
      (2 ^ d - 1) * ∏ x ∈ s, (cyclotomic x ℤ).eval 2 = 2 ^ n - 1 := by
    simpa [← h.2.2, eval_prod] using congrArg (eval 2) (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ h.1 h.2.1)
  have a := e 4 8 {8} (by decide); have b := e 12 24 {8, 24} (by decide)
  have c := e 20 40 {8, 40} (by decide); have d := e 60 120 {8, 24, 40, 120} (by decide)
  norm_num [Finset.prod_insert] at a b c d
  rw [show eval 2 (cyclotomic 8 ℤ) = 17 by linarith] at b c d
  rw [show eval 2 (cyclotomic 24 ℤ) = 241 by linarith, show eval 2 (cyclotomic 40 ℤ) = 61681 by linarith] at d
  linarith

private noncomputable def sPoly (u : ℤ) : ℤ[X] := X ^ (u % 120).toNat - X ^ ((-u) % 120).toNat

private theorem ev_pow (u : ℤ) : Complex.exp (2 * Real.pi * Complex.I / 120) ^ (u % 120).toNat = Complex.exp (((u : ℝ) * Real.pi / 60 : ℝ) * (Complex.I : ℂ)) := by
  rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]; refine ⟨-(u / 120), ?_⟩
  have hn : (((u % 120).toNat : ℕ) : ℂ) = ((u % 120 : ℤ) : ℂ) := by exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg u (by decide : (120 : ℤ) ≠ 0))
  have h : ((u % 120 : ℤ) : ℂ) + 120 * ((u / 120 : ℤ) : ℂ) = u := by exact_mod_cast Int.emod_add_mul_ediv u 120
  push_cast; rw [hn]; linear_combination (Real.pi : ℂ) * Complex.I / 60 * h

private theorem cl_grid (a b c : ℕ) (ha : 0 < a ∧ a < 20 ∧ a ≠ 10) (hb : 0 < b ∧ b < 20 ∧ b ≠ 10) (hc : 0 < c ∧ c < 20 ∧ c ≠ 10)
    (hs : let x : ℤ := (a : ℤ) - 10; let y : ℤ := (b : ℤ) - 10; let z : ℤ := (c : ℤ) - 10
      sin (((x + y - z : ℤ) : ℝ) * Real.pi / 60) + sin (((y + z - x : ℤ) : ℝ) * Real.pi / 60) + sin (((z + x - y : ℤ) : ℝ) * Real.pi / 60) = 0) :
    (a, b, c) ∈ gList := by
  let x : ℤ := (a : ℤ) - 10; let y : ℤ := (b : ℤ) - 10; let z : ℤ := (c : ℤ) - 10
  have hz : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 120)) 120 := by simpa using Complex.isPrimitiveRoot_exp 120 (by decide)
  have evs (u : ℤ) : aeval (Complex.exp (2 * Real.pi * Complex.I / 120)) (sPoly u) = 2 * ((sin ((u : ℝ) * Real.pi / 60) : ℝ) : ℂ) * Complex.I := by
    simp only [sPoly, map_sub, map_pow, aeval_X, ev_pow, Complex.exp_ofReal_mul_I]
    simp only [Int.cast_neg, neg_mul, neg_div, cos_neg, sin_neg, Complex.ofReal_neg]; ring
  have h0 : aeval (Complex.exp (2 * Real.pi * Complex.I / 120)) (sPoly (x + y - z) + sPoly (y + z - x) + sPoly (z + x - y)) = 0 := by
    simp only [map_add, evs]
    have h' := congrArg ((↑) : ℝ → ℂ) hs; simp only [Complex.ofReal_add, Complex.ofReal_zero] at h'
    linear_combination 2 * Complex.I * h'
  obtain ⟨Q, hQ⟩ : cyclotomic 120 ℤ ∣ sPoly (x + y - z) + sPoly (y + z - x) + sPoly (z + x - y) := by
    rw [cyclotomic_eq_minpoly hz (by decide)]; exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide)) h0
  have div : (4562284561 : ℤ) ∣ (sPoly (x + y - z) + sPoly (y + z - x) + sPoly (z + x - y)).eval 2 := ⟨Q.eval 2, by rw [hQ, eval_mul, eval_c120]⟩
  have ht : gTest a b c := beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd (by
    simpa only [sPoly, eval_add, eval_sub, eval_pow, eval_X, gSin, gMon, gMod, Nat.cast_ofNat, Nat.cast_pow] using div))
  rw [← gCand_eq]; simp [gCand, ha, hb, hc, ht]

private theorem c_ceva (x y z : ℝ) :
    sin (Real.pi / 6 + x) * sin (Real.pi / 6 + y) * sin (Real.pi / 6 + z) = sin (Real.pi / 6 - x) * sin (Real.pi / 6 - y) * sin (Real.pi / 6 - z) ↔
    sin (x + y - z) + sin (y + z - x) + sin (z + x - y) = 0 := by
  rw [← sub_eq_zero]
  have f : sin (Real.pi / 6 + x) * sin (Real.pi / 6 + y) * sin (Real.pi / 6 + z) - sin (Real.pi / 6 - x) * sin (Real.pi / 6 - y) * sin (Real.pi / 6 - z) =
      (cos (Real.pi / 6) / 2) * (sin (x + y - z) + sin (y + z - x) + sin (z + x - y)) := by
    simp only [sin_add, sin_sub, cos_add, sin_pi_div_six]
    linear_combination 2 * cos (Real.pi / 6) * sin x * sin y * sin z * sq_cos_pi_div_six
  rw [f, mul_eq_zero]; simp

private noncomputable def ray (m i : ℕ) : ℝ := ((i : ℝ) + 1) * Real.pi / (3 * ((m : ℝ) + 1))

private theorem ray_bd {m : ℕ} (i : Fin m) : 0 < ray m i ∧ ray m i < Real.pi / 3 := by
  unfold ray
  have hi : (i.val : ℝ) < m := by exact_mod_cast i.isLt
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos (sub_pos.mpr hi) pi_pos])⟩

private theorem rat_inj {m : ℕ} (i j : Fin m) (h : ratio m i = ratio m j) : i = j := by
  have hi := ray_bd i; have hj := ray_bd j; let a := ray m i; let b := ray m j
  change 0 < a ∧ a < Real.pi / 3 at hi; change 0 < b ∧ b < Real.pi / 3 at hj
  have hp (t : ℝ) (ht : 0 < t ∧ t < Real.pi / 3) : 0 < sin (Real.pi / 3 - t) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
  change sin a / sin (Real.pi / 3 - a) = sin b / sin (Real.pi / 3 - b) at h
  have he := (div_eq_div_iff (hp a hi).ne' (hp b hj).ne').mp h
  have hs : sin (Real.pi / 3) * sin (a - b) = 0 := by simp only [sin_sub] at he ⊢; linear_combination he
  have hz := (mul_eq_zero.mp hs).resolve_left (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos] : 0 < Real.pi / 3) (by linarith [pi_pos])).ne'
  have ht : a = b := sub_eq_zero.mp (strictMonoOn_sin.injOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ (by simpa using hz))
  change ((i.val : ℝ) + 1) * Real.pi / _ = ((j.val : ℝ) + 1) * Real.pi / _ at ht
  have hv : (i.val : ℝ) = j.val := by linarith [(mul_left_inj' pi_ne_zero).mp ((div_left_inj' (by positivity : (3 * ((m : ℝ) + 1)) ≠ 0)).mp ht)]
  exact Fin.ext (by exact_mod_cast hv)

private theorem ref_rat {m : ℕ} (i : Fin m) : ratio m i.rev = (ratio m i)⁻¹ := by
  have hr : ray m i.rev = Real.pi / 3 - ray m i := by
    unfold ray
    have hs : (i.rev.val : ℝ) + i.val + 1 = m := by exact_mod_cast (show i.rev.val + i.val + 1 = m by rw [Fin.val_rev]; omega)
    rw [eq_sub_iff_add_eq, ← add_div]
    exact (div_eq_iff (by positivity : (3 * ((m : ℝ) + 1)) ≠ 0)).mpr (by linear_combination Real.pi * hs)
  change sin (ray m i.rev) / sin (Real.pi / 3 - ray m i.rev) = _
  rw [hr, sub_sub_cancel]; exact (inv_div _ _).symm

private theorem rat_pos {m : ℕ} (i : Fin m) : 0 < ratio m i := by
  have h := ray_bd i; change 0 < sin (ray m i) / sin (Real.pi / 3 - ray m i)
  apply div_pos <;> apply sin_pos_of_pos_of_lt_pi <;> linarith [h.1, h.2, pi_pos]

private theorem pair_iff {m : ℕ} (i j : Fin m) : ratio m i * ratio m j = 1 ↔ j = i.rev :=
  ⟨fun h => rat_inj _ _ (by rw [ref_rat]; exact eq_inv_of_mul_eq_one_right h),
   fun h => by rw [h, ref_rat, mul_inv_cancel₀ (rat_pos i).ne']⟩

private theorem med_cnt (n : ℕ) (hn : 1 ≤ n) :
    Set.ncard {t : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1) |
      ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1 ∧
      (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n)} = 6 * n - 5 := by
  let m := 2 * n - 1; let c : Fin m := ⟨n - 1, by dsimp [m]; omega⟩
  have hidx (i : Fin m) : i.val + 1 = n ↔ i = c := by change _ ↔ i = ⟨n - 1, _⟩; rw [Fin.ext_iff]; dsimp; omega
  have hrev : c.rev = c := Fin.ext (by simp only [Fin.val_rev]; dsimp [c, m]; omega)
  have hcen : ratio m c = 1 := by have := (pair_iff c c).mpr hrev.symm; nlinarith [rat_pos c]
  let S : Set (Fin m) := Set.univ \ {c}
  let f (i : Fin m) := (c, i, i.rev); let g (i : Fin m) := (i, c, i.rev); let h (i : Fin m) := (i, i.rev, c)
  have hnot (i : Fin m) : i ∈ S ↔ i ≠ c := by simp [S]
  have hr (i : Fin m) : i.rev = c ↔ i = c := ⟨fun hi => by simpa [hrev] using congrArg Fin.rev hi, fun hi => hi ▸ hrev⟩
  have heq : {t : Fin m × Fin m × Fin m | ratio m t.1 * ratio m t.2.1 * ratio m t.2.2 = 1 ∧
      (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n)} = (f '' Set.univ ∪ g '' S) ∪ h '' S := by
    ext ⟨i, j, k⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Set.mem_univ, true_and, hidx, hnot, f, g, h, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, hm⟩
      by_cases hi : i = c
      · subst i; exact Or.inl (Or.inl ⟨j, rfl, rfl, ((pair_iff j k).mp (by simpa [hcen] using ht)).symm⟩)
      by_cases hj : j = c
      · subst j; exact Or.inl (Or.inr ⟨i, hi, rfl, rfl, ((pair_iff i k).mp (by simpa [hcen] using ht)).symm⟩)
      have hk : k = c := by tauto
      subst k; exact Or.inr ⟨i, hi, rfl, ((pair_iff i j).mp (by simpa [hcen] using ht)).symm, rfl⟩
    · rintro ((⟨u, rfl, rfl, rfl⟩ | ⟨u, _, rfl, rfl, rfl⟩) | ⟨u, _, rfl, rfl, rfl⟩)
      all_goals constructor
      all_goals first | simpa only [hcen, one_mul, mul_one] using (pair_iff u u.rev).mpr rfl | tauto
  have dfg : Disjoint (f '' Set.univ) (g '' S) := Set.disjoint_left.2 fun _ ⟨_, _, e1⟩ ⟨j, hj, e2⟩ => (hnot j).1 hj (congrArg Prod.fst (e2.trans e1.symm))
  have dfh : Disjoint (f '' Set.univ) (h '' S) := Set.disjoint_left.2 fun _ ⟨_, _, e1⟩ ⟨j, hj, e2⟩ => (hnot j).1 hj (congrArg Prod.fst (e2.trans e1.symm))
  have dgh : Disjoint (g '' S) (h '' S) := Set.disjoint_left.2 fun _ ⟨_, _, e1⟩ ⟨j, hj, e2⟩ => (hnot j).1 hj ((hr j).1 (congrArg (fun t => t.2.1) (e2.trans e1.symm)))
  rw [heq, Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨dfh, dgh⟩), Set.ncard_union_eq dfg,
      Set.ncard_image_of_injective _ (fun _ _ e => congrArg (fun t => t.2.1) e),
      Set.ncard_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
      Set.ncard_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
  simp [S, m]; omega

private theorem sm_sin : sin (3 * Real.pi / 10) = sin (Real.pi / 6) + sin (Real.pi / 10) := by
  rw [show 3 * Real.pi / 10 = Real.pi / 2 - Real.pi / 5 by ring, sin_pi_div_two_sub,
    show Real.pi / 10 = Real.pi / 2 - 2 * (Real.pi / 5) by ring, sin_pi_div_two_sub, cos_two_mul, sin_pi_div_six]
  linarith [quadratic_root_cos_pi_div_five]

private noncomputable def gRat (a : ℕ) : ℝ := sin (a * Real.pi / 60) / sin (Real.pi / 3 - a * Real.pi / 60)

private theorem gRat_eq (a b c : ℕ) (ha : 0 < a ∧ a < 20) (hb : 0 < b ∧ b < 20) (hc : 0 < c ∧ c < 20) :
    gRat a * gRat b * gRat c = 1 ↔
      let x : ℤ := (a : ℤ) - 10; let y : ℤ := (b : ℤ) - 10; let z : ℤ := (c : ℤ) - 10
      sin (((x + y - z : ℤ) : ℝ) * Real.pi / 60) + sin (((y + z - x : ℤ) : ℝ) * Real.pi / 60) + sin (((z + x - y : ℤ) : ℝ) * Real.pi / 60) = 0 := by
  have hd (j : ℕ) (hj : 0 < j ∧ j < 20) : sin (Real.pi / 3 - j * Real.pi / 60) ≠ 0 := by
    have hjr : (j : ℝ) < 20 := by exact_mod_cast hj.2
    exact (sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos, mul_pos (sub_pos.mpr hjr) pi_pos])
      (by nlinarith [pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) pi_pos.le])).ne'
  simp only [gRat, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hd a ha) (hd b hb)) (hd c hc))]
  convert c_ceva (((a : ℝ) - 10) * Real.pi / 60) (((b : ℝ) - 10) * Real.pi / 60) (((c : ℝ) - 10) * Real.pi / 60) using 1 <;> push_cast <;> ring_nf

private theorem pat_iff (a b c : ℕ) (ha : 0 < a ∧ a < 20 ∧ a ≠ 10) (hb : 0 < b ∧ b < 20 ∧ b ≠ 10) (hc : 0 < c ∧ c < 20 ∧ c ≠ 10) :
    gRat a * gRat b * gRat c = 1 ↔ (a, b, c) ∈ gList := by
  have hit1 : gRat 2 * gRat 14 * gRat 16 = 1 := by
    apply (gRat_eq 2 14 16 (by decide) (by decide) (by decide)).mpr; norm_num
    have h := sm_sin; ring_nf at h ⊢
    simp only [show Real.pi * (-1 / 6) = -(Real.pi * (1 / 6)) by ring, show Real.pi * (-1 / 10) = -(Real.pi * (1 / 10)) by ring, sin_neg]; linarith
  have hit2 : gRat 4 * gRat 6 * gRat 18 = 1 := by
    apply (gRat_eq 4 6 18 (by decide) (by decide) (by decide)).mpr; norm_num
    have h := sm_sin; ring_nf at h ⊢
    simp only [show Real.pi * (-3 / 10) = -(Real.pi * (3 / 10)) by ring, sin_neg]; linarith
  refine ⟨fun hit => cl_grid a b c ha hb hc ((gRat_eq a b c ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩ ⟨hc.1, hc.2.1⟩).mp hit), fun h => ?_⟩
  simp only [gList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    first | linear_combination hit1 | linear_combination hit2

private def tbl (n : ℕ) : Finset (ℕ × ℕ × ℕ) := gList.toFinset.filter fun t => 10 ∣ n * t.1 ∧ 10 ∣ n * t.2.1 ∧ 10 ∣ n * t.2.2

private theorem tbl_cnt (n : ℕ) : (tbl n).card = if 5 ∣ n then 12 else 0 := by
  have h (k : ℕ) : 10 ∣ n * k ↔ 10 ∣ (n % 10) * k := by simp only [Nat.dvd_iff_mod_eq_zero, Nat.mod_mul_mod]
  have h5 : 5 ∣ n ↔ 5 ∣ n % 10 := by omega
  simp only [tbl, h, h5]; have hr := Nat.mod_lt n (by decide : 10 > 0); generalize n % 10 = r at hr; revert r; decide +kernel

private def ix {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) : Fin 20 := ⟨10 * (i.val + 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩

private theorem xfer {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n - 1)) (h : n ∣ 10 * (i.val + 1)) :
    ratio (2 * n - 1) i = gRat (ix hn i).val := by
  have hr : ((ix hn i).val : ℝ) * n = 10 * (i.val + 1 : ℝ) := by exact_mod_cast Nat.div_mul_cancel h
  have hm : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * n := by exact_mod_cast (show 2 * n - 1 + 1 = 2 * n by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have ang : ((i.val : ℝ) + 1) * Real.pi / (3 * (((2 * n - 1 : ℕ) : ℝ) + 1)) = (ix hn i).val * Real.pi / 60 := by
    rw [hm]; field_simp; linear_combination -6 * hr
  simp only [ratio, gRat, ang]

private theorem exc_cnt (n : ℕ) (hn : 1 ≤ n) :
    Set.ncard {t : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1) |
      ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1 ∧
      ¬ (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n) ∧
      (n ∣ 10 * (t.1.val + 1) ∧ n ∣ 10 * (t.2.1.val + 1) ∧ n ∣ 10 * (t.2.2.val + 1))} = if 5 ∣ n then 12 else 0 := by
  let f (t : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1)) : ℕ × ℕ × ℕ := ((ix hn t.1).val, (ix hn t.2.1).val, (ix hn t.2.2).val)
  have idx (i : Fin (2 * n - 1)) (h : n ∣ 10 * (i.val + 1)) : (ix hn i).val * n = 10 * (i.val + 1) := Nat.div_mul_cancel h
  have val (i : Fin (2 * n - 1)) (h : n ∣ 10 * (i.val + 1)) (hm : i.val + 1 ≠ n) : 0 < (ix hn i).val ∧ (ix hn i).val < 20 ∧ (ix hn i).val ≠ 10 := by
    have he := idx i h
    exact ⟨Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at he; omega, (ix hn i).isLt, fun e => by rw [e] at he; omega⟩
  have dv (i : Fin (2 * n - 1)) (h : n ∣ 10 * (i.val + 1)) : 10 ∣ n * (ix hn i).val := ⟨i.val + 1, by rw [Nat.mul_comm, idx i h]⟩
  have inj (i j : Fin (2 * n - 1)) (hi : n ∣ 10 * (i.val + 1)) (hj : n ∣ 10 * (j.val + 1)) (he : (ix hn i).val = (ix hn j).val) : i = j := by
    have := idx i hi; rw [he, idx j hj] at this; exact Fin.ext (by omega)
  have pre (k : ℕ) (hk : 0 < k ∧ k < 20 ∧ k ≠ 10) (hd : 10 ∣ n * k) :
      ∃ i : Fin (2 * n - 1), (ix hn i).val = k ∧ n ∣ 10 * (i.val + 1) ∧ i.val + 1 ≠ n := by
    obtain ⟨q, hq⟩ := hd
    have hpos := Nat.mul_pos hn hk.1; have hlt := Nat.mul_lt_mul_of_pos_left hk.2.1 hn
    let i : Fin (2 * n - 1) := ⟨q - 1, by rw [Nat.mul_comm n 20] at hlt; omega⟩
    have hi : i.val + 1 = q := by dsimp [i]; omega
    have hd' : n ∣ 10 * (i.val + 1) := ⟨k, by rw [hi, hq]⟩
    exact ⟨i, Nat.eq_of_mul_eq_mul_right hn (by rw [idx i hd', hi, ← hq, Nat.mul_comm]), hd',
      fun he => hk.2.2 (Nat.eq_of_mul_eq_mul_left hn (by rw [hq, ← hi, he, Nat.mul_comm]))⟩
  have rng : ∀ t ∈ gList, (0 < t.1 ∧ t.1 < 20 ∧ t.1 ≠ 10) ∧ (0 < t.2.1 ∧ t.2.1 < 20 ∧ t.2.1 ≠ 10) ∧ (0 < t.2.2 ∧ t.2.2 < 20 ∧ t.2.2 ≠ 10) := by decide
  rw [← tbl_cnt n, ← Set.ncard_coe_finset]; apply Set.BijOn.ncard_eq (f := f)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨i, j, k⟩ ⟨hit, hm, di, dj, dk⟩
    rw [xfer hn i di, xfer hn j dj, xfer hn k dk] at hit
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((pat_iff _ _ _ (val i di fun h => hm (Or.inl h))
      (val j dj fun h => hm (Or.inr (Or.inl h))) (val k dk fun h => hm (Or.inr (Or.inr h)))).mp hit), dv i di, dv j dj, dv k dk⟩
  · rintro ⟨i, j, k⟩ ⟨_, _, di, dj, dk⟩ ⟨u, v, w⟩ ⟨_, _, du, dv', dw⟩ e
    exact Prod.ext (inj i u di du (congrArg Prod.fst e)) (Prod.ext (inj j v dj dv' (congrArg (fun t => t.2.1) e)) (inj k w dk dw (congrArg (fun t => t.2.2) e)))
  · rintro ⟨a, b, c⟩ h; obtain ⟨hp, da, db, dc⟩ := Finset.mem_filter.mp h; have hp := List.mem_toFinset.mp hp
    obtain ⟨ha, hb, hc⟩ := rng _ hp; obtain ⟨i, hi, di, mi⟩ := pre a ha da
    obtain ⟨j, hj, dj, mj⟩ := pre b hb db; obtain ⟨k, hk, dk, mk⟩ := pre c hc dc
    refine ⟨(i, j, k), ⟨?_, by tauto, di, dj, dk⟩, Prod.ext hi (Prod.ext hj hk)⟩
    change ratio (2 * n - 1) i * ratio (2 * n - 1) j * ratio (2 * n - 1) k = 1
    rw [xfer hn i di, xfer hn j dj, xfer hn k dk, hi, hj, hk]; exact (pat_iff _ _ _ ha hb hc).mpr hp

private theorem conj_sum {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) {α : Type*} (s : Finset α)
    (e : α → ℕ) (k : ℕ) (hk : k.Coprime N) (h : ∑ i ∈ s, ζ ^ e i = 0) : ∑ i ∈ s, (ζ ^ k) ^ e i = 0 := by
  let P : ℤ[X] := ∑ i ∈ s, X ^ e i
  have hP (w : ℂ) : aeval w P = ∑ i ∈ s, w ^ e i := by simp only [P, map_sum, map_pow, aeval_X]
  have hd := minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hN) (by rw [hP]; exact h)
  rw [← cyclotomic_eq_minpoly hζ hN, cyclotomic_eq_minpoly (hζ.pow_of_coprime k hk) hN] at hd
  rw [← hP]; exact (minpoly.isIntegrallyClosed_dvd_iff ((hζ.pow_of_coprime k hk).isIntegral hN) P).mpr hd

private theorem freq_proj {α : Type*} (s : Finset α) (v r : α → ℂ) (p : ℕ) (a : ℂ) (ha : a ^ p = 1) (hp : 0 < p) (hr : ∀ i ∈ s, (r i) ^ p = 1) :
    ∑ j ∈ Finset.range p, (∑ i ∈ s, v i * (r i) ^ j) / a ^ j = (∑ i ∈ s with r i = a, v i) * p := by
  classical
  have ha' : a ≠ 0 := fun h => by simp [h, zero_pow hp.ne'] at ha
  simp_rw [div_eq_mul_inv, Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hq : (r i / a) ^ p = 1 := by rw [div_pow, hr i hi, ha, div_one]
  have ht (j : ℕ) : v i * (r i) ^ j * (a ^ j)⁻¹ = v i * (r i / a) ^ j := by rw [div_pow, div_eq_mul_inv, mul_assoc]
  have sp : ∑ j ∈ Finset.range p, (r i / a) ^ j = if r i / a = 1 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact (mul_eq_zero.mp (by rw [geom_sum_mul, hq, sub_self])).resolve_right (sub_ne_zero.mpr h)
  simp_rw [ht]; rw [← Finset.mul_sum, sp]; simp only [div_eq_one_iff_eq ha']; split_ifs <;> simp

private theorem p_split {α : Type*} (s : Finset α) (e : α → ℕ) (p d : ℕ) (hp : p.Prime) (hd : 0 < d) {ζ : ℂ}
    (hz : IsPrimitiveRoot ζ (p * d)) (h : ∑ i ∈ s, ζ ^ e i = 0) (hsm : p ∣ d ∨ s.card < p) (a : ℕ) :
    ∑ i ∈ s with e i % p = a % p, ζ ^ e i = 0 := by
  classical
  let ρ := ζ ^ d
  have hr : IsPrimitiveRoot ρ p := by simpa [ρ, hd.ne'] using hz.pow_of_dvd hd.ne' (dvd_mul_left d p)
  have mp (v : ℕ) : ρ ^ (v % p) = ρ ^ v := hr.eq_orderOf ▸ pow_mod_orderOf _ _
  have same (u v : ℕ) : ρ ^ u = ρ ^ v ↔ u % p = v % p := by
    rw [← mp u, ← mp v]; exact ⟨hr.pow_inj (Nat.mod_lt _ hp.pos) (Nat.mod_lt _ hp.pos), congrArg _⟩
  let F (j : ℕ) := ∑ i ∈ s, ζ ^ e i * (ρ ^ e i) ^ j
  have proj (t : ℕ) : ∑ j ∈ Finset.range p, F j / (ρ ^ t) ^ j = (∑ i ∈ s with e i % p = t % p, ζ ^ e i) * p := by
    have hpw (k : ℕ) : (ρ ^ k) ^ p = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hr.pow_eq_one, one_pow]
    simpa only [F, same] using freq_proj s (fun i => ζ ^ e i) (fun i => ρ ^ e i) p (ρ ^ t) (hpw t) hp.pos (fun _ _ => hpw _)
  have good (j : ℕ) (hj : ¬ p ∣ 1 + j * d) : F j = 0 := by
    have cop : (1 + j * d).Coprime (p * d) := Nat.coprime_mul_iff_right.mpr
      ⟨(hp.coprime_iff_not_dvd.mpr hj).symm, (Nat.coprime_add_mul_right_left 1 d j).mpr (Nat.coprime_one_left _)⟩
    convert conj_sum (Nat.mul_pos hp.pos hd) hz s e (1 + j * d) cop h using 1
    refine Finset.sum_congr rfl fun i _ => ?_; dsimp [ρ]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]; congr 1; ring
  have allz (j : ℕ) (hj : j ∈ Finset.range p) : F j = 0 := by
    by_cases hbad : p ∣ 1 + j * d
    · have hnd : ¬ p ∣ d := fun hpd => hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hpd j)).mpr hbad)
      have hc : (s.image fun i => e i % p).card < (Finset.range p).card :=
        (Finset.card_image_le.trans_lt (hsm.resolve_left hnd)).trans_eq (Finset.card_range p).symm
      obtain ⟨t, ht, htm⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
      have he : (s.filter fun i => e i % p = t % p) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
        obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi; exact htm (Finset.mem_image.mpr ⟨i, hi, he.trans (Nat.mod_eq_of_lt (Finset.mem_range.mp ht))⟩)
      have uniq (l : ℕ) (hl : l ∈ Finset.range p) (hne : l ≠ j) : F l = 0 := good l fun hbl => hne <| by
        have he' := Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hnd)
          (Nat.ModEq.add_left_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hbl).trans (Nat.modEq_zero_iff_dvd.mpr hbad).symm))
        simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hl), Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using he'
      have ht0 := proj t
      rw [he, Finset.sum_empty, zero_mul, Finset.sum_eq_single_of_mem j hj fun l hl hne => by rw [uniq l hl hne, zero_div]] at ht0
      exact (div_eq_zero_iff.mp ht0).resolve_right (pow_ne_zero _ (pow_ne_zero _ (hr.isUnit hp.ne_zero).ne_zero))
    · exact good j hbad
  have hfin := proj a; rw [Finset.sum_eq_zero fun j hj => by rw [allz j hj, zero_div]] at hfin
  exact (mul_eq_zero.mp hfin.symm).resolve_right (by exact_mod_cast hp.ne_zero)

private theorem mann6 {α : Type*} (s : Finset α) (hs : s.card ≤ 6) (N : ℕ) (hn : 0 < N) {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (e : α → ℕ) (h : ∑ i ∈ s, ζ ^ e i = 0)
    (irr : ∀ t : Finset α, t ⊆ s → t.Nonempty → (∑ i ∈ t, ζ ^ e i) = 0 → t = s)
    (i j : α) (hi : i ∈ s) (hj : j ∈ s) : (ζ ^ e i) ^ 30 = (ζ ^ e j) ^ 30 := by
  classical
  induction N using Nat.strong_induction_on generalizing ζ e with
  | h N ih =>
    by_cases d30 : N ∣ 30
    · have hz30 := (hz.pow_eq_one_iff_dvd 30).mpr d30
      calc (ζ ^ e i) ^ 30 = (ζ ^ 30) ^ e i := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = (ζ ^ 30) ^ e j := by rw [hz30, one_pow, one_pow]
        _ = (ζ ^ e j) ^ 30 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have bad : ∃ p d : ℕ, p.Prime ∧ N = p * d ∧ (p ∣ d ∨ 6 < p) := by
      by_contra! none
      have sf : Squarefree N := Nat.squarefree_iff_prime_squarefree.mpr fun p hp ⟨q, hq⟩ =>
        (none p (p * q) hp (by rw [hq, Nat.mul_assoc])).1 (dvd_mul_right p q)
      apply d30; rw [← Nat.prod_primeFactors_of_squarefree sf]
      refine (Nat.prod_primeFactors_dvd_iff (by decide : 30 ≠ 0)).mpr fun p hp => ?_
      obtain ⟨hp, ⟨d, hd⟩, _⟩ := Nat.mem_primeFactors.mp hp; have := (none p d hp hd).2
      exact Nat.mem_primeFactors.mpr ⟨hp, (show ∀ q : Fin 7, q.val.Prime → q.val ∣ 30 by decide) ⟨p, by omega⟩ hp, by decide⟩
    obtain ⟨p, d, hp, rfl, hbad⟩ := bad
    have hd : 0 < d := Nat.pos_of_mul_pos_left hn
    have hres : ∀ k ∈ s, e k % p = e i % p := Finset.filter_eq_self.mp <|
      irr _ (Finset.filter_subset _ _) ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
        (p_split s e p d hp hd hz h (hbad.imp_right fun hlt => hs.trans_lt hlt) (e i))
    let z := ζ ^ p
    have hz' : IsPrimitiveRoot z d := by simpa [z, hp.ne_zero] using hz.pow_of_dvd hp.ne_zero (dvd_mul_right p d)
    have fac (k : α) (hk : k ∈ s) : ζ ^ e k = ζ ^ (e i % p) * z ^ (e k / p) := by rw [← pow_mul, ← pow_add, ← hres k hk, Nat.mod_add_div]
    have hse (u : Finset α) (hu : u ⊆ s) : ∑ k ∈ u, ζ ^ e k = ζ ^ (e i % p) * ∑ k ∈ u, z ^ (e k / p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => fac k (hu hk)
    have hnew := (mul_eq_zero.mp ((hse s (by rfl)).symm.trans h)).resolve_left (pow_ne_zero _ (hz.isUnit hn.ne').ne_zero)
    have hrec := ih d (by nlinarith [Nat.mul_le_mul_right d hp.two_le]) hd hz' (fun k => e k / p) hnew
      (fun u hu hne h0 => irr u hu hne (by rw [hse u hu, h0, mul_zero]))
    rw [fac i hi, fac j hj, mul_pow, mul_pow, hrec]

private noncomputable def uA (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)
private abbrev Six := Bool × Fin 3
private noncomputable def sRt (a : Fin 3 → ℝ) (i : Six) : ℂ := if i.1 then -starRingEnd ℂ (uA (a i.2)) else uA (a i.2)

private theorem wide_p (a b : ℝ) (h : |a - b| < 2 * Real.pi / 3) : 1 < ‖uA a + uA b‖ := by
  have hlt := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos] : 2 * Real.pi / 3 ≤ Real.pi) h
  rw [show cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, cos_pi_sub, cos_pi_div_three], cos_abs, cos_sub] at hlt
  have hn := Complex.sq_norm (uA a + uA b)
  rw [Complex.normSq_apply] at hn
  simp only [Complex.add_re, Complex.add_im, uA, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hn
  change 1 < ‖Complex.exp ((a : ℂ) * Complex.I) + Complex.exp ((b : ℂ) * Complex.I)‖
  by_contra! hle; nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b, mul_self_le_mul_self (norm_nonneg _) hle]

private theorem irr6 (a : Fin 3 → ℝ) (hb : ∀ i, -(Real.pi / 2) < a i ∧ a i < Real.pi / 2)
    (hd : ∀ i j, |a i - a j| < 2 * Real.pi / 3) (ho : ∀ i j, a i + a j ≠ 0)
    (hs : ∑ i : Six, sRt a i = 0) (t : Finset Six) (ht : t.Nonempty) (hz : ∑ i ∈ t, sRt a i = 0) : t = Finset.univ := by
  classical
  let z := sRt a
  have n1 (i : Six) : ‖z i‖ = 1 := by rcases i with ⟨g, i⟩; cases g <;> simp [z, sRt, uA, Complex.norm_exp_ofReal_mul_I]
  have same (i j : Six) (hg : i.1 = j.1) : 1 < ‖z i + z j‖ := by
    rcases i with ⟨g, i⟩; rcases j with ⟨g', j⟩; change g = g' at hg; subst g'
    cases g; exact wide_p _ _ (hd i j); simpa [z, sRt, ← neg_add, ← map_add] using wide_p _ _ (hd i j)
  have diff (i j : Fin 3) : uA (a i) - starRingEnd ℂ (uA (a j)) ≠ 0 := fun h => by
    have e := congrArg Complex.im (sub_eq_zero.mp h)
    simp only [uA, Complex.conj_im, Complex.exp_ofReal_mul_I_im] at e
    have heq : a i = -a j := strictMonoOn_sin.injOn ⟨(hb i).1.le, (hb i).2.le⟩ ⟨by linarith [(hb j).2], by linarith [(hb j).1]⟩ (by simpa [sin_neg] using e)
    exact ho i j (by linarith)
  have pair (i j : Six) : z i + z j ≠ 0 := by
    rcases i with ⟨g, i⟩; rcases j with ⟨g', j⟩; cases g <;> cases g'
    · intro e; have hh := same (false, i) (false, j) rfl; rw [e, norm_zero] at hh; linarith
    · simpa [z, sRt, sub_eq_add_neg] using diff i j
    · simpa [z, sRt, sub_eq_add_neg, add_comm] using diff j i
    · intro e; have hh := same (true, i) (true, j) rfl; rw [e, norm_zero] at hh; linarith
  have three (i j k : Six) (e : z i + z j + z k = 0) : False := by
    have ns (u v w : Six) (hg : u.1 = v.1) (eq : z u + z v = -z w) : False := by
      have h := same u v hg; rw [eq, norm_neg, n1] at h; exact lt_irrefl _ h
    have eqs : i.1 = j.1 ∨ i.1 = k.1 ∨ j.1 = k.1 := by cases i.1 <;> cases j.1 <;> cases k.1 <;> simp
    rcases eqs with h | h | h
    · exact ns i j k h (by linear_combination e)
    · exact ns i k j h (by linear_combination e)
    · exact ns j k i h (by linear_combination e)
  have small (u : Finset Six) (hu : u.Nonempty) (hc : u.card ≤ 3) (eq : ∑ i ∈ u, z i = 0) : False := by
    have := hu.card_pos; interval_cases hcard : u.card
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard; simp only [Finset.sum_singleton] at eq; simpa [eq] using n1 i
    · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hcard; exact pair i j (by simpa [hij] using eq)
    · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hcard; exact three i j k (by simpa [hij, hik, hjk, add_assoc] using eq)
  by_contra hne
  by_cases ht3 : t.card ≤ 3
  · exact small t ht ht3 hz
  · have hsum := Finset.sum_add_sum_compl t z; change ∑ i : Six, z i = 0 at hs; change ∑ i ∈ t, z i = 0 at hz; rw [hz, hs, zero_add] at hsum
    exact small tᶜ (by simpa [Finset.nonempty_iff_ne_empty] using hne) (by rw [Finset.card_compl, show Fintype.card Six = 6 by decide]; omega) hsum

private theorem ord_ang (n : ℕ) (hn : 0 < n) (u : Fin 3 → ℤ) (a : Fin 3 → ℝ) (hang : ∀ i, a i = (u i : ℝ) * Real.pi / (6 * n))
    (hb : ∀ i, -(Real.pi / 2) < a i ∧ a i < Real.pi / 2) (hd : ∀ i j, |a i - a j| < 2 * Real.pi / 3)
    (ho : ∀ i j, a i + a j ≠ 0) (hs : ∑ i : Six, sRt a i = 0) (i : Fin 3) : (n : ℤ) ∣ 5 * u i := by
  classical
  have rear (t : ℝ) : -starRingEnd ℂ (uA t) = uA (Real.pi - t) := by
    apply Complex.ext <;> simp only [uA, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_pi_sub, sin_pi_sub, neg_neg]
  have iroot (v : ℤ) : uA ((v : ℝ) * Real.pi / (6 * n)) ^ (12 * n) = 1 := by
    rw [uA, ← Complex.exp_nat_mul]; convert Complex.exp_int_mul_two_pi_mul_I v using 2
    push_cast; have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp; ring
  have hN : 0 < 12 * n := by omega
  let ζ := Complex.exp (2 * Real.pi * Complex.I / (12 * n : ℕ))
  have hz : IsPrimitiveRoot ζ (12 * n) := Complex.isPrimitiveRoot_exp _ hN.ne'
  letI : NeZero (12 * n) := ⟨hN.ne'⟩
  have hpow (j : Six) : sRt a j ^ (12 * n) = 1 := by
    rcases j with ⟨g, j⟩; cases g
    · simpa [sRt, hang] using iroot (u j)
    · simp only [sRt, if_true, rear, hang]; convert iroot ((6 : ℤ) * n - u j) using 3; push_cast; field_simp <;> ring
  choose e _ he using fun j => hz.eq_pow_of_pow_eq_one (hpow j)
  have hm := mann6 (Finset.univ : Finset Six) (by decide) (12 * n) hN hz e (by simpa only [he] using hs)
    (fun t _ ht ht0 => irr6 a hb hd ho hs t ht (by simpa only [← he] using ht0))
    (false, i) (true, i) (Finset.mem_univ _) (Finset.mem_univ _)
  simp only [he, sRt, Bool.false_eq_true, ↓reduceIte, rear, hang] at hm
  simp only [uA, ← Complex.exp_nat_mul] at hm
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hm
  have he' := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im] at he'
  norm_num at he'; have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp at he'
  refine ⟨15 + k, ?_⟩
  have ans : ((5 * u i : ℤ) : ℝ) = (((n : ℤ) * (15 + k) : ℤ) : ℝ) := by push_cast; linear_combination he' / 12
  exact_mod_cast ans

private theorem g_res (n : ℕ) (hn : 1 ≤ n) (t : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1))
    (hit : ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1)
    (hmed : ¬ (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n)) :
    n ∣ 10 * (t.1.val + 1) ∧ n ∣ 10 * (t.2.1.val + 1) ∧ n ∣ 10 * (t.2.2.val + 1) := by
  obtain ⟨i, j, k⟩ := t
  let Xv (i : Fin (2 * n - 1)) : ℤ := (i.val : ℤ) + 1 - n
  let x (i : Fin (2 * n - 1)) : ℝ := (Xv i : ℝ) * Real.pi / (6 * n)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have bnd (i : Fin (2 * n - 1)) : -(Real.pi / 6) < x i ∧ x i < Real.pi / 6 := by
    have h1 : -(n : ℤ) < Xv i := by dsimp [Xv]; omega
    have h2 : Xv i < (n : ℤ) := by dsimp [Xv]; have := i.isLt; omega
    have h1' : -(n : ℝ) < (Xv i : ℝ) := by exact_mod_cast h1
    have h2' : (Xv i : ℝ) < n := by exact_mod_cast h2
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by nlinarith [mul_pos (sub_pos.mpr h1') Real.pi_pos]),
      (div_lt_iff₀ (by positivity)).mpr (by nlinarith [mul_pos (sub_pos.mpr h2') Real.pi_pos])⟩
  have nx (i : Fin (2 * n - 1)) (hi : i.val + 1 ≠ n) : x i ≠ 0 := by
    have hx : Xv i ≠ 0 := by dsimp [Xv]; omega
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hx) Real.pi_ne_zero) (by positivity)
  have frac (i : Fin (2 * n - 1)) : ratio (2 * n - 1) i = sin (Real.pi / 6 + x i) / sin (Real.pi / 6 - x i) := by
    have hm : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * n := by exact_mod_cast (show 2 * n - 1 + 1 = 2 * n by omega)
    unfold ratio; rw [hm]
    have ha : ((i.val : ℝ) + 1) * Real.pi / (3 * (2 * n)) = Real.pi / 6 + x i := by dsimp [x, Xv]; push_cast; field_simp; ring
    simp only [ha, show Real.pi / 3 - (Real.pi / 6 + x i) = Real.pi / 6 - x i by ring]
  have hd (i : Fin (2 * n - 1)) : sin (Real.pi / 6 - x i) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [(bnd i).2]) (by linarith [(bnd i).1, pi_pos])).ne'
  change ratio _ i * ratio _ j * ratio _ k = 1 at hit
  rw [frac, frac, frac, div_mul_div_comm, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero (hd i) (hd j)) (hd k))] at hit
  have hs := (c_ceva (x i) (x j) (x k)).mp hit
  let u : Fin 3 → ℤ := ![Xv i + Xv j - Xv k, Xv j + Xv k - Xv i, Xv k + Xv i - Xv j]
  let a : Fin 3 → ℝ := ![x i + x j - x k, x j + x k - x i, x k + x i - x j]
  have he (l) : a l = (u l : ℝ) * Real.pi / (6 * n) := by fin_cases l <;> simp [a, u, x] <;> ring
  have hb (l) : -(Real.pi / 2) < a l ∧ a l < Real.pi / 2 := by fin_cases l <;> simp [a] <;> constructor <;> linarith [(bnd i).1, (bnd i).2, (bnd j).1, (bnd j).2, (bnd k).1, (bnd k).2]
  have hdl (l m) : |a l - a m| < 2 * Real.pi / 3 := by rw [abs_lt]; fin_cases l <;> fin_cases m <;> constructor <;> simp [a] <;> linarith [(bnd i).1, (bnd i).2, (bnd j).1, (bnd j).2, (bnd k).1, (bnd k).2]
  have ho : ∀ l m, a l + a m ≠ 0 := by
    have opp (p q : ℝ) (bp : -(Real.pi / 2) < p ∧ p < Real.pi / 2) (bq : -(Real.pi / 2) < q ∧ q < Real.pi / 2) (h : sin p + sin q = 0) : p + q = 0 := by
      have hpq : p = -q := strictMonoOn_sin.injOn ⟨bp.1.le, bp.2.le⟩ ⟨by linarith [bq.2], by linarith [bq.1]⟩ (by rw [sin_neg]; linarith)
      linarith
    have nxi := nx i fun h => hmed (Or.inl h); have nxj := nx j fun h => hmed (Or.inr (Or.inl h)); have nxk := nx k fun h => hmed (Or.inr (Or.inr h))
    have h1 : x i + x j - x k ≠ 0 := fun h => nxk (by linarith [opp (x j + x k - x i) (x k + x i - x j) (hb 1) (hb 2) (by rw [h, sin_zero, zero_add] at hs; exact hs)])
    have h2 : x j + x k - x i ≠ 0 := fun h => nxi (by linarith [opp (x i + x j - x k) (x k + x i - x j) (hb 0) (hb 2) (by rw [h, sin_zero, add_zero] at hs; exact hs)])
    have h3 : x k + x i - x j ≠ 0 := fun h => nxj (by linarith [opp (x i + x j - x k) (x j + x k - x i) (hb 0) (hb 1) (by rw [h, sin_zero, add_zero] at hs; exact hs)])
    intro l m; fin_cases l <;> fin_cases m <;> simp [a] <;> intro eq <;> first
      | exact h1 (by linarith only [eq]) | exact h2 (by linarith only [eq]) | exact h3 (by linarith only [eq])
      | exact nxi (by linarith only [eq]) | exact nxj (by linarith only [eq]) | exact nxk (by linarith only [eq])
  have hsr : ∑ l : Six, sRt a l = 0 := by
    rw [Fintype.sum_prod_type]
    simp [Fintype.sum_bool, Fin.sum_univ_three, sRt, a]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.neg_re, Complex.conj_re, Complex.zero_re]; ring
    · simp only [Complex.add_im, Complex.neg_im, Complex.conj_im, Complex.zero_im, neg_neg, uA, Complex.exp_ofReal_mul_I_im]; linarith
  have h := ord_ang n hn u a he hb hdl ho hsr
  have hA : (n : ℤ) ∣ 5 * (Xv i + Xv j - Xv k) := h 0; have hB : (n : ℤ) ∣ 5 * (Xv j + Xv k - Xv i) := h 1; have hC : (n : ℤ) ∣ 5 * (Xv k + Xv i - Xv j) := h 2
  have bk (l : Fin (2 * n - 1)) (h : (n : ℤ) ∣ 10 * Xv l) : n ∣ 10 * (l.val + 1) := by
    have d := dvd_add h (dvd_mul_left (n : ℤ) 10)
    have he : 10 * Xv l + 10 * (n : ℤ) = 10 * ((l.val : ℤ) + 1) := by dsimp [Xv]; ring
    rw [he] at d; exact_mod_cast d
  exact ⟨bk i (by rw [show 10 * Xv i = 5 * (Xv i + Xv j - Xv k) + 5 * (Xv k + Xv i - Xv j) by ring]; exact dvd_add hA hC),
    bk j (by rw [show 10 * Xv j = 5 * (Xv i + Xv j - Xv k) + 5 * (Xv j + Xv k - Xv i) by ring]; exact dvd_add hA hB),
    bk k (by rw [show 10 * Xv k = 5 * (Xv j + Xv k - Xv i) + 5 * (Xv k + Xv i - Xv j) by ring]; exact dvd_add hB hC)⟩

end

theorem OMA.solution : type_of% @OMA.S_oeis_a387471.main := by
  open OMA.S_oeis_a387471 in
  intro n hn
  let A : Set (Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1)) :=
    {t | ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1 ∧ (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n)}
  let B : Set (Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1)) :=
    {t | ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1 ∧ ¬ (t.1.val + 1 = n ∨ t.2.1.val + 1 = n ∨ t.2.2.val + 1 = n) ∧
      (n ∣ 10 * (t.1.val + 1) ∧ n ∣ 10 * (t.2.1.val + 1) ∧ n ∣ 10 * (t.2.2.val + 1))}
  have heq : {t : Fin (2 * n - 1) × Fin (2 * n - 1) × Fin (2 * n - 1) | ratio (2 * n - 1) t.1 * ratio (2 * n - 1) t.2.1 * ratio (2 * n - 1) t.2.2 = 1} = A ∪ B := by
    ext t; exact ⟨fun ht => if hm : _ then Or.inl ⟨ht, hm⟩ else Or.inr ⟨ht, hm, g_res n hn t ht hm⟩, fun h => h.elim (·.1) (·.1)⟩
  unfold d; rw [heq, Set.ncard_union_eq (Set.disjoint_left.2 fun _ ht hs => hs.2.1 ht.2), med_cnt n hn, exc_cnt n hn]
  split <;> omega
