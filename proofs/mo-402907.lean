import OMAStatements.S_mo_402907

namespace OMA.P_mo_402907

open OMA.S_mo_402907 Set Matrix
open scoped BigOperators

private abbrev Z := Zsqrtd 5
private abbrev Frame (R : Type*) := Fin 20 → Fin 4 → R

private noncomputable def evalZ : Z →+* ℝ := Zsqrtd.toReal (by decide)

private theorem eval_z (q : Z) : evalZ q = (q.re : ℝ) + (q.im : ℝ) * Real.sqrt 5 := by
  simp [evalZ, Zsqrtd.toReal, Zsqrtd.lift, mul_comm]

private def positive (q : Z) : Bool :=
  if 0 ≤ q.im then
    if 0 ≤ q.re then decide (0 < q.re ∨ 0 < q.im)
    else decide (q.re^2 < 5 * q.im^2)
  else decide (0 < q.re ∧ 5 * q.im^2 < q.re^2)

private theorem positive_sound (q : Z) (hq : positive q = true) : 0 < evalZ q := by
  rw [eval_z]
  have hs : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 5 := by positivity
  have hsq : (((q.im : ℝ) * Real.sqrt 5)^2) = 5 * (q.im : ℝ)^2 := by
    rw [mul_pow, hs, mul_comm]
  unfold positive at hq
  split at hq
  · rename_i hb
    have hb' : 0 ≤ (q.im : ℝ) := by exact_mod_cast hb
    split at hq
    · rename_i ha
      have ha' : 0 ≤ (q.re : ℝ) := by exact_mod_cast ha
      rcases of_decide_eq_true hq with ha | hb
      · exact add_pos_of_pos_of_nonneg (by exact_mod_cast ha) (mul_nonneg hb' hspos.le)
      · exact add_pos_of_nonneg_of_pos ha' (mul_pos (by exact_mod_cast hb) hspos)
    · rename_i ha
      have ha' : (q.re : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
      have hlt : (q.re : ℝ)^2 < 5 * (q.im : ℝ)^2 := by
        exact_mod_cast (show q.re^2 < 5 * q.im^2 from of_decide_eq_true hq)
      have hh : -(q.re : ℝ) < (q.im : ℝ) * Real.sqrt 5 :=
        (sq_lt_sq₀ (neg_nonneg.mpr ha'.le) (mul_nonneg hb' hspos.le)).mp (by nlinarith)
      linarith
  · rename_i hb
    have hb' : (q.im : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
    have h : 0 < q.re ∧ 5 * q.im^2 < q.re^2 := of_decide_eq_true hq
    have ha' : 0 < (q.re : ℝ) := by exact_mod_cast h.1
    have hlt : 5 * (q.im : ℝ)^2 < (q.re : ℝ)^2 := by exact_mod_cast h.2
    have hh : -((q.im : ℝ) * Real.sqrt 5) < (q.re : ℝ) :=
      (sq_lt_sq₀ (neg_nonneg.mpr (mul_neg_of_neg_of_pos hb' hspos).le) ha'.le).mp (by nlinarith)
    linarith

private def genericDet {R : Type*} [CommRing R] :
    {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, M => ∑ j : Fin (n+1), (-1) ^ j.val * M 0 j *
      genericDet (M.submatrix Fin.succ j.succAbove)

private theorem genericDet_eq {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : genericDet M = M.det := by
  induction n with
  | zero => simp [genericDet]
  | succ n ih => simp only [genericDet, Matrix.det_succ_row_zero, ih]

private def det3 {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private theorem det3_eq {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    det3 M = M.det := by
  rw [Matrix.det_fin_three, det3]
  ring

private def determinant {R : Type*} [CommRing R] :
    {n : ℕ} → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | 1, M => M 0 0
  | 2, M => M 0 0 * M 1 1 - M 0 1 * M 1 0
  | 3, M => det3 M
  | 4, M => M 0 0 * det3 (M.submatrix Fin.succ (0 : Fin 4).succAbove)
       - M 0 1 * det3 (M.submatrix Fin.succ (1 : Fin 4).succAbove)
       + M 0 2 * det3 (M.submatrix Fin.succ (2 : Fin 4).succAbove)
       - M 0 3 * det3 (M.submatrix Fin.succ (3 : Fin 4).succAbove)
  | _+5, M => genericDet M

private theorem determinant_correct {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : determinant M = M.det := by
  match n with
  | 0 => simp [determinant]
  | 1 => simp [determinant, Matrix.det_unique]
  | 2 => rw [determinant, Matrix.det_fin_two]
  | 3 => rw [determinant, det3_eq]
  | 4 =>
    rw [determinant, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ, det3_eq]
    norm_num
    simp [show (2 : Fin 3).succ = (3 : Fin 4) by decide]
    ring
  | n+5 => exact genericDet_eq M

private def chooseRows {R : Type*} {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of (s.piecewise B A)

private def coefficient {R : Type*} [CommRing R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (k : ℕ) : R :=
  ∑ s : Finset (Fin n), if s.card = k then determinant (chooseRows A B s) else 0

private def select {R : Type*} {n : ℕ} (H : Frame R)
    (vs : Fin n → Fin 20) (cs : Fin n → Fin 4) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => H (vs i) (cs j)

private def mix (A B : Frame ℝ) (t : ℝ) : Frame ℝ :=
  fun i j => (1 - t) * A i j + t * B i j

private noncomputable def realFrame (A : Frame Z) : Frame ℝ := fun i j => evalZ (A i j)

private theorem coeff_map {n : ℕ} (A B : Matrix (Fin n) (Fin n) Z) (k : ℕ) :
    evalZ (coefficient A B k) =
      coefficient (evalZ.mapMatrix A) (evalZ.mapMatrix B) k := by
  simp only [coefficient, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  split
  · simp only [determinant_correct, RingHom.map_det]
    congr 1
    ext i j
    by_cases hi : i ∈ s <;> simp [chooseRows, Finset.piecewise, hi]
  · exact map_zero _

private theorem weight_prod {n : ℕ} (s : Finset (Fin n)) (t : ℝ) :
    (∏ i : Fin n, if i ∈ s then t else 1 - t) = (1 - t)^(n - s.card) * t^s.card := by
  classical
  have hp := Finset.prod_mul_prod_compl s (fun i : Fin n => if i ∈ s then t else 1 - t)
  rw [← hp]
  have h₁ : (∏ i ∈ s, if i ∈ s then t else 1 - t) = ∏ _ ∈ s, t :=
    Finset.prod_congr rfl fun i hi => if_pos hi
  have h₂ : (sᶜ : Finset (Fin n)).prod (fun i => if i ∈ s then t else 1 - t) =
      (sᶜ : Finset (Fin n)).prod (fun _ => 1 - t) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.mem_compl.mp hi)]
  rw [h₁, h₂, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_fin, mul_comm]

private theorem mixed_determinant {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (Matrix.of fun i j => (1 - t) * A i j + t * B i j).det =
      ∑ k ∈ Finset.range (n + 1), ((1 - t)^(n - k) * t^k) * coefficient A B k := by
  classical
  let w (k : ℕ) := (1 - t)^(n - k) * t^k
  have hadd := Matrix.detRowAlternating.map_add_univ (t • B : Matrix (Fin n) (Fin n) ℝ)
    ((1 - t) • A)
  have hfirst :
      (Matrix.of fun i j => (1 - t) * A i j + t * B i j).det =
        ∑ s : Finset (Fin n), w s.card * determinant (chooseRows A B s) := by
    calc
      _ = (t • B + (1 - t) • A).det := by congr 1; ext i j; simp [smul_eq_mul, add_comm]
      _ = ∑ s : Finset (Fin n), (Matrix.of (s.piecewise (t • B) ((1 - t) • A))).det := hadd
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        have hrow :
            Matrix.of (s.piecewise (t • B) ((1 - t) • A)) =
              Matrix.of (fun i j => (if i ∈ s then t else 1 - t) * chooseRows A B s i j) := by
          ext i j
          by_cases hi : i ∈ s <;> simp [chooseRows, Finset.piecewise, hi, smul_eq_mul]
        rw [hrow, Matrix.det_mul_column, weight_prod, determinant_correct]
  rw [hfirst]
  unfold coefficient
  simp only [← Finset.sum_filter, Finset.mul_sum]
  have hcard : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))), s.card ∈ Finset.range (n+1) := by
    intro s _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa using Finset.card_le_univ s
  symm
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to hcard
    (fun s => w s.card * determinant (chooseRows A B s)))
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_filter.mp hs).2]

private def signed (negative : Bool) (q : Z) : Z := if negative then -q else q

private def signCheck {n : ℕ} (A B : Matrix (Fin n) (Fin n) Z) (negative : Bool) : Prop :=
  ∀ k : Fin (n + 1), positive (signed negative (coefficient A B k.val)) = true

private instance {n : ℕ} (A B : Matrix (Fin n) (Fin n) Z) (negative : Bool) :
    Decidable (signCheck A B negative) :=
  inferInstanceAs (Decidable (∀ k : Fin (n + 1),
    positive (signed negative (coefficient A B k.val)) = true))

private theorem signCheck_sound {n : ℕ} {A B : Matrix (Fin n) (Fin n) Z} {neg : Bool}
    (h : signCheck A B neg) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Matrix.of fun i j => (1 - t) * evalZ (A i j) + t * evalZ (B i j)).det ≠ 0 := by
  change (Matrix.of fun i j => (1 - t) * (evalZ.mapMatrix A) i j +
    t * (evalZ.mapMatrix B) i j).det ≠ 0
  rw [mixed_determinant]
  let c (k : ℕ) := coefficient (evalZ.mapMatrix A) (evalZ.mapMatrix B) k
  let w (k : ℕ) := (1 - t)^(n-k) * t^k
  have hw (k : ℕ) : 0 ≤ w k := by
    dsimp [w]
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (pow_nonneg ht.1 _)
  let j := if t = 1 then n else 0
  have hj : j ∈ Finset.range (n + 1) := by dsimp [j]; split <;> simp
  have hjw : 0 < w j := by
    dsimp [j]
    by_cases he : t = 1
    · simp [he, w]
    · simp only [if_neg he, w, Nat.sub_zero, pow_zero, mul_one]
      exact pow_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 he)) _
  have hcoef (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      0 < if neg then -c k else c k := by
    have hval := positive_sound _ (h ⟨k, Finset.mem_range.mp hk⟩)
    cases neg <;> simpa [signed, c, coeff_map, map_neg] using hval
  change (∑ k ∈ Finset.range (n + 1), w k * c k) ≠ 0
  cases hneg : neg
  · apply ne_of_gt
    refine Finset.sum_pos' (fun k hk => mul_nonneg (hw k) ?_) ⟨j, hj, ?_⟩
    · exact (by simpa [hneg] using hcoef k hk : 0 < c k).le
    · exact mul_pos hjw (by simpa [hneg] using hcoef j hj)
  · rw [← neg_ne_zero, ← Finset.sum_neg_distrib]
    apply ne_of_gt
    refine Finset.sum_pos' (fun k hk => ?_) ⟨j, hj, ?_⟩
    · rw [← mul_neg]
      exact mul_nonneg (hw k) (by simpa [hneg] using (le_of_lt (hcoef k hk)))
    · rw [← mul_neg]
      exact mul_pos hjw (by simpa [hneg] using hcoef j hj)

private def atNat (A B : Matrix (Fin 4) (Fin 4) Z) (k : ℕ) :
    Matrix (Fin 4) (Fin 4) Z :=
  Matrix.of fun i j => if k = 0 then A i j else if k = 1 then B i j
    else (1 - (k : Z)) * A i j + (k : Z) * B i j

private theorem map_atNat (A B : Matrix (Fin 4) (Fin 4) Z) (k : ℕ) :
    evalZ.mapMatrix (atNat A B k) =
      Matrix.of (fun i j => (1 - (k : ℝ)) * evalZ (A i j) + (k : ℝ) * evalZ (B i j)) := by
  ext i j
  by_cases hk0 : k = 0
  · simp [atNat, hk0]
  by_cases hk1 : k = 1
  · simp [atNat, hk1]
  simp [atNat, hk0, hk1]

private def flatCheck (A B : Frame Z) : Prop :=
  ∀ (f : Fin 12) (skip : Fin 5),
    let vs := faces f ∘ skip.succAbove
    (∀ i : Fin 4, A (vs i) 3 = 0 ∧ B (vs i) 3 = 0) ∨
      ∀ k : Fin 5, determinant (atNat (select A vs id) (select B vs id) k.val) = 0

private instance (A B : Frame Z) : Decidable (flatCheck A B) := by
  unfold flatCheck
  infer_instance

private theorem flatCheck_sound {A B : Frame Z} (h : flatCheck A B) (t : ℝ)
    (f : Fin 12) (skip : Fin 5) :
    minor (mix (realFrame A) (realFrame B) t) (faces f ∘ skip.succAbove) id = 0 := by
  let P := select A (faces f ∘ skip.succAbove) id
  let Q := select B (faces f ∘ skip.succAbove) id
  change (Matrix.of fun i j => (1 - t) * evalZ (P i j) + t * evalZ (Q i j)).det = 0
  rcases h f skip with hzero | heval
  · apply Matrix.det_eq_zero_of_column_eq_zero 3
    intro i
    change (1 - t) * evalZ (A ((faces f ∘ skip.succAbove) i) 3) +
      t * evalZ (B ((faces f ∘ skip.succAbove) i) 3) = 0
    rw [(hzero i).1, (hzero i).2, map_zero, mul_zero, mul_zero, add_zero]
  · let c k := coefficient (evalZ.mapMatrix P) (evalZ.mapMatrix Q) k
    have expand (u : ℝ) :
        (Matrix.of fun i j => (1 - u) * evalZ (P i j) + u * evalZ (Q i j)).det =
          (1-u)^4 * c 0 + (1-u)^3*u * c 1 + (1-u)^2*u^2 * c 2 +
            (1-u)*u^3 * c 3 + u^4 * c 4 := by
      change (Matrix.of fun i j => (1 - u) * (evalZ.mapMatrix P) i j +
        u * (evalZ.mapMatrix Q) i j).det = _
      rw [mixed_determinant]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub,
        pow_zero, pow_one, mul_one, one_mul, c]
    have test (k : Fin 5) :
        (1-(k.val : ℝ))^4 * c 0 + (1-(k.val : ℝ))^3*(k.val : ℝ) * c 1 +
          (1-(k.val : ℝ))^2*(k.val : ℝ)^2 * c 2 +
          (1-(k.val : ℝ))*(k.val : ℝ)^3 * c 3 + (k.val : ℝ)^4 * c 4 = 0 := by
      rw [← expand, ← map_atNat, ← RingHom.map_det, ← determinant_correct, heval k, map_zero]
    have h0 := test 0
    have h1 := test 1
    have h2 := test 2
    have h3 := test 3
    have h4 := test 4
    norm_num [Fin.val_natCast] at h0 h1 h2 h3 h4
    have e1 : c 1 = 0 := by linarith only [h0, h1, h2, h3, h4]
    have e2 : c 2 = 0 := by linarith only [h0, h1, h2, h3, h4]
    have e3 : c 3 = 0 := by linarith only [h0, h1, h2, h3, h4]
    rw [expand, h0, e1, e2, e3, h1]
    ring

end OMA.P_mo_402907
namespace OMA.P_mo_402907

open OMA.S_mo_402907 Set Matrix
open scoped BigOperators

private noncomputable def normalizeFrame (H : Frame ℝ) : Configuration :=
  fun i k => H i k.succ / H i 0

private theorem normalize_minor {n : ℕ} (H : Frame ℝ) (hw : ∀ i, 0 < H i 0)
    (vs : Fin n → Fin 20) (cs : Fin n → Fin 4) :
    minor (homog (normalizeFrame H)) vs cs =
      (∏ i, (H (vs i) 0)⁻¹) * minor H vs cs := by
  unfold minor
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  change homog (normalizeFrame H) (vs i) (cs j) = (H (vs i) 0)⁻¹ * H (vs i) (cs j)
  generalize cs j = k
  refine Fin.cases ?_ (fun a => ?_) k
  · change 1 = (H (vs i) 0)⁻¹ * H (vs i) 0
    rw [inv_mul_cancel₀ (hw _).ne']
  · change H (vs i) a.succ / H (vs i) 0 = (H (vs i) 0)⁻¹ * H (vs i) a.succ
    rw [div_eq_mul_inv, mul_comm]

private structure ShapeCert where
  edge : Fin 30 → Fin 4 × Bool
  face : Fin 12 → (Fin 3 → Fin 5) × (Fin 3 → Fin 4) × Bool
  solid : (Fin 4 → Fin 20) × Bool

private def shapeCheck (A B : Frame Z) (C : ShapeCert) : Prop :=
  (∀ i : Fin 20, positive (A i 0) = true ∧ positive (B i 0) = true) ∧
  (∀ e : Fin 30,
    signCheck (select A (edges e) ![0, (C.edge e).1])
      (select B (edges e) ![0, (C.edge e).1]) (C.edge e).2) ∧
  (∀ f : Fin 12,
    signCheck (select A (faces f ∘ (C.face f).1) (C.face f).2.1)
      (select B (faces f ∘ (C.face f).1) (C.face f).2.1) (C.face f).2.2) ∧
  signCheck (select A C.solid.1 id) (select B C.solid.1 id) C.solid.2

private instance (A B : Frame Z) (C : ShapeCert) : Decidable (shapeCheck A B C) := by
  unfold shapeCheck
  infer_instance

private theorem shape_sound {A B : Frame Z} {C : ShapeCert} (h : shapeCheck A B C)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hflat : ∀ (f : Fin 12) (skip : Fin 5),
      minor (mix (realFrame A) (realFrame B) t) (faces f ∘ skip.succAbove) id = 0) :
    normalizeFrame (mix (realFrame A) (realFrame B) t) ∈ valid := by
  let H := mix (realFrame A) (realFrame B) t
  have hw (i : Fin 20) : 0 < H i 0 := by
    have hA := positive_sound _ (h.1 i).1
    have hB := positive_sound _ (h.1 i).2
    change 0 < (1-t)*evalZ (A i 0) + t*evalZ (B i 0)
    by_cases h₀ : t = 0
    · simpa [h₀] using hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hA.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h₀)) hB)
  have nonzero {n : ℕ} (vs : Fin n → Fin 20) (cs : Fin n → Fin 4) (sgn : Bool)
      (hc : signCheck (select A vs cs) (select B vs cs) sgn) :
      minor (homog (normalizeFrame H)) vs cs ≠ 0 := by
    rw [normalize_minor H hw]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hw _).ne')
      (signCheck_sound hc ht)
  refine ⟨?_, ?_, ⟨C.solid.1, nonzero _ _ _ h.2.2.2⟩⟩
  · intro e he
    apply nonzero (edges e) ![0, (C.edge e).1] (C.edge e).2 (h.2.1 e)
    apply Matrix.det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide)
    funext j
    change homog (normalizeFrame H) (edges e 0) (![0, (C.edge e).1] j) =
      homog (normalizeFrame H) (edges e 1) (![0, (C.edge e).1] j)
    change normalizeFrame H (edges e 0) = normalizeFrame H (edges e 1) at he
    simp only [homog, he]
  · intro f
    refine ⟨fun k => ?_, (C.face f).1, (C.face f).2.1,
      nonzero _ _ _ (h.2.2.1 f)⟩
    rw [normalize_minor H hw, hflat f k, mul_zero]

private def cut (A B : Frame Z) (j : ℕ) : Frame Z :=
  fun i k => ((256 : Z) - (j : Z)) * A i k + (j : Z) * B i k

private theorem mix_cut (A B : Frame Z) (j k : ℕ) (t : ℝ) :
    mix (realFrame (cut A B j)) (realFrame (cut A B k)) t =
      fun i r => 256 * mix (realFrame A) (realFrame B) (((1-t)*(j : ℝ)+t*(k : ℝ))/256) i r := by
  funext i r
  simp only [mix, realFrame, cut, map_add, map_mul, map_sub, map_natCast, map_ofNat]
  ring

private theorem scale_minor {n : ℕ} (H : Frame ℝ) (a : ℝ)
    (vs : Fin n → Fin 20) (cs : Fin n → Fin 4) :
    minor (fun i k => a * H i k) vs cs = (∏ _ : Fin n, a) * minor H vs cs := by
  exact Matrix.det_mul_column (fun _ => a) (select H vs cs)

private theorem cut_flat {A B : Frame Z} (h : flatCheck A B) (j k : ℕ) (t : ℝ)
    (f : Fin 12) (skip : Fin 5) :
    minor (mix (realFrame (cut A B j)) (realFrame (cut A B k)) t)
      (faces f ∘ skip.succAbove) id = 0 := by
  rw [mix_cut, scale_minor, flatCheck_sound h, mul_zero]

private theorem piece_path {A B : Frame Z} (h : flatCheck A B) (j k : ℕ) (C : ShapeCert)
    (hc : shapeCheck (cut A B j) (cut A B k) C) :
    JoinedIn valid (normalizeFrame (realFrame (cut A B j)))
      (normalizeFrame (realFrame (cut A B k))) := by
  let f (t : ℝ) := normalizeFrame (mix (realFrame (cut A B j)) (realFrame (cut A B k)) t)
  refine JoinedIn.ofLine (f := f) ?_ ?_ ?_ ?_
  · unfold f normalizeFrame mix
    apply continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun r => ?_
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    ·
      intro t ht
      have hA := positive_sound _ (hc.1 i).1
      have hB := positive_sound _ (hc.1 i).2
      by_cases h₀ : t = 0
      · simpa [h₀, realFrame] using hA.ne'
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hA.le)
          (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h₀)) hB)).ne'
  · funext i r
    simp [f, normalizeFrame, mix]
  · funext i r
    simp [f, normalizeFrame, mix]
  · rintro _ ⟨t, ht, rfl⟩
    exact shape_sound hc ht (cut_flat h j k t)

private abbrev Step := ℕ × ShapeCert

private def planCheck (A B : Frame Z) : ℕ → List Step → Prop
  | j, [] => j = 256
  | j, (k, C) :: rest => shapeCheck (cut A B j) (cut A B k) C ∧ planCheck A B k rest

private instance (A B : Frame Z) (j : ℕ) (l : List Step) :
    Decidable (planCheck A B j l) := by
  induction l generalizing j with
  | nil => exact inferInstanceAs (Decidable (j = 256))
  | cons p l ih =>
    rcases p with ⟨k, C⟩
    letI := ih k
    exact inferInstanceAs (Decidable (shapeCheck (cut A B j) (cut A B k) C ∧ planCheck A B k l))

private theorem plan_path {A B : Frame Z} (h : flatCheck A B) {j : ℕ} {l : List Step}
    (hc : planCheck A B j l) (hx : normalizeFrame (realFrame (cut A B j)) ∈ valid) :
    JoinedIn valid (normalizeFrame (realFrame (cut A B j)))
      (normalizeFrame (realFrame (cut A B 256))) := by
  induction l generalizing j with
  | nil =>
    change j = 256 at hc
    subst j
    exact JoinedIn.refl hx
  | cons p l ih =>
    rcases p with ⟨k, C⟩
    have hstep := piece_path h j k C hc.1
    exact hstep.trans (ih hc.2 hstep.target_mem)

private theorem cut_ends (A B : Frame Z) :
    normalizeFrame (realFrame (cut A B 0)) = normalizeFrame (realFrame A) ∧
      normalizeFrame (realFrame (cut A B 256)) = normalizeFrame (realFrame B) := by
  have hscale : evalZ 256 ≠ 0 := by
    change evalZ (OfNat.ofNat 256) ≠ 0
    rw [map_ofNat]
    norm_num
  constructor <;> funext i r <;>
    simp [normalizeFrame, realFrame, cut, mul_div_mul_left _ _ hscale]

private theorem full_path {A B : Frame Z} (h : flatCheck A B) (p : Step) (l : List Step)
    (hc : planCheck A B 0 (p::l)) :
    JoinedIn valid (normalizeFrame (realFrame A)) (normalizeFrame (realFrame B)) := by
  rcases p with ⟨k, C⟩
  rw [← (cut_ends A B).1, ← (cut_ends A B).2]
  exact plan_path h hc (piece_path h 0 k C hc.1).source_mem

end OMA.P_mo_402907
namespace OMA.P_mo_402907

open OMA.S_mo_402907

private def frame0 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨-12, 0⟩, ⟨12, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 0⟩], ![⟨6, 0⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨0, 2⟩], ![⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, 6⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨3, 3⟩, ⟨0, -6⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨3, 3⟩, ⟨-6, 0⟩, ⟨0, -2⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, 2⟩], ![⟨6, 0⟩, ⟨0, 6⟩, ⟨3, -3⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨0, -6⟩, ⟨-3, 3⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨3, -3⟩, ⟨0, -2⟩], ![⟨6, 0⟩, ⟨-3, 3⟩, ⟨-3, -3⟩, ⟨0, 2⟩], ![⟨6, 0⟩, ⟨3, -3⟩, ⟨-3, -3⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨-3, 3⟩, ⟨3, 3⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨3, -3⟩, ⟨3, 3⟩, ⟨0, -2⟩]]

private def frame1 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨-12, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, -3⟩, ⟨0, 6⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨3, 3⟩, ⟨0, -6⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨3, 3⟩, ⟨-6, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 6⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨0, -6⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-6, 0⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, -3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨-3, 3⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨3, -3⟩, ⟨3, 3⟩, ⟨0, 0⟩]]

private def frame2 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, -3⟩, ⟨0, 6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 6⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, -3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame3 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨6, 0⟩], ![⟨6, -2⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, -3⟩, ⟨0, 6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 6⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, -3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame4 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨6, 0⟩], ![⟨6, -2⟩, ⟨-3, -3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, -3⟩, ⟨0, 6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 6⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-3, 3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, -3⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame5 : Frame Z := ![![⟨6, 0⟩, ⟨66, 0⟩, ⟨-180, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨96, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-102, 0⟩, ⟨-96, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-72, 0⟩, ⟨-132, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨6, 0⟩], ![⟨6, 0⟩, ⟨66, 0⟩, ⟨162, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨126, 0⟩, ⟨-144, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨180, 0⟩, ⟨108, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨78, 0⟩, ⟨60, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨156, 0⟩, ⟨-90, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame6 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨6, 0⟩], ![⟨6, 2⟩, ⟨-3, 3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, 3⟩, ⟨0, -6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, -6⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, -3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, 3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame7 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨6, 0⟩], ![⟨6, 2⟩, ⟨-3, 3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, 3⟩, ⟨0, -6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, -6⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, -3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, 3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame8 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-42, 0⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨32, 0⟩, ⟨-38, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨34, 0⟩, ⟨44, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨-18, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, 3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, 3⟩, ⟨0, -6⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-16, 0⟩, ⟨46, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-66, 0⟩, ⟨48, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, -6⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨58, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨84, 0⟩, ⟨42, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, -3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, 3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨-18, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-78, 0⟩, ⟨0, 0⟩]]

private def frame9 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨4, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨-12, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩], ![⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, 3⟩, ⟨6, 0⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨-3, 3⟩, ⟨0, -6⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨3, -3⟩, ⟨0, 6⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨3, -3⟩, ⟨-6, 0⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨0, -6⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨0, 6⟩, ⟨-3, -3⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨-6, 0⟩, ⟨3, 3⟩, ⟨0, 0⟩], ![⟨6, 2⟩, ⟨-3, -3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨4, 0⟩, ⟨3, 3⟩, ⟨-3, 3⟩, ⟨0, 0⟩], ![⟨8, 0⟩, ⟨-3, -3⟩, ⟨3, -3⟩, ⟨0, 0⟩], ![⟨6, -2⟩, ⟨3, 3⟩, ⟨3, -3⟩, ⟨0, 0⟩]]

private def frame10 : Frame Z := ![![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨6, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨12, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨12, 0⟩, ⟨-12, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨-12, 0⟩, ⟨12, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-6, 0⟩], ![⟨6, 0⟩, ⟨-3, 3⟩, ⟨6, 0⟩, ⟨0, -2⟩], ![⟨6, 0⟩, ⟨-3, 3⟩, ⟨0, -6⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨3, -3⟩, ⟨0, 6⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨3, -3⟩, ⟨-6, 0⟩, ⟨0, 2⟩], ![⟨6, 0⟩, ⟨6, 0⟩, ⟨-3, -3⟩, ⟨0, -2⟩], ![⟨6, 0⟩, ⟨0, -6⟩, ⟨3, 3⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨0, 6⟩, ⟨-3, -3⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨-6, 0⟩, ⟨3, 3⟩, ⟨0, 2⟩], ![⟨6, 0⟩, ⟨-3, -3⟩, ⟨-3, 3⟩, ⟨0, -2⟩], ![⟨6, 0⟩, ⟨3, 3⟩, ⟨-3, 3⟩, ⟨2, 0⟩], ![⟨6, 0⟩, ⟨-3, -3⟩, ⟨3, -3⟩, ⟨-2, 0⟩], ![⟨6, 0⟩, ⟨3, 3⟩, ⟨3, -3⟩, ⟨0, 2⟩]]

private def plan0 : List Step := [
  (128, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (2, false), (2, false), (1, false), (2, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (2, false), (2, false), (1, false), (1, false), (1, true), (1, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 3], true), (![0, 1, 2], ![0, 1, 3], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 3], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 4], false)⟩),
  (256, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (2, true), (1, false), (1, true), (1, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 4], false)⟩)]

private def plan1 : List Step := [
  (16, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (2, true), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 4], false)⟩),
  (32, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (2, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 4], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩),
  (48, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (2, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (2, true), (2, false), (1, true), (2, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 4], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 3], ![0, 1, 2], true), (![0, 2, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩),
  (64, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (2, true), (1, true), (1, false), (1, true), (1, true), (1, false), (2, true), (1, false), (1, true), (1, true), (1, false), (1, true), (2, true)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true)],
    (![0, 1, 2, 3], false)⟩),
  (128, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (2, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true)],
    (![0, 1, 2, 3], false)⟩),
  (256, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩)]

private def plan2 : List Step := [
  (256, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩)]

private def plan3 : List Step := [
  (256, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 7, 17], true)⟩)]

private def plan4 : List Step := [
  (8, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (2, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], true)⟩),
  (16, ⟨![(1, true), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (2, false), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], true)⟩),
  (32, ⟨![(1, true), (1, false), (1, false), (2, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 4], ![0, 1, 2], true), (![0, 1, 4], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 3, 7], false)⟩),
  (64, ⟨![(2, false), (1, false), (1, false), (1, false), (1, false), (1, true), (2, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (2, false), (1, false), (1, true), (1, true), (1, false), (2, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (128, ⟨![(1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (2, true), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (192, ⟨![(1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (256, ⟨![(2, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (2, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩)]

private def plan5 : List Step := [
  (128, ⟨![(2, false), (1, false), (2, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (2, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (192, ⟨![(1, true), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (2, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (224, ⟨![(1, true), (1, false), (1, true), (1, false), (1, false), (1, true), (2, false), (1, true), (1, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (2, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 7], false)⟩),
  (256, ⟨![(2, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (2, false), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (2, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 2, 3], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 3, 7], false)⟩)]

private def plan6 : List Step := [
  (256, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 2, 3, 7], true)⟩)]

private def plan7 : List Step := [
  (256, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩)]

private def plan8 : List Step := [
  (128, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (2, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (2, true), (1, true), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 2, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩),
  (160, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (2, true), (1, false), (1, false), (1, false), (2, true), (1, false), (1, false), (1, true), (1, false), (2, true), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩),
  (192, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 3], false)⟩),
  (256, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (2, false), (1, false), (1, true), (2, false), (1, false), (1, false), (1, true), (1, true), (2, false), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 3], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 3], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 4], false)⟩)]

private def plan9 : List Step := [
  (256, ⟨![(1, false), (1, false), (1, true), (1, false), (1, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, true), (1, true), (1, false), (1, true), (1, true), (1, false), (2, true), (2, true), (1, true), (1, true), (1, false), (1, false)],
    ![(![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], true), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false), (![0, 1, 2], ![0, 1, 2], false)],
    (![0, 1, 2, 4], false)⟩)]

end OMA.P_mo_402907
namespace OMA.P_mo_402907

open OMA.S_mo_402907 Set

/- The homogeneous keyframes alternate a perspective projection with lifting one of two
opposite vertices. Five exact samples certify the vanishing of each quartic
face minor. On the finer subdivisions, signed Bernstein coefficients certify
that the selected minors never vanish. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat0 : flatCheck frame0 frame1 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route0 : planCheck frame0 frame1 0 plan0 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    ·
      rfl

private theorem path0 :
    JoinedIn valid (normalizeFrame (realFrame frame0)) (normalizeFrame (realFrame frame1)) := by
  exact full_path flat0 _ _ route0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat1 : flatCheck frame1 frame2 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route1 : planCheck frame1 frame2 0 plan1 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    ·
      constructor
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      ·
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        ·
          constructor
          · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          ·
            constructor
            · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            ·
              rfl

private theorem path1 :
    JoinedIn valid (normalizeFrame (realFrame frame1)) (normalizeFrame (realFrame frame2)) := by
  exact full_path flat1 _ _ route1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat2 : flatCheck frame2 frame3 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route2 : planCheck frame2 frame3 0 plan2 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    rfl

private theorem path2 :
    JoinedIn valid (normalizeFrame (realFrame frame2)) (normalizeFrame (realFrame frame3)) := by
  exact full_path flat2 _ _ route2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat3 : flatCheck frame3 frame4 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route3 : planCheck frame3 frame4 0 plan3 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    rfl

private theorem path3 :
    JoinedIn valid (normalizeFrame (realFrame frame3)) (normalizeFrame (realFrame frame4)) := by
  exact full_path flat3 _ _ route3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat4 : flatCheck frame4 frame5 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route4 : planCheck frame4 frame5 0 plan4 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    ·
      constructor
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      ·
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        ·
          constructor
          · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
          ·
            constructor
            · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
            ·
              constructor
              · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
              ·
                rfl

private theorem path4 :
    JoinedIn valid (normalizeFrame (realFrame frame4)) (normalizeFrame (realFrame frame5)) := by
  exact full_path flat4 _ _ route4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat5 : flatCheck frame5 frame6 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route5 : planCheck frame5 frame6 0 plan5 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    ·
      constructor
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      ·
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        ·
          rfl

private theorem path5 :
    JoinedIn valid (normalizeFrame (realFrame frame5)) (normalizeFrame (realFrame frame6)) := by
  exact full_path flat5 _ _ route5

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat6 : flatCheck frame6 frame7 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route6 : planCheck frame6 frame7 0 plan6 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    rfl

private theorem path6 :
    JoinedIn valid (normalizeFrame (realFrame frame6)) (normalizeFrame (realFrame frame7)) := by
  exact full_path flat6 _ _ route6

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat7 : flatCheck frame7 frame8 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route7 : planCheck frame7 frame8 0 plan7 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    rfl

private theorem path7 :
    JoinedIn valid (normalizeFrame (realFrame frame7)) (normalizeFrame (realFrame frame8)) := by
  exact full_path flat7 _ _ route7

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat8 : flatCheck frame8 frame9 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route8 : planCheck frame8 frame9 0 plan8 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    constructor
    · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    ·
      constructor
      · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
      ·
        constructor
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
        ·
          rfl

private theorem path8 :
    JoinedIn valid (normalizeFrame (realFrame frame8)) (normalizeFrame (realFrame frame9)) := by
  exact full_path flat8 _ _ route8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem flat9 : flatCheck frame9 frame10 := by
  intro f skip
  fin_cases f <;> fin_cases skip <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem route9 : planCheck frame9 frame10 0 plan9 := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
  ·
    rfl

private theorem path9 :
    JoinedIn valid (normalizeFrame (realFrame frame9)) (normalizeFrame (realFrame frame10)) := by
  exact full_path flat9 _ _ route9

set_option maxHeartbeats 2000000 in
private theorem endpoint0 : normalizeFrame (realFrame frame0) = endpoint golden := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizeFrame, realFrame, frame0, eval_z, endpoint, golden, viewCoords,
      vertexCoords, Fin.succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

set_option maxHeartbeats 2000000 in
private theorem endpoint10 : normalizeFrame (realFrame frame10) = endpoint (1 - golden) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalizeFrame, realFrame, frame10, eval_z, endpoint, golden, viewCoords,
      vertexCoords, Fin.succ, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem assembled : JoinedIn valid (endpoint golden) (endpoint (1 - golden)) := by
  rw [← endpoint0, ← endpoint10]
  exact path0.trans (path1.trans (path2.trans (path3.trans (path4.trans
    (path5.trans (path6.trans (path7.trans (path8.trans path9))))))))

end OMA.P_mo_402907

theorem OMA.solution : type_of% @OMA.S_mo_402907.main := by
  exact P_mo_402907.assembled
