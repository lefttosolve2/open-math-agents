import OMAStatements.S_mo_279044

-- Problem: mo-279044: A conjectured trace inequality for some products of powers of matrices II
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_279044.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO279044

open Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

noncomputable def graphProj (H : Matrix m n ℂ) := H * (Hᴴ * H)⁻¹ * Hᴴ

noncomputable def rd (q : m → ℝ) : Matrix m m ℂ :=
  diagonal (fun i => (q i : ℂ))

private noncomputable def gram (H : Matrix m n ℂ) (q : m → ℝ) :=
  Hᴴ * rd q * H

private noncomputable def lev (H : Matrix m n ℂ) (q : m → ℝ) (i : m) :=
  q i * (H * (gram H q)⁻¹ * Hᴴ) i i |>.re

private lemma gram_pd (H : Matrix m n ℂ) (hH : (Hᴴ * H).PosDef) (q : m → ℝ)
    (hq : ∀ i, 0 < q i) : (gram H q).PosDef := by
  have hi : Function.Injective H.mulVec := by
    intro u v h
    apply mulVec_injective_iff_isUnit.mpr hH.isUnit
    simp only [← mulVec_mulVec, h]
  exact (PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hq i))).conjTranspose_mul_mul_same hi

private lemma inv_antitone {A B : Matrix n n ℂ} (ha : A.PosDef) (hb : B.PosDef)
    (h : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  let a := ha.isUnit.unit
  let b := hb.isUnit.unit
  have hab : (a : Matrix n n ℂ) ≤ b := h
  have ha' : 0 ≤ (a : Matrix n n ℂ) := ha.posSemidef.nonneg
  simpa [Matrix.coe_units_inv, a, b] using CStarAlgebra.inv_le_inv ha' hab

omit [DecidableEq n] in
private lemma gram_mono (H : Matrix m n ℂ) {p q : m → ℝ} (h : ∀ i, p i ≤ q i) :
    gram H p ≤ gram H q := by
  apply Matrix.le_iff.mpr
  have he : rd q - rd p = diagonal (fun i => ((q i - p i : ℝ) : ℂ)) := by
    simp [rd, ← diagonal_sub]
  rw [gram, gram, ← Matrix.sub_mul, ← Matrix.mul_sub, he]
  exact (PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (sub_nonneg.mpr (h i)))).conjTranspose_mul_mul_same _

private lemma lev_anti (H : Matrix m n ℂ) (hH : (Hᴴ * H).PosDef) {p q : m → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hpq : ∀ i, p i ≤ q i)
    {i : m} (hi : p i = q i) : lev H q i ≤ lev H p i := by
  have h := inv_antitone (gram_pd H hH p hp) (gram_pd H hH q hq) (gram_mono H hpq)
  have hg := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same H
  rw [Matrix.mul_sub, Matrix.sub_mul] at hg
  have hz := hg.diag_nonneg (i := i)
  have hz' := (Complex.nonneg_iff.mp hz).1
  simp only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] at hz'
  simp only [lev, ← hi, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_le_mul_of_nonneg_left hz' (hp i).le

private lemma lev_sum (H : Matrix m n ℂ) (hH : (Hᴴ * H).PosDef) (q : m → ℝ)
    (hq : ∀ i, 0 < q i) : ∑ i, lev H q i = (Fintype.card n : ℝ) := by
  have ht : trace (rd q * (H * (gram H q)⁻¹ * Hᴴ)) = (Fintype.card n : ℂ) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change trace (gram H q * (gram H q)⁻¹) = _
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_pd H hH q hq).isUnit)]
    simp
  simpa [Matrix.trace, Matrix.diag, rd, lev, Matrix.diagonal_mul] using congrArg Complex.re ht

private lemma lev_const (H : Matrix m n ℂ) (hH : (Hᴴ * H).PosDef) {a : ℝ}
    (ha : 0 < a) (i : m) : lev H (fun _ => a) i = (graphProj H i i).re := by
  let := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr ha.ne')
  have he : rd (fun _ : m => a) = (a : ℂ) • (1 : Matrix m m ℂ) := by
    simp [rd, smul_one_eq_diagonal]
  simp only [lev, gram, he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.inv_smul,
    (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit, invOf_eq_inv, Matrix.smul_apply, smul_eq_mul, graphProj]
  field_simp

private lemma lev_scaled (H : Matrix m n ℂ) (d : m → ℝ) (i : m) :
    lev H (fun j => d j ^ 2) i = (graphProj (rd d * H) i i).re := by
  have hs : (rd d)ᴴ = rd d := by simp [rd, Matrix.diagonal_conjTranspose]
  have hh : rd d * rd d = rd (fun i => d i ^ 2) := by simp [rd, diagonal_mul_diagonal, sq]
  have hg : (rd d * H)ᴴ * (rd d * H) = gram H (fun j => d j ^ 2) := by
    rw [conjTranspose_mul, hs, Matrix.mul_assoc, ← Matrix.mul_assoc (rd d), hh, gram, Matrix.mul_assoc]
  rw [graphProj, hg, conjTranspose_mul, hs]
  have he (G : Matrix n n ℂ) :
      rd d * H * G * (Hᴴ * rd d) = rd d * (H * G * Hᴴ) * rd d := by
    simp only [Matrix.mul_assoc]
  rw [he, rd, Matrix.mul_diagonal, Matrix.diagonal_mul, lev]
  congr 1
  push_cast
  ring

private lemma lev_tail (H : Matrix m n ℂ) (hH : (Hᴴ * H).PosDef) (q w : m → ℝ)
    (hq : ∀ i, 0 < q i) (hw : ∀ i j, w i < w j → q i ≤ q j) (t : ℝ) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ w i), (lev H q i - (graphProj H i i).re) := by
  classical
  let S := Finset.univ.filter (fun i => t ≤ w i)
  change 0 ≤ ∑ i ∈ S, _
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨k, hk, hmin⟩ := S.exists_min_image q h
  let e (i : m) := max (q i) (q k)
  have he (i : m) : 0 < e i := lt_of_lt_of_le (hq i) (le_max_left _ _)
  have hc (i : m) (hi : i ∈ Sᶜ) : q i ≤ q k := by
    have hi' : w i < t := by simpa [S] using hi
    have hk' : t ≤ w k := by simpa [S] using hk
    exact hw _ _ (hi'.trans_le hk')
  have hout : ∑ i ∈ Sᶜ, lev H e i ≤ ∑ i ∈ Sᶜ, lev H (fun _ => q k) i := by
    refine Finset.sum_le_sum fun i hi => lev_anti H hH (fun _ => hq k) he
      (fun j => le_max_right _ _) ?_
    exact (max_eq_right (hc i hi)).symm
  have hin : ∑ i ∈ S, lev H e i ≤ ∑ i ∈ S, lev H q i := by
    refine Finset.sum_le_sum fun i hi => lev_anti H hH hq he (fun j => le_max_left _ _) ?_
    exact (max_eq_left (hmin i hi)).symm
  have h₁ := Finset.sum_add_sum_compl S (lev H e)
  have h₂ := Finset.sum_add_sum_compl S (lev H (fun _ => q k))
  rw [lev_sum H hH e he] at h₁
  rw [lev_sum H hH _ (fun _ => hq k)] at h₂
  simp_rw [← lev_const H hH (hq k)]
  rw [Finset.sum_sub_distrib]
  linarith

omit [Fintype m] in
private lemma weighted_tail_aux (w δ : m → ℝ) (S : Finset m) (a : ℝ)
    (ha : ∀ i ∈ S, a ≤ w i)
    (ht : ∀ t : ℝ, a < t → 0 ≤ ∑ i ∈ S.filter (fun i => t ≤ w i), δ i) :
    0 ≤ ∑ i ∈ S, (w i - a) * δ i := by
  classical
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · simp
    obtain ⟨k, hk, hm⟩ := S.exists_min_image w h
    have hr := ih (S.erase k) (Finset.erase_ssubset hk) (w k)
      (fun i hi => hm i (Finset.mem_of_mem_erase hi)) (by
        intro t htk
        have he : (S.erase k).filter (fun i => t ≤ w i) = S.filter (fun i => t ≤ w i) := by
          ext i
          by_cases hi : i = k
          · subst i
            simp [htk.not_ge]
          · simp [hi]
        rw [he]
        exact ht t ((ha k hk).trans_lt htk))
    have hbase : 0 ≤ (w k - a) * ∑ i ∈ S, δ i := by
      rcases (ha k hk).eq_or_lt with hx | hx
      · simp [hx]
      · have hfilter : S.filter (fun i => w k ≤ w i) = S := Finset.filter_true_of_mem hm
        have hs := ht (w k) hx
        rw [hfilter] at hs
        exact mul_nonneg (sub_nonneg.mpr hx.le) hs
    have he : ∑ i ∈ S, (w i - w k) * δ i = ∑ i ∈ S.erase k, (w i - w k) * δ i := by
      rw [← Finset.sum_erase_add _ _ hk]
      simp
    have hh : ∑ i ∈ S, (w i - a) * δ i =
        (∑ i ∈ S, (w i - w k) * δ i) + (w k - a) * ∑ i ∈ S, δ i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [hh, he]
    exact add_nonneg hr hbase

theorem scale_le (H : Matrix m n ℂ) (d w : m → ℝ) (hd : ∀ i, 0 < d i)
    (hw : ∀ i j, w i < w j → d i ≤ d j) (hH : (Hᴴ * H).PosDef) :
    (∑ i, w i * (graphProj H i i).re) ≤
      ∑ i, w i * (graphProj (Matrix.diagonal (fun j => (d j : ℂ)) * H) i i).re := by
  classical
  let q (i : m) := d i ^ 2
  let δ (i : m) := lev H q i - (graphProj H i i).re
  have hq (i : m) : 0 < q i := sq_pos_of_pos (hd i)
  have hwq (i j : m) (h : w i < w j) : q i ≤ q j := by
    exact sq_le_sq' (by linarith [hd i, hd j]) (hw i j h)
  have hz : ∑ i, δ i = 0 := by
    simp only [δ, Finset.sum_sub_distrib, lev_sum H hH q hq]
    simp_rw [← lev_const H hH (show (0 : ℝ) < 1 by norm_num)]
    rw [lev_sum H hH _ (fun _ => zero_lt_one), sub_self]
  rcases (Finset.univ : Finset m).eq_empty_or_nonempty with hh | hh
  · simp [hh]
  obtain ⟨k, hk, hmin⟩ := Finset.univ.exists_min_image w hh
  have ht := weighted_tail_aux w δ Finset.univ (w k) hmin
    (fun t _ => lev_tail H hH q w hq hwq t)
  simp_rw [sub_mul] at ht
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz, mul_zero, sub_zero] at ht
  simp only [δ, mul_sub, Finset.sum_sub_distrib, sub_nonneg] at ht
  simpa only [q, lev_scaled, rd] using ht

end MO279044

namespace MO279044

open Matrix
open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frame (Y : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) ι ℂ := fromRows Y 1

noncomputable def wt (w : ι → ℝ) (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i, w i * (A i i).re

omit [Fintype ι] in
lemma rd_star (b : ι → ℝ) : (rd b)ᴴ = rd b := by
  simp [rd]

lemma wt_trace (w : ι → ℝ) (A : Matrix ι ι ℂ) :
    (trace (rd w * A)).re = wt w A := by
  simp [trace, rd, wt, Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re]

lemma gram_pos (Y : Matrix ι ι ℂ) : (1 + Yᴴ * Y).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)

lemma frame_gram (Y : Matrix ι ι ℂ) :
    (frame Y)ᴴ * frame Y = 1 + Yᴴ * Y := by
  simp [frame, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, add_comm]

lemma inv_push (Y : Matrix ι ι ℂ) :
    Y * (1 + Yᴴ * Y)⁻¹ * Yᴴ = 1 - (1 + Y * Yᴴ)⁻¹ := by
  let G := 1 + Yᴴ * Y
  have hG : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_pos Y).isUnit)
  have hh : (1 + Y * Yᴴ)⁻¹ = 1 - Y * G⁻¹ * Yᴴ := by
    apply Matrix.inv_eq_right_inv
    calc
      _ = 1 + Y * (1 - G * G⁻¹) * Yᴴ := by dsimp [G]; noncomm_ring
      _ = 1 := by rw [hG]; simp
  rw [hh]
  change _ = 1 - (1 - Y * G⁻¹ * Yᴴ)
  abel

lemma wt_frame (w : ι → ℝ) (Y : Matrix ι ι ℂ) :
    wt (Sum.elim w w) (graphProj (frame Y)) =
      (∑ i, w i) + wt w (1 + Yᴴ * Y)⁻¹ - wt w (1 + Y * Yᴴ)⁻¹ := by
  rw [graphProj, frame_gram]
  simp only [frame, conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_one,
    fromRows_mul, one_mul]
  simp [wt, Fintype.sum_sum_type, inv_push, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

set_option maxHeartbeats 700000 in
lemma trace_exchange (Y : Matrix ι ι ℂ) :
    trace (1 + Y * Yᴴ)⁻¹ = trace (1 + Yᴴ * Y)⁻¹ := by
  let G := 1 + Yᴴ * Y
  have hG : G⁻¹ * G = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_pos Y).isUnit)
  have htop : (1 + Y * Yᴴ)⁻¹ = 1 - Y * G⁻¹ * Yᴴ := by
    have h := inv_push Y
    change Y * G⁻¹ * Yᴴ = _ at h
    rw [h]
    abel
  have hpart : G⁻¹ * (Yᴴ * Y) = 1 - G⁻¹ := by
    change G⁻¹ * (1 + Yᴴ * Y) = 1 at hG
    rw [mul_add, mul_one] at hG
    exact eq_sub_of_add_eq' hG
  have ht : trace (Y * G⁻¹ * Yᴴ) = trace (G⁻¹ * (Yᴴ * Y)) :=
    (trace_mul_cycle _ _ _).trans (trace_mul_comm (Yᴴ * Y) G⁻¹)
  rw [htop, trace_sub, ht, hpart, trace_sub]
  change _ = trace G⁻¹
  abel

lemma proj_right {μ : Type*} [Fintype μ] (H : Matrix μ ι ℂ) (M : Matrix ι ι ℂ)
    (hM : IsUnit M) :
    graphProj (H * M) = graphProj H := by
  have hs : IsUnit Mᴴ := hM.star
  have h1 := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have h2 := (Matrix.isUnit_iff_isUnit_det _).mp hs
  have he : (H * M)ᴴ * (H * M) = Mᴴ * (Hᴴ * H) * M := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [graphProj, he, Matrix.mul_inv_rev, Matrix.mul_inv_rev Mᴴ (Hᴴ * H), conjTranspose_mul, graphProj]
  simp only [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ h1, Matrix.nonsing_inv_mul_cancel_left _ _ h2]

def ScaleProperty (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix (ι ⊕ ι) ι ℂ) (d w : ι ⊕ ι → ℝ),
    (∀ i, 0 < d i) → (∀ i j, w i < w j → d i ≤ d j) →
    (Hᴴ * H).PosDef → wt w (graphProj H) ≤ wt w (graphProj (rd d * H))

def diagClaim (b : ι → ℝ) (s : ℝ) (R : Matrix ι ι ℂ) : Prop :=
  let Y := rd b * R
  let w := fun i => b i ^ s
  wt w (1 + Y * Yᴴ)⁻¹ ≤ wt w (1 + Yᴴ * Y)⁻¹

lemma scale_frame (d : ι → ℝ) (Z : Matrix ι ι ℂ) :
    rd (Sum.elim d d) * frame Z = fromRows (rd d * Z) (rd d) := by
  ext (i | i) j <;> simp [rd, frame, diagonal_mul, one_apply, diagonal_apply]

lemma diag_positive (hscale : ScaleProperty ι) (b : ι → ℝ) (hb : ∀ i, 0 < b i)
    (s : ℝ) (hs : 0 ≤ s) (R : Matrix ι ι ℂ) (hR : R.IsHermitian) : diagClaim b s R := by
  let d := fun i => Real.sqrt (b i)
  let w := fun i => b i ^ s
  let Z := rd d * R * rd d
  let Y := rd b * R
  have hd (i) : 0 < d i := Real.sqrt_pos.2 (hb i)
  have hsq : rd d * rd d = rd b := by
    unfold rd
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hb i).le]
  have hM : IsUnit (rd d) := (Matrix.PosDef.diagonal (fun i => Complex.zero_lt_real.mpr (hd i))).isUnit
  have hZ : Zᴴ = Z := by
    simp only [Z, conjTranspose_mul, rd_star, hR.eq, Matrix.mul_assoc]
  have hmove : rd (Sum.elim d d) * frame Z = frame Y * rd d := by
    rw [scale_frame, frame, fromRows_mul, one_mul]
    congr 1
    change rd d * (rd d * R * rd d) = rd b * R * rd d
    simp only [← Matrix.mul_assoc, hsq]
  have hmono (i j : ι) (h : w i < w j) : d i ≤ d j := by
    apply Real.sqrt_le_sqrt
    by_contra! hn
    exact h.not_ge (Real.rpow_le_rpow (hb j).le hn.le hs)
  have hh := hscale (frame Z) (Sum.elim d d) (Sum.elim w w)
    (by intro i; cases i <;> apply hd)
    (by intro i j; cases i <;> cases j <;> apply hmono)
    (by rw [frame_gram]; exact gram_pos Z)
  rw [hmove, proj_right _ _ hM, wt_frame, wt_frame, hZ] at hh
  change wt w (1 + Y * Yᴴ)⁻¹ ≤ wt w (1 + Yᴴ * Y)⁻¹
  linarith

open Filter Topology

lemma gram_inv_cont {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f)
    (hu : ∀ t, IsUnit (f t)) : Continuous fun t => (f t)⁻¹ := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (continuousAt_matrix_inv (f t) ?_).comp hf.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (hu t)))

lemma diag_closed (hscale : ScaleProperty ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (s : ℝ) (hs : 0 ≤ s) (R : Matrix ι ι ℂ) (hR : R.IsHermitian) : diagClaim b s R := by
  let bt (t : ℝ) := fun i => b i + t
  let Y (t : ℝ) := rd (bt t) * R
  let w (t : ℝ) := fun i => bt t i ^ s
  have hY : Continuous Y := by unfold Y rd bt; fun_prop
  have hW : Continuous (fun t => rd (w t)) := by
    unfold rd w bt
    apply Continuous.matrix_diagonal
    exact continuous_pi fun i => Complex.continuous_ofReal.comp
      ((Real.continuous_rpow_const hs).comp (continuous_const.add continuous_id))
  have hL : Continuous (fun t => (1 + Y t * (Y t)ᴴ)⁻¹) :=
    gram_inv_cont (continuous_const.add (hY.mul hY.matrix_conjTranspose))
      (fun t => by simpa only [conjTranspose_conjTranspose] using (gram_pos (Y t)ᴴ).isUnit)
  have hR' : Continuous (fun t => (1 + (Y t)ᴴ * Y t)⁻¹) :=
    gram_inv_cont (continuous_const.add (hY.matrix_conjTranspose.mul hY)) (fun t => (gram_pos _).isUnit)
  have hcont {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) :
      Continuous (fun t => wt (w t) (f t)) := by
    simp_rw [← wt_trace]
    exact Complex.continuous_re.comp (hW.mul hf).matrix_trace
  have hh := le_of_tendsto_of_tendsto
    ((hcont hL).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0)))
    ((hcont hR').continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0)))
    (Filter.mem_of_superset self_mem_nhdsWithin (fun t (ht : 0 < t) =>
      diag_positive hscale (bt t) (fun i => add_pos_of_nonneg_of_pos (hb i) ht) s hs R hR))
  simpa only [w, Y, bt, add_zero, diagClaim] using hh

lemma conj_inv (u : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    (Unitary.conjStarAlgAut ℂ _ u A)⁻¹ = Unitary.conjStarAlgAut ℂ _ u A⁻¹ := by
  have h₁ : (u : Matrix ι ι ℂ)⁻¹ = (star u : unitary _) :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self u)
  have h₂ : ((star u : unitary _) : Matrix ι ι ℂ)⁻¹ = u :=
    Matrix.inv_eq_left_inv (Unitary.coe_mul_star_self u)
  change (((u : Matrix ι ι ℂ) * A * ((star u : unitary _) : Matrix ι ι ℂ))⁻¹ =
    (u : Matrix ι ι ℂ) * A⁻¹ * ((star u : unitary _) : Matrix ι ι ℂ))
  simp only [Matrix.mul_inv_rev, h₁, h₂, Matrix.mul_assoc]

lemma conj_trace (u : unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) :
    trace (Unitary.conjStarAlgAut ℂ _ u A) = trace A := by
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

lemma spectral_reduce (hscale : ScaleProperty ι) (B R : Matrix ι ι ℂ) (hB : B.PosSemidef)
    (hR : R.IsHermitian) (s : ℝ) (hs : 0 ≤ s) :
    (trace (hB.isHermitian.cfc (fun x => x ^ s) * (1 + B * R^2 * B)⁻¹)).re ≤
    (trace (hB.isHermitian.cfc (fun x => x ^ s) * (1 + R * B^2 * R)⁻¹)).re := by
  let u := hB.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ u
  let b := hB.isHermitian.eigenvalues
  let w := fun i => b i ^ s
  let M := e.symm R
  have hM : M.IsHermitian := by
    change star (e.symm R) = e.symm R
    rw [← map_star, hR.star_eq]
  have hMR : e M = R := e.apply_symm_apply R
  have hBB : e (rd b) = B := hB.isHermitian.spectral_theorem.symm
  have hWW : e (rd w) = hB.isHermitian.cfc (fun x => x ^ s) := rfl
  have htransfer (A : Matrix ι ι ℂ) :
      trace (e (rd w) * (e A)⁻¹) = trace (rd w * A⁻¹) := by
    rw [show (e A)⁻¹ = e A⁻¹ from conj_inv u A, ← map_mul]
    exact conj_trace u _
  have h₁ := htransfer (1 + rd b * M^2 * rd b)
  have h₂ := htransfer (1 + M * (rd b)^2 * M)
  simp only [map_add, map_one, map_mul, map_pow, hBB, hMR, hWW] at h₁ h₂
  rw [h₁, h₂, wt_trace, wt_trace]
  have h := diag_closed hscale b hB.eigenvalues_nonneg s hs M hM
  simpa only [diagClaim, w, pow_two, conjTranspose_mul, hM.eq, rd_star, Matrix.mul_assoc]
    using h

end MO279044

theorem OMA.solution : type_of% @OMA.S_mo_279044.main := by
  intro n B R hB hR s hs
  exact MO279044.spectral_reduce
    (fun H d w hd hw hH => MO279044.scale_le H d w hd hw hH) B R hB hR s hs
