import OMAStatements.S_mo_138244
import Mathlib

open OMA.S_mo_138244

namespace OMA.P_mo_138244

noncomputable def normal (q x y : ℝ) : Fin 4 → ℝ
  | 0 => x
  | 1 => q / 2 * (x + y)
  | 2 => y
  | 3 => q / 2 * (-x + y)

set_option maxHeartbeats 2000000 in
lemma domain (q s : ℝ) (hq : q ^ 2 = 2) (hq0 : 0 < q) (hs : s ^ 2 = 2 + 2 * q)
    (hs0 : 0 < s) (p : Fin 3 → ℝ) :
    inDirichlet q s p ↔
    |p 0| ≤ (q - 1) * s * p 2 ∧ |p 1| ≤ (q - 1) * s * p 2 ∧
    |p 0| + |p 1| ≤ q * ((q - 1) * s * p 2) := by
  let B := (q - 1) * s * p 2
  let A := 2 * (1 + q) * s
  have hA : 0 < A := by dsimp [A]; positivity
  have hp (k : Fin 4) :
      -minkInner p (mat3Vec (bolzaGen q s k) bolzaOrigin) - -minkInner p bolzaOrigin =
        A * (B - normal q (p 0) (p 1) k) := by
    fin_cases k <;>
      norm_num [minkInner, mat3Vec, mat3Mul, bolzaOrigin, bolzaGen, bolzaT, rot45, rot45Inv,
        A, B, normal] <;> grobner
  have hm (k : Fin 4) :
      -minkInner p (mat3Vec (bolzaGenInv q s k) bolzaOrigin) - -minkInner p bolzaOrigin =
        A * (B + normal q (p 0) (p 1) k) := by
    fin_cases k <;>
      norm_num [minkInner, mat3Vec, mat3Mul, bolzaOrigin, bolzaGenInv, bolzaTInv, rot45,
        rot45Inv, A, B, normal] <;> grobner
  have hd : inDirichlet q s p ↔ ∀ k, |normal q (p 0) (p 1) k| ≤ B := by
    unfold inDirichlet
    simp only [← sub_nonneg (b := -minkInner p bolzaOrigin), hp, hm,
      mul_nonneg_iff_of_pos_left hA, abs_le]
    constructor <;> intro h k <;> have hk := h k <;> constructor <;> linarith [hk.1, hk.2]
  have hscale (z : ℝ) : |q / 2 * z| ≤ B ↔ |z| ≤ q * B := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < q / 2)]
    have he : q / 2 * (q * B) = B := by grobner
    conv_lhs => rhs; rw [← he]
    exact mul_le_mul_iff_right₀ (by positivity)
  rw [hd]
  change (∀ k, |normal q (p 0) (p 1) k| ≤ B) ↔ _ ∧ _ ∧ _
  constructor
  · intro h
    have hsum := (hscale _).mp (h 1)
    have hdiff := (hscale _).mp (h 3)
    refine ⟨h 0, h 2, ?_⟩
    rcases le_total 0 (p 0) with hx | hx <;> rcases le_total 0 (p 1) with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; exact (abs_le.mp hsum).2
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; linarith [(abs_le.mp hdiff).1]
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; linarith [(abs_le.mp hdiff).2]
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; linarith [(abs_le.mp hsum).1]
  · rintro ⟨hx, hy, hxy⟩ k
    fin_cases k
    · exact hx
    · exact (hscale _).mpr ((abs_add_le _ _).trans hxy)
    · exact hy
    · exact (hscale _).mpr ((abs_add_le _ _).trans (by rwa [abs_neg]))

lemma corner (x y b c : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) (hxb : x ≤ b)
    (hc : 0 ≤ c) (hcb : c < b) (hxy : x + y ≤ b + c) :
    x^2 + y^2 ≤ b^2 + c^2 ∧ (x^2 + y^2 = b^2 + c^2 → x = b ∧ y = c) := by
  have h₁ : x^2 + y^2 ≤ b*x + c*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr hxb),
      mul_nonneg hy (sub_nonneg.mpr hxy)]
  have h₂ := mul_nonneg hc (sub_nonneg.mpr hxy)
  have h₃ := mul_nonneg (sub_nonneg.mpr hcb.le) (sub_nonneg.mpr hxb)
  refine ⟨by nlinarith, fun he => ?_⟩
  have hex : x = b := by
    by_contra hn
    nlinarith [mul_pos (sub_pos.mpr hcb) (sub_pos.mpr (lt_of_le_of_ne hxb hn))]
  exact ⟨hex, (sq_eq_sq₀ hy hc).mp (by rw [hex] at he; linarith)⟩

end OMA.P_mo_138244

open OMA.P_mo_138244

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_mo_138244.main := by
  intro q s hq hq0 hs hs0
  have hq1 : 1 < q := by nlinarith
  have hq2 : q < 2 := by nlinarith
  have hB (t : ℝ) (ht : 0 < t) : 0 < (q - 1) * s * t :=
    mul_pos (mul_pos (sub_pos.mpr hq1) hs0) ht
  have hbR : (q - 1) * s * (3 + 2*q) = (1+q)*s := by grobner
  have hcR : (q - 1) * ((1+q)*s) = s := by grobner
  have hbM : (q - 1) * s * (1+q) = s := by grobner
  have vertex (p : Fin 3 → ℝ) (h : isBolzaVertex q s p) : onH2 p ∧ inDirichlet q s p := by
    obtain ⟨ht, hxy⟩ := h
    constructor
    · refine ⟨?_, by rw [ht]; positivity⟩
      unfold minkInner
      have he₀ := sq_abs (p 0)
      have he₁ := sq_abs (p 1)
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx] at he₀ <;> rw [hy] at he₁ <;> grobner
    · rw [domain q s hq hq0 hs hs0, ht, hbR]
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rw [hx, hy] <;>
        have hh : q * ((1+q)*s) = (1+q)*s + s := by grobner
      all_goals rw [hh]; constructor <;> first | exact le_rfl | nlinarith [mul_nonneg hq0.le hs0.le] | exact ⟨by nlinarith [mul_nonneg hq0.le hs0.le], by linarith⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨vertex, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k u v
    fin_cases k <;> norm_num [minkInner, mat3Vec, mat3Mul, bolzaGen, bolzaT, rot45, rot45Inv] <;> grobner
  · intro k
    constructor <;> funext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      norm_num [mat3Mul, mat3Id, bolzaGen, bolzaGenInv, bolzaT, bolzaTInv, rot45, rot45Inv] <;> grobner
  · dsimp only
    clear vertex hbM hcR hbR hB hq1 hq2 hq0 hs0
    let E : Fin 3 → Fin 3 → ℝ :=
      ![![2*q+3, -2*q-2, -q*s-2*s], ![10*q+14, -6*q-9, -5*q*s-8*s],
        ![-5*q*s-6*s, 3*q*s+4*s, 12*q+17]]
    let F : Fin 3 → Fin 3 → ℝ :=
      ![![20*q+29, -8*q-12, -10*q*s-14*s], ![-8*q-12, 4*q+5, 4*q*s+6*s],
        ![-10*q*s-14*s, 4*q*s+6*s, 24*q+33]]
    let G : Fin 3 → Fin 3 → ℝ :=
      ![![-6*q-9, 2*q+2, 3*q*s+4*s], ![-10*q-14, 2*q+3, 5*q*s+6*s],
        ![-5*q*s-8*s, q*s+2*s, 12*q+17]]
    have hE : mat3Mul (bolzaGenInv q s 2) (bolzaGen q s 3) = E := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [E, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          mat3Mul, bolzaGen, bolzaGenInv, bolzaT, bolzaTInv, rot45, rot45Inv] <;> grobner
    have hF : mat3Mul (bolzaGenInv q s 0) (mat3Mul (bolzaGen q s 1) E) = F := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [E, F, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          mat3Mul, bolzaGen, bolzaGenInv, bolzaT, bolzaTInv, rot45, rot45Inv] <;> grobner
    have hG : mat3Mul (bolzaGen q s 2) (mat3Mul (bolzaGenInv q s 3) F) = G := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [F, G, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          mat3Mul, bolzaGen, bolzaGenInv, bolzaT, bolzaTInv, rot45, rot45Inv] <;> grobner
    rw [hE, hF, hG]
    clear hE hF hG
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
        mat3Mul, mat3Id, bolzaGen, bolzaGenInv, bolzaT, bolzaTInv, rot45, rot45Inv] <;> grobner
  · simp [isBolzaVertex, bolzaV0, abs_of_pos hs0, abs_of_pos (by positivity : 0 < (1+q)*s)]
  · have hx : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 0 = -((1+q)*s) := by
      norm_num [mat3Vec, bolzaGenInv, bolzaTInv, bolzaV0] <;> grobner
    have ht : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 2 = 3+2*q := by
      norm_num [mat3Vec, bolzaGenInv, bolzaTInv, bolzaV0] <;> grobner
    have hy : mat3Vec (bolzaGenInv q s 0) (bolzaV0 q s) 1 = s := by
      change 0 * ((1+q)*s) + 1 * s + 0 * (3+2*q) = s
      ring
    exact ⟨ht, Or.inl ⟨by rw [hx, abs_neg, abs_of_pos (by positivity)], by rw [hy, abs_of_pos hs0]⟩⟩
  · have hx : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 0 = -s := by
      norm_num [mat3Vec, mat3Mul, bolzaGenInv, bolzaTInv, rot45, rot45Inv, bolzaV0] <;> grobner
    have hy : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 1 = -((1+q)*s) := by
      norm_num [mat3Vec, mat3Mul, bolzaGenInv, bolzaTInv, rot45, rot45Inv, bolzaV0] <;> grobner
    have ht : mat3Vec (bolzaGenInv q s 1) (bolzaV0 q s) 2 = 3+2*q := by
      norm_num [mat3Vec, mat3Mul, bolzaGenInv, bolzaTInv, rot45, rot45Inv, bolzaV0] <;> grobner
    simp only [isBolzaVertex, hx, hy, ht, abs_neg, abs_of_pos hs0,
      abs_of_pos (by positivity : 0 < (1+q)*s), true_and, true_or, or_true]
  · intro p ⟨hp, ht⟩ hd
    rw [domain q s hq hq0 hs hs0] at hd
    let b := (q - 1) * s * p 2
    let c := (q - 1) * b
    have hb : 0 < b := hB _ ht
    have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr hq1.le) hb.le
    have hcb : c < b := by dsimp [c]; nlinarith [mul_pos (sub_pos.mpr hq2) hb]
    have hxy : |p 0| + |p 1| ≤ b+c := by change _ ≤ b+c at ⊢; dsimp [c]; nlinarith [hd.2.2]
    have ⟨hle, he⟩ :
        |p 0|^2 + |p 1|^2 ≤ b^2 + c^2 ∧
        (|p 0|^2 + |p 1|^2 = b^2 + c^2 →
          (|p 0| = b ∧ |p 1| = c) ∨ (|p 0| = c ∧ |p 1| = b)) := by
      rcases le_total |p 1| |p 0| with ho | ho
      · obtain ⟨h, e⟩ := corner _ _ _ _ (abs_nonneg _) ho hd.1 hc hcb hxy
        exact ⟨h, fun he => Or.inl (e he)⟩
      · obtain ⟨h, e⟩ := corner _ _ _ _ (abs_nonneg _) ho hd.2.1 hc hcb (by linarith)
        rw [add_comm (|p 0| ^ 2)]
        exact ⟨h, fun he => Or.inr ⟨(e he).2, (e he).1⟩⟩
    let R := 3 + 2*q
    have hR : 0 < R := by dsimp [R]; positivity
    have hpoly : R^2 * (b^2+c^2) = (R^2-1)*(p 2)^2 := by dsimp [R, c, b]; grobner
    have hsq : |p 0|^2 + |p 1|^2 = (p 2)^2-1 := by
      rw [sq_abs, sq_abs]
      unfold minkInner at hp
      nlinarith
    have hle' := mul_le_mul_of_nonneg_left hle (sq_nonneg R)
    have hbound : p 2 ≤ R := (sq_le_sq₀ ht.le hR.le).mp (by rw [hsq, hpoly] at hle'; nlinarith)
    have horigin : -minkInner p bolzaOrigin = p 2 := by simp [minkInner, bolzaOrigin]
    rw [horigin]
    refine ⟨hbound, ?_, fun hv => hv.1⟩
    intro htime
    have hb' : b = (1+q)*s := by dsimp [b]; rw [htime, hbR]
    have hc' : c = s := by dsimp [c]; rw [hb', hcR]
    have heq : |p 0|^2 + |p 1|^2 = b^2+c^2 := by rw [hsq, htime, hb', hc']; grobner
    exact ⟨htime, by simpa only [hb', hc'] using he heq⟩
  · have hm0 : inDirichlet q s (bolzaM0 q s) := by
      rw [domain q s hq hq0 hs hs0]
      simp [bolzaM0, abs_of_pos hs0, hbM, hs0.le, show s ≤ q*s by nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) hs0.le]]
    have hm2 : inDirichlet q s (bolzaM2 q s) := by
      rw [domain q s hq hq0 hs hs0]
      simp [bolzaM2, abs_of_pos hs0, hbM, hs0.le, show s ≤ q*s by nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) hs0.le]]
    refine ⟨⟨?_, by simp [bolzaM0]; positivity⟩, hm0,
      ⟨?_, by simp [bolzaM2]; positivity⟩, hm2, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [minkInner, bolzaM0, bolzaM2, bolzaOrigin, bolzaV0] <;> grobner
