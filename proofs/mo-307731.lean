import OMAStatements.S_mo_307731
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open scoped ContDiff
open OMA.S_mo_307731
namespace TraceBall

open MeasureTheory Metric
variable {n m : ℕ} {R p K a : ℝ}

lemma divergence (H : BallFacts n m R p K a) (hp : 1 ≤ p)
    (v : E n → ℝ) (hv : ContDiff ℝ ∞ v) (j : ℕ) (hj : j ≤ m) :
    surf R p v [] j ≤ n * R⁻¹ * bulk R p v j + p * (bulk R p v j + bulk R p v (j+1)) := by
  obtain ⟨d, hi, hd, he⟩ := H.gauss v hv j hj
  rw [he]
  apply add_le_add_right
  have h1 := H.volumeInt v hv j
  have h2 := H.volumeInt v hv (j+1)
  unfold bulk
  rw [← integral_add h1 h2, ← integral_const_mul]
  apply integral_mono_ae hi ((h1.add h2).const_mul _)
  filter_upwards [hd] with x hx
  refine hx.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  simp only [Pi.add_apply]
  have hA := norm_nonneg (iteratedFDeriv ℝ j v x)
  have hB := norm_nonneg (iteratedFDeriv ℝ (j+1) v x)
  generalize ‖iteratedFDeriv ℝ j v x‖ = A at hA ⊢
  generalize ‖iteratedFDeriv ℝ (j+1) v x‖ = B at hB ⊢
  have hq : 0 ≤ p - 1 := by linarith
  rcases le_total B A with h|h
  · calc
      _ ≤ A ^ (p-1) * A := mul_le_mul_of_nonneg_left h (by positivity)
      _ = A ^ p := by rw [← Real.rpow_add_one' hA (by linarith), sub_add_cancel]
      _ ≤ A ^ p + B ^ p := le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ B ^ (p-1) * B := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hA h hq) hB
      _ = B ^ p := by rw [← Real.rpow_add_one' hB (by linarith), sub_add_cancel]
      _ ≤ A ^ p + B ^ p := le_add_of_nonneg_left (by positivity)

lemma onSphere (hR : 0 < R) (x : sphere (0 : E n) 1) :
    ‖R • (x : E n)‖ = R := by
  have hx : ‖(x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hx, mul_one]

lemma tangent (H : BallFacts n m R p K a) (hR : 0 < R) (hp : 1 ≤ p)
    (v : E n → ℝ) (hv : ContDiff ℝ ∞ v) (w : Word n) (i j : Fin n) :
    surf R p v ((i,j)::w) 0 ≤ surf R p v w 1 := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ R ^ (n-1))
  refine integral_mono (H.boundaryInt v hv _ _) (H.boundaryInt v hv _ _) fun x => ?_
  apply Real.rpow_le_rpow (norm_nonneg _) _ (by linarith)
  simpa using H.leibniz v hv w i j 0 (Nat.zero_le _) _ (onSphere hR x)

lemma product (H : BallFacts n m R p K a) (hR : 0 < R) (hp : 1 ≤ p)
    (v : E n → ℝ) (hv : ContDiff ℝ ∞ v) (w : Word n) (i j : Fin n) (l : ℕ)
    (hl : l ≤ m) : surf R p v ((i,j)::w) l ≤
      K * (surf R p v w (l+1) + R⁻¹ ^ p * surf R p v w l) := by
  have h1 := H.boundaryInt v hv w (l+1)
  have h2 := H.boundaryInt v hv w l
  unfold surf
  rw [mul_left_comm (R⁻¹ ^ p) (R ^ (n-1)), ← mul_add,
    mul_left_comm K (R ^ (n-1)), ← integral_const_mul (R⁻¹ ^ p),
    ← integral_add h1 (h2.const_mul _), ← integral_const_mul K]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ R ^ (n-1))
  refine integral_mono (H.boundaryInt v hv _ _) ((h1.add (h2.const_mul _)).const_mul _)
    fun x => ?_
  let A := ‖iteratedFDeriv ℝ (l+1) (act R v w) (R • (x : E n))‖
  let B := R⁻¹ * ‖iteratedFDeriv ℝ l (act R v w) (R • (x : E n))‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : A + l * B ≤ ((m : ℝ)+1) * max A B := by
    rw [add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (le_max_left _ _) (mul_le_mul (by exact_mod_cast hl)
      (le_max_right _ _) hB (by positivity))
  refine (Real.rpow_le_rpow (norm_nonneg _)
    ((H.leibniz v hv w i j l hl _ (onSphere hR x)).trans hm) (by linarith : 0 ≤ p)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul H.coeff ?_ (by positivity) ((by positivity : 0 ≤ ((m:ℝ)+1)^p).trans H.coeff)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  change (max A B) ^ p ≤ A ^ p + B ^ p
  rcases le_total A B with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

lemma expFlux (H : BallFacts n m R p K a) (hR : 0 < R) (i : Fin n) :
    let v := fun x : E n => Real.exp (x i)
    ContDiff ℝ ∞ v ∧ 0 < bulk R p v 0 ∧ (∀ j, bulk R p v j = bulk R p v 0) ∧
    p * bulk R p v 0 ≤ surf R p v [] 0 := by
  obtain ⟨hv, hb, he, hi, hf⟩ := H.exponential i
  refine ⟨hv, hb, he, ?_⟩
  rw [hf]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ R ^ (n-1))
  refine integral_mono hi (H.boundaryInt _ hv [] 0) fun x => ?_
  apply mul_le_of_le_one_right (by positivity)
  have hx : ‖(x : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  exact (le_abs_self _).trans ((PiLp.norm_apply_le (x : E n) i).trans hx.le)

lemma tower {n m : ℕ} {R p K a b : ℝ} (hR : 0 < R) (hp : 1 ≤ p)
    (hK : 1 ≤ K) (H : BallFacts n m R p K a)
    {v : E n → ℝ} (hv : ContDiff ℝ ∞ v) (hb : 0 ≤ b)
    (hi : ∀ j ≤ m + 1, bulk R p v j ≤ b)
    (w : Word n) (j : ℕ) (hd : w.length + j ≤ m) :
    surf R p v w j ≤ (2*K*max 1 (R⁻¹ ^ p))^w.length *
      ((n + 2*p) * max 1 R⁻¹ * b) := by
  have hK' : 0 < K := by linarith
  have hp' : 0 < p := by linarith
  let t := max 1 (R⁻¹ ^ p)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : R⁻¹ ^ p ≤ t := le_max_right _ _
  have ht0 : 0 < t := by linarith
  induction w generalizing j with
  | nil =>
    simp only [List.length_nil, pow_zero, one_mul]
    apply (divergence H hp v hv j (by simpa using hd)).trans
    calc
      _ ≤ (n : ℝ) * max 1 R⁻¹ * b + p * (b+b) := by
        simp only [List.length_nil, zero_add] at hd
        exact add_le_add
          ((mul_le_mul_of_nonneg_left (hi j (by omega)) (by positivity : 0 ≤ (n : ℝ)*R⁻¹)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 R⁻¹)
              (Nat.cast_nonneg n)) hb))
          (mul_le_mul_of_nonneg_left (add_le_add (hi j (by omega)) (hi (j+1) (by omega))) hp'.le)
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left 1 R⁻¹)
          (mul_nonneg hp'.le hb)]
  | cons z w ih =>
    obtain ⟨i,l⟩ := z
    rw [List.length_cons, pow_succ, mul_right_comm]
    simp only [List.length_cons] at hd
    let B := (2*K*t)^w.length * ((n + 2*p) * max 1 R⁻¹ * b)
    have hB : 0 ≤ B := by unfold B; positivity
    change _ ≤ B * (2*K*t)
    have hj : surf R p v w (j+1) ≤ B := ih _ (by omega)
    by_cases h : j = 0
    · subst j
      exact ((TraceBall.tangent H hR hp v hv w i l).trans hj).trans
        (le_mul_of_one_le_right hB (by nlinarith))
    apply (product H hR hp v hv w i l j (by omega)).trans
    calc
      _ ≤ K * (B + t * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hj
          ((mul_le_mul_of_nonneg_left (ih j (by omega)) (by positivity : 0 ≤ R⁻¹ ^ p)).trans
            (mul_le_mul_of_nonneg_right ht' hB))) hK'.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hB ht) hK'.le]

end TraceBall

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_307731.main := by
  intro n m k p K a hn hdim horder hp hK ha ha' R hR H
  have hp' : 0 < p := by linarith
  have hK' : 0 < K := by linarith
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let i : Fin n := ⟨0, by omega⟩
  constructor
  · intro v hv b hb hin
    have hbulk : ∀ j ≤ m+1, bulk R p v j ≤ b := fun j hj => hin j (by omega)
    intro w hw
    let t := max 1 (R⁻¹ ^ p)
    let r := max 1 R⁻¹
    have ht : 1 ≤ t := le_max_left _ _
    have ht0 : 0 < t := by linarith
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h2 : 1 ≤ 2*K := by linarith
    have hs : ∃ d : ℕ, d ≤ m ∧ d ≤ m - 1 ∧ surf R p v w 0 ≤
        (2*K*t)^d * ((n+2*p)*r*b) := by
      cases w with
      | nil => exact ⟨0, Nat.zero_le _, Nat.zero_le _,
          TraceBall.tower hR hp hK H hv hb hbulk [] 0 (by simp)⟩
      | cons z w =>
        obtain ⟨x, y⟩ := z
        simp only [List.length_cons] at hw
        exact ⟨w.length, by omega, by omega,
          (TraceBall.tangent H hR hp v hv w x y).trans
            (TraceBall.tower hR hp hK H hv hb hbulk w 1 hw)⟩
    obtain ⟨d, hd, hd', hs⟩ := hs
    apply hs.trans
    rw [mul_pow]
    calc
      _ ≤ (2*K)^m * t^(m-1) * ((n+2*p)*r*b) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ h2 hd)
          (pow_le_pow_right₀ ht hd') (by positivity) (by positivity)) (by positivity)
      _ = _ := by unfold scale t r; ring
  · intro C hC
    by_cases h : 1 ≤ R
    · have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
      have hi' : R⁻¹ ^ p ≤ 1 := Real.rpow_le_one (by positivity) hi hp'.le
      rw [scale, max_eq_left hi, max_eq_left hi', one_pow, one_mul, mul_one]
      obtain ⟨hv, hb, he, hl⟩ := TraceBall.expFlux H hR i
      have hh := hC (fun x => Real.exp (x i)) hv _ hb.le
        (fun l _ => (he l).le) [] (by simp)
      exact (ha'.trans hp).trans (le_of_mul_le_mul_right (hl.trans hh) hb)
    · have hr : R ≤ 1 := le_of_not_ge h
      have hi : 1 ≤ R⁻¹ := one_le_inv₀ hR |>.mpr hr
      have hi' : 1 ≤ R⁻¹ ^ p := Real.one_le_rpow hi hp'.le
      rw [scale, max_eq_right hi, max_eq_right hi']
      cases m with
      | zero =>
        obtain ⟨hb, he, hl⟩ := H.constant
        have hh := hC (fun _ => 1) contDiff_const _ hb.le
          (fun l _ => he l) [] (by simp)
        rw [hl] at hh
        rw [Nat.zero_sub, pow_zero, mul_one]
        exact (mul_le_mul_of_nonneg_right (ha'.trans hn') (by positivity)).trans
          (le_of_mul_le_mul_right hh hb)
      | succ l =>
        let j : Fin n := ⟨1, by omega⟩
        have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
        obtain ⟨hv, hb, he, hvol⟩ := H.coordinate i hr
        let v := fun x : E n => x i
        obtain ⟨r,hrot⟩ := H.rotate i j hij l
        have hh := hC v hv _ hb.le (fun s _ => he s)
          (List.replicate (l+1) (i,j)) (by simp)
        have hs : R⁻¹ * R ^ n = R ^ (n-1) := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
          rw [hq, Nat.succ_sub_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
        apply le_of_mul_le_mul_right _ hb
        apply le_trans _ hh
        unfold surf
        change _ ≤ R ^ (n-1) * ∫ x : sphere (0 : E n) 1,
          ‖iteratedFDeriv ℝ 0 (act R (fun y : E n => y i) (List.replicate (l+1) (i,j)))
            (R • (x : E n))‖ ^ p ∂(volume : Measure (E n)).toSphere
        simp_rw [norm_iteratedFDeriv_zero, hrot, Real.mul_rpow (by positivity : 0 ≤ R⁻¹ ^ l)
          (abs_nonneg _), integral_const_mul, ← Real.rpow_natCast_mul (by positivity : 0 ≤ R⁻¹)]
        rw [mul_comm (l : ℝ) p, Real.rpow_mul_natCast (by positivity : 0 ≤ R⁻¹)]
        rw [hvol, Nat.succ_sub_one]
        calc
          _ = R ^ (n-1) * ((R⁻¹ ^ p)^l * (a * volume.real (ball (0 : E n) 1))) := by
            rw [← hs]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (H.moment r) (by positivity)) (by positivity)



