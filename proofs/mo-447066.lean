import OMAStatements.S_mo_447066
import Mathlib

lemma oma_sm (c : ℕ → ℝ) (h0 : ∀ k, 0 < c k) (h1 : ∀ k : ℕ, c k * (2*k+2 : ℝ)^k ≤ 1) (j : ℕ) (R : ℝ)
    (hR : 0 ≤ R) : Summable fun k : ℕ => c k * (2*k : ℝ)^j * R^(2*k) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (mul_nonneg (h0 k).le (by positivity)) (by positivity))
    (fun k => ?_) ((Real.summable_pow_div_factorial (Real.exp 2 * R^2)).mul_left (j.factorial : ℝ))
  have a : c k ≤ 1 / k.factorial := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (h0 k).le) (h1 k)
    exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (show k ≤ 2*k+2 by omega) k)
  have b : (2*k : ℝ)^j ≤ Real.exp 2 ^ k * j.factorial := by
    have := Real.pow_div_factorial_le_exp (2*k : ℝ) (by positivity) j
    rw [div_le_iff₀ (by positivity)] at this
    rwa [← Real.exp_nat_mul, mul_comm (k:ℝ) 2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) (by positivity)).trans
    (le_of_eq ?_)
  rw [mul_pow, pow_mul]; ring

lemma oma_key (c : ℕ → ℝ) (h0 : ∀ k, 0 < c k) (h1 : ∀ k : ℕ, c k * (2*k+2 : ℝ)^k ≤ 1) (j k : ℕ) (y q : ℝ)
    (hy : 0 ≤ y) (hq : 1 ≤ q) (hyq : y ≤ q) :
    c k * (2*k : ℝ)^j * y^k ≤ (2*q)^j * (c k * y^k) + (2*k : ℝ)^j * (1/2)^k := by
  have hc := (h0 k).le
  have e : c k * (2*k : ℝ)^j * y^k = (2*k : ℝ)^j * (c k * y^k) := by ring
  rw [e]
  rcases le_or_gt (k:ℝ) q with hk | hk
  · have : (2*k : ℝ)^j ≤ (2*q)^j := pow_le_pow_left₀ (by positivity) (by linarith) j
    exact (mul_le_mul_of_nonneg_right this (mul_nonneg hc (pow_nonneg hy k))).trans
      (le_add_of_nonneg_right (by positivity))
  · have a : c k * y^k ≤ (1/2)^k := by
      rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_assoc, ← mul_pow]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) k) hc) (h1 k)
    exact (mul_le_mul_of_nonneg_left a (by positivity)).trans
      (le_add_of_nonneg_left (mul_nonneg (pow_nonneg (by linarith) _) (mul_nonneg hc (pow_nonneg hy k))))

lemma oma_weight (c : ℕ → ℝ) (h0 : ∀ k, 0 < c k) (h1 : ∀ k : ℕ, c k * (2*k+2 : ℝ)^k ≤ 1) :
    ∃ D : ℕ → ℝ → ℝ, (∀ j x, HasDerivAt (D j) (D (j+1) x) x) ∧
      (∀ j, ∃ A, ∀ x, |D j x| ≤ A * (1+x^2)^j * D 0 x) ∧ (∀ x, HasSum (fun k => c k * x^(2*k)) (D 0 x)) := by
  let F : ℕ → ℕ → ℝ → ℝ := fun j k x => c k * ((2*k).descFactorial j : ℝ) * x^(2*k-j)
  let D : ℕ → ℝ → ℝ := fun j x => ∑' k, F j k x
  have hb0 : ∀ j k y, ‖F j k y‖ ≤ c k * (2*k : ℝ)^j * |y|^(2*k-j) := fun j k y => by
    have hd : ((2*k).descFactorial j : ℝ) ≤ (2*k : ℝ)^j := by exact_mod_cast Nat.descFactorial_le_pow (2*k) j
    show ‖c k * ((2*k).descFactorial j : ℝ) * y^(2*k-j)‖ ≤ _
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (h0 k).le, Real.norm_natCast, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (h0 k).le) (by positivity)
  have hb : ∀ j k (y R : ℝ), |y| ≤ R → 1 ≤ R → ‖F j k y‖ ≤ c k * (2*k : ℝ)^j * R^(2*k) := fun j k y R hy hR =>
    (hb0 j k y).trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hy _).trans
      (pow_le_pow_right₀ hR (Nat.sub_le _ _))) (mul_nonneg (h0 k).le (by positivity)))
  have hs : ∀ j x, Summable fun k => F j k x := fun j x =>
    Summable.of_norm_bounded (oma_sm c h0 h1 j (|x|+1) (by positivity))
      fun k => hb j k x _ (by linarith) (by linarith [abs_nonneg x])
  have h00 : ∀ x, HasSum (fun k => c k * x^(2*k)) (D 0 x) := fun x => by
    have e : D 0 x = ∑' k, c k * x^(2*k) := tsum_congr fun k => by simp [F]
    have s : Summable fun k => c k * x^(2*k) := (hs 0 x).congr fun k => by simp [F]
    rw [e]; exact s.hasSum
  refine ⟨D, fun j x => ?_, fun j => ?_, h00⟩
  · have hR : (1:ℝ) ≤ |x|+1 := by linarith [abs_nonneg x]
    have hx : x ∈ Metric.ball (0:ℝ) (|x|+1) := by simp
    refine hasDerivAt_tsum_of_isPreconnected (oma_sm c h0 h1 (j+1) (|x|+1) (by positivity)) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (fun k y _ => ?_) (fun k y hy => hb (j+1) k y _ ?_ hR) hx (hs j x) hx
    · refine ((hasDerivAt_pow (2*k-j) y).const_mul (c k * ((2*k).descFactorial j : ℝ))).congr_deriv ?_
      show _ = c k * ((2*k).descFactorial (j+1) : ℝ) * y^(2*k-(j+1))
      rw [Nat.descFactorial_succ, Nat.sub_sub, Nat.cast_mul]; ring
    · rw [mem_ball_zero_iff, Real.norm_eq_abs] at hy; exact hy.le
  · have he : Summable fun k : ℕ => (2*k : ℝ)^j * (1/2)^k := by
      simp only [mul_pow, mul_assoc]
      exact (summable_pow_mul_geometric_of_norm_lt_one j (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left _
    have hc : Summable c := by simpa using oma_sm c h0 h1 0 1 zero_le_one
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = (2:ℝ)^j * (∑' k, c k) + 2 * ∑' k : ℕ, (2*k : ℝ)^j * (1/2)^k := ⟨_, rfl⟩
    have hZ0 : 0 ≤ Z := hZ ▸ add_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun k => (h0 k).le))
      (mul_nonneg zero_le_two (tsum_nonneg fun k => by positivity))
    refine ⟨2^j + Z / c 0, fun x => ?_⟩
    have hle : ‖D j x‖ ≤ (2*(1+x^2))^j * D 0 x + Z := by
      rw [hZ]
      refine tsum_of_norm_bounded (((h00 x).mul_left _).add
        ((hc.hasSum.mul_left _).add (he.hasSum.mul_left _))) fun k => ?_
      have a := oma_key c h0 h1 j k (x^2) (1+x^2) (sq_nonneg x) (by nlinarith) (by linarith)
      have b := oma_key c h0 h1 j k 1 1 zero_le_one le_rfl le_rfl
      rw [← pow_mul] at a
      simp only [one_pow, mul_one] at b
      have p : |x|^(2*k-j) ≤ 1 + x^(2*k) := by
        rw [← (even_two_mul k).pow_abs x]
        rcases le_total |x| 1 with hx | hx
        · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ hx (Nat.sub_le _ _)).trans (le_add_of_nonneg_left zero_le_one)
      have t := (hb0 j k x).trans (mul_le_mul_of_nonneg_left p (mul_nonneg (h0 k).le (by positivity)))
      rw [mul_add, mul_one] at t
      linarith
    have w0 : c 0 ≤ D 0 x := by
      simpa using le_hasSum (h00 x) 0 (fun k _ => mul_nonneg (h0 k).le ((even_two_mul k).pow_nonneg x))
    have z : Z ≤ Z / c 0 * ((1+x^2)^j * D 0 x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (h0 0)]
      exact mul_le_mul_of_nonneg_left (w0.trans (le_mul_of_one_le_left ((h0 0).le.trans w0)
        (one_le_pow₀ (by nlinarith)))) hZ0
    rw [Real.norm_eq_abs, mul_pow] at hle
    calc |D j x| ≤ 2^j * (1+x^2)^j * D 0 x + Z := hle
      _ ≤ 2^j * (1+x^2)^j * D 0 x + Z / c 0 * ((1+x^2)^j * D 0 x) := by linarith
      _ = _ := by ring

lemma oma_poly (r : ℕ → ℝ → ℝ) (hr : ∀ j, ∃ A, ∀ x, |r j x| ≤ A * (1+x^2)^j)
    (hd : ∀ j x, HasDerivAt (r j) (r (j+1) x - r j x * r 1 x) x) (P : MvPolynomial ℕ ℝ) :
    (∃ A p, ∀ x, |MvPolynomial.eval (fun j => r j x) P| ≤ A * (1+x^2)^p) ∧ ∃ Q, ∀ x, HasDerivAt
      (fun x => MvPolynomial.eval (fun j => r j x) P) (MvPolynomial.eval (fun j => r j x) Q) x := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨⟨|a|, 0, fun x => by simp⟩, 0, fun x => by
      simp only [MvPolynomial.eval_C, map_zero]; exact hasDerivAt_const x a⟩
  | add p q hp hq =>
    obtain ⟨⟨A, a, hA⟩, P', hP⟩ := hp
    obtain ⟨⟨B, b, hB⟩, Q', hQ⟩ := hq
    refine ⟨⟨|A|+|B|, a+b, fun x => ?_⟩, P'+Q', fun x => by
      simp only [map_add]; exact (hP x).add (hQ x)⟩
    have h1 : (1:ℝ) ≤ 1+x^2 := by nlinarith
    rw [map_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hA x).trans ?_) ((hB x).trans ?_))
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (by omega)) (by positivity) (abs_nonneg _)
    · exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (by omega)) (by positivity) (abs_nonneg _)
  | mul_X p n hp =>
    obtain ⟨⟨A, a, hA⟩, P', hP⟩ := hp
    obtain ⟨B, hB⟩ := hr n
    refine ⟨⟨A*B, a+n, fun x => ?_⟩, P' * MvPolynomial.X n + p * (MvPolynomial.X (n+1) -
      MvPolynomial.X n * MvPolynomial.X 1), fun x => by
        simp only [map_add, map_mul, map_sub, MvPolynomial.eval_X]; exact (hP x).mul (hd n x)⟩
    rw [map_mul, MvPolynomial.eval_X, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (hA x) (hB x) (abs_nonneg _) ((abs_nonneg _).trans (hA x))

theorem OMA.solution : type_of% @OMA.S_mo_447066.main := by
  intro h
  let S : ℕ → ℕ → ℝ := fun a m => SchwartzMap.seminorm ℝ a m h
  have hSn : ∀ a m, 0 ≤ S a m := fun a m => apply_nonneg (SchwartzMap.seminorm ℝ a m) h
  have hS : ∀ (p m : ℕ) (x : ℝ), (1+x^2)^p * ‖iteratedDeriv m h x‖ ≤ 2^p * (S 0 m + S (2*p) m) := by
    intro p m x
    have a := SchwartzMap.le_seminorm' ℝ 0 m h x
    have b := SchwartzMap.le_seminorm' ℝ (2*p) m h x
    rw [pow_zero, one_mul] at a
    rw [(even_two_mul p).pow_abs, pow_mul] at b
    have e : (1+x^2)^p ≤ 2^p * (1 + (x^2)^p) := by
      have := add_pow_le zero_le_one (sq_nonneg x) p
      rw [one_pow] at this
      exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) (by positivity))
    refine (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans ?_
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add a b) (by positivity)
  let M : ℕ → ℝ := fun k => 4^k * ∑ m ∈ Finset.range (k+1), (S 0 m + S (4*k) m)
  have hM0 : ∀ k, 0 ≤ M k := fun k =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => add_nonneg (hSn _ _) (hSn _ _))
  let c : ℕ → ℝ := fun k => 1 / ((2*k+2 : ℝ)^k * (1 + M k))
  have h0 : ∀ k, 0 < c k := fun k => by
    have := hM0 k
    exact div_pos one_pos (mul_pos (by positivity) (by linarith))
  have h1 : ∀ k : ℕ, c k * (2*k+2 : ℝ)^k ≤ 1 := fun k => by
    have := hM0 k
    show 1 / ((2*k+2 : ℝ)^k * (1 + M k)) * (2*k+2 : ℝ)^k ≤ 1
    rw [div_mul_eq_mul_div, one_mul, div_le_one (mul_pos (by positivity) (by linarith))]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hcS : ∀ k : ℕ, c k * (1 + M k) ≤ (1/2)^k := fun k => by
    have := hM0 k
    have e : c k * (1 + M k) = 1 / (2*k+2 : ℝ)^k := by
      show 1 / ((2*k+2 : ℝ)^k * (1 + M k)) * (1 + M k) = _
      rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (by linarith : (1 + M k) ≠ 0), mul_one, one_div]
    rw [e, div_pow, one_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) k)
  have hcM : ∀ k, c k * M k ≤ (1/2)^k := fun k =>
    (mul_le_mul_of_nonneg_left (by linarith) (h0 k).le).trans (hcS k)
  have hc2 : ∀ k, c k ≤ (1/2)^k := fun k =>
    (le_mul_of_one_le_right (h0 k).le (by linarith [hM0 k])).trans (hcS k)
  obtain ⟨D, hD, hB, hW⟩ := oma_weight c h0 h1
  have wpos : ∀ x, 0 < D 0 x := fun x => (h0 0).trans_le (by
    simpa using le_hasSum (hW x) 0 (fun k _ => mul_nonneg (h0 k).le ((even_two_mul k).pow_nonneg x)))
  have hiter : ∀ m, iteratedDeriv m (D 0) = D m := fun m => by
    induction m with
    | zero => exact iteratedDeriv_zero
    | succ m ih => rw [iteratedDeriv_succ, ih]; exact funext fun x => (hD m x).deriv
  have sw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (D 0) :=
    contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ x => by
      rw [hiter]; exact (hD m x).differentiableAt
  have h01 : ∀ x, HasDerivAt (D 0) (D 1 x) x := hD 0
  have hr : ∀ j, ∃ A, ∀ x, |D j x / D 0 x| ≤ A * (1+x^2)^j := fun j => by
    obtain ⟨A, hA⟩ := hB j
    exact ⟨A, fun x => by rw [abs_div, abs_of_pos (wpos x), div_le_iff₀ (wpos x)]; exact hA x⟩
  have hd : ∀ j x, HasDerivAt (fun y => D j y / D 0 y)
      (D (j+1) x / D 0 x - D j x / D 0 x * (D 1 x / D 0 x)) x := fun j x =>
    ((hD j x).div (h01 x) (wpos x).ne').congr_deriv (by
      have := (wpos x).ne'
      field_simp <;> ring)
  have hv : ∀ x, HasDerivAt (fun y => (D 0 y)⁻¹) ((D 0 x)⁻¹ * -(D 1 x / D 0 x)) x := fun x =>
    ((h01 x).inv (wpos x).ne').congr_deriv (by ring)
  have hQ : ∀ n, ∃ Q, iteratedDeriv n (fun y => (D 0 y)⁻¹) =
      fun x => (D 0 x)⁻¹ * MvPolynomial.eval (fun j => D j x / D 0 x) Q := fun n => by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨Q, ih⟩ := ih
      obtain ⟨-, Q', hQ'⟩ := oma_poly (fun j x => D j x / D 0 x) hr hd Q
      refine ⟨Q' - MvPolynomial.X 1 * Q, ?_⟩
      rw [iteratedDeriv_succ, ih]
      funext x
      exact (((hv x).mul (hQ' x)).congr_deriv (by
        simp only [map_sub, map_mul, MvPolynomial.eval_X]; ring)).deriv
  have sv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (D 0 y)⁻¹) :=
    contDiff_of_differentiable_iteratedDeriv (n := ⊤) fun m _ x => by
      obtain ⟨Q, e⟩ := hQ m
      obtain ⟨-, Q', hQ'⟩ := oma_poly (fun j x => D j x / D 0 x) hr hd Q
      rw [e]; exact ((hv x).mul (hQ' x)).differentiableAt
  have gdec : ∀ k n : ℕ, ∃ B, ∀ x : ℝ, ‖x‖^k * ‖iteratedDeriv n (fun y => (D 0 y)⁻¹) x‖ ≤ B := by
    intro k n
    obtain ⟨Q, e⟩ := hQ n
    obtain ⟨⟨A, p, hA⟩, -⟩ := oma_poly (fun j x => D j x / D 0 x) hr hd Q
    have hm : 0 < min (c 0) (c (k+p+1)) := lt_min (h0 _) (h0 _)
    refine ⟨|A| * (2^(k+p+1) / min (c 0) (c (k+p+1))), fun x => ?_⟩
    have hq : (1:ℝ) ≤ 1+x^2 := by nlinarith
    have low : min (c 0) (c (k+p+1)) * (1 + (x^2)^(k+p+1)) ≤ D 0 x := by
      have s := sum_le_hasSum {0, k+p+1}
        (fun i _ => mul_nonneg (h0 i).le ((even_two_mul i).pow_nonneg x)) (hW x)
      rw [Finset.sum_pair (show (0:ℕ) ≠ k+p+1 by omega), Nat.mul_zero, pow_zero, mul_one, pow_mul] at s
      rw [mul_add, mul_one]
      exact (add_le_add (min_le_left _ _)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))).trans s
    have e1 : (1+x^2)^(k+p) ≤ 2^(k+p+1) / min (c 0) (c (k+p+1)) * D 0 x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      have a := add_pow_le zero_le_one (sq_nonneg x) (k+p+1)
      rw [one_pow] at a
      have b : (1+x^2)^(k+p) ≤ 2^(k+p+1) * (1 + (x^2)^(k+p+1)) :=
        (pow_le_pow_right₀ hq (Nat.le_succ _)).trans (a.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)) (by positivity)))
      refine (mul_le_mul_of_nonneg_right b hm.le).trans ?_
      rw [mul_assoc, mul_comm (1 + (x^2)^(k+p+1))]
      exact mul_le_mul_of_nonneg_left low (by positivity)
    have ax : ‖x‖ ≤ 1+x^2 := by
      rw [Real.norm_eq_abs]; nlinarith [sq_abs x, sq_nonneg (|x|-1)]
    have iw : 0 ≤ (D 0 x)⁻¹ := inv_nonneg.2 (wpos x).le
    rw [e]
    simp only [norm_mul, norm_inv, Real.norm_of_nonneg (wpos x).le]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ax k) (mul_le_mul_of_nonneg_left
      ((hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) iw)
      (mul_nonneg iw (abs_nonneg _)) (by positivity)).trans ?_
    have r : (1+x^2)^k * ((D 0 x)⁻¹ * (|A| * (1+x^2)^p)) = |A| * (1+x^2)^(k+p) / D 0 x := by
      rw [pow_add]; ring
    rw [r, div_le_iff₀ (wpos x), mul_assoc]
    exact mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
  have key2 : ∀ N m : ℕ, ∃ B, ∀ x : ℝ, (1+x^2)^N * ‖iteratedDeriv m h x‖ * D 0 x ≤ B := by
    intro N m
    refine ⟨2 * (2^(N+(N+m)) * (S 0 m + S (2*(N+(N+m))) m) + 1), fun x => ?_⟩
    refine (mul_comm _ _).trans_le (hasSum_le (fun k => ?_)
      ((hW x).mul_right ((1+x^2)^N * ‖iteratedDeriv m h x‖)) (hasSum_geometric_two.mul_right _))
    have hq : (1:ℝ) ≤ 1+x^2 := by nlinarith
    have hx : x^(2*k) ≤ (1+x^2)^k := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg x) (by linarith) k
    have main : c k * x^(2*k) * ((1+x^2)^N * ‖iteratedDeriv m h x‖) ≤
        c k * ((1+x^2)^(k+N) * ‖iteratedDeriv m h x‖) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (h0 k).le)
        (by positivity)).trans (le_of_eq ?_)
      rw [pow_add]; ring
    refine main.trans ?_
    rcases lt_or_ge k (N+m) with hk | hk
    · refine mul_le_mul (hc2 k) ?_ (by positivity) (by positivity)
      exact ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (show k+N ≤ N+(N+m) by omega))
        (norm_nonneg _)).trans (hS (N+(N+m)) m x)).trans (le_add_of_nonneg_right zero_le_one)
    · have a : (1+x^2)^(k+N) * ‖iteratedDeriv m h x‖ ≤ M k := by
        refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (show k+N ≤ 2*k by omega))
          (norm_nonneg _)).trans ((hS (2*k) m x).trans ?_)
        rw [show 2*(2*k) = 4*k by omega, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => S 0 i + S (4*k) i)
          (fun i _ => add_nonneg (hSn _ _) (hSn _ _)) (Finset.mem_range.2 (show m < k+1 by omega)))
          (by positivity)
      refine (mul_le_mul_of_nonneg_left a (h0 k).le).trans ((hcM k).trans ?_)
      exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left
        (mul_nonneg (by positivity) (add_nonneg (hSn _ _) (hSn _ _))))
  have e : ∀ u : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u → ∀ (n : ℕ) (x : ℝ),
      ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ u) x‖ = ‖iteratedFDeriv ℝ n u x‖ := fun u hu n x =>
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hu.contDiffAt (mod_cast le_top)
  have cw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealLI ∘ D 0) := Complex.ofRealCLM.contDiff.comp sw
  have cv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealLI ∘ fun y => (D 0 y)⁻¹) :=
    Complex.ofRealCLM.contDiff.comp sv
  refine ⟨⟨fun y => h y * (Complex.ofRealLI ∘ D 0) y, (h.smooth ⊤).mul cw, fun k n => ?_⟩,
    ⟨Complex.ofRealLI ∘ (fun y => (D 0 y)⁻¹), cv, fun k n => ?_⟩, fun x => ?_⟩
  · have t : ∀ i, ∃ B, ∀ x : ℝ,
        ‖x‖^k * (‖iteratedFDeriv ℝ i h x‖ * ‖iteratedFDeriv ℝ (n-i) (D 0) x‖) ≤ B := fun i => by
      obtain ⟨A, hA⟩ := hB (n-i)
      obtain ⟨B, hb⟩ := key2 (k+(n-i)) i
      refine ⟨|A| * B, fun x => ?_⟩
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, hiter]
      have ax : ‖x‖ ≤ 1+x^2 := by
        rw [Real.norm_eq_abs]; nlinarith [sq_abs x, sq_nonneg (|x|-1)]
      have a : ‖D (n-i) x‖ ≤ |A| * (1+x^2)^(n-i) * D 0 x :=
        (hA x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)) (wpos x).le)
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ax k)
        (mul_le_mul_of_nonneg_left a (norm_nonneg (iteratedDeriv i h x)))
        (by positivity) (by positivity)).trans ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hb x) (abs_nonneg A))
      rw [pow_add]; ring
    choose B hB' using t
    refine ⟨∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B i, fun x => ?_⟩
    have L := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := n) (h.smooth ⊤) cw x (mod_cast le_top)
    refine (mul_le_mul_of_nonneg_left L (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e (D 0) sw]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hB' i x) (Nat.cast_nonneg (n.choose i)))
    ring
  · obtain ⟨B, hb⟩ := gdec k n
    refine ⟨B, fun x => ?_⟩
    rw [e _ sv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hb x
  · show h x = h x * ((D 0 x : ℝ) : ℂ) * (((D 0 x)⁻¹ : ℝ) : ℂ)
    rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (wpos x).ne', Complex.ofReal_one, mul_one]
