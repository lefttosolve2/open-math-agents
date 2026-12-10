import OMAStatements.S_oeis_a269729


namespace OMA.S_oeis_a269729

private noncomputable def phi : ℝ := Real.goldenRatio
private lemma q0 : 1 < phi := Real.one_lt_goldenRatio
private lemma q3 : 0 < phi := Real.goldenRatio_pos
private lemma qs : phi < 2 := Real.goldenRatio_lt_two
private lemma qf : phi ^ 2 = phi + 1 := Real.goldenRatio_sq

private lemma qu : phi - 1 = phi⁻¹ := by
  rw [← one_div]
  apply (eq_div_iff (ne_of_gt q3)).mpr
  nlinarith [qf]

private def q1 (f : ℤ → ℤ) : Prop := ∀ k, f (k + 1) = f k + f (k - 1)

private lemma qm (r : ℕ) : q1 (W r) := by
  intro k
  have h₁ := Int.fib_add_two k
  have h₂ := Int.fib_add_two (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h₂
  simp only [W, show k + 1 + 1 = k + 2 by omega, show k - 1 + 1 = k by omega]
  rw [h₁]
  linear_combination h₂ * (r : ℤ)

private lemma q2 (r : ℕ) : W r (-1) = r := by
  norm_num [W, Int.fib]

private lemma qq (r : ℕ) : W r 0 = ⌊((r : ℝ) + 1) * phi⌋ := by
  simp [W, phi]

private lemma qy (r : ℕ) : W r 1 = W r 0 + r := by
  simpa [q2] using qm r 0

private def sign (k : ℤ) : ℤ := k.negOnePow

private lemma qp (k l : ℤ) : sign (k + l) = sign k * sign l := by
  simp [sign, Int.negOnePow_add]

private lemma qo (k : ℤ) : sign (-k) = sign k := by simp [sign]

private lemma qj (k : ℤ) : sign (k + 1) = -sign k := by
  simp [sign, Int.negOnePow_succ]

private lemma qv (k : ℤ) : sign (k - 1) = -sign k := by
  have h := qj (k - 1)
  rw [show k - 1 + 1 = k by omega] at h
  omega

private lemma q7 (k : ℤ) : sign k = 1 ∨ sign k = -1 := by
  rcases Int.even_or_odd k with h | h
  · exact Or.inl (by simp [sign, Int.negOnePow_even _ h])
  · exact Or.inr (by simp [sign, Int.negOnePow_odd _ h])

private lemma qa (r : ℕ) (k : ℤ) : rev r k = sign k * W r (-k) := by
  unfold rev sign
  congr 1
  rw [← Int.negOnePow_abs k, Int.abs_eq_natAbs, Int.negOnePow_def, zpow_natCast]
  rfl

private lemma qz (r : ℕ) : q1 (rev r) := by
  intro k
  have h := qm r (-k)
  rw [qa, qa, qa, qj, qv,
    show -(k + 1) = -k - 1 by omega, show -(k - 1) = -k + 1 by omega]
  rw [h]
  ring

private noncomputable def delta (f : ℤ → ℤ) (k : ℤ) : ℝ :=
  (f k : ℝ) - phi * (f (k - 1) : ℝ)

private noncomputable def gamma (f : ℤ → ℤ) (k : ℤ) : ℝ :=
  (f k : ℝ) + (phi - 1) * (f (k - 1) : ℝ)

private lemma qg {f : ℤ → ℤ} (hf : q1 f) (k : ℤ) :
    delta f (k + 1) = (1 - phi) * delta f k := by
  simp only [delta, show k + 1 - 1 = k by omega, hf k, Int.cast_add]
  linear_combination -(f (k - 1) : ℝ) * qf

private lemma qt {f : ℤ → ℤ} (hf : q1 f) (k : ℤ) :
    gamma f (k + 1) = phi * gamma f k := by
  simp only [gamma, show k + 1 - 1 = k by omega, hf k, Int.cast_add]
  linear_combination -(f (k - 1) : ℝ) * qf

private lemma q6 (f : ℤ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (step : ∀ k, f (k + 1) = c * f k) (k : ℤ) : f k = f 0 * c ^ k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [step, ih, zpow_add_one₀ hc]
    ring
  | pred n ih =>
    let j : ℤ := -(n : ℤ) - 1
    have hj : j + 1 = -(n : ℤ) := by dsimp [j]; omega
    change f j = f 0 * c ^ j
    apply mul_left_cancel₀ hc
    calc
      c * f j = f (j + 1) := (step j).symm
      _ = f 0 * c ^ (j + 1) := by simpa only [hj] using ih
      _ = c * (f 0 * c ^ j) := by rw [zpow_add_one₀ hc]; ring

private lemma qh {f : ℤ → ℤ} (hf : q1 f) (t : ℤ) :
    delta f (2 * t) = delta f 0 / (phi ^ 2 : ℝ) ^ t := by
  rw [q6 (delta f) (1 - phi) (by linarith [q0]) (qg hf),
    zpow_mul, zpow_ofNat, show 1 - phi = -phi⁻¹ by linarith [qu],
    neg_sq, inv_pow, inv_zpow, div_eq_mul_inv]

private lemma qk {f : ℤ → ℤ} (hf : q1 f) (h : 0 < gamma f 0) (k : ℤ) :
    0 < gamma f k := by
  rw [q6 (gamma f) phi (ne_of_gt q3) (qt hf)]
  exact mul_pos h (zpow_pos q3 _)

private lemma qw {f : ℤ → ℤ} (hf : q1 f) (s : ℤ) :
    q1 (fun k => f (k + s)) := by
  intro k
  simpa only [show k + 1 + s = k + s + 1 by omega,
    show k - 1 + s = k + s - 1 by omega] using hf (k + s)

private lemma qr {f g : ℤ → ℤ} (hf : q1 f) (hg : q1 g)
    (hprev : f (-1) = g (-1)) (hzero : f 0 = g 0) (k : ℤ) : f k = g k := by
  suffices h : f (k - 1) = g (k - 1) ∧ f k = g k from h.2
  induction k using Int.induction_on with
  | zero => exact ⟨hprev, hzero⟩
  | succ n ih =>
    rw [show (n : ℤ) + 1 - 1 = n by omega]
    exact ⟨ih.2, by rw [hf, hg, ih.1, ih.2]⟩
  | pred n ih =>
    refine ⟨?_, ih.1⟩
    have h₁ := hf (-(n : ℤ) - 1)
    have h₂ := hg (-(n : ℤ) - 1)
    rw [show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega] at h₁ h₂
    rw [ih.2, ih.1] at h₁
    omega

private lemma q9 (r : ℕ) : delta (W r) 0 ∈ Set.Ioc (phi - 1) phi := by
  have h := Int.floor_eq_iff.mp (qq r).symm
  change phi - 1 < delta (W r) 0 ∧ delta (W r) 0 ≤ phi
  norm_num [delta, q2]
  constructor <;> nlinarith [h.1, h.2]

private lemma qx (r : ℕ) : 0 < gamma (W r) 0 := by
  have h := (q9 r).1
  norm_num [delta, q2] at h
  norm_num [gamma, q2]
  have hφ : 0 ≤ (2 * phi - 1) := by linarith [q0]
  nlinarith [q0, mul_nonneg hφ (Nat.cast_nonneg (α := ℝ) r)]

private lemma qc (r : ℕ) : 0 < delta (rev r) 0 ∧ 0 < gamma (rev r) 0 := by
  have hzero : rev r 0 = W r 0 := by simp [rev]
  have hprev : rev r (-1) = -(W r 0 + r) := by norm_num [rev, qy]
  have h := (q9 r).1
  norm_num [delta, q2] at h
  have hb : 0 < (W r 0 : ℝ) := by
    nlinarith [q0, mul_nonneg q3.le (Nat.cast_nonneg (α := ℝ) r)]
  constructor
  · norm_num [delta, hzero, hprev]
    have hsum : 0 ≤ (W r 0 : ℝ) + r := by positivity
    nlinarith [mul_nonneg q3.le hsum]
  · norm_num [gamma, hzero, hprev]
    have heq : (W r 0 : ℝ) + (phi - 1) * (-(r : ℝ) + -(W r 0 : ℝ)) =
        (2 - phi) * ((W r 0 : ℝ) - phi * r) := by
      linear_combination -(r : ℝ) * qf
    rw [heq]
    exact mul_pos (sub_pos.mpr qs) (by linarith [q0])

private lemma q5 : 1 < phi ^ 2 := by nlinarith [qf, q0]

private lemma ql : (phi - 1) * phi ^ 2 = phi := by
  rw [pow_two, ← mul_assoc, qu, inv_mul_cancel₀ (ne_of_gt q3), one_mul]

private lemma qe {f : ℤ → ℤ} (hf : q1 f) (t : ℤ) :
    delta f (2 * t) ∈ Set.Ioc (phi - 1) phi ↔
      delta f 0 / (phi - 1) ∈ Set.Ioc ((phi ^ 2 : ℝ) ^ t) ((phi ^ 2 : ℝ) ^ (t + 1)) := by
  have hb : 0 < (phi ^ 2 : ℝ) ^ t := zpow_pos (pow_pos q3 _) _
  have hc : 0 < phi - 1 := by linarith [q0]
  simp only [Set.mem_Ioc, qh hf, zpow_add_one₀ (pow_ne_zero _ (ne_of_gt q3)),
    lt_div_iff₀, div_le_iff₀, hb, hc]
  rw [mul_comm ((phi ^ 2 : ℝ) ^ t) (phi - 1)]
  have hh : (phi ^ 2 : ℝ) ^ t * phi ^ 2 * (phi - 1) = phi * (phi ^ 2 : ℝ) ^ t := by
    rw [mul_assoc, mul_comm (phi ^ 2) (phi - 1), ql, mul_comm]
  rw [hh]

private lemma q8 {f : ℤ → ℤ} (hf : q1 f) (hp : 0 < delta f 0) :
    ∃! t : ℤ, delta f (2 * t) ∈ Set.Ioc (phi - 1) phi := by
  have hδ : 0 < delta f 0 / (phi - 1) := div_pos hp (by linarith [q0])
  obtain ⟨t, ht⟩ := exists_mem_Ioc_zpow hδ q5
  refine ⟨t, (qe hf t).mpr ht, fun q hq => ?_⟩
  have hq' := (qe hf q).mp hq
  rcases lt_trichotomy q t with h | h | h
  · have hh := zpow_le_zpow_right₀ q5.le (show q + 1 ≤ t by omega)
    exact ((ht.1.trans_le hq'.2).not_ge hh).elim
  · exact h
  · have hh := zpow_le_zpow_right₀ q5.le (show t + 1 ≤ q by omega)
    exact ((hq'.1.trans_le ht.2).not_ge hh).elim

private lemma qd {f : ℤ → ℤ} (hf : q1 f) (hp : 0 < delta f 0)
    (k : ℤ) (h : delta f k ∈ Set.Ioc (phi - 1) phi) : ∃ t : ℤ, k = 2 * t := by
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, by omega⟩
  · rw [ht, qg hf, qh hf] at h
    have hnegative : (1 - phi) * (delta f 0 / (phi ^ 2 : ℝ) ^ t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith [q0]) (div_pos hp (zpow_pos (pow_pos q3 _) _))
    exfalso
    linarith [h.1, q0]

private lemma qi {f : ℤ → ℤ} (hf : q1 f) (s : ℤ)
    (hd : delta f s ∈ Set.Ioc (phi - 1) phi) (hg : 0 < gamma f s) :
    ∃ r : ℕ, ∀ k : ℤ, W r k = f (k + s) := by
  let x : ℤ := f (s - 1)
  let y : ℤ := f s
  change phi - 1 < (y : ℝ) - phi * x ∧ (y : ℝ) - phi * x ≤ phi at hd
  change 0 < (y : ℝ) + (phi - 1) * x at hg
  have hx : 0 ≤ x := by
    by_contra! hneg
    have hx' : (x : ℝ) ≤ -1 := by exact_mod_cast (show x ≤ -1 by omega)
    have hm := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2 * phi - 1 by linarith [q0])
    nlinarith [hd.2, q0]
  have hr := Int.toNat_of_nonneg hx
  refine ⟨x.toNat, qr (qm _) (qw hf s) ?_ ?_⟩
  · rw [q2, hr, show -1 + s = s - 1 by omega]
  · rw [qq, zero_add, show (x.toNat : ℝ) = (x : ℝ) by exact_mod_cast hr]
    apply Int.floor_eq_iff.mpr
    change (y : ℝ) ≤ ((x : ℝ) + 1) * phi ∧ ((x : ℝ) + 1) * phi < (y : ℝ) + 1
    constructor <;> nlinarith [hd.1, hd.2]

private def q4 (n : ℕ) : Set ℕ :=
  {r | ∃ s : ℤ, (∀ k : ℤ, W r k = rev n (k + s)) ∨ (∀ k : ℤ, W r k = -rev n (k + s))}

private lemma qb (n : ℕ) : ∃! r : ℕ, r ∈ q4 n := by
  have hcoords := qc n
  have hrec := qz n
  obtain ⟨t, ht, hu⟩ := q8 hrec hcoords.1
  obtain ⟨r, hr⟩ := qi hrec (2 * t) ht (qk hrec hcoords.2 _)
  refine ⟨r, ⟨2 * t, Or.inl hr⟩, ?_⟩
  rintro q ⟨s, hq | hq⟩
  · have hd := q9 q
    have he : delta (W q) 0 = delta (rev n) s := by
      simp only [delta, hq, zero_add, zero_sub, show (-1 : ℤ) + s = s - 1 by omega]
    rw [he] at hd
    obtain ⟨j, hj⟩ := qd hrec hcoords.1 s hd
    rw [hj] at hd
    have hs : s = 2 * t := by rw [hj, hu j hd]
    have hq₁ := hq (-1)
    have hr₁ := hr (-1)
    rw [hs, q2] at hq₁
    rw [q2] at hr₁
    omega
  · have hg := qx q
    have he : gamma (W q) 0 = -gamma (rev n) s := by
      simp only [gamma, hq, zero_add, zero_sub, show (-1 : ℤ) + s = s - 1 by omega, Int.cast_neg]
      ring
    rw [he] at hg
    have hpos := qk hrec hcoords.2 s
    linarith

private lemma qn {n r : ℕ} (h : r ∈ q4 n) : n ∈ q4 r := by
  obtain ⟨s, h | h⟩ := h
  · have hback (k : ℤ) : rev r (k + s) = sign s * W n k := by
      rw [qa, h, show -(k + s) + s = -k by omega, qa, neg_neg, qp, qo]
      rcases q7 k with hk | hk <;> simp [hk]
    rcases q7 s with hs | hs
    · exact ⟨s, Or.inl (fun k => by simpa [hs] using (hback k).symm)⟩
    · exact ⟨s, Or.inr (fun k => by simp [hback, hs])⟩
  · have hback (k : ℤ) : rev r (k + s) = -(sign s * W n k) := by
      rw [qa, h, show -(k + s) + s = -k by omega, qa, neg_neg, qp, qo]
      rcases q7 k with hk | hk <;> simp [hk]
    rcases q7 s with hs | hs
    · exact ⟨s, Or.inr (fun k => by simp [hback, hs])⟩
    · exact ⟨s, Or.inl (fun k => by simp [hback, hs])⟩

private lemma a_mem (n : ℕ) : a n ∈ q4 n := by
  obtain ⟨r, hr, _⟩ := qb n
  exact Nat.sInf_mem ⟨r, hr⟩

theorem involutive : ∀ n : ℕ, a (a n) = n := by
  intro n
  obtain ⟨r, _, hr⟩ := qb (a n)
  exact (hr _ (a_mem (a n))).trans (hr n (qn (a_mem n))).symm

end OMA.S_oeis_a269729

theorem OMA.solution : type_of% @OMA.S_oeis_a269729.main :=
  OMA.S_oeis_a269729.involutive
