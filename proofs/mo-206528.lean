import OMAStatements.S_mo_206528
import Mathlib

namespace OMA.S_mo_206528
open Real

lemma w_cot_real (y : ℝ) (hy : ∀ n : ℤ, y ≠ n) :
    HasSum (fun n : ℕ => 1 / (y - ((n : ℝ) + 1)) + 1 / (y + ((n : ℝ) + 1)))
      (π * (Real.cos (π * y) / Real.sin (π * y)) - 1 / y) := by
  have hz : (y : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    exact hy n (by exact_mod_cast hn.symm)
  have h1 := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at h1
  rw [← Complex.hasSum_ofReal]
  convert h1 using 1
  · ext n; push_cast; rfl
  · push_cast
    rw [Complex.cot_eq_cos_div_sin]

lemma w_term_hasSum (x : ℝ) (hx : Real.cos x ≠ 0) :
    HasSum (term x) (-(Real.sin x / Real.cos x) - 1 / (x - π / 2)) := by
  set y := (x - π / 2) / π with hydef
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hy : ∀ n : ℤ, y ≠ n := by
    intro n hn
    apply hx
    rw [Real.cos_eq_zero_iff]
    refine ⟨n, ?_⟩
    rw [hydef] at hn
    field_simp at hn
    linarith
  have h := (w_cot_real y hy).mul_left (1 / π)
  have hxy : π * y = x - π / 2 := by rw [hydef]; field_simp
  rw [hxy, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at h
  have hf : (fun i : ℕ => 1 / π * (1 / (y - ((i : ℝ) + 1)) + 1 / (y + ((i : ℝ) + 1))))
      = term x ∘ (Equiv.pnatEquivNat).symm := by
    funext n
    have e1 : (((Equiv.pnatEquivNat.symm n : ℕ+) : ℕ) : ℝ) = (n : ℝ) + 1 := by
      simp [Equiv.pnatEquivNat_symm_apply]
    simp only [Function.comp_apply, term, k, e1]
    have a1 : y - ((n : ℝ) + 1) ≠ 0 := by
      intro h0; exact hy (n + 1) (by push_cast; linarith)
    have a2 : y + ((n : ℝ) + 1) ≠ 0 := by
      intro h0; exact hy (-(n + 1 : ℤ)) (by push_cast; linarith)
    have b1 : x - ((n : ℝ) + 1 + 1 / 2) * π / 1 = π * (y - ((n : ℝ) + 1)) := by
      rw [hydef]; field_simp; ring
    have b2 : x - (-((n : ℝ) + 1) + 1 / 2) * π / 1 = π * (y + ((n : ℝ) + 1)) := by
      rw [hydef]; field_simp; ring
    rw [b1, b2]
    field_simp
  have hv : 1 / π * (π * (Real.sin x / -Real.cos x) - 1 / y)
      = -(Real.sin x / Real.cos x) - 1 / (x - π / 2) := by
    have : x - π / 2 = π * y := hxy.symm
    rw [this]
    field_simp
  rw [hf, hv] at h
  exact (Equiv.hasSum_iff _).mp h

lemma w_cos_ne (P Q : ℤ) (hQ : Q ≠ 0) : Real.cos ((P : ℝ) / Q) ≠ 0 := by
  intro h0
  rw [Real.cos_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  have h2 : (2 * n + 1 : ℤ) ≠ 0 := by omega
  have hirr := irrational_pi.intCast_mul h2
  apply hirr.ne_rat ((2 * P : ℤ) / (Q : ℚ))
  have hQr : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ
  push_cast
  field_simp at hn ⊢
  linarith

lemma w_deriv_f (y : ℝ) : deriv f y = -Real.sin y := by
  have : f = Real.cos := by funext t; simp [f, k]
  rw [this, Real.deriv_cos']

lemma w_formula (h : ℕ) (P P' Q Q' : ℤ) (x : ℝ) (hQ : 1 ≤ Q) (hQ' : 0 ≤ Q') (hx : 0 < x)
    (hdet : P * Q' - P' * Q = (-1) ^ (h + 1))
    (hpi : π / 2 = (P * x + P') / (Q * x + Q')) :
    Real.cos ((P : ℝ) / Q) ≠ 0 ∧ Summable (term ((P : ℝ) / Q)) ∧
    (-1 : ℝ) ^ (h + 1) * deriv f ((P : ℝ) / Q) / ((Q : ℝ) ^ 2 * f ((P : ℝ) / Q))
      - (Q' : ℝ) / Q + (-1 : ℝ) ^ h / (Q : ℝ) ^ 2 * ∑' j : ℕ+, term ((P : ℝ) / Q) j = x := by
  have hQ0 : Q ≠ 0 := by omega
  have hcos := w_cos_ne P Q hQ0
  have hs := w_term_hasSum _ hcos
  refine ⟨hcos, hs.summable, ?_⟩
  rw [hs.tsum_eq, w_deriv_f]
  have hfr : f ((P : ℝ) / Q) = Real.cos ((P : ℝ) / Q) := by simp [f, k]
  rw [hfr]
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ'r : (0 : ℝ) ≤ Q' := by exact_mod_cast hQ'
  have hden : 0 < (Q : ℝ) * x + Q' := by nlinarith
  set s : ℝ := (-1) ^ h with hsdef
  have hs2 : s ^ 2 = 1 := by rw [hsdef, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs2; norm_num at hs2
  have hdetr : (P : ℝ) * Q' - P' * Q = -s := by
    rw [hsdef]; have := congrArg (fun z : ℤ => (z : ℝ)) hdet; push_cast at this; rw [this]; ring
  have he : (P : ℝ) / Q - π / 2 = -s / (Q * (Q * x + Q')) := by
    rw [hpi]; field_simp; linear_combination hdetr
  have hne : (P : ℝ) / Q - π / 2 ≠ 0 := by
    rw [he]; exact div_ne_zero (neg_ne_zero.mpr hs0) (by positivity)
  have hpow : (-1 : ℝ) ^ (h + 1) = -s := by rw [hsdef, pow_succ]; ring
  rw [hpow]
  have key : -s * -Real.sin ((P : ℝ) / Q) / ((Q : ℝ) ^ 2 * Real.cos ((P : ℝ) / Q)) - (Q' : ℝ) / Q +
      s / (Q : ℝ) ^ 2 * (-(Real.sin ((P : ℝ) / Q) / Real.cos ((P : ℝ) / Q)) -
        1 / ((P : ℝ) / Q - π / 2)) = -(Q' : ℝ) / Q - s / ((Q : ℝ) ^ 2 * ((P : ℝ) / Q - π / 2)) := by
    field_simp; ring
  rw [key, he]
  field_simp
  ring

noncomputable def wx : ℕ → ℝ
  | 0 => π / 2
  | n + 1 => (Int.fract (wx n))⁻¹

lemma wx_succ (n : ℕ) : wx (n + 1) = (Int.fract (wx n))⁻¹ := rfl

lemma wx_irr (n : ℕ) : Irrational (wx n) := by
  induction n with
  | zero =>
    show Irrational (π / 2)
    have := irrational_pi.div_natCast (m := 2) (by norm_num)
    simpa using this
  | succ n ih =>
    rw [wx_succ, ← Int.self_sub_floor]
    exact (ih.sub_intCast _).inv

lemma wx_fract_pos (n : ℕ) : 0 < Int.fract (wx n) := by
  rcases (Int.fract_nonneg (wx n)).lt_or_eq with h | h
  · exact h
  · exfalso
    apply (wx_irr n).ne_int ⌊wx n⌋
    have := Int.self_sub_floor (wx n)
    linarith

lemma wx_gt_one (n : ℕ) : 1 < wx (n + 1) := by
  rw [wx_succ]
  exact one_lt_inv₀ (wx_fract_pos n) |>.mpr (Int.fract_lt_one _)

lemma wx_rec (n : ℕ) : wx n = ⌊wx n⌋ + 1 / wx (n + 1) := by
  rw [wx_succ, one_div, inv_inv, Int.fract]; ring

lemma wx_one : wx 1 = 2 / (π - 2) := by
  have hf : ⌊π / 2⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor
    · have := Real.pi_gt_three; push_cast; linarith
    · have := Real.pi_lt_four; push_cast; linarith
  rw [wx_succ]
  show (Int.fract (π / 2))⁻¹ = 2 / (π - 2)
  rw [Int.fract, hf]
  push_cast
  have : π - 2 ≠ 0 := by have := Real.pi_gt_three; linarith
  field_simp

lemma wx_stream (n : ℕ) :
    GenContFract.IntFractPair.stream (wx 1) n = some (GenContFract.IntFractPair.of (wx (n + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GenContFract.IntFractPair.stream_succ_of_some ih ((wx_fract_pos (n + 1)).ne')]
    rfl

lemma wx_h : (GenContFract.of (2 / (π - 2) : ℝ)).h = ⌊wx 1⌋ := by
  rw [← wx_one, GenContFract.of_h_eq_floor]

lemma wx_partDens (n : ℕ) :
    (GenContFract.of (2 / (π - 2) : ℝ)).partDens.get? n = some ((⌊wx (n + 2)⌋ : ℤ) : ℝ) := by
  rw [← wx_one]
  exact GenContFract.partDen_eq_s_b
    (GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream (wx_stream (n + 1)))

lemma w_step (h : ℕ) (a P P' Q Q' : ℤ) (ha : a = ⌊wx (h + 1)⌋) (hQ : 1 ≤ Q) (hQ' : 0 ≤ Q')
    (hdet : P * Q' - P' * Q = (-1) ^ (h + 1))
    (hpi : π / 2 = (P * wx (h + 1) + P') / (Q * wx (h + 1) + Q')) :
    1 ≤ a * Q + Q' ∧ 0 ≤ Q ∧ (a * P + P') * Q - P * (a * Q + Q') = (-1) ^ (h + 1 + 1) ∧
    π / 2 = (((a * P + P' : ℤ) : ℝ) * wx (h + 1 + 1) + P) / (((a * Q + Q' : ℤ) : ℝ) * wx (h + 1 + 1) + Q) := by
  have hx1 := wx_gt_one h
  have ha1 : 1 ≤ a := by rw [ha]; exact Int.le_floor.mpr (by push_cast; linarith)
  refine ⟨by nlinarith, by omega, ?_, ?_⟩
  · rw [pow_succ]; linear_combination (-1 : ℤ) * hdet
  · have hx2 := wx_gt_one (h + 1)
    have hrec := wx_rec (h + 1)
    rw [← ha] at hrec
    rw [hpi, hrec]
    have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    have hQ'r : (0 : ℝ) ≤ Q' := by exact_mod_cast hQ'
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hd1 : 0 < (Q : ℝ) * (a + 1 / wx (h + 1 + 1)) + Q' := by
      have : 0 < 1 / wx (h + 1 + 1) := by positivity
      nlinarith
    have hd2 : 0 < ((a * Q + Q' : ℤ) : ℝ) * wx (h + 1 + 1) + Q := by
      push_cast; nlinarith [mul_pos (by nlinarith : (0:ℝ) < a * Q) (by linarith : (0:ℝ) < wx (h + 1 + 1))]
    rw [div_eq_div_iff hd1.ne' hd2.ne']
    push_cast
    field_simp
    ring

theorem w_main : ∀ (p q c : ℤ → ℤ) (r : ℤ → ℝ),
    p 0 = 1 → p (-1) = 1 → q 0 = 1 → q (-1) = 0 →
    (∀ h : ℤ, 1 ≤ h → p h = c h * p (h - 1) + p (h - 2)) →
    (∀ h : ℤ, 1 ≤ h → q h = c h * q (h - 1) + q (h - 2)) →
    (∀ h : ℤ, r h = (p h : ℝ) / (q h : ℝ)) →
    (∀ h : ℕ, c ((h : ℤ) + 1) =
      ⌊(-1 : ℝ) ^ (h + 1) * deriv f (r h) / ((q h : ℝ) ^ 2 * f (r h))
        - (q ((h : ℤ) - 1) : ℝ) / (q h : ℝ)
        + (-1 : ℝ) ^ h / (q h : ℝ) ^ 2 * ∑' j : ℕ+, term (r h) j⌋) →
    (∀ h : ℕ, (q h : ℝ) ≠ 0 ∧ f (r h) ≠ 0 ∧ Summable (term (r h))) ∧
    (GenContFract.of (2 / (π - 2) : ℝ)).h = (c 1 : ℝ) ∧
    ∀ n : ℕ, (GenContFract.of (2 / (π - 2) : ℝ)).partDens.get? n =
      some (c ((n : ℤ) + 2) : ℝ) := by
  intro p q c r hp0 hpm1 hq0 hqm1 hp hq hr hc
  have inv : ∀ h : ℕ, 1 ≤ q h ∧ 0 ≤ q ((h : ℤ) - 1) ∧
      p h * q ((h : ℤ) - 1) - p ((h : ℤ) - 1) * q h = (-1) ^ (h + 1) ∧
      π / 2 = ((p h : ℝ) * wx (h + 1) + p ((h : ℤ) - 1)) / ((q h : ℝ) * wx (h + 1) + q ((h : ℤ) - 1)) := by
    intro h
    induction h with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, hp0, hpm1, hq0, hqm1]
      refine ⟨le_rfl, le_rfl, by norm_num, ?_⟩
      have h1 := wx_rec 0
      have hx := wx_gt_one 0
      have hf : ⌊wx 0⌋ = 1 := by
        rw [Int.floor_eq_iff]
        show ((1 : ℤ) : ℝ) ≤ π / 2 ∧ π / 2 < (1 : ℤ) + 1
        constructor
        · have := Real.pi_gt_three; push_cast; linarith
        · have := Real.pi_lt_four; push_cast; linarith
      rw [hf] at h1
      have h0 : wx 0 = π / 2 := rfl
      rw [← h0, h1]
      push_cast
      field_simp
      ring
    | succ h ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      have hx := wx_gt_one h
      obtain ⟨-, -, hval⟩ := w_formula h (p h) (p ((h : ℤ) - 1)) (q h) (q ((h : ℤ) - 1))
        (wx (h + 1)) i1 i2 (by linarith) i3 i4
      have hch : c ((h : ℤ) + 1) = ⌊wx (h + 1)⌋ := by
        rw [hc h, hr h, hval]
      have hpn := hp ((h : ℤ) + 1) (by omega)
      have hqn := hq ((h : ℤ) + 1) (by omega)
      have e1 : (h : ℤ) + 1 - 1 = h := by ring
      have e2 : (h : ℤ) + 1 - 2 = h - 1 := by ring
      rw [e1, e2, hch] at hpn hqn
      have st := w_step h _ _ _ _ _ rfl i1 i2 i3 i4
      push_cast
      rw [e1, hpn, hqn]
      exact st
  have hcval : ∀ h : ℕ, c ((h : ℤ) + 1) = ⌊wx (h + 1)⌋ := by
    intro h
    obtain ⟨i1, i2, i3, i4⟩ := inv h
    have hx := wx_gt_one h
    obtain ⟨-, -, hval⟩ := w_formula h (p h) (p ((h : ℤ) - 1)) (q h) (q ((h : ℤ) - 1))
      (wx (h + 1)) i1 i2 (by linarith) i3 i4
    rw [hc h, hr h, hval]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨i1, i2, i3, i4⟩ := inv h
    have hx := wx_gt_one h
    obtain ⟨hcos, hsum, -⟩ := w_formula h (p h) (p ((h : ℤ) - 1)) (q h) (q ((h : ℤ) - 1))
      (wx (h + 1)) i1 i2 (by linarith) i3 i4
    have hfr : f (r h) = Real.cos (r h) := by simp [f, k]
    refine ⟨by have : (1 : ℝ) ≤ q h := by exact_mod_cast i1
               linarith, ?_, ?_⟩
    · rw [hfr, hr]; exact hcos
    · rw [hr]; exact hsum
  · rw [wx_h, show (1 : ℤ) = ((0 : ℕ) : ℤ) + 1 by rfl, hcval 0]
  · intro n
    rw [wx_partDens, show ((n : ℤ) + 2) = ((n + 1 : ℕ) : ℤ) + 1 by push_cast; ring, hcval (n + 1)]

end OMA.S_mo_206528

theorem OMA.solution : type_of% @OMA.S_mo_206528.main := OMA.S_mo_206528.w_main
