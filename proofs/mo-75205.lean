import OMAStatements.S_mo_75205

namespace OMA.X_mo_75205
open Real

theorem odd_sum (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℝ)) ^ 2 * Real.cos (2 * π * (2 * k + 1) * x))
      (π ^ 2 * (1 / 8 - x / 2)) := by
  have hall := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := x) ⟨hx0, by linarith⟩
  have hev := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero (x := 2 * x) ⟨by linarith, by linarith⟩
  have b1 := bernoulliFun_two x
  have b2 := bernoulliFun_two (2 * x)
  unfold bernoulliFun at b1 b2
  rw [b1] at hall
  rw [b2] at hev
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * π * n * x) with hf
  have hev' : HasSum (fun k => f (2 * k)) ((-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / (2 * 1).factorial *
      ((2 * x) ^ 2 - 2 * x + 6⁻¹) / 4) := by
    have hfe : (fun k => f (2 * k)) =
        fun n : ℕ => 1 / (n : ℝ) ^ (2 * 1) * Real.cos (2 * π * n * (2 * x)) / 4 := by
      funext k
      simp only [hf]
      push_cast
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
        field_simp
        ring_nf
    rw [hfe]
    exact hev.div_const 4
  have hodd_s : Summable (fun k => f (2 * k + 1)) :=
    hall.summable.comp_injective (fun a b h => by simpa using h)
  have htot := HasSum.even_add_odd hev' hodd_s.hasSum
  have huniq := htot.unique hall
  convert hodd_s.hasSum using 1
  · funext k; simp only [hf]; push_cast; ring_nf
  · simp only [Nat.factorial] at huniq
    norm_num at huniq
    linarith

theorem G_hasSum (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    HasSum (fun k : ℕ => (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2) (π * θ / 4) := by
  have A := odd_sum 0 le_rfl (by norm_num)
  have B := odd_sum (θ / (2 * π)) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hf : (fun k : ℕ => (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2) =
      fun k : ℕ => 1 / ((2 * k + 1 : ℝ)) ^ 2 * Real.cos (2 * π * (2 * k + 1) * 0) -
        1 / ((2 * k + 1 : ℝ)) ^ 2 * Real.cos (2 * π * (2 * k + 1) * (θ / (2 * π))) := by
    funext k
    have : 2 * π * (2 * k + 1) * (θ / (2 * π)) = (2 * k + 1) * θ := by
      field_simp
    rw [this]
    simp only [mul_zero, Real.cos_zero, mul_one]
    ring
  have hv : π * θ / 4 = π ^ 2 * (1 / 8 - 0 / 2) - π ^ 2 * (1 / 8 - θ / (2 * π) / 2) := by
    field_simp
    ring
  rw [hf, hv]
  exact A.sub B

theorem G_bound (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π) (K : ℕ) (hK : 1 ≤ K) :
    |∑ k ∈ Finset.range K, (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2 - π * θ / 4|
      ≤ 1 / K := by
  set g := fun k : ℕ => (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2 with hgdef
  have hg0 : ∀ k, 0 ≤ g k := fun k =>
    div_nonneg (by linarith [Real.cos_le_one ((2 * k + 1) * θ)]) (by positivity)
  have hgle : ∀ k : ℕ, 1 ≤ k → g k ≤ 1 / (2 * k) - 1 / (2 * (k + 1)) := by
    intro k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have e : 1 / (2 * (k : ℝ)) - 1 / (2 * (k + 1)) = 1 / (2 * k * (k + 1)) := by
      field_simp
      ring
    rw [e]
    calc g k ≤ 2 / (2 * k + 1 : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos ((2 * k + 1) * θ)])
            (by positivity)
      _ ≤ 1 / (2 * k * (k + 1)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
  have hH := G_hasSum θ h0 h1
  have hlow : ∑ k ∈ Finset.range K, g k ≤ π * θ / 4 :=
    sum_le_hasSum (Finset.range K) (fun k _ => hg0 k) hH
  have htail : ∀ M, K ≤ M →
      ∑ k ∈ Finset.range M, g k ≤ ∑ k ∈ Finset.range K, g k + (1 / (2 * K) - 1 / (2 * M)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hKM ih =>
      rw [Finset.sum_range_succ]
      have := hgle M (by omega)
      push_cast
      linarith
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hup : π * θ / 4 ≤ ∑ k ∈ Finset.range K, g k + 1 / (2 * K) := by
    refine le_of_tendsto hH.tendsto_sum_nat (Filter.eventually_atTop.2 ⟨K, fun M hM => ?_⟩)
    have h1 := htail M hM
    have hM' : (0 : ℝ) < M := by have : (1 : ℝ) ≤ M := by exact_mod_cast hK.trans hM
                                 linarith
    have : 0 ≤ 1 / (2 * (M : ℝ)) := by positivity
    linarith
  have h2 : 1 / (2 * (K : ℝ)) ≤ 1 / K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [abs_le]
  constructor <;> linarith

noncomputable def R (N : ℕ) (d : ℕ → ℝ) (δ : ℝ) (k : ℕ) : ℝ := δ + ∑ j ∈ Finset.Ico k N, d j

noncomputable def al (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) (i : ℕ) : ℝ :=
  (-s1 - ∑ j ∈ Finset.Ico 1 i, d j * ω j) / R N d δ i

noncomputable def sp (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then s1 else R N d δ (k - 1) * (ω (k - 1) - al N d ω δ s1 (k - 1))

noncomputable def cc (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) (i : ℕ) (t : ℝ) : ℂ :=
  ((s1 * t : ℝ) : ℂ) + (R N d δ 1 : ℂ) * Complex.I -
    Complex.I * ∑ j ∈ Finset.Ico 1 i, (d j : ℂ) * Complex.exp (((ω j * t : ℝ) : ℂ) * Complex.I)

noncomputable def AA (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) (i : ℕ) (t : ℝ) : ℝ := al N d ω δ s1 i * t

theorem sp_one (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) : sp N d ω δ s1 1 = s1 := by
  simp [sp]

theorem R_succ (N : ℕ) (d : ℕ → ℝ) (δ : ℝ) (i : ℕ) (hi : i < N) :
    R N d δ i = d i + R N d δ (i + 1) := by
  unfold R
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]
  ring

theorem R_pos (N : ℕ) (d : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ) (hd : ∀ j, 1 ≤ j → j < N → 0 < d j)
    (i : ℕ) (hi : 1 ≤ i) : 0 < R N d δ i := by
  unfold R
  have : 0 ≤ ∑ j ∈ Finset.Ico i N, d j := Finset.sum_nonneg fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact (hd j (by omega) hj.2).le
  linarith

theorem R_split (N : ℕ) (d : ℕ → ℝ) (δ : ℝ) (i : ℕ) (h1 : 1 ≤ i) (hN : i ≤ N) :
    R N d δ 1 = R N d δ i + ∑ j ∈ Finset.Ico 1 i, d j := by
  unfold R
  rw [← Finset.sum_Ico_consecutive _ h1 hN]
  ring

open OMA.S_mo_75205 in
theorem rolling (N : ℕ) (d ω : ℕ → ℝ) (δ s1 : ℝ) (hδ : 0 < δ)
    (hd : ∀ j, 1 ≤ j → j < N → 0 < d j) :
    IsRolling N (R N d δ) (sp N d ω δ s1) (cc N d ω δ s1) (AA N d ω δ s1) := by
  have hRpos := R_pos N d δ hδ hd
  refine ⟨?_, ?_, ?_⟩
  · intro i h1 hN
    refine ⟨?_, by simp [AA]⟩
    simp only [cc, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [R_split N d δ i h1 hN]
    push_cast
    ring
  · intro t
    have hr1 := (hRpos 1 le_rfl).ne'
    refine ⟨by simp [cc, sp], ?_⟩
    have : al N d ω δ s1 1 * t + sp N d ω δ s1 1 * t / R N d δ 1 = 0 := by
      rw [sp_one]
      simp only [al, Finset.Ico_self, Finset.sum_empty]
      field_simp
      ring
    simp only [rimPoint, AA]
    rw [this, sp_one]
    simp only [cc, Finset.Ico_self, Finset.sum_empty, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_zero, sub_zero, mul_one]
    push_cast
    ring
  · intro i h1 hi t
    have hRi := (hRpos i h1).ne'
    have hRi1 := (hRpos (i + 1) (by omega)).ne'
    have hsplit := R_succ N d δ i hi
    have hsp : sp N d ω δ s1 (i + 1) = R N d δ i * (ω i - al N d ω δ s1 i) := by
      simp only [sp, if_neg (show i + 1 ≠ 1 by omega), Nat.add_sub_cancel]
    have ang2 : al N d ω δ s1 i * t + sp N d ω δ s1 (i + 1) * t / R N d δ i = ω i * t := by
      rw [hsp]
      field_simp
      ring
    have ang1 : al N d ω δ s1 (i + 1) * t + sp N d ω δ s1 (i + 1) * t / R N d δ (i + 1)
        = ω i * t := by
      rw [hsp]
      simp only [al]
      rw [Finset.sum_Ico_succ_top h1]
      field_simp
      rw [hsplit]
      ring
    have hcc : cc N d ω δ s1 (i + 1) t = cc N d ω δ s1 i t -
        Complex.I * ((d i : ℂ) * Complex.exp (((ω i * t : ℝ) : ℂ) * Complex.I)) := by
      simp only [cc]
      rw [Finset.sum_Ico_succ_top h1]
      ring
    constructor
    · simp only [rimPoint, AA]
      rw [ang1, ang2, hcc, hsplit]
      push_cast
      ring
    · rw [hcc, hsplit]
      have hdi := hd i h1 hi
      simp only [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hdi]
      ring

def dP (a : ℕ → ℝ) (j : ℕ) : ℝ := a ((j - 1) / 2)

noncomputable def ωP (w : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 1 then (2 * (((j - 1) / 2 : ℕ) : ℝ) + 1) * w
  else -((2 * (((j - 1) / 2 : ℕ) : ℝ) + 1) * w)

theorem pair_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ∑ j ∈ Finset.Ico 1 (2 * K + 1), f j =
      ∑ k ∈ Finset.range K, (f (2 * k + 1) + f (2 * k + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = 2 * K + 1 + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_range_succ, add_assoc]

theorem dP_odd (a : ℕ → ℝ) (k : ℕ) : dP a (2 * k + 1) = a k := by
  unfold dP; congr 1; omega

theorem dP_even (a : ℕ → ℝ) (k : ℕ) : dP a (2 * k + 2) = a k := by
  unfold dP; congr 1; omega

theorem ωP_odd (w : ℝ) (k : ℕ) : ωP w (2 * k + 1) = (2 * k + 1) * w := by
  unfold ωP
  rw [if_pos (by omega), show (2 * k + 1 - 1) / 2 = k by omega]

theorem ωP_even (w : ℝ) (k : ℕ) : ωP w (2 * k + 2) = -((2 * k + 1) * w) := by
  unfold ωP
  rw [if_neg (by omega), show (2 * k + 2 - 1) / 2 = k by omega]

open OMA.S_mo_75205 in
theorem track_formula (K : ℕ) (a : ℕ → ℝ) (w δ s1 : ℝ) (hδ : 0 < δ) (t : ℝ) :
    (track (2 * K + 1) (R (2 * K + 1) (dP a) δ) (cc (2 * K + 1) (dP a) (ωP w) δ s1)
      (AA (2 * K + 1) (dP a) (ωP w) δ s1) t).re = s1 * t - δ * Real.sin (s1 * t / δ) ∧
    (track (2 * K + 1) (R (2 * K + 1) (dP a) δ) (cc (2 * K + 1) (dP a) (ωP w) δ s1)
      (AA (2 * K + 1) (dP a) (ωP w) δ s1) t).im =
      ∑ k ∈ Finset.range K, 2 * a k * (1 - Real.cos ((2 * k + 1) * w * t)) +
        δ * (1 - Real.cos (s1 * t / δ)) := by
  have hRN : R (2 * K + 1) (dP a) δ (2 * K + 1) = δ := by simp [R]
  have hsum0 : ∑ j ∈ Finset.Ico 1 (2 * K + 1), dP a j * ωP w j = 0 := by
    rw [pair_sum]
    apply Finset.sum_eq_zero
    intro k _
    rw [dP_odd, dP_even, ωP_odd, ωP_even]
    ring
  have hal : al (2 * K + 1) (dP a) (ωP w) δ s1 (2 * K + 1) = -s1 / δ := by
    simp only [al]
    rw [hsum0, hRN]
    ring
  have hR1 : R (2 * K + 1) (dP a) δ 1 = δ + ∑ k ∈ Finset.range K, 2 * a k := by
    unfold R
    rw [pair_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dP_odd, dP_even]
    ring
  have hcs : ∑ j ∈ Finset.Ico 1 (2 * K + 1),
      (dP a j : ℂ) * Complex.exp (((ωP w j * t : ℝ) : ℂ) * Complex.I) =
      ((∑ k ∈ Finset.range K, 2 * a k * Real.cos ((2 * k + 1) * w * t) : ℝ) : ℂ) := by
    rw [pair_sum]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dP_odd, dP_even, ωP_odd, ωP_even, Complex.cos]
    push_cast
    ring_nf
  simp only [track, rimPoint, AA, cc]
  rw [hal, hRN, hcs, hR1]
  generalize hC : (∑ k ∈ Finset.range K, 2 * a k * Real.cos ((2 * k + 1) * w * t)) = C
  generalize hψ : (-s1 / δ * t + 0) = ψ
  have hψ' : ψ = -(s1 * t / δ) := by rw [← hψ]; ring
  constructor
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_im]
    rw [hψ', Real.sin_neg]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.mul_im]
    rw [hψ', Real.cos_neg, ← hC]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring

open OMA.S_mo_75205 in
theorem im_nonneg (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (hn : 1 ≤ n)
    (hrn : 0 < r n) (hR : IsRolling n r s c A) (t : ℝ) : 0 ≤ (track n r c A t).im := by
  have hc : ∀ i, 1 ≤ i → i ≤ n → ‖c i t - c 1 t‖ ≤ r 1 - r i := by
    intro i h1
    induction i, h1 using Nat.le_induction with
    | base => intro _; simp
    | succ i h1 ih =>
      intro hi
      have h2 := (hR.2.2 i h1 (by omega) t).2
      calc ‖c (i + 1) t - c 1 t‖ = ‖(c (i + 1) t - c i t) + (c i t - c 1 t)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖c (i + 1) t - c i t‖ + ‖c i t - c 1 t‖ := norm_add_le _ _
        _ ≤ (r i - r (i + 1)) + (r 1 - r i) := by rw [h2]; linarith [ih (by omega)]
        _ = r 1 - r (i + 1) := by ring
  have h1 := hc n hn le_rfl
  have hc1 := (hR.2.1 t).1
  have htr : ‖track n r c A t - c n t‖ = r n := by
    simp only [track, rimPoint, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrn, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hle : ‖track n r c A t - c 1 t‖ ≤ r 1 := by
    calc ‖track n r c A t - c 1 t‖ = ‖(track n r c A t - c n t) + (c n t - c 1 t)‖ := by
          rw [sub_add_sub_cancel]
      _ ≤ ‖track n r c A t - c n t‖ + ‖c n t - c 1 t‖ := norm_add_le _ _
      _ ≤ r n + (r 1 - r n) := by rw [htr]; linarith
      _ = r 1 := by ring
  have him : (c 1 t).im = r 1 := by rw [hc1]; simp
  have h3 := Complex.abs_im_le_norm (track n r c A t - c 1 t)
  rw [Complex.sub_im, him] at h3
  have h4 := (abs_le.1 (h3.trans hle)).1
  linarith

open OMA.S_mo_75205 in
theorem assemble (m X ε : ℝ) (hX : 0 < X) (hm : 0 ≤ m) (hε : 0 < ε) (K : ℕ) (a : ℕ → ℝ)
    (w : ℝ) (ha : ∀ k, k < K → 0 < a k)
    (happrox : ∀ t, 0 ≤ t → t ≤ X →
      |∑ k ∈ Finset.range K, 2 * a k * (1 - Real.cos ((2 * k + 1) * w * t)) - m * t| ≤ ε / 2) :
    ∃ (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (T : ℝ),
      1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧
      IsRolling n r s c A ∧ 0 ≤ T ∧
      (∀ t ∈ Set.Icc 0 T, 0 ≤ (track n r c A t).re ∧ (track n r c A t).re ≤ X ∧
        |(track n r c A t).im - (fun x => m * x) (track n r c A t).re| < ε) ∧
      (track n r c A T).re = X := by
  obtain ⟨j, hj⟩ := exists_nat_gt ((2 + m) * X / (π * ε))
  have hj0 : (0 : ℝ) < j := lt_of_le_of_lt (by positivity) hj
  set δ := X / (2 * π * j) with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : (2 + m) * δ < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)] at hj
    rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hXδ : X / δ = (2 * j : ℕ) * π := by
    rw [hδdef]; push_cast; field_simp
  have hd : ∀ j', 1 ≤ j' → j' < 2 * K + 1 → 0 < dP a j' := fun j' h1 h2 =>
    ha _ (by omega)
  refine ⟨2 * K + 1, R (2 * K + 1) (dP a) δ, sp (2 * K + 1) (dP a) (ωP w) δ 1,
    cc (2 * K + 1) (dP a) (ωP w) δ 1, AA (2 * K + 1) (dP a) (ωP w) δ 1, X, by omega, ?_, ?_,
    rolling _ _ _ _ _ hδ hd, hX.le, ?_, ?_⟩
  · intro i h1 hi
    rw [R_succ _ _ _ i hi]
    linarith [hd i h1 hi]
  · simp [R, hδ]
  · rintro t ⟨ht0, htX⟩
    obtain ⟨hre, him⟩ := track_formula K a w δ 1 hδ t
    rw [hre, him]
    simp only [one_mul]
    have hs1 : Real.sin (t / δ) ≤ t / δ := Real.sin_le (by positivity)
    have hs2 : δ * Real.sin (t / δ) ≤ t := by
      calc δ * Real.sin (t / δ) ≤ δ * (t / δ) := mul_le_mul_of_nonneg_left hs1 hδ.le
        _ = t := by field_simp
    have hsX : Real.sin (X / δ) = 0 := by rw [hXδ]; exact Real.sin_nat_mul_pi _
    have hlip := Real.abs_sin_sub_sin_le (X / δ) (t / δ)
    rw [hsX, zero_sub, abs_neg] at hlip
    have hXt : |X / δ - t / δ| = (X - t) / δ := by
      rw [← sub_div, abs_div, abs_of_pos hδ, abs_of_nonneg (by linarith)]
    have hlip2 : |Real.sin (t / δ)| ≤ (X - t) / δ := hXt ▸ hlip
    refine ⟨by linarith, ?_, ?_⟩
    · have : -(X - t) ≤ δ * Real.sin (t / δ) := by
        have h := (abs_le.1 hlip2).1
        have : δ * (-((X - t) / δ)) ≤ δ * Real.sin (t / δ) := mul_le_mul_of_nonneg_left h hδ.le
        rw [show δ * (-((X - t) / δ)) = -(X - t) by field_simp] at this
        exact this
      linarith
    · have hA := abs_le.1 (happrox t ht0 htX)
      have hcos1 := Real.neg_one_le_cos (t / δ)
      have hcos2 := Real.cos_le_one (t / δ)
      have hsin := abs_le.1 (Real.abs_sin_le_one (t / δ))
      have hmd : 0 ≤ m * δ := mul_nonneg hm hδ.le
      have e1 : 0 ≤ δ * (1 - Real.cos (t / δ)) := mul_nonneg hδ.le (by linarith)
      have e2 : δ * (1 - Real.cos (t / δ)) ≤ 2 * δ := by nlinarith
      have e3 : -(m * δ) ≤ m * δ * Real.sin (t / δ) := by nlinarith
      have e4 : m * δ * Real.sin (t / δ) ≤ m * δ := by nlinarith
      rw [abs_lt]
      constructor <;> nlinarith
  · obtain ⟨hre, -⟩ := track_formula K a w δ 1 hδ X
    rw [hre]
    have hsX : Real.sin (1 * X / δ) = 0 := by rw [one_mul, hXδ]; exact Real.sin_nat_mul_pi _
    rw [hsX]
    ring

end OMA.X_mo_75205

theorem OMA.solution : type_of% @OMA.S_mo_75205.main := by
  intro m X hX
  constructor
  · intro hA
    by_contra hm
    push_neg at hm
    obtain ⟨n, r, s, c, A, T, hn, -, hrn, hR, hT, htube, hend⟩ := hA (-m * X) (by nlinarith)
    have h := (htube T ⟨hT, le_rfl⟩).2.2
    simp only at h
    rw [hend] at h
    have h1 := OMA.X_mo_75205.im_nonneg n r s c A hn hrn hR T
    have h2 := (abs_lt.1 h).2
    linarith
  · intro hm ε hε
    rcases hm.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact OMA.X_mo_75205.assemble 0 X ε hX le_rfl hε 0 (fun _ => 1) 0
        (fun k hk => absurd hk (Nat.not_lt_zero _)) (fun t _ _ => by simp; positivity)
    · have hpi := Real.pi_pos
      set c := 4 * m * X / Real.pi ^ 2 with hcdef
      have hc : 0 < c := by positivity
      obtain ⟨K, hK⟩ := exists_nat_gt (2 * c / ε)
      have hK0 : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
      have hK1 : 1 ≤ K := by exact_mod_cast hK0
      refine OMA.X_mo_75205.assemble m X ε hX hm hε K (fun k => c / (2 * (2 * k + 1) ^ 2))
        (Real.pi / X) (fun k _ => by positivity) ?_
      intro t ht0 htX
      set θ := Real.pi / X * t with hθdef
      have hθ0 : 0 ≤ θ := by positivity
      have hθπ : θ ≤ Real.pi := by
        rw [hθdef, div_mul_eq_mul_div, div_le_iff₀ hX]
        nlinarith
      have hG := OMA.X_mo_75205.G_bound θ hθ0 hθπ K hK1
      have hs : ∑ k ∈ Finset.range K, 2 * (c / (2 * (2 * (k : ℝ) + 1) ^ 2)) *
          (1 - Real.cos ((2 * k + 1) * (Real.pi / X) * t)) =
          c * ∑ k ∈ Finset.range K, (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hθdef, ← mul_assoc]
        field_simp
      have hmt : m * t = c * (Real.pi * θ / 4) := by
        rw [hcdef, hθdef]
        field_simp
      rw [hs, hmt, ← mul_sub, abs_mul, abs_of_pos hc]
      calc c * |∑ k ∈ Finset.range K, (1 - Real.cos ((2 * k + 1) * θ)) / (2 * k + 1 : ℝ) ^ 2
            - Real.pi * θ / 4| ≤ c * (1 / K) := mul_le_mul_of_nonneg_left hG hc.le
        _ ≤ ε / 2 := by
          rw [div_lt_iff₀ hε] at hK
          rw [mul_one_div, div_le_iff₀ hK0]
          linarith
