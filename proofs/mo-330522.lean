import OMAStatements.S_mo_330522
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_330522.Aux

open OMA.S_mo_330522

/-! Part 1 -/

theorem p1_bracket (X Y : Mat3) (hX : isGPrimeC X) (hY : isGPrimeC Y) :
    isGPrimeC (lieBracket3 X Y) := by
  obtain ⟨hX0, hX01, hX02, hX10, hX20⟩ := hX
  obtain ⟨hY0, hY01, hY02, hY10, hY20⟩ := hY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [isSl3, lieBracket3, matMul3, Pi.sub_apply, hX01, hX02, hX10, hX20, hY01, hY02,
      hY10, hY20] <;> ring

theorem p1_sigma (X : Mat3) (hX : isGPrimeC X) : isGPrimeC (sigmaSu21 X) := by
  obtain ⟨hX0, hX01, hX02, hX10, hX20⟩ := hX
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [isSl3, sigmaSu21, sigJ, hX01, hX02, hX10, hX20, map_zero, mul_zero]
  have : starRingEnd ℂ (X 0 0 + X 1 1 + X 2 2) = 0 := by rw [hX0, map_zero]
  simp only [map_add] at this
  linear_combination -this

theorem p1_Z0 : isGPrimeC Z0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [isSl3, Z0] <;> norm_num

theorem p1_Z0_comm (X : Mat3) (hX : isKC X) : lieBracket3 Z0 X = 0 := by
  obtain ⟨_, h02, h12, h20, h21⟩ := hX
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Z0, h02, h12, h20, h21] <;> ring

theorem p1_E12 : isGPrimeC (Emat 1 2) ∧ isPPlus (Emat 1 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [isSl3, Emat]

theorem p1_E21 : isGPrimeC (Emat 2 1) ∧ isPMinus (Emat 2 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [isSl3, Emat]

/-! τ coefficients -/

noncomputable def alpha (X : Mat3) (m : ℕ) : ℂ :=
  3 * X 0 0 + (-2 - (m : ℂ)) * X 1 1 + (-1 + (m : ℂ)) * X 2 2

theorem tauAct_add_u (X : Mat3) (a b : ℕ →₀ ℂ) : τAct X (a + b) = τAct X a + τAct X b := by
  unfold τAct
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

theorem tauAct_single (X : Mat3) (k : ℕ) (c : ℂ) :
    τAct X (Finsupp.single k c) = c • τBasisAct X k := by
  unfold τAct
  exact Finsupp.sum_single_index (zero_smul _ _)

theorem tauAct_zero (X : Mat3) : τAct X 0 = 0 := by
  unfold τAct; exact Finsupp.sum_zero_index

theorem basis_apply (X : Mat3) (k m : ℕ) :
    τBasisAct X k m = alpha X m * (Finsupp.single k (1 : ℂ)) m +
      (m : ℂ) * X 2 1 * (Finsupp.single k (1 : ℂ)) (m - 1) +
      (-((m : ℂ) + 1) * X 1 2) * (Finsupp.single k (1 : ℂ)) (m + 1) := by
  cases k <;> cases m <;>
    simp only [τBasisAct, Finsupp.add_apply, Finsupp.single_apply, alpha, Nat.add_sub_cancel,
      Nat.zero_sub, Finsupp.coe_zero, Pi.zero_apply, add_left_inj] <;>
    split_ifs <;> (first | omega | contradiction | (exfalso; simp_all; done) | (subst_vars; push_cast; ring) | (push_cast; ring))

theorem tau_apply (X : Mat3) (w : ℕ →₀ ℂ) (m : ℕ) :
    τAct X w m = alpha X m * w m + (m : ℂ) * X 2 1 * w (m - 1) +
      (-((m : ℂ) + 1) * X 1 2) * w (m + 1) := by
  induction w using Finsupp.induction_linear with
  | zero => rw [tauAct_zero]; simp
  | add a b ha hb => rw [tauAct_add_u, Finsupp.add_apply, ha, hb]; simp only [Finsupp.add_apply]; ring
  | single k c =>
    rw [tauAct_single, Finsupp.smul_apply, basis_apply, smul_eq_mul]
    simp only [Finsupp.single_apply]
    split_ifs <;> ring

/-! inner product -/

theorem ip_eq_sum (u v : ℕ →₀ ℂ) (S : Finset ℕ) (h : u.support ⊆ S) :
    τIp u v = ∑ k ∈ S, starRingEnd ℂ (u k) * v k := by
  unfold τIp
  exact Finsupp.sum_of_support_subset u h _ (fun i _ => by simp)

theorem ip_add_left (a b v : ℕ →₀ ℂ) : τIp (a + b) v = τIp a v + τIp b v := by
  unfold τIp
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul])

theorem ip_smul_left (c : ℂ) (a v : ℕ →₀ ℂ) : τIp (c • a) v = starRingEnd ℂ c * τIp a v := by
  unfold τIp
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [smul_eq_mul, map_mul]; ring

theorem ip_single_left (k : ℕ) (c : ℂ) (v : ℕ →₀ ℂ) :
    τIp (Finsupp.single k c) v = starRingEnd ℂ c * v k := by
  unfold τIp
  exact Finsupp.sum_single_index (by simp)

theorem ip_zero_left (v : ℕ →₀ ℂ) : τIp 0 v = 0 := by
  unfold τIp; exact Finsupp.sum_zero_index

theorem ip_herm : isHermitianIP τIp := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w
    unfold τIp
    rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.add_apply, mul_add]
  · intro u c v
    unfold τIp
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_apply, smul_eq_mul]; ring
  · intro u v
    rw [ip_eq_sum v u (u.support ∪ v.support) Finset.subset_union_right,
      ip_eq_sum u v (u.support ∪ v.support) Finset.subset_union_left, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Complex.conj_conj]; ring
  · intro u
    have hs : τIp u u = ((∑ k ∈ u.support, Complex.normSq (u k) : ℝ) : ℂ) := by
      rw [ip_eq_sum u u u.support (subset_refl _), Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.normSq_eq_conj_mul_self]
    have hnn : 0 ≤ ∑ k ∈ u.support, Complex.normSq (u k) :=
      Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
    refine ⟨by rw [hs, Complex.ofReal_im], by rw [hs, Complex.ofReal_re]; exact hnn, ?_⟩
    constructor
    · intro h
      rw [hs, Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Complex.normSq_nonneg _)] at h
      ext k
      by_contra hk
      have hk' : k ∈ u.support := Finsupp.mem_support_iff.mpr hk
      exact hk (Complex.normSq_eq_zero.mp (h k hk'))
    · rintro rfl
      exact ip_zero_left 0

/-! Lie representation -/

theorem tau_lie : isLieRepOn isGPrimeC τAct := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y _ _ u
    ext m
    simp only [Finsupp.add_apply, tau_apply, alpha, Pi.add_apply]; ring
  · intro c X _ u
    ext m
    simp only [Finsupp.smul_apply, tau_apply, alpha, Pi.smul_apply, smul_eq_mul]; ring
  · intro X _ u v
    exact tauAct_add_u X u v
  · intro X _ c u
    ext m
    simp only [Finsupp.smul_apply, tau_apply, smul_eq_mul]; ring
  · intro X Y hX hY u
    obtain ⟨_, hX01, hX02, hX10, hX20⟩ := hX
    obtain ⟨_, hY01, hY02, hY10, hY20⟩ := hY
    ext m
    simp only [Finsupp.sub_apply, tau_apply, alpha, lieBracket3, matMul3, Pi.sub_apply,
      hX01, hX02, hX10, hX20, hY01, hY02, hY10, hY20]
    cases m with
    | zero => simp; ring
    | succ n => simp only [Nat.add_sub_cancel]; push_cast; ring

theorem tau_unitary (X : Mat3) (hX : isGPrime X) (u v : ℕ →₀ ℂ) :
    τIp (τAct X u) v = -τIp u (τAct X v) := by
  obtain ⟨_, hs⟩ := hX
  have c00 : starRingEnd ℂ (X 0 0) = -X 0 0 := by
    have := congrFun (congrFun hs 0) 0
    simp only [sigmaSu21, sigJ] at this
    linear_combination -this
  have c11 : starRingEnd ℂ (X 1 1) = -X 1 1 := by
    have := congrFun (congrFun hs 1) 1
    simp only [sigmaSu21, sigJ] at this
    linear_combination -this
  have c22 : starRingEnd ℂ (X 2 2) = -X 2 2 := by
    have := congrFun (congrFun hs 2) 2
    simp only [sigmaSu21, sigJ] at this
    linear_combination -this
  have c21 : starRingEnd ℂ (X 2 1) = X 1 2 := by
    have := congrFun (congrFun hs 1) 2
    simp only [sigmaSu21, sigJ] at this
    linear_combination this
  have c12 : starRingEnd ℂ (X 1 2) = X 2 1 := by
    have := congrFun (congrFun hs 2) 1
    simp only [sigmaSu21, sigJ] at this
    linear_combination this
  induction u using Finsupp.induction_linear with
  | zero => rw [tauAct_zero, ip_zero_left, ip_zero_left, neg_zero]
  | add a b ha hb => rw [tauAct_add_u, ip_add_left, ip_add_left, ha, hb]; ring
  | single k c =>
    rw [tauAct_single, ip_smul_left, ip_single_left, tau_apply]
    cases k with
    | zero =>
      simp only [τBasisAct, ip_add_left, ip_single_left, ip_zero_left, alpha]
      simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, Complex.conj_natCast, map_one,
        c00, c11, c22, c21, Nat.cast_zero, map_zero]
      ring
    | succ n =>
      simp only [τBasisAct, ip_add_left, ip_single_left, alpha]
      simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, Complex.conj_natCast, map_one,
        c00, c11, c22, c21, c12, Nat.add_sub_cancel]
      push_cast
      ring

/-! irreducibility -/

theorem E12_apply (w : ℕ →₀ ℂ) (m : ℕ) :
    τAct (Emat 1 2) w m = -((m : ℂ) + 1) * w (m + 1) := by
  rw [tau_apply]; simp [alpha, Emat]

theorem E21_single (k : ℕ) :
    τAct (Emat 2 1) (Finsupp.single k 1) = ((k : ℂ) + 1) • Finsupp.single (k + 1) 1 := by
  ext m
  rw [tau_apply, Finsupp.smul_apply, smul_eq_mul]
  cases m with
  | zero => simp [alpha, Emat]
  | succ n =>
    simp only [Nat.add_sub_cancel]
    by_cases hk : k = n
    · subst hk; simp [alpha, Emat]
    · have hk' : k + 1 ≠ n + 1 := by omega
      simp [alpha, Emat, Finsupp.single_apply, hk, hk', Ne.symm hk, Ne.symm hk']

theorem tau_irred : isIrredRepOn isGPrimeC τAct := by
  refine ⟨⟨Finsupp.single 0 1, by simp⟩, ?_⟩
  intro P h0 hadd hsmul hX ⟨w, hw0, hPw⟩
  have h12 : isGPrimeC (Emat 1 2) := p1_E12.1
  have h21 : isGPrimeC (Emat 2 1) := p1_E21.1
  -- lowering
  have lower : ∀ j : ℕ, ∀ w : ℕ →₀ ℂ, (∀ m, j < m → w m = 0) → w j ≠ 0 → P w →
      P (Finsupp.single 0 1) := by
    intro j
    induction j with
    | zero =>
      intro w hw hwj hP
      have : w = Finsupp.single 0 (w 0) := by
        ext m
        cases m with
        | zero => simp
        | succ n => rw [hw (n + 1) (by omega)]; simp
      have h2 : Finsupp.single 0 (1 : ℂ) = (w 0)⁻¹ • Finsupp.single 0 (w 0) := by
        rw [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hwj]
      rw [h2, ← this]
      exact hsmul _ _ hP
    | succ j ih =>
      intro w hw hwj hP
      apply ih (τAct (Emat 1 2) w)
      · intro m hm
        rw [E12_apply, hw (m + 1) (by omega), mul_zero]
      · rw [E12_apply]
        apply mul_ne_zero _ hwj
        rw [neg_ne_zero]
        exact_mod_cast Nat.succ_ne_zero j
      · exact hX _ h12 _ hP
  have hne : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr hw0
  have he0 : P (Finsupp.single 0 1) := by
    apply lower (w.support.max' hne) w
    · intro m hm
      by_contra hc
      have := w.support.le_max' m (Finsupp.mem_support_iff.mpr hc)
      omega
    · exact Finsupp.mem_support_iff.mp (w.support.max'_mem hne)
    · exact hPw
  have hek : ∀ k : ℕ, P (Finsupp.single k 1) := by
    intro k
    induction k with
    | zero => exact he0
    | succ k ih =>
      have := hsmul (((k : ℂ) + 1)⁻¹) _ (hX _ h21 _ ih)
      rw [E21_single, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k),
        one_smul] at this
      exact this
  intro u
  induction u using Finsupp.induction_linear with
  | zero => exact h0
  | add a b ha hb => exact hadd _ _ ha hb
  | single k c =>
    have := hsmul c _ (hek k)
    rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at this

theorem tau_E12_e0 : τAct (Emat 1 2) (Finsupp.single 0 (1 : ℂ)) = 0 := by
  ext m
  rw [E12_apply]
  simp

theorem tau_Z0_e0 : τAct Z0 (Finsupp.single 0 (1 : ℂ)) = (3 : ℂ) • Finsupp.single 0 (1 : ℂ) := by
  ext m
  rw [tau_apply, Finsupp.smul_apply, smul_eq_mul]
  cases m with
  | zero => simp [alpha, Z0]; try norm_num
  | succ n => simp [alpha, Z0]

theorem part1 :
    (∀ X Y, isGPrimeC X → isGPrimeC Y → isGPrimeC (lieBracket3 X Y)) ∧
      (∀ X, isGPrimeC X → isGPrimeC (sigmaSu21 X)) ∧
      isGPrimeC Z0 ∧
      (∀ X, isKC X → lieBracket3 Z0 X = 0) ∧
      (isGPrimeC (Emat 1 2) ∧ isPPlus (Emat 1 2)) ∧
      (isGPrimeC (Emat 2 1) ∧ isPMinus (Emat 2 1)) :=
  ⟨p1_bracket, p1_sigma, p1_Z0, p1_Z0_comm, p1_E12, p1_E21⟩

theorem part2 :
    isUnitaryRepOn isGPrimeC isGPrime τIp τAct ∧
      isIrredRepOn isGPrimeC τAct ∧
      τAct (Emat 1 2) (Finsupp.single 0 (1 : ℂ)) = 0 ∧
      τAct Z0 (Finsupp.single 0 (1 : ℂ)) = (3 : ℂ) • Finsupp.single 0 (1 : ℂ) :=
  ⟨⟨ip_herm, tau_lie, tau_unitary⟩, tau_irred, tau_E12_e0, tau_Z0_e0⟩

/-! Part 3 -/

section P3
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem ipl_add (ip : V → V → ℂ) (hh : isHermitianIP ip) (a b v : V) :
    ip (a + b) v = ip a v + ip b v := by
  obtain ⟨hadd, _, hconj, _⟩ := hh
  rw [hconj v (a + b), hadd, map_add, ← hconj, ← hconj]

theorem ipl_smul (ip : V → V → ℂ) (hh : isHermitianIP ip) (c : ℂ) (a v : V) :
    ip (c • a) v = starRingEnd ℂ c * ip a v := by
  obtain ⟨_, hsmul, hconj, _⟩ := hh
  rw [hconj v (c • a), hsmul, map_mul, ← hconj]

theorem rho_zero (ρ : Mat3 → V → V) (hl : isLieRepOn isSl3 ρ) (X : Mat3) (hX : isSl3 X) :
    ρ X 0 = 0 := by
  have := hl.2.2.2.1 X hX 0 0
  rwa [zero_smul, zero_smul] at this

theorem adjoint (ip : V → V → ℂ) (ρ : Mat3 → V → V) (hu : isUnitaryRepOn isSl3 isSu21 ip ρ)
    (P Q : Mat3) (hP : isSl3 P) (hQ : isSl3 Q) (h1 : isSu21 (P + Q))
    (h2 : isSu21 (Complex.I • P + (-Complex.I) • Q)) (u v : V) :
    ip (ρ Q u) v = -ip u (ρ P v) := by
  obtain ⟨hh, hl, hskew⟩ := hu
  obtain ⟨haddX, hsmulX, _, _, _⟩ := hl
  have hIP : isSl3 (Complex.I • P) := by
    unfold isSl3 at *; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination Complex.I * hP
  have hIQ : isSl3 ((-Complex.I) • Q) := by
    unfold isSl3 at *; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination -Complex.I * hQ
  have e1 := hskew _ h1 u v
  rw [haddX P Q hP hQ, haddX P Q hP hQ, ipl_add ip hh, hh.1] at e1
  have e2 := hskew _ h2 u v
  rw [haddX _ _ hIP hIQ, haddX _ _ hIP hIQ, hsmulX _ _ hP, hsmulX _ _ hQ, hsmulX _ _ hP,
    hsmulX _ _ hQ, ipl_add ip hh, ipl_smul ip hh, ipl_smul ip hh, hh.1, hh.2.1, hh.2.1] at e2
  simp only [map_neg, Complex.conj_I] at e2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * e1 - (Complex.I / 2) * e2 +
    (1 / 2 : ℂ) * (ip (ρ Q u) v + ip u (ρ P v) - ip u (ρ Q v) - ip (ρ P u) v) * hI

theorem ineq (ip : V → V → ℂ) (ρ : Mat3 → V → V) (hu : isUnitaryRepOn isSl3 isSu21 ip ρ)
    (v0 : V) (hv0 : v0 ≠ 0) (l0 l1 l2 : ℝ)
    (hH : ∀ h0 h1 h2 : ℂ, h0 + h1 + h2 = 0 →
      ρ (Hdiag h0 h1 h2) v0 = (h0 * (l0 : ℂ) + h1 * (l1 : ℂ) + h2 * (l2 : ℂ)) • v0)
    (P Q : Mat3) (hP : isSl3 P) (hQ : isSl3 Q) (h1 : isSu21 (P + Q))
    (h2 : isSu21 (Complex.I • P + (-Complex.I) • Q)) (hPv : ρ P v0 = 0)
    (a0 a1 a2 : ℝ) (ha : a0 + a1 + a2 = 0)
    (hbr : lieBracket3 P Q = Hdiag (a0 : ℂ) (a1 : ℂ) (a2 : ℂ)) :
    a0 * l0 + a1 * l1 + a2 * l2 ≤ 0 := by
  have hadj := adjoint ip ρ hu P Q hP hQ h1 h2 v0 (ρ Q v0)
  have hbr2 := hu.2.1.2.2.2.2 P Q hP hQ v0
  rw [hbr, hH _ _ _ (by exact_mod_cast ha), hPv, rho_zero ρ hu.2.1 Q hQ, sub_zero] at hbr2
  rw [← hbr2, hu.1.2.1] at hadj
  obtain ⟨him, hre, hz⟩ := hu.1.2.2.2 v0
  obtain ⟨him', hre', _⟩ := hu.1.2.2.2 (ρ Q v0)
  have hpos : 0 < (ip v0 v0).re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · exfalso; apply hv0; rw [← hz]; exact Complex.ext h.symm him
  have := congrArg Complex.re hadj
  simp only [Complex.neg_re, Complex.mul_re, him, mul_zero, sub_zero] at this
  have hre2 : ((a0 : ℂ) * l0 + (a1 : ℂ) * l1 + (a2 : ℂ) * l2).re = a0 * l0 + a1 * l1 + a2 * l2 := by
    simp
  rw [hre2] at this
  nlinarith

theorem su21_12a : isSu21 (Emat 1 2 + Emat 2 1) := by
  refine ⟨by simp [isSl3, Emat], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]

theorem su21_12b : isSu21 (Complex.I • Emat 1 2 + (-Complex.I) • Emat 2 1) := by
  refine ⟨by simp [isSl3, Emat], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]

theorem su21_02a : isSu21 (Emat 0 2 + Emat 2 0) := by
  refine ⟨by simp [isSl3, Emat], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]

theorem su21_02b : isSu21 (Complex.I • Emat 0 2 + (-Complex.I) • Emat 2 0) := by
  refine ⟨by simp [isSl3, Emat], ?_⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaSu21, sigJ, Emat]

theorem br_12 : lieBracket3 (Emat 1 2) (Emat 2 1) = Hdiag ((0 : ℝ) : ℂ) ((1 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Hdiag]

theorem br_02 : lieBracket3 (Emat 0 2) (Emat 2 0) = Hdiag ((1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) ((-1 : ℝ) : ℂ) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Hdiag]

theorem sl3_E (a b : Fin 3) (h : a ≠ b) : isSl3 (Emat a b) := by
  fin_cases a <;> fin_cases b <;> simp_all [isSl3, Emat]

theorem brZ_10 : lieBracket3 Z0 (Emat 1 0) = ((-3 * (0 : ℕ) : ℝ) : ℂ) • Emat 1 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Z0]

theorem brZ_20 : lieBracket3 Z0 (Emat 2 0) = ((-3 * (1 : ℕ) : ℝ) : ℂ) • Emat 2 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Z0] <;> norm_num

theorem brZ_21 : lieBracket3 Z0 (Emat 2 1) = ((-3 * (1 : ℕ) : ℝ) : ℂ) • Emat 2 1 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [lieBracket3, matMul3, Emat, Z0] <;> norm_num

theorem Z0_eq : Z0 = Hdiag 1 1 (-2) := rfl

theorem Z0_sl3 : isSl3 Z0 := p1_Z0.1

def Top (ρ : Mat3 → V → V) (hl : isLieRepOn isSl3 ρ) : V →ₗ[ℂ] V where
  toFun := ρ Z0
  map_add' := hl.2.2.1 Z0 Z0_sl3
  map_smul' := hl.2.2.2.1 Z0 Z0_sl3

theorem lower_step (ρ : Mat3 → V → V) (hl : isLieRepOn isSl3 ρ) (l2 : ℝ)
    (E : Mat3) (hE : isSl3 E) (s : ℕ) (hbr : lieBracket3 Z0 E = ((-3 * (s : ℕ) : ℝ) : ℂ) • E)
    (u : V) (hu : u ∈ ⨆ n : ℕ, Module.End.eigenspace (Top ρ hl) (((-3 * l2 - 3 * n : ℝ)) : ℂ)) :
    ρ E u ∈ ⨆ n : ℕ, Module.End.eigenspace (Top ρ hl) (((-3 * l2 - 3 * n : ℝ)) : ℂ) := by
  refine Submodule.iSup_induction _ (motive := fun x => ρ E x ∈ _) hu ?_ ?_ ?_
  · intro n x hx
    apply Submodule.mem_iSup_of_mem (n + s)
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have hb := hl.2.2.2.2 Z0 E Z0_sl3 hE x
    rw [hbr, hl.2.1 _ E hE] at hb
    show ρ Z0 (ρ E x) = _
    have hx' : ρ Z0 x = _ := hx
    rw [hx', hl.2.2.2.1 E hE] at hb
    rw [eq_sub_iff_add_eq] at hb
    rw [← hb, ← add_smul]
    congr 1
    push_cast; ring
  · show ρ E 0 ∈ _
    rw [rho_zero ρ hl E hE]; exact Submodule.zero_mem _
  · intro x y hx hy
    show ρ E (x + y) ∈ _
    rw [hl.2.2.1 E hE]; exact Submodule.add_mem _ hx hy

theorem part3 (V : Type) [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (ρ : Mat3 → V → V)
    (h : isUnitaryHoloSu21 ip ρ) (w : V) (c : ℝ) (hw : w ≠ 0) (hc : ρ Z0 w = (c : ℂ) • w) :
    c ≤ 0 := by
  obtain ⟨hu, v0, l0, l1, l2, hv0, hsum, hH, h01, h02, h12, hind⟩ := h
  have hl := hu.2.1
  have i1 := ineq ip ρ hu v0 hv0 l0 l1 l2 hH (Emat 1 2) (Emat 2 1) (sl3_E 1 2 (by decide))
    (sl3_E 2 1 (by decide)) su21_12a su21_12b h12 0 1 (-1) (by norm_num) br_12
  have i2 := ineq ip ρ hu v0 hv0 l0 l1 l2 hH (Emat 0 2) (Emat 2 0) (sl3_E 0 2 (by decide))
    (sl3_E 2 0 (by decide)) su21_02a su21_02b h02 1 0 (-1) (by norm_num) br_02
  have hl2 : 0 ≤ l2 := by linarith
  set S := ⨆ n : ℕ, Module.End.eigenspace (Top ρ hl) (((-3 * l2 - 3 * n : ℝ)) : ℂ) with hS
  have hall : ∀ u, u ∈ S := by
    apply hind (fun u => u ∈ S) S.zero_mem (fun u v hu hv => S.add_mem hu hv)
      (fun c u hu => S.smul_mem c hu)
    · apply Submodule.mem_iSup_of_mem 0
      rw [Module.End.mem_eigenspace_iff]
      show ρ Z0 v0 = _
      rw [Z0_eq, hH 1 1 (-2) (by norm_num)]
      congr 1
      have : (l0 : ℂ) + l1 + l2 = 0 := by exact_mod_cast hsum
      push_cast
      linear_combination this
    · intro u hu
      exact ⟨lower_step ρ hl l2 _ (sl3_E 1 0 (by decide)) 0 brZ_10 u hu,
        lower_step ρ hl l2 _ (sl3_E 2 0 (by decide)) 1 brZ_20 u hu,
        lower_step ρ hl l2 _ (sl3_E 2 1 (by decide)) 1 brZ_21 u hu⟩
  by_contra hcpos
  push Not at hcpos
  have hwS := hall w
  have hwE : w ∈ Module.End.eigenspace (Top ρ hl) (c : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]; exact hc
  have hle : S ≤ ⨆ (j : ℂ) (_ : j ≠ (c : ℂ)), Module.End.eigenspace (Top ρ hl) j := by
    apply iSup_le
    intro n
    refine le_iSup₂_of_le (((-3 * l2 - 3 * n : ℝ)) : ℂ) ?_ le_rfl
    intro heq
    have := Complex.ofReal_injective heq
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hdisj := (Module.End.eigenspaces_iSupIndep (Top ρ hl)) (c : ℂ)
  rw [Submodule.disjoint_def] at hdisj
  exact hw (hdisj w hwE (hle hwS))

theorem part4 (V : Type) [AddCommGroup V] [Module ℂ V] (ip : V → V → ℂ) (ρ : Mat3 → V → V)
    (h : isUnitaryHoloSu21 ip ρ) (Φ : (ℕ →₀ ℂ) → V)
    (hadd : ∀ u v, Φ (u + v) = Φ u + Φ v) (hsmul : ∀ (c : ℂ) u, Φ (c • u) = c • Φ u)
    (hint : ∀ X, isGPrimeC X → ∀ u, Φ (τAct X u) = ρ X (Φ u)) : ∀ u, Φ u = 0 := by
  have hΦ0 : Φ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have he0 : Φ (Finsupp.single 0 1) = 0 := by
    by_contra hne
    have hz := hint Z0 p1_Z0 (Finsupp.single 0 1)
    rw [tau_Z0_e0, hsmul] at hz
    have := part3 V ip ρ h _ 3 hne (by rw [← hz]; push_cast; rfl)
    norm_num at this
  have hek : ∀ k : ℕ, Φ (Finsupp.single k 1) = 0 := by
    intro k
    induction k with
    | zero => exact he0
    | succ k ih =>
      have e : Finsupp.single (k + 1) (1 : ℂ) =
          ((k : ℂ) + 1)⁻¹ • τAct (Emat 2 1) (Finsupp.single k 1) := by
        rw [E21_single, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k),
          one_smul]
      rw [e, hsmul, hint _ p1_E21.1, ih, rho_zero ρ h.1.2.1 _ (sl3_E 2 1 (by decide)),
        smul_zero]
  intro u
  induction u using Finsupp.induction_linear with
  | zero => exact hΦ0
  | add a b ha hb => rw [hadd, ha, hb, add_zero]
  | single k c =>
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, hsmul, hek, smul_zero]

end P3

end OMA.S_mo_330522.Aux

open OMA.S_mo_330522 OMA.S_mo_330522.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_330522.main :=
  ⟨part1, part2, fun V _ _ ip ρ h w c hw hc => part3 V ip ρ h w c hw hc,
    fun V _ _ ip ρ h Φ ha hs hi => part4 V ip ρ h Φ ha hs hi⟩
