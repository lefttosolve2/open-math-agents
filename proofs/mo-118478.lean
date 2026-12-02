import OMAStatements.S_mo_118478
import Mathlib

open OMA.S_mo_118478

private lemma diag_mul_cyc_mulVec {n : ℕ} (d v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((Matrix.diagonal d * cyc n).mulVec v) i = d i * v (i - 1) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin (n + 1),
      (Matrix.diagonal d * cyc n) i j * v j = if j = i - 1 then d i * v (i - 1) else 0 := by
    intro j
    rw [Matrix.diagonal_mul, cyc, Matrix.of_apply]
    by_cases h : j = i - 1
    · subst h
      simp
    · have hne : i ≠ j + 1 := fun heq => h (eq_sub_of_add_eq heq.symm)
      simp [h, hne]
  simp_rw [hterm]
  simp

private lemma spec_diag_mul_cyc {n : ℕ} (d : Fin (n + 1) → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    spec (Matrix.diagonal d * cyc n) = {μ : ℂ | μ ^ (n + 1) = ∏ i : Fin (n + 1), d i} := by
  have hd_ne : ∀ i, d i ≠ 0 := fun i h => by
    have := hd i; rw [h, norm_zero] at this; norm_num at this
  have hprod_ne : (∏ i : Fin (n + 1), d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne i
  ext μ
  simp only [spec, Set.mem_setOf_eq]
  constructor
  · rintro ⟨v, hv0, hmul⟩
    have hstep : ∀ i : Fin (n + 1), d i * v (i - 1) = μ * v i := fun i => by
      have := congrFun hmul i
      simpa [diag_mul_cyc_mulVec] using this
    have hv_ne : ∀ i : Fin (n + 1), v i ≠ 0 := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i0, hi0⟩ := hnot
      have hzero : ∀ k : ℕ, v (i0 - (k : Fin (n + 1))) = 0 := by
        intro k
        induction k with
        | zero => simpa using hi0
        | succ k ih =>
          have h := hstep (i0 - (k : Fin (n + 1)))
          rw [ih, mul_zero] at h
          have hv' : v (i0 - (k : Fin (n + 1)) - 1) = 0 := (mul_eq_zero.mp h).resolve_left (hd_ne _)
          simpa [Nat.cast_succ, sub_sub] using hv'
      apply hv0
      funext j
      have hj : ∃ k : ℕ, i0 - (k : Fin (n + 1)) = j := ⟨(i0 - j).val, by simp⟩
      obtain ⟨k, rfl⟩ := hj
      exact hzero k
    have hprod_eq : ∏ i : Fin (n + 1), (d i * v (i - 1)) = ∏ i : Fin (n + 1), (μ * v i) :=
      Finset.prod_congr rfl fun i _ => hstep i
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at hprod_eq
    have hshift : ∏ i : Fin (n + 1), v (i - 1) = ∏ i : Fin (n + 1), v i := by
      refine Fintype.prod_equiv (Equiv.subRight (1 : Fin (n + 1))) _ _ fun i => rfl
    rw [hshift] at hprod_eq
    have hvprod_ne : (∏ i : Fin (n + 1), v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hv_ne i
    exact (mul_right_cancel₀ hvprod_ne hprod_eq).symm
  · intro hμ
    have hμ_ne : μ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero n)] at hμ
      exact hprod_ne hμ.symm
    let v : Fin (n + 1) → ℂ := fun i =>
      (∏ j ∈ Finset.range i.val, d ⟨j + 1, by omega⟩) / μ ^ i.val
    refine ⟨v, ?_, ?_⟩
    · intro hv0
      have := congrFun hv0 0
      simp [v] at this
    · funext i
      rw [diag_mul_cyc_mulVec]
      dsimp only [Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i = 0
      · subst hi0
        have hsub : (0 : Fin (n + 1)) - 1 = ⟨n, Nat.lt_succ_self n⟩ := by
          ext
          simp [Fin.sub_def]
        rw [hsub]
        dsimp only [v]
        simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, pow_zero, div_one]
        have hprod_split : d 0 * ∏ j ∈ Finset.range n, d ⟨j + 1, by omega⟩ =
            ∏ j : Fin (n + 1), d j := by
          rw [Fin.prod_univ_succ]
          congr 1
          rw [← Fin.prod_univ_eq_prod_range (fun k : Fin n => d k.succ)]
          rfl
        rw [← mul_div_assoc, hprod_split, ← hμ, pow_succ]
        field_simp [hμ_ne]
      · have hpos : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hm_lt : m < n + 1 := by omega
        have hsub : i - 1 = ⟨m, hm_lt⟩ := by
          apply Fin.ext
          have : i = ⟨m + 1, by omega⟩ := Fin.ext hm
          subst this
          simp [Fin.sub_def]
          omega
        rw [hsub]
        dsimp only [v]
        rw [hm, Finset.prod_range_succ, pow_succ]
        have hi_eq : (⟨m + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hm.symm
        rw [hi_eq]
        field_simp [hμ_ne]

private lemma pow_eq_iff_primitive {n : ℕ} {a w μ : ℂ} (ha : a ≠ 0)
    (hw : IsPrimitiveRoot w (n + 1)) :
    μ ^ (n + 1) = a ^ (n + 1) ↔ ∃ k ∈ Finset.Icc 1 (n + 1), μ = w ^ k * a := by
  constructor
  · intro h
    have hdiv : (μ / a) ^ (n + 1) = 1 := by
      rw [div_pow, h, div_self (pow_ne_zero _ ha)]
    obtain ⟨k, hk_lt, hk_eq⟩ := hw.eq_pow_of_pow_eq_one hdiv
    by_cases hk0 : k = 0
    · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      rw [hw.pow_eq_one, one_mul]
      rw [hk0, pow_zero] at hk_eq
      exact (div_eq_one_iff_eq ha).mp hk_eq.symm
    · refine ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk_lt.le⟩, ?_⟩
      exact (eq_mul_of_div_eq_right ha hk_eq.symm).symm
  · rintro ⟨k, _, rfl⟩
    rw [mul_pow, ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_118478.main := by
  intro n
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    set P : ℂ := ∏ i : Fin (n + 1), d i
    have hPnorm : ‖P‖ = 1 := by
      rw [norm_prod]
      simp [hd]
    have hPne : P ≠ 0 := fun h => by rw [h, norm_zero] at hPnorm; norm_num at hPnorm
    set a : ℂ := Complex.exp ((Complex.arg P / (n + 1 : ℝ)) * Complex.I)
    have ha_norm : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have ha_ne : a ≠ 0 := Complex.exp_ne_zero _
    have ha_pow : a ^ (n + 1) = P := by
      dsimp only [a]
      rw [← Complex.exp_nat_mul]
      have harg : ((n + 1 : ℕ) : ℂ) * ((Complex.arg P / (n + 1 : ℝ)) * Complex.I) =
          (Complex.arg P : ℂ) * Complex.I := by
        push_cast
        have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hn]
      rw [harg]
      have := Complex.norm_mul_exp_arg_mul_I P
      rwa [hPnorm, Complex.ofReal_one, one_mul] at this
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n + 1))
    have hw : IsPrimitiveRoot w (n + 1) := Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
    refine ⟨a, w, ha_norm, hw, ?_⟩
    rw [spec_diag_mul_cyc d hd]
    ext μ
    simp only [Set.mem_setOf_eq]
    rw [← ha_pow]
    exact pow_eq_iff_primitive ha_ne hw
  · rintro ⟨a, w, ha_norm, hw, rfl⟩
    have ha_ne : a ≠ 0 := fun h => by rw [h, norm_zero] at ha_norm; norm_num at ha_norm
    let d : Fin (n + 1) → ℂ := fun i => if i = 0 then a ^ (n + 1) else 1
    have hd : ∀ i : Fin (n + 1), ‖d i‖ = 1 := fun i => by
      dsimp only [d]
      split_ifs
      · rw [norm_pow, ha_norm, one_pow]
      · exact norm_one
    have hprod : ∏ i : Fin (n + 1), d i = a ^ (n + 1) := by
      rw [Fin.prod_univ_succ]
      simp [d]
    refine ⟨d, hd, ?_⟩
    rw [spec_diag_mul_cyc d hd, hprod]
    ext μ
    simp only [Set.mem_setOf_eq]
    exact (pow_eq_iff_primitive ha_ne hw).symm
