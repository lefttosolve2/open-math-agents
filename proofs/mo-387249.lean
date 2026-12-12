import OMAStatements.S_mo_387249

namespace OMA.P_mo_387249

open OMA.S_mo_387249

private lemma fin2_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  decide

private lemma sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [fin2_univ, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma re_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-! ### Basic `mulVecC` and `innerC` identities -/

private lemma mulVecC_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    mulVecC A 0 = 0 := by
  funext i; simp [mulVecC]

private lemma mulVecC_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (-u) = -mulVecC A u := by
  funext i; simp [mulVecC, Finset.sum_neg_distrib]

private lemma mulVecC_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℂ) :
    mulVecC A (u + v) = mulVecC A u + mulVecC A v := by
  funext i; simp [mulVecC, mul_add, Finset.sum_add_distrib]

private lemma mulVecC_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (u : Fin n → ℂ) :
    mulVecC A (c • u) = c • mulVecC A u := by
  funext i
  simp only [mulVecC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mulVecC_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC (A * B) u = mulVecC A (mulVecC B u) := by
  funext i
  simp only [mulVecC, Matrix.mul_apply, ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma mulVecC_conjVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℂ) :
    mulVecC A (conjVec u) = conjVec (mulVecC A u) := by
  funext i
  simp [mulVecC, conjVec, map_sum, map_mul]

private lemma innerC_conj_symm {n : ℕ} (u v : Fin n → ℂ) :
    starRingEnd ℂ (innerC u v) = innerC v u := by
  simp only [innerC, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

private lemma innerC_smul_right {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    innerC u (c • v) = c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma innerC_smul_left {n : ℕ} (c : ℂ) (u v : Fin n → ℂ) :
    innerC (c • u) v = starRingEnd ℂ c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma innerC_add_left {n : ℕ} (u₁ u₂ v : Fin n → ℂ) :
    innerC (u₁ + u₂) v = innerC u₁ v + innerC u₂ v := by
  simp [innerC, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma innerC_add_right {n : ℕ} (u v₁ v₂ : Fin n → ℂ) :
    innerC u (v₁ + v₂) = innerC u v₁ + innerC u v₂ := by
  simp [innerC, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma innerC_zero_right {n : ℕ} (u : Fin n → ℂ) : innerC u 0 = 0 := by
  simp [innerC]

private lemma innerC_zero_left {n : ℕ} (v : Fin n → ℂ) : innerC 0 v = 0 := by
  simp [innerC]

private lemma innerC_self_re {n : ℕ} (u : Fin n → ℂ) :
    (innerC u u).re = ∑ i : Fin n, Complex.normSq (u i) := by
  rw [innerC, re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

private lemma innerC_self_re_eq_zero {n : ℕ} {u : Fin n → ℂ} (h : (innerC u u).re = 0) :
    u = 0 := by
  rw [innerC_self_re] at h
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), Complex.normSq (u i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (u i)).mp h
  funext i
  exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))

private lemma innerC_mulVecC_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (u v : Fin n → ℂ) :
    innerC u (mulVecC A v) = innerC (mulVecC A u) v := by
  simp only [innerC, mulVecC, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hA i j]
  ring

private lemma innerC_mulVecC_self_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (u : Fin n → ℂ) :
    starRingEnd ℂ (innerC u (mulVecC A u)) = innerC u (mulVecC A u) := by
  rw [innerC_conj_symm, innerC_mulVecC_symm hA]

private lemma psd_zero_imp_ker {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSymm A) (hpsd : IsPosSemiDef A) {v : Fin n → ℂ}
    (hv : (innerC v (mulVecC A v)).re = 0) : mulVecC A v = 0 := by
  have horth : ∀ w : Fin n → ℂ, (innerC w (mulVecC A v)).re = 0 := by
    intro w
    set b : ℝ := (innerC w (mulVecC A v)).re
    set c : ℝ := (innerC w (mulVecC A w)).re
    have hc : 0 ≤ c := hpsd w
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * b + t ^ 2 * c := by
      intro t
      have hge := hpsd (v + ((t : ℂ) • w))
      have hexp : innerC (v + ((t : ℂ) • w)) (mulVecC A (v + ((t : ℂ) • w))) =
          innerC v (mulVecC A v) +
            (t : ℂ) * (innerC v (mulVecC A w) + innerC w (mulVecC A v)) +
            ((t ^ 2 : ℝ) : ℂ) * innerC w (mulVecC A w) := by
        rw [mulVecC_add, mulVecC_smul, innerC_add_left, innerC_add_right, innerC_add_right,
          innerC_smul_right, innerC_smul_left, innerC_smul_left, innerC_smul_right,
          Complex.conj_ofReal]
        push_cast
        ring
      have hsym : (innerC v (mulVecC A w)).re = b := by
        have h1 : innerC v (mulVecC A w) = starRingEnd ℂ (innerC w (mulVecC A v)) := by
          rw [innerC_conj_symm, innerC_mulVecC_symm hA]
        rw [h1, Complex.conj_re]
      rw [hexp] at hge
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, hv, hsym] at hge
      have hrew : 0 + t * (b + b) + t ^ 2 * c = 2 * t * b + t ^ 2 * c := by ring
      rw [← hrew]
      exact hge
    by_contra hb
    set t : ℝ := -b / (c + 1)
    have h1 : 0 ≤ 2 * t * b + t ^ 2 * c := hquad t
    have h2 : 0 < c + 1 := add_pos_of_nonneg_of_pos hc zero_lt_one
    have h2_ne : c + 1 ≠ 0 := ne_of_gt h2
    have h3 : 2 * t * b + t ^ 2 * c = -(b ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
      have hden_ne : (c + 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2_ne
      apply (eq_div_iff hden_ne).mpr
      have ht : t * (c + 1) = -b := div_mul_cancel₀ (-b) h2_ne
      calc (2 * t * b + t ^ 2 * c) * (c + 1) ^ 2
          = 2 * (t * (c + 1)) * (c + 1) * b + (t * (c + 1)) ^ 2 * c := by ring
        _ = 2 * (-b) * (c + 1) * b + (-b) ^ 2 * c := by rw [ht]
        _ = -(b ^ 2 * (c + 2)) := by ring
    rw [h3] at h1
    have hnum : 0 < b ^ 2 * (c + 2) :=
      mul_pos (sq_pos_of_ne_zero hb) (add_pos_of_nonneg_of_pos hc zero_lt_two)
    have hden : 0 < (c + 1) ^ 2 := sq_pos_of_pos h2
    have hneg : -(b ^ 2 * (c + 2)) / (c + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
    exact not_lt_of_ge h1 hneg
  exact innerC_self_re_eq_zero (horth (mulVecC A v))

/-! ### Part 1: Fourfold spectral symmetry and squared operator reduction -/

private lemma part1 {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ) (μ : ℂ) (u v : Fin n → ℂ) :
    nlsOp L₀ L₁ (nlsOp L₀ L₁ (u, v)) = (-mulVecC (L₀ * L₁) u, -mulVecC (L₁ * L₀) v) ∧
    (nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) →
      nlsOp L₀ L₁ (u, -v) = ((-μ) • u, (-μ) • (-v)) ∧
      nlsOp L₀ L₁ (conjVec u, conjVec v) =
        ((starRingEnd ℂ μ) • conjVec u, (starRingEnd ℂ μ) • conjVec v) ∧
      nlsOp L₀ L₁ (conjVec u, -conjVec v) =
        ((-starRingEnd ℂ μ) • conjVec u, (-starRingEnd ℂ μ) • (-conjVec v)) ∧
      mulVecC (L₀ * L₁) u = (-(μ ^ 2)) • u ∧
      mulVecC (L₁ * L₀) v = (-(μ ^ 2)) • v) := by
  have hsq : nlsOp L₀ L₁ (nlsOp L₀ L₁ (u, v)) =
      (-mulVecC (L₀ * L₁) u, -mulVecC (L₁ * L₀) v) := by
    simp only [nlsOp, mulVecC_neg, mulVecC_mul]
  refine ⟨hsq, fun heig => ?_⟩
  have h1 : mulVecC L₀ v = μ • u := congr_arg Prod.fst heig
  have h2 : -mulVecC L₁ u = μ • v := congr_arg Prod.snd heig
  have hneg : nlsOp L₀ L₁ (u, -v) = ((-μ) • u, (-μ) • (-v)) := by
    simp only [nlsOp, mulVecC_neg, h1, h2, neg_smul, smul_neg, neg_neg]
  have hconj : nlsOp L₀ L₁ (conjVec u, conjVec v) =
      ((starRingEnd ℂ μ) • conjVec u, (starRingEnd ℂ μ) • conjVec v) := by
    simp only [nlsOp, mulVecC_conjVec, h1]
    refine Prod.ext ?_ ?_
    · funext i; simp [conjVec, Pi.smul_apply, smul_eq_mul, map_mul]
    · funext i
      have h2i : -(mulVecC L₁ u i) = μ * v i := congr_fun h2 i
      have h2i' : mulVecC L₁ u i = -(μ * v i) := by
        calc mulVecC L₁ u i = -(-(mulVecC L₁ u i)) := (neg_neg _).symm
          _ = -(μ * v i) := by rw [h2i]
      simp [conjVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h2i', map_neg, map_mul]
  have hconj_neg : nlsOp L₀ L₁ (conjVec u, -conjVec v) =
      ((-starRingEnd ℂ μ) • conjVec u, (-starRingEnd ℂ μ) • (-conjVec v)) := by
    have hc1 : mulVecC L₀ (conjVec v) = (starRingEnd ℂ μ) • conjVec u :=
      congr_arg Prod.fst hconj
    have hc2 : -mulVecC L₁ (conjVec u) = (starRingEnd ℂ μ) • conjVec v :=
      congr_arg Prod.snd hconj
    simp only [nlsOp, mulVecC_neg, hc1, hc2, neg_smul, smul_neg, neg_neg]
  have hu : mulVecC (L₀ * L₁) u = (-(μ ^ 2)) • u := by
    rw [mulVecC_mul]
    have hL1 : mulVecC L₁ u = (-μ) • v := by
      rw [neg_smul, ← h2, neg_neg]
    rw [hL1, mulVecC_smul, h1, smul_smul]
    congr 1; ring
  have hv : mulVecC (L₁ * L₀) v = (-(μ ^ 2)) • v := by
    rw [mulVecC_mul, h1, mulVecC_smul]
    have hL1 : mulVecC L₁ u = (-μ) • v := by
      rw [neg_smul, ← h2, neg_neg]
    rw [hL1, smul_smul]
    congr 1; ring
  exact ⟨hneg, hconj, hconj_neg, hu, hv⟩

/-! ### Part 2: Kernel, generalized kernel, and Vakhitov–Kolokolov Jordan-block termination -/

private lemma part2 {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ)
    (hL₀ : IsRealSymm L₀) (_hL₁ : IsRealSymm L₁) :
    (∀ u v : Fin n → ℂ, nlsOp L₀ L₁ (u, v) = (0, 0) ↔ mulVecC L₁ u = 0 ∧ mulVecC L₀ v = 0) ∧
    (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → mulVecC L₁ ψ = -φ →
      nlsOp L₀ L₁ (ψ, 0) = (0, φ) ∧ nlsOp L₀ L₁ (nlsOp L₀ L₁ (ψ, 0)) = (0, 0)) ∧
    (∀ φ ψ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ ψ ≠ 0 →
      ¬ ∃ w₁ w₂ : Fin n → ℂ, nlsOp L₀ L₁ (w₁, w₂) = (ψ, 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    simp only [nlsOp, Prod.mk.injEq, neg_eq_zero]
    tauto
  · intro φ ψ hφ hψ
    have hstep1 : nlsOp L₀ L₁ (ψ, 0) = (0, φ) := by
      simp [nlsOp, mulVecC_zero, hψ]
    refine ⟨hstep1, ?_⟩
    rw [hstep1]
    simp [nlsOp, mulVecC_zero, hφ]
  · intro φ ψ hφ hne ⟨w₁, w₂, hw⟩
    have hL0w2 : mulVecC L₀ w₂ = ψ := congr_arg Prod.fst hw
    apply hne
    calc innerC φ ψ = innerC φ (mulVecC L₀ w₂) := by rw [hL0w2]
      _ = innerC (mulVecC L₀ φ) w₂ := innerC_mulVecC_symm hL₀ φ w₂
      _ = innerC 0 w₂ := by rw [hφ]
      _ = 0 := innerC_zero_left w₂

/-! ### Part 3: Krein energy vanishing, product identity, orthogonality, Weinstein stability -/

private lemma part3 {n : ℕ} (L₀ L₁ : Matrix (Fin n) (Fin n) ℝ)
    (hL₀ : IsRealSymm L₀) (hL₁ : IsRealSymm L₁)
    (μ : ℂ) (u v : Fin n → ℂ) (heig : nlsOp L₀ L₁ (u, v) = (μ • u, μ • v)) :
    (((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0) ∧
    (innerC v (mulVecC L₀ v) * innerC u (mulVecC L₁ u) =
      -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ)) ∧
    (μ ≠ 0 →
      (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
      (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0)) ∧
    (IsPosSemiDef L₀ → IsPosDefOnOrthKer L₀ L₁ → (u, v) ≠ (0, 0) → μ.re = 0) ∧
    (IsPosSemiDef L₀ → μ.re ≠ 0 → (u, v) ≠ (0, 0) → (innerC u (mulVecC L₁ u)).re < 0) := by
  have h1 : mulVecC L₀ v = μ • u := congr_arg Prod.fst heig
  have h2 : mulVecC L₁ u = (-μ) • v := by
    have hneg : -mulVecC L₁ u = μ • v := congr_arg Prod.snd heig
    rw [neg_smul, ← hneg, neg_neg]
  have hE0_a : innerC v (mulVecC L₀ v) = μ * innerC v u := by
    rw [h1, innerC_smul_right]
  have hE0_b : innerC v (mulVecC L₀ v) = starRingEnd ℂ μ * innerC u v := by
    rw [← innerC_mulVecC_self_conj hL₀ v, hE0_a, map_mul, innerC_conj_symm]
  have hE1_a : innerC u (mulVecC L₁ u) = (-μ) * innerC u v := by
    rw [h2, innerC_smul_right]
  have hE1_b : innerC u (mulVecC L₁ u) = (-starRingEnd ℂ μ) * innerC v u := by
    rw [← innerC_mulVecC_self_conj hL₁ u, hE1_a, map_mul, map_neg, innerC_conj_symm]
  have hkrein : ((2 * μ.re : ℝ) : ℂ) * hamEnergy L₀ L₁ u v = 0 := by
    have h2re : ((2 * μ.re : ℝ) : ℂ) = μ + starRingEnd ℂ μ := by
      apply Complex.ext
      · simp; ring
      · simp
    have hterm1 : μ * innerC u (mulVecC L₁ u) + starRingEnd ℂ μ * innerC v (mulVecC L₀ v) = 0 := by
      rw [hE1_b, hE0_a]; ring
    have hterm2 : starRingEnd ℂ μ * innerC u (mulVecC L₁ u) + μ * innerC v (mulVecC L₀ v) = 0 := by
      rw [hE1_a, hE0_b]; ring
    rw [h2re, hamEnergy]
    calc (μ + starRingEnd ℂ μ) * (innerC u (mulVecC L₁ u) + innerC v (mulVecC L₀ v))
        = (μ * innerC u (mulVecC L₁ u) + starRingEnd ℂ μ * innerC v (mulVecC L₀ v)) +
          (starRingEnd ℂ μ * innerC u (mulVecC L₁ u) + μ * innerC v (mulVecC L₀ v)) := by ring
      _ = 0 + 0 := by rw [hterm1, hterm2]
      _ = 0 := add_zero 0
  have hprod : innerC v (mulVecC L₀ v) * innerC u (mulVecC L₁ u) =
      -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ) := by
    rw [hE0_a, hE1_a, ← innerC_conj_symm u v]
    have hnorm : innerC u v * starRingEnd ℂ (innerC u v) = (Complex.normSq (innerC u v) : ℂ) :=
      Complex.mul_conj (innerC u v)
    calc (μ * starRingEnd ℂ (innerC u v)) * (-μ * innerC u v)
        = -(μ ^ 2) * (innerC u v * starRingEnd ℂ (innerC u v)) := by ring
      _ = -(μ ^ 2) * (Complex.normSq (innerC u v) : ℂ) := by rw [hnorm]
  have horth : μ ≠ 0 →
      (∀ φ : Fin n → ℂ, mulVecC L₀ φ = 0 → innerC φ u = 0) ∧
      (∀ ψ : Fin n → ℂ, mulVecC L₁ ψ = 0 → innerC ψ v = 0) := by
    intro hμ
    constructor
    · intro φ hφ
      have hmul : μ * innerC φ u = 0 := by
        calc μ * innerC φ u = innerC φ (μ • u) := (innerC_smul_right μ φ u).symm
          _ = innerC φ (mulVecC L₀ v) := by rw [h1]
          _ = innerC (mulVecC L₀ φ) v := innerC_mulVecC_symm hL₀ φ v
          _ = innerC 0 v := by rw [hφ]
          _ = 0 := innerC_zero_left v
      exact (mul_eq_zero.mp hmul).resolve_left hμ
    · intro ψ hψ
      have hmul : (-μ) * innerC ψ v = 0 := by
        calc (-μ) * innerC ψ v = innerC ψ ((-μ) • v) := (innerC_smul_right (-μ) ψ v).symm
          _ = innerC ψ (mulVecC L₁ u) := by rw [h2]
          _ = innerC (mulVecC L₁ ψ) u := innerC_mulVecC_symm hL₁ ψ u
          _ = innerC 0 u := by rw [hψ]
          _ = 0 := innerC_zero_left u
      exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hμ)
  have hweinstein : IsPosSemiDef L₀ → IsPosDefOnOrthKer L₀ L₁ → (u, v) ≠ (0, 0) → μ.re = 0 := by
    intro hpsd hpd hne
    by_cases hμ : μ = 0
    · simp [hμ]
    · have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0, mulVecC_zero] at h2
        have hv0 : v = 0 := by
          have : (-μ) • v = 0 := h2.symm
          exact (smul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hμ)
        exact hne (Prod.ext hu0 hv0)
      have hE1_pos : 0 < (innerC u (mulVecC L₁ u)).re := hpd u hu_ne (horth hμ).1
      have hE0_nonneg : 0 ≤ (innerC v (mulVecC L₀ v)).re := hpsd v
      have hH_ne : hamEnergy L₀ L₁ u v ≠ 0 := by
        intro hH0
        have hre : (hamEnergy L₀ L₁ u v).re = 0 := by rw [hH0]; simp
        simp only [hamEnergy, Complex.add_re] at hre
        exact ne_of_gt (add_pos_of_pos_of_nonneg hE1_pos hE0_nonneg) hre
      have h2re0 : ((2 * μ.re : ℝ) : ℂ) = 0 := (mul_eq_zero.mp hkrein).resolve_right hH_ne
      have h2re0' : 2 * μ.re = 0 := Complex.ofReal_eq_zero.mp h2re0
      exact (mul_eq_zero.mp h2re0').resolve_left two_ne_zero
  have hinstab : IsPosSemiDef L₀ → μ.re ≠ 0 → (u, v) ≠ (0, 0) →
      (innerC u (mulVecC L₁ u)).re < 0 := by
    intro hpsd hre hne
    have hμ : μ ≠ 0 := fun h => hre (by simp [h])
    have h2re_ne : ((2 * μ.re : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have h20 : 2 * μ.re = 0 := Complex.ofReal_eq_zero.mp h0
      exact hre ((mul_eq_zero.mp h20).resolve_left two_ne_zero)
    have hH0 : hamEnergy L₀ L₁ u v = 0 := (mul_eq_zero.mp hkrein).resolve_left h2re_ne
    have hH_re : (innerC u (mulVecC L₁ u)).re + (innerC v (mulVecC L₀ v)).re = 0 := by
      have := congr_arg Complex.re hH0
      simpa [hamEnergy] using this
    have hE0_pos : 0 < (innerC v (mulVecC L₀ v)).re := by
      rcases lt_or_eq_of_le (hpsd v) with hpos | heq0
      · exact hpos
      · exfalso
        have hL0v : mulVecC L₀ v = 0 := psd_zero_imp_ker hL₀ hpsd heq0.symm
        have hu0 : u = 0 := by
          have : μ • u = 0 := h1.symm.trans hL0v
          exact (smul_eq_zero.mp this).resolve_left hμ
        have hv0 : v = 0 := by
          rw [hu0, mulVecC_zero] at h2
          exact (smul_eq_zero.mp h2.symm).resolve_left (neg_ne_zero.mpr hμ)
        exact hne (Prod.ext hu0 hv0)
    have heq : (innerC u (mulVecC L₁ u)).re = -(innerC v (mulVecC L₀ v)).re :=
      eq_neg_of_add_eq_zero_left hH_re
    rw [heq]
    exact neg_lt_zero.mpr hE0_pos
  exact ⟨hkrein, hprod, horth, hweinstein, hinstab⟩

/-! ### Part 4: Concrete `2 × 2` soliton-mode benchmark -/

private lemma part4 (α a b c : ℝ) (hα : 0 < α) :
    let L₀ := mat2R 0 0 0 α
    let L₁ := mat2R a b b c
    IsRealSymm L₀ ∧ IsRealSymm L₁ ∧ IsPosSemiDef L₀ ∧
    (0 < c →
      IsPosDefOnOrthKer L₀ L₁ ∧
      ∀ (μ : ℂ) (u v : Fin 2 → ℂ),
        nlsOp L₀ L₁ (u, v) = (μ • u, μ • v) → (u, v) ≠ (0, 0) →
        μ.re = 0 ∧ (μ ^ 2 = 0 ∨ μ ^ 2 = -((α * c : ℝ) : ℂ))) ∧
    (∀ r : ℝ, 0 < r → r ^ 2 = α * (-c) →
      ∃ u v : Fin 2 → ℂ, (u, v) ≠ (0, 0) ∧
        nlsOp L₀ L₁ (u, v) = ((r : ℂ) • u, (r : ℂ) • v)) ∧
    (a * c - b ^ 2 < 0 →
      let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
      let ψ : Fin 2 → ℂ := fun i =>
        if i = 0 then ((-c / (a * c - b ^ 2) : ℝ) : ℂ)
        else ((b / (a * c - b ^ 2) : ℝ) : ℂ)
      mulVecC L₀ φ = 0 ∧
      mulVecC L₁ ψ = -φ ∧
      (innerC φ ψ).re = -c / (a * c - b ^ 2) ∧
      (0 < (innerC φ ψ).re ↔ 0 < c)) := by
  set L₀ := mat2R 0 0 0 α
  set L₁ := mat2R a b b c
  have hsym0 : IsRealSymm L₀ := by
    intro i j
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  have hsym1 : IsRealSymm L₁ := by
    intro i j
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
  have hL0_eval : ∀ w : Fin 2 → ℂ,
      mulVecC L₀ w 0 = 0 ∧ mulVecC L₀ w 1 = (α : ℂ) * w 1 := by
    intro w
    simp [L₀, mat2R, mulVecC, sum_fin2]
  have hL1_eval : ∀ w : Fin 2 → ℂ,
      mulVecC L₁ w 0 = (a : ℂ) * w 0 + (b : ℂ) * w 1 ∧
      mulVecC L₁ w 1 = (b : ℂ) * w 0 + (c : ℂ) * w 1 := by
    intro w
    simp [L₁, mat2R, mulVecC, sum_fin2]
  have hpsd0 : IsPosSemiDef L₀ := by
    intro w
    have hinner : innerC w (mulVecC L₀ w) = (α : ℂ) * (Complex.normSq (w 1) : ℂ) := by
      simp only [innerC, sum_fin2, (hL0_eval w).1, (hL0_eval w).2, mul_zero, zero_add]
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (w 1)) (α : ℂ), mul_assoc,
        mul_comm (starRingEnd ℂ (w 1)) (w 1), Complex.mul_conj]
    rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (le_of_lt hα) (Complex.normSq_nonneg (w 1))
  refine ⟨hsym0, hsym1, hpsd0, ?_, ?_, ?_⟩
  · intro hc
    have hpd : IsPosDefOnOrthKer L₀ L₁ := by
      intro u hu horth
      let e₀ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
      have he₀ : mulVecC L₀ e₀ = 0 := by
        funext i
        match i with
        | 0 => exact (hL0_eval e₀).1
        | 1 => simp [(hL0_eval e₀).2, e₀]
      have hu0 : u 0 = 0 := by
        have h := horth e₀ he₀
        simpa [innerC, sum_fin2, e₀] using h
      have hu1_ne : u 1 ≠ 0 := by
        intro hu1
        apply hu
        funext i
        match i with
        | 0 => exact hu0
        | 1 => exact hu1
      have hinner : innerC u (mulVecC L₁ u) = (c : ℂ) * (Complex.normSq (u 1) : ℂ) := by
        simp only [innerC, sum_fin2, hu0, map_zero, zero_mul, zero_add,
          (hL1_eval u).2, mul_zero]
        rw [← mul_assoc, mul_comm (starRingEnd ℂ (u 1)) (c : ℂ), mul_assoc,
          mul_comm (starRingEnd ℂ (u 1)) (u 1), Complex.mul_conj]
      rw [hinner, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos hc (Complex.normSq_pos.mpr hu1_ne)
    refine ⟨hpd, fun μ u v heig hne => ?_⟩
    have hre : μ.re = 0 := (part3 L₀ L₁ hsym0 hsym1 μ u v heig).2.2.2.1 hpsd0 hpd hne
    refine ⟨hre, ?_⟩
    by_cases hμ : μ = 0
    · left; simp [hμ]
    · right
      have h1 : mulVecC L₀ v = μ • u := congr_arg Prod.fst heig
      have h2 : -mulVecC L₁ u = μ • v := congr_arg Prod.snd heig
      have hu0 : u 0 = 0 := by
        have h := congr_fun h1 0
        rw [(hL0_eval v).1] at h
        simp only [Pi.smul_apply, smul_eq_mul] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hμ
      have hu1_ne : u 1 ≠ 0 := by
        intro hu1
        have hu_zero : u = 0 := by
          funext i; match i with | 0 => exact hu0 | 1 => exact hu1
        rw [hu_zero, mulVecC_zero, neg_zero] at h2
        have hv_zero : v = 0 := (smul_eq_zero.mp h2.symm).resolve_left hμ
        exact hne (Prod.ext hu_zero hv_zero)
      have hv1 : (α : ℂ) * v 1 = μ * u 1 := by
        have h := congr_fun h1 1
        rw [(hL0_eval v).2] at h
        simpa [Pi.smul_apply, smul_eq_mul] using h
      have hcu1 : -((c : ℂ) * u 1) = μ * v 1 := by
        have h := congr_fun h2 1
        simp only [Pi.neg_apply, (hL1_eval u).2, hu0, mul_zero, zero_add,
          Pi.smul_apply, smul_eq_mul] at h
        exact h
      have hmul : (μ ^ 2 + ((α * c : ℝ) : ℂ)) * u 1 = 0 := by
        push_cast
        calc (μ ^ 2 + (α : ℂ) * (c : ℂ)) * u 1
            = μ * (μ * u 1) - (α : ℂ) * (-((c : ℂ) * u 1)) := by ring
          _ = μ * ((α : ℂ) * v 1) - (α : ℂ) * (μ * v 1) := by rw [← hv1, hcu1]
          _ = 0 := by ring
      have hsum0 : μ ^ 2 + ((α * c : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hmul).resolve_right hu1_ne
      exact eq_neg_of_add_eq_zero_left hsum0
  · intro r hr hr2
    let u : Fin 2 → ℂ := fun i => if i = 0 then 0 else (r : ℂ)
    let v : Fin 2 → ℂ := fun i => if i = 0 then -((b : ℂ)) else -((c : ℂ))
    refine ⟨u, v, ?_, ?_⟩
    · intro h0
      have hu0 : u = 0 := congr_arg Prod.fst h0
      have hr0 : (r : ℂ) = 0 := by simpa [u] using congr_fun hu0 1
      exact ne_of_gt hr (Complex.ofReal_eq_zero.mp hr0)
    · refine Prod.ext ?_ ?_
      · funext i
        match i with
        | 0 => simp [nlsOp, (hL0_eval v).1, u]
        | 1 =>
          simp only [nlsOp, (hL0_eval v).2, Pi.smul_apply, smul_eq_mul, u, v]
          have : (r : ℂ) * (r : ℂ) = (α : ℂ) * -((c : ℂ)) := by
            have hcast : ((r ^ 2 : ℝ) : ℂ) = ((α * (-c) : ℝ) : ℂ) := by rw [hr2]
            push_cast at hcast
            simpa [sq] using hcast
          simpa using this.symm
      · funext i
        match i with
        | 0 =>
          simp [nlsOp, (hL1_eval u).1, u, v]
          ring
        | 1 =>
          simp [nlsOp, (hL1_eval u).2, u, v]
          ring
  · intro hdet
    let φ : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0
    let ψ : Fin 2 → ℂ := fun i =>
      if i = 0 then ((-c / (a * c - b ^ 2) : ℝ) : ℂ)
      else ((b / (a * c - b ^ 2) : ℝ) : ℂ)
    have hdet_ne : a * c - b ^ 2 ≠ 0 := ne_of_lt hdet
    have hφ : mulVecC L₀ φ = 0 := by
      funext i
      match i with
      | 0 => exact (hL0_eval φ).1
      | 1 => simp [(hL0_eval φ).2, φ]
    have hψ : mulVecC L₁ ψ = -φ := by
      funext i
      match i with
      | 0 =>
        have hr : a * (-c / (a * c - b ^ 2)) + b * (b / (a * c - b ^ 2)) = -1 := by
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
          ring
        rw [(hL1_eval ψ).1]
        simp only [Pi.neg_apply, φ, ψ, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hr,
          Complex.ofReal_neg, Complex.ofReal_one]
      | 1 =>
        have hr : b * (-c / (a * c - b ^ 2)) + c * (b / (a * c - b ^ 2)) = 0 := by
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hdet_ne]
          ring
        rw [(hL1_eval ψ).2]
        simp only [Pi.neg_apply, φ, ψ, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hr,
          Complex.ofReal_zero, neg_zero]
    have hinner : (innerC φ ψ).re = -c / (a * c - b ^ 2) := by
      simp only [innerC, sum_fin2, φ, ψ, ite_true, if_neg (by decide : (1 : Fin 2) ≠ 0),
        map_one, map_zero, one_mul, zero_mul, add_zero, Complex.ofReal_re]
    refine ⟨hφ, hψ, hinner, ?_⟩
    rw [hinner]
    constructor
    · intro hpos
      have hneg_num : -c < 0 := by
        by_contra hge
        push Not at hge
        have hle : -c / (a * c - b ^ 2) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge (le_of_lt hdet)
        exact not_lt_of_ge hle hpos
      exact neg_lt_zero.mp hneg_num
    · intro hc_pos
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hc_pos) hdet

end OMA.P_mo_387249

theorem OMA.solution : type_of% @OMA.S_mo_387249.main :=
  ⟨fun L₀ L₁ μ u v => OMA.P_mo_387249.part1 L₀ L₁ μ u v,
   fun L₀ L₁ h0 h1 => OMA.P_mo_387249.part2 L₀ L₁ h0 h1,
   fun L₀ L₁ h0 h1 μ u v heig => OMA.P_mo_387249.part3 L₀ L₁ h0 h1 μ u v heig,
   fun α a b c hα => OMA.P_mo_387249.part4 α a b c hα⟩
