import OMAStatements.S_mo_20419

open OMA.S_mo_20419

namespace OMA.P_mo_20419

/-! ### Section 1: Elementary Gaussian Elimination for Invertibility -/

private def swapMat {K : Type} [Field K] {n : ℕ} (r : Fin (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j => if Equiv.swap (0 : Fin (n + 1)) r i = j then 1 else 0

private lemma swapMat_mul_self {K : Type} [Field K] {n : ℕ} (r : Fin (n + 1)) :
    swapMat (K := K) r * swapMat (K := K) r = 1 := by
  ext i j
  simp only [Matrix.mul_apply, swapMat, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap (0 : Fin (n + 1)) r i)]
  · simp [Equiv.swap_apply_self]
  · intro k _ hk
    simp [hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma swapMat_mul_apply_zero_zero {K : Type} [Field K] {n : ℕ} (r : Fin (n + 1))
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (swapMat (K := K) r * P) 0 0 = P r 0 := by
  simp only [Matrix.mul_apply, swapMat]
  rw [Finset.sum_eq_single r]
  · simp
  · intro k _ hk
    simp [Equiv.swap_apply_left, hk.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private def elimMat {K : Type} [Field K] {n : ℕ} (v : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j =>
    if j = 0 then (if i = 0 then (v 0)⁻¹ else -(v i) * (v 0)⁻¹)
    else (if i = j then 1 else 0)

private def elimMatInv {K : Type} [Field K] {n : ℕ} (v : Fin (n + 1) → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  fun i j =>
    if j = 0 then v i else (if i = j then 1 else 0)

private lemma elimMat_mul_inv {K : Type} [Field K] {n : ℕ} (v : Fin (n + 1) → K) (hv : v 0 ≠ 0) :
    elimMat v * elimMatInv v = 1 := by
  ext i j
  simp only [Matrix.mul_apply, elimMat, elimMatInv, Matrix.one_apply]
  rw [Fin.sum_univ_succ]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      have htail : ∑ k : Fin n, (if (0 : Fin (n + 1)) = k.succ then (1 : K) else 0) * v k.succ = 0 :=
        Finset.sum_eq_zero (fun k _ => by simp [(Fin.succ_ne_zero k).symm])
      simp only [Fin.succ_ne_zero, ↓reduceIte, htail, add_zero, inv_mul_cancel₀ hv]
    · have htail : ∑ k : Fin n, (if i = k.succ then (1 : K) else 0) * v k.succ = v i := by
        obtain ⟨k₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk
          have hne : k₀.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Fin.succ_ne_zero, ↓reduceIte, hi, htail]
      rw [mul_assoc, inv_mul_cancel₀ hv, mul_one, neg_add_cancel]
  · obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    simp only [Fin.succ_ne_zero, ↓reduceIte, (Fin.succ_ne_zero j₀).symm, mul_zero, zero_add]
    rw [Finset.sum_eq_single j₀]
    · by_cases hi : i = j₀.succ
      · subst hi; simp
      · simp [hi]
    · intro k _ hk
      have hne : k.succ ≠ j₀.succ := fun h => hk (Fin.succ_injective _ h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma elimMatInv_mul {K : Type} [Field K] {n : ℕ} (v : Fin (n + 1) → K) (hv : v 0 ≠ 0) :
    elimMatInv v * elimMat v = 1 := by
  ext i j
  simp only [Matrix.mul_apply, elimMat, elimMatInv, Matrix.one_apply]
  rw [Fin.sum_univ_succ]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      have htail : ∑ k : Fin n,
          (if (0 : Fin (n + 1)) = k.succ then (1 : K) else 0) *
            (-(v k.succ) * (v 0)⁻¹) = 0 :=
        Finset.sum_eq_zero (fun k _ => by simp [(Fin.succ_ne_zero k).symm])
      simp only [Fin.succ_ne_zero, ↓reduceIte, htail, add_zero, mul_inv_cancel₀ hv]
    · have htail : ∑ k : Fin n,
          (if i = k.succ then (1 : K) else 0) * (-(v k.succ) * (v 0)⁻¹) =
          -(v i) * (v 0)⁻¹ := by
        obtain ⟨k₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk
          have hne : k₀.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [Fin.succ_ne_zero, ↓reduceIte, hi, htail]
      ring
  · obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj
    simp only [Fin.succ_ne_zero, ↓reduceIte, (Fin.succ_ne_zero j₀).symm, mul_zero, zero_add]
    rw [Finset.sum_eq_single j₀]
    · by_cases hi : i = j₀.succ
      · subst hi; simp
      · simp [hi]
    · intro k _ hk
      have hne : k.succ ≠ j₀.succ := fun h => hk (Fin.succ_injective _ h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma elimMat_mul_col0 {K : Type} [Field K] {n : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h0 : P 0 0 ≠ 0) (i : Fin (n + 1)) :
    (elimMat (fun r => P r 0) * P) i 0 = if i = 0 then 1 else 0 := by
  simp only [Matrix.mul_apply, elimMat]
  rw [Fin.sum_univ_succ]
  by_cases hi : i = 0
  · subst hi
    have htail : ∑ k : Fin n,
        (if (0 : Fin (n + 1)) = k.succ then (1 : K) else 0) * P k.succ 0 = 0 :=
      Finset.sum_eq_zero (fun k _ => by simp [(Fin.succ_ne_zero k).symm])
    simp only [Fin.succ_ne_zero, ↓reduceIte, htail, add_zero, inv_mul_cancel₀ h0]
  · have htail : ∑ k : Fin n,
        (if i = k.succ then (1 : K) else 0) * P k.succ 0 = P i 0 := by
      obtain ⟨k₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        have hne : k₀.succ ≠ k.succ := fun h => hk (Fin.succ_injective _ h).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [Fin.succ_ne_zero, ↓reduceIte, hi, htail]
    rw [mul_assoc, inv_mul_cancel₀ h0, mul_one, neg_add_cancel]

private lemma exists_inv_of_mulVec_injective {K : Type} [Field K] :
    ∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) K),
      (∀ c : Fin n → K, P.mulVec c = 0 → c = 0) →
      ∃ Q : Matrix (Fin n) (Fin n) K, Q * P = 1 ∧ P * Q = 1 := by
  intro n
  induction n with
  | zero =>
    intro P _
    exact ⟨1, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  | succ n ih =>
    intro P hinj
    -- Find a nonzero entry in column 0
    have hcol0 : ∃ r : Fin (n + 1), P r 0 ≠ 0 := by
      by_contra h
      push Not at h
      have hmv : P.mulVec (Pi.single 0 (1 : K)) = 0 := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [Finset.sum_eq_single 0]
        · simp [h r]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h0 := congrFun (hinj _ hmv) 0
      simp at h0
    obtain ⟨r, hr⟩ := hcol0
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) K := swapMat r
    let P₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := S * P
    have hP₁00 : P₁ 0 0 ≠ 0 := by
      rw [show P₁ 0 0 = P r 0 from swapMat_mul_apply_zero_zero r P]
      exact hr
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) K := elimMat (fun i => P₁ i 0)
    let Einv : Matrix (Fin (n + 1)) (Fin (n + 1)) K := elimMatInv (fun i => P₁ i 0)
    have hEEinv : E * Einv = 1 := elimMat_mul_inv _ hP₁00
    have hEinvE : Einv * E = 1 := elimMatInv_mul _ hP₁00
    have hSS : S * S = 1 := swapMat_mul_self r
    let P₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K := E * P₁
    have hP₂col0 : ∀ i : Fin (n + 1), P₂ i 0 = if i = 0 then 1 else 0 :=
      elimMat_mul_col0 P₁ hP₁00
    let w : Fin n → K := fun j => P₂ 0 j.succ
    let B : Matrix (Fin n) (Fin n) K := fun i j => P₂ i.succ j.succ
    have hBinj : ∀ c : Fin n → K, B.mulVec c = 0 → c = 0 := by
      intro c hc
      let c' : Fin (n + 1) → K := Fin.cons (- ∑ j : Fin n, w j * c j) c
      have hP₂c' : P₂.mulVec c' = 0 := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply,
            hP₂col0 0, ↓reduceIte, one_mul]
          change (- ∑ j : Fin n, w j * c j) + ∑ j : Fin n, w j * c j = 0
          ring
        · intro i₀
          have hrow := congrFun hc i₀
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Pi.zero_apply,
            hP₂col0 i₀.succ, Fin.succ_ne_zero, ↓reduceIte, zero_mul, zero_add] at hrow ⊢
          exact hrow
      have hPc' : P.mulVec c' = 0 := by
        have h1 : (S * Einv * P₂).mulVec c' = 0 := by
          rw [← Matrix.mulVec_mulVec, hP₂c', Matrix.mulVec_zero]
        have h2 : S * Einv * P₂ = P := by
          calc S * Einv * P₂ = S * (Einv * E) * (S * P) := by
                simp only [P₂, P₁, Matrix.mul_assoc]
            _ = S * 1 * (S * P) := by rw [hEinvE]
            _ = (S * S) * P := by simp [Matrix.mul_assoc]
            _ = P := by rw [hSS, Matrix.one_mul]
        rwa [h2] at h1
      have hc'0 := hinj c' hPc'
      ext j
      exact congrFun hc'0 j.succ
    obtain ⟨Binv, hBinvL, hBinvR⟩ := ih B hBinj
    let Q₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
      fun i j =>
        Fin.cases
          (Fin.cases (1 : K) (fun j₀ => - ∑ k : Fin n, w k * Binv k j₀) j)
          (fun i₀ => Fin.cases (0 : K) (fun j₀ => Binv i₀ j₀) j)
          i
    have hQ₂P₂ : Q₂ * P₂ = 1 := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ↓reduceIte]
          change 1 * P₂ 0 0 +
            ∑ k : Fin n, (- ∑ t : Fin n, w t * Binv t k) * P₂ k.succ 0 = 1
          have htail : ∑ k : Fin n,
              (- ∑ t : Fin n, w t * Binv t k) * P₂ k.succ 0 = 0 :=
            Finset.sum_eq_zero (fun k _ => by rw [hP₂col0 k.succ]; simp [Fin.succ_ne_zero])
          rw [hP₂col0 0, if_pos rfl, htail]
          ring
        · intro j₀
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
            (Fin.succ_ne_zero j₀).symm, ↓reduceIte]
          change 1 * w j₀ +
            ∑ k : Fin n, (- ∑ t : Fin n, w t * Binv t k) * B k j₀ = 0
          have hsum : ∑ k : Fin n, (- ∑ t : Fin n, w t * Binv t k) * B k j₀ = - w j₀ := by
            calc ∑ k : Fin n, (- ∑ t : Fin n, w t * Binv t k) * B k j₀
                = - ∑ k : Fin n, (∑ t : Fin n, w t * Binv t k) * B k j₀ := by
                    rw [← Finset.sum_neg_distrib]
                    apply Finset.sum_congr rfl; intro k _; ring
              _ = - ∑ k : Fin n, ∑ t : Fin n, w t * (Binv t k * B k j₀) := by
                    congr 1; apply Finset.sum_congr rfl; intro k _
                    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
              _ = - ∑ t : Fin n, w t * ∑ k : Fin n, Binv t k * B k j₀ := by
                    congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
                    rw [Finset.mul_sum]
              _ = - ∑ t : Fin n, w t * (Binv * B) t j₀ := rfl
              _ = - ∑ t : Fin n, w t * (if t = j₀ then 1 else 0) := by
                    rw [hBinvL]; simp [Matrix.one_apply]
              _ = - w j₀ := by simp
          rw [hsum]; ring
      · intro i₀
        refine Fin.cases ?_ ?_ j
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
            Fin.succ_ne_zero i₀, ↓reduceIte]
          change 0 * P₂ 0 0 + ∑ k : Fin n, Binv i₀ k * P₂ k.succ 0 = 0
          have htail : ∑ k : Fin n, Binv i₀ k * P₂ k.succ 0 = 0 :=
            Finset.sum_eq_zero (fun k _ => by rw [hP₂col0 k.succ]; simp [Fin.succ_ne_zero])
          rw [htail]; ring
        · intro j₀
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
          change 0 * w j₀ + ∑ k : Fin n, Binv i₀ k * B k j₀ =
            if i₀.succ = j₀.succ then 1 else 0
          have hB := congrFun (congrFun hBinvL i₀) j₀
          simp only [Matrix.mul_apply, Matrix.one_apply] at hB
          rw [zero_mul, zero_add, hB]
          simp [Fin.succ_inj]
    have hP₂Q₂ : P₂ * Q₂ = 1 := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, ↓reduceIte]
          change P₂ 0 0 * 1 + ∑ k : Fin n, w k * 0 = 1
          rw [hP₂col0 0, if_pos rfl]; simp
        · intro j₀
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
            (Fin.succ_ne_zero j₀).symm, ↓reduceIte]
          change P₂ 0 0 * (- ∑ k : Fin n, w k * Binv k j₀) +
            ∑ k : Fin n, w k * Binv k j₀ = 0
          rw [hP₂col0 0, if_pos rfl]; ring
      · intro i₀
        refine Fin.cases ?_ ?_ j
        · simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
            Fin.succ_ne_zero i₀, ↓reduceIte]
          change P₂ i₀.succ 0 * 1 + ∑ k : Fin n, B i₀ k * 0 = 0
          rw [hP₂col0 i₀.succ]; simp [Fin.succ_ne_zero]
        · intro j₀
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
          change P₂ i₀.succ 0 * (- ∑ k : Fin n, w k * Binv k j₀) +
            ∑ k : Fin n, B i₀ k * Binv k j₀ =
            if i₀.succ = j₀.succ then 1 else 0
          have hB := congrFun (congrFun hBinvR i₀) j₀
          simp only [Matrix.mul_apply, Matrix.one_apply] at hB
          rw [hP₂col0 i₀.succ, if_neg (Fin.succ_ne_zero i₀), zero_mul, zero_add, hB]
          simp [Fin.succ_inj]
    refine ⟨Q₂ * E * S, ?_, ?_⟩
    · calc Q₂ * E * S * P = Q₂ * (E * (S * P)) := by simp [Matrix.mul_assoc]
        _ = Q₂ * P₂ := rfl
        _ = 1 := hQ₂P₂
    · have hP_eq : P = S * Einv * P₂ := by
        calc P = (S * S) * P := by rw [hSS, Matrix.one_mul]
          _ = S * (1 * P₁) := by simp only [P₁, Matrix.mul_assoc, Matrix.one_mul]
          _ = S * ((Einv * E) * P₁) := by rw [hEinvE]
          _ = S * Einv * P₂ := by simp only [P₂, Matrix.mul_assoc]
      calc P * (Q₂ * E * S) = S * Einv * (P₂ * Q₂) * E * S := by
            conv_lhs => rw [hP_eq]
            simp only [Matrix.mul_assoc]
        _ = S * (Einv * E) * S := by rw [hP₂Q₂, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * S := by rw [hEinvE, Matrix.mul_one]
        _ = 1 := hSS

/-! ### Section 2: Part 1 — Semisimplification via Complete 1-Dim Filtration Preserves Character -/

private lemma flag_mono {K : Type} [Field K] {n : ℕ}
    (F : Fin (n + 1) → Submodule K (Fin n → K))
    (hstep : ∀ i : Fin n, F i.castSucc ≤ F i.succ) :
    ∀ a b : Fin (n + 1), a ≤ b → F a ≤ F b := by
  intro a b hab
  have haux : ∀ (d : ℕ) (x y : Fin (n + 1)), y.val = x.val + d → F x ≤ F y := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro x y hxy
      have hy_pos : 0 < y.val := by omega
      let y' : Fin n := ⟨y.val - 1, by omega⟩
      have hy_eq : y = y'.succ := Fin.ext (by simp [y']; omega)
      have hx_le : y'.castSucc.val = x.val + d := by simp [y']; omega
      rw [hy_eq]
      exact (ih x y'.castSucc hx_le).trans (hstep y')
  exact haux (b.val - a.val) a b (by omega)

private lemma comb_mem_flag_zero_above {K : Type} [Field K] {n : ℕ}
    (F : Fin (n + 1) → Submodule K (Fin n → K))
    (hstep : ∀ i : Fin n, F i.castSucc ≤ F i.succ)
    (v : Fin n → (Fin n → K))
    (hv_mem : ∀ i : Fin n, v i ∈ F i.succ)
    (hv_not : ∀ i : Fin n, v i ∉ F i.castSucc)
    (j : Fin (n + 1)) (c : Fin n → K)
    (hmem : (∑ k : Fin n, c k • v k) ∈ F j) :
    ∀ k : Fin n, j.val ≤ k.val → c k = 0 := by
  classical
  by_contra h
  push Not at h
  let S : Finset (Fin n) := Finset.univ.filter (fun k => j.val ≤ k.val ∧ c k ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨k, hjk, hck⟩ := h
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk, hck⟩⟩
  let m : Fin n := S.max' hSne
  have hm_mem : m ∈ S := Finset.max'_mem S hSne
  have hjm : j.val ≤ m.val := (Finset.mem_filter.mp hm_mem).2.1
  have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2.2
  have habove : ∀ k : Fin n, m < k → c k = 0 := by
    intro k hmk
    by_contra hck
    have hkS : k ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ k, le_trans hjm (le_of_lt hmk), hck⟩
    exact absurd (Finset.le_max' S k hkS) (not_le.mpr hmk)
  have hsum_eq : ∑ k : Fin n, c k • v k =
      c m • v m + ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < m), c k • v k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    congr 1
    symm
    apply Finset.sum_subset
    · intro k hk
      exact Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hk).2, Finset.mem_univ k⟩
    · intro k hk hnot
      have hne : k ≠ m := (Finset.mem_erase.mp hk).1
      have hnotlt : ¬ k < m := fun hlt => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
      have hgt : m < k := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
      simp [habove k hgt]
  have hlower_mem : (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < m), c k • v k) ∈ F m.castSucc := by
    apply Submodule.sum_mem
    intro k hk
    have hkm : k < m := (Finset.mem_filter.mp hk).2
    have hle : F k.succ ≤ F m.castSucc :=
      flag_mono F hstep k.succ m.castSucc (by change k.val + 1 ≤ m.val; omega)
    exact Submodule.smul_mem _ _ (hle (hv_mem k))
  have hFj_le : F j ≤ F m.castSucc :=
    flag_mono F hstep j m.castSucc (by change j.val ≤ m.val; exact hjm)
  have hcmv_mem : c m • v m ∈ F m.castSucc := by
    have h1 : (∑ k : Fin n, c k • v k) ∈ F m.castSucc := hFj_le hmem
    rw [hsum_eq] at h1
    have h2 := Submodule.sub_mem _ h1 hlower_mem
    simpa [add_sub_cancel_right] using h2
  have hv_in : v m ∈ F m.castSucc := by
    have := Submodule.smul_mem _ (c m)⁻¹ hcmv_mem
    rwa [smul_smul, inv_mul_cancel₀ hcm, one_smul] at this
  exact hv_not m hv_in

private theorem filtration_trace_eq :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] (n : ℕ)
      (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ : Fin n → (A →ₐ[K] K)),
      HasOneDimFiltration ρ χ →
      ∀ a : A, (ρ a).trace = ∑ i : Fin n, χ i a := by
  intro K A _ _ _ n ρ χ hfil a
  obtain ⟨F, hF0, _, hstep, hstrict, hact⟩ := hfil
  choose v hv_mem hv_not using hstrict
  let P : Matrix (Fin n) (Fin n) K := fun r j => v j r
  have hP_mulVec : ∀ c : Fin n → K, P.mulVec c = ∑ j : Fin n, c j • v j := by
    intro c
    ext r
    simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hPinj : ∀ c : Fin n → K, P.mulVec c = 0 → c = 0 := by
    intro c hc
    rw [hP_mulVec] at hc
    have hmem : (∑ j : Fin n, c j • v j) ∈ F 0 := by
      rw [hc, hF0]; exact Submodule.zero_mem _
    ext j
    exact comb_mem_flag_zero_above F hstep v hv_mem hv_not 0 c hmem j (Nat.zero_le _)
  obtain ⟨Q, hQP, hPQ⟩ := exists_inv_of_mulVec_injective P hPinj
  have hdiag : ∀ j : Fin n, (Q * ρ a * P) j j = χ j a := by
    intro j
    let w : Fin n → K := (ρ a).mulVec (v j) - χ j a • v j
    have hw : w ∈ F j.castSucc := hact j a (v j) (hv_mem j)
    let c : Fin n → K := Q.mulVec w
    have hPc : P.mulVec c = w := by
      simp only [c, Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec]
    rw [hP_mulVec] at hPc
    have hcmem : (∑ k : Fin n, c k • v k) ∈ F j.castSucc := by rwa [hPc]
    have hcj0 : c j = 0 :=
      comb_mem_flag_zero_above F hstep v hv_mem hv_not j.castSucc c hcmem j (le_rfl)
    have hPe : P.mulVec (Pi.single j (1 : K)) = v j := by
      rw [hP_mulVec]
      simp
    have hcj_eval : c j = (Q * ρ a * P) j j - χ j a := by
      have h1 : Q.mulVec ((ρ a).mulVec (v j)) = (Q * ρ a * P).mulVec (Pi.single j 1) := by
        rw [← hPe, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      have h2 : Q.mulVec (χ j a • v j) = χ j a • (Q * P).mulVec (Pi.single j 1) := by
        rw [Matrix.mulVec_smul, ← hPe, Matrix.mulVec_mulVec]
      have h3 : Q.mulVec w =
          (Q * ρ a * P).mulVec (Pi.single j 1) - χ j a • (Q * P).mulVec (Pi.single j 1) := by
        simp only [w, Matrix.mulVec_sub, h1, h2]
      have h4 := congrFun h3 j
      simp only [c]
      rw [h4, hQP, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same,
        smul_eq_mul, mul_one]
      have hmul_single : (Q * ρ a * P).mulVec (Pi.single j 1) j = (Q * ρ a * P) j j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hmul_single]
    rw [hcj_eval] at hcj0
    exact sub_eq_zero.mp hcj0
  calc (ρ a).trace = (ρ a * 1).trace := by rw [Matrix.mul_one]
    _ = (ρ a * (P * Q)).trace := by rw [hPQ]
    _ = ((ρ a * P) * Q).trace := by rw [Matrix.mul_assoc]
    _ = (Q * (ρ a * P)).trace := Matrix.trace_mul_comm (ρ a * P) Q
    _ = (Q * ρ a * P).trace := by rw [Matrix.mul_assoc]
    _ = ∑ j : Fin n, (Q * ρ a * P) j j := rfl
    _ = ∑ j : Fin n, χ j a := Finset.sum_congr rfl (fun j _ => hdiag j)

/-! ### Section 3: Part 2 — Dedekind Independence & Character-Semisimplification Equivalence -/

private lemma dedekind_algHom_indep {K A : Type} [Field K] [Ring A] [Algebra K A] :
    ∀ (S : Finset (A →ₐ[K] K)) (c : (A →ₐ[K] K) → K),
      (∀ a : A, ∑ ψ ∈ S, c ψ * ψ a = 0) →
      ∀ ψ ∈ S, c ψ = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ ψ hψ
    exact absurd hψ (Finset.notMem_empty ψ)
  | insert ψ₀ S hψ₀ ih =>
    intro c hsum
    have hrest : ∀ ψ ∈ S, c ψ = 0 := by
      intro ψ hψ
      have hne : ψ ≠ ψ₀ := fun h => hψ₀ (h ▸ hψ)
      have hex : ∃ x : A, ψ x ≠ ψ₀ x := by
        by_contra h
        push Not at h
        exact hne (DFunLike.ext _ _ h)
      obtain ⟨x, hx⟩ := hex
      have hdiff : ∀ a : A, ∑ φ ∈ S, (c φ * (φ x - ψ₀ x)) * φ a = 0 := by
        intro a
        have h1 := hsum (x * a)
        have h2 := hsum a
        rw [Finset.sum_insert hψ₀] at h1 h2
        have h3 : c ψ₀ * ψ₀ (x * a) + ∑ φ ∈ S, c φ * φ (x * a) -
            ψ₀ x * (c ψ₀ * ψ₀ a + ∑ φ ∈ S, c φ * φ a) = 0 := by
          rw [h1, h2]; ring
        rw [map_mul, mul_add, Finset.mul_sum] at h3
        have h4 : ∑ φ ∈ S, c φ * φ (x * a) - ∑ φ ∈ S, ψ₀ x * (c φ * φ a) = 0 := by
          rw [← h3]; ring
        rw [← Finset.sum_sub_distrib] at h4
        rw [← h4]
        apply Finset.sum_congr rfl
        intro φ _
        rw [map_mul]
        ring
      have hmul0 := ih (fun φ => c φ * (φ x - ψ₀ x)) hdiff ψ hψ
      exact (mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hx)
    intro ψ hψ
    rcases Finset.mem_insert.mp hψ with rfl | hψS
    · have h1 := hsum 1
      rw [Finset.sum_insert hψ₀, map_one, mul_one] at h1
      have hS0 : ∑ φ ∈ S, c φ * φ 1 = 0 :=
        Finset.sum_eq_zero (fun φ hφ => by rw [hrest φ hφ, zero_mul])
      rw [hS0, add_zero] at h1
      exact h1
    · exact hrest ψ hψS

private lemma sum_ofFn_eq_sum_count {K α : Type} [Field K] [DecidableEq α]
    {n : ℕ} (χ : Fin n → α) (f : α → K) (S : Finset α)
    (hsub : ∀ i : Fin n, χ i ∈ S) :
    ∑ i : Fin n, f (χ i) =
      ∑ ψ ∈ S, ((Multiset.ofList (List.ofFn χ)).count ψ : K) * f ψ := by
  have h1 : ∑ i : Fin n, f (χ i) = ((Multiset.ofList (List.ofFn χ)).map f).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [h1]
  have h2 : ∀ (m : Multiset α), (∀ ψ ∈ m, ψ ∈ S) →
      (m.map f).sum = ∑ ψ ∈ S, (m.count ψ : K) * f ψ := by
    intro m
    induction m using Multiset.induction_on with
    | empty =>
      intro _
      simp
    | cons a m ih =>
      intro hm
      have haS : a ∈ S := hm a (Multiset.mem_cons_self a m)
      have hmS : ∀ ψ ∈ m, ψ ∈ S := fun ψ hψ => hm ψ (Multiset.mem_cons_of_mem hψ)
      rw [Multiset.map_cons, Multiset.sum_cons, ih hmS]
      have hcnt : ∀ ψ ∈ S, ((a ::ₘ m).count ψ : K) * f ψ =
          (m.count ψ : K) * f ψ + (if ψ = a then f a else 0) := by
        intro ψ _
        rw [Multiset.count_cons]
        by_cases hψa : ψ = a
        · subst hψa; simp; ring
        · simp [hψa]
      rw [Finset.sum_congr rfl hcnt, Finset.sum_add_distrib]
      have hsingle : ∑ ψ ∈ S, (if ψ = a then f a else 0) = f a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro ψ _ hne; simp [hne]
        · intro h; exact absurd haS h
      rw [hsingle, add_comm]
  apply h2
  intro ψ hψ
  rw [Multiset.mem_coe, List.mem_ofFn] at hψ
  obtain ⟨i, rfl⟩ := hψ
  exact hsub i

private theorem char_eq_iff_multiset_eq :
    ∀ (K A : Type) [Field K] [CharZero K] [Ring A] [Algebra K A] (n : ℕ)
      (ρ₁ ρ₂ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ₁ χ₂ : Fin n → (A →ₐ[K] K)),
      HasOneDimFiltration ρ₁ χ₁ →
      HasOneDimFiltration ρ₂ χ₂ →
      ((∀ a : A, (ρ₁ a).trace = (ρ₂ a).trace) ↔
        Multiset.ofList (List.ofFn χ₁) = Multiset.ofList (List.ofFn χ₂)) := by
  classical
  intro K A _ _ _ _ n ρ₁ ρ₂ χ₁ χ₂ hfil₁ hfil₂
  have htr₁ := filtration_trace_eq K A n ρ₁ χ₁ hfil₁
  have htr₂ := filtration_trace_eq K A n ρ₂ χ₂ hfil₂
  let m₁ : Multiset (A →ₐ[K] K) := Multiset.ofList (List.ofFn χ₁)
  let m₂ : Multiset (A →ₐ[K] K) := Multiset.ofList (List.ofFn χ₂)
  constructor
  · intro hchar
    let S : Finset (A →ₐ[K] K) := m₁.toFinset ∪ m₂.toFinset
    have hsub₁ : ∀ i : Fin n, χ₁ i ∈ S := fun i =>
      Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    have hsub₂ : ∀ i : Fin n, χ₂ i ∈ S := fun i =>
      Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    have hzero : ∀ a : A, ∑ ψ ∈ S, ((m₁.count ψ : K) - (m₂.count ψ : K)) * ψ a = 0 := by
      intro a
      have h1 := sum_ofFn_eq_sum_count χ₁ (fun ψ => ψ a) S hsub₁
      have h2 := sum_ofFn_eq_sum_count χ₂ (fun ψ => ψ a) S hsub₂
      have heq : ∑ i : Fin n, χ₁ i a = ∑ i : Fin n, χ₂ i a := by
        rw [← htr₁ a, ← htr₂ a, hchar a]
      rw [h1, h2] at heq
      have hsub_eq : ∑ ψ ∈ S, (m₁.count ψ : K) * ψ a -
          ∑ ψ ∈ S, (m₂.count ψ : K) * ψ a = 0 := sub_eq_zero.mpr heq
      rw [← Finset.sum_sub_distrib] at hsub_eq
      rw [← hsub_eq]
      apply Finset.sum_congr rfl
      intro ψ _
      ring
    have hcoeff := dedekind_algHom_indep S (fun ψ => (m₁.count ψ : K) - (m₂.count ψ : K)) hzero
    apply Multiset.ext.mpr
    intro ψ
    by_cases hψS : ψ ∈ S
    · have hcast : (m₁.count ψ : K) = (m₂.count ψ : K) := sub_eq_zero.mp (hcoeff ψ hψS)
      exact Nat.cast_injective hcast
    · have h1 : ψ ∉ m₁ := fun h => hψS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr h))
      have h2 : ψ ∉ m₂ := fun h => hψS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr h))
      rw [Multiset.count_eq_zero.mpr h1, Multiset.count_eq_zero.mpr h2]
  · intro hm a
    rw [htr₁ a, htr₂ a]
    have h1 : ∑ i : Fin n, χ₁ i a = (m₁.map (fun ψ => ψ a)).sum := by
      simp only [m₁, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
      rfl
    have h2 : ∑ i : Fin n, χ₂ i a = (m₂.map (fun ψ => ψ a)).sum := by
      simp only [m₂, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
      rfl
    change m₁ = m₂ at hm
    rw [h1, h2, hm]

/-! ### Section 4: Part 3 — Concrete Jordan Block Theorem -/

private def stdFlag {K : Type} [Field K] (n : ℕ) (k : Fin (n + 1)) :
    Submodule K (Fin n → K) where
  carrier := { v | ∀ i : Fin n, k.val ≤ i.val → v i = 0 }
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

private def shiftMat {K : Type} [Field K] (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  fun i j => if i.val + 1 = j.val then 1 else 0

private lemma jordanBlock_eq_add_shift {K : Type} [Field K] (n : ℕ) (lam : K) :
    jordanBlock n lam = lam • (1 : Matrix (Fin n) (Fin n) K) + shiftMat n := by
  ext i j
  simp only [jordanBlock, shiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

private lemma shiftMat_mulVec_apply {K : Type} [Field K] (n : ℕ) (v : Fin n → K) (i : Fin n) :
    (shiftMat n).mulVec v i = if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, shiftMat]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
    · simp
    · intro j _ hj
      have hne : i.val + 1 ≠ j.val := fun heq => hj (Fin.ext heq.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · apply Finset.sum_eq_zero
    intro j _
    have hne : i.val + 1 ≠ j.val := by omega
    simp [hne]

private lemma smul_mulVec_eq {K : Type} [Field K] {n : ℕ} (c : K)
    (M : Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    (c • M).mulVec v = c • M.mulVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma jordanBlock_mulVec_sub {K : Type} [Field K] (n : ℕ) (lam : K) (v : Fin n → K) :
    (jordanBlock n lam).mulVec v - lam • v = (shiftMat n).mulVec v := by
  rw [jordanBlock_eq_add_shift, Matrix.add_mulVec, smul_mulVec_eq, Matrix.one_mulVec]
  simp

private lemma shiftMat_pow_mulVec_apply {K : Type} [Field K] (n : ℕ) :
    ∀ (k : ℕ) (v : Fin n → K) (i : Fin n),
      ((shiftMat n) ^ k).mulVec v i = if h : i.val + k < n then v ⟨i.val + k, h⟩ else 0 := by
  intro k
  induction k with
  | zero =>
    intro v i
    simp [pow_zero, Matrix.one_mulVec, i.isLt]
  | succ k ih =>
    intro v i
    rw [pow_succ', ← Matrix.mulVec_mulVec, shiftMat_mulVec_apply]
    split_ifs with h1 h2 h3
    · rw [ih v ⟨i.val + 1, h1⟩]
      have h' : i.val + 1 + k < n := by omega
      rw [dif_pos h']
      congr 1
      ext; simp; omega
    · rw [ih v ⟨i.val + 1, h1⟩]
      have h' : ¬ i.val + 1 + k < n := by omega
      rw [dif_neg h']
    · omega
    · rfl

private lemma aeval_jordanBlock_step {K : Type} [Field K] (n : ℕ) (lam : K) :
    ∀ (p : Polynomial K) (k : Fin (n + 1)),
      (∀ v ∈ stdFlag n k, (Polynomial.aeval (jordanBlock n lam) p).mulVec v ∈ stdFlag n k) ∧
      (∀ (i : Fin n), k = i.succ → ∀ v ∈ stdFlag n i.succ,
        (Polynomial.aeval (jordanBlock n lam) p).mulVec v -
          Polynomial.aeval lam p • v ∈ stdFlag n i.castSucc) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro k
    constructor
    · intro v hv
      rw [map_add, Matrix.add_mulVec]
      exact Submodule.add_mem _ ((ihp k).1 v hv) ((ihq k).1 v hv)
    · intro i hik v hv
      rw [map_add, map_add, Matrix.add_mulVec, add_smul]
      have h1 := (ihp k).2 i hik v hv
      have h2 := (ihq k).2 i hik v hv
      have heq : (Polynomial.aeval (jordanBlock n lam) p).mulVec v +
          (Polynomial.aeval (jordanBlock n lam) q).mulVec v -
          (Polynomial.aeval lam p • v + Polynomial.aeval lam q • v) =
          ((Polynomial.aeval (jordanBlock n lam) p).mulVec v - Polynomial.aeval lam p • v) +
          ((Polynomial.aeval (jordanBlock n lam) q).mulVec v - Polynomial.aeval lam q • v) := by
        abel
      rw [heq]
      exact Submodule.add_mem _ h1 h2
  | monomial m a =>
    -- Prove by induction on m
    suffices hmon : ∀ (m : ℕ) (a : K) (k : Fin (n + 1)),
        (∀ v ∈ stdFlag n k,
          (a • (jordanBlock n lam) ^ m).mulVec v ∈ stdFlag n k) ∧
        (∀ (i : Fin n), k = i.succ → ∀ v ∈ stdFlag n i.succ,
          (a • (jordanBlock n lam) ^ m).mulVec v - (a * lam ^ m) • v ∈ stdFlag n i.castSucc) by
      intro k
      have h := hmon m a k
      have hJ : Polynomial.aeval (jordanBlock n lam) (Polynomial.monomial m a) =
          a • (jordanBlock n lam) ^ m := by
        rw [Polynomial.aeval_monomial, Algebra.smul_def]
      have hL : Polynomial.aeval lam (Polynomial.monomial m a) = a * lam ^ m := by
        simp [Polynomial.aeval_monomial]
      rw [hJ, hL]
      exact h
    intro m
    induction m with
    | zero =>
      intro a k
      constructor
      · intro v hv
        rw [pow_zero, smul_mulVec_eq, Matrix.one_mulVec]
        exact Submodule.smul_mem _ a hv
      · intro i _ v _
        rw [pow_zero, pow_zero, mul_one, smul_mulVec_eq, Matrix.one_mulVec, sub_self]
        exact Submodule.zero_mem _
    | succ m ihm =>
      intro a k
      have hJ_step : ∀ (j : Fin n) (v : Fin n → K), v ∈ stdFlag n j.succ →
          (jordanBlock n lam).mulVec v - lam • v ∈ stdFlag n j.castSucc := by
        intro j v hv r hr
        change j.val ≤ r.val at hr
        rw [jordanBlock_mulVec_sub, shiftMat_mulVec_apply]
        split_ifs with hlt
        · exact hv ⟨r.val + 1, hlt⟩ (by change j.val + 1 ≤ r.val + 1; omega)
        · rfl
      have hJ_inv : ∀ (t : Fin (n + 1)) (v : Fin n → K), v ∈ stdFlag n t →
          (jordanBlock n lam).mulVec v ∈ stdFlag n t := by
        intro t v hv r hr
        rw [jordanBlock_eq_add_shift, Matrix.add_mulVec, smul_mulVec_eq,
          Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, shiftMat_mulVec_apply]
        have h1 : v r = 0 := hv r hr
        rw [h1, smul_zero, zero_add]
        split_ifs with hlt
        · exact hv ⟨r.val + 1, hlt⟩ (by change t.val ≤ r.val + 1; omega)
        · rfl
      constructor
      · intro v hv
        rw [pow_succ', smul_mulVec_eq, ← Matrix.mulVec_mulVec]
        have h1 : ((1 : K) • (jordanBlock n lam) ^ m).mulVec v ∈ stdFlag n k := (ihm 1 k).1 v hv
        rw [one_smul] at h1
        exact Submodule.smul_mem _ a (hJ_inv k _ h1)
      · intro i hik v hv
        have h1 := (ihm 1 i.succ).2 i rfl v hv
        rw [one_smul, one_mul] at h1
        have h2 : (jordanBlock n lam).mulVec
            (((jordanBlock n lam) ^ m).mulVec v - lam ^ m • v) ∈ stdFlag n i.castSucc :=
          hJ_inv i.castSucc _ h1
        have h3 : lam ^ m • ((jordanBlock n lam).mulVec v - lam • v) ∈ stdFlag n i.castSucc :=
          Submodule.smul_mem _ (lam ^ m) (hJ_step i v hv)
        have h4 : ((jordanBlock n lam) ^ (m + 1)).mulVec v - lam ^ (m + 1) • v ∈
            stdFlag n i.castSucc := by
          have heq : ((jordanBlock n lam) ^ (m + 1)).mulVec v - lam ^ (m + 1) • v =
              (jordanBlock n lam).mulVec (((jordanBlock n lam) ^ m).mulVec v - lam ^ m • v) +
              lam ^ m • ((jordanBlock n lam).mulVec v - lam • v) := by
            rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
              smul_sub, smul_smul, pow_succ]
            abel
          rw [heq]
          exact Submodule.add_mem _ h2 h3
        have h5 := Submodule.smul_mem _ a h4
        rw [smul_sub, ← smul_mulVec_eq, smul_smul] at h5
        exact h5

private lemma aeval_scalar_mat {K : Type} [Field K] (n : ℕ) (lam : K) (p : Polynomial K) :
    Polynomial.aeval (lam • (1 : Matrix (Fin n) (Fin n) K)) p =
      (Polynomial.aeval lam p) • (1 : Matrix (Fin n) (Fin n) K) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, add_smul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_pow, one_pow, smul_mul_assoc, Matrix.one_mul, smul_smul]
    rfl

private theorem jordanBlock_theorem :
    ∀ (K : Type) [Field K] (n : ℕ) (_ : 2 ≤ n) (lam : K),
      HasOneDimFiltration (Polynomial.aeval (jordanBlock n lam)) (fun _ => Polynomial.aeval lam) ∧
      (∀ p : Polynomial K,
        (Polynomial.aeval (jordanBlock n lam) p).trace =
          (Polynomial.aeval (lam • (1 : Matrix (Fin n) (Fin n) K)) p).trace) ∧
      (∀ U W : Submodule K (Fin n → K),
        (∀ v ∈ U, (jordanBlock n lam).mulVec v ∈ U) →
        (∀ v ∈ W, (jordanBlock n lam).mulVec v ∈ W) →
        U ⊔ W = ⊤ → U ⊓ W = ⊥ → U = ⊥ ∨ W = ⊥) ∧
      (¬ ∃ P : Matrix (Fin n) (Fin n) K,
        IsUnit P ∧ P * jordanBlock n lam = (lam • (1 : Matrix (Fin n) (Fin n) K)) * P) := by
  intro K _ n hn lam
  have hfil : HasOneDimFiltration (Polynomial.aeval (jordanBlock n lam))
      (fun _ => Polynomial.aeval lam) := by
    refine ⟨stdFlag n, ?_, ?_, ?_, ?_, ?_⟩
    · ext v
      simp only [stdFlag, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Fin.val_zero, Nat.zero_le, forall_const, Submodule.mem_bot]
      exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩
    · ext v
      simp only [stdFlag, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, Fin.val_last, Submodule.mem_top, iff_true]
      intro i hi
      omega
    · intro i v hv r hr
      exact hv r (by change i.val + 1 ≤ r.val at hr; change i.val ≤ r.val; omega)
    · intro i
      refine ⟨Pi.single i (1 : K), ?_, ?_⟩
      · intro r hr
        have hne : r ≠ i := fun h => by
          have hv := congrArg Fin.val h
          change i.val + 1 ≤ r.val at hr
          omega
        exact Pi.single_eq_of_ne hne 1
      · intro h
        have := h i (le_rfl)
        simp at this
    · intro i p v hv
      exact (aeval_jordanBlock_step n lam p i.succ).2 i rfl v hv
  refine ⟨hfil, ?_, ?_, ?_⟩
  · intro p
    rw [filtration_trace_eq K (Polynomial K) n _ _ hfil p, aeval_scalar_mat,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul, mul_comm]
  · intro U W hU hW _ hinf
    have h0_lt : 0 < n := by omega
    let e0 : Fin n → K := Pi.single ⟨0, h0_lt⟩ 1
    have hcontains_e0 : ∀ (M : Submodule K (Fin n → K)),
        (∀ v ∈ M, (jordanBlock n lam).mulVec v ∈ M) → M ≠ ⊥ → e0 ∈ M := by
      classical
      intro M hM hMne
      have hshift_inv : ∀ v ∈ M, (shiftMat n).mulVec v ∈ M := by
        intro v hv
        rw [← jordanBlock_mulVec_sub n lam v]
        exact Submodule.sub_mem _ (hM v hv) (Submodule.smul_mem _ lam hv)
      have hpow_inv : ∀ (k : ℕ) (v : Fin n → K), v ∈ M → ((shiftMat n) ^ k).mulVec v ∈ M := by
        intro k
        induction k with
        | zero => intro v hv; rwa [pow_zero, Matrix.one_mulVec]
        | succ k ih =>
          intro v hv
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hshift_inv _ (ih v hv)
      have hex_nz : ∃ u ∈ M, u ≠ 0 := by
        by_contra h
        push Not at h
        apply hMne
        ext u
        simp only [Submodule.mem_bot]
        exact ⟨fun hu => h u hu, fun hu => hu ▸ Submodule.zero_mem M⟩
      obtain ⟨u, huM, hu_ne⟩ := hex_nz
      let S : Finset (Fin n) := Finset.univ.filter (fun i => u i ≠ 0)
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hu_ne
        ext i
        by_contra hui
        have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
        rw [h] at this
        exact Finset.notMem_empty i this
      let m : Fin n := S.max' hSne
      have hm_nz : u m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
      have hvec_eq : ((shiftMat n) ^ m.val).mulVec u = u m • e0 := by
        ext i
        rw [shiftMat_pow_mulVec_apply]
        by_cases hi0 : i.val = 0
        · have hi_eq : i = ⟨0, h0_lt⟩ := Fin.ext hi0
          subst hi_eq
          have hlt : 0 + m.val < n := by omega
          rw [dif_pos hlt]
          have hidx : (⟨0 + m.val, hlt⟩ : Fin n) = m := Fin.ext (by simp)
          rw [hidx]
          simp [e0]
        · have hi_ne : i ≠ ⟨0, h0_lt⟩ := fun h => hi0 (congrArg Fin.val h)
          simp only [e0, Pi.smul_apply, Pi.single_eq_of_ne hi_ne, smul_zero]
          split_ifs with hlt
          · by_contra hnz
            have hmem : (⟨i.val + m.val, hlt⟩ : Fin n) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            have hle := Finset.le_max' S ⟨i.val + m.val, hlt⟩ hmem
            change i.val + m.val ≤ m.val at hle
            omega
          · rfl
      have hmem_smul : u m • e0 ∈ M := by
        rw [← hvec_eq]
        exact hpow_inv m.val u huM
      have hmem_e0 := Submodule.smul_mem M (u m)⁻¹ hmem_smul
      rwa [smul_smul, inv_mul_cancel₀ hm_nz, one_smul] at hmem_e0
    by_contra hboth
    push Not at hboth
    have h1 : e0 ∈ U := hcontains_e0 U hU hboth.1
    have h2 : e0 ∈ W := hcontains_e0 W hW hboth.2
    have h3 : e0 ∈ U ⊓ W := ⟨h1, h2⟩
    rw [hinf, Submodule.mem_bot] at h3
    have h4 := congrFun h3 ⟨0, h0_lt⟩
    simp [e0] at h4
  · rintro ⟨P, hPunit, hPeq⟩
    obtain ⟨Q, hQP⟩ := hPunit.exists_left_inv
    have hJ_eq : jordanBlock n lam = lam • (1 : Matrix (Fin n) (Fin n) K) := by
      calc jordanBlock n lam = 1 * jordanBlock n lam := (Matrix.one_mul _).symm
        _ = Q * (P * jordanBlock n lam) := by rw [← hQP, Matrix.mul_assoc]
        _ = Q * ((lam • (1 : Matrix (Fin n) (Fin n) K)) * P) := by rw [hPeq]
        _ = lam • (Q * P) := by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
        _ = lam • (1 : Matrix (Fin n) (Fin n) K) := by rw [hQP]
    have h01 := congrFun (congrFun hJ_eq ⟨0, by omega⟩) ⟨1, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    simp [jordanBlock, hne] at h01

end OMA.P_mo_20419

theorem OMA.solution : type_of% @OMA.S_mo_20419.main :=
  ⟨OMA.P_mo_20419.filtration_trace_eq,
   OMA.P_mo_20419.char_eq_iff_multiset_eq,
   OMA.P_mo_20419.jordanBlock_theorem⟩
