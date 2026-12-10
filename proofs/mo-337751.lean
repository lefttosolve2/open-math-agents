import OMAStatements.S_mo_337751

namespace OMA.S_mo_337751

open Matrix

private abbrev f0 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩
private abbrev fn1 {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨n - 1, by omega⟩

private lemma f0_ne_fn1 {n : ℕ} (hn : 2 ≤ n) : f0 hn ≠ fn1 hn := by
  intro h
  have : 0 = n - 1 := congrArg Fin.val h
  omega

private lemma elemMat_apply {n : ℕ} (p q i j : Fin n) (m : ℤ) :
    elemMat p q m i j = (if i = j then 1 else 0) + (if i = p ∧ j = q then m else 0) := by
  classical
  simp [elemMat, Matrix.one_apply, Matrix.single, eq_comm]

private lemma mul_elemMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (A * elemMat p q m) i j = A i j + if j = q then A i p * m else 0 := by
  classical
  rw [elemMat, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single]
  congr 1
  by_cases hj : j = q
  · subst hj
    rw [if_pos rfl]
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hkp
      simp [hkp.symm]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · rw [if_neg hj]
    exact Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hj])

private lemma elemMat_mul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (p q i j : Fin n) (m : ℤ) :
    (elemMat p q m * A) i j = A i j + if i = p then m * A q j else 0 := by
  classical
  rw [elemMat, Matrix.add_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single]
  congr 1
  by_cases hi : i = p
  · subst hi
    rw [if_pos rfl]
    rw [Finset.sum_eq_single q]
    · simp
    · intro k _ hkq
      simp [hkq.symm]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  · rw [if_neg hi]
    exact Finset.sum_eq_zero (fun k _ => by simp [Ne.symm hi])

private lemma elemSL_zero {n : ℕ} (p q : Fin n) (hpq : p ≠ q) :
    elemSL p q hpq 0 = 1 := by
  ext i j
  simp [elemSL, elemMat_apply, Matrix.one_apply]

private lemma elemSL_mul_same {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a b : ℤ) :
    elemSL p q hpq a * elemSL p q hpq b = elemSL p q hpq (a + b) := by
  ext i j
  change (elemMat p q a * elemMat p q b) i j = elemMat p q (a + b) i j
  rw [mul_elemMat_apply, elemMat_apply, elemMat_apply, elemMat_apply]
  by_cases hj : j = q
  · subst hj
    by_cases hi : i = p
    · subst hi
      simp [hpq]
    · simp [hi, hpq]
  · simp [hj]

private lemma elemSL_inv {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (a : ℤ) :
    (elemSL p q hpq a)⁻¹ = elemSL p q hpq (-a) := by
  apply inv_eq_of_mul_eq_one_right
  rw [elemSL_mul_same, add_neg_cancel, elemSL_zero]

private lemma elemSL_isUpperUni {n : ℕ} (p q : Fin n) (hpq : p < q) (m : ℤ) :
    IsUpperUni (elemSL p q (ne_of_lt hpq) m) := by
  constructor
  · intro i
    change elemMat p q m i i = 1
    rw [elemMat_apply]
    have hneq : ¬ (i = p ∧ i = q) := by
      rintro ⟨rfl, h⟩
      exact ne_of_lt hpq h
    simp [hneq]
  · intro i j hji
    change elemMat p q m i j = 0
    rw [elemMat_apply]
    have hij : i ≠ j := ne_of_gt hji
    have hneq : ¬ (i = p ∧ j = q) := by
      rintro ⟨rfl, rfl⟩
      exact not_lt_of_gt hji hpq
    simp [hij, hneq]

private lemma cornerSL_isUpperUni {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    IsUpperUni (cornerSL hn m) := by
  have hlt : f0 hn < fn1 hn := by
    change 0 < n - 1
    omega
  exact elemSL_isUpperUni _ _ hlt m

private lemma cornerSL_inCenterU {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    InCenterU (cornerSL hn m) := by
  refine ⟨cornerSL_isUpperUni hn m, ?_⟩
  intro B hB
  ext i j
  change (elemMat (f0 hn) (fn1 hn) m * B.1) i j =
    (B.1 * elemMat (f0 hn) (fn1 hn) m) i j
  rw [elemMat_mul_apply, mul_elemMat_apply]
  congr 1
  have hrow : ∀ x : Fin n, B.1 (fn1 hn) x = if x = fn1 hn then 1 else 0 := by
    intro x
    by_cases hx : x = fn1 hn
    · subst hx
      simp [hB.1]
    · rw [if_neg hx]
      apply hB.2
      change x.val < n - 1
      have hne : x.val ≠ n - 1 := fun h => hx (Fin.ext h)
      omega
  have hcol : ∀ x : Fin n, B.1 x (f0 hn) = if x = f0 hn then 1 else 0 := by
    intro x
    by_cases hx : x = f0 hn
    · subst hx
      simp [hB.1]
    · rw [if_neg hx]
      apply hB.2
      change 0 < x.val
      have hne : x.val ≠ 0 := fun h => hx (Fin.ext h)
      omega
  rw [hrow j, hcol i]
  split_ifs <;> ring

private lemma inCenterU_eq_cornerSL {n : ℕ} (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ)
    (hA : InCenterU A) : ∃ m : ℤ, A = cornerSL hn m := by
  refine ⟨A.1 (f0 hn) (fn1 hn), ?_⟩
  ext i j
  change A.1 i j = elemMat (f0 hn) (fn1 hn) (A.1 (f0 hn) (fn1 hn)) i j
  rw [elemMat_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : i ≠ j := ne_of_lt hij
    rw [if_neg hne, zero_add]
    by_cases hcor : i = f0 hn ∧ j = fn1 hn
    · rcases hcor with ⟨rfl, rfl⟩
      simp
    · rw [if_neg hcor]
      by_cases hj : j.val < n - 1
      · let q : Fin n := fn1 hn
        have hjq : j < q := hj
        let B := elemSL j q (ne_of_lt hjq) 1
        have hcomm := hA.2 B (elemSL_isUpperUni j q hjq 1)
        have hent := congrArg (fun M : SpecialLinearGroup (Fin n) ℤ => M.1 i q) hcomm
        change (A.1 * elemMat j q 1) i q = (elemMat j q 1 * A.1) i q at hent
        rw [mul_elemMat_apply, elemMat_mul_apply] at hent
        simp only [ite_true, mul_one, if_neg hne, add_zero] at hent
        omega
      · have hjval : j = fn1 hn := Fin.ext (show j.val = n - 1 by omega)
        have hi0 : 0 < i.val := by
          by_contra h0
          apply hcor
          exact ⟨Fin.ext (show i.val = 0 by omega), hjval⟩
        let p : Fin n := f0 hn
        have hpi : p < i := show (0 : ℕ) < i.val from hi0
        let B := elemSL p i (ne_of_lt hpi) 1
        have hcomm := hA.2 B (elemSL_isUpperUni p i hpi 1)
        have hent := congrArg (fun M : SpecialLinearGroup (Fin n) ℤ => M.1 p (fn1 hn)) hcomm
        change (A.1 * elemMat p i 1) p (fn1 hn) =
          (elemMat p i 1 * A.1) p (fn1 hn) at hent
        rw [mul_elemMat_apply, elemMat_mul_apply] at hent
        have hneq' : fn1 hn ≠ i := by
          rw [← hjval]
          exact ne_of_gt hij
        simp only [if_neg hneq', ite_true, one_mul, add_zero] at hent
        rw [hjval]
        omega
  · have hcor : ¬ (i = f0 hn ∧ i = fn1 hn) := by
      rintro ⟨h1, h2⟩
      exact f0_ne_fn1 hn (h1.symm.trans h2)
    simp [hA.1.1 i, hcor]
  · have hne : i ≠ j := ne_of_gt hji
    have hcor : ¬ (i = f0 hn ∧ j = fn1 hn) := by
      rintro ⟨h1, h2⟩
      have hlt : j.val < i.val := hji
      have hi0 : i.val = 0 := congrArg Fin.val h1
      omega
    simp [hA.1.2 i j hji, hne, hcor]

private lemma cornerSL_injective {n : ℕ} (hn : 2 ≤ n) : Function.Injective (cornerSL hn) := by
  intro a b hab
  have hent := congrArg (fun M : SpecialLinearGroup (Fin n) ℤ =>
    M.1 (f0 hn) (fn1 hn)) hab
  change elemMat (f0 hn) (fn1 hn) a (f0 hn) (fn1 hn) =
    elemMat (f0 hn) (fn1 hn) b (f0 hn) (fn1 hn) at hent
  rw [elemMat_apply, elemMat_apply] at hent
  simpa [f0_ne_fn1 hn] using hent

private lemma cornerSL_zpow {n : ℕ} (hn : 2 ≤ n) (m k : ℤ) :
    (cornerSL hn m) ^ k = cornerSL hn (m * k) := by
  have h0 : cornerSL hn 0 = 1 := elemSL_zero _ _ _
  have hadd : ∀ a b : ℤ, cornerSL hn a * cornerSL hn b = cornerSL hn (a + b) :=
    fun a b => elemSL_mul_same _ _ _ a b
  have hnpow : ∀ d : ℕ, (cornerSL hn m) ^ d = cornerSL hn (m * d) := by
    intro d
    induction d with
    | zero => simp [h0]
    | succ d ih =>
      rw [pow_succ, ih, hadd]
      congr 1
      push_cast
      ring
  cases k with
  | ofNat d =>
    simpa [Int.ofNat_eq_natCast] using hnpow d
  | negSucc d =>
    rw [zpow_negSucc, hnpow (d + 1)]
    have hinv : (cornerSL hn (m * ↑(d + 1)))⁻¹ = cornerSL hn (-(m * ↑(d + 1))) :=
      elemSL_inv _ _ _ _
    rw [hinv]
    congr 1
    simp [Int.negSucc_eq]
    ring

private lemma generator_iff {n : ℕ} (hn : 2 ≤ n) (A : SpecialLinearGroup (Fin n) ℤ) :
    (InCenterU A ∧ ∀ B : SpecialLinearGroup (Fin n) ℤ, InCenterU B → ∃ k : ℤ, B = A ^ k) ↔
      (A = cornerSL hn 1 ∨ A = cornerSL hn (-1)) := by
  constructor
  · rintro ⟨hA, hgen⟩
    obtain ⟨m, rfl⟩ := inCenterU_eq_cornerSL hn A hA
    obtain ⟨k, hk⟩ := hgen (cornerSL hn 1) (cornerSL_inCenterU hn 1)
    rw [cornerSL_zpow] at hk
    have hmk : 1 = m * k := cornerSL_injective hn hk
    have habs : m.natAbs * k.natAbs = 1 := by
      rw [← Int.natAbs_mul, ← hmk]
      rfl
    have hm1 : m.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right habs
    have hm : m = 1 ∨ m = -1 := by omega
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨cornerSL_inCenterU hn 1, ?_⟩
      intro B hB
      obtain ⟨m, rfl⟩ := inCenterU_eq_cornerSL hn B hB
      refine ⟨m, ?_⟩
      rw [cornerSL_zpow, one_mul]
    · refine ⟨cornerSL_inCenterU hn (-1), ?_⟩
      intro B hB
      obtain ⟨m, rfl⟩ := inCenterU_eq_cornerSL hn B hB
      refine ⟨-m, ?_⟩
      rw [cornerSL_zpow]
      congr 1
      ring

private lemma chevalley_commutator {n : ℕ} (hn : 3 ≤ n) (k : Fin n)
    (hk0 : 0 < k.val) (hkn : k.val < n - 1) (m : ℤ) :
    let e1k := elemSL ⟨0, by omega⟩ k (by intro h; have h' : 0 = k.val := congrArg Fin.val h; omega) 1
    let ekn := elemSL k ⟨n - 1, by omega⟩ (by intro h; have h' : k.val = n - 1 := congrArg Fin.val h; omega) m
    e1k * ekn * e1k⁻¹ * ekn⁻¹ = cornerSL (by omega) m := by
  intro e1k ekn
  have hn2 : 2 ≤ n := by omega
  have h1k_inv : e1k⁻¹ = elemSL (f0 hn2) k
      (by intro h; have h' : 0 = k.val := congrArg Fin.val h; omega) (-1) := elemSL_inv _ _ _ 1
  have hkn_inv : ekn⁻¹ = elemSL k (fn1 hn2)
      (by intro h; have h' : k.val = n - 1 := congrArg Fin.val h; omega) (-m) := elemSL_inv _ _ _ m
  rw [h1k_inv, hkn_inv]
  ext i j
  change (((elemMat (f0 hn2) k 1 * elemMat k (fn1 hn2) m) *
      elemMat (f0 hn2) k (-1)) * elemMat k (fn1 hn2) (-m)) i j =
    elemMat (f0 hn2) (fn1 hn2) m i j
  rw [mul_elemMat_apply, mul_elemMat_apply, mul_elemMat_apply, mul_elemMat_apply,
    mul_elemMat_apply, mul_elemMat_apply, mul_elemMat_apply]
  simp only [elemMat_apply]
  have h0k : f0 hn2 ≠ k := fun h => by
    have : 0 = k.val := congrArg Fin.val h
    omega
  have hkn' : k ≠ fn1 hn2 := fun h => by
    have : k.val = n - 1 := congrArg Fin.val h
    omega
  have h0n : f0 hn2 ≠ fn1 hn2 := f0_ne_fn1 hn2
  by_cases hi0 : i = f0 hn2 <;> by_cases hik : i = k <;>
    by_cases hj0 : j = f0 hn2 <;> by_cases hjk : j = k <;>
    by_cases hjn : j = fn1 hn2 <;>
    simp [hi0, hik, hj0, hjk, hjn, h0k, h0k.symm, hkn', hkn'.symm, h0n]

private lemma weylTheta_apply {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (weylTheta hn).1 i j =
      if i = f0 hn ∧ j = fn1 hn then 1
      else if i = fn1 hn ∧ j = f0 hn then -1
      else if i = j ∧ i ≠ f0 hn ∧ i ≠ fn1 hn then 1
      else 0 := by
  change ((elemMat (f0 hn) (fn1 hn) 1 *
      elemMat (fn1 hn) (f0 hn) (-1)) *
      elemMat (f0 hn) (fn1 hn) 1) i j = _
  rw [mul_elemMat_apply, mul_elemMat_apply, mul_elemMat_apply]
  simp only [elemMat_apply]
  have h0n : f0 hn ≠ fn1 hn := f0_ne_fn1 hn
  by_cases hi0 : i = f0 hn <;> by_cases hin : i = fn1 hn <;>
    by_cases hj0 : j = f0 hn <;> by_cases hjn : j = fn1 hn <;>
    by_cases hij : i = j <;>
    simp [hi0, hin, hj0, hjn, hij, h0n, h0n.symm, Ne.symm]

private lemma weylTheta_mul_apply {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ((weylTheta hn).1 * A) i j =
      if i = f0 hn then A (fn1 hn) j
      else if i = fn1 hn then -A (f0 hn) j
      else A i j := by
  classical
  have h0n : f0 hn ≠ fn1 hn := f0_ne_fn1 hn
  rw [Matrix.mul_apply]
  by_cases hi0 : i = f0 hn
  · subst hi0
    rw [if_pos rfl, Finset.sum_eq_single (fn1 hn)]
    · simp [weylTheta_apply hn]
    · intro k _ hk
      simp [weylTheta_apply hn, hk, h0n]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [if_neg hi0]
    by_cases hin : i = fn1 hn
    · subst hin
      rw [if_pos rfl, Finset.sum_eq_single (f0 hn)]
      · simp [weylTheta_apply hn, h0n.symm]
      · intro k _ hk
        simp [weylTheta_apply hn, hk, h0n.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [if_neg hin, Finset.sum_eq_single i]
      · simp [weylTheta_apply hn, hi0, hin]
      · intro k _ hk
        simp [weylTheta_apply hn, hi0, hin, hk.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h

private lemma weylTheta_conj_corner {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    weylTheta hn * cornerSL hn m * (weylTheta hn)⁻¹ = oppCornerSL hn (-m) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  change ((weylTheta hn).1 * elemMat (f0 hn) (fn1 hn) m) i j =
    (elemMat (fn1 hn) (f0 hn) (-m) * (weylTheta hn).1) i j
  rw [weylTheta_mul_apply hn, elemMat_mul_apply]
  simp only [elemMat_apply, weylTheta_apply hn]
  have h0n : f0 hn ≠ fn1 hn := f0_ne_fn1 hn
  by_cases hi0 : i = f0 hn <;> by_cases hin : i = fn1 hn <;>
    by_cases hj0 : j = f0 hn <;> by_cases hjn : j = fn1 hn <;>
    by_cases hij : i = j <;>
    simp [hi0, hin, hj0, hjn, hij, h0n, h0n.symm, Ne.symm]

private lemma weylTheta_pow_four {n : ℕ} (hn : 2 ≤ n) :
    (weylTheta hn) ^ (4 : ℕ) = 1 := by
  have h2 : ∀ i j : Fin n, ((weylTheta hn) ^ (2 : ℕ)).1 i j =
      if i = j then (if i = f0 hn ∨ i = fn1 hn then -1 else 1) else 0 := by
    intro i j
    rw [sq]
    change ((weylTheta hn).1 * (weylTheta hn).1) i j = _
    rw [weylTheta_mul_apply hn, weylTheta_apply hn, weylTheta_apply hn, weylTheta_apply hn]
    have h0n : f0 hn ≠ fn1 hn := f0_ne_fn1 hn
    by_cases hi0 : i = f0 hn <;> by_cases hin : i = fn1 hn <;>
      by_cases hj0 : j = f0 hn <;> by_cases hjn : j = fn1 hn <;>
      by_cases hij : i = j <;>
      simp [hi0, hin, hj0, hjn, hij, h0n, h0n.symm, Ne.symm]
  have h4 : (weylTheta hn) ^ (4 : ℕ) = (weylTheta hn) ^ (2 : ℕ) * (weylTheta hn) ^ (2 : ℕ) := by
    rw [← pow_add]
  rw [h4]
  ext i j
  change (((weylTheta hn) ^ (2 : ℕ)).1 * ((weylTheta hn) ^ (2 : ℕ)).1) i j = (1 : Matrix (Fin n) (Fin n) ℤ) i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · rw [h2 i i, h2 i j]
    by_cases hij : i = j
    · subst hij
      by_cases h0 : i = f0 hn ∨ i = fn1 hn <;> simp [h0]
    · simp [hij]
  · intro k _ hki
    rw [h2 i k]
    simp [hki.symm]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma upperUni_mul_cornerSL {n : ℕ} (hn : 2 ≤ n)
    (U : SpecialLinearGroup (Fin n) ℤ) (hU : IsUpperUni U) (m : ℤ) :
    IsUpperUni (U * cornerSL hn m) := by
  constructor
  · intro i
    change (U.1 * elemMat (f0 hn) (fn1 hn) m) i i = 1
    rw [mul_elemMat_apply]
    by_cases hi : i = fn1 hn
    · subst hi
      have h0 : U.1 (fn1 hn) (f0 hn) = 0 := by
        apply hU.2
        change 0 < n - 1
        omega
      simp [hU.1, h0]
    · simp [hU.1, hi]
  · intro i j hji
    change (U.1 * elemMat (f0 hn) (fn1 hn) m) i j = 0
    rw [mul_elemMat_apply]
    have hjn : j ≠ fn1 hn := by
      intro h
      have hval : j.val = n - 1 := congrArg Fin.val h
      have hlt : j.val < i.val := hji
      omega
    simp [hU.2 i j hji, hjn]

private lemma bruhat_mul_cornerSL {n : ℕ} (hn : 2 ≤ n) (g : SpecialLinearGroup (Fin n) ℤ) (m : ℤ)
    (hg : InBruhatBigCell g) : InBruhatBigCell (g * cornerSL hn m) := by
  obtain ⟨L, D, U, hL, hD, hU, rfl⟩ := hg
  refine ⟨L, D, U * cornerSL hn m, hL, hD, upperUni_mul_cornerSL hn U hU m, ?_⟩
  rw [mul_assoc]

private lemma highestPosRoot_iff {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    IsHighestPosRoot i j ↔ i = f0 hn ∧ j = fn1 hn := by
  constructor
  · rintro ⟨_, hmax, hmin⟩
    constructor
    · apply Fin.ext
      change i.val = 0
      by_contra hi0
      have hlt : f0 hn < i := show (0 : ℕ) < i.val by omega
      exact hmin (f0 hn) hlt
    · apply Fin.ext
      change j.val = n - 1
      by_contra hjn
      have hlt : j < fn1 hn := show j.val < n - 1 by omega
      exact hmax (fn1 hn) hlt
  · rintro ⟨rfl, rfl⟩
    refine ⟨show (0 : ℕ) < n - 1 by omega, ?_, ?_⟩
    · intro k hk
      have : n - 1 < k.val := hk
      omega
    · intro k hk
      have : k.val < 0 := hk
      omega

end OMA.S_mo_337751

open OMA.S_mo_337751 in
theorem OMA.solution : type_of% @OMA.S_mo_337751.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn A
    exact ⟨inCenterU_eq_cornerSL hn A, fun ⟨m, hm⟩ => hm ▸ cornerSL_inCenterU hn m⟩
  · intro n hn
    exact ⟨elemSL_zero _ _ _, fun m k => elemSL_mul_same _ _ _ m k,
      cornerSL_injective hn, generator_iff hn⟩
  · intro n hn k hk0 hkn m
    exact chevalley_commutator hn k hk0 hkn m
  · intro n hn
    exact ⟨weylTheta_conj_corner hn, weylTheta_pow_four hn⟩
  · intro n hn g m hg
    exact bruhat_mul_cornerSL hn g m hg
  · intro n hn i j
    exact highestPosRoot_iff hn i j
