import OMAStatements.S_mo_45903

namespace OMA.P_mo_45903

open OMA.S_mo_45903

-- ============================================================================
-- Helper Lemmas for Part 1
-- ============================================================================

private theorem sumFinNat_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i = g i) → sumFinNat n f = sumFinNat n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFinNat]
    rw [sumFinNat_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFinNat_add : ∀ (n : Nat) (f g : Fin n → Nat),
    sumFinNat n (fun i => f i + g i) = sumFinNat n f + sumFinNat n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFinNat]
    rw [sumFinNat_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFinNat_zero : ∀ (n : Nat),
    sumFinNat n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumFinNat]
    rw [sumFinNat_zero n]

private theorem sumFinNat_const : ∀ (n c : Nat),
    sumFinNat n (fun _ => c) = n * c
  | 0, _ => by simp [sumFinNat]
  | n + 1, c => by
    simp only [sumFinNat]
    rw [sumFinNat_const n c, Nat.succ_mul]

private theorem sumFinNat_mul_left : ∀ (n c : Nat) (f : Fin n → Nat),
    sumFinNat n (fun i => c * f i) = c * sumFinNat n f
  | 0, _, _ => by simp [sumFinNat]
  | n + 1, c, f => by
    simp only [sumFinNat]
    rw [sumFinNat_mul_left n c (fun i => f i.castSucc), Nat.mul_add]

private theorem sumFinNat_ite_eq : ∀ {n : Nat} (j : Fin n) (f : Fin n → Nat),
    sumFinNat n (fun i => if i = j then f i else 0) = f j
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    simp only [sumFinNat]
    by_cases hj : j.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro heq; rw [← heq] at hj; exact Nat.lt_irrefl n hj
      let j' : Fin n := ⟨j.val, hj⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hsub : sumFinNat n (fun i => if i.castSucc = j then f i.castSucc else 0) =
                  sumFinNat n (fun i => if i = j' then f i.castSucc else 0) := by
        apply sumFinNat_congr
        intro i
        by_cases hi : i = j'
        · subst hi; simp [hcast]
        · have hi2 : i.castSucc ≠ j := by
            intro heq; apply hi; apply Fin.ext; exact (congrArg Fin.val heq : i.val = j.val)
          simp [hi, hi2]
      rw [hsub, sumFinNat_ite_eq j' (fun i => f i.castSucc), if_neg hne, Nat.add_zero, hcast]
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp; have := j.isLt; omega
      subst hjeq
      have hsub : sumFinNat n (fun i => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then f i.castSucc else 0) =
                  sumFinNat n (fun _ => 0) := by
        apply sumFinNat_congr
        intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have hv : i.val = n := congrArg Fin.val heq
          have := i.isLt; omega
        simp [hne]
      rw [hsub, sumFinNat_zero, if_pos rfl, Nat.zero_add]

private theorem sumFinNat_split_ne : ∀ {n : Nat} (j : Fin n) (f : Fin n → Nat),
    sumFinNat n (fun i => if i = j then 0 else f i) + f j = sumFinNat n f
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, f => by
    simp only [sumFinNat]
    by_cases hj : j.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro heq; rw [← heq] at hj; exact Nat.lt_irrefl n hj
      let j' : Fin n := ⟨j.val, hj⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have hsub : sumFinNat n (fun i => if i.castSucc = j then 0 else f i.castSucc) =
                  sumFinNat n (fun i => if i = j' then 0 else f i.castSucc) := by
        apply sumFinNat_congr
        intro i
        by_cases hi : i = j'
        · subst hi; simp [hcast]
        · have hi2 : i.castSucc ≠ j := by
            intro heq; apply hi; apply Fin.ext; exact (congrArg Fin.val heq : i.val = j.val)
          simp [hi, hi2]
      rw [hsub, if_neg hne]
      have ih := sumFinNat_split_ne j' (fun i => f i.castSucc)
      rw [hcast] at ih
      omega
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp; have := j.isLt; omega
      subst hjeq
      have hsub : sumFinNat n (fun i => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then 0 else f i.castSucc) =
                  sumFinNat n (fun i => f i.castSucc) := by
        apply sumFinNat_congr
        intro i
        have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := by
          intro heq
          have hv : i.val = n := congrArg Fin.val heq
          have := i.isLt; omega
        simp [hne]
      rw [hsub, if_pos rfl, Nat.add_zero]

private theorem sumFinNat_swap : ∀ (m n : Nat) (F : Fin m → Fin n → Nat),
    sumFinNat m (fun i => sumFinNat n (fun j => F i j)) =
    sumFinNat n (fun j => sumFinNat m (fun i => F i j))
  | 0, n, _ => by
    simp only [sumFinNat]
    symm
    exact sumFinNat_zero n
  | m + 1, n, F => by
    simp only [sumFinNat]
    rw [sumFinNat_swap m n (fun i j => F i.castSucc j),
        ← sumFinNat_add n (fun j => sumFinNat m (fun i => F i.castSucc j))
                          (fun j => F ⟨m, Nat.lt_succ_self m⟩ j)]

private theorem sumFinNat_mod2_congr : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i % 2 = g i % 2) → sumFinNat n f % 2 = sumFinNat n g % 2
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFinNat]
    have ih := sumFinNat_mod2_congr (fun i => h i.castSucc)
    have hl := h ⟨n, Nat.lt_succ_self n⟩
    omega

private theorem skewExp_add_left (n : Nat) (a b c : Fin n → Nat) :
    skewExp n (fun i => a i + b i) c = skewExp n a c + skewExp n b c := by
  unfold skewExp
  rw [← sumFinNat_add]
  apply sumFinNat_congr
  intro i
  rw [← sumFinNat_add]
  apply sumFinNat_congr
  intro j
  split
  · exact Nat.add_mul (a i) (b i) (c j)
  · rfl

private theorem skewExp_add_right (n : Nat) (a b c : Fin n → Nat) :
    skewExp n a (fun i => b i + c i) = skewExp n a b + skewExp n a c := by
  unfold skewExp
  rw [← sumFinNat_add]
  apply sumFinNat_congr
  intro i
  rw [← sumFinNat_add]
  apply sumFinNat_congr
  intro j
  split
  · exact Nat.mul_add (a i) (b j) (c j)
  · rfl

private theorem sign_mul_sign (x y : Nat) :
    (if x % 2 = 0 then (1 : Int) else -1) * (if y % 2 = 0 then 1 else -1) =
    (if (x + y) % 2 = 0 then 1 else -1) := by
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 ≠ 0 := by omega
    simp [hx, hy, hxy]
  · have hxy : (x + y) % 2 = 0 := by omega
    simp [hx, hy, hxy]

private theorem part1a_cocycle (n : Nat) (a b c : Fin n → Nat) :
    skewSign n a b * skewSign n (fun i => a i + b i) c =
    skewSign n b c * skewSign n a (fun i => b i + c i) := by
  unfold skewSign
  rw [sign_mul_sign, sign_mul_sign, skewExp_add_left, skewExp_add_right]
  have h : skewExp n a b + (skewExp n a c + skewExp n b c) =
           skewExp n b c + (skewExp n a b + skewExp n a c) := by omega
  rw [h]

private theorem skewExp_basis_right (n : Nat) (e : Fin n → Nat) (j : Fin n) :
    skewExp n e (basisExp n j) = sumFinNat n (fun i => if j.val < i.val then e i else 0) := by
  unfold skewExp basisExp
  apply sumFinNat_congr
  intro i
  have hinner :
      sumFinNat n (fun k => if k.val < i.val then e i * (if k = j then 1 else 0) else 0) =
      sumFinNat n (fun k => if k = j then (if j.val < i.val then e i else 0) else 0) := by
    apply sumFinNat_congr
    intro k
    by_cases hk : k = j
    · subst hk
      by_cases hlt : k.val < i.val <;> simp [hlt]
    · by_cases hlt : k.val < i.val <;> simp [hk, hlt]
  rw [hinner, sumFinNat_ite_eq j]

private theorem skewExp_basis_left (n : Nat) (j : Fin n) (e : Fin n → Nat) :
    skewExp n (basisExp n j) e = sumFinNat n (fun k => if k.val < j.val then e k else 0) := by
  unfold skewExp basisExp
  have houter :
      sumFinNat n (fun i => sumFinNat n (fun k => if k.val < i.val then (if i = j then 1 else 0) * e k else 0)) =
      sumFinNat n (fun i => if i = j then sumFinNat n (fun k => if k.val < i.val then e k else 0) else 0) := by
    apply sumFinNat_congr
    intro i
    by_cases hi : i = j
    · subst hi
      simp
    · simp only [if_neg hi, Nat.zero_mul]
      have hz : sumFinNat n (fun k => if k.val < i.val then 0 else 0) = sumFinNat n (fun _ => 0) := by
        apply sumFinNat_congr; intro k; split <;> rfl
      rw [hz, sumFinNat_zero]
  rw [houter, sumFinNat_ite_eq j]

private theorem skewExp_basis_sum (n : Nat) (e : Fin n → Nat) (j : Fin n) :
    skewExp n e (basisExp n j) + skewExp n (basisExp n j) e + e j = sumFinNat n e := by
  rw [skewExp_basis_right, skewExp_basis_left, ← sumFinNat_add]
  have hEq :
      sumFinNat n (fun i => (if j.val < i.val then e i else 0) + (if i.val < j.val then e i else 0)) =
      sumFinNat n (fun i => if i = j then 0 else e i) := by
    apply sumFinNat_congr
    intro i
    by_cases hij : i = j
    · subst hij; simp [Nat.lt_irrefl]
    · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hnot : ¬ (i.val < j.val) := by omega
        simp [hij, hlt, hnot]
      · have hlt2 : i.val < j.val := by omega
        simp [hij, hlt, hlt2]
  rw [hEq, sumFinNat_split_ne j e]

private theorem skewSign_eq_iff_parity (n : Nat) (a b : Fin n → Nat) :
    skewSign n a b = skewSign n b a ↔ (skewExp n a b + skewExp n b a) % 2 = 0 := by
  unfold skewSign
  by_cases ha : skewExp n a b % 2 = 0 <;> by_cases hb : skewExp n b a % 2 = 0
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega
  · simp [ha, hb]; omega

private theorem skewExp_symm_sum (n : Nat) (e b : Fin n → Nat) :
    skewExp n e b + skewExp n b e =
    sumFinNat n (fun j => b j * sumFinNat n (fun i => if i = j then 0 else e i)) := by
  unfold skewExp
  have h1 :
      sumFinNat n (fun i => sumFinNat n (fun j => if j.val < i.val then e i * b j else 0)) =
      sumFinNat n (fun j => sumFinNat n (fun i => if j.val < i.val then b j * e i else 0)) := by
    rw [sumFinNat_swap n n (fun i j => if j.val < i.val then e i * b j else 0)]
    apply sumFinNat_congr; intro j
    apply sumFinNat_congr; intro i
    split
    · exact Nat.mul_comm (e i) (b j)
    · rfl
  rw [h1, ← sumFinNat_add]
  apply sumFinNat_congr
  intro j
  rw [← sumFinNat_add, ← sumFinNat_mul_left]
  apply sumFinNat_congr
  intro i
  by_cases hij : i = j
  · subst hij; simp [Nat.lt_irrefl]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hlt : j.val < i.val
    · have hnot : ¬ (i.val < j.val) := by omega
      simp [hij, hlt, hnot]
    · have hlt2 : i.val < j.val := by omega
      simp [hij, hlt, hlt2]

private theorem central_implies_same_parity (n : Nat) (e : Fin n → Nat)
    (h : IsCentralMonomial n e) (j : Fin n) :
    e j % 2 = sumFinNat n e % 2 := by
  have hb := (skewSign_eq_iff_parity n e (basisExp n j)).mp (h (basisExp n j))
  have hsum := skewExp_basis_sum n e j
  omega

private theorem all_even_implies_central (n : Nat) (e : Fin n → Nat)
    (he : ∀ i : Fin n, e i % 2 = 0) : IsCentralMonomial n e := by
  intro b
  rw [skewSign_eq_iff_parity, skewExp_symm_sum]
  have hmod :
      sumFinNat n (fun j => b j * sumFinNat n (fun i => if i = j then 0 else e i)) % 2 =
      sumFinNat n (fun _ => 0) % 2 := by
    apply sumFinNat_mod2_congr
    intro j
    have hinner :
        sumFinNat n (fun i => if i = j then 0 else e i) % 2 = sumFinNat n (fun _ => 0) % 2 := by
      apply sumFinNat_mod2_congr
      intro i
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, he i]
    rw [sumFinNat_zero] at hinner
    have : (b j * sumFinNat n (fun i => if i = j then 0 else e i)) % 2 =
           (b j % 2 * (sumFinNat n (fun i => if i = j then 0 else e i) % 2)) % 2 := Nat.mul_mod _ _ _
    rw [this, hinner]
    simp
  rw [hmod, sumFinNat_zero]

private theorem all_odd_odd_n_implies_central (n : Nat) (e : Fin n → Nat)
    (hn : n % 2 = 1) (ho : ∀ i : Fin n, e i % 2 = 1) : IsCentralMonomial n e := by
  intro b
  rw [skewSign_eq_iff_parity, skewExp_symm_sum]
  have hmod :
      sumFinNat n (fun j => b j * sumFinNat n (fun i => if i = j then 0 else e i)) % 2 =
      sumFinNat n (fun _ => 0) % 2 := by
    apply sumFinNat_mod2_congr
    intro j
    have htot : sumFinNat n e % 2 = 1 := by
      have hm : sumFinNat n e % 2 = sumFinNat n (fun _ => 1) % 2 :=
        sumFinNat_mod2_congr (fun i => ho i)
      rw [hm, sumFinNat_const, Nat.mul_one, hn]
    have hsplit := sumFinNat_split_ne j e
    have hoj := ho j
    have hinner : sumFinNat n (fun i => if i = j then 0 else e i) % 2 = 0 := by omega
    have : (b j * sumFinNat n (fun i => if i = j then 0 else e i)) % 2 =
           (b j % 2 * (sumFinNat n (fun i => if i = j then 0 else e i) % 2)) % 2 := Nat.mul_mod _ _ _
    rw [this, hinner]
    simp
  rw [hmod, sumFinNat_zero]

private theorem part1b_even (n : Nat) (e : Fin n → Nat) (hn : n % 2 = 0) :
    IsCentralMonomial n e ↔ ∀ i : Fin n, e i % 2 = 0 := by
  constructor
  · intro hc
    by_cases hsum : sumFinNat n e % 2 = 0
    · intro i
      rw [central_implies_same_parity n e hc i, hsum]
    · have hall1 : ∀ i : Fin n, e i % 2 = 1 := by
        intro i
        have hp := central_implies_same_parity n e hc i
        omega
      have hm : sumFinNat n e % 2 = sumFinNat n (fun _ => 1) % 2 :=
        sumFinNat_mod2_congr hall1
      rw [sumFinNat_const, Nat.mul_one, hn] at hm
      exact absurd hm hsum
  · exact all_even_implies_central n e

private theorem part1c_odd (n : Nat) (e : Fin n → Nat) (hn : n % 2 = 1) :
    IsCentralMonomial n e ↔
      (∀ i : Fin n, e i % 2 = 0) ∨ (∀ i : Fin n, e i % 2 = 1) := by
  constructor
  · intro hc
    by_cases hsum : sumFinNat n e % 2 = 0
    · left
      intro i
      rw [central_implies_same_parity n e hc i, hsum]
    · right
      intro i
      have hp := central_implies_same_parity n e hc i
      omega
  · intro h
    cases h with
    | inl he => exact all_even_implies_central n e he
    | inr ho => exact all_odd_odd_n_implies_central n e hn ho

-- ============================================================================
-- Helper Lemmas for Part 2
-- ============================================================================

private theorem part2a_hom (s a2 : Int) (p q : FiberQ2) :
    fiberToMat2 s a2 (fiberMul (s * s) a2 p q) =
    mat2Mul (fiberToMat2 s a2 p) (fiberToMat2 s a2 q) := by
  cases p with
  | mk p0 p1 p2 p3 =>
    cases q with
    | mk q0 q1 q2 q3 =>
      simp only [fiberToMat2, fiberMul, mat2Mul, Mat2.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h1 : (p0 + s * p1) * (q0 + s * q1) =
            p0 * q0 + s * (p0 * q1) + s * (p1 * q0) + s * s * p1 * q1 := by
          simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
          have c1 : p0 * (s * q1) = s * (p0 * q1) := by
            rw [← Int.mul_assoc, Int.mul_comm p0 s, Int.mul_assoc]
          have c2 : s * (p1 * (s * q1)) = s * (s * (p1 * q1)) := by
            rw [← Int.mul_assoc p1 s q1, Int.mul_comm p1 s, Int.mul_assoc]
          rw [c1, c2]; omega
        have h2 : (a2 * p2 + s * a2 * p3) * (q2 - s * q3) =
            a2 * p2 * q2 - s * (a2 * p2 * q3) + s * (a2 * p3 * q2) - s * s * a2 * p3 * q3 := by
          simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc]
          have c1 : a2 * (p2 * (s * q3)) = s * (a2 * (p2 * q3)) := by
            rw [← Int.mul_assoc p2 s q3, Int.mul_comm p2 s, Int.mul_assoc,
                ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
          have c2 : s * (a2 * (p3 * (s * q3))) = s * (s * (a2 * (p3 * q3))) := by
            rw [← Int.mul_assoc p3 s q3, Int.mul_comm p3 s, Int.mul_assoc,
                ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
          rw [c1, c2]; omega
        rw [h1, h2]
        simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
        omega
      · have h1 : (p0 + s * p1) * (a2 * q2 + s * a2 * q3) =
            a2 * (p0 * q2) + s * a2 * (p0 * q3) + s * a2 * (p1 * q2) + s * s * a2 * (p1 * q3) := by
          simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
          have c1 : p0 * (a2 * q2) = a2 * (p0 * q2) := by
            rw [← Int.mul_assoc, Int.mul_comm p0 a2, Int.mul_assoc]
          have c2 : p0 * (s * (a2 * q3)) = s * (a2 * (p0 * q3)) := by
            rw [← Int.mul_assoc, Int.mul_comm p0 s, Int.mul_assoc,
                ← Int.mul_assoc p0 a2 q3, Int.mul_comm p0 a2, Int.mul_assoc]
          have c3 : s * (p1 * (a2 * q2)) = s * (a2 * (p1 * q2)) := by
            rw [← Int.mul_assoc p1 a2 q2, Int.mul_comm p1 a2, Int.mul_assoc]
          have c4 : s * (p1 * (s * (a2 * q3))) = s * (s * (a2 * (p1 * q3))) := by
            rw [← Int.mul_assoc p1 s, Int.mul_comm p1 s, Int.mul_assoc,
                ← Int.mul_assoc p1 a2 q3, Int.mul_comm p1 a2, Int.mul_assoc]
          rw [c1, c2, c3, c4]; omega
        have h2 : (a2 * p2 + s * a2 * p3) * (q0 - s * q1) =
            a2 * (p2 * q0) - s * a2 * (p2 * q1) + s * a2 * (p3 * q0) - s * s * a2 * (p3 * q1) := by
          simp only [Int.add_mul, Int.mul_sub, Int.mul_assoc]
          have c1 : a2 * (p2 * (s * q1)) = s * (a2 * (p2 * q1)) := by
            rw [← Int.mul_assoc p2 s q1, Int.mul_comm p2 s, Int.mul_assoc,
                ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
          have c2 : s * (a2 * (p3 * (s * q1))) = s * (s * (a2 * (p3 * q1))) := by
            rw [← Int.mul_assoc p3 s q1, Int.mul_comm p3 s, Int.mul_assoc,
                ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
          rw [c1, c2]; omega
        rw [h1, h2]
        simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
        have d1 : a2 * (s * (s * (p1 * q3))) = s * (s * (a2 * (p1 * q3))) := by
          rw [← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc,
              ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
        have d2 : a2 * (s * (s * (p3 * q1))) = s * (s * (a2 * (p3 * q1))) := by
          rw [← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc,
              ← Int.mul_assoc a2 s, Int.mul_comm a2 s, Int.mul_assoc]
        rw [d1, d2]; omega
      · have h1 : (p2 - s * p3) * (q0 + s * q1) =
            p2 * q0 + s * (p2 * q1) - s * (p3 * q0) - s * s * (p3 * q1) := by
          simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
          have c1 : p2 * (s * q1) = s * (p2 * q1) := by
            rw [← Int.mul_assoc, Int.mul_comm p2 s, Int.mul_assoc]
          have c2 : s * (p3 * (s * q1)) = s * (s * (p3 * q1)) := by
            rw [← Int.mul_assoc p3 s q1, Int.mul_comm p3 s, Int.mul_assoc]
          rw [c1, c2]; omega
        have h2 : (p0 - s * p1) * (q2 - s * q3) =
            p0 * q2 - s * (p0 * q3) - s * (p1 * q2) + s * s * (p1 * q3) := by
          simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
          have c1 : p0 * (s * q3) = s * (p0 * q3) := by
            rw [← Int.mul_assoc, Int.mul_comm p0 s, Int.mul_assoc]
          have c2 : s * (p1 * (s * q3)) = s * (s * (p1 * q3)) := by
            rw [← Int.mul_assoc p1 s q3, Int.mul_comm p1 s, Int.mul_assoc]
          rw [c1, c2]; omega
        rw [h1, h2]
        simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
        omega
      · have h1 : (p2 - s * p3) * (a2 * q2 + s * a2 * q3) =
            a2 * (p2 * q2) + s * (a2 * (p2 * q3)) - s * (a2 * (p3 * q2)) - s * s * (a2 * (p3 * q3)) := by
          simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]
          have c1 : p2 * (a2 * q2) = a2 * (p2 * q2) := by
            rw [← Int.mul_assoc, Int.mul_comm p2 a2, Int.mul_assoc]
          have c2 : p2 * (s * (a2 * q3)) = s * (a2 * (p2 * q3)) := by
            rw [← Int.mul_assoc, Int.mul_comm p2 s, Int.mul_assoc,
                ← Int.mul_assoc p2 a2 q3, Int.mul_comm p2 a2, Int.mul_assoc]
          have c3 : s * (p3 * (a2 * q2)) = s * (a2 * (p3 * q2)) := by
            rw [← Int.mul_assoc p3 a2 q2, Int.mul_comm p3 a2, Int.mul_assoc]
          have c4 : s * (p3 * (s * (a2 * q3))) = s * (s * (a2 * (p3 * q3))) := by
            rw [← Int.mul_assoc p3 s, Int.mul_comm p3 s, Int.mul_assoc,
                ← Int.mul_assoc p3 a2 q3, Int.mul_comm p3 a2, Int.mul_assoc]
          rw [c1, c2, c3, c4]; omega
        have h2 : (p0 - s * p1) * (q0 - s * q1) =
            p0 * q0 - s * (p0 * q1) - s * (p1 * q0) + s * s * (p1 * q1) := by
          simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
          have c1 : p0 * (s * q1) = s * (p0 * q1) := by
            rw [← Int.mul_assoc, Int.mul_comm p0 s, Int.mul_assoc]
          have c2 : s * (p1 * (s * q1)) = s * (s * (p1 * q1)) := by
            rw [← Int.mul_assoc p1 s q1, Int.mul_comm p1 s, Int.mul_assoc]
          rw [c1, c2]; omega
        rw [h1, h2]
        simp only [Int.mul_add, Int.mul_sub, Int.mul_assoc]
        omega

private theorem part2a_inj (s a2 : Int) (hs : s ≠ 0) (ha2 : a2 ≠ 0)
    (p q : FiberQ2) (h : fiberToMat2 s a2 p = fiberToMat2 s a2 q) : p = q := by
  cases p with
  | mk p0 p1 p2 p3 =>
    cases q with
    | mk q0 q1 q2 q3 =>
      simp only [fiberToMat2, Mat2.mk.injEq] at h
      rcases h with ⟨h1, h2, h3, h4⟩
      have hc0 : p0 = q0 := by omega
      have hs1 : s * (p1 - q1) = 0 := by rw [Int.mul_sub]; omega
      have hc1 : p1 = q1 := by
        rcases Int.mul_eq_zero.mp hs1 with h0 | h0
        · exact absurd h0 hs
        · omega
      have h3m : a2 * (p2 - s * p3) = a2 * (q2 - s * q3) := congrArg (a2 * ·) h3
      have h2' : a2 * p2 + a2 * (s * p3) = a2 * q2 + a2 * (s * q3) := by
        have c1 : s * a2 * p3 = a2 * (s * p3) := by
          rw [Int.mul_comm s a2, Int.mul_assoc]
        have c2 : s * a2 * q3 = a2 * (s * q3) := by
          rw [Int.mul_comm s a2, Int.mul_assoc]
        rw [← c1, ← c2]; exact h2
      have ha2_2 : a2 * (2 * (p2 - q2)) = 0 := by
        rw [Int.mul_sub, Int.mul_sub] at h3m
        have hsum : a2 * p2 + a2 * p2 = a2 * q2 + a2 * q2 := by omega
        have hrw : a2 * (2 * (p2 - q2)) = (a2 * p2 + a2 * p2) - (a2 * q2 + a2 * q2) := by
          simp only [Int.two_mul, Int.mul_sub, Int.mul_add]
        omega
      have hc2 : p2 = q2 := by
        rcases Int.mul_eq_zero.mp ha2_2 with h0 | h0
        · exact absurd h0 ha2
        · omega
      have hs3 : s * (p3 - q3) = 0 := by rw [Int.mul_sub]; omega
      have hc3 : p3 = q3 := by
        rcases Int.mul_eq_zero.mp hs3 with h0 | h0
        · exact absurd h0 hs
        · omega
      subst hc0; subst hc1; subst hc2; subst hc3
      rfl

private theorem part2b_nilp (a2 : Int) :
    (∃ p : FiberQ2, InNilpIdeal p ∧ p ≠ ⟨0, 0, 0, 0⟩) ∧
    (∀ p q : FiberQ2, InNilpIdeal p → InNilpIdeal (fiberMul 0 a2 p q)) ∧
    (∀ p q : FiberQ2, InNilpIdeal q → InNilpIdeal (fiberMul 0 a2 p q)) ∧
    (∀ p q : FiberQ2, InNilpIdeal p → InNilpIdeal q → fiberMul 0 a2 p q = ⟨0, 0, 0, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, 1, 0, 0⟩, ⟨rfl, rfl⟩, ?_⟩
    intro h; cases h
  · intro p q ⟨hp0, hp2⟩
    simp [InNilpIdeal, fiberMul, hp0, hp2]
  · intro p q ⟨hq0, hq2⟩
    simp [InNilpIdeal, fiberMul, hq0, hq2]
  · intro p q ⟨hp0, hp2⟩ ⟨hq0, hq2⟩
    simp [fiberMul, hp0, hp2, hq0, hq2]

private theorem part2b_axisChar_hom (sign t : Int) (hsq : sign * sign = 1) (p q : FiberQ2) :
    axisChar sign t (fiberMul 0 (t * t) p q) = axisChar sign t p * axisChar sign t q := by
  unfold axisChar fiberMul
  simp only [Int.zero_mul, Int.add_zero, Int.sub_zero, Int.add_mul, Int.mul_add, Int.mul_assoc]
  have c1 : p.c0 * (sign * (t * q.c2)) = sign * (t * (p.c0 * q.c2)) := by
    rw [← Int.mul_assoc, Int.mul_comm p.c0 sign, Int.mul_assoc,
        ← Int.mul_assoc p.c0 t q.c2, Int.mul_comm p.c0 t, Int.mul_assoc]
  have c3 : sign * (t * (p.c2 * (sign * (t * q.c2)))) = t * (t * (p.c2 * q.c2)) := by
    have h1 : p.c2 * (sign * (t * q.c2)) = sign * (t * (p.c2 * q.c2)) := by
      rw [← Int.mul_assoc, Int.mul_comm p.c2 sign, Int.mul_assoc,
          ← Int.mul_assoc p.c2 t q.c2, Int.mul_comm p.c2 t, Int.mul_assoc]
    rw [h1, ← Int.mul_assoc t sign, Int.mul_comm t sign, Int.mul_assoc,
        ← Int.mul_assoc sign sign, hsq, Int.one_mul]
  rw [c1, c3]; omega

-- ============================================================================
-- Helper Lemmas for Part 3
-- ============================================================================

private theorem sumFinInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → sumFinInt n f = sumFinInt n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [sumFinInt]
    rw [sumFinInt_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem sumFinInt_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFinInt]
    rw [sumFinInt_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

private theorem sumFinInt_zero : ∀ (n : Nat),
    sumFinInt n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [sumFinInt]
    rw [sumFinInt_zero n]; rfl

private theorem sumFinInt_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f
  | 0, _, _ => by simp [sumFinInt]
  | n + 1, c, f => by
    simp only [sumFinInt]
    rw [sumFinInt_mul_left n c (fun i => f i.castSucc), Int.mul_add]

private theorem sumFinInt_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c
  | 0, _, _ => by simp [sumFinInt]
  | n + 1, f, c => by
    simp only [sumFinInt]
    rw [sumFinInt_mul_right n (fun i => f i.castSucc) c, Int.add_mul]

private theorem sumFinInt_ofNat : ∀ (n : Nat) (f : Fin n → Nat),
    sumFinInt n (fun i => Int.ofNat (f i)) = Int.ofNat (sumFinNat n f)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [sumFinInt, sumFinNat]
    rw [sumFinInt_ofNat n (fun i => f i.castSucc)]
    rfl

private theorem prodFinInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → prodFinInt n f = prodFinInt n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    simp only [prodFinInt]
    rw [prodFinInt_congr (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

private theorem prodFinInt_replace_mul : ∀ {n : Nat} (j : Fin n) (x : Int) (f g : Fin n → Int),
    (∀ i, i ≠ j → f i = g i) → f j = g j * x → prodFinInt n f = prodFinInt n g * x
  | 0, j, _, _, _, _, _ => Fin.elim0 j
  | n + 1, j, x, f, g, hne, hj => by
    simp only [prodFinInt]
    by_cases hlt : j.val < n
    · have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ j := by
        intro heq; rw [← heq] at hlt; exact Nat.lt_irrefl n hlt
      let j' : Fin n := ⟨j.val, hlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      have ih := prodFinInt_replace_mul j' x (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i hi => hne i.castSucc (fun heq => hi (Fin.ext (congrArg Fin.val heq : i.val = j.val))))
        (by rw [hcast]; exact hj)
      rw [ih, hne ⟨n, Nat.lt_succ_self n⟩ hlast, Int.mul_assoc, Int.mul_comm x (g ⟨n, Nat.lt_succ_self n⟩),
          ← Int.mul_assoc]
    · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ := by
        apply Fin.ext; dsimp; have := j.isLt; omega
      subst hjeq
      have hpre : prodFinInt n (fun i => f i.castSucc) = prodFinInt n (fun i => g i.castSucc) := by
        apply prodFinInt_congr
        intro i
        apply hne
        intro heq
        have hv : i.val = n := congrArg Fin.val heq
        have := i.isLt; omega
      rw [hpre, hj, Int.mul_assoc]

private theorem euler_monom_term (n : Nat) (e : Fin n → Nat) (j : Fin n) (a : Fin n → Int) :
    a j * evalDerivMonom n e j a = Int.ofNat (e j) * evalMonom n e a := by
  unfold evalDerivMonom
  by_cases hz : e j = 0
  · simp [hz]
  · simp only [if_neg hz]
    have hprod :
        evalMonom n e a =
        evalMonom n (fun i => if i = j then e i - 1 else e i) a * a j := by
      unfold evalMonom
      apply prodFinInt_replace_mul j (a j)
      · intro i hi; simp [hi]
      · simp only [↓reduceIte]
        have hk : ∃ m, e j = m + 1 := ⟨e j - 1, by omega⟩
        rcases hk with ⟨m, hm⟩
        rw [hm]
        simp [intPow]
    rw [hprod, ← Int.mul_assoc, Int.mul_comm (a j) (Int.ofNat (e j)), Int.mul_assoc,
        Int.mul_comm (a j)]

private theorem euler_monom (n : Nat) (e : Fin n → Nat) (a : Fin n → Int) :
    sumFinInt n (fun j => a j * evalDerivMonom n e j a) =
    Int.ofNat (sumFinNat n e) * evalMonom n e a := by
  have h1 : sumFinInt n (fun j => a j * evalDerivMonom n e j a) =
            sumFinInt n (fun j => Int.ofNat (e j) * evalMonom n e a) :=
    sumFinInt_congr (fun j => euler_monom_term n e j a)
  rw [h1, sumFinInt_mul_right, sumFinInt_ofNat]

private theorem part3a_euler (n d : Nat) (P : HomPoly n) (a : Fin n → Int)
    (hP : IsHomogeneous n d P) :
    sumFinInt n (fun i => a i * evalDerivPoly n P i a) = Int.ofNat d * evalPoly n P a := by
  induction P with
  | nil =>
    simp only [evalDerivPoly, evalPoly, Int.mul_zero, sumFinInt_zero]
  | cons hd rest ih =>
    rcases hd with ⟨c, e⟩
    have he : sumFinNat n e = d := hP (c, e) (List.Mem.head rest)
    have hrest : IsHomogeneous n d rest := fun t ht => hP t (List.Mem.tail (c, e) ht)
    simp only [evalDerivPoly, evalPoly]
    have hsplit :
        sumFinInt n (fun i => a i * (c * evalDerivMonom n e i a + evalDerivPoly n rest i a)) =
        sumFinInt n (fun i => c * (a i * evalDerivMonom n e i a)) +
        sumFinInt n (fun i => a i * evalDerivPoly n rest i a) := by
      rw [← sumFinInt_add]
      apply sumFinInt_congr
      intro i
      rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (a i) c, Int.mul_assoc]
    rw [hsplit, sumFinInt_mul_left, euler_monom, he, ih hrest, Int.mul_add,
        ← Int.mul_assoc c (Int.ofNat d), Int.mul_comm c (Int.ofNat d), Int.mul_assoc]

private theorem part3b_transversality (n d : Nat) (P : HomPoly n) (a : Fin n → Int)
    (hd : d ≥ 1) (hP : IsHomogeneous n d P) :
    (∀ i : Fin n, a i * evalDerivPoly n P i a = 0) ↔
    (evalPoly n P a = 0 ∧ ∀ i : Fin n, a i ≠ 0 → evalDerivPoly n P i a = 0) := by
  constructor
  · intro h
    constructor
    · have heuler := part3a_euler n d P a hP
      have hzero : sumFinInt n (fun i => a i * evalDerivPoly n P i a) = 0 := by
        rw [sumFinInt_congr h, sumFinInt_zero]
      rw [hzero] at heuler
      have hd0 : Int.ofNat d ≠ 0 := by intro h0; cases h0; omega
      rcases Int.mul_eq_zero.mp heuler.symm with h1 | h2
      · exact absurd h1 hd0
      · exact h2
    · intro i hai
      rcases Int.mul_eq_zero.mp (h i) with h1 | h2
      · exact absurd h1 hai
      · exact h2
  · intro ⟨_, h⟩ i
    by_cases hai : a i = 0
    · rw [hai, Int.zero_mul]
    · rw [h i hai, Int.mul_zero]

private theorem part3c_polySum2 :
    IsHomogeneous 2 1 polySum2 ∧
    (∀ a : Fin 2 → Int,
      (∀ i : Fin 2, a i * evalDerivPoly 2 polySum2 i a = 0) → ∀ i : Fin 2, a i = 0) := by
  constructor
  · intro t ht
    simp only [polySum2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> rfl
  · intro a h i
    have hi := h i
    have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
      rcases i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h0 | h1
    · rw [h0] at hi ⊢
      have hd0 : evalDerivPoly 2 polySum2 ⟨0, by omega⟩ a = 1 := by
        simp [polySum2, evalDerivPoly, evalDerivMonom, evalMonom, prodFinInt, basisExp, intPow]
      rw [hd0, Int.mul_one] at hi
      exact hi
    · rw [h1] at hi ⊢
      have hd1 : evalDerivPoly 2 polySum2 ⟨1, by omega⟩ a = 1 := by
        simp [polySum2, evalDerivPoly, evalDerivMonom, evalMonom, prodFinInt, basisExp, intPow]
      rw [hd1, Int.mul_one] at hi
      exact hi

private theorem part3c_polyAxis2 :
    IsHomogeneous 2 1 polyAxis2 ∧
    ∃ a : Fin 2 → Int,
      (∀ i : Fin 2, a i * evalDerivPoly 2 polyAxis2 i a = 0) ∧ a ⟨1, by omega⟩ ≠ 0 := by
  constructor
  · intro t ht
    simp only [polyAxis2, List.mem_cons, List.not_mem_nil, or_false] at ht
    rw [ht]; rfl
  · refine ⟨fun i => if i.val = 0 then 0 else 1, ?_, ?_⟩
    · intro i
      have hcases : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
        rcases i with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hcases with rfl | rfl
      · simp
      · have hd1 : evalDerivPoly 2 polyAxis2 ⟨1, by omega⟩ (fun i => if i.val = 0 then 0 else 1) = 0 := by
          simp [polyAxis2, evalDerivPoly, evalDerivMonom, basisExp]
        rw [hd1, Int.mul_zero]
    · decide

end OMA.P_mo_45903

theorem OMA.solution : type_of% @OMA.S_mo_45903.main := by
  refine ⟨⟨OMA.P_mo_45903.part1a_cocycle, OMA.P_mo_45903.part1b_even, OMA.P_mo_45903.part1c_odd, ?_⟩,
          ⟨OMA.P_mo_45903.part2a_hom, OMA.P_mo_45903.part2a_inj, OMA.P_mo_45903.part2b_nilp, ?_⟩,
          ⟨OMA.P_mo_45903.part3a_euler, OMA.P_mo_45903.part3b_transversality,
           OMA.P_mo_45903.part3c_polySum2, OMA.P_mo_45903.part3c_polyAxis2⟩⟩
  · intro n hn
    exact (OMA.P_mo_45903.part1c_odd n (OMA.S_mo_45903.allOnesExp n) hn).mpr (Or.inr (fun _ => rfl))
  · intro t ht
    refine ⟨OMA.P_mo_45903.part2b_axisChar_hom 1 t rfl,
            OMA.P_mo_45903.part2b_axisChar_hom (-1) t rfl, ?_⟩
    simp only [OMA.S_mo_45903.axisChar]
    omega
