import OMAStatements.S_mo_482516

namespace OMA.P_mo_482516

open OMA.S_mo_482516

private theorem sumRange_zero_of (h : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → h i = 0) → sumRange m h = 0
  | 0, _ => rfl
  | k + 1, hz => by
      simp only [sumRange]
      have ih := sumRange_zero_of h k (fun i hi => hz i (Nat.lt_succ_of_lt hi))
      have hk := hz k (Nat.lt_succ_self k)
      omega

private theorem sumRange_single (h : Nat → Int) (j : Nat) :
    ∀ m : Nat, j < m → (∀ i, i < m → i ≠ j → h i = 0) → sumRange m h = h j
  | 0, hj, _ => by omega
  | k + 1, hj, hz => by
      simp only [sumRange]
      by_cases hjk : j = k
      · subst hjk
        have h0 := sumRange_zero_of h j (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))
        omega
      · have ih := sumRange_single h j k (by omega)
          (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)
        have hk := hz k (Nat.lt_succ_self k) (by omega)
        omega

private theorem sumRange_sub (h1 h2 : Nat → Int) :
    ∀ m : Nat, sumRange m h1 - sumRange m h2 = sumRange m (fun i => h1 i - h2 i)
  | 0 => by simp only [sumRange]; omega
  | k + 1 => by
      simp only [sumRange]
      have ih := sumRange_sub h1 h2 k
      omega

private theorem sumRange_scale (c : Int) (h : Nat → Int) :
    ∀ m : Nat, sumRange m (fun i => c * h i) = c * sumRange m h
  | 0 => by simp only [sumRange, Int.mul_zero]
  | k + 1 => by
      simp only [sumRange]
      rw [sumRange_scale c h k, Int.mul_add]

private theorem polyMul_const_left (c : Int) (q : Poly) (k : Nat) :
    polyMul (polyConst c) q k = c * q k := by
  unfold polyMul polyConst
  have h := sumRange_single (fun i => (if i = 0 then c else 0) * q (k - i)) 0 (k + 1) (by omega)
    (fun i _ hne => by simp only [hne, ite_false, Int.zero_mul])
  rw [h]
  simp only [ite_true, Nat.sub_zero]

private theorem polyMul_monomial_left (d : Nat) (q : Poly) (k : Nat) :
    polyMul (polyMonomial d) q k = if d ≤ k then q (k - d) else 0 := by
  unfold polyMul polyMonomial
  by_cases hdk : d ≤ k
  · have h := sumRange_single (fun i => (if i = d then (1 : Int) else 0) * q (k - i)) d (k + 1)
      (by omega) (fun i _ hne => by simp only [hne, ite_false, Int.zero_mul])
    rw [h]
    simp only [hdk, ite_true, Int.one_mul]
  · have h0 := sumRange_zero_of (fun i => (if i = d then (1 : Int) else 0) * q (k - i)) (k + 1)
      (fun i hi => by
        have hne : i ≠ d := by omega
        simp only [hne, ite_false, Int.zero_mul])
    rw [h0]
    simp only [hdk, ite_false]

private theorem polyMul_sub_left (p1 p2 q : Poly) (k : Nat) :
    polyMul (polySub p1 p2) q k = polyMul p1 q k - polyMul p2 q k := by
  unfold polyMul polySub
  rw [sumRange_sub]
  have hpt : ∀ i, (p1 i - p2 i) * q (k - i) = p1 i * q (k - i) - p2 i * q (k - i) :=
    fun i => Int.sub_mul (p1 i) (p2 i) (q (k - i))
  have hcongr : ∀ m : Nat, sumRange m (fun i => (p1 i - p2 i) * q (k - i)) =
      sumRange m (fun i => p1 i * q (k - i) - p2 i * q (k - i)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m _ => simp only [sumRange, hpt]
  exact hcongr (k + 1)

private theorem polyMul_scale_left (c : Int) (p q : Poly) (k : Nat) :
    polyMul (polyScale c p) q k = c * polyMul p q k := by
  unfold polyMul polyScale
  rw [← sumRange_scale]
  have hcongr : ∀ m : Nat, sumRange m (fun i => c * p i * q (k - i)) =
      sumRange m (fun i => c * (p i * q (k - i))) := by
    intro m
    induction m with
    | zero => rfl
    | succ m _ => simp only [sumRange, Int.mul_assoc]
  exact hcongr (k + 1)

private theorem polyMul_x_left (q : Poly) (k : Nat) :
    polyMul (polyMonomial 1) q k = polyMulX q k := by
  rw [polyMul_monomial_left]
  unfold polyMulX
  split <;> split <;> omega

private theorem polyMul_x2_left (q : Poly) (k : Nat) :
    polyMul (polyMonomial 2) q k = polyMulX (polyMulX q) k := by
  rw [polyMul_monomial_left]
  unfold polyMulX
  by_cases h0 : k = 0
  · subst h0; rfl
  · by_cases h1 : k = 1
    · subst h1; rfl
    · have h2 : 2 ≤ k := by omega
      have hkm : k - 1 ≠ 0 := by omega
      have hsub : k - 1 - 1 = k - 2 := by omega
      simp only [h2, h0, hkm, hsub, ite_true, ite_false]

private theorem polyDeriv_sub (p q : Poly) (k : Nat) :
    polyDeriv (polySub p q) k = polyDeriv p k - polyDeriv q k := by
  unfold polyDeriv polySub
  rw [Int.mul_sub]

private theorem polyDeriv_scale (c : Int) (p : Poly) (k : Nat) :
    polyDeriv (polyScale c p) k = c * polyDeriv p k := by
  unfold polyDeriv polyScale
  rw [← Int.mul_assoc, Int.mul_comm ((k + 1 : Nat) : Int) c, Int.mul_assoc]

private theorem polyDeriv_mulX (p : Poly) (k : Nat) :
    polyDeriv (polyMulX p) k = p k + polyMulX (polyDeriv p) k := by
  unfold polyDeriv polyMulX
  cases k with
  | zero =>
      change 1 * p 0 = p 0 + 0
      omega
  | succ m =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have hcast : ((m + 1 + 1 : Nat) : Int) = 1 + ((m + 1 : Nat) : Int) := by omega
      rw [hcast, Int.add_mul, Int.one_mul]

private theorem polyDeriv_mulX2 (p : Poly) (k : Nat) :
    polyDeriv (polyMulX (polyMulX p)) k =
      2 * polyMulX p k + polyMulX (polyMulX (polyDeriv p)) k := by
  rw [polyDeriv_mulX]
  cases k with
  | zero =>
      change 0 + 0 = 2 * 0 + 0
      omega
  | succ m =>
      change p m + polyDeriv (polyMulX p) m = 2 * p m + polyMulX (polyDeriv p) m
      rw [polyDeriv_mulX]
      omega

private theorem polyDeriv_monomial (n k : Nat) :
    polyDeriv (polyMonomial n) k = if n = k + 1 then (n : Int) else 0 := by
  unfold polyDeriv polyMonomial
  by_cases h : k + 1 = n
  · subst h
    simp only [ite_true, Int.mul_one]
  · have h' : n ≠ k + 1 := fun heq => h heq.symm
    rw [if_neg h, if_neg h', Int.mul_zero]

private theorem polyDeriv2_monomial (n k : Nat) :
    polyDeriv (polyDeriv (polyMonomial n)) k =
      if n = k + 2 then (n : Int) * ((n : Int) - 1) else 0 := by
  change ((k + 1 : Nat) : Int) * polyDeriv (polyMonomial n) (k + 1) = _
  rw [polyDeriv_monomial]
  by_cases h : n = k + 2
  · subst h
    simp only [ite_true]
    rw [Int.mul_comm]
    congr 1
    omega
  · rw [if_neg h, if_neg h, Int.mul_zero]

private theorem slOp_monomial (σ τ : Poly) (n k : Nat) :
    slOp σ τ (polyMonomial n) k =
      (if n ≥ 2 ∧ n - 2 ≤ k then ((n : Int) * ((n : Int) - 1)) * σ (k - (n - 2)) else 0) +
      (if n ≥ 1 ∧ n - 1 ≤ k then (n : Int) * τ (k - (n - 1)) else 0) := by
  unfold slOp polyAdd
  have h1 : polyMul σ (polyDeriv (polyDeriv (polyMonomial n))) k =
      if n ≥ 2 ∧ n - 2 ≤ k then ((n : Int) * ((n : Int) - 1)) * σ (k - (n - 2)) else 0 := by
    unfold polyMul
    by_cases hc : n ≥ 2 ∧ n - 2 ≤ k
    · have hs := sumRange_single
        (fun i => σ i * polyDeriv (polyDeriv (polyMonomial n)) (k - i))
        (k - (n - 2)) (k + 1) (by omega)
        (fun i hi hne => by
          rw [polyDeriv2_monomial]
          have hne2 : n ≠ k - i + 2 := by omega
          simp only [hne2, ite_false, Int.mul_zero])
      rw [hs, polyDeriv2_monomial]
      have heq2 : n = k - (k - (n - 2)) + 2 := by omega
      rw [if_pos heq2, if_pos hc, Int.mul_comm]
    · have h0 := sumRange_zero_of
        (fun i => σ i * polyDeriv (polyDeriv (polyMonomial n)) (k - i)) (k + 1)
        (fun i hi => by
          rw [polyDeriv2_monomial]
          have hne2 : n ≠ k - i + 2 := by omega
          simp only [hne2, ite_false, Int.mul_zero])
      rw [h0]
      simp only [hc, ite_false]
  have h2 : polyMul τ (polyDeriv (polyMonomial n)) k =
      if n ≥ 1 ∧ n - 1 ≤ k then (n : Int) * τ (k - (n - 1)) else 0 := by
    unfold polyMul
    by_cases hc : n ≥ 1 ∧ n - 1 ≤ k
    · have hs := sumRange_single
        (fun i => τ i * polyDeriv (polyMonomial n) (k - i))
        (k - (n - 1)) (k + 1) (by omega)
        (fun i hi hne => by
          rw [polyDeriv_monomial]
          have hne1 : n ≠ k - i + 1 := by omega
          simp only [hne1, ite_false, Int.mul_zero])
      rw [hs, polyDeriv_monomial]
      have heq1 : n = k - (k - (n - 1)) + 1 := by omega
      rw [if_pos heq1, if_pos hc, Int.mul_comm]
    · have h0 := sumRange_zero_of
        (fun i => τ i * polyDeriv (polyMonomial n) (k - i)) (k + 1)
        (fun i hi => by
          rw [polyDeriv_monomial]
          have hne1 : n ≠ k - i + 1 := by omega
          simp only [hne1, ite_false, Int.mul_zero])
      rw [h0]
      simp only [hc, ite_false]
  rw [h1, h2]

private theorem bochner_deg (σ τ : Poly)
    (h1 : degLe (slOp σ τ (polyMonomial 1)) 1)
    (h2 : degLe (slOp σ τ (polyMonomial 2)) 2) :
    degLe τ 1 ∧ degLe σ 2 := by
  have hτ : degLe τ 1 := by
    intro k hk
    have hv := h1 k hk
    rw [slOp_monomial, if_neg (by omega), if_pos (by omega)] at hv
    simp only [Nat.sub_self, Nat.sub_zero] at hv
    omega
  refine ⟨hτ, ?_⟩
  intro k hk
  have hv := h2 k hk
  rw [slOp_monomial, if_pos (by omega), if_pos (by omega)] at hv
  have htk : τ (k - 1) = 0 := hτ (k - 1) (by omega)
  simp only [Nat.sub_self, Nat.sub_zero] at hv
  rw [htk] at hv
  omega

private theorem bochner_eigen (σ τ : Poly) (n : Nat)
    (hσ : degLe σ 2) (hτ : degLe τ 1) :
    degLe (slOp σ τ (polyMonomial n)) n ∧
    slOp σ τ (polyMonomial n) n =
      ((n : Int) * ((n : Int) - 1)) * σ 2 + (n : Int) * τ 1 := by
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [slOp_monomial]
    have ha : (if n ≥ 2 ∧ n - 2 ≤ k then ((n : Int) * ((n : Int) - 1)) * σ (k - (n - 2)) else 0) = 0 := by
      split
      · rename_i hc
        rw [hσ (k - (n - 2)) (by omega), Int.mul_zero]
      · rfl
    have hb : (if n ≥ 1 ∧ n - 1 ≤ k then (n : Int) * τ (k - (n - 1)) else 0) = 0 := by
      split
      · rename_i hc
        rw [hτ (k - (n - 1)) (by omega), Int.mul_zero]
      · rfl
    rw [ha, hb]
    omega
  · rw [slOp_monomial]
    have ha : (if n ≥ 2 ∧ n - 2 ≤ n then ((n : Int) * ((n : Int) - 1)) * σ (n - (n - 2)) else 0) =
        ((n : Int) * ((n : Int) - 1)) * σ 2 := by
      split
      · rename_i hc
        have heq : n - (n - 2) = 2 := by omega
        rw [heq]
      · rename_i hc
        have hzero : (n : Int) * ((n : Int) - 1) = 0 := by
          cases n with
          | zero => rfl
          | succ m =>
              cases m with
              | zero => rfl
              | succ _ => omega
        rw [hzero, Int.zero_mul]
    have hb : (if n ≥ 1 ∧ n - 1 ≤ n then (n : Int) * τ (n - (n - 1)) else 0) = (n : Int) * τ 1 := by
      split
      · rename_i hc
        have heq : n - (n - 1) = 1 := by omega
        rw [heq]
      · rename_i hc
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Int.ofNat_zero, Int.zero_mul]
    rw [ha, hb]

private theorem hermite_deriv :
    ∀ (n k : Nat), polyDeriv (hermite (n + 1)) k = ((n + 1 : Nat) : Int) * hermite n k
  | 0, k => by
      simp only [hermite, polyDeriv_monomial, polyConst]
      cases k with
      | zero => rfl
      | succ m =>
          have h1 : (1 : Nat) ≠ m + 1 + 1 := by omega
          simp only [h1, Nat.succ_ne_zero, ite_false, Int.mul_zero]
  | n + 1, k => by
      have ih := hermite_deriv n
      change polyDeriv (polySub (polyMulX (hermite (n + 1)))
        (polyScale ((n + 1 : Nat) : Int) (hermite n))) k =
        ((n + 2 : Nat) : Int) * hermite (n + 1) k
      rw [polyDeriv_sub, polyDeriv_mulX, polyDeriv_scale]
      have hmulX : polyMulX (polyDeriv (hermite (n + 1))) k =
          ((n + 1 : Nat) : Int) * polyMulX (hermite n) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            exact ih m
      rw [hmulX]
      cases n with
      | zero =>
          have hd0 : polyDeriv (hermite 0) k = 0 := by
            unfold hermite polyDeriv polyConst
            simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
          rw [hd0]
          have h1 : polyMulX (hermite 0) k = hermite 1 k := by
            unfold hermite polyMulX polyConst polyMonomial
            cases k with
            | zero => rfl
            | succ m =>
                cases m with
                | zero => rfl
                | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
          rw [h1]
          change hermite 1 k + 1 * hermite 1 k - 1 * 0 = 2 * hermite 1 k
          omega
      | succ m =>
          rw [hermite_deriv m k]
          have hrec : hermite (m + 2) k =
              polyMulX (hermite (m + 1)) k - ((m + 1 : Nat) : Int) * hermite m k := rfl
          have h1 : ((m + 2 : Nat) : Int) * polyMulX (hermite (m + 1)) k -
              ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * hermite m k) =
              ((m + 2 : Nat) : Int) * hermite (m + 2) k := by
            rw [hrec, Int.mul_sub]
          have h2 : hermite (m + 2) k + ((m + 2 : Nat) : Int) * hermite (m + 2) k =
              ((m + 3 : Nat) : Int) * hermite (m + 2) k := by
            have hc : ((m + 3 : Nat) : Int) = 1 + ((m + 2 : Nat) : Int) := by omega
            rw [hc, Int.add_mul, Int.one_mul]
          change hermite (m + 2) k + ((m + 2 : Nat) : Int) * polyMulX (hermite (m + 1)) k -
            ((m + 2 : Nat) : Int) * (((m + 1 : Nat) : Int) * hermite m k) =
            ((m + 3 : Nat) : Int) * hermite (m + 2) k
          omega

private theorem hermite_thm (n k : Nat) :
    polyDeriv (hermite (n + 1)) k = polyScale ((n + 1 : Nat) : Int) (hermite n) k ∧
    slOp (polyConst 1) (polyScale (-1) (polyMonomial 1)) (hermite n) k =
      polyScale (-(n : Int)) (hermite n) k := by
  refine ⟨hermite_deriv n k, ?_⟩
  unfold slOp polyAdd
  rw [polyMul_const_left, polyMul_scale_left, polyMul_x_left, Int.one_mul]
  unfold polyScale
  cases n with
  | zero =>
      have hd0 : ∀ j, polyDeriv (hermite 0) j = 0 := by
        intro j; unfold hermite polyDeriv polyConst
        simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
      have hd00 : polyDeriv (polyDeriv (hermite 0)) k = 0 := by
        change ((k + 1 : Nat) : Int) * polyDeriv (hermite 0) (k + 1) = 0
        rw [hd0 (k + 1), Int.mul_zero]
      have hmx : polyMulX (polyDeriv (hermite 0)) k = 0 := by
        unfold polyMulX; split
        · rfl
        · exact hd0 (k - 1)
      rw [hd00, hmx]
      omega
  | succ m =>
      have hd1 : ∀ j, polyDeriv (hermite (m + 1)) j = ((m + 1 : Nat) : Int) * hermite m j :=
        hermite_deriv m
      have hmx : polyMulX (polyDeriv (hermite (m + 1))) k =
          ((m + 1 : Nat) : Int) * polyMulX (hermite m) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ j => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact hd1 j
      have hd2 : polyDeriv (polyDeriv (hermite (m + 1))) k =
          ((m + 1 : Nat) : Int) * polyDeriv (hermite m) k := by
        change ((k + 1 : Nat) : Int) * polyDeriv (hermite (m + 1)) (k + 1) =
          ((m + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) * hermite m (k + 1))
        rw [hd1 (k + 1)]
        rw [← Int.mul_assoc, Int.mul_comm ((k + 1 : Nat) : Int) ((m + 1 : Nat) : Int), Int.mul_assoc]
      rw [hd2, hmx]
      cases m with
      | zero =>
          have h0 : polyDeriv (hermite 0) k = 0 := by
            unfold hermite polyDeriv polyConst
            simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
          have h1 : polyMulX (hermite 0) k = hermite 1 k := by
            unfold hermite polyMulX polyConst polyMonomial
            cases k with
            | zero => rfl
            | succ j =>
                cases j with
                | zero => rfl
                | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
          rw [h0, h1]
          change 1 * 0 + -1 * (1 * hermite 1 k) = -1 * hermite 1 k
          omega
      | succ r =>
          rw [hermite_deriv r k]
          have hrec : hermite (r + 2) k =
              polyMulX (hermite (r + 1)) k - ((r + 1 : Nat) : Int) * hermite r k := rfl
          have hmul : ((r + 2 : Nat) : Int) * (((r + 1 : Nat) : Int) * hermite r k) -
              ((r + 2 : Nat) : Int) * polyMulX (hermite (r + 1)) k =
              -(((r + 2 : Nat) : Int) * hermite (r + 2) k) := by
            rw [hrec, Int.mul_sub]
            omega
          change ((r + 2 : Nat) : Int) * (((r + 1 : Nat) : Int) * hermite r k) +
            -1 * (((r + 2 : Nat) : Int) * polyMulX (hermite (r + 1)) k) =
            -(((r + 2 : Nat) : Int)) * hermite (r + 2) k
          rw [← Int.neg_mul] at hmul
          omega

private theorem chebT_eq_U :
    ∀ (n k : Nat), chebT (n + 1) k = polyMulX (chebU n) k - (if n = 0 then 0 else chebU (n - 1) k)
  | 0, k => by
      simp only [ite_true]
      unfold chebT chebU polyMulX polyConst polyMonomial
      cases k with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => rfl
          | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
  | 1, k => by
      simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self]
      change 2 * polyMulX (chebT 1) k - chebT 0 k = polyMulX (chebU 1) k - chebU 0 k
      have h1 : polyMulX (chebU 1) k = 2 * polyMulX (chebT 1) k := by
        unfold chebU chebT polyMulX polyScale
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ _ => simp only [Nat.succ_ne_zero, ite_false]
      rw [h1]; rfl
  | n + 2, k => by
      have ih1 := chebT_eq_U (n + 1)
      have ih0 := chebT_eq_U n
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at ih1 ⊢
      change 2 * polyMulX (chebT (n + 2)) k - chebT (n + 1) k =
        polyMulX (chebU (n + 2)) k - chebU (n + 1) k
      have hmxT : polyMulX (chebT (n + 2)) k =
          polyMulX (polyMulX (chebU (n + 1))) k - polyMulX (chebU n) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true]; omega
        | succ m => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact ih1 m
      have hmxU : polyMulX (chebU (n + 2)) k =
          2 * polyMulX (polyMulX (chebU (n + 1))) k - polyMulX (chebU n) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true]; omega
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            rfl
      have hu1 : chebU (n + 1) k = 2 * polyMulX (chebU n) k -
          (if n = 0 then 0 else chebU (n - 1) k) := by
        cases n with
        | zero =>
            simp only [ite_true]
            unfold chebU polyMulX polyScale polyConst polyMonomial
            cases k with
            | zero => simp only [ite_true]; omega
            | succ m =>
                cases m with
                | zero => simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, ite_true]; omega
                | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
        | succ r =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            rfl
      rw [hmxT, hmxU, ih0 k, hu1]
      omega

private theorem chebT_deriv :
    ∀ (n k : Nat), polyDeriv (chebT (n + 1)) k = ((n + 1 : Nat) : Int) * chebU n k
  | 0, k => by
      simp only [chebT, chebU, polyDeriv_monomial, polyConst]
      cases k with
      | zero => rfl
      | succ m =>
          have h1 : (1 : Nat) ≠ m + 1 + 1 := by omega
          simp only [h1, Nat.succ_ne_zero, ite_false, Int.mul_zero]
  | 1, k => by
      change polyDeriv (polySub (polyScale 2 (polyMulX (chebT 1))) (chebT 0)) k =
        2 * chebU 1 k
      rw [polyDeriv_sub, polyDeriv_scale, polyDeriv_mulX]
      have hd0 : polyDeriv (chebT 0) k = 0 := by
        unfold chebT polyDeriv polyConst
        simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
      have hmx : polyMulX (polyDeriv (chebT 1)) k = chebT 1 k := by
        unfold polyMulX
        cases k with
        | zero => rfl
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            rw [chebT_deriv 0 m]
            unfold chebU chebT polyConst polyMonomial
            cases m with
            | zero => rfl
            | succ _ => simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]; split <;> omega
      rw [hd0, hmx]
      have hu1 : chebU 1 k = 2 * chebT 1 k := rfl
      rw [hu1]
      omega
  | n + 2, k => by
      have ih1 := chebT_deriv (n + 1)
      have ih0 := chebT_deriv n
      change polyDeriv (polySub (polyScale 2 (polyMulX (chebT (n + 2)))) (chebT (n + 1))) k =
        ((n + 3 : Nat) : Int) * chebU (n + 2) k
      rw [polyDeriv_sub, polyDeriv_scale, polyDeriv_mulX, ih0 k]
      have hmx : polyMulX (polyDeriv (chebT (n + 2))) k =
          ((n + 2 : Nat) : Int) * polyMulX (chebU (n + 1)) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ m => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact ih1 m
      rw [hmx]
      have htu := chebT_eq_U (n + 1) k
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at htu
      have hurec : chebU (n + 2) k = 2 * polyMulX (chebU (n + 1)) k - chebU n k := rfl
      have h2mx : 2 * (((n + 2 : Nat) : Int) * polyMulX (chebU (n + 1)) k) =
          ((n + 2 : Nat) : Int) * (2 * polyMulX (chebU (n + 1)) k) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 ((n + 2 : Nat) : Int), Int.mul_assoc]
      have hmul : ((n + 3 : Nat) : Int) * chebU (n + 2) k =
          ((n + 2 : Nat) : Int) * chebU (n + 2) k + chebU (n + 2) k := by
        have hc : ((n + 3 : Nat) : Int) = ((n + 2 : Nat) : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul]
      have hmul2 : ((n + 2 : Nat) : Int) * chebU (n + 2) k =
          ((n + 2 : Nat) : Int) * (2 * polyMulX (chebU (n + 1)) k) -
          ((n + 2 : Nat) : Int) * chebU n k := by
        rw [hurec, Int.mul_sub]
      have hmul3 : ((n + 2 : Nat) : Int) * chebU n k =
          ((n + 1 : Nat) : Int) * chebU n k + chebU n k := by
        have hc : ((n + 2 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul]
      rw [htu, Int.mul_add, h2mx, hmul, hmul2, hmul3, hurec]
      omega

private theorem chebU_one_sub_x2 :
    ∀ (n k : Nat), chebU n k - polyMulX (polyMulX (chebU n)) k =
      chebT n k - polyMulX (chebT (n + 1)) k
  | 0, k => by
      unfold chebU chebT polyMulX polyConst polyMonomial
      cases k with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => rfl
          | succ r =>
              cases r with
              | zero => rfl
              | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
  | 1, k => by
      have hu1 : chebU 1 k = 2 * chebT 1 k := rfl
      have hu1x2 : polyMulX (polyMulX (chebU 1)) k = 2 * polyMulX (polyMulX (chebT 1)) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ m =>
            cases m with
            | zero => simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, ite_true, Int.mul_zero]
            | succ _ => rfl
      have ht2 : polyMulX (chebT 2) k =
          2 * polyMulX (polyMulX (chebT 1)) k - polyMulX (chebT 0) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true]; omega
        | succ _ => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; rfl
      have h0 : polyMulX (chebT 0) k = chebT 1 k := by
        unfold chebT polyMulX polyConst polyMonomial
        cases k with
        | zero => rfl
        | succ m =>
            cases m with
            | zero => rfl
            | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
      rw [hu1, hu1x2, ht2, h0]
      omega
  | n + 2, k => by
      have ih1 := chebU_one_sub_x2 (n + 1)
      have ih0 := chebU_one_sub_x2 n k
      have hu : chebU (n + 2) k = 2 * polyMulX (chebU (n + 1)) k - chebU n k := rfl
      have hux2 : polyMulX (polyMulX (chebU (n + 2))) k =
          2 * polyMulX (polyMulX (polyMulX (chebU (n + 1)))) k -
          polyMulX (polyMulX (chebU n)) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true]; omega
        | succ m =>
            cases m with
            | zero => simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, ite_true]; omega
            | succ _ => rfl
      have hstep : polyMulX (chebU (n + 1)) k - polyMulX (polyMulX (polyMulX (chebU (n + 1)))) k =
          polyMulX (chebT (n + 1)) k - polyMulX (polyMulX (chebT (n + 2))) k := by
        unfold polyMulX
        cases k with
        | zero => rfl
        | succ m => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact ih1 m
      have ht2 : chebT (n + 2) k = 2 * polyMulX (chebT (n + 1)) k - chebT n k := rfl
      have ht3 : polyMulX (chebT (n + 3)) k =
          2 * polyMulX (polyMulX (chebT (n + 2))) k - polyMulX (chebT (n + 1)) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true]; omega
        | succ _ => rfl
      rw [hu, hux2, ht2, ht3]
      omega

private theorem chebT_sl (n k : Nat) :
    slOp (polySub (polyConst 1) (polyMonomial 2))
         (polyScale (-1) (polyMonomial 1)) (chebT n) k =
      polyScale (-((n : Int) * (n : Int))) (chebT n) k := by
  unfold slOp polyAdd
  rw [polyMul_sub_left, polyMul_const_left, polyMul_x2_left,
      polyMul_scale_left, polyMul_x_left, Int.one_mul]
  unfold polyScale
  cases n with
  | zero =>
      have hd0 : ∀ j, polyDeriv (chebT 0) j = 0 := by
        intro j; unfold chebT polyDeriv polyConst
        simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
      have hd00 : ∀ j, polyDeriv (polyDeriv (chebT 0)) j = 0 := by
        intro j
        change ((j + 1 : Nat) : Int) * polyDeriv (chebT 0) (j + 1) = 0
        rw [hd0 (j + 1), Int.mul_zero]
      have hx2 : polyMulX (polyMulX (polyDeriv (polyDeriv (chebT 0)))) k = 0 := by
        unfold polyMulX; split
        · rfl
        · split
          · rfl
          · exact hd00 _
      have hx1 : polyMulX (polyDeriv (chebT 0)) k = 0 := by
        unfold polyMulX; split
        · rfl
        · exact hd0 _
      rw [hd00 k, hx2, hx1]
      omega
  | succ m =>
      have hderiv_rel : polyDeriv (fun j => chebU m j - polyMulX (polyMulX (chebU m)) j) k =
          polyDeriv (fun j => chebT m j - polyMulX (chebT (m + 1)) j) k := by
        unfold polyDeriv
        dsimp only
        rw [chebU_one_sub_x2 m (k + 1)]
      change polyDeriv (polySub (chebU m) (polyMulX (polyMulX (chebU m)))) k =
          polyDeriv (polySub (chebT m) (polyMulX (chebT (m + 1)))) k at hderiv_rel
      rw [polyDeriv_sub, polyDeriv_mulX2, polyDeriv_sub, polyDeriv_mulX] at hderiv_rel
      have hd1 : ∀ j, polyDeriv (chebT (m + 1)) j = ((m + 1 : Nat) : Int) * chebU m j :=
        chebT_deriv m
      have hd2 : ∀ j, polyDeriv (polyDeriv (chebT (m + 1))) j =
          ((m + 1 : Nat) : Int) * polyDeriv (chebU m) j := by
        intro j
        change ((j + 1 : Nat) : Int) * polyDeriv (chebT (m + 1)) (j + 1) =
          ((m + 1 : Nat) : Int) * (((j + 1 : Nat) : Int) * chebU m (j + 1))
        rw [hd1 (j + 1)]
        rw [← Int.mul_assoc, Int.mul_comm ((j + 1 : Nat) : Int) ((m + 1 : Nat) : Int), Int.mul_assoc]
      have hmx1 : polyMulX (polyDeriv (chebT (m + 1))) k =
          ((m + 1 : Nat) : Int) * polyMulX (chebU m) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ j => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact hd1 j
      have hmx2 : polyMulX (polyMulX (polyDeriv (polyDeriv (chebT (m + 1))))) k =
          ((m + 1 : Nat) : Int) * polyMulX (polyMulX (polyDeriv (chebU m))) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]
        | succ j =>
            cases j with
            | zero => simp only [Nat.succ_ne_zero, ite_false, Nat.sub_self, ite_true, Int.mul_zero]
            | succ r => simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]; exact hd2 r
      rw [hd2 k, hmx2, hmx1]
      have hTm : polyDeriv (chebT m) k = (m : Int) * (if m = 0 then 0 else chebU (m - 1) k) := by
        cases m with
        | zero =>
            simp only [ite_true, Int.ofNat_zero, Int.zero_mul]
            unfold chebT polyDeriv polyConst
            simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
        | succ r =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            exact chebT_deriv r k
      rw [hTm, hmx1] at hderiv_rel
      have htu := chebT_eq_U m k
      have hscale :
          ((m + 1 : Nat) : Int) * (polyDeriv (chebU m) k -
            polyMulX (polyMulX (polyDeriv (chebU m))) k - polyMulX (chebU m) k) =
          ((m + 1 : Nat) : Int) * ((m : Int) * (if m = 0 then 0 else chebU (m - 1) k) -
            chebT (m + 1) k - ((m + 1 : Nat) : Int) * polyMulX (chebU m) k +
            polyMulX (chebU m) k) := by
        congr 1; omega
      have hinner :
          (m : Int) * (if m = 0 then 0 else chebU (m - 1) k) -
            chebT (m + 1) k - ((m + 1 : Nat) : Int) * polyMulX (chebU m) k +
            polyMulX (chebU m) k =
          -(((m + 1 : Nat) : Int) * chebT (m + 1) k) := by
        have hc : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hc, Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul]
        have hmt : (m : Int) * chebT (m + 1) k =
            (m : Int) * polyMulX (chebU m) k -
            (m : Int) * (if m = 0 then 0 else chebU (m - 1) k) := by
          rw [htu, Int.mul_sub]
        omega
      rw [hinner] at hscale
      rw [Int.mul_sub, Int.mul_sub, Int.mul_neg] at hscale
      have hneg : -(((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int)) * chebT (m + 1) k =
          -(((m + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * chebT (m + 1) k)) := by
        rw [Int.neg_mul, Int.mul_assoc]
      rw [hneg]
      omega

private theorem fpsMul_chebDenom (B : FPS) (n k : Nat) :
    fpsMul chebDenom B n k =
      match n with
      | 0 => B 0 k
      | 1 => B 1 k - 2 * polyMulX (B 0) k
      | m + 2 => B (m + 2) k - 2 * polyMulX (B (m + 1)) k + B m k := by
  unfold fpsMul
  cases n with
  | zero =>
      simp only [sumRange, Nat.sub_zero]
      change 0 + polyMul (polyConst 1) (B 0) k = B 0 k
      rw [polyMul_const_left]; omega
  | succ n1 =>
      cases n1 with
      | zero =>
          simp only [sumRange]
          change 0 + polyMul (polyConst 1) (B 1) k +
            polyMul (polyScale (-2) (polyMonomial 1)) (B 0) k =
            B 1 k - 2 * polyMulX (B 0) k
          rw [polyMul_const_left, polyMul_scale_left, polyMul_x_left]
          omega
      | succ m =>
          have htail : ∀ r : Nat,
              sumRange (r + 3) (fun j => polyMul (chebDenom j) (B (m + 2 - j)) k) =
              sumRange 3 (fun j => polyMul (chebDenom j) (B (m + 2 - j)) k) := by
            intro r
            induction r with
            | zero => rfl
            | succ r ih =>
                change sumRange (r + 3) (fun j => polyMul (chebDenom j) (B (m + 2 - j)) k) +
                  polyMul (chebDenom (r + 3)) (B (m + 2 - (r + 3))) k =
                  sumRange 3 (fun j => polyMul (chebDenom j) (B (m + 2 - j)) k)
                rw [ih]
                have hzero : polyMul (chebDenom (r + 3)) (B (m + 2 - (r + 3))) k = 0 := by
                  change polyMul (polyConst 0) _ k = 0
                  rw [polyMul_const_left, Int.zero_mul]
                rw [hzero]; omega
          rw [htail m]
          simp only [sumRange]
          change 0 + polyMul (polyConst 1) (B (m + 2)) k +
            polyMul (polyScale (-2) (polyMonomial 1)) (B (m + 1)) k +
            polyMul (polyConst 1) (B m) k =
            B (m + 2) k - 2 * polyMulX (B (m + 1)) k + B m k
          rw [polyMul_const_left, polyMul_scale_left, polyMul_x_left, polyMul_const_left]
          omega

private theorem cheb_thm (n k : Nat) :
    slOp (polySub (polyConst 1) (polyMonomial 2))
         (polyScale (-1) (polyMonomial 1)) (chebT n) k =
      polyScale (-((n : Int) * (n : Int))) (chebT n) k ∧
    fpsMul chebDenom chebU n k = (if n = 0 then polyConst 1 k else 0) ∧
    fpsMul chebDenom chebT n k =
      (if n = 0 then polyConst 1 k
       else if n = 1 then polyScale (-1) (polyMonomial 1) k
       else 0) := by
  refine ⟨chebT_sl n k, ?_, ?_⟩
  · rw [fpsMul_chebDenom]
    cases n with
    | zero => rfl
    | succ n1 =>
        cases n1 with
        | zero =>
            simp only [Nat.succ_ne_zero, ite_false]
            have h0 : polyMulX (chebU 0) k = polyMonomial 1 k := by
              unfold chebU polyMulX polyConst polyMonomial
              cases k with
              | zero => rfl
              | succ m =>
                  cases m with
                  | zero => rfl
                  | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
            change 2 * polyMonomial 1 k - 2 * polyMulX (chebU 0) k = 0
            rw [h0]; omega
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false]
            have hrec : chebU (m + 2) k = 2 * polyMulX (chebU (m + 1)) k - chebU m k := rfl
            omega
  · rw [fpsMul_chebDenom]
    cases n with
    | zero => rfl
    | succ n1 =>
        cases n1 with
        | zero =>
            simp only [Nat.succ_ne_zero, ite_false, ite_true]
            have h0 : polyMulX (chebT 0) k = polyMonomial 1 k := by
              unfold chebT polyMulX polyConst polyMonomial
              cases k with
              | zero => rfl
              | succ m =>
                  cases m with
                  | zero => rfl
                  | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
            change polyMonomial 1 k - 2 * polyMulX (chebT 0) k = -1 * polyMonomial 1 k
            rw [h0]; omega
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false]
            have hne1 : m + 2 ≠ 1 := by omega
            simp only [hne1, ite_false]
            have hrec : chebT (m + 2) k = 2 * polyMulX (chebT (m + 1)) k - chebT m k := rfl
            omega

private theorem laguerre_pair :
    ∀ (n k : Nat),
      (polyDeriv (laguerreInt (n + 1)) k -
        ((n + 1 : Nat) : Int) * polyDeriv (laguerreInt n) k =
        -((n + 1 : Nat) : Int) * laguerreInt n k) ∧
      (polyMulX (polyDeriv (laguerreInt (n + 1))) k =
        ((n + 1 : Nat) : Int) * laguerreInt (n + 1) k -
        (((n + 1) * (n + 1) : Nat) : Int) * laguerreInt n k)
  | 0, k => by
      have hd0 : polyDeriv (laguerreInt 0) k = 0 := by
        unfold laguerreInt polyDeriv polyConst
        simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
      have hd1 : ∀ j, polyDeriv (laguerreInt 1) j = -polyConst 1 j := by
        intro j
        change polyDeriv (polySub (polyConst 1) (polyMonomial 1)) j = -polyConst 1 j
        rw [polyDeriv_sub, polyDeriv_monomial]
        have h0 : polyDeriv (polyConst 1) j = 0 := by
          unfold polyDeriv polyConst; simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
        rw [h0]
        unfold polyConst
        cases j with
        | zero => rfl
        | succ m =>
            have h1 : (1 : Nat) ≠ m + 1 + 1 := by omega
            simp only [h1, Nat.succ_ne_zero, ite_false]; omega
      refine ⟨?_, ?_⟩
      · rw [hd1 k, hd0]
        change -polyConst 1 k - 1 * 0 = -1 * polyConst 1 k
        omega
      · have hmx : polyMulX (polyDeriv (laguerreInt 1)) k = -polyMonomial 1 k := by
          unfold polyMulX
          cases k with
          | zero => rfl
          | succ m =>
              simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
              rw [hd1 m]
              unfold polyConst polyMonomial
              cases m with
              | zero => rfl
              | succ _ => simp only [Nat.succ_ne_zero, ite_false]; split <;> omega
        rw [hmx]
        change -polyMonomial 1 k = 1 * (polyConst 1 k - polyMonomial 1 k) - 1 * polyConst 1 k
        omega
  | n + 1, k => by
      have ihA := fun j => (laguerre_pair n j).1
      have ihB := fun j => (laguerre_pair n j).2
      have hrec : ∀ j, laguerreInt (n + 2) j =
          ((2 * n + 3 : Nat) : Int) * laguerreInt (n + 1) j -
          polyMulX (laguerreInt (n + 1)) j -
          (((n + 1) * (n + 1) : Nat) : Int) * laguerreInt n j := fun _ => rfl
      have hA : polyDeriv (laguerreInt (n + 2)) k -
          ((n + 2 : Nat) : Int) * polyDeriv (laguerreInt (n + 1)) k =
          -((n + 2 : Nat) : Int) * laguerreInt (n + 1) k := by
        change polyDeriv (polySub
          (polySub (polyScale ((2 * n + 3 : Nat) : Int) (laguerreInt (n + 1)))
                   (polyMulX (laguerreInt (n + 1))))
          (polyScale (((n + 1) * (n + 1) : Nat) : Int) (laguerreInt n))) k -
          ((n + 2 : Nat) : Int) * polyDeriv (laguerreInt (n + 1)) k =
          -((n + 2 : Nat) : Int) * laguerreInt (n + 1) k
        rw [polyDeriv_sub, polyDeriv_sub, polyDeriv_scale, polyDeriv_mulX, polyDeriv_scale]
        rw [ihB k]
        have hsq : (((n + 1) * (n + 1) : Nat) : Int) =
            ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
          rw [Int.natCast_mul]
        have hmulA : ((n + 1 : Nat) : Int) * (polyDeriv (laguerreInt (n + 1)) k -
            ((n + 1 : Nat) : Int) * polyDeriv (laguerreInt n) k) =
            ((n + 1 : Nat) : Int) * (-((n + 1 : Nat) : Int) * laguerreInt n k) := by
          rw [ihA k]
        rw [Int.mul_sub, ← Int.mul_assoc, Int.neg_mul, Int.mul_neg] at hmulA
        have h23 : ((2 * n + 3 : Nat) : Int) =
            ((n + 2 : Nat) : Int) + ((n + 1 : Nat) : Int) := by omega
        have hn2 : ((n + 2 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := by omega
        rw [h23, Int.add_mul, hsq, Int.mul_assoc]
        rw [hn2, Int.neg_mul]
        have hstep : (((n + 1 : Nat) : Int) + 1) * laguerreInt (n + 1) k =
            ((n + 1 : Nat) : Int) * laguerreInt (n + 1) k + laguerreInt (n + 1) k := by
          rw [Int.add_mul, Int.one_mul]
        rw [hstep]
        omega
      refine ⟨hA, ?_⟩
      have hA_mx : polyMulX (polyDeriv (laguerreInt (n + 2))) k =
          ((n + 2 : Nat) : Int) * polyMulX (polyDeriv (laguerreInt (n + 1))) k -
          ((n + 2 : Nat) : Int) * polyMulX (laguerreInt (n + 1)) k := by
        unfold polyMulX
        cases k with
        | zero => simp only [ite_true, Int.mul_zero]; omega
        | succ m =>
            simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
            have hAm : polyDeriv (laguerreInt (n + 2)) m -
                ((n + 2 : Nat) : Int) * polyDeriv (laguerreInt (n + 1)) m =
                -((n + 2 : Nat) : Int) * laguerreInt (n + 1) m := by
              change polyDeriv (polySub
                (polySub (polyScale ((2 * n + 3 : Nat) : Int) (laguerreInt (n + 1)))
                         (polyMulX (laguerreInt (n + 1))))
                (polyScale (((n + 1) * (n + 1) : Nat) : Int) (laguerreInt n))) m -
                ((n + 2 : Nat) : Int) * polyDeriv (laguerreInt (n + 1)) m =
                -((n + 2 : Nat) : Int) * laguerreInt (n + 1) m
              rw [polyDeriv_sub, polyDeriv_sub, polyDeriv_scale, polyDeriv_mulX, polyDeriv_scale]
              rw [ihB m]
              have hsq : (((n + 1) * (n + 1) : Nat) : Int) =
                  ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) := by
                rw [Int.natCast_mul]
              have hmulA : ((n + 1 : Nat) : Int) * (polyDeriv (laguerreInt (n + 1)) m -
                  ((n + 1 : Nat) : Int) * polyDeriv (laguerreInt n) m) =
                  ((n + 1 : Nat) : Int) * (-((n + 1 : Nat) : Int) * laguerreInt n m) := by
                rw [ihA m]
              rw [Int.mul_sub, ← Int.mul_assoc, Int.neg_mul, Int.mul_neg] at hmulA
              have h23 : ((2 * n + 3 : Nat) : Int) =
                  ((n + 2 : Nat) : Int) + ((n + 1 : Nat) : Int) := by omega
              have hn2 : ((n + 2 : Nat) : Int) = ((n + 1 : Nat) : Int) + 1 := by omega
              rw [h23, Int.add_mul, hsq, Int.mul_assoc, hn2, Int.neg_mul]
              have hstep : (((n + 1 : Nat) : Int) + 1) * laguerreInt (n + 1) m =
                  ((n + 1 : Nat) : Int) * laguerreInt (n + 1) m + laguerreInt (n + 1) m := by
                rw [Int.add_mul, Int.one_mul]
              rw [hstep]
              omega
            rw [Int.neg_mul] at hAm
            omega
      rw [hA_mx, ihB k]
      have hxL : polyMulX (laguerreInt (n + 1)) k =
          ((2 * n + 3 : Nat) : Int) * laguerreInt (n + 1) k -
          (((n + 1) * (n + 1) : Nat) : Int) * laguerreInt n k -
          laguerreInt (n + 2) k := by
        have hr := hrec k; omega
      rw [hxL]
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have hcoeff : ((n + 2 : Nat) : Int) * ((n + 1 : Nat) : Int) -
          ((n + 2 : Nat) : Int) * ((2 * n + 3 : Nat) : Int) =
          -((((n + 2) * (n + 2) : Nat) : Int)) := by
        have h1 : (((n + 2) * (n + 2) : Nat) : Int) =
            ((n + 2 : Nat) : Int) * ((n + 2 : Nat) : Int) := Int.natCast_mul _ _
        have h2 : ((2 * n + 3 : Nat) : Int) = ((n + 1 : Nat) : Int) + ((n + 2 : Nat) : Int) := by omega
        rw [h1, h2, Int.mul_add]
        omega
      have hterm : ((n + 2 : Nat) : Int) * (((n + 1 : Nat) : Int) * laguerreInt (n + 1) k) -
          ((n + 2 : Nat) : Int) * (((2 * n + 3 : Nat) : Int) * laguerreInt (n + 1) k) =
          -((((n + 2) * (n + 2) : Nat) : Int) * laguerreInt (n + 1) k) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.sub_mul, hcoeff, Int.neg_mul]
      change ((n + 2 : Nat) : Int) * (((n + 1 : Nat) : Int) * laguerreInt (n + 1) k) -
        ((n + 2 : Nat) : Int) * ((((n + 1) * (n + 1) : Nat) : Int) * laguerreInt n k) -
        (((n + 2 : Nat) : Int) * (((2 * n + 3 : Nat) : Int) * laguerreInt (n + 1) k) -
         ((n + 2 : Nat) : Int) * ((((n + 1) * (n + 1) : Nat) : Int) * laguerreInt n k) -
         ((n + 2 : Nat) : Int) * laguerreInt (n + 2) k) =
        ((n + 2 : Nat) : Int) * laguerreInt (n + 2) k -
        (((n + 2) * (n + 2) : Nat) : Int) * laguerreInt (n + 1) k
      omega

private theorem laguerre_thm (n k : Nat) :
    polySub (polyDeriv (laguerreInt (n + 1)))
            (polyScale ((n + 1 : Nat) : Int) (polyDeriv (laguerreInt n))) k =
      polyScale (-((n + 1 : Nat) : Int)) (laguerreInt n) k ∧
    slOp (polyMonomial 1) (polySub (polyConst 1) (polyMonomial 1)) (laguerreInt n) k =
      polyScale (-(n : Int)) (laguerreInt n) k := by
  refine ⟨(laguerre_pair n k).1, ?_⟩
  unfold slOp polyAdd polyScale
  rw [polyMul_x_left, polyMul_sub_left, polyMul_const_left, polyMul_x_left, Int.one_mul]
  cases n with
  | zero =>
      have hd0 : ∀ j, polyDeriv (laguerreInt 0) j = 0 := by
        intro j; unfold laguerreInt polyDeriv polyConst
        simp only [Nat.succ_ne_zero, ite_false, Int.mul_zero]
      have hd00 : ∀ j, polyDeriv (polyDeriv (laguerreInt 0)) j = 0 := by
        intro j
        change ((j + 1 : Nat) : Int) * polyDeriv (laguerreInt 0) (j + 1) = 0
        rw [hd0 (j + 1), Int.mul_zero]
      have hmx1 : polyMulX (polyDeriv (laguerreInt 0)) k = 0 := by
        unfold polyMulX; split
        · rfl
        · exact hd0 _
      have hmx2 : polyMulX (polyDeriv (polyDeriv (laguerreInt 0))) k = 0 := by
        unfold polyMulX; split
        · rfl
        · exact hd00 _
      rw [hmx2, hd0 k, hmx1]
      omega
  | succ m =>
      have hBderiv : polyDeriv (polyMulX (polyDeriv (laguerreInt (m + 1)))) k =
          polyDeriv (polySub (polyScale ((m + 1 : Nat) : Int) (laguerreInt (m + 1)))
                             (polyScale (((m + 1) * (m + 1) : Nat) : Int) (laguerreInt m))) k := by
        change ((k + 1 : Nat) : Int) * polyMulX (polyDeriv (laguerreInt (m + 1))) (k + 1) =
          ((k + 1 : Nat) : Int) * (((m + 1 : Nat) : Int) * laguerreInt (m + 1) (k + 1) -
            (((m + 1) * (m + 1) : Nat) : Int) * laguerreInt m (k + 1))
        rw [(laguerre_pair m (k + 1)).2]
      rw [polyDeriv_mulX, polyDeriv_sub, polyDeriv_scale, polyDeriv_scale] at hBderiv
      have hsq : (((m + 1) * (m + 1) : Nat) : Int) =
          ((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) := Int.natCast_mul _ _
      have hmulA : ((m + 1 : Nat) : Int) * (polyDeriv (laguerreInt (m + 1)) k -
          ((m + 1 : Nat) : Int) * polyDeriv (laguerreInt m) k) =
          ((m + 1 : Nat) : Int) * (-((m + 1 : Nat) : Int) * laguerreInt m k) := by
        rw [(laguerre_pair m k).1]
      rw [Int.mul_sub, Int.neg_mul, Int.mul_neg] at hmulA
      rw [hsq, Int.mul_assoc] at hBderiv
      have hBk := (laguerre_pair m k).2
      rw [hsq, Int.mul_assoc] at hBk
      rw [Int.neg_mul]
      omega

private theorem concrete_coeffs :
    hermite 3 0 = 0 ∧ hermite 3 1 = -3 ∧ hermite 3 2 = 0 ∧ hermite 3 3 = 1 ∧
    chebT 4 0 = 1 ∧ chebT 4 1 = 0 ∧ chebT 4 2 = -8 ∧ chebT 4 3 = 0 ∧ chebT 4 4 = 8 ∧
    chebU 3 0 = 0 ∧ chebU 3 1 = -4 ∧ chebU 3 2 = 0 ∧ chebU 3 3 = 8 ∧
    laguerreInt 3 0 = 6 ∧ laguerreInt 3 1 = -18 ∧ laguerreInt 3 2 = 9 ∧ laguerreInt 3 3 = -1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_482516

theorem OMA.solution : type_of% @OMA.S_mo_482516.main :=
  ⟨OMA.P_mo_482516.bochner_deg,
   OMA.P_mo_482516.bochner_eigen,
   OMA.P_mo_482516.hermite_thm,
   OMA.P_mo_482516.cheb_thm,
   OMA.P_mo_482516.laguerre_thm,
   OMA.P_mo_482516.concrete_coeffs⟩
