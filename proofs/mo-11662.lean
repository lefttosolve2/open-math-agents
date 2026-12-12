import OMAStatements.S_mo_11662

namespace OMA.S_mo_11662

open scoped BigOperators

section WeylHelpers

variable {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]

private lemma smul_zero' (M : RightWeylModule K n V) (c : K) : M.smul c 0 = 0 := by
  have h := M.smul_add c 0 0
  rw [add_zero] at h
  have h' : M.smul c 0 + 0 = M.smul c 0 + M.smul c 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma zero_smul' (M : RightWeylModule K n V) (u : V) : M.smul 0 u = 0 := by
  have h := M.add_smul 0 0 u
  rw [add_zero] at h
  have h' : M.smul 0 u + 0 = M.smul 0 u + M.smul 0 u := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma smul_neg' (M : RightWeylModule K n V) (c : K) (u : V) :
    M.smul c (-u) = -M.smul c u := by
  have h : M.smul c u + M.smul c (-u) = 0 := by
    rw [← M.smul_add, add_neg_cancel, smul_zero']
  exact eq_neg_of_add_eq_zero_right h

private lemma neg_smul' (M : RightWeylModule K n V) (c : K) (u : V) :
    M.smul (-c) u = -M.smul c u := by
  have h : M.smul c u + M.smul (-c) u = 0 := by
    rw [← M.add_smul, add_neg_cancel, zero_smul']
  exact eq_neg_of_add_eq_zero_right h

private lemma smul_sub' (M : RightWeylModule K n V) (c : K) (u v : V) :
    M.smul c (u - v) = M.smul c u - M.smul c v := by
  rw [sub_eq_add_neg, M.smul_add, smul_neg', ← sub_eq_add_neg]

private lemma sub_smul' (M : RightWeylModule K n V) (c d : K) (u : V) :
    M.smul (c - d) u = M.smul c u - M.smul d u := by
  rw [sub_eq_add_neg, M.add_smul, neg_smul', ← sub_eq_add_neg]

private lemma actX_zero (M : RightWeylModule K n V) (i : Fin n) : M.actX i 0 = 0 := by
  have h := M.actX_add i 0 0
  rw [add_zero] at h
  have h' : M.actX i 0 + 0 = M.actX i 0 + M.actX i 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma actD_zero (M : RightWeylModule K n V) (i : Fin n) : M.actD i 0 = 0 := by
  have h := M.actD_add i 0 0
  rw [add_zero] at h
  have h' : M.actD i 0 + 0 = M.actD i 0 + M.actD i 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma actX_neg (M : RightWeylModule K n V) (i : Fin n) (u : V) :
    M.actX i (-u) = -M.actX i u := by
  have h : M.actX i u + M.actX i (-u) = 0 := by
    rw [← M.actX_add, add_neg_cancel, actX_zero]
  exact eq_neg_of_add_eq_zero_right h

private lemma actX_sub (M : RightWeylModule K n V) (i : Fin n) (u v : V) :
    M.actX i (u - v) = M.actX i u - M.actX i v := by
  rw [sub_eq_add_neg, M.actX_add, actX_neg, ← sub_eq_add_neg]

private lemma actXPow_add (M : RightWeylModule K n V) (i : Fin n) :
    ∀ k u v, actXPow M i k (u + v) = actXPow M i k u + actXPow M i k v
  | 0, _, _ => rfl
  | k + 1, u, v => by
    dsimp only [actXPow]
    rw [actXPow_add M i k, M.actX_add]

private lemma actXPow_zero (M : RightWeylModule K n V) (i : Fin n) :
    ∀ k, actXPow M i k 0 = 0
  | 0 => rfl
  | k + 1 => by dsimp only [actXPow]; rw [actXPow_zero M i k, actX_zero]

private lemma actXPow_neg (M : RightWeylModule K n V) (i : Fin n) (k : ℕ) (u : V) :
    actXPow M i k (-u) = -actXPow M i k u := by
  have h : actXPow M i k u + actXPow M i k (-u) = 0 := by
    rw [← actXPow_add, add_neg_cancel, actXPow_zero]
  exact eq_neg_of_add_eq_zero_right h

private lemma actXPow_sub (M : RightWeylModule K n V) (i : Fin n) (k : ℕ) (u v : V) :
    actXPow M i k (u - v) = actXPow M i k u - actXPow M i k v := by
  rw [sub_eq_add_neg, actXPow_add, actXPow_neg, ← sub_eq_add_neg]

private lemma actXPow_smul (M : RightWeylModule K n V) (i : Fin n) (c : K) :
    ∀ k u, actXPow M i k (M.smul c u) = M.smul c (actXPow M i k u)
  | 0, _ => rfl
  | k + 1, u => by dsimp only [actXPow]; rw [actXPow_smul M i c k, M.actX_smul]

private lemma actX_actXPow_comm (M : RightWeylModule K n V) (i j : Fin n) :
    ∀ k u, M.actX j (actXPow M i k u) = actXPow M i k (M.actX j u)
  | 0, _ => rfl
  | k + 1, u => by
    dsimp only [actXPow]
    rw [M.actX_comm, actX_actXPow_comm M i j k]

private lemma actD_actX_of_ne (M : RightWeylModule K n V) {i j : Fin n} (hne : i ≠ j) (u : V) :
    M.actD j (M.actX i u) = M.actX i (M.actD j u) := by
  have h := M.weyl_comm i j u
  rw [if_neg hne] at h
  exact (sub_eq_zero.mp h).symm

private lemma actD_actXPow_of_ne (M : RightWeylModule K n V) {i j : Fin n} (hne : i ≠ j) :
    ∀ k u, M.actD j (actXPow M i k u) = actXPow M i k (M.actD j u)
  | 0, _ => rfl
  | k + 1, u => by
    dsimp only [actXPow]
    rw [actD_actX_of_ne M hne, actD_actXPow_of_ne M hne k]

private lemma euler_actXPow_same (M : RightWeylModule K n V) (i : Fin n) :
    ∀ k u,
      M.actD i (M.actX i (actXPow M i k u)) =
        actXPow M i k (M.actD i (M.actX i u)) - M.smul (k : K) (actXPow M i k u)
  | 0, u => by
    dsimp only [actXPow]
    rw [Nat.cast_zero, zero_smul', sub_zero]
  | k + 1, u => by
    dsimp only [actXPow]
    have hw := M.weyl_comm i i (M.actX i (actXPow M i k u))
    rw [if_pos rfl] at hw
    have hstep :
        M.actD i (M.actX i (M.actX i (actXPow M i k u))) =
        M.actX i (M.actD i (M.actX i (actXPow M i k u))) - M.actX i (actXPow M i k u) := by
      exact eq_sub_of_add_eq (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp hw).symm)
    rw [hstep, euler_actXPow_same M i k u, actX_sub, M.actX_smul]
    rw [Nat.cast_add, Nat.cast_one, M.add_smul, M.one_smul, sub_sub]

private lemma actMonomialAux_zero (M : RightWeylModule K n V) (m : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), actMonomialAux M m k hk 0 = 0
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only [actMonomialAux]
    rw [actMonomialAux_zero M m k (Nat.le_of_succ_le hk), actXPow_zero]

private lemma actMonomialAux_smul (M : RightWeylModule K n V) (m : Fin n → ℕ) (c : K) :
    ∀ (k : ℕ) (hk : k ≤ n) (u : V),
      actMonomialAux M m k hk (M.smul c u) = M.smul c (actMonomialAux M m k hk u)
  | 0, _, _ => rfl
  | k + 1, hk, u => by
    dsimp only [actMonomialAux]
    rw [actMonomialAux_smul M m c k (Nat.le_of_succ_le hk) u, actXPow_smul]

private lemma actX_actMonomialAux_comm (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (u : V),
      M.actX i (actMonomialAux M m k hk u) = actMonomialAux M m k hk (M.actX i u)
  | 0, _, _ => rfl
  | k + 1, hk, u => by
    dsimp only [actMonomialAux]
    rw [actX_actXPow_comm, actX_actMonomialAux_comm M m i k (Nat.le_of_succ_le hk)]

private lemma actMonomialAux_dec_of_le (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), k ≤ i.1 → ∀ u : V,
      actMonomialAux M (fun j => if j = i then m i - 1 else m j) k hk u =
        actMonomialAux M m k hk u
  | 0, _, _, _ => rfl
  | k + 1, hk, hle, u => by
    dsimp only [actMonomialAux]
    have hne : (⟨k, hk⟩ : Fin n) ≠ i := by
      intro heq
      have : k = i.1 := congrArg Fin.val heq
      omega
    rw [if_neg hne, actMonomialAux_dec_of_le M m i k (Nat.le_of_succ_le hk) (by omega)]

private lemma actX_actMonomialAux_dec (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n)
    (hmi : m i ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ n), i.1 < k → ∀ u : V,
      M.actX i (actMonomialAux M (fun j => if j = i then m i - 1 else m j) k hk u) =
        actMonomialAux M m k hk u
  | 0, _, hlt, _ => by omega
  | k + 1, hk, hlt, u => by
    dsimp only [actMonomialAux]
    by_cases heq : (⟨k, hk⟩ : Fin n) = i
    · rw [if_pos heq]
      rw [actX_actXPow_comm]
      have hprev :
          actMonomialAux M (fun j => if j = i then m i - 1 else m j) k (Nat.le_of_succ_le hk) u =
          actMonomialAux M m k (Nat.le_of_succ_le hk) u := by
        apply actMonomialAux_dec_of_le
        have : k = i.1 := congrArg Fin.val heq
        omega
      rw [hprev]
      have hsucc : m i - 1 + 1 = m i := by omega
      have hpow :
          actXPow M ⟨k, hk⟩ (m i - 1) (M.actX i (actMonomialAux M m k (Nat.le_of_succ_le hk) u)) =
          actXPow M ⟨k, hk⟩ (m ⟨k, hk⟩) (actMonomialAux M m k (Nat.le_of_succ_le hk) u) := by
        rw [← heq, ← actX_actXPow_comm]
        change actXPow M ⟨k, hk⟩ (m ⟨k, hk⟩ - 1 + 1) _ = _
        have hsucc' : m ⟨k, hk⟩ - 1 + 1 = m ⟨k, hk⟩ := by rw [heq]; exact hsucc
        rw [hsucc']
      exact hpow
    · rw [if_neg heq]
      have hlt' : i.1 < k := by
        have hne' : k ≠ i.1 := fun h => heq (Fin.ext h)
        omega
      rw [actX_actXPow_comm, actX_actMonomialAux_dec M m i hmi k (Nat.le_of_succ_le hk) hlt']

private lemma euler_actMonomialAux (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (u : V),
      M.actD i (M.actX i (actMonomialAux M m k hk u)) =
        actMonomialAux M m k hk (M.actD i (M.actX i u)) -
          if i.1 < k then M.smul (m i : K) (actMonomialAux M m k hk u) else 0
  | 0, _, u => by
    dsimp only [actMonomialAux]
    simp
  | k + 1, hk, u => by
    dsimp only [actMonomialAux]
    by_cases heq : (⟨k, hk⟩ : Fin n) = i
    · have hlt : i.1 < k + 1 := by
        have : k = i.1 := congrArg Fin.val heq
        omega
      have hnlt : ¬ i.1 < k := by
        have : k = i.1 := congrArg Fin.val heq
        omega
      rw [if_pos hlt]
      have hih := euler_actMonomialAux M m i k (Nat.le_of_succ_le hk) u
      rw [if_neg hnlt, sub_zero] at hih
      rw [← heq]
      rw [euler_actXPow_same M ⟨k, hk⟩ (m ⟨k, hk⟩)]
      rw [heq, hih, ← heq]
    · have hne : (⟨k, hk⟩ : Fin n) ≠ i := heq
      have hiff : i.1 < k + 1 ↔ i.1 < k := by
        have hne' : k ≠ i.1 := fun h => heq (Fin.ext h)
        omega
      rw [actX_actXPow_comm, actD_actXPow_of_ne M hne]
      rw [euler_actMonomialAux M m i k (Nat.le_of_succ_le hk) u]
      rw [actXPow_sub]
      by_cases hlt : i.1 < k
      · rw [if_pos hlt, if_pos (hiff.mpr hlt), actXPow_smul]
      · rw [if_neg hlt, if_neg (mt hiff.mp hlt), actXPow_zero]

end WeylHelpers

lemma monomial_weyl_identities (K : Type) [Field K] (n : ℕ) (V : Type) [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) (u : V) :
    M.actX i (actDerivMonomial M m i u) = M.smul (m i : K) (actMonomial M m u) ∧
    M.actD i (M.actX i (actMonomial M m u)) =
      actMonomial M m (M.actD i (M.actX i u)) - M.smul (m i : K) (actMonomial M m u) := by
  constructor
  · dsimp only [actDerivMonomial, actMonomial]
    by_cases hmi : m i = 0
    · rw [if_pos hmi, actX_zero, hmi, Nat.cast_zero, zero_smul']
    · rw [if_neg hmi, M.actX_smul, actX_actMonomialAux_dec M m i hmi n (le_refl n) i.2 u]
  · dsimp only [actMonomial]
    have h := euler_actMonomialAux M m i n (le_refl n) u
    rw [if_pos i.2] at h
    exact h

private lemma actDerivMonomial_zero {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) :
    actDerivMonomial M m i 0 = 0 := by
  dsimp only [actDerivMonomial, actMonomial]
  split_ifs
  · rfl
  · rw [actMonomialAux_zero, smul_zero']

private lemma actDerivMonomial_actX {K : Type} [Field K] {n : ℕ} {V : Type} [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ) (i : Fin n) (u : V) :
    actDerivMonomial M m i (M.actX i u) = M.smul (m i : K) (actMonomial M m u) := by
  have h1 := (monomial_weyl_identities K n V M m i u).1
  rw [← h1]
  dsimp only [actDerivMonomial, actMonomial]
  split_ifs
  · rw [actX_zero]
  · rw [M.actX_smul, actX_actMonomialAux_comm]

lemma saito_identity (K : Type) [Field K] (n : ℕ) (V : Type) [AddCommGroup V]
    (M : RightWeylModule K n V) (m : Fin n → ℕ)
    (i : Fin n) (u : V) (j : ℕ) (ν α : K) :
    let Niu := M.actD i (M.actX i u) - M.smul ν u
    graphActD M m i (graphActX M i (graphSingle u j)) =
      (fun r => graphSingle Niu j r + graphSmul M ν (graphSingle u j) r -
        graphSmul M (m i : K) (fun r' =>
          graphActS M m (graphSingle u j) r' -
            graphSmul M (j : K) (graphSingle u j) r') r) ∧
    (ν = (m i : K) * (α - (j : K)) →
      graphActD M m i (graphActX M i (graphSingle u j)) =
        fun r => graphSingle Niu j r -
          graphSmul M (m i : K) (fun r' =>
            graphActS M m (graphSingle u j) r' -
              graphSmul M α (graphSingle u j) r') r) := by
  intro Niu
  have hS : ∀ r : ℕ,
      graphActS M m (graphSingle u j) r - graphSmul M (j : K) (graphSingle u j) r =
        if r = j + 1 then actMonomial M m u else 0 := by
    intro r
    cases r with
    | zero =>
      dsimp only [graphActS, graphActDt, graphSmul, graphSingle]
      by_cases hj : 0 = j
      · rw [if_pos hj, ← hj, Nat.cast_zero, zero_smul', sub_self, if_neg (by omega)]
      · rw [if_neg hj, smul_zero', sub_self, if_neg (by omega)]
    | succ r' =>
      dsimp only [graphActS, graphActDt, graphActT, graphSmul, graphSingle]
      by_cases hr1 : r' = j
      · have hne1 : r' + 1 ≠ j := by omega
        rw [if_pos hr1, if_neg hne1, smul_zero', add_zero, smul_zero', sub_zero]
        rw [if_pos (by omega)]
      · by_cases hr2 : r' + 1 = j
        · rw [if_neg hr1, if_pos hr2, actMonomial, actMonomialAux_zero, zero_add]
          rw [hr2, sub_self, if_neg (by omega)]
        · rw [if_neg hr1, if_neg hr2, actMonomial, actMonomialAux_zero, zero_add]
          rw [smul_zero', smul_zero', sub_self, if_neg (by omega)]
  have hmain :
      graphActD M m i (graphActX M i (graphSingle u j)) =
      (fun r => graphSingle Niu j r + graphSmul M ν (graphSingle u j) r -
        graphSmul M (m i : K) (fun r' =>
          graphActS M m (graphSingle u j) r' -
            graphSmul M (j : K) (graphSingle u j) r') r) := by
    funext r
    dsimp only [graphSmul] at hS ⊢
    rw [hS r]
    cases r with
    | zero =>
      dsimp only [graphActD, graphActX, graphSingle]
      have h0ne : (0 : ℕ) ≠ j + 1 := by omega
      simp only [h0ne, ↓reduceIte, smul_zero', sub_zero]
      by_cases hj : 0 = j
      · simp only [hj, ↓reduceIte, Niu, sub_add_cancel]
      · simp only [hj, ↓reduceIte, actX_zero, actD_zero, smul_zero', add_zero]
    | succ r' =>
      dsimp only [graphActD, graphActX, graphSingle]
      by_cases hr1 : r' + 1 = j
      · subst hr1
        have hne : r' ≠ r' + 1 := by omega
        have hne2 : r' + 1 ≠ r' + 1 + 1 := by omega
        simp only [hne, hne2, ↓reduceIte, actX_zero, actDerivMonomial_zero,
          sub_zero, smul_zero', Niu, sub_add_cancel]
      · by_cases hr2 : r' = j
        · subst hr2
          have hne1 : r' + 1 ≠ r' := by omega
          simp only [hne1, ↓reduceIte, actX_zero, actD_zero,
            smul_zero', add_zero, zero_sub, actDerivMonomial_actX]
        · have hne2 : r' + 1 ≠ j + 1 := by omega
          simp only [hr1, hr2, hne2, ↓reduceIte, actX_zero, actD_zero,
            actDerivMonomial_zero, sub_self, smul_zero', add_zero]
  refine ⟨hmain, ?_⟩
  intro hν
  rw [hmain]
  funext r
  dsimp only [graphSmul]
  rw [hν, M.mul_smul, sub_smul', smul_sub', smul_sub', smul_sub']
  rw [← add_sub_assoc, sub_sub_sub_cancel_right, sub_sub_eq_add_sub, add_sub_right_comm]

lemma v_filtration_shifts (n : ℕ) (m : Fin n → ℕ) (α : ℚ) (ν : Fin n → ℚ) (j : ℕ)
    (hV : InVWeight m α ν j) :
    InVWeight m (α - 1) (fun i => ν i - (m i : ℚ)) j ∧
    (1 ≤ j → InVWeight m (α - 1) ν (j - 1)) ∧
    InVWeight m (α + 1) ν (j + 1) ∧
    InVWeight m α (fun i => ν i - (m i : ℚ)) (j + 1) ∧
    (∀ i : Fin n, ν i = (m i : ℚ) * (α - (j : ℚ)) → 0 < m i →
      ∃ β : ℚ, β < α ∧ ν i - 1 ≤ (m i : ℚ) * (β - (j : ℚ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := hV i
    have heq : (m i : ℚ) * (α - 1 - (j : ℚ)) = (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) := by ring
    rw [heq]
    exact sub_le_sub_right hi (m i : ℚ)
  · intro hj i
    have hi := hV i
    have hcast : ((j - 1 : ℕ) : ℚ) = (j : ℚ) - 1 := by
      have : j = (j - 1) + 1 := by omega
      have hq : (j : ℚ) = ((j - 1 : ℕ) : ℚ) + 1 := by
        conv_lhs => rw [this]
        push_cast
        rfl
      exact eq_sub_of_add_eq hq.symm
    have heq : (m i : ℚ) * (α - 1 - ((j - 1 : ℕ) : ℚ)) = (m i : ℚ) * (α - (j : ℚ)) := by
      rw [hcast]
      ring
    rw [heq]
    exact hi
  · intro i
    have hi := hV i
    have heq : (m i : ℚ) * (α + 1 - ((j + 1 : ℕ) : ℚ)) = (m i : ℚ) * (α - (j : ℚ)) := by
      push_cast
      ring
    rw [heq]
    exact hi
  · intro i
    have hi := hV i
    have heq : (m i : ℚ) * (α - ((j + 1 : ℕ) : ℚ)) = (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) := by
      push_cast
      ring
    rw [heq]
    exact sub_le_sub_right hi (m i : ℚ)
  · intro i hν hpos
    have hm_ne : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    refine ⟨α - (m i : ℚ)⁻¹, ?_, ?_⟩
    · have hinv : (0 : ℚ) < (m i : ℚ)⁻¹ := by
        have hpos_num : (0 : ℤ) < ((m i : ℚ)⁻¹).num := by
          rw [Rat.inv_def, Rat.num_natCast, Rat.den_natCast]
          rw [Rat.divInt_ofNat]
          simp [mkRat, Rat.normalize, Nat.ne_of_gt hpos]
        exact Rat.num_pos.mp hpos_num
      exact sub_lt_self α hinv
    · have hmul : (m i : ℚ) * (α - (m i : ℚ)⁻¹ - (j : ℚ)) = (m i : ℚ) * (α - (j : ℚ)) - 1 := by
        calc
          (m i : ℚ) * (α - (m i : ℚ)⁻¹ - (j : ℚ))
            = (m i : ℚ) * (α - (j : ℚ)) - (m i : ℚ) * (m i : ℚ)⁻¹ := by ring
          _ = (m i : ℚ) * (α - (j : ℚ)) - 1 := by rw [mul_inv_cancel₀ hm_ne]
      rw [hmul, hν]

section NilpotencyHelpers

private lemma iterEnd_add_exp {W : Type*} (T : W → W) (p q : ℕ) (v : W) :
    iterEnd T (p + q) v = iterEnd T p (iterEnd T q v) := by
  induction p with
  | zero =>
    rw [Nat.zero_add]
    rfl
  | succ p ih =>
    rw [Nat.succ_add]
    dsimp only [iterEnd]
    rw [ih]

private lemma iterEnd_zero {W : Type*} [AddCommGroup W] (T : W → W)
    (hT0 : T 0 = 0) : ∀ p, iterEnd T p 0 = 0
  | 0 => rfl
  | p + 1 => by dsimp only [iterEnd]; rw [iterEnd_zero T hT0 p, hT0]

private lemma iterEnd_comm {W : Type*} (T U : W → W) (hcomm : ∀ w, T (U w) = U (T w)) :
    ∀ p w, iterEnd T p (U w) = U (iterEnd T p w)
  | 0, _ => rfl
  | p + 1, w => by
    dsimp only [iterEnd]
    rw [iterEnd_comm T U hcomm p, hcomm]

private lemma add_map_zero {W : Type*} [AddCommGroup W] (T : W → W)
    (hadd : ∀ u w, T (u + w) = T u + T w) : T 0 = 0 := by
  have h := hadd 0 0
  rw [add_zero] at h
  have h' : T 0 + 0 = T 0 + T 0 := by rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma add_map_neg {W : Type*} [AddCommGroup W] (T : W → W)
    (hadd : ∀ u w, T (u + w) = T u + T w) (u : W) : T (-u) = -T u := by
  have h : T u + T (-u) = 0 := by
    rw [← hadd, add_neg_cancel, add_map_zero T hadd]
  exact eq_neg_of_add_eq_zero_right h

private lemma add_map_sub {W : Type*} [AddCommGroup W] (T : W → W)
    (hadd : ∀ u w, T (u + w) = T u + T w) (u w : W) : T (u - w) = T u - T w := by
  rw [sub_eq_add_neg, hadd, add_map_neg T hadd, ← sub_eq_add_neg]

end NilpotencyHelpers

lemma commuting_nilpotency (K : Type) [Field K] (W : Type) [AddCommGroup W]
    (smul : K → W → W)
    (hsmul_add : ∀ c u v, smul c (u + v) = smul c u + smul c v)
    (_hadd_smul : ∀ c d u, smul (c + d) u = smul c u + smul d u)
    (hmul_smul : ∀ c d u, smul (c * d) u = smul c (smul d u))
    (hone_smul : ∀ u, smul 1 u = u)
    (n : ℕ) (I : Finset (Fin n)) (m : Fin n → K) (p : Fin n → ℕ)
    (S : W → W) (N : Fin n → W → W) (v : W)
    (hS_add : ∀ u w, S (u + w) = S u + S w)
    (hS_smul : ∀ c u, S (smul c u) = smul c (S u))
    (hN_add : ∀ i u w, N i (u + w) = N i u + N i w)
    (hN_smul : ∀ i c u, N i (smul c u) = smul c (N i u))
    (hSN : ∀ i u, S (N i u) = N i (S u))
    (hNN : ∀ i j u, N i (N j u) = N j (N i u))
    (hm : ∀ i ∈ I, m i ≠ 0)
    (hNnil : ∀ i ∈ I, iterEnd (N i) (p i) v = 0)
    (hprod : applyProd I (fun i u => N i u - smul (m i) (S u)) v = 0) :
    iterEnd S (∑ i ∈ I, p i) v = 0 := by
  let F : Fin n → W → W := fun i u => N i u - smul (m i) (S u)
  have hS0 : S 0 = 0 := add_map_zero S hS_add
  have hN0 : ∀ i, N i 0 = 0 := fun i => add_map_zero (N i) (hN_add i)
  have hsmul0 : ∀ c, smul c 0 = 0 := fun c => add_map_zero (smul c) (hsmul_add c)
  have hF0 : ∀ i, F i 0 = 0 := fun i => by
    dsimp only [F]
    rw [hN0 i, hS0, hsmul0, sub_self]
  have hFS : ∀ i u, S (F i u) = F i (S u) := by
    intro i u
    dsimp only [F]
    rw [add_map_sub S hS_add, hSN, hS_smul]
  have hFN : ∀ i j u, N j (F i u) = F i (N j u) := by
    intro i j u
    dsimp only [F]
    rw [add_map_sub (N j) (hN_add j), hNN, hN_smul, hSN]
  have hFF : ∀ i j u, F i (F j u) = F j (F i u) := by
    intro i j u
    dsimp only [F]
    rw [add_map_sub (N i) (hN_add i), add_map_sub S hS_add]
    rw [add_map_sub (smul (m i)) (hsmul_add (m i))]
    rw [add_map_sub (N j) (hN_add j), add_map_sub S hS_add]
    rw [add_map_sub (smul (m j)) (hsmul_add (m j))]
    rw [hNN, hN_smul, hSN, hS_smul, hSN, hN_smul, hS_smul]
    rw [← hmul_smul, ← hmul_smul, mul_comm (m i) (m j)]
    rw [sub_sub_eq_add_sub, sub_sub_eq_add_sub, sub_add_eq_add_sub, sub_add_eq_add_sub, sub_sub, sub_sub, add_comm (smul (m j) (N i (S u)))]
  have hF_applyProdAux : ∀ (i : Fin n) (k : ℕ) (hk : k ≤ n) (u : W),
      F i (applyProdAux I F k hk u) = applyProdAux I F k hk (F i u) := by
    intro i k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro hk u
      dsimp only [applyProdAux]
      split_ifs
      · rw [hFF, ih]
      · exact ih (Nat.le_of_succ_le hk) u
  have haux : ∀ (k : ℕ) (hk : k ≤ n) (u : W),
      (∀ i ∈ I.filter (fun j : Fin n => j.1 < k), iterEnd (N i) (p i) u = 0) →
      applyProdAux I F k hk u = 0 →
      iterEnd S (∑ i ∈ I.filter (fun j : Fin n => j.1 < k), p i) u = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ u _ h0
      have hfilt : I.filter (fun j : Fin n => j.1 < 0) = ∅ := by
        ext j
        simp
      rw [hfilt, Finset.sum_empty]
      exact h0
    | succ k ih =>
      intro hk u hNil hP
      let i0 : Fin n := ⟨k, hk⟩
      by_cases hi0 : i0 ∈ I
      · have hfilt :
            I.filter (fun j : Fin n => j.1 < k + 1) =
            insert i0 (I.filter (fun j : Fin n => j.1 < k)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hjI, hjlt⟩
            by_cases hjeq : j.1 = k
            · left; exact Fin.ext hjeq
            · right; exact ⟨hjI, by omega⟩
          · rintro (rfl | ⟨hjI, hjlt⟩)
            · exact ⟨hi0, Nat.lt_succ_self k⟩
            · exact ⟨hjI, by omega⟩
        have hnotmem : i0 ∉ I.filter (fun j : Fin n => j.1 < k) := by
          simp [i0]
        rw [hfilt, Finset.sum_insert hnotmem, iterEnd_add_exp]
        have hP' : applyProdAux I F k (Nat.le_of_succ_le hk) (F i0 u) = 0 := by
          dsimp only [applyProdAux] at hP
          rw [if_pos hi0] at hP
          rw [← hF_applyProdAux i0 k (Nat.le_of_succ_le hk) u]
          exact hP
        have hNil_Fu :
            ∀ i ∈ I.filter (fun j : Fin n => j.1 < k), iterEnd (N i) (p i) (F i0 u) = 0 := by
          intro i hi
          rw [iterEnd_comm (N i) (F i0) (hFN i0 i) (p i) u]
          have hi' : i ∈ I.filter (fun j : Fin n => j.1 < k + 1) := by
            rw [hfilt]
            exact Finset.mem_insert_of_mem hi
          rw [hNil i hi', hF0]
        have hSFu :
            iterEnd S (∑ i ∈ I.filter (fun j : Fin n => j.1 < k), p i) (F i0 u) = 0 :=
          ih (Nat.le_of_succ_le hk) (F i0 u) hNil_Fu hP'
        set w := iterEnd S (∑ i ∈ I.filter (fun j : Fin n => j.1 < k), p i) u
        have hFw : F i0 w = 0 := by
          rw [← iterEnd_comm S (F i0) (hFS i0) _ u]
          exact hSFu
        have hNw : iterEnd (N i0) (p i0) w = 0 := by
          have hi0' : i0 ∈ I.filter (fun j : Fin n => j.1 < k + 1) := by
            rw [hfilt]
            exact Finset.mem_insert_self i0 _
          rw [iterEnd_comm (N i0) (iterEnd S _) (fun x => (iterEnd_comm S (N i0) (hSN i0) _ x).symm)]
          rw [hNil i0 hi0', iterEnd_zero S hS0]
        have hSw_eq : ∀ q : ℕ, iterEnd S q w =
            smul ((m i0)⁻¹ ^ q) (iterEnd (N i0) q w) := by
          intro q
          induction q with
          | zero =>
            dsimp only [iterEnd]
            rw [pow_zero, hone_smul]
          | succ q ihq =>
            dsimp only [iterEnd]
            rw [ihq, hS_smul]
            have hFq : F i0 (iterEnd (N i0) q w) = 0 := by
              rw [← iterEnd_comm (N i0) (F i0) (hFN i0 i0) q w, hFw, iterEnd_zero (N i0) (hN0 i0)]
            have hNq : N i0 (iterEnd (N i0) q w) = smul (m i0) (S (iterEnd (N i0) q w)) :=
              sub_eq_zero.mp hFq
            have hSstep : S (iterEnd (N i0) q w) = smul (m i0)⁻¹ (N i0 (iterEnd (N i0) q w)) := by
              rw [hNq, ← hmul_smul, inv_mul_cancel₀ (hm i0 hi0), hone_smul]
            rw [hSstep, ← hmul_smul, pow_succ]
        rw [hSw_eq (p i0), hNw, hsmul0]
      · have hfilt :
            I.filter (fun j : Fin n => j.1 < k + 1) =
            I.filter (fun j : Fin n => j.1 < k) := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjI, hjlt⟩
            have hne : j.1 ≠ k := fun h => hi0 (by have : i0 = j := Fin.ext h.symm; rwa [this])
            exact ⟨hjI, by omega⟩
          · rintro ⟨hjI, hjlt⟩
            exact ⟨hjI, by omega⟩
        rw [hfilt]
        apply ih (Nat.le_of_succ_le hk) u
        · intro i hi
          apply hNil i
          rwa [hfilt]
        · dsimp only [applyProdAux] at hP
          rwa [if_neg hi0] at hP
  have hfilt_n : I.filter (fun j : Fin n => j.1 < n) = I := by
    ext j
    simp
  have hres := haux n (le_refl n) v (by rwa [hfilt_n]) hprod
  rwa [hfilt_n] at hres

end OMA.S_mo_11662

theorem OMA.solution : type_of% @OMA.S_mo_11662.main :=
  ⟨OMA.S_mo_11662.monomial_weyl_identities,
   OMA.S_mo_11662.saito_identity,
   OMA.S_mo_11662.v_filtration_shifts,
   OMA.S_mo_11662.commuting_nilpotency⟩
