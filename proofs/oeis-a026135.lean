import OMAStatements.S_oeis_a026135

/-!
# Proof of OEIS A026135 recurrence

We prove Mathar's 3-term recurrence for `a n` (OEIS A026135) for all `n ≥ 3`.

1. Relate `a (n + 1)` to unrestricted nonnegative Motzkin-like walks `allWalks` starting at `1`
   with steps in `{-1, 0, 1}`: `a (n + 1) = |allWalks (n + 1)| - |allWalks n|`.
2. Express the count `U n h` of walks in `allWalks n` ending at `h` in terms of central/shifted
   trinomial coefficients `T n k = [X^(n + k)] (1 + X + X^2)^n` via the reflection principle
   `U n h = T n (h - 1) - T n (h + 3)`, proved by induction on `n`.
3. Telescope over `h` to obtain `|allWalks n| = T (n + 1) 1 + T n 1` and hence
   `a (n + 1) = T (n + 2) 1 - T n 1`.
4. Differentiate `(1 + X + X^2)^(n + 1)` to derive the 2-term recurrence for `T n 1`, from which
   Mathar's recurrence follows algebraically.
-/

namespace OMA.S_oeis_a026135_proof

open OMA.S_oeis_a026135

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β)
    (hdisj : Set.PairwiseDisjoint (s : Set α) f)
    (hfin : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj_s : Set.PairwiseDisjoint (s : Set α) f :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hfin_s : ∀ b ∈ s, (f b).Finite :=
      fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hfin_union : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion hfin_s
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      refine Set.disjoint_iUnion₂_right.mpr ?_
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
        (fun hEq => ha (hEq ▸ hb))
    rw [Finset.set_biUnion_insert,
      Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_union,
      ih hdisj_s hfin_s, Finset.sum_insert ha]

private def allWalks (n : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {s | s 0 = 1 ∧ ∀ i : Fin n, |(s i.succ : ℤ) - (s i.castSucc : ℤ)| ≤ 1}

private def allWalksEnd (n h : ℕ) : Set (Fin (n + 1) → ℕ) :=
  {s ∈ allWalks n | s (Fin.last n) = h}

private noncomputable def U (n h : ℕ) : ℕ := (allWalksEnd n h).ncard

private lemma allWalks_bound {n : ℕ} {s : Fin (n + 1) → ℕ} (hs : s ∈ allWalks n) :
    ∀ i : Fin (n + 1), s i ≤ i.val + 1 := by
  intro i
  induction i using Fin.induction with
  | zero => simp [hs.1]
  | succ j ih =>
    have hstep : (s j.succ : ℤ) - (s j.castSucc : ℤ) ≤ 1 := (abs_le.mp (hs.2 j)).2
    have hcast : s j.castSucc ≤ j.val + 1 := ih
    simp only [Fin.val_succ]
    omega

private lemma allWalks_finite (n : ℕ) : (allWalks n).Finite := by
  refine (Set.Finite.pi fun (_ : Fin (n + 1)) => Set.finite_Iic (n + 1)).subset ?_
  intro s hs i _
  exact (allWalks_bound hs i).trans (by omega)

private lemma allWalksEnd_finite (n h : ℕ) : (allWalksEnd n h).Finite :=
  (allWalks_finite n).subset (fun _ hs => hs.1)

private lemma walks_eq_allWalks_ne (n : ℕ) :
    walks (n + 1) = {s ∈ allWalks (n + 1) | s ⟨1, by omega⟩ ≠ 1} := by
  ext s
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨h0 0 rfl, fun i => ?_⟩, ?_⟩
    · by_cases hi : i.val = 0
      · have := h1 i.castSucc i.succ (by simp) (by simp [hi])
        linarith
      · exact h2 i.castSucc i.succ (by simp) (by rw [Fin.val_succ]; omega)
    · have := h1 0 ⟨1, by omega⟩ (by simp) (by simp)
      have hs0 : s 0 = 1 := h0 0 rfl
      rw [hs0] at this
      intro hEq
      rw [hEq] at this
      norm_num at this
  · rintro ⟨⟨h0, hstep⟩, hne⟩
    refine ⟨fun i hi => by convert h0 using 2; exact Fin.ext hi, ?_, ?_⟩
    · intro i j hij hj1
      have hi0 : i = 0 := Fin.ext (show i.val = 0 by omega)
      have hj : j = ⟨1, by omega⟩ := Fin.ext (show j.val = 1 by omega)
      have hs := hstep ⟨0, by omega⟩
      have h0' : (⟨0, by omega⟩ : Fin (n + 1)).castSucc = 0 := rfl
      have h1' : (⟨0, by omega⟩ : Fin (n + 1)).succ = ⟨1, by omega⟩ := rfl
      rw [h0', h1', h0] at hs
      rw [hi0, hj, h0]
      have h1le := abs_le.mp hs
      rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
      omega
    · intro i j hij _
      have hi_lt : i.val < n + 1 := by omega
      let k : Fin (n + 1) := ⟨i.val, hi_lt⟩
      have hki : k.castSucc = i := Fin.ext rfl
      have hkj : k.succ = j := Fin.ext (by simp [k, hij])
      rw [← hki, ← hkj]
      exact hstep k

private lemma a_succ_eq_sub (n : ℕ) :
    a (n + 1) = ((allWalks (n + 1)).ncard : ℤ) - ((allWalks n).ncard : ℤ) := by
  set A := {s ∈ allWalks (n + 1) | s ⟨1, by omega⟩ ≠ 1}
  set B := {s ∈ allWalks (n + 1) | s ⟨1, by omega⟩ = 1}
  have hfinA : A.Finite := (allWalks_finite (n + 1)).subset (fun _ h => h.1)
  have hfinB : B.Finite := (allWalks_finite (n + 1)).subset (fun _ h => h.1)
  have hdisj : Disjoint A B := Set.disjoint_left.mpr (fun _ hA hB => hA.2 hB.2)
  have hunion : A ∪ B = allWalks (n + 1) := by
    ext s; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hcard_union : (allWalks (n + 1)).ncard = A.ncard + B.ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj hfinA hfinB]
  have hcardB : B.ncard = (allWalks n).ncard := by
    refine Set.ncard_congr (fun (s : Fin (n + 2) → ℕ) _ (i : Fin (n + 1)) => s i.succ) ?_ ?_ ?_
    · intro s ⟨⟨_, hstep⟩, hs1⟩
      refine ⟨hs1, fun i => ?_⟩
      simpa using hstep i.succ
    · intro s₁ s₂ ⟨⟨hs₁0, _⟩, _⟩ ⟨⟨hs₂0, _⟩, _⟩ hEq
      ext i
      induction i using Fin.cases with
      | zero => rw [hs₁0, hs₂0]
      | succ j => exact congr_fun hEq j
    · intro t ⟨ht0, htstep⟩
      refine ⟨Fin.cons 1 t, ⟨⟨by simp, fun i => ?_⟩, by simp [ht0]⟩, by ext i; simp⟩
      induction i using Fin.cases with
      | zero => simp [ht0]
      | succ j => simpa using htstep j
  have ha : a (n + 1) = (A.ncard : ℤ) := by
    rw [a, walks_eq_allWalks_ne]
  rw [ha, hcard_union, hcardB]
  push_cast
  ring

private lemma allWalks_ncard_eq_sum (n : ℕ) :
    (allWalks n).ncard = ∑ h ∈ Finset.range (n + 2), U n h := by
  have hunion : allWalks n = ⋃ h ∈ Finset.range (n + 2), allWalksEnd n h := by
    ext s
    simp only [Set.mem_iUnion, Finset.mem_range, allWalksEnd, Set.mem_ofPred_eq]
    constructor
    · intro hs
      exact ⟨s (Fin.last n), by have := allWalks_bound hs (Fin.last n); simp at this; omega, hs, rfl⟩
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 2) : Set ℕ) (allWalksEnd n) := by
    intro h₁ _ h₂ _ hne
    exact Set.disjoint_left.mpr (fun s hs₁ hs₂ => hne (hs₁.2.symm.trans hs₂.2))
  rw [hunion, ncard_biUnion_finset (Finset.range (n + 2)) (allWalksEnd n) hdisj
    (fun h _ => allWalksEnd_finite n h)]
  rfl

private lemma U_zero (h : ℕ) : U 0 h = if h = 1 then 1 else 0 := by
  unfold U
  split_ifs with hh
  · subst hh
    have hEq : allWalksEnd 0 1 = {fun _ => 1} := by
      ext s
      simp only [allWalksEnd, allWalks, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h0, _⟩, _⟩; ext i; fin_cases i; exact h0
      · rintro rfl; exact ⟨⟨rfl, fun i => Fin.elim0 i⟩, rfl⟩
    rw [hEq, Set.ncard_singleton]
  · have hEq : allWalksEnd 0 h = ∅ := by
      ext s
      simp only [allWalksEnd, allWalks, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨h0, _⟩, hlast⟩
      exact hh (hlast.symm.trans h0)
    rw [hEq, Set.ncard_empty]

private lemma allWalksEnd_succ_eq_biUnion (n h : ℕ) (S : Finset ℕ)
    (hS : ∀ k : ℕ, k ∈ S ↔ |(h : ℤ) - (k : ℤ)| ≤ 1) :
    U (n + 1) h = ∑ k ∈ S, U n k := by
  let piece : ℕ → Set (Fin (n + 2) → ℕ) :=
    fun k => {s ∈ allWalksEnd (n + 1) h | s (Fin.last n).castSucc = k}
  have hunion : allWalksEnd (n + 1) h = ⋃ k ∈ S, piece k := by
    ext s
    simp only [Set.mem_iUnion, piece, allWalksEnd, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hs, hlast⟩
      refine ⟨s (Fin.last n).castSucc, (hS _).mpr ?_, ⟨hs, hlast⟩, rfl⟩
      have hstep := hs.2 (Fin.last n)
      have hsucc : (Fin.last n).succ = Fin.last (n + 1) := rfl
      rw [hsucc, hlast] at hstep
      exact hstep
    · rintro ⟨_, _, hmem, _⟩
      exact hmem
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) piece := by
    intro k₁ _ k₂ _ hne
    exact Set.disjoint_left.mpr (fun s hs₁ hs₂ => hne (hs₁.2.symm.trans hs₂.2))
  have hfin : ∀ k ∈ S, (piece k).Finite :=
    fun k _ => (allWalksEnd_finite (n + 1) h).subset (fun _ hs => hs.1)
  have hcard_piece : ∀ k ∈ S, (piece k).ncard = U n k := by
    intro k hk
    have hstep_hk : |(h : ℤ) - (k : ℤ)| ≤ 1 := (hS k).mp hk
    refine Set.ncard_congr (fun (s : Fin (n + 2) → ℕ) _ (i : Fin (n + 1)) => s i.castSucc) ?_ ?_ ?_
    · intro s ⟨⟨⟨h0, hstep⟩, _⟩, hprev⟩
      refine ⟨⟨by simpa using h0, fun i => ?_⟩, hprev⟩
      simpa using hstep i.castSucc
    · intro s₁ s₂ ⟨⟨_, hlast₁⟩, _⟩ ⟨⟨_, hlast₂⟩, _⟩ hEq
      ext i
      induction i using Fin.lastCases with
      | last => rw [hlast₁, hlast₂]
      | cast j => exact congr_fun hEq j
    · intro t ⟨⟨ht0, htstep⟩, htlast⟩
      refine ⟨Fin.snoc t h, ⟨⟨⟨by simp [Fin.snoc, ht0], fun i => ?_⟩, by simp⟩, by simp [htlast]⟩,
        by ext i; simp⟩
      induction i using Fin.lastCases with
      | last =>
        have h1 : (Fin.last n).succ = Fin.last (n + 1) := rfl
        rw [h1, Fin.snoc_last, Fin.snoc_castSucc, htlast]
        exact hstep_hk
      | cast j =>
        have h1 : j.castSucc.succ = j.succ.castSucc := rfl
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact htstep j
  unfold U
  rw [hunion, ncard_biUnion_finset S piece hdisj hfin]
  exact Finset.sum_congr rfl hcard_piece

private lemma U_succ_zero (n : ℕ) : U (n + 1) 0 = U n 0 + U n 1 := by
  rw [allWalksEnd_succ_eq_biUnion n 0 ({0, 1} : Finset ℕ)
    (by intro k; simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]; omega)]
  simp

private lemma U_succ_succ (n h : ℕ) :
    U (n + 1) (h + 1) = U n h + U n (h + 1) + U n (h + 2) := by
  have hS : ∀ k : ℕ, k ∈ ({h, h + 1, h + 2} : Finset ℕ) ↔ |((h + 1 : ℕ) : ℤ) - (k : ℤ)| ≤ 1 := by
    intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, abs_le]
    omega
  rw [allWalksEnd_succ_eq_biUnion n (h + 1) {h, h + 1, h + 2} hS]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  ring

private noncomputable def P (n : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.X + Polynomial.X ^ 2) ^ n

private noncomputable def T (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ (n : ℤ) + k then (P n).coeff ((n : ℤ) + k).toNat else 0

private lemma T_zero (k : ℤ) : T 0 k = if k = 0 then 1 else 0 := by
  unfold T P
  simp only [Nat.cast_zero, zero_add, pow_zero, Polynomial.coeff_one]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · omega
  · rfl

private lemma T_eq_zero_of_gt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : T n k = 0 := by
  unfold T
  split_ifs with h
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg : (P n).natDegree ≤ 2 * n := by
      unfold P
      calc ((1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) ^ n).natDegree
          ≤ n * (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ n * 2 := by
            gcongr
            exact (Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_add_le _ _).trans (by simp))
              (by simp))
        _ = 2 * n := by ring
    omega
  · rfl

private lemma coeff_P_succ (n m : ℕ) :
    (P (n + 1)).coeff m =
      (P n).coeff m + (if 1 ≤ m then (P n).coeff (m - 1) else 0) +
        (if 2 ≤ m then (P n).coeff (m - 2) else 0) := by
  have hP : P (n + 1) = P n + P n * Polynomial.X + P n * Polynomial.X ^ 2 := by
    unfold P
    rw [pow_succ]
    ring
  rw [hP, Polynomial.coeff_add, Polynomial.coeff_add]
  congr 1
  · congr 1
    cases m with
    | zero => simp
    | succ m' => simp [Polynomial.coeff_mul_X]
  · rcases m with _ | _ | m'
    · simp
    · simp [Polynomial.coeff_mul_X_pow']
    · simp [Polynomial.coeff_mul_X_pow']

private lemma T_succ (n : ℕ) (k : ℤ) :
    T (n + 1) k = T n (k - 1) + T n k + T n (k + 1) := by
  unfold T
  by_cases h : 0 ≤ ((n + 1 : ℕ) : ℤ) + k
  · rw [if_pos h]
    rw [coeff_P_succ]
    set m := (((n + 1 : ℕ) : ℤ) + k).toNat
    have hm : (m : ℤ) = (n : ℤ) + 1 + k := by omega
    have h1 : (if 0 ≤ (n : ℤ) + (k - 1) then (P n).coeff ((n : ℤ) + (k - 1)).toNat else 0) =
        if 2 ≤ m then (P n).coeff (m - 2) else 0 := by
      split_ifs with ha hb
      · congr 1; omega
      · omega
      · omega
      · rfl
    have h2 : (if 0 ≤ (n : ℤ) + k then (P n).coeff ((n : ℤ) + k).toNat else 0) =
        if 1 ≤ m then (P n).coeff (m - 1) else 0 := by
      split_ifs with ha hb
      · congr 1; omega
      · omega
      · omega
      · rfl
    have h3 : (if 0 ≤ (n : ℤ) + (k + 1) then (P n).coeff ((n : ℤ) + (k + 1)).toNat else 0) =
        (P n).coeff m := by
      rw [if_pos (by omega)]
      congr 1; omega
    rw [h1, h2, h3]
    ring
  · rw [if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring

private lemma T_neg (n : ℕ) (k : ℤ) : T n (-k) = T n k := by
  induction n generalizing k with
  | zero =>
    rw [T_zero, T_zero]
    simp
  | succ n ih =>
    rw [T_succ, T_succ]
    have h1 : -k - 1 = -(k + 1) := by ring
    have h2 : -k + 1 = -(k - 1) := by ring
    rw [h1, h2, ih (k + 1), ih k, ih (k - 1)]
    ring

private lemma U_eq_T (n h : ℕ) :
    (U n h : ℤ) = T n ((h : ℤ) - 1) - T n ((h : ℤ) + 3) := by
  induction n generalizing h with
  | zero =>
    rw [U_zero, T_zero, T_zero]
    split_ifs <;> omega
  | succ n ih =>
    cases h with
    | zero =>
      rw [U_succ_zero, Nat.cast_add, ih 0, ih 1]
      rw [T_succ, T_succ]
      have hsym : T n (-2) = T n 2 := T_neg n 2
      norm_num
      linarith
    | succ h' =>
      rw [U_succ_succ, Nat.cast_add, Nat.cast_add, ih h', ih (h' + 1), ih (h' + 2)]
      rw [T_succ, T_succ]
      push_cast
      ring_nf

private lemma sum_telescope (f : ℕ → ℤ) (M : ℕ) :
    (∑ h ∈ Finset.range M, (f h - f (h + 4))) + ∑ h ∈ Finset.range 4, f (h + M) =
      ∑ h ∈ Finset.range 4, f h := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hshift : (∑ h ∈ Finset.range 4, f (h + (M + 1))) -
        (∑ h ∈ Finset.range 4, f (h + M)) = f (M + 4) - f M := by
      simp [Finset.sum_range_succ]
      ring
    linarith

private lemma allWalks_ncard_eq_T (n : ℕ) :
    ((allWalks n).ncard : ℤ) = T (n + 1) 1 + T n 1 := by
  rw [allWalks_ncard_eq_sum, Nat.cast_sum]
  have h1 : ∑ h ∈ Finset.range (n + 2), (U n h : ℤ) =
      ∑ h ∈ Finset.range (n + 2), (T n ((h : ℤ) - 1) - T n ((h : ℤ) + 3)) :=
    Finset.sum_congr rfl (fun h _ => U_eq_T n h)
  rw [h1]
  let f : ℕ → ℤ := fun h => T n ((h : ℤ) - 1)
  have htel := sum_telescope f (n + 2)
  have htail : ∑ h ∈ Finset.range 4, f (h + (n + 2)) = 0 := by
    apply Finset.sum_eq_zero
    intro h _
    exact T_eq_zero_of_gt (by omega)
  have hhead : ∑ h ∈ Finset.range 4, f h = T n (-1) + T n 0 + T n 1 + T n 2 := by
    simp only [f, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hmatch : (∑ h ∈ Finset.range (n + 2), (T n ((h : ℤ) - 1) - T n ((h : ℤ) + 3))) =
      ∑ h ∈ Finset.range (n + 2), (f h - f (h + 4)) := by
    apply Finset.sum_congr rfl
    intro h _
    simp only [f]
    push_cast
    ring_nf
  have hsym : T n (-1) = T n 1 := T_neg n 1
  have hsucc : T (n + 1) 1 = T n 0 + T n 1 + T n 2 := by
    simpa using T_succ n 1
  linarith

private lemma a_succ_eq_T (n : ℕ) : a (n + 1) = T (n + 2) 1 - T n 1 := by
  rw [a_succ_eq_sub, allWalks_ncard_eq_T (n + 1), allWalks_ncard_eq_T n]
  ring

private lemma T_ode (n : ℕ) :
    ((n : ℤ) + 2) * T (n + 1) 1 = ((n : ℤ) + 1) * (2 * T n 0 + T n 1) := by
  have hderiv : Polynomial.derivative (P (n + 1)) =
      Polynomial.C ((n : ℤ) + 1) * (P n + Polynomial.C 2 * (P n * Polynomial.X)) := by
    unfold P
    rw [Polynomial.derivative_pow]
    have hd : Polynomial.derivative (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ) =
        1 + Polynomial.C 2 * Polynomial.X := by
      simp [Polynomial.derivative_add, Polynomial.derivative_pow]
    rw [hd]
    have hnat : (Polynomial.C ((n + 1 : ℕ) : ℤ) : Polynomial ℤ) = Polynomial.C ((n : ℤ) + 1) := by
      push_cast; rfl
    simp only [Nat.add_sub_cancel, hnat]
    ring
  have hcoeff := congr_arg (fun p => p.coeff (n + 1)) hderiv
  rw [Polynomial.coeff_derivative, Polynomial.coeff_C_mul, Polynomial.coeff_add,
    Polynomial.coeff_C_mul, Polynomial.coeff_mul_X] at hcoeff
  have hT1 : T (n + 1) 1 = (P (n + 1)).coeff (n + 2) := by
    unfold T
    rw [if_pos (by omega)]
    congr 1
  have hT0 : T n 0 = (P n).coeff n := by
    unfold T
    rw [if_pos (by omega)]
    congr 1
  have hT1' : T n 1 = (P n).coeff (n + 1) := by
    unfold T
    rw [if_pos (by omega)]
    congr 1
  rw [hT1, hT0, hT1']
  push_cast at hcoeff
  linarith

private lemma T_one_rec (n : ℕ) :
    ((n : ℤ) + 1) * ((n : ℤ) + 3) * T (n + 2) 1 =
      ((n : ℤ) + 2) * (2 * (n : ℤ) + 3) * T (n + 1) 1 +
        3 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * T n 1 := by
  have h0 : T (n + 1) 0 = T n 0 + 2 * T n 1 := by
    have hs := T_succ n 0
    have hsym := T_neg n 1
    norm_num at hs
    linarith
  have h1 := T_ode n
  have h2 := T_ode (n + 1)
  push_cast at h2
  linear_combination ((n : ℤ) + 1) * h2 + 2 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * h0 -
    ((n : ℤ) + 2) * h1

private lemma T_one_small :
    T 0 1 = 0 ∧ T 1 1 = 1 ∧ T 2 1 = 2 ∧ T 3 1 = 6 ∧ T 4 1 = 16 := by
  have hT00 : T 0 0 = 1 := by rw [T_zero]; simp
  have hT01 : T 0 1 = 0 := by rw [T_zero]; simp
  have h10 := T_ode 0
  have hT11 : T 1 1 = 1 := by norm_num [hT00, hT01] at h10; linarith
  have hrec0 := T_one_rec 0
  have hT21 : T 2 1 = 2 := by norm_num [hT01, hT11] at hrec0; linarith
  have hrec1 := T_one_rec 1
  have hT31 : T 3 1 = 6 := by norm_num [hT11, hT21] at hrec1; linarith
  have hrec2 := T_one_rec 2
  have hT41 : T 4 1 = 16 := by norm_num [hT21, hT31] at hrec2; linarith
  exact ⟨hT01, hT11, hT21, hT31, hT41⟩

end OMA.S_oeis_a026135_proof

open OMA.S_oeis_a026135 OMA.S_oeis_a026135_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a026135.main := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have ha1 : a 1 = 2 := by rw [a_succ_eq_T 0]; linarith [T_one_small]
    have ha2 : a 2 = 5 := by rw [a_succ_eq_T 1]; linarith [T_one_small]
    have ha3 : a 3 = 14 := by rw [a_succ_eq_T 2]; linarith [T_one_small]
    norm_num [ha1, ha2, ha3]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 4 := ⟨n - 4, by omega⟩
    have ha4 : a (m + 4) = T (m + 5) 1 - T (m + 3) 1 := a_succ_eq_T (m + 3)
    have ha3 : a (m + 3) = T (m + 4) 1 - T (m + 2) 1 := a_succ_eq_T (m + 2)
    have ha2 : a (m + 2) = T (m + 3) 1 - T (m + 1) 1 := a_succ_eq_T (m + 1)
    have ha1 : a (m + 1) = T (m + 2) 1 - T m 1 := a_succ_eq_T m
    have hsub1 : m + 4 - 1 = m + 3 := by omega
    have hsub2 : m + 4 - 2 = m + 2 := by omega
    have hsub3 : m + 4 - 3 = m + 1 := by omega
    rw [hsub1, hsub2, hsub3, ha4, ha3, ha2, ha1]
    have hq : ∀ k : ℕ, (T (k + 2) 1 : ℚ) =
        (((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * (T (k + 1) 1 : ℚ) +
          3 * ((k : ℚ) + 1) * ((k : ℚ) + 2) * (T k 1 : ℚ)) /
          (((k : ℚ) + 1) * ((k : ℚ) + 3)) := by
      intro k
      have hk : ((k : ℚ) + 1) * ((k : ℚ) + 3) ≠ 0 := by positivity
      rw [eq_div_iff hk]
      have hrec := T_one_rec k
      exact_mod_cast (by linarith :
        (T (k + 2) 1 : ℤ) * (((k : ℤ) + 1) * ((k : ℤ) + 3)) =
          ((k : ℤ) + 2) * (2 * (k : ℤ) + 3) * T (k + 1) 1 +
            3 * ((k : ℤ) + 1) * ((k : ℤ) + 2) * T k 1)
    have hgoal : (((m + 4 : ℕ) : ℚ) + 2) * ((T (m + 5) 1 : ℚ) - (T (m + 3) 1 : ℚ)) +
        3 * (-((m + 4 : ℕ) : ℚ) - 1) * ((T (m + 4) 1 : ℚ) - (T (m + 2) 1 : ℚ)) +
        (-((m + 4 : ℕ) : ℚ) - 2) * ((T (m + 3) 1 : ℚ) - (T (m + 1) 1 : ℚ)) +
        3 * (((m + 4 : ℕ) : ℚ) - 3) * ((T (m + 2) 1 : ℚ) - (T m 1 : ℚ)) = 0 := by
      rw [hq (m + 3), hq (m + 2), hq (m + 1), hq m]
      push_cast
      field_simp
      ring
    exact_mod_cast hgoal
