import OMAStatements.S_mo_397494

/-!
# Proof of `mo-397494`: Symmetric-Group Counterexample to Measure Concentration

Self-contained proof (zero extra imports) of all five parts:
1. `posZero` is 1-Lipschitz under right multiplication by `IsAdjSwapProd`.
2. Odd-even transposition sort proves `ReachableIn n σ τ` via the 0-1 principle and the
   exact tropical (max-plus) recurrence `c_{t+1}(k) = max(c_t(k - 1), c_t(k + 1) - 1)`.
3. `σ = 1`, `τ = swap 0 (n - 1)` witness `diam(S_n, G_n) ≥ n - 1`.
4. Right-multiplying by `swap 0 j` gives a bijection between fibers of `posZero`, establishing
   exact uniformity and the uniform `1/4` anti-concentration bound for all `n ≥ 4`.
5. Direct extensionality proves the involution (length 2), commuting (length 4), and Coxeter
   braid (length 6) relators.
-/

namespace OMA.P_mo_397494

open OMA.S_mo_397494

/-! ### Part 1: 1-Lipschitz property of `posZero` -/

private lemma inv_eq_self_of_isAdjSwapProd {n : ℕ} {g : Equiv.Perm (Fin n)}
    (hg : IsAdjSwapProd g) (i : Fin n) : g⁻¹ i = g i := by
  have h := hg.1 (g⁻¹ i)
  have h1 : g (g⁻¹ i) = i := g.apply_symm_apply i
  rw [h1] at h
  exact h.symm

private lemma posZero_step {n : ℕ} (hn : 0 < n) (σ g : Equiv.Perm (Fin n))
    (hg : IsAdjSwapProd g) :
    posZero hn σ ≤ posZero hn (σ * g) + 1 ∧ posZero hn (σ * g) ≤ posZero hn σ + 1 := by
  unfold posZero
  rw [mul_inv_rev, Equiv.Perm.mul_apply, inv_eq_self_of_isAdjSwapProd hg]
  exact hg.2 (σ⁻¹ ⟨0, hn⟩)

private lemma posZero_lipschitz_list {n : ℕ} (hn : 0 < n) (w : List (Equiv.Perm (Fin n)))
    (hw : ∀ g ∈ w, IsAdjSwapProd g) (σ : Equiv.Perm (Fin n)) :
    posZero hn σ ≤ posZero hn (σ * w.prod) + w.length ∧
    posZero hn (σ * w.prod) ≤ posZero hn σ + w.length := by
  induction w generalizing σ with
  | nil =>
    simp
  | cons g ws ih =>
    have hg : IsAdjSwapProd g := hw g (List.mem_cons_self ..)
    have hws : ∀ x ∈ ws, IsAdjSwapProd x := fun x hx => hw x (List.mem_cons_of_mem g hx)
    have h1 := posZero_step hn σ g hg
    have h2 := ih hws (σ * g)
    rw [List.prod_cons, ← mul_assoc, List.length_cons]
    omega

private lemma part1_lipschitz (n : ℕ) (hn : 0 < n) (k : ℕ) (σ τ : Equiv.Perm (Fin n))
    (h : ReachableIn k σ τ) :
    posZero hn σ ≤ posZero hn τ + k ∧ posZero hn τ ≤ posZero hn σ + k := by
  rcases h with ⟨w, hlen, hw, hprod⟩
  rw [← hprod]
  have hlip := posZero_lipschitz_list hn w hw σ
  omega

/-! ### Part 2: Odd-even transposition sort (`diam ≤ n`) -/

private def oeGenFun {n : ℕ} (p : Bool) (π : Equiv.Perm (Fin n)) (i : Fin n) : Fin n :=
  if (i.1 % 2 == 1) == p then
    if h : i.1 + 1 < n then
      if (π ⟨i.1 + 1, h⟩).1 < (π i).1 then ⟨i.1 + 1, h⟩ else i
    else i
  else
    if h : 0 < i.1 then
      if (π i).1 < (π ⟨i.1 - 1, by omega⟩).1 then ⟨i.1 - 1, by omega⟩ else i
    else i

private lemma oeGenFun_involutive {n : ℕ} (p : Bool) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    oeGenFun p π (oeGenFun p π i) = i := by
  cases hp : ((i.1 % 2 == 1) == p)
  · by_cases h1 : 0 < i.1
    · by_cases h2 : (π i).1 < (π ⟨i.1 - 1, by omega⟩).1
      · have hstep : oeGenFun p π i = ⟨i.1 - 1, by omega⟩ := by
          unfold oeGenFun; simp [hp, h1, h2]
        rw [hstep]
        have hp1 : (((i.1 - 1) % 2 == 1) == p) = true := by
          cases p <;> simp_all <;> omega
        have hlt : i.1 - 1 + 1 < n := by omega
        have hadd : (⟨i.1 - 1 + 1, hlt⟩ : Fin n) = i := by ext; simp; omega
        unfold oeGenFun
        simp only [hp1, ↓reduceIte, hlt, ↓reduceDIte, hadd, h2]
      · have hstep : oeGenFun p π i = i := by
          unfold oeGenFun; simp [hp, h1, h2]
        rw [hstep, hstep]
    · have hstep : oeGenFun p π i = i := by
        unfold oeGenFun; simp [hp, h1]
      rw [hstep, hstep]
  · by_cases h1 : i.1 + 1 < n
    · by_cases h2 : (π ⟨i.1 + 1, h1⟩).1 < (π i).1
      · have hstep : oeGenFun p π i = ⟨i.1 + 1, h1⟩ := by
          unfold oeGenFun; simp [hp, h1, h2]
        rw [hstep]
        have hp1 : (((i.1 + 1) % 2 == 1) == p) = false := by
          cases p <;> simp_all <;> omega
        have hpos : 0 < i.1 + 1 := by omega
        have hsub : (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = i := by ext; simp
        unfold oeGenFun
        simp only [hp1, Bool.false_eq_true, ↓reduceIte, hpos, ↓reduceDIte, hsub, h2]
      · have hstep : oeGenFun p π i = i := by
          unfold oeGenFun; simp [hp, h1, h2]
        rw [hstep, hstep]
    · have hstep : oeGenFun p π i = i := by
        unfold oeGenFun; simp [hp, h1]
      rw [hstep, hstep]

private def oeGen {n : ℕ} (p : Bool) (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) where
  toFun := oeGenFun p π
  invFun := oeGenFun p π
  left_inv := oeGenFun_involutive p π
  right_inv := oeGenFun_involutive p π

private lemma oeGen_isAdjSwapProd {n : ℕ} (p : Bool) (π : Equiv.Perm (Fin n)) :
    IsAdjSwapProd (oeGen p π) := by
  refine ⟨oeGenFun_involutive p π, fun i => ?_⟩
  change i.1 ≤ (oeGenFun p π i).1 + 1 ∧ (oeGenFun p π i).1 ≤ i.1 + 1
  unfold oeGenFun
  split_ifs <;> simp <;> omega

private def oeBoolStep {n : ℕ} (p : Bool) (b : Fin n → Bool) (i : Fin n) : Bool :=
  if (i.1 % 2 == 1) == p then
    if h : i.1 + 1 < n then b i && b ⟨i.1 + 1, h⟩ else b i
  else
    if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ || b i else b i

private def thresh {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) (i : Fin n) : Bool :=
  decide (m ≤ (π i).1)

private lemma thresh_oeGen {n : ℕ} (m : ℕ) (p : Bool) (π : Equiv.Perm (Fin n)) :
    thresh m (π * oeGen p π) = oeBoolStep p (thresh m π) := by
  funext i
  change decide (m ≤ (π (oeGenFun p π i)).1) = oeBoolStep p (thresh m π) i
  unfold oeGenFun oeBoolStep thresh
  cases hp : ((i.1 % 2 == 1) == p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : 0 < i.1
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : (π i).1 < (π ⟨i.1 - 1, by omega⟩).1
      · simp only [h2, ↓reduceIte]
        by_cases hm1 : m ≤ (π ⟨i.1 - 1, by omega⟩).1
        · simp [hm1]
        · have hm2 : ¬(m ≤ (π i).1) := by omega
          simp [hm1, hm2]
      · simp only [h2, ↓reduceIte]
        by_cases hm1 : m ≤ (π i).1
        · simp [hm1]
        · have hm2 : ¬(m ≤ (π ⟨i.1 - 1, by omega⟩).1) := by omega
          simp [hm1, hm2]
    · simp only [h1, ↓reduceDIte]
  · simp only [↓reduceIte]
    by_cases h1 : i.1 + 1 < n
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : (π ⟨i.1 + 1, h1⟩).1 < (π i).1
      · simp only [h2, ↓reduceIte]
        by_cases hm1 : m ≤ (π ⟨i.1 + 1, h1⟩).1
        · have hm2 : m ≤ (π i).1 := by omega
          simp [hm1, hm2]
        · simp [hm1]
      · simp only [h2, ↓reduceIte]
        by_cases hm1 : m ≤ (π i).1
        · have hm2 : m ≤ (π ⟨i.1 + 1, h1⟩).1 := by omega
          simp [hm1, hm2]
        · simp [hm1]
    · simp only [h1, ↓reduceDIte]

private def prefCount {n : ℕ} (b : Fin n → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefCount b k + if h : k < n then (if b ⟨k, h⟩ then 1 else 0) else 0

private lemma prefCount_le_self {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    prefCount b k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold prefCount
    split_ifs <;> omega

private lemma prefCount_succ {n : ℕ} (b : Fin n → Bool) (k : ℕ) :
    prefCount b (k + 1) = prefCount b k + if h : k < n then (if b ⟨k, h⟩ then 1 else 0) else 0 :=
  rfl

private lemma prefCount_mono {n : ℕ} (b : Fin n → Bool) {a c : ℕ} (h : a ≤ c) :
    prefCount b a ≤ prefCount b c := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    rw [prefCount_succ]
    omega

private lemma prefCount_add_le {n : ℕ} (b : Fin n → Bool) {a c : ℕ} (h : a ≤ c) :
    prefCount b c ≤ prefCount b a + (c - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, prefCount_succ]
    split_ifs <;> omega

private lemma prefCount_oeBoolStep_even {n : ℕ} (p : Bool) (b : Fin n → Bool) :
    ∀ k : ℕ, k ≤ n → ((k % 2 == 1) == p) = true →
      prefCount (oeBoolStep p b) k = prefCount b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hkn hkp
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero =>
        -- k = 1, so p = true; position 0 is unpaired
        have hp : p = true := by simpa using hkp
        subst hp
        simp only [prefCount, oeBoolStep]
        have h0 : 0 < n := by omega
        simp [h0]
      | succ k'' =>
        -- k = k'' + 2; (k'', k'' + 1) is an active pair
        have hkp'' : ((k'' % 2 == 1) == p) = true := by
          cases p <;> simp_all <;> omega
        have hkp' : (((k'' + 1) % 2 == 1) == p) = false := by
          cases p <;> simp_all <;> omega
        have hprev := ih k'' (by omega) (by omega) hkp''
        have hlt1 : k'' < n := by omega
        have hlt2 : k'' + 1 < n := by omega
        have hpos : 0 < k'' + 1 := by omega
        simp only [prefCount, hlt1, hlt2, ↓reduceDIte, hprev]
        have hb1 : oeBoolStep p b ⟨k'', hlt1⟩ = (b ⟨k'', hlt1⟩ && b ⟨k'' + 1, hlt2⟩) := by
          unfold oeBoolStep
          simp [hkp'', hlt2]
        have hb2 : oeBoolStep p b ⟨k'' + 1, hlt2⟩ = (b ⟨k'', hlt1⟩ || b ⟨k'' + 1, hlt2⟩) := by
          unfold oeBoolStep
          simp [hkp', hpos]
        rw [hb1, hb2]
        cases b ⟨k'', hlt1⟩ <;> cases b ⟨k'' + 1, hlt2⟩ <;> simp

private lemma prefCount_oeBoolStep_total {n : ℕ} (p : Bool) (b : Fin n → Bool) :
    prefCount (oeBoolStep p b) n = prefCount b n := by
  by_cases hnp : ((n % 2 == 1) == p) = true
  · exact prefCount_oeBoolStep_even p b n (Nat.le_refl n) hnp
  · cases n with
    | zero => rfl
    | succ m =>
      have hmp : ((m % 2 == 1) == p) = true := by
        cases p <;> simp_all <;> omega
      have hprev := prefCount_oeBoolStep_even p b m (by omega) hmp
      simp only [prefCount, Nat.lt_succ_self, ↓reduceDIte, hprev]
      have hbm : oeBoolStep p b ⟨m, Nat.lt_succ_self m⟩ = b ⟨m, Nat.lt_succ_self m⟩ := by
        unfold oeBoolStep
        simp [hmp]
      rw [hbm]

private lemma prefCount_oeBoolStep_tropical {n : ℕ} (p : Bool) (b : Fin n → Bool)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (hkp : ((k % 2 == 1) == p) = false) :
    prefCount (oeBoolStep p b) k = max (prefCount b (k - 1)) (prefCount b (k + 1) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmp : ((m % 2 == 1) == p) = true := by
    cases p <;> simp_all <;> omega
  have hprev := prefCount_oeBoolStep_even p b m (by omega) hmp
  have hlt1 : m < n := by omega
  have hlt2 : m + 1 < n := by omega
  have hb1 : oeBoolStep p b ⟨m, hlt1⟩ = (b ⟨m, hlt1⟩ && b ⟨m + 1, hlt2⟩) := by
    unfold oeBoolStep
    simp [hmp, hlt2]
  simp only [Nat.add_sub_cancel, prefCount, hlt1, hlt2, ↓reduceDIte, hprev, hb1]
  cases b ⟨m, hlt1⟩ <;> cases b ⟨m + 1, hlt2⟩ <;> simp

private def oeBoolIter {n : ℕ} (b : Fin n → Bool) : ℕ → (Fin n → Bool)
  | 0 => b
  | t + 1 => oeBoolStep (decide (t % 2 = 1)) (oeBoolIter b t)

private lemma oeBoolIter_total {n : ℕ} (b : Fin n → Bool) (t : ℕ) :
    prefCount (oeBoolIter b t) n = prefCount b n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold oeBoolIter
    rw [prefCount_oeBoolStep_total, ih]

private lemma oeBoolIter_invariant {n : ℕ} (b : Fin n → Bool) :
    ∀ (t k : ℕ), k ≤ n →
      prefCount (oeBoolIter b t) k = 0 ∨
      prefCount (oeBoolIter b t) k + n = k + prefCount b n ∨
      2 * prefCount (oeBoolIter b t) k + t ≤
        k + prefCount b n + if (k % 2 == 1) != decide (t % 2 = 1) then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro k hkn
    dsimp only [oeBoolIter]
    right; right
    have h1 := prefCount_le_self b k
    have h2 := prefCount_mono b hkn
    omega
  | succ t ih =>
    intro k hkn
    change prefCount (oeBoolStep (decide (t % 2 = 1)) (oeBoolIter b t)) k = 0 ∨
      prefCount (oeBoolStep (decide (t % 2 = 1)) (oeBoolIter b t)) k + n = k + prefCount b n ∨
      2 * prefCount (oeBoolStep (decide (t % 2 = 1)) (oeBoolIter b t)) k + (t + 1) ≤
        k + prefCount b n + if (k % 2 == 1) != decide ((t + 1) % 2 = 1) then 1 else 0
    by_cases hk0 : k = 0
    · subst hk0; left; rfl
    · by_cases hkeq : k = n
      · subst hkeq; right; left
        rw [prefCount_oeBoolStep_total, oeBoolIter_total]; omega
      · have hkn_lt : k < n := by omega
        by_cases hkp : ((k % 2 == 1) == decide (t % 2 = 1)) = true
        · rw [prefCount_oeBoolStep_even _ _ k hkn hkp]
          have hprev := ih k hkn
          have hpar1 : ((k % 2 == 1) != decide (t % 2 = 1)) = false := by
            cases h1 : (k % 2 == 1) <;> cases h2 : decide (t % 2 = 1) <;> simp_all
          have hpar2 : ((k % 2 == 1) != decide ((t + 1) % 2 = 1)) = true := by
            have : decide ((t + 1) % 2 = 1) = !decide (t % 2 = 1) := by
              by_cases ht : t % 2 = 1 <;> simp [ht] <;> omega
            rw [this]
            cases h1 : (k % 2 == 1) <;> cases h2 : decide (t % 2 = 1) <;> simp_all
          simp only [hpar1, Bool.false_eq_true, ↓reduceIte] at hprev
          simp only [hpar2, ↓reduceIte]
          rcases hprev with h0 | h1 | h2
          · left; exact h0
          · right; left; exact h1
          · right; right; omega
        · have hkp_f : ((k % 2 == 1) == decide (t % 2 = 1)) = false := by
            cases h : ((k % 2 == 1) == decide (t % 2 = 1)) <;> simp_all
          rw [prefCount_oeBoolStep_tropical _ _ (by omega) hkn_lt hkp_f]
          have hL := ih (k - 1) (by omega)
          have hR := ih (k + 1) (by omega)
          have hparL : (((k - 1) % 2 == 1) != decide (t % 2 = 1)) = false := by
            by_cases hk : k % 2 = 1 <;> by_cases ht : t % 2 = 1 <;> simp_all <;> omega
          have hparR : (((k + 1) % 2 == 1) != decide (t % 2 = 1)) = false := by
            by_cases hk : k % 2 = 1 <;> by_cases ht : t % 2 = 1 <;> simp_all <;> omega
          simp only [hparL, Bool.false_eq_true, ↓reduceIte] at hL
          simp only [hparR, Bool.false_eq_true, ↓reduceIte] at hR
          have hlb := prefCount_add_le (oeBoolIter b t) (show k + 1 ≤ n by omega)
          rw [oeBoolIter_total] at hlb
          by_cases hmax : prefCount (oeBoolIter b t) (k - 1) ≥ prefCount (oeBoolIter b t) (k + 1) - 1
          · rw [Nat.max_eq_left hmax]
            rcases hL with h0 | h1 | h2
            · left; exact h0
            · omega
            · right; right; omega
          · rw [Nat.max_eq_right (by omega)]
            by_cases hcz : prefCount (oeBoolIter b t) (k + 1) = 0
            · left; omega
            · rcases hR with h0 | h1 | h2
              · left; omega
              · right; left; omega
              · right; right; omega

private lemma oeBoolIter_sorted {n : ℕ} (b : Fin n → Bool) (i j : Fin n)
    (hij : i ≤ j) (hi : oeBoolIter b n i = true) : oeBoolIter b n j = true := by
  have hinv := oeBoolIter_invariant b n (i.1 + 1) (by omega)
  have hpos : 1 ≤ prefCount (oeBoolIter b n) (i.1 + 1) := by
    unfold prefCount
    simp [i.2, hi]
  have hlb := prefCount_add_le (oeBoolIter b n) (show i.1 + 1 ≤ n by omega)
  rw [oeBoolIter_total] at hlb
  have hfull : prefCount (oeBoolIter b n) (i.1 + 1) + n = (i.1 + 1) + prefCount b n := by
    rcases hinv with h0 | h1 | h2
    · omega
    · exact h1
    · split_ifs at h2 <;> omega
  by_cases heq : i = j
  · subst heq; exact hi
  · have hlt : i.1 + 1 ≤ j.1 := by omega
    have h1 := prefCount_add_le (oeBoolIter b n) hlt
    have h2 := prefCount_add_le (oeBoolIter b n) (show j.1 + 1 ≤ n by omega)
    rw [oeBoolIter_total] at h2
    have hstep : prefCount (oeBoolIter b n) (j.1 + 1) =
        prefCount (oeBoolIter b n) j.1 + if oeBoolIter b n j then 1 else 0 := by
      rw [prefCount]
      simp [j.2]
    by_cases hj : oeBoolIter b n j = true
    · exact hj
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at hstep
      omega

private def oeSortWord {n : ℕ} : ℕ → Equiv.Perm (Fin n) → List (Equiv.Perm (Fin n)) × Equiv.Perm (Fin n)
  | 0, π => ([], π)
  | t + 1, π =>
    let res := oeSortWord t π
    let g := oeGen (decide (t % 2 = 1)) res.2
    (res.1 ++ [g], res.2 * g)

private lemma oeSortWord_spec {n : ℕ} (t : ℕ) (π : Equiv.Perm (Fin n)) :
    (oeSortWord t π).1.length = t ∧
    (∀ g ∈ (oeSortWord t π).1, IsAdjSwapProd g) ∧
    π * (oeSortWord t π).1.prod = (oeSortWord t π).2 ∧
    (∀ m : ℕ, thresh m (oeSortWord t π).2 = oeBoolIter (thresh m π) t) := by
  induction t with
  | zero =>
    refine ⟨rfl, ?_, mul_one π, fun _ => rfl⟩
    intro _ h
    cases h
  | succ t ih =>
    rcases ih with ⟨hlen, hmem, hprod, hth⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [oeSortWord, hlen]
    · intro g hg
      simp only [oeSortWord, List.mem_append, List.mem_singleton] at hg
      rcases hg with h1 | rfl
      · exact hmem g h1
      · exact oeGen_isAdjSwapProd _ _
    · simp only [oeSortWord, List.prod_append, List.prod_singleton, ← mul_assoc, hprod]
    · intro m
      change thresh m ((oeSortWord t π).2 * oeGen (decide (t % 2 = 1)) (oeSortWord t π).2) =
        oeBoolStep (decide (t % 2 = 1)) (oeBoolIter (thresh m π) t)
      rw [thresh_oeGen, hth m]

private lemma perm_eq_one_of_mono {n : ℕ} (π : Equiv.Perm (Fin n))
    (hmono : ∀ i j : Fin n, i ≤ j → (π i).1 ≤ (π j).1) : π = 1 := by
  have hstrict : ∀ i j : Fin n, i < j → (π i).1 < (π j).1 := by
    intro i j hij
    have hle := hmono i j (le_of_lt hij)
    have hne : π i ≠ π j := fun h => ne_of_lt hij (π.injective h)
    have hval : (π i).1 ≠ (π j).1 := fun h => hne (Fin.ext h)
    omega
  have hge : ∀ k : ℕ, ∀ hk : k < n, k ≤ (π ⟨k, hk⟩).1 := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hstrict ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.lt_def])
      omega
  have hle : ∀ k : ℕ, ∀ hk : k < n, (π ⟨k, hk⟩).1 ≤ k := by
    intro k
    have hdown : ∀ d : ℕ, ∀ k : ℕ, k + d = n - 1 → ∀ hk : k < n, (π ⟨k, hk⟩).1 ≤ k := by
      intro d
      induction d with
      | zero =>
        intro k hkd hk
        have : (π ⟨k, hk⟩).1 < n := (π ⟨k, hk⟩).2
        omega
      | succ d ih =>
        intro k hkd hk
        have h1 := ih (k + 1) (by omega) (by omega)
        have h2 := hstrict ⟨k, hk⟩ ⟨k + 1, by omega⟩ (by simp [Fin.lt_def])
        omega
    intro hk
    exact hdown (n - 1 - k) k (by omega) hk
  ext i
  exact le_antisymm (hle i.1 i.2) (hge i.1 i.2)

private lemma part2_diameter_upper (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    ReachableIn n σ τ := by
  let π := τ⁻¹ * σ
  have hspec := oeSortWord_spec n π
  rcases hspec with ⟨hlen, hmem, hprod, hth⟩
  have hmono : ∀ i j : Fin n, i ≤ j → ((oeSortWord n π).2 i).1 ≤ ((oeSortWord n π).2 j).1 := by
    intro i j hij
    have hbi : oeBoolIter (thresh ((oeSortWord n π).2 i).1 π) n i = true := by
      rw [← hth ((oeSortWord n π).2 i).1]
      simp [thresh]
    have hbj := oeBoolIter_sorted (thresh ((oeSortWord n π).2 i).1 π) i j hij hbi
    rw [← hth ((oeSortWord n π).2 i).1] at hbj
    simpa [thresh] using hbj
  have hone : (oeSortWord n π).2 = 1 := perm_eq_one_of_mono _ hmono
  refine ⟨(oeSortWord n π).1, le_of_eq hlen, hmem, ?_⟩
  have h1 : (τ⁻¹ * σ) * (oeSortWord n π).1.prod = 1 := by
    rw [hprod, hone]
  calc
    σ * (oeSortWord n π).1.prod = τ * (τ⁻¹ * (σ * (oeSortWord n π).1.prod)) := by
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = τ * ((τ⁻¹ * σ) * (oeSortWord n π).1.prod) := by rw [mul_assoc]
    _ = τ * 1 := by rw [h1]
    _ = τ := mul_one τ

/-! ### Part 3: Sharp diameter lower bound (`diam ≥ n - 1`) -/

private lemma part3_diameter_lower (n : ℕ) (hn : 0 < n) :
    ∃ σ τ : Equiv.Perm (Fin n), ∀ k : ℕ, ReachableIn k σ τ → n - 1 ≤ k := by
  let σ : Equiv.Perm (Fin n) := 1
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn (by decide)⟩
  refine ⟨σ, τ, fun k hk => ?_⟩
  have hlip := part1_lipschitz n hn k σ τ hk
  have hσ : posZero hn σ = 0 := rfl
  have hτ : posZero hn τ = n - 1 := by
    change (τ⁻¹ ⟨0, hn⟩).1 = n - 1
    have hinv : τ⁻¹ = τ := Equiv.symm_swap _ _
    rw [hinv]
    simp [τ]
  omega

/-! ### Part 4: Uniform distribution and non-concentration (non-Levy) -/

private lemma fiber_card_eq {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = 0)).card := by
  refine Finset.card_bij (fun σ _ => σ * Equiv.swap ⟨0, hn⟩ j) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    unfold posZero at hσ ⊢
    have hinv : (Equiv.swap ⟨0, hn⟩ j)⁻¹ = Equiv.swap ⟨0, hn⟩ j := Equiv.symm_swap _ _
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hinv]
    have hval : σ⁻¹ ⟨0, hn⟩ = j := Fin.ext hσ
    rw [hval, Equiv.swap_apply_right]
  · intro σ₁ _ σ₂ _ heq
    exact mul_right_cancel heq
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ * Equiv.swap ⟨0, hn⟩ j, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold posZero at hτ ⊢
      have hinv : (Equiv.swap ⟨0, hn⟩ j)⁻¹ = Equiv.swap ⟨0, hn⟩ j := Equiv.symm_swap _ _
      rw [mul_inv_rev, Equiv.Perm.mul_apply, hinv]
      have hval : τ⁻¹ ⟨0, hn⟩ = ⟨0, hn⟩ := Fin.ext hτ
      rw [hval, Equiv.swap_apply_left]
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma part4_uniform (n : ℕ) (hn : 0 < n) (j : Fin n) :
    n * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => posZero hn σ = j.1)).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
  let F : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun k => Finset.univ.filter (fun σ => posZero hn σ = k.1)
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin n))) = Finset.univ.biUnion F := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff, F]
    exact ⟨σ⁻¹ ⟨0, hn⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) F := by
    intro a _ b _ hab
    change Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro σ hσa hσb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hσa hσb
    exact hab (Fin.ext (hσa.symm.trans hσb))
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = ∑ k : Fin n, (F k).card := by
    rw [← Finset.card_univ, huniv, Finset.card_biUnion]
    intro a _ b _ hab
    exact hdisj (Set.mem_univ a) (Set.mem_univ b) hab
  rw [hcard]
  have hconst : ∀ k : Fin n, (F k).card = (F j).card := fun k => by
    rw [fiber_card_eq hn k, fiber_card_eq hn j]
  simp [hconst, F]

private lemma part4_non_concentration (n : ℕ) (hn : 4 ≤ n) (m : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) ≤
      4 * (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        m + n / 4 < posZero (Nat.lt_of_lt_of_le (by decide) hn) σ ∨
        posZero (Nat.lt_of_lt_of_le (by decide) hn) σ + n / 4 < m)).card := by
  have hn0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  let F : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun k => Finset.univ.filter (fun σ => posZero hn0 σ = k.1)
  let FarIdx : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => m + n / 4 < k.1 ∨ k.1 + n / 4 < m)
  let NearIdx : Finset (Fin n) :=
    Finset.univ.filter (fun k : Fin n => ¬(m + n / 4 < k.1 ∨ k.1 + n / 4 < m))
  let Far : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
      m + n / 4 < posZero hn0 σ ∨ posZero hn0 σ + n / 4 < m)
  have hFarEq : Far = FarIdx.biUnion F := by
    ext σ
    simp only [Far, FarIdx, F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro h
      exact ⟨σ⁻¹ ⟨0, hn0⟩, h, rfl⟩
    · rintro ⟨k, hk, hpos⟩
      rw [hpos]
      exact hk
  have hFarCard : Far.card = FarIdx.card * (F ⟨0, hn0⟩).card := by
    rw [hFarEq, Finset.card_biUnion]
    · have hconst : ∀ k ∈ FarIdx, (F k).card = (F ⟨0, hn0⟩).card := fun k _ => fiber_card_eq hn0 k
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    · intro a _ b _ hab
      change Disjoint (F a) (F b)
      rw [Finset.disjoint_left]
      intro σ hσa hσb
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hσa hσb
      exact hab (Fin.ext (hσa.symm.trans hσb))
  have hNearLe : NearIdx.card ≤ 2 * (n / 4) + 1 := by
    have hsub : NearIdx.card ≤ (Finset.Icc (m - n / 4) (m + n / 4)).card := by
      refine Finset.card_le_card_of_injOn (fun k : Fin n => k.1) ?_ ?_
      · intro k hk
        simp only [Finset.mem_coe, NearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro a _ b _ hab
        exact Fin.ext hab
    rw [Nat.card_Icc] at hsub
    omega
  have hSumIdx : FarIdx.card + NearIdx.card = n := by
    have hdisj : Disjoint FarIdx NearIdx := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [FarIdx, NearIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
      exact hk2 hk1
    have hunion : FarIdx ∪ NearIdx = Finset.univ := by
      ext k
      simp only [FarIdx, NearIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hFarIdxGe : n ≤ 4 * FarIdx.card := by omega
  have hU := part4_uniform n hn0 ⟨0, hn0⟩
  have hmul : n * Fintype.card (Equiv.Perm (Fin n)) ≤ n * (4 * Far.card) := by
    calc
      n * Fintype.card (Equiv.Perm (Fin n))
          ≤ (4 * FarIdx.card) * Fintype.card (Equiv.Perm (Fin n)) :=
            Nat.mul_le_mul_right _ hFarIdxGe
      _ = 4 * FarIdx.card * (n * (F ⟨0, hn0⟩).card) := by rw [← hU]
      _ = n * (4 * (FarIdx.card * (F ⟨0, hn0⟩).card)) := by
            rw [Nat.mul_assoc 4 FarIdx.card, Nat.mul_left_comm 4,
              Nat.mul_left_comm FarIdx.card, ← Nat.mul_assoc]
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = n * (4 * Far.card) := by rw [← hFarCard]
  exact Nat.le_of_mul_le_mul_left hmul hn0

/-! ### Part 5: Bounded-length presentation relators (`≤ 6`) -/

private lemma part5_involution (n : ℕ) (g : Equiv.Perm (Fin n)) (hg : IsAdjSwapProd g) :
    g * g = 1 := by
  ext i
  exact congrArg Fin.val (hg.1 i)

private lemma part5_adjSwap_mem (n i : ℕ) (h1 : i + 1 < n) :
    IsAdjSwapProd (adjSwap i h1) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · exact Equiv.swap_apply_self _ _ x
  · unfold adjSwap
    by_cases hx1 : x = ⟨i, Nat.lt_of_succ_lt h1⟩
    · subst hx1; simp; omega
    · by_cases hx2 : x = ⟨i + 1, h1⟩
      · subst hx2; simp; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]; omega

private lemma part5_braid (n i : ℕ) (h1 : i + 1 < n) (h2 : i + 2 < n) :
    (adjSwap i h1 * adjSwap (i + 1) h2) ^ 3 = 1 := by
  let a : Fin n := ⟨i, Nat.lt_of_succ_lt h1⟩
  let b : Fin n := ⟨i + 1, h1⟩
  let c : Fin n := ⟨i + 2, h2⟩
  let f : Equiv.Perm (Fin n) := adjSwap i h1 * adjSwap (i + 1) h2
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hfa : f a = b := by
    change adjSwap i h1 (adjSwap (i + 1) h2 a) = b
    have hstep : adjSwap (i + 1) h2 a = a := Equiv.swap_apply_of_ne_of_ne hab hac
    rw [hstep]
    exact Equiv.swap_apply_left a b
  have hfb : f b = c := by
    change adjSwap i h1 (adjSwap (i + 1) h2 b) = c
    have hstep : adjSwap (i + 1) h2 b = c := Equiv.swap_apply_left b c
    rw [hstep]
    exact Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hfc : f c = a := by
    change adjSwap i h1 (adjSwap (i + 1) h2 c) = a
    have hstep : adjSwap (i + 1) h2 c = b := Equiv.swap_apply_right b c
    rw [hstep]
    exact Equiv.swap_apply_right a b
  have hpow : f ^ 3 = f * f * f := by rw [pow_succ, pow_two]
  change f ^ 3 = 1
  rw [hpow]
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hxa : x = a
  · subst hxa; rw [hfa, hfb, hfc]
  · by_cases hxb : x = b
    · subst hxb; rw [hfb, hfc, hfa]
    · by_cases hxc : x = c
      · subst hxc; rw [hfc, hfa, hfb]
      · have hfx : f x = x := by
          change Equiv.swap a b (Equiv.swap b c x) = x
          rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        rw [hfx, hfx, hfx]

private lemma part5_commute (n i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 2 ≤ j) :
    (adjSwap i hi * adjSwap j hj) ^ 2 = 1 := by
  ext x
  rw [pow_two]
  simp only [adjSwap, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.swap_apply_def]
  have h02 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h03 : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h12 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have h13 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨j + 1, hj⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  by_cases hx0 : x = ⟨i, Nat.lt_of_succ_lt hi⟩
  · subst hx0; simp [h02, h03, h12, h13]
  · by_cases hx1 : x = ⟨i + 1, hi⟩
    · subst hx1; simp [h02, h03, h12, h13, Fin.ext_iff]
    · by_cases hx2 : x = ⟨j, Nat.lt_of_succ_lt hj⟩
      · subst hx2; simp [h02.symm, h03.symm, h12.symm, h13.symm, Fin.ext_iff]
      · by_cases hx3 : x = ⟨j + 1, hj⟩
        · subst hx3; simp [h02.symm, h03.symm, h12.symm, h13.symm, Fin.ext_iff]
        · simp [hx0, hx1, hx2, hx3]

end OMA.P_mo_397494

theorem OMA.solution : type_of% @OMA.S_mo_397494.main :=
  ⟨OMA.P_mo_397494.part1_lipschitz,
   OMA.P_mo_397494.part2_diameter_upper,
   OMA.P_mo_397494.part3_diameter_lower,
   ⟨OMA.P_mo_397494.part4_uniform, OMA.P_mo_397494.part4_non_concentration⟩,
   ⟨OMA.P_mo_397494.part5_involution,
    fun n i h1 h2 => ⟨OMA.P_mo_397494.part5_adjSwap_mem n i h1,
      OMA.P_mo_397494.part5_braid n i h1 h2⟩,
    OMA.P_mo_397494.part5_commute⟩⟩
