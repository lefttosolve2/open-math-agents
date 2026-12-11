import OMAStatements.S_mo_272620

/-!
# Proof of MathOverflow 272620

Complete proof (zero extra imports) of all five parts of
`OMA.S_mo_272620.main`:
1. Validity preservation and involutivity of Fock--Goncharov seed mutation `mu_k`, and validity
   of every word seed `J(D)`.
2. Commutation invariance `J(A ++ [eta, gamma] ++ B) = J(A ++ [gamma, eta] ++ B)` from
   `C_{eta, gamma} = 0`.
3. Explicit braid mutation isomorphism
   `mu_{(gamma, 1)} J(gamma Delta eta gamma Delta gamma) ~= J(Delta gamma Delta eta Delta gamma)`.
4. Explicit exchange matrix values of `mu_{(Delta, 1)} J(gamma Delta eta gamma Delta gamma)`.
5. General non-realizability theorem: for every signed word `D` of arbitrary length in `WordA3`,
   `mu_{(Delta, 1)} J(gamma Delta eta gamma Delta gamma)` is not isomorphic to `J(D)`, proved
   via the exact odd-parity invariant of `2 * eps(D)`, same-root adjacency, and orthogonality
   of `gamma` and `eta`.
-/

namespace OMA.S_mo_272620.Proof

open OMA.S_mo_272620

/-! ### Part 1a: General validity and involutivity of Fock--Goncharov seed mutation -/

private lemma int_max_zero_eq_left (x : ℤ) (hx : x ≤ 0) : max (0 : ℤ) x = 0 := by
  change (if (0 : ℤ) ≤ x then x else 0) = 0
  split <;> omega

private lemma int_max_zero_eq_right (x : ℤ) (hx : 0 ≤ x) : max (0 : ℤ) x = x := by
  change (if (0 : ℤ) ≤ x then x else 0) = x
  split <;> omega

private lemma even_half_mul_comm (a b : ℤ) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    a / 2 * b = b / 2 * a := by
  have ha2 : a = 2 * (a / 2) := by omega
  have hb2 : b = 2 * (b / 2) := by omega
  have h1 : a / 2 * (2 * (b / 2)) = b / 2 * (2 * (a / 2)) := by
    rw [← Int.mul_assoc, Int.mul_comm (a / 2) 2, Int.mul_comm (2 * (a / 2)) (b / 2)]
  conv_lhs => rw [hb2]
  conv_rhs => rw [ha2]
  exact h1

private lemma mutateEps2_skew {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (hS : ValidSeed S) (hk : S.isFrozen k = false) (u v : V) :
    mutateEps2 S k u v = -mutateEps2 S k v u := by
  have hskew := hS.1
  have hint := hS.2
  unfold mutateEps2
  by_cases huv : u = k ∨ v = k
  · have hvu : v = k ∨ u = k := huv.symm
    rw [if_pos huv, if_pos hvu, hskew u v]
  · have hvu : ¬(v = k ∨ u = k) := fun h => huv h.symm
    rw [if_neg huv, if_neg hvu]
    have ha : S.eps2 u k % 2 = 0 := hint u k hk
    have hb : S.eps2 v k % 2 = 0 := hint v k hk
    have hku : S.eps2 k u = -S.eps2 u k := hskew k u
    have hkv : S.eps2 k v = -S.eps2 v k := hskew k v
    have huv_skew : S.eps2 u v = -S.eps2 v u := hskew u v
    rw [hkv, hku]
    generalize S.eps2 u k = a at ha ⊢
    generalize S.eps2 v k = b at hb ⊢
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · rw [if_pos ha0, if_pos hb0,
          int_max_zero_eq_left (-b) (by omega), int_max_zero_eq_left (-a) (by omega)]
      omega
    · rw [if_pos ha0, if_neg hb0,
          int_max_zero_eq_right (-b) (by omega), int_max_zero_eq_right (-(-a)) (by omega),
          Int.neg_neg]
      have hmul : a / 2 * -b = -(b / 2 * a) := by
        rw [Int.mul_neg, even_half_mul_comm a b ha hb]
      omega
    · rw [if_neg ha0, if_pos hb0,
          int_max_zero_eq_right (-(-b)) (by omega), int_max_zero_eq_right (-a) (by omega),
          Int.neg_neg]
      have hmul : a / 2 * b = -(b / 2 * -a) := by
        rw [Int.mul_neg, Int.neg_neg, even_half_mul_comm a b ha hb]
      omega
    · rw [if_neg ha0, if_neg hb0,
          int_max_zero_eq_left (-(-b)) (by omega), int_max_zero_eq_left (-(-a)) (by omega)]
      omega

private lemma mutateEps2_even {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (hS : ValidSeed S) (u j : V) (hj : S.isFrozen j = false) :
    mutateEps2 S k u j % 2 = 0 := by
  have hint := hS.2
  unfold mutateEps2
  by_cases huj : u = k ∨ j = k
  · rw [if_pos huj]
    have h0 : S.eps2 u j % 2 = 0 := hint u j hj
    omega
  · rw [if_neg huj]
    have h1 : S.eps2 u j % 2 = 0 := hint u j hj
    have h2 : S.eps2 k j % 2 = 0 := hint k j hj
    split
    · have hm : max (0 : ℤ) (S.eps2 k j) % 2 = 0 := by
        by_cases hkj : 0 ≤ S.eps2 k j
        · rw [int_max_zero_eq_right _ hkj]; exact h2
        · rw [int_max_zero_eq_left _ (by omega)]; rfl
      have hmul : (S.eps2 u k / 2 * max 0 (S.eps2 k j)) % 2 = 0 := by
        rw [Int.mul_emod, hm, Int.mul_zero, Int.zero_emod]
      omega
    · have hm : max (0 : ℤ) (-S.eps2 k j) % 2 = 0 := by
        by_cases hkj : 0 ≤ -S.eps2 k j
        · rw [int_max_zero_eq_right _ hkj]; omega
        · rw [int_max_zero_eq_left _ (by omega)]; rfl
      have hmul : (S.eps2 u k / 2 * max 0 (-S.eps2 k j)) % 2 = 0 := by
        rw [Int.mul_emod, hm, Int.mul_zero, Int.zero_emod]
      omega

private lemma mutateEps2_invol {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (hS : ValidSeed S) (hk : S.isFrozen k = false) (u v : V) :
    mutateEps2 (mutateSeed S k) k u v = S.eps2 u v := by
  unfold mutateEps2
  by_cases huv : u = k ∨ v = k
  · rw [if_pos huv]
    change -mutateEps2 S k u v = S.eps2 u v
    unfold mutateEps2
    rw [if_pos huv]
    omega
  · rw [if_neg huv]
    have h1 : (mutateSeed S k).eps2 u k = -S.eps2 u k := by
      change mutateEps2 S k u k = -S.eps2 u k
      unfold mutateEps2
      rw [if_pos (Or.inr rfl)]
    have h2 : (mutateSeed S k).eps2 k v = -S.eps2 k v := by
      change mutateEps2 S k k v = -S.eps2 k v
      unfold mutateEps2
      rw [if_pos (Or.inl rfl)]
    have h3 : (mutateSeed S k).eps2 u v =
        if 0 ≤ S.eps2 u k then
          S.eps2 u v + (S.eps2 u k / 2) * max 0 (S.eps2 k v)
        else
          S.eps2 u v + (S.eps2 u k / 2) * max 0 (-S.eps2 k v) := by
      change mutateEps2 S k u v = _
      unfold mutateEps2
      rw [if_neg huv]
    have ha : S.eps2 u k % 2 = 0 := hS.2 u k hk
    rw [h1, h2, h3]
    generalize S.eps2 u k = a at ha ⊢
    generalize S.eps2 k v = b
    have hneg_div : (-a) / 2 = -(a / 2) := by omega
    by_cases ha0 : a = 0
    · subst ha0
      simp only [Int.neg_zero, Int.le_refl, ↓reduceIte, Int.zero_ediv, Int.zero_mul, Int.add_zero]
    · by_cases hap : 0 ≤ a
      · have hna : ¬(0 ≤ -a) := by omega
        rw [if_neg hna, if_pos hap, hneg_div, Int.neg_neg, Int.neg_mul]
        omega
      · have hna : 0 ≤ -a := by omega
        rw [if_pos hna, if_neg hap, hneg_div, Int.neg_mul]
        omega

private lemma part1a {V : Type} [DecidableEq V] (S : Seed V) (k : V)
    (hS : ValidSeed S) (hk : S.isFrozen k = false) :
    ValidSeed (mutateSeed S k) ∧ mutateSeed (mutateSeed S k) k = S := by
  refine ⟨⟨mutateEps2_skew S k hS hk, fun u j hj => mutateEps2_even S k hS u j hj⟩, ?_⟩
  cases S with
  | mk isF e =>
    change Seed.mk isF (mutateEps2 (mutateSeed ⟨isF, e⟩ k) k) = Seed.mk isF e
    congr 1
    funext u v
    exact mutateEps2_invol ⟨isF, e⟩ k hS hk u v

/-! ### Snoc induction and fundamental properties of `rootCount`, `elemEps2`, `wordEps2` -/

private lemma list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ l x, P l → P (l ++ [x])) (L : List α) : P L := by
  have hrev : ∀ R : List α, P R.reverse := by
    intro R
    induction R with
    | nil => exact hnil
    | cons x xs ih =>
      rw [List.reverse_cons]
      exact hsnoc xs.reverse x ih
  have h := hrev L.reverse
  rw [List.reverse_reverse] at h
  exact h

private lemma rootCount_append (A B : WordA3) (r : RootA3) :
    rootCount (A ++ B) r = rootCount A r + rootCount B r := by
  induction A with
  | nil => simp [rootCount]
  | cons hd tl ih =>
    rcases hd with ⟨a, s⟩
    simp only [List.cons_append, rootCount, ih]
    omega

private lemma rootCount_singleton (r a : RootA3) (s : Bool) :
    rootCount [(r, s)] a = if r = a then 1 else 0 := by
  simp [rootCount]

private lemma wordEps2Aux_append (A B : WordA3) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    wordEps2Aux (A ++ B) cur u v =
      wordEps2Aux A cur u v + wordEps2Aux B (fun a => cur a + rootCount A a) u v := by
  induction A generalizing cur with
  | nil =>
    simp [wordEps2Aux, rootCount]
  | cons hd tl ih =>
    rcases hd with ⟨r, s⟩
    simp only [List.cons_append, wordEps2Aux]
    rw [ih (bumpCount cur r)]
    have hfun : (fun a => bumpCount cur r a + rootCount tl a) =
        (fun a => cur a + rootCount ((r, s) :: tl) a) := by
      funext a
      simp only [bumpCount, rootCount]
      by_cases h : a = r
      · subst h; simp only [↓reduceIte]; omega
      · have h' : r ≠ a := fun heq => h heq.symm
        simp only [h, h', ↓reduceIte]; omega
    rw [hfun]
    omega

private lemma wordEps2_snoc (D : WordA3) (r : RootA3) (s : Bool) (u v : RootA3 × ℕ) :
    wordEps2 (D ++ [(r, s)]) u v =
      wordEps2 D u v + elemEps2 r s (rootCount D) u v := by
  unfold wordEps2
  rw [wordEps2Aux_append]
  have hcur : (fun a => (0 : ℕ) + rootCount D a) = rootCount D := by
    funext a; simp
  rw [hcur]
  simp [wordEps2Aux]

private lemma elemEps2_skew (r : RootA3) (s : Bool) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    elemEps2 r s cur u v = -elemEps2 r s cur v u := by
  unfold elemEps2
  by_cases hu0 : u = (r, cur r)
  · subst hu0
    have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
    by_cases hv1 : v = (r, cur r + 1)
    · subst hv1; simp [h01, h01.symm]; omega
    · by_cases hv0 : v = (r, cur r)
      · subst hv0; simp [h01]
      · by_cases hvr : v.1 ≠ r ∧ v.2 = cur v.1
        · simp [hv1, hv0, h01, hvr]
        · simp [hv1, hv0, h01, hvr]
  · by_cases hu1 : u = (r, cur r + 1)
    · subst hu1
      have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
      by_cases hv0 : v = (r, cur r)
      · subst hv0; simp [h01, h01.symm]; omega
      · by_cases hv1 : v = (r, cur r + 1)
        · subst hv1; simp [h01.symm]
        · by_cases hvr : v.1 ≠ r ∧ v.2 = cur v.1
          · simp [hv0, hv1, h01.symm, hvr]
          · simp [hv0, hv1, h01.symm, hvr]
    · by_cases hv0 : v = (r, cur r)
      · subst hv0
        have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
        by_cases hur : u.1 ≠ r ∧ u.2 = cur u.1
        · simp [hu0, hu1, h01, hur]
        · simp [hu0, hu1, h01, hur]
      · by_cases hv1 : v = (r, cur r + 1)
        · subst hv1
          have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
          by_cases hur : u.1 ≠ r ∧ u.2 = cur u.1
          · simp [hu0, hu1, h01.symm, hur]
          · simp [hu0, hu1, h01.symm, hur]
        · simp [hu0, hu1, hv0, hv1]

private lemma wordEps2_skew (D : WordA3) (u v : RootA3 × ℕ) :
    wordEps2 D u v = -wordEps2 D v u := by
  refine list_snoc_ind (P := fun W => wordEps2 W u v = -wordEps2 W v u) ?_ ?_ D
  · simp [wordEps2, wordEps2Aux]
  · intro tl hd ih
    rcases hd with ⟨r, s⟩
    rw [wordEps2_snoc, wordEps2_snoc, ih, elemEps2_skew r s (rootCount tl) u v]
    omega

/-! ### Exact Odd-Parity Invariant of `2 * eps(D)` -/

private def isAdjA3 : RootA3 → RootA3 → Bool
  | .gamma, .delta => true
  | .delta, .gamma => true
  | .delta, .eta   => true
  | .eta,   .delta => true
  | _,      _      => false

private lemma cartanA3_even_eq_not_isAdj (a b : RootA3) (s : Bool) :
    decide (letterSign s * cartanA3 a b % 2 = 0) = !isAdjA3 a b := by
  cases a <;> cases b <;> cases s <;> decide

private lemma isAdjA3_symm (a b : RootA3) : isAdjA3 a b = isAdjA3 b a := by
  cases a <;> cases b <;> rfl

private lemma isAdjA3_self (a : RootA3) : isAdjA3 a a = false := by
  cases a <;> rfl

private lemma elemEps2_mod2 (r : RootA3) (s : Bool) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    decide (elemEps2 r s cur u v % 2 ≠ 0) =
      (isAdjA3 u.1 v.1 &&
        xor (decide (u.2 = cur u.1 ∧ v.2 = cur v.1))
            (decide (u.2 = bumpCount cur r u.1 ∧ v.2 = bumpCount cur r v.1))) := by
  unfold elemEps2
  by_cases hu0 : u = (r, cur r)
  · subst hu0
    have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
    by_cases hv1 : v = (r, cur r + 1)
    · subst hv1
      simp only [and_self, ↓reduceIte, isAdjA3_self, Bool.false_and]
      cases s <;> decide
    · by_cases hv0 : v = (r, cur r)
      · subst hv0
        simp [h01, isAdjA3_self]
      · by_cases hvr : v.1 ≠ r ∧ v.2 = cur v.1
        · rcases hvr with ⟨hvr1, hvr2⟩
          simp [hv1, h01, hvr1, hvr2, bumpCount]
          exact cartanA3_even_eq_not_isAdj r v.1 s
        · by_cases hv1r : v.1 = r
          · simp [hv1, hv0, h01, hv1r, isAdjA3_self]
          · have hv2ne : v.2 ≠ cur v.1 := fun h => hvr ⟨hv1r, h⟩
            simp [hv1, hv0, h01, bumpCount, hv1r, hv2ne]
  · by_cases hu1 : u = (r, cur r + 1)
    · subst hu1
      have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
      by_cases hv0 : v = (r, cur r)
      · subst hv0
        simp only [h01.symm, false_and, ↓reduceIte, and_self, isAdjA3_self, Bool.false_and]
        cases s <;> decide
      · by_cases hv1 : v = (r, cur r + 1)
        · subst hv1
          simp [h01.symm, isAdjA3_self]
        · by_cases hvr : v.1 ≠ r ∧ v.2 = cur v.1
          · rcases hvr with ⟨hvr1, hvr2⟩
            simp [h01.symm, hv0, hvr1, hvr2, bumpCount]
            exact cartanA3_even_eq_not_isAdj r v.1 s
          · by_cases hv1r : v.1 = r
            · simp [h01.symm, hv0, hv1, hv1r, isAdjA3_self]
            · have hv2ne : v.2 ≠ cur v.1 := fun h => hvr ⟨hv1r, h⟩
              simp [h01.symm, hv0, hv1, bumpCount, hv1r, hv2ne]
    · by_cases hv0 : v = (r, cur r)
      · subst hv0
        have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
        by_cases hur : u.1 ≠ r ∧ u.2 = cur u.1
        · rcases hur with ⟨hur1, hur2⟩
          simp [hu0, hu1, hur1, hur2, bumpCount]
          rw [isAdjA3_symm]
          exact cartanA3_even_eq_not_isAdj r u.1 s
        · by_cases hu1r : u.1 = r
          · simp [hu0, hu1, h01, hu1r, isAdjA3_self]
          · have hu2ne : u.2 ≠ cur u.1 := fun h => hur ⟨hu1r, h⟩
            simp [hu0, hu1, h01, bumpCount, hu1r, hu2ne]
      · by_cases hv1 : v = (r, cur r + 1)
        · subst hv1
          have h01 : (r, cur r) ≠ (r, cur r + 1) := by intro h; injection h with _ h'; omega
          by_cases hur : u.1 ≠ r ∧ u.2 = cur u.1
          · rcases hur with ⟨hur1, hur2⟩
            simp [hu0, hu1, hv0, hur1, hur2, bumpCount]
            rw [isAdjA3_symm]
            exact cartanA3_even_eq_not_isAdj r u.1 s
          · by_cases hu1r : u.1 = r
            · simp [hu0, hu1, hv0, hu1r, isAdjA3_self]
            · have hu2ne : u.2 ≠ cur u.1 := fun h => hur ⟨hu1r, h⟩
              simp [hu0, hu1, hv0, bumpCount, hu1r, hu2ne]
        · simp only [hu0, hu1, hv0, hv1, false_and, ↓reduceIte, Int.zero_emod, ne_eq,
            not_true_eq_false, decide_false]
          symm
          by_cases hu1r : u.1 = r
          · have hu_ne0 : u.2 ≠ cur r := fun h => hu0 (Prod.ext hu1r h)
            have hu_ne1 : u.2 ≠ cur r + 1 := fun h => hu1 (Prod.ext hu1r h)
            simp [bumpCount, hu1r, hu_ne0, hu_ne1]
          · by_cases hv1r : v.1 = r
            · have hv_ne0 : v.2 ≠ cur r := fun h => hv0 (Prod.ext hv1r h)
              have hv_ne1 : v.2 ≠ cur r + 1 := fun h => hv1 (Prod.ext hv1r h)
              simp [bumpCount, hv1r, hv_ne0, hv_ne1]
            · simp [bumpCount, hu1r, hv1r]

private lemma int_add_odd_iff (a b : ℤ) :
    decide ((a + b) % 2 ≠ 0) = xor (decide (a % 2 ≠ 0)) (decide (b % 2 ≠ 0)) := by
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, h]
  · have h : (a + b) % 2 = 0 := by omega
    simp [ha, hb, h]

private lemma bool_and_xor_cancel (p x y z : Bool) :
    xor (p && xor x y) (p && xor y z) = (p && xor x z) := by
  cases p <;> cases x <;> cases y <;> cases z <;> rfl

private lemma wordEps2_mod2 (D : WordA3) (u v : RootA3 × ℕ) :
    decide (wordEps2 D u v % 2 ≠ 0) =
      (isAdjA3 u.1 v.1 &&
        xor (decide (u.2 = 0 ∧ v.2 = 0))
            (decide (u.2 = rootCount D u.1 ∧ v.2 = rootCount D v.1))) := by
  refine list_snoc_ind (P := fun W =>
    decide (wordEps2 W u v % 2 ≠ 0) =
      (isAdjA3 u.1 v.1 &&
        xor (decide (u.2 = 0 ∧ v.2 = 0))
            (decide (u.2 = rootCount W u.1 ∧ v.2 = rootCount W v.1)))) ?_ ?_ D
  · simp [wordEps2, wordEps2Aux, rootCount]
    intro _
    by_cases h1 : u.2 = 0 <;> by_cases h2 : v.2 = 0 <;> simp [h1, h2]
  · intro tl hd ih
    rcases hd with ⟨r, s⟩
    rw [wordEps2_snoc, int_add_odd_iff, ih, elemEps2_mod2]
    have hrc : ∀ a, rootCount (tl ++ [(r, s)]) a = bumpCount (rootCount tl) r a := by
      intro a
      rw [rootCount_append, rootCount_singleton]
      unfold bumpCount
      by_cases h : a = r
      · subst h; simp
      · have h' : r ≠ a := fun heq => h heq.symm
        simp [h, h']
    rw [hrc u.1, hrc v.1]
    exact bool_and_xor_cancel _ _ _ _

private lemma part1b (D : WordA3) : ValidSeed (wordSeed D) := by
  refine ⟨fun u v => wordEps2_skew D u.1 v.1, fun u k hk => ?_⟩
  have hne : k.1.2 ≠ 0 ∧ k.1.2 ≠ rootCount D k.1.1 := by
    have h0 : decide (k.1.2 = 0 ∨ k.1.2 = rootCount D k.1.1) = false := hk
    rw [decide_eq_false_iff_not] at h0
    exact ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h)⟩
  have hmod := wordEps2_mod2 D u.1 k.1
  have h1 : decide (u.1.2 = 0 ∧ k.1.2 = 0) = false := by
    rw [decide_eq_false_iff_not]; intro h; exact hne.1 h.2
  have h2 : decide (u.1.2 = rootCount D u.1.1 ∧ k.1.2 = rootCount D k.1.1) = false := by
    rw [decide_eq_false_iff_not]; intro h; exact hne.2 h.2
  rw [h1, h2] at hmod
  simp only [Bool.xor_false, Bool.and_false, decide_eq_false_iff_not, ne_eq,
    Decidable.not_not] at hmod
  exact hmod

/-! ### Part 2: Commutation invariance `C_{eta, gamma} = 0` -/

private lemma elemEps2_gamma_bump_eta (s : Bool) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    elemEps2 .gamma s (bumpCount cur .eta) u v = elemEps2 .gamma s cur u v := by
  unfold elemEps2
  have hg : bumpCount cur .eta .gamma = cur .gamma := rfl
  rw [hg]
  by_cases hu0 : u = (.gamma, cur .gamma)
  · subst hu0
    have h01 : (RootA3.gamma, cur .gamma) ≠ (RootA3.gamma, cur .gamma + 1) := by intro h; injection h with _ h'; omega
    by_cases hv1 : v = (.gamma, cur .gamma + 1)
    · subst hv1; simp
    · by_cases hv0 : v = (.gamma, cur .gamma)
      · subst hv0; simp [h01]
      · cases hv_r : v.1
        · simp [hv1, hv0, h01]
        · have hd : bumpCount cur .eta .delta = cur .delta := rfl
          simp [hv1, hv0, h01, hd]
        · simp [hv1, hv0, h01, cartanA3]
  · by_cases hu1 : u = (.gamma, cur .gamma + 1)
    · subst hu1
      have h01 : (RootA3.gamma, cur .gamma) ≠ (RootA3.gamma, cur .gamma + 1) := by intro h; injection h with _ h'; omega
      by_cases hv0 : v = (.gamma, cur .gamma)
      · subst hv0; simp [h01.symm]
      · by_cases hv1 : v = (.gamma, cur .gamma + 1)
        · subst hv1; simp [h01.symm]
        · cases hv_r : v.1
          · simp [hv0, hv1, h01.symm]
          · have hd : bumpCount cur .eta .delta = cur .delta := rfl
            simp [hv0, hv1, h01.symm, hd]
          · simp [hv0, hv1, h01.symm, cartanA3]
    · by_cases hv0 : v = (.gamma, cur .gamma)
      · subst hv0
        cases hu_r : u.1
        · simp [hu0, hu1]
        · have hd : bumpCount cur .eta .delta = cur .delta := rfl
          simp [hu0, hu1, hd]
        · simp [hu0, hu1, cartanA3]
      · by_cases hv1 : v = (.gamma, cur .gamma + 1)
        · subst hv1
          cases hu_r : u.1
          · simp [hu0, hu1]
          · have hd : bumpCount cur .eta .delta = cur .delta := rfl
            simp [hu0, hu1, hd]
          · simp [hu0, hu1, cartanA3]
        · simp [hu0, hu1, hv0, hv1]

private lemma elemEps2_eta_bump_gamma (s : Bool) (cur : RootA3 → ℕ) (u v : RootA3 × ℕ) :
    elemEps2 .eta s (bumpCount cur .gamma) u v = elemEps2 .eta s cur u v := by
  unfold elemEps2
  have he : bumpCount cur .gamma .eta = cur .eta := rfl
  rw [he]
  by_cases hu0 : u = (.eta, cur .eta)
  · subst hu0
    have h01 : (RootA3.eta, cur .eta) ≠ (RootA3.eta, cur .eta + 1) := by intro h; injection h with _ h'; omega
    by_cases hv1 : v = (.eta, cur .eta + 1)
    · subst hv1; simp
    · by_cases hv0 : v = (.eta, cur .eta)
      · subst hv0; simp [h01]
      · cases hv_r : v.1
        · simp [hv1, hv0, h01, cartanA3]
        · have hd : bumpCount cur .gamma .delta = cur .delta := rfl
          simp [hv1, hv0, h01, hd]
        · simp [hv1, hv0, h01]
  · by_cases hu1 : u = (.eta, cur .eta + 1)
    · subst hu1
      have h01 : (RootA3.eta, cur .eta) ≠ (RootA3.eta, cur .eta + 1) := by intro h; injection h with _ h'; omega
      by_cases hv0 : v = (.eta, cur .eta)
      · subst hv0; simp [h01.symm]
      · by_cases hv1 : v = (.eta, cur .eta + 1)
        · subst hv1; simp [h01.symm]
        · cases hv_r : v.1
          · simp [hv0, hv1, h01.symm, cartanA3]
          · have hd : bumpCount cur .gamma .delta = cur .delta := rfl
            simp [hv0, hv1, h01.symm, hd]
          · simp [hv0, hv1, h01.symm]
    · by_cases hv0 : v = (.eta, cur .eta)
      · subst hv0
        cases hu_r : u.1
        · simp [hu0, hu1, cartanA3]
        · have hd : bumpCount cur .gamma .delta = cur .delta := rfl
          simp [hu0, hu1, hd]
        · simp [hu0, hu1]
      · by_cases hv1 : v = (.eta, cur .eta + 1)
        · subst hv1
          cases hu_r : u.1
          · simp [hu0, hu1, cartanA3]
          · have hd : bumpCount cur .gamma .delta = cur .delta := rfl
            simp [hu0, hu1, hd]
          · simp [hu0, hu1]
        · simp [hu0, hu1, hv0, hv1]

private lemma part2 (A B : WordA3) (s₁ s₂ : Bool) :
    (∀ r, rootCount (A ++ [(.eta, s₁), (.gamma, s₂)] ++ B) r =
          rootCount (A ++ [(.gamma, s₂), (.eta, s₁)] ++ B) r) ∧
    (∀ u v, wordEps2 (A ++ [(.eta, s₁), (.gamma, s₂)] ++ B) u v =
            wordEps2 (A ++ [(.gamma, s₂), (.eta, s₁)] ++ B) u v) := by
  have hrc_pair : ∀ r, rootCount [(.eta, s₁), (.gamma, s₂)] r =
      rootCount [(.gamma, s₂), (.eta, s₁)] r := by
    intro r; cases r <;> rfl
  refine ⟨fun r => ?_, fun u v => ?_⟩
  · rw [rootCount_append, rootCount_append, rootCount_append, rootCount_append, hrc_pair r]
  · unfold wordEps2
    rw [wordEps2Aux_append, wordEps2Aux_append, wordEps2Aux_append, wordEps2Aux_append]
    have hfun : (fun a => (0 : ℕ) + rootCount (A ++ [(.eta, s₁), (.gamma, s₂)]) a) =
        (fun a => (0 : ℕ) + rootCount (A ++ [(.gamma, s₂), (.eta, s₁)]) a) := by
      funext a
      rw [rootCount_append, rootCount_append, hrc_pair a]
    rw [hfun]
    have hmid : ∀ cur,
        wordEps2Aux [(.eta, s₁), (.gamma, s₂)] cur u v =
        wordEps2Aux [(.gamma, s₂), (.eta, s₁)] cur u v := by
      intro cur
      simp only [wordEps2Aux, Int.add_zero]
      rw [elemEps2_gamma_bump_eta, elemEps2_eta_bump_gamma, Int.add_comm]
    rw [hmid]

/-! ### Part 3 & Part 4: Concrete computations on `D_1 = gamma Delta eta gamma Delta gamma` -/

private lemma cases_wordD1 (v : WordVertex wordD1) :
    v = vGamma0 ∨ v = vGamma1 ∨ v = vGamma2 ∨ v = vGamma3 ∨
    v = vDelta0 ∨ v = vDelta1 ∨ v = vDelta2 ∨
    v = vEta0 ∨ v = vEta1 := by
  rcases v with ⟨⟨r, i⟩, hi⟩
  cases r
  · have hle : i ≤ 3 := hi
    match i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | _ + 4 => omega
  · have hle : i ≤ 2 := hi
    match i with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | _ + 3 => omega
  · have hle : i ≤ 1 := hi
    match i with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    | _ + 2 => omega

private lemma cases_wordD2 (v : WordVertex wordD2) :
    v = ⟨(.gamma, 0), by decide⟩ ∨ v = ⟨(.gamma, 1), by decide⟩ ∨ v = ⟨(.gamma, 2), by decide⟩ ∨
    v = ⟨(.delta, 0), by decide⟩ ∨ v = ⟨(.delta, 1), by decide⟩ ∨
    v = ⟨(.delta, 2), by decide⟩ ∨ v = ⟨(.delta, 3), by decide⟩ ∨
    v = ⟨(.eta, 0), by decide⟩ ∨ v = ⟨(.eta, 1), by decide⟩ := by
  rcases v with ⟨⟨r, i⟩, hi⟩
  cases r
  · have hle : i ≤ 2 := hi
    match i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (Or.inl rfl)
    | 2 => exact Or.inr (Or.inr (Or.inl rfl))
    | _ + 3 => omega
  · have hle : i ≤ 3 := hi
    match i with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    | 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    | _ + 4 => omega
  · have hle : i ≤ 1 := hi
    match i with
    | 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    | 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
    | _ + 2 => omega

private lemma part3 :
    (∀ v, d2ToGamma1Fun (gamma1ToD2Fun v) = v) ∧
    (∀ v, gamma1ToD2Fun (d2ToGamma1Fun v) = v) ∧
    (∀ v, (wordSeed wordD2).isFrozen (gamma1ToD2Fun v) =
          (mutateSeed (wordSeed wordD1) vGamma1).isFrozen v) ∧
    (∀ u v, (wordSeed wordD2).eps2 (gamma1ToD2Fun u) (gamma1ToD2Fun v) =
            (mutateSeed (wordSeed wordD1) vGamma1).eps2 u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v
    rcases cases_wordD1 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro v
    rcases cases_wordD2 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro v
    rcases cases_wordD1 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro u v
    rcases cases_wordD1 u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases_wordD1 v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma part4 :
    let M := mutateSeed (wordSeed wordD1) vDelta1
    M.eps2 vGamma1 vDelta1 = 2 ∧
    M.eps2 vDelta1 vGamma2 = 2 ∧
    M.eps2 vGamma1 vGamma2 = 0 ∧
    M.eps2 vDelta0 vDelta2 = 2 ∧
    M.eps2 vGamma3 vDelta2 = 1 ∧
    M.eps2 vDelta0 vGamma0 = 1 ∧
    M.eps2 vDelta0 vEta0 = 1 ∧
    M.eps2 vEta1 vDelta2 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 5: Non-realizability of `mu_{(Delta, 1)} J(D_1)` for all signed words `D` -/

private lemma wordEps2_same_root_far (D : WordA3) (r : RootA3) (i j : ℕ)
    (hfar : i + 2 ≤ j ∨ j + 2 ≤ i) :
    wordEps2 D (r, i) (r, j) = 0 := by
  refine list_snoc_ind (P := fun W => wordEps2 W (r, i) (r, j) = 0) ?_ ?_ D
  · simp [wordEps2, wordEps2Aux]
  · intro tl hd ih
    rcases hd with ⟨a, s⟩
    rw [wordEps2_snoc, ih, Int.zero_add]
    unfold elemEps2
    by_cases ha : r = a
    · subst ha
      have h1 : ¬(i = rootCount tl r ∧ j = rootCount tl r + 1) := by omega
      have h2 : ¬(i = rootCount tl r + 1 ∧ j = rootCount tl r) := by omega
      simp [h1, h2]
    · simp [ha]

private lemma wordEps2_same_root_step_abs (D : WordA3) (r : RootA3) (i : ℕ)
    (hi : i < rootCount D r) :
    wordEps2 D (r, i) (r, i + 1) = 2 ∨ wordEps2 D (r, i) (r, i + 1) = -2 := by
  refine list_snoc_ind (P := fun W => i < rootCount W r →
    wordEps2 W (r, i) (r, i + 1) = 2 ∨ wordEps2 W (r, i) (r, i + 1) = -2) ?_ ?_ D hi
  · intro h0; simp [rootCount] at h0
  · intro tl hd ih hlt
    rcases hd with ⟨a, s⟩
    rw [wordEps2_snoc]
    by_cases ha : a = r
    · subst ha
      have hrc : rootCount (tl ++ [(a, s)]) a = rootCount tl a + 1 := by
        rw [rootCount_append, rootCount_singleton]; simp
      rw [hrc] at hlt
      by_cases heq : i = rootCount tl a
      · subst heq
        have hprev : wordEps2 tl (a, rootCount tl a) (a, rootCount tl a + 1) = 0 := by
          clear ih hlt
          suffices ∀ (W : WordA3) (cur : RootA3 → ℕ),
              cur a + rootCount W a < rootCount tl a + 1 →
              wordEps2Aux W cur (a, rootCount tl a) (a, rootCount tl a + 1) = 0 by
            exact this tl (fun _ => 0) (by simp)
          intro W
          induction W with
          | nil => intro _ _; rfl
          | cons l rest ihr =>
            intro cur hbd
            rcases l with ⟨b, sb⟩
            simp only [wordEps2Aux]
            have helem : elemEps2 b sb cur (a, rootCount tl a) (a, rootCount tl a + 1) = 0 := by
              unfold elemEps2
              by_cases hba : a = b
              · subst hba
                have hcur : cur a + 1 ≤ rootCount tl a := by
                  simp only [rootCount, ↓reduceIte] at hbd; omega
                have h1 : rootCount tl a ≠ cur a := by omega
                have h2 : rootCount tl a + 1 ≠ cur a := by omega
                simp [h1, h2]
              · simp [hba]
            have hrest : wordEps2Aux rest (bumpCount cur b) (a, rootCount tl a)
                (a, rootCount tl a + 1) = 0 := by
              apply ihr
              unfold bumpCount
              by_cases hba : a = b
              · subst hba; simp only [rootCount, ↓reduceIte] at hbd ⊢; omega
              · have hba' : b ≠ a := fun h => hba h.symm
                simp only [rootCount, hba, hba', ↓reduceIte] at hbd ⊢; omega
            rw [helem, hrest, Int.zero_add]
        rw [hprev, Int.zero_add]
        unfold elemEps2
        simp only [and_self, ↓reduceIte, letterSign]
        cases s <;> simp
      · have hlt' : i < rootCount tl a := by omega
        have helem : elemEps2 a s (rootCount tl) (a, i) (a, i + 1) = 0 := by
          unfold elemEps2
          have h1 : i ≠ rootCount tl a := heq
          have h2 : i ≠ rootCount tl a + 1 := by omega
          simp [h1, h2]
        rw [helem, Int.add_zero]
        exact ih hlt'
    · have hrc : rootCount (tl ++ [(a, s)]) r = rootCount tl r := by
        rw [rootCount_append, rootCount_singleton]; simp [ha]
      rw [hrc] at hlt
      have helem : elemEps2 a s (rootCount tl) (r, i) (r, i + 1) = 0 := by
        unfold elemEps2
        have hne : r ≠ a := fun h => ha h.symm
        simp [hne]
      rw [helem, Int.add_zero]
      exact ih hlt

private lemma wordEps2_gamma_eta (D : WordA3) (i j : ℕ) :
    wordEps2 D (.gamma, i) (.eta, j) = 0 := by
  refine list_snoc_ind (P := fun W => wordEps2 W (.gamma, i) (.eta, j) = 0) ?_ ?_ D
  · simp [wordEps2, wordEps2Aux]
  · intro tl hd ih
    rcases hd with ⟨a, s⟩
    rw [wordEps2_snoc, ih, Int.zero_add]
    unfold elemEps2
    cases a <;> cases s <;> simp [cartanA3, letterSign]

private lemma wordEps2_eta_gamma (D : WordA3) (i j : ℕ) :
    wordEps2 D (.eta, i) (.gamma, j) = 0 := by
  rw [wordEps2_skew, wordEps2_gamma_eta]
  rfl

private lemma frozen_cases_of_pos (D : WordA3) (v : WordVertex D)
    (hf : (wordSeed D).isFrozen v = true) :
    v.1 = (.gamma, 0) ∨ v.1 = (.gamma, rootCount D .gamma) ∨
    v.1 = (.delta, 0) ∨ v.1 = (.delta, rootCount D .delta) ∨
    v.1 = (.eta, 0) ∨ v.1 = (.eta, rootCount D .eta) := by
  rcases v with ⟨⟨r, i⟩, hi⟩
  have h : i = 0 ∨ i = rootCount D r := by
    have h0 : decide (i = 0 ∨ i = rootCount D r) = true := hf
    exact of_decide_eq_true h0
  cases r <;> rcases h with rfl | rfl <;> simp

private lemma six_distinct_not_in_five {α : Type} {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ : α}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅) (h16 : a₁ ≠ a₆)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅) (h26 : a₂ ≠ a₆)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h36 : a₃ ≠ a₆)
    (h45 : a₄ ≠ a₅) (h46 : a₄ ≠ a₆) (h56 : a₅ ≠ a₆)
    (m1 : a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ ∨ a₁ = b₄ ∨ a₁ = b₅)
    (m2 : a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃ ∨ a₂ = b₄ ∨ a₂ = b₅)
    (m3 : a₃ = b₁ ∨ a₃ = b₂ ∨ a₃ = b₃ ∨ a₃ = b₄ ∨ a₃ = b₅)
    (m4 : a₄ = b₁ ∨ a₄ = b₂ ∨ a₄ = b₃ ∨ a₄ = b₄ ∨ a₄ = b₅)
    (m5 : a₅ = b₁ ∨ a₅ = b₂ ∨ a₅ = b₃ ∨ a₅ = b₄ ∨ a₅ = b₅)
    (m6 : a₆ = b₁ ∨ a₆ = b₂ ∨ a₆ = b₃ ∨ a₆ = b₄ ∨ a₆ = b₅) : False := by
  have p2 : ∀ {x₁ x₂ x₃ y₁ y₂ : α},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
      (x₁ = y₁ ∨ x₁ = y₂) → (x₂ = y₁ ∨ x₂ = y₂) → (x₃ = y₁ ∨ x₃ = y₂) → False := by
    intro x₁ x₂ x₃ y₁ y₂ h12 h13 h23 q1 q2 q3
    rcases q1 with rfl | rfl <;> rcases q2 with h | h <;> rcases q3 with h' | h'
    all_goals first | exact h12 rfl | exact h13 rfl | exact h23 (h.trans h'.symm) | exact h12 h.symm | exact h13 h'.symm
  have p3 : ∀ {x₁ x₂ x₃ x₄ y₁ y₂ y₃ : α},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      (x₁ = y₁ ∨ x₁ = y₂ ∨ x₁ = y₃) → (x₂ = y₁ ∨ x₂ = y₂ ∨ x₂ = y₃) →
      (x₃ = y₁ ∨ x₃ = y₂ ∨ x₃ = y₃) → (x₄ = y₁ ∨ x₄ = y₂ ∨ x₄ = y₃) → False := by
    intro x₁ x₂ x₃ x₄ y₁ y₂ y₃ h12 h13 h14 h23 h24 h34 q1 q2 q3 q4
    rcases q1 with rfl | rfl | rfl
    · exact p2 h23 h24 h34
        (q2.resolve_left (Ne.symm h12)) (q3.resolve_left (Ne.symm h13)) (q4.resolve_left (Ne.symm h14))
    · exact p2 h23 h24 h34
        (q2.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h12))))
        (q3.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h13))))
        (q4.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h14))))
    · exact p2 h23 h24 h34
        (q2.elim Or.inl (fun h => Or.inr (h.resolve_right (Ne.symm h12))))
        (q3.elim Or.inl (fun h => Or.inr (h.resolve_right (Ne.symm h13))))
        (q4.elim Or.inl (fun h => Or.inr (h.resolve_right (Ne.symm h14))))
  have p4 : ∀ {x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ : α},
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₁ ≠ x₅ →
      x₂ ≠ x₃ → x₂ ≠ x₄ → x₂ ≠ x₅ → x₃ ≠ x₄ → x₃ ≠ x₅ → x₄ ≠ x₅ →
      (x₁ = y₁ ∨ x₁ = y₂ ∨ x₁ = y₃ ∨ x₁ = y₄) → (x₂ = y₁ ∨ x₂ = y₂ ∨ x₂ = y₃ ∨ x₂ = y₄) →
      (x₃ = y₁ ∨ x₃ = y₂ ∨ x₃ = y₃ ∨ x₃ = y₄) → (x₄ = y₁ ∨ x₄ = y₂ ∨ x₄ = y₃ ∨ x₄ = y₄) →
      (x₅ = y₁ ∨ x₅ = y₂ ∨ x₅ = y₃ ∨ x₅ = y₄) → False := by
    intro x₁ x₂ x₃ x₄ x₅ y₁ y₂ y₃ y₄ h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 q1 q2 q3 q4 q5
    rcases q1 with rfl | rfl | rfl | rfl
    · exact p3 h23 h24 h25 h34 h35 h45
        (q2.resolve_left (Ne.symm h12)) (q3.resolve_left (Ne.symm h13))
        (q4.resolve_left (Ne.symm h14)) (q5.resolve_left (Ne.symm h15))
    · exact p3 h23 h24 h25 h34 h35 h45
        (q2.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h12))))
        (q3.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h13))))
        (q4.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h14))))
        (q5.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h15))))
    · exact p3 h23 h24 h25 h34 h35 h45
        (q2.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h12))))))
        (q3.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h13))))))
        (q4.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h14))))))
        (q5.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h15))))))
    · exact p3 h23 h24 h25 h34 h35 h45
        (q2.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_right (Ne.symm h12))))))
        (q3.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_right (Ne.symm h13))))))
        (q4.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_right (Ne.symm h14))))))
        (q5.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_right (Ne.symm h15))))))
  rcases m1 with rfl | rfl | rfl | rfl | rfl
  · exact p4 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
      (m2.resolve_left (Ne.symm h12)) (m3.resolve_left (Ne.symm h13))
      (m4.resolve_left (Ne.symm h14)) (m5.resolve_left (Ne.symm h15)) (m6.resolve_left (Ne.symm h16))
  · exact p4 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
      (m2.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h12))))
      (m3.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h13))))
      (m4.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h14))))
      (m5.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h15))))
      (m6.elim Or.inl (fun h => Or.inr (h.resolve_left (Ne.symm h16))))
  · exact p4 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
      (m2.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h12))))))
      (m3.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h13))))))
      (m4.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h14))))))
      (m5.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h15))))))
      (m6.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.resolve_left (Ne.symm h16))))))
  · exact p4 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
      (m2.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_left (Ne.symm h12))))))))
      (m3.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_left (Ne.symm h13))))))))
      (m4.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_left (Ne.symm h14))))))))
      (m5.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_left (Ne.symm h15))))))))
      (m6.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_left (Ne.symm h16))))))))
  · exact p4 h23 h24 h25 h26 h34 h35 h36 h45 h46 h56
      (m2.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_right (Ne.symm h12))))))))
      (m3.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_right (Ne.symm h13))))))))
      (m4.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_right (Ne.symm h14))))))))
      (m5.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_right (Ne.symm h15))))))))
      (m6.elim Or.inl (fun h => Or.inr (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (h''.resolve_right (Ne.symm h16))))))))

private lemma odd_deg_two_is_delta_ext (D : WordA3)
    (hg : 0 < rootCount D .gamma) (he : 0 < rootCount D .eta)
    (u z₁ z₂ : WordVertex D) (hne : z₁ ≠ z₂)
    (h1 : wordEps2 D u.1 z₁.1 % 2 ≠ 0) (h2 : wordEps2 D u.1 z₂.1 % 2 ≠ 0) :
    u.1 = (.delta, 0) ∨ u.1 = (.delta, rootCount D .delta) := by
  have hm1 : decide (wordEps2 D u.1 z₁.1 % 2 ≠ 0) = true := decide_eq_true h1
  have hm2 : decide (wordEps2 D u.1 z₂.1 % 2 ≠ 0) = true := decide_eq_true h2
  rw [wordEps2_mod2] at hm1 hm2
  rcases u with ⟨⟨ru, iu⟩, hiu⟩
  rcases z₁ with ⟨⟨r1, i1⟩, hi1⟩
  rcases z₂ with ⟨⟨r2, i2⟩, hi2⟩
  have hne' : (r1, i1) ≠ (r2, i2) := fun h => hne (Subtype.ext h)
  cases ru
  · cases r1 <;> simp [isAdjA3] at hm1
    cases r2 <;> simp [isAdjA3] at hm2
    by_cases hiu0 : iu = 0
    · subst hiu0
      have hng : (0 : ℕ) ≠ rootCount D .gamma := by omega
      simp [hng] at hm1 hm2
      exact absurd (by rw [hm1, hm2]) hne'
    · by_cases hiun : iu = rootCount D .gamma
      · subst hiun
        have hng : rootCount D .gamma ≠ 0 := by omega
        simp [hng] at hm1 hm2
        exact absurd (by rw [hm1, hm2]) hne'
      · simp [hiu0, hiun] at hm1
  · by_cases hiu0 : iu = 0
    · exact Or.inl (by simp [hiu0])
    · by_cases hiun : iu = rootCount D .delta
      · exact Or.inr (by simp [hiun])
      · simp [hiu0, hiun] at hm1
  · cases r1 <;> simp [isAdjA3] at hm1
    cases r2 <;> simp [isAdjA3] at hm2
    by_cases hiu0 : iu = 0
    · subst hiu0
      have hne0 : (0 : ℕ) ≠ rootCount D .eta := by omega
      simp [hne0] at hm1 hm2
      exact absurd (by rw [hm1, hm2]) hne'
    · by_cases hiun : iu = rootCount D .eta
      · subst hiun
        have hne0 : rootCount D .eta ≠ 0 := by omega
        simp [hne0] at hm1 hm2
        exact absurd (by rw [hm1, hm2]) hne'
      · simp [hiu0, hiun] at hm1

private lemma part5 (D : WordA3)
    (iso : SeedIso (mutateSeed (wordSeed wordD1) vDelta1) (wordSeed D)) : False := by
  let M := mutateSeed (wordSeed wordD1) vDelta1
  have hinj : ∀ {x y : WordVertex wordD1}, iso.toFun x = iso.toFun y → x = y := by
    intro x y h
    have h' := congrArg iso.invFun h
    rw [iso.left_inv, iso.left_inv] at h'
    exact h'
  have hinj_val : ∀ {x y : WordVertex wordD1}, x ≠ y → (iso.toFun x).1 ≠ (iso.toFun y).1 := by
    intro x y hxy hval
    exact hxy (hinj (Subtype.ext hval))
  have hfr_img : ∀ x : WordVertex wordD1, M.isFrozen x = true →
      (iso.toFun x).1 = (.gamma, 0) ∨ (iso.toFun x).1 = (.gamma, rootCount D .gamma) ∨
      (iso.toFun x).1 = (.delta, 0) ∨ (iso.toFun x).1 = (.delta, rootCount D .delta) ∨
      (iso.toFun x).1 = (.eta, 0) ∨ (iso.toFun x).1 = (.eta, rootCount D .eta) := by
    intro x hx
    apply frozen_cases_of_pos D (iso.toFun x)
    rw [iso.map_frozen x, hx]
  have hpos_all : 0 < rootCount D .gamma ∧ 0 < rootCount D .delta ∧ 0 < rootCount D .eta := by
    have m1 := hfr_img vGamma0 rfl
    have m2 := hfr_img vGamma3 rfl
    have m3 := hfr_img vDelta0 rfl
    have m4 := hfr_img vDelta2 rfl
    have m5 := hfr_img vEta0 rfl
    have m6 := hfr_img vEta1 rfl
    have d12 : (iso.toFun vGamma0).1 ≠ (iso.toFun vGamma3).1 := hinj_val (by decide)
    have d13 : (iso.toFun vGamma0).1 ≠ (iso.toFun vDelta0).1 := hinj_val (by decide)
    have d14 : (iso.toFun vGamma0).1 ≠ (iso.toFun vDelta2).1 := hinj_val (by decide)
    have d15 : (iso.toFun vGamma0).1 ≠ (iso.toFun vEta0).1 := hinj_val (by decide)
    have d16 : (iso.toFun vGamma0).1 ≠ (iso.toFun vEta1).1 := hinj_val (by decide)
    have d23 : (iso.toFun vGamma3).1 ≠ (iso.toFun vDelta0).1 := hinj_val (by decide)
    have d24 : (iso.toFun vGamma3).1 ≠ (iso.toFun vDelta2).1 := hinj_val (by decide)
    have d25 : (iso.toFun vGamma3).1 ≠ (iso.toFun vEta0).1 := hinj_val (by decide)
    have d26 : (iso.toFun vGamma3).1 ≠ (iso.toFun vEta1).1 := hinj_val (by decide)
    have d34 : (iso.toFun vDelta0).1 ≠ (iso.toFun vDelta2).1 := hinj_val (by decide)
    have d35 : (iso.toFun vDelta0).1 ≠ (iso.toFun vEta0).1 := hinj_val (by decide)
    have d36 : (iso.toFun vDelta0).1 ≠ (iso.toFun vEta1).1 := hinj_val (by decide)
    have d45 : (iso.toFun vDelta2).1 ≠ (iso.toFun vEta0).1 := hinj_val (by decide)
    have d46 : (iso.toFun vDelta2).1 ≠ (iso.toFun vEta1).1 := hinj_val (by decide)
    have d56 : (iso.toFun vEta0).1 ≠ (iso.toFun vEta1).1 := hinj_val (by decide)
    refine ⟨?_, ?_, ?_⟩
    · by_cases hg : 0 < rootCount D .gamma
      · exact hg
      · have hg0 : rootCount D .gamma = 0 := by omega
        rw [hg0] at m1 m2 m3 m4 m5 m6
        have c5 : ∀ {x : RootA3 × ℕ},
            (x = (.gamma, 0) ∨ x = (.gamma, 0) ∨ x = (.delta, 0) ∨
             x = (.delta, rootCount D .delta) ∨ x = (.eta, 0) ∨ x = (.eta, rootCount D .eta)) →
            (x = (.gamma, 0) ∨ x = (.delta, 0) ∨ x = (.delta, rootCount D .delta) ∨
             x = (.eta, 0) ∨ x = (.eta, rootCount D .eta)) := by
          intro x hx; rcases hx with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact False.elim (six_distinct_not_in_five d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56
          (c5 m1) (c5 m2) (c5 m3) (c5 m4) (c5 m5) (c5 m6))
    · by_cases hd : 0 < rootCount D .delta
      · exact hd
      · have hd0 : rootCount D .delta = 0 := by omega
        rw [hd0] at m1 m2 m3 m4 m5 m6
        have c5 : ∀ {x : RootA3 × ℕ},
            (x = (.gamma, 0) ∨ x = (.gamma, rootCount D .gamma) ∨ x = (.delta, 0) ∨
             x = (.delta, 0) ∨ x = (.eta, 0) ∨ x = (.eta, rootCount D .eta)) →
            (x = (.gamma, 0) ∨ x = (.gamma, rootCount D .gamma) ∨ x = (.delta, 0) ∨
             x = (.eta, 0) ∨ x = (.eta, rootCount D .eta)) := by
          intro x hx; rcases hx with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact False.elim (six_distinct_not_in_five d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56
          (c5 m1) (c5 m2) (c5 m3) (c5 m4) (c5 m5) (c5 m6))
    · by_cases he : 0 < rootCount D .eta
      · exact he
      · have he0 : rootCount D .eta = 0 := by omega
        rw [he0] at m1 m2 m3 m4 m5 m6
        have c5 : ∀ {x : RootA3 × ℕ},
            (x = (.gamma, 0) ∨ x = (.gamma, rootCount D .gamma) ∨ x = (.delta, 0) ∨
             x = (.delta, rootCount D .delta) ∨ x = (.eta, 0) ∨ x = (.eta, 0)) →
            (x = (.gamma, 0) ∨ x = (.gamma, rootCount D .gamma) ∨ x = (.delta, 0) ∨
             x = (.delta, rootCount D .delta) ∨ x = (.eta, 0)) := by
          intro x hx; rcases hx with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        exact False.elim (six_distinct_not_in_five d12 d13 d14 d15 d16 d23 d24 d25 d26 d34 d35 d36 d45 d46 d56
          (c5 m1) (c5 m2) (c5 m3) (c5 m4) (c5 m5) (c5 m6))
  rcases hpos_all with ⟨hg_pos, hd_pos, he_pos⟩
  have hd0_loc : (iso.toFun vDelta0).1 = (.delta, 0) ∨
      (iso.toFun vDelta0).1 = (.delta, rootCount D .delta) := by
    apply odd_deg_two_is_delta_ext D hg_pos he_pos
      (iso.toFun vDelta0) (iso.toFun vGamma0) (iso.toFun vEta0)
    · intro h; exact absurd (hinj h) (by decide)
    · change (wordSeed D).eps2 (iso.toFun vDelta0) (iso.toFun vGamma0) % 2 ≠ 0
      rw [iso.map_eps2]; decide
    · change (wordSeed D).eps2 (iso.toFun vDelta0) (iso.toFun vEta0) % 2 ≠ 0
      rw [iso.map_eps2]; decide
  have hd2_loc : (iso.toFun vDelta2).1 = (.delta, 0) ∨
      (iso.toFun vDelta2).1 = (.delta, rootCount D .delta) := by
    apply odd_deg_two_is_delta_ext D hg_pos he_pos
      (iso.toFun vDelta2) (iso.toFun vGamma3) (iso.toFun vEta1)
    · intro h; exact absurd (hinj h) (by decide)
    · change (wordSeed D).eps2 (iso.toFun vDelta2) (iso.toFun vGamma3) % 2 ≠ 0
      rw [iso.map_eps2]; decide
    · change (wordSeed D).eps2 (iso.toFun vDelta2) (iso.toFun vEta1) % 2 ≠ 0
      rw [iso.map_eps2]; decide
  have hdelta_ne : wordEps2 D (.delta, 0) (.delta, rootCount D .delta) ≠ 0 := by
    have hme : wordEps2 D (iso.toFun vDelta0).1 (iso.toFun vDelta2).1 = 2 := by
      change (wordSeed D).eps2 (iso.toFun vDelta0) (iso.toFun vDelta2) = 2
      rw [iso.map_eps2]; rfl
    have hdiff : (iso.toFun vDelta0).1 ≠ (iso.toFun vDelta2).1 := hinj_val (by decide)
    rcases hd0_loc with h0 | h0 <;> rcases hd2_loc with h2 | h2
    · exact absurd (h0.trans h2.symm) hdiff
    · rw [h0, h2] at hme; omega
    · rw [h0, h2, wordEps2_skew] at hme; omega
    · exact absurd (h0.trans h2.symm) hdiff
  have hd_eq1 : rootCount D .delta = 1 := by
    by_cases h2 : 2 ≤ rootCount D .delta
    · exact absurd (wordEps2_same_root_far D .delta 0 (rootCount D .delta) (Or.inl h2)) hdelta_ne
    · omega
  have hunfr_not_delta : ∀ w : WordVertex D, (wordSeed D).isFrozen w = false → w.1.1 ≠ .delta := by
    intro w hw hdel
    have hne : w.1.2 ≠ 0 ∧ w.1.2 ≠ rootCount D w.1.1 := by
      have h0 : decide (w.1.2 = 0 ∨ w.1.2 = rootCount D w.1.1) = false := hw
      rw [decide_eq_false_iff_not] at h0
      exact ⟨fun h => h0 (Or.inl h), fun h => h0 (Or.inr h)⟩
    have hle := w.2
    rw [hdel, hd_eq1] at hle hne
    omega
  have hunfr_root_eq : (iso.toFun vGamma1).1.1 = (iso.toFun vDelta1).1.1 ∧
      (iso.toFun vDelta1).1.1 = (iso.toFun vGamma2).1.1 := by
    have h1n : (iso.toFun vGamma1).1.1 ≠ .delta :=
      hunfr_not_delta _ (by rw [iso.map_frozen]; rfl)
    have h2n : (iso.toFun vDelta1).1.1 ≠ .delta :=
      hunfr_not_delta _ (by rw [iso.map_frozen]; rfl)
    have h3n : (iso.toFun vGamma2).1.1 ≠ .delta :=
      hunfr_not_delta _ (by rw [iso.map_frozen]; rfl)
    have he12 : wordEps2 D (iso.toFun vGamma1).1 (iso.toFun vDelta1).1 = 2 := by
      change (wordSeed D).eps2 (iso.toFun vGamma1) (iso.toFun vDelta1) = 2
      rw [iso.map_eps2]; rfl
    have he23 : wordEps2 D (iso.toFun vDelta1).1 (iso.toFun vGamma2).1 = 2 := by
      change (wordSeed D).eps2 (iso.toFun vDelta1) (iso.toFun vGamma2) = 2
      rw [iso.map_eps2]; rfl
    refine ⟨?_, ?_⟩
    · cases h1r : (iso.toFun vGamma1).1.1 <;> cases h2r : (iso.toFun vDelta1).1.1
      · rfl
      · exact absurd h2r h2n
      · have h0 : wordEps2 D (iso.toFun vGamma1).1 (iso.toFun vDelta1).1 = 0 := by
          rcases h1p : (iso.toFun vGamma1).1 with ⟨r1, i1⟩
          rcases h2p : (iso.toFun vDelta1).1 with ⟨r2, i2⟩
          simp only [h1p] at h1r; simp only [h2p] at h2r
          subst h1r; subst h2r
          exact wordEps2_gamma_eta D i1 i2
        omega
      · exact absurd h1r h1n
      · exact absurd h1r h1n
      · exact absurd h1r h1n
      · have h0 : wordEps2 D (iso.toFun vGamma1).1 (iso.toFun vDelta1).1 = 0 := by
          rcases h1p : (iso.toFun vGamma1).1 with ⟨r1, i1⟩
          rcases h2p : (iso.toFun vDelta1).1 with ⟨r2, i2⟩
          simp only [h1p] at h1r; simp only [h2p] at h2r
          subst h1r; subst h2r
          exact wordEps2_eta_gamma D i1 i2
        omega
      · exact absurd h2r h2n
      · rfl
    · cases h2r : (iso.toFun vDelta1).1.1 <;> cases h3r : (iso.toFun vGamma2).1.1
      · rfl
      · exact absurd h3r h3n
      · have h0 : wordEps2 D (iso.toFun vDelta1).1 (iso.toFun vGamma2).1 = 0 := by
          rcases h2p : (iso.toFun vDelta1).1 with ⟨r2, i2⟩
          rcases h3p : (iso.toFun vGamma2).1 with ⟨r3, i3⟩
          simp only [h2p] at h2r; simp only [h3p] at h3r
          subst h2r; subst h3r
          exact wordEps2_gamma_eta D i2 i3
        omega
      · exact absurd h2r h2n
      · exact absurd h2r h2n
      · exact absurd h2r h2n
      · have h0 : wordEps2 D (iso.toFun vDelta1).1 (iso.toFun vGamma2).1 = 0 := by
          rcases h2p : (iso.toFun vDelta1).1 with ⟨r2, i2⟩
          rcases h3p : (iso.toFun vGamma2).1 with ⟨r3, i3⟩
          simp only [h2p] at h2r; simp only [h3p] at h3r
          subst h2r; subst h3r
          exact wordEps2_eta_gamma D i2 i3
        omega
      · exact absurd h3r h3n
      · rfl
  have hall_unfr_r0 : ∀ w : WordVertex D, (wordSeed D).isFrozen w = false →
      w.1.1 = (iso.toFun vGamma1).1.1 := by
    intro w hw
    have hinv_f : M.isFrozen (iso.invFun w) = false := by
      have h := iso.map_frozen (iso.invFun w)
      rw [iso.right_inv] at h
      rw [← h, hw]
    rcases cases_wordD1 (iso.invFun w) with h | h | h | h | h | h | h | h | h
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
    · have hw' : w = iso.toFun vGamma1 := by rw [← iso.right_inv w, h]
      rw [hw']
    · have hw' : w = iso.toFun vGamma2 := by rw [← iso.right_inv w, h]
      rw [hw', ← hunfr_root_eq.2, ← hunfr_root_eq.1]
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
    · have hw' : w = iso.toFun vDelta1 := by rw [← iso.right_inv w, h]
      rw [hw', ← hunfr_root_eq.1]
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
    · rw [h] at hinv_f; exact absurd hinv_f (by decide)
  have hcontra_other : ∀ r₁ : RootA3, r₁ ≠ .delta → r₁ ≠ (iso.toFun vGamma1).1.1 →
      0 < rootCount D r₁ → False := by
    intro r₁ hr1_del hr1_r0 hr1_pos
    have hr1_eq1 : rootCount D r₁ = 1 := by
      by_cases hge2 : 2 ≤ rootCount D r₁
      · let w : WordVertex D := ⟨(r₁, 1), by change 1 ≤ rootCount D r₁; omega⟩
        have hwf : (wordSeed D).isFrozen w = false := by
          change decide (1 = 0 ∨ 1 = rootCount D r₁) = false
          rw [decide_eq_false_iff_not]; omega
        exact False.elim (hr1_r0 (hall_unfr_r0 w hwf))
      · omega
    let a₂ : WordVertex D := ⟨(r₁, 0), Nat.zero_le _⟩
    let b₂ : WordVertex D := ⟨(r₁, 1), by change 1 ≤ rootCount D r₁; omega⟩
    have ha₂_f : (wordSeed D).isFrozen a₂ = true := by
      change decide (0 = 0 ∨ 0 = rootCount D r₁) = true; simp
    have hb₂_f : (wordSeed D).isFrozen b₂ = true := by
      change decide (1 = 0 ∨ 1 = rootCount D r₁) = true; simp [hr1_eq1]
    have hab_abs : wordEps2 D (r₁, 0) (r₁, 1) = 2 ∨ wordEps2 D (r₁, 0) (r₁, 1) = -2 :=
      wordEps2_same_root_step_abs D r₁ 0 hr1_pos
    let x := iso.invFun a₂
    let y := iso.invFun b₂
    have hxf : M.isFrozen x = true := by
      have h := iso.map_frozen x; rw [iso.right_inv] at h; rw [← h, ha₂_f]
    have hyf : M.isFrozen y = true := by
      have h := iso.map_frozen y; rw [iso.right_inv] at h; rw [← h, hb₂_f]
    have hx_ne_d0 : x ≠ vDelta0 := by
      intro hx
      have h := congrArg iso.toFun hx
      rw [iso.right_inv] at h
      have hv := congrArg Subtype.val h
      rcases hd0_loc with h0 | h0
      · rw [h0] at hv; injection hv with hr; exact hr1_del hr
      · rw [h0] at hv; injection hv with hr; exact hr1_del hr
    have hx_ne_d2 : x ≠ vDelta2 := by
      intro hx
      have h := congrArg iso.toFun hx
      rw [iso.right_inv] at h
      have hv := congrArg Subtype.val h
      rcases hd2_loc with h2 | h2
      · rw [h2] at hv; injection hv with hr; exact hr1_del hr
      · rw [h2] at hv; injection hv with hr; exact hr1_del hr
    have hxy_abs : M.eps2 x y = 2 ∨ M.eps2 x y = -2 := by
      have h := iso.map_eps2 x y
      rw [iso.right_inv, iso.right_inv] at h
      rw [← h]
      exact hab_abs
    rcases cases_wordD1 x with hx | hx | hx | hx | hx | hx | hx | hx | hx
    · rcases cases_wordD1 y with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
        (try (rw [hy] at hyf; exact absurd hyf (by decide))) <;>
        (rw [hx, hy] at hxy_abs; rcases hxy_abs with h | h <;> exact absurd h (by decide))
    · rw [hx] at hxf; exact absurd hxf (by decide)
    · rw [hx] at hxf; exact absurd hxf (by decide)
    · rcases cases_wordD1 y with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
        (try (rw [hy] at hyf; exact absurd hyf (by decide))) <;>
        (rw [hx, hy] at hxy_abs; rcases hxy_abs with h | h <;> exact absurd h (by decide))
    · exact hx_ne_d0 hx
    · rw [hx] at hxf; exact absurd hxf (by decide)
    · exact hx_ne_d2 hx
    · rcases cases_wordD1 y with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
        (try (rw [hy] at hyf; exact absurd hyf (by decide))) <;>
        (rw [hx, hy] at hxy_abs; rcases hxy_abs with h | h <;> exact absurd h (by decide))
    · rcases cases_wordD1 y with hy | hy | hy | hy | hy | hy | hy | hy | hy <;>
        (try (rw [hy] at hyf; exact absurd hyf (by decide))) <;>
        (rw [hx, hy] at hxy_abs; rcases hxy_abs with h | h <;> exact absurd h (by decide))
  have h1n : (iso.toFun vGamma1).1.1 ≠ .delta :=
    hunfr_not_delta _ (by rw [iso.map_frozen]; rfl)
  cases hr0 : (iso.toFun vGamma1).1.1
  · exact hcontra_other .eta (by decide) (by rw [hr0]; decide) he_pos
  · exact absurd hr0 h1n
  · exact hcontra_other .gamma (by decide) (by rw [hr0]; decide) hg_pos

end OMA.S_mo_272620.Proof

theorem OMA.solution : type_of% @OMA.S_mo_272620.main := by
  exact ⟨fun S k hS hk => OMA.S_mo_272620.Proof.part1a S k hS hk,
    OMA.S_mo_272620.Proof.part1b,
    OMA.S_mo_272620.Proof.part2,
    OMA.S_mo_272620.Proof.part3,
    OMA.S_mo_272620.Proof.part4,
    OMA.S_mo_272620.Proof.part5⟩
