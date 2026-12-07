import OMAStatements.S_mo_464808

-- Formalization following Qiyuan Ma, The Relations of a Lie Subalgebra
-- Considered by Tao: A Complete Presentation (Hexagon 2611.00542v1, CC BY 4.0).
-- The mathematical argument is Ma's. The Lean formalization adapts it to the
-- statement of Terence Tao's MathOverflow question 464808 supplied by Left to Solve.

-- Module NormalWords

namespace OMA.P_mo_464808

noncomputable section

open OMA.S_mo_464808

/-- Alphabet for U(g): `isE = false` is `D i`, `isE = true` is `E i`. -/
abbrev Letter := PNat × Bool

def letterD (i : PNat) : Letter := (i, false)
def letterE (i : PNat) : Letter := (i, true)

def letterRank (a : Letter) : ℕ :=
  2 * a.1.val + if a.2 then 1 else 0

/-- A pair `(a, b)` is bad iff `b.1 < a.1` and `(a, b)` is not of the form `(D, E)`. -/
def isBad (a b : Letter) : Bool :=
  decide (b.1 < a.1) && !(a.2 == false && b.2 == true)

def isNormal : List Letter → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !isBad a b && isNormal (b :: rest)

/-- Words of fixed length `n`, avoiding length-preservation obligations during recursion. -/
abbrev SizedWord (n : ℕ) := { w : List Letter // w.length = n }

def swNil : SizedWord 0 := ⟨[], rfl⟩
def swCons {n : ℕ} (a : Letter) (w : SizedWord n) : SizedWord (n + 1) :=
  ⟨a :: w.1, by simp [w.2]⟩

/-- Left action of a letter on a fixed-length word, terminating lexicographically on `(n, letterRank a)`. -/
def pushL : (n : ℕ) → (a : Letter) → SizedWord n → (SizedWord (n + 1) →₀ ℝ)
  | 0, a, _ => Finsupp.single (swCons a swNil) 1
  | m + 1, a, ⟨b :: rest, hw⟩ =>
    let r : SizedWord m := ⟨rest, by simpa using hw⟩
    if hbad : isBad a b then
      match a, b with
      | (j, false), (i, false) =>
        (pushL m (j, false) r).sum fun w c => c • pushL (m + 1) (i, false) w
      | (j, true), (i, true) =>
        (pushL m (j, true) r).sum fun w c => c • pushL (m + 1) (i, true) w
      | (j, true), (i, false) =>
        ((pushL m (j, true) r).sum fun w c => c • pushL (m + 1) (i, false) w)
        - ((pushL m (i, true) r).sum fun w c => c • pushL (m + 1) (j, false) w)
        + ((pushL m (j, false) r).sum fun w c => c • pushL (m + 1) (i, true) w)
      | (j, false), (i, true) =>
        -- unreachable when `isBad a b = true`
        Finsupp.single (swCons (j, false) ⟨(i, true) :: rest, hw⟩) 1
    else
      Finsupp.single (swCons a ⟨b :: rest, hw⟩) 1
termination_by n a _ => (n, letterRank a)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (Nat.lt_succ_self m)
    | (apply Prod.Lex.right
       simp only [isBad, Bool.and_eq_true, decide_eq_true_eq] at hbad
       simp only [letterRank, Bool.false_eq_true, ite_false, ite_true]
       have hlt : (i : ℕ) < (j : ℕ) := hbad.1
       omega)

/-- Linear extension of `pushL n a`. -/
def actL (n : ℕ) (a : Letter) : (SizedWord n →₀ ℝ) →ₗ[ℝ] (SizedWord (n + 1) →₀ ℝ) :=
  Finsupp.linearCombination ℝ (pushL n a)

lemma actL_single (n : ℕ) (a : Letter) (w : SizedWord n) :
    actL n a (Finsupp.single w 1) = pushL n a w := by
  simp [actL]

lemma actL_apply (n : ℕ) (a : Letter) (v : SizedWord n →₀ ℝ) :
    actL n a v = v.sum fun w c => c • pushL n a w := by
  simp [actL, Finsupp.linearCombination_apply]

lemma pushL_of_not_bad {m : ℕ} (a b : Letter) (rest : List Letter)
    (hw : (b :: rest).length = m + 1) (hnb : isBad a b = false) :
    pushL (m + 1) a ⟨b :: rest, hw⟩ = Finsupp.single (swCons a ⟨b :: rest, hw⟩) 1 := by
  rw [pushL]
  simp [hnb]

lemma pushL_DD {m : ℕ} {i j : PNat} (hij : i < j) (rest : List Letter)
    (hw : (letterD i :: rest).length = m + 1) :
    pushL (m + 1) (letterD j) ⟨letterD i :: rest, hw⟩ =
      actL (m + 1) (letterD i) (pushL m (letterD j) ⟨rest, by simpa using hw⟩) := by
  rw [pushL]
  have hbad : isBad (j, false) (i, false) = true := by
    simp [isBad, hij]
  simp only [letterD, actL_apply, hbad, ↓reduceDIte]

lemma pushL_EE {m : ℕ} {i j : PNat} (hij : i < j) (rest : List Letter)
    (hw : (letterE i :: rest).length = m + 1) :
    pushL (m + 1) (letterE j) ⟨letterE i :: rest, hw⟩ =
      actL (m + 1) (letterE i) (pushL m (letterE j) ⟨rest, by simpa using hw⟩) := by
  rw [pushL]
  have hbad : isBad (j, true) (i, true) = true := by
    simp [isBad, hij]
  simp only [letterE, actL_apply, hbad, ↓reduceDIte]

lemma pushL_ED {m : ℕ} {i j : PNat} (hij : i < j) (rest : List Letter)
    (hw : (letterD i :: rest).length = m + 1) :
    pushL (m + 1) (letterE j) ⟨letterD i :: rest, hw⟩ =
      actL (m + 1) (letterD i) (pushL m (letterE j) ⟨rest, by simpa using hw⟩)
      - actL (m + 1) (letterD j) (pushL m (letterE i) ⟨rest, by simpa using hw⟩)
      + actL (m + 1) (letterE i) (pushL m (letterD j) ⟨rest, by simpa using hw⟩) := by
  rw [pushL]
  have hbad : isBad (j, true) (i, false) = true := by
    simp [isBad, hij]
  simp only [letterE, letterD, actL_apply, hbad, ↓reduceDIte]

/-- Combined statement of the 3 defining quadratic relations on `actL`, proved by strong induction
on `(n, letterRank a + letterRank b)`. -/
def RelProp (n : ℕ) (a b : Letter) : Prop :=
  ∀ w : SizedWord n,
    (∀ i j : PNat, i < j → a = letterD j → b = letterD i →
      actL (n + 1) (letterD j) (pushL n (letterD i) w) =
      actL (n + 1) (letterD i) (pushL n (letterD j) w)) ∧
    (∀ i j : PNat, i < j → a = letterE j → b = letterE i →
      actL (n + 1) (letterE j) (pushL n (letterE i) w) =
      actL (n + 1) (letterE i) (pushL n (letterE j) w)) ∧
    (∀ i j : PNat, i < j → a = letterE j → b = letterD i →
      actL (n + 1) (letterE j) (pushL n (letterD i) w) =
      actL (n + 1) (letterD i) (pushL n (letterE j) w)
      - actL (n + 1) (letterD j) (pushL n (letterE i) w)
      + actL (n + 1) (letterE i) (pushL n (letterD j) w))

lemma relProp_linear_DD {n : ℕ} {i j : PNat}
    (h : ∀ w : SizedWord n,
      actL (n + 1) (letterD j) (pushL n (letterD i) w) =
      actL (n + 1) (letterD i) (pushL n (letterD j) w))
    (v : SizedWord n →₀ ℝ) :
    actL (n + 1) (letterD j) (actL n (letterD i) v) =
    actL (n + 1) (letterD i) (actL n (letterD j) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    simp only [actL, Finsupp.linearCombination_single, map_smul]
    exact congrArg (c • ·) (h w)

lemma relProp_linear_EE {n : ℕ} {i j : PNat}
    (h : ∀ w : SizedWord n,
      actL (n + 1) (letterE j) (pushL n (letterE i) w) =
      actL (n + 1) (letterE i) (pushL n (letterE j) w))
    (v : SizedWord n →₀ ℝ) :
    actL (n + 1) (letterE j) (actL n (letterE i) v) =
    actL (n + 1) (letterE i) (actL n (letterE j) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single w c =>
    simp only [actL, Finsupp.linearCombination_single, map_smul]
    exact congrArg (c • ·) (h w)

lemma relProp_linear_ED {n : ℕ} {i j : PNat}
    (h : ∀ w : SizedWord n,
      actL (n + 1) (letterE j) (pushL n (letterD i) w) =
      actL (n + 1) (letterD i) (pushL n (letterE j) w)
      - actL (n + 1) (letterD j) (pushL n (letterE i) w)
      + actL (n + 1) (letterE i) (pushL n (letterD j) w))
    (v : SizedWord n →₀ ℝ) :
    actL (n + 1) (letterE j) (actL n (letterD i) v) =
    actL (n + 1) (letterD i) (actL n (letterE j) v)
    - actL (n + 1) (letterD j) (actL n (letterE i) v)
    + actL (n + 1) (letterE i) (actL n (letterD j) v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single w c =>
    simp only [actL, Finsupp.linearCombination_single, map_smul]
    rw [← smul_sub, ← smul_add]
    exact congrArg (c • ·) (h w)

lemma relProp_all : ∀ (p : ℕ × ℕ) (a b : Letter),
    letterRank a + letterRank b = p.2 → RelProp p.1 a b := by
  intro p
  induction p using WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) with
  | h p ih =>
    rcases p with ⟨n, s⟩
    intro a b hab w
    dsimp only at hab w ⊢
    -- helper accessors for IH on strictly smaller length or strictly smaller rank sum
    have ihDD_len : ∀ {m : ℕ}, m < n → ∀ {i j : PNat}, i < j → ∀ v : SizedWord m →₀ ℝ,
        actL (m + 1) (letterD j) (actL m (letterD i) v) =
        actL (m + 1) (letterD i) (actL m (letterD j) v) := fun {m} hm {i j} hij v =>
      relProp_linear_DD (fun u =>
        (ih (m, letterRank (letterD j) + letterRank (letterD i)) (Prod.Lex.left _ _ hm)
          (letterD j) (letterD i) rfl u).1 i j hij rfl rfl) v
    have ihEE_len : ∀ {m : ℕ}, m < n → ∀ {i j : PNat}, i < j → ∀ v : SizedWord m →₀ ℝ,
        actL (m + 1) (letterE j) (actL m (letterE i) v) =
        actL (m + 1) (letterE i) (actL m (letterE j) v) := fun {m} hm {i j} hij v =>
      relProp_linear_EE (fun u =>
        (ih (m, letterRank (letterE j) + letterRank (letterE i)) (Prod.Lex.left _ _ hm)
          (letterE j) (letterE i) rfl u).2.1 i j hij rfl rfl) v
    have ihED_len : ∀ {m : ℕ}, m < n → ∀ {i j : PNat}, i < j → ∀ v : SizedWord m →₀ ℝ,
        actL (m + 1) (letterE j) (actL m (letterD i) v) =
        actL (m + 1) (letterD i) (actL m (letterE j) v)
        - actL (m + 1) (letterD j) (actL m (letterE i) v)
        + actL (m + 1) (letterE i) (actL m (letterD j) v) := fun {m} hm {i j} hij v =>
      relProp_linear_ED (fun u =>
        (ih (m, letterRank (letterE j) + letterRank (letterD i)) (Prod.Lex.left _ _ hm)
          (letterE j) (letterD i) rfl u).2.2 i j hij rfl rfl) v
    have ihDD_rk : ∀ {i j : PNat}, i < j → letterRank (letterD j) + letterRank (letterD i) < s →
        ∀ v : SizedWord n →₀ ℝ,
        actL (n + 1) (letterD j) (actL n (letterD i) v) =
        actL (n + 1) (letterD i) (actL n (letterD j) v) := fun {i j} hij hrk v =>
      relProp_linear_DD (fun u =>
        (ih (n, letterRank (letterD j) + letterRank (letterD i)) (Prod.Lex.right _ hrk)
          (letterD j) (letterD i) rfl u).1 i j hij rfl rfl) v
    have ihEE_rk : ∀ {i j : PNat}, i < j → letterRank (letterE j) + letterRank (letterE i) < s →
        ∀ v : SizedWord n →₀ ℝ,
        actL (n + 1) (letterE j) (actL n (letterE i) v) =
        actL (n + 1) (letterE i) (actL n (letterE j) v) := fun {i j} hij hrk v =>
      relProp_linear_EE (fun u =>
        (ih (n, letterRank (letterE j) + letterRank (letterE i)) (Prod.Lex.right _ hrk)
          (letterE j) (letterE i) rfl u).2.1 i j hij rfl rfl) v
    have ihED_rk : ∀ {i j : PNat}, i < j → letterRank (letterE j) + letterRank (letterD i) < s →
        ∀ v : SizedWord n →₀ ℝ,
        actL (n + 1) (letterE j) (actL n (letterD i) v) =
        actL (n + 1) (letterD i) (actL n (letterE j) v)
        - actL (n + 1) (letterD j) (actL n (letterE i) v)
        + actL (n + 1) (letterE i) (actL n (letterD j) v) := fun {i j} hij hrk v =>
      relProp_linear_ED (fun u =>
        (ih (n, letterRank (letterE j) + letterRank (letterD i)) (Prod.Lex.right _ hrk)
          (letterE j) (letterD i) rfl u).2.2 i j hij rfl rfl) v
    refine ⟨?_, ?_, ?_⟩
    · -- Case 1: DD
      intro i j hij ha hb
      subst ha hb
      rcases w with ⟨wl, hw⟩
      cases n with
      | zero =>
        have hwl : wl = [] := List.eq_nil_of_length_eq_zero hw
        subst hwl
        rw [pushL, actL_single]
        change pushL (0 + 1) (letterD j) ⟨letterD i :: [], rfl⟩ =
               actL (0 + 1) (letterD i) (pushL 0 (letterD j) ⟨[], rfl⟩)
        rw [pushL_DD hij, pushL, actL_single]
      | succ m =>
        cases wl with
        | nil => simp at hw
        | cons c rest =>
          by_cases hbad : isBad (letterD i) c = true
          · -- c must be D k with k < i < j
            rcases c with ⟨k, ce⟩
            have hki : k < i := by
              simp only [isBad, letterD, Bool.and_eq_true] at hbad
              exact of_decide_eq_true hbad.1
            have hce : ce = false := by
              cases ce
              · rfl
              · simp [isBad, letterD] at hbad
            subst hce
            have hkj : k < j := lt_trans hki hij
            change actL (m + 2) (letterD j) (pushL (m + 1) (letterD i) ⟨letterD k :: rest, hw⟩) =
                   actL (m + 2) (letterD i) (pushL (m + 1) (letterD j) ⟨letterD k :: rest, hw⟩)
            rw [pushL_DD hki, pushL_DD hkj]
            have hr1 : letterRank (letterD j) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (i : ℕ) := hki; omega
            have hr2 : letterRank (letterD i) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (j : ℕ) := hkj; omega
            rw [ihDD_rk hkj hr1]
            have hrest : actL (m + 1) (letterD j) (pushL m (letterD i) ⟨rest, by simpa using hw⟩) =
                         actL (m + 1) (letterD i) (pushL m (letterD j) ⟨rest, by simpa using hw⟩) := by
              simpa [actL_single] using ihDD_len (Nat.lt_succ_self m) hij (Finsupp.single ⟨rest, by simpa using hw⟩ 1)
            rw [hrest, ← ihDD_rk hki hr2]
          · have hnb : isBad (letterD i) c = false := Bool.eq_false_iff.mpr hbad
            rw [pushL_of_not_bad _ _ _ _ hnb, actL_single]
            exact pushL_DD hij (c :: rest) _
    · -- Case 2: EE
      intro i j hij ha hb
      subst ha hb
      rcases w with ⟨wl, hw⟩
      cases n with
      | zero =>
        have hwl : wl = [] := List.eq_nil_of_length_eq_zero hw
        subst hwl
        rw [pushL, actL_single]
        change pushL (0 + 1) (letterE j) ⟨letterE i :: [], rfl⟩ =
               actL (0 + 1) (letterE i) (pushL 0 (letterE j) ⟨[], rfl⟩)
        rw [pushL_EE hij, pushL, actL_single]
      | succ m =>
        cases wl with
        | nil => simp at hw
        | cons c rest =>
          by_cases hbad : isBad (letterE i) c = true
          · rcases c with ⟨k, ce⟩
            have hki : k < i := by
              simp only [isBad, letterE, Bool.and_eq_true] at hbad
              exact of_decide_eq_true hbad.1
            have hkj : k < j := lt_trans hki hij
            let r : SizedWord m := ⟨rest, by simpa using hw⟩
            cases ce with
            | true =>
              -- EEE overlap
              change actL (m + 2) (letterE j) (pushL (m + 1) (letterE i) ⟨letterE k :: rest, hw⟩) =
                     actL (m + 2) (letterE i) (pushL (m + 1) (letterE j) ⟨letterE k :: rest, hw⟩)
              rw [pushL_EE hki, pushL_EE hkj]
              have hr1 : letterRank (letterE j) + letterRank (letterE k) < s := by
                rw [← hab]; simp [letterRank, letterD, letterE]
                have : (k : ℕ) < (i : ℕ) := hki; omega
              have hr2 : letterRank (letterE i) + letterRank (letterE k) < s := by
                rw [← hab]; simp [letterRank, letterD, letterE]
                have : (k : ℕ) < (j : ℕ) := hkj; omega
              rw [ihEE_rk hkj hr1]
              have hrest : actL (m + 1) (letterE j) (pushL m (letterE i) r) =
                           actL (m + 1) (letterE i) (pushL m (letterE j) r) := by
                simpa [actL_single] using ihEE_len (Nat.lt_succ_self m) hij (Finsupp.single r 1)
              rw [hrest, ← ihEE_rk hki hr2]
            | false =>
              -- EED overlap (E j, E i, D k with k < i < j)
              change actL (m + 2) (letterE j) (pushL (m + 1) (letterE i) ⟨letterD k :: rest, hw⟩) =
                     actL (m + 2) (letterE i) (pushL (m + 1) (letterE j) ⟨letterD k :: rest, hw⟩)
              rw [pushL_ED hki, pushL_ED hkj]
              simp only [map_add, map_sub]
              have hr_EjDk : letterRank (letterE j) + letterRank (letterD k) < s := by
                rw [← hab]; dsimp [letterRank, letterD, letterE]
                have : (k : ℕ) < (i : ℕ) := hki; omega
              have hr_EjDi : letterRank (letterE j) + letterRank (letterD i) < s := by
                rw [← hab]; dsimp [letterRank, letterD, letterE]; omega
              have hr_EjEk : letterRank (letterE j) + letterRank (letterE k) < s := by
                rw [← hab]; simp [letterRank, letterD, letterE]
                have : (k : ℕ) < (i : ℕ) := hki; omega
              have hr_EiDk : letterRank (letterE i) + letterRank (letterD k) < s := by
                rw [← hab]; simp [letterRank, letterD, letterE]
                have : (k : ℕ) < (j : ℕ) := hkj; omega
              have hr_EiEk : letterRank (letterE i) + letterRank (letterE k) < s := by
                rw [← hab]; simp [letterRank, letterD, letterE]
                have : (k : ℕ) < (j : ℕ) := hkj; omega
              rw [ihED_rk hkj hr_EjDk, ihED_rk hij hr_EjDi, ihEE_rk hkj hr_EjEk,
                  ihED_rk hki hr_EiDk, ihEE_rk hki hr_EiEk]
              have hrest_EjEi : actL (m + 1) (letterE j) (pushL m (letterE i) r) =
                                actL (m + 1) (letterE i) (pushL m (letterE j) r) := by
                simpa [actL_single] using ihEE_len (Nat.lt_succ_self m) hij (Finsupp.single r 1)
              have hrest_EjEk : actL (m + 1) (letterE j) (pushL m (letterE k) r) =
                                actL (m + 1) (letterE k) (pushL m (letterE j) r) := by
                simpa [actL_single] using ihEE_len (Nat.lt_succ_self m) hkj (Finsupp.single r 1)
              have hrest_EiEk : actL (m + 1) (letterE i) (pushL m (letterE k) r) =
                                actL (m + 1) (letterE k) (pushL m (letterE i) r) := by
                simpa [actL_single] using ihEE_len (Nat.lt_succ_self m) hki (Finsupp.single r 1)
              have hrest_EjDi : actL (m + 1) (letterE j) (pushL m (letterD i) r) =
                                actL (m + 1) (letterD i) (pushL m (letterE j) r)
                                - actL (m + 1) (letterD j) (pushL m (letterE i) r)
                                + actL (m + 1) (letterE i) (pushL m (letterD j) r) := by
                simpa [actL_single] using ihED_len (Nat.lt_succ_self m) hij (Finsupp.single r 1)
              rw [hrest_EjEi, hrest_EjEk, hrest_EiEk, hrest_EjDi]
              simp only [map_add, map_sub]
              abel
          · have hnb : isBad (letterE i) c = false := Bool.eq_false_iff.mpr hbad
            rw [pushL_of_not_bad _ _ _ _ hnb, actL_single]
            exact pushL_EE hij (c :: rest) _
    · -- Case 3: ED
      intro i j hij ha hb
      subst ha hb
      rcases w with ⟨wl, hw⟩
      cases n with
      | zero =>
        have hwl : wl = [] := List.eq_nil_of_length_eq_zero hw
        subst hwl
        rw [pushL, actL_single]
        change pushL (0 + 1) (letterE j) ⟨letterD i :: [], rfl⟩ =
               actL (0 + 1) (letterD i) (pushL 0 (letterE j) ⟨[], rfl⟩)
               - actL (0 + 1) (letterD j) (pushL 0 (letterE i) ⟨[], rfl⟩)
               + actL (0 + 1) (letterE i) (pushL 0 (letterD j) ⟨[], rfl⟩)
        rw [pushL_ED hij]
      | succ m =>
        cases wl with
        | nil => simp at hw
        | cons c rest =>
          by_cases hbad : isBad (letterD i) c = true
          · -- EDD overlap: c must be D k with k < i < j
            rcases c with ⟨k, ce⟩
            have hki : k < i := by
              simp only [isBad, letterD, Bool.and_eq_true] at hbad
              exact of_decide_eq_true hbad.1
            have hce : ce = false := by
              cases ce
              · rfl
              · simp [isBad, letterD] at hbad
            subst hce
            have hkj : k < j := lt_trans hki hij
            let r : SizedWord m := ⟨rest, by simpa using hw⟩
            change actL (m + 2) (letterE j) (pushL (m + 1) (letterD i) ⟨letterD k :: rest, hw⟩) =
                   actL (m + 2) (letterD i) (pushL (m + 1) (letterE j) ⟨letterD k :: rest, hw⟩)
                   - actL (m + 2) (letterD j) (pushL (m + 1) (letterE i) ⟨letterD k :: rest, hw⟩)
                   + actL (m + 2) (letterE i) (pushL (m + 1) (letterD j) ⟨letterD k :: rest, hw⟩)
            rw [pushL_DD hki, pushL_ED hkj, pushL_ED hki, pushL_DD hkj]
            simp only [map_add, map_sub]
            have hr_EjDk : letterRank (letterE j) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (i : ℕ) := hki; omega
            have hr_EiDk : letterRank (letterE i) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (j : ℕ) := hkj; omega
            have hr_DiDk : letterRank (letterD i) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (j : ℕ) := hkj; omega
            have hr_DjDk : letterRank (letterD j) + letterRank (letterD k) < s := by
              rw [← hab]; simp [letterRank, letterD, letterE]
              have : (k : ℕ) < (i : ℕ) := hki; omega
            have hr_DjDi : letterRank (letterD j) + letterRank (letterD i) < s := by
              rw [← hab]; dsimp [letterRank, letterD, letterE]; omega
            rw [ihED_rk hkj hr_EjDk, ihED_rk hki hr_EiDk]
            have hrest_EjDi : actL (m + 1) (letterE j) (pushL m (letterD i) r) =
                              actL (m + 1) (letterD i) (pushL m (letterE j) r)
                              - actL (m + 1) (letterD j) (pushL m (letterE i) r)
                              + actL (m + 1) (letterE i) (pushL m (letterD j) r) := by
              simpa [actL_single] using ihED_len (Nat.lt_succ_self m) hij (Finsupp.single r 1)
            have hrest_DjDi : actL (m + 1) (letterD j) (pushL m (letterD i) r) =
                              actL (m + 1) (letterD i) (pushL m (letterD j) r) := by
              simpa [actL_single] using ihDD_len (Nat.lt_succ_self m) hij (Finsupp.single r 1)
            rw [hrest_EjDi, hrest_DjDi]
            simp only [map_add, map_sub]
            rw [ihDD_rk hki hr_DiDk, ihDD_rk hkj hr_DjDk, ihDD_rk hij hr_DjDi]
            abel
          · have hnb : isBad (letterD i) c = false := Bool.eq_false_iff.mpr hbad
            rw [pushL_of_not_bad _ _ _ _ hnb, actL_single]
            exact pushL_ED hij (c :: rest) _

/-- Global left action of a letter on the vector space `List Letter →₀ ℝ`. -/
def pushList (a : Letter) (w : List Letter) : List Letter →₀ ℝ :=
  (pushL w.length a ⟨w, rfl⟩).mapDomain Subtype.val

def actOp (a : Letter) : Module.End ℝ (List Letter →₀ ℝ) :=
  Finsupp.linearCombination ℝ (pushList a)

lemma mapDomain_actL (n : ℕ) (a : Letter) (v : SizedWord n →₀ ℝ) :
    (actL n a v).mapDomain Subtype.val = actOp a (v.mapDomain Subtype.val) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, Finsupp.mapDomain_add, hx, hy]
  | single w c =>
    rcases w with ⟨wl, hw⟩
    subst hw
    simp [actL, actOp, pushList, Finsupp.linearCombination_single, Finsupp.mapDomain_single,
      Finsupp.mapDomain_smul]

lemma actOp_single (a : Letter) (w : List Letter) :
    actOp a (Finsupp.single w 1) = pushList a w := by
  simp [actOp]

lemma actOp_DD {i j : PNat} (hij : i < j) :
    actOp (letterD j) ∘ₗ actOp (letterD i) = actOp (letterD i) ∘ₗ actOp (letterD j) := by
  apply Finsupp.lhom_ext'
  intro w
  ext
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, actOp_single, pushList]
  rw [← mapDomain_actL, ← mapDomain_actL]
  congr 2
  exact (relProp_all (w.length, letterRank (letterD j) + letterRank (letterD i))
    (letterD j) (letterD i) rfl ⟨w, rfl⟩).1 i j hij rfl rfl

lemma actOp_EE {i j : PNat} (hij : i < j) :
    actOp (letterE j) ∘ₗ actOp (letterE i) = actOp (letterE i) ∘ₗ actOp (letterE j) := by
  apply Finsupp.lhom_ext'
  intro w
  ext
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, actOp_single, pushList]
  rw [← mapDomain_actL, ← mapDomain_actL]
  congr 2
  exact (relProp_all (w.length, letterRank (letterE j) + letterRank (letterE i))
    (letterE j) (letterE i) rfl ⟨w, rfl⟩).2.1 i j hij rfl rfl

lemma actOp_ED {i j : PNat} (hij : i < j) :
    actOp (letterE j) ∘ₗ actOp (letterD i) =
    actOp (letterD i) ∘ₗ actOp (letterE j)
    - actOp (letterD j) ∘ₗ actOp (letterE i)
    + actOp (letterE i) ∘ₗ actOp (letterD j) := by
  apply Finsupp.lhom_ext'
  intro w
  ext
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
    Finsupp.lsingle_apply, actOp_single, pushList]
  rw [← mapDomain_actL, ← mapDomain_actL, ← mapDomain_actL, ← mapDomain_actL]
  rw [← Finsupp.mapDomain_sub, ← Finsupp.mapDomain_add]
  congr 2
  exact (relProp_all (w.length, letterRank (letterE j) + letterRank (letterD i))
    (letterE j) (letterD i) rfl ⟨w, rfl⟩).2.2 i j hij rfl rfl

section Rep

local instance packedNormalWordsLieRing {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing
local instance packedNormalWordsLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

/-- Quotient lift of a Lie algebra homomorphism across a `LieIdeal`. -/
def liftLieQuot {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (I : LieIdeal ℝ L) (f : L →ₗ⁅ℝ⁆ L') (h : I ≤ f.ker) : (L ⧸ I) →ₗ⁅ℝ⁆ L' :=
  { I.toSubmodule.liftQ f.toLinearMap h with
    map_lie' := by
      intro x y
      refine Quotient.inductionOn₂' x y fun a b => ?_
      change f ⁅a, b⁆ = ⁅f a, f b⁆
      exact f.map_lie a b }

lemma liftLieQuot_mkQ {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (I : LieIdeal ℝ L) (f : L →ₗ⁅ℝ⁆ L') (h : I ≤ f.ker) (x : L) :
    liftLieQuot I f h (I.mkQ x) = f x := rfl

/-- The Lie algebra representation `Ambient →ₗ⁅ℝ⁆ Module.End ℝ (List Letter →₀ ℝ)`. -/
def ambientFreeRep : AmbientFree →ₗ⁅ℝ⁆ Module.End ℝ (List Letter →₀ ℝ) :=
  FreeLieAlgebra.lift ℝ fun
    | Sum.inl i => actOp (letterD i)
    | Sum.inr i => actOp (letterE i)

lemma ambientFreeRep_kills_relators : ambientIdeal ≤ ambientFreeRep.ker := by
  rw [ambientIdeal, LieSubmodule.lieSpan_le]
  intro r hr
  change r ∈ ambientFreeRep.ker
  rw [LieHom.mem_ker]
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · -- [D i, D j]
    simp only [ambientFreeRep, D, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [actOp_DD hij, sub_self]
    · exact sub_self _
    · rw [actOp_DD hji, sub_self]
  · -- [E i, E j]
    simp only [ambientFreeRep, E, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [actOp_EE hij, sub_self]
    · exact sub_self _
    · rw [actOp_EE hji, sub_self]
  · -- [D i, E j] - [D j, E i]
    simp only [ambientFreeRep, D, E, map_sub, LieHom.map_lie, FreeLieAlgebra.lift_of_apply,
      LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [actOp_ED hij]; abel
    · exact sub_self _
    · rw [actOp_ED hji]; abel

/-- Induced representation of `Ambient` and its enveloping algebra `U(g)`. -/
def ambientRep : Ambient →ₗ⁅ℝ⁆ Module.End ℝ (List Letter →₀ ℝ) :=
  liftLieQuot ambientIdeal ambientFreeRep ambientFreeRep_kills_relators

def envRep : UniversalEnvelopingAlgebra ℝ Ambient →ₐ[ℝ] Module.End ℝ (List Letter →₀ ℝ) :=
  UniversalEnvelopingAlgebra.lift ℝ ambientRep

def letterToUg (a : Letter) : UniversalEnvelopingAlgebra ℝ Ambient :=
  UniversalEnvelopingAlgebra.ι ℝ <| ambientIdeal.mkQ <|
    if a.2 then E a.1 else D a.1

def wordToUg : List Letter → UniversalEnvelopingAlgebra ℝ Ambient
  | [] => 1
  | a :: rest => letterToUg a * wordToUg rest

lemma envRep_letterToUg (a : Letter) : envRep (letterToUg a) = actOp a := by
  rcases a with ⟨i, b⟩
  cases b
  · simp only [letterToUg, Bool.false_eq_true, ite_false, envRep,
      UniversalEnvelopingAlgebra.lift_ι_apply, ambientRep, liftLieQuot_mkQ,
      ambientFreeRep, D, FreeLieAlgebra.lift_of_apply, letterD]
  · simp only [letterToUg, ite_true, envRep,
      UniversalEnvelopingAlgebra.lift_ι_apply, ambientRep, liftLieQuot_mkQ,
      ambientFreeRep, E, FreeLieAlgebra.lift_of_apply, letterE]

lemma envRep_wordToUg_normal : ∀ w : List Letter, isNormal w = true →
    envRep (wordToUg w) (Finsupp.single [] 1) = Finsupp.single w 1
  | [], _ => by simp [wordToUg]
  | [a], _ => by
    simp only [wordToUg, mul_one, envRep_letterToUg, actOp_single, pushList, List.length_nil]
    rw [pushL]
    simp [swCons, swNil, Finsupp.mapDomain_single]
  | a :: b :: rest, h => by
    have hnb : isBad a b = false := by
      simp only [isNormal, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1
    have hrest : isNormal (b :: rest) = true := by
      simp only [isNormal, Bool.and_eq_true] at h
      exact h.2
    rw [wordToUg, map_mul, Module.End.mul_apply, envRep_wordToUg_normal (b :: rest) hrest,
        envRep_letterToUg, actOp_single, pushList]
    have hpush : pushL (b :: rest).length a ⟨b :: rest, rfl⟩ =
        Finsupp.single (swCons a ⟨b :: rest, rfl⟩) 1 :=
      pushL_of_not_bad a b rest (rfl : (b :: rest).length = rest.length + 1) hnb
    rw [hpush]
    simp [swCons, Finsupp.mapDomain_single]

/-- All normal words are linearly independent in `U(g)`. -/
theorem linearIndependent_normal_words :
    LinearIndependent ℝ (fun w : { w : List Letter // isNormal w = true } => wordToUg w.1) := by
  rw [linearIndependent_iff']
  intro s g hg w hw
  have h1 : envRep (∑ x ∈ s, g x • wordToUg x.1) (Finsupp.single [] 1) = 0 := by
    rw [hg, map_zero, LinearMap.zero_apply]
  have h2 : (∑ x ∈ s, g x • Finsupp.single x.1 (1 : ℝ)) w.1 = 0 := by
    have hsum : envRep (∑ x ∈ s, g x • wordToUg x.1) (Finsupp.single [] 1) =
        ∑ x ∈ s, g x • Finsupp.single x.1 (1 : ℝ) := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [envRep_wordToUg_normal x.1 x.2]
    rw [← hsum, h1, Finsupp.zero_apply]
  rw [Finsupp.finsetSum_apply] at h2
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply] at h2
  rw [Finset.sum_eq_single w] at h2
  · simpa using h2
  · intro x _ hxw
    have : x.1 ≠ w.1 := fun h => hxw (Subtype.ext h)
    simp [this]
  · intro hnw; exact absurd hw hnw

end Rep

end

end OMA.P_mo_464808

-- Module NormalCount

namespace OMA.P_mo_464808

noncomputable section

/-- The exact number of multilinear normal words of content `[n]`: `L n = ∑_{j=0}^n n! / j!`. -/
def LSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * LSeq n + 1

/-- Exact multilinear dimension of `g` on content `[n]` (for `n ≥ 1`): `2` for `n = 1`, `(n-1)!` for `n ≥ 2`. -/
def dExact (n : ℕ) : ℕ :=
  if n = 0 then 0 else if n = 1 then 2 else (n - 1).factorial

lemma LSeq_div_fact (n : ℕ) :
    (LSeq n : ℚ) / (n.factorial : ℚ) = ∑ j ∈ Finset.range (n + 1), (1 : ℚ) / (j.factorial : ℚ) := by
  induction n with
  | zero => simp [LSeq]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [LSeq, Nat.factorial_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    field_simp [hnf, hn1]

lemma alt_sum_k_plus_one (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) / (k.factorial : ℚ)) =
      (-1 : ℚ) ^ m / (m.factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [hmf, hm1]
    push_cast
    ring

/-- The alternating binomial recurrence satisfied by `LSeq`: for `n ≥ 1`,
`∑_{k=0}^n (-1)^k * C(n, k) * (k + 1) * LSeq (n - k) = 0`. -/
theorem LSeq_alt_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ k * (n.choose k : ℤ) * ((k + 1 : ℕ) : ℤ) * (LSeq (n - k) : ℤ)) = 0 := by
  suffices hq :
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (n.choose k : ℚ) * ((k + 1 : ℕ) : ℚ) * (LSeq (n - k) : ℚ)) = 0 by
    exact_mod_cast hq
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  suffices hdiv :
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * (n.choose k : ℚ) * ((k + 1 : ℕ) : ℚ) * (LSeq (n - k) : ℚ))) /
      (n.factorial : ℚ) = 0 by
    exact (div_eq_zero_iff.mp hdiv).resolve_right hnf
  rw [Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ k * (n.choose k : ℚ) * ((k + 1 : ℕ) : ℚ) * (LSeq (n - k) : ℚ)) / (n.factorial : ℚ) =
      ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (n - k + 1), (1 : ℚ) / (j.factorial : ℚ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← LSeq_div_fact (n - k)]
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    have hchk : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [← hch]
    field_simp [hkf, hnkf, hchk]
  rw [Finset.sum_congr rfl hterm]
  have hswap :
      (∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) / (k.factorial : ℚ)) *
          ∑ j ∈ Finset.range (n - k + 1), (1 : ℚ) / (j.factorial : ℚ)) =
      ∑ j ∈ Finset.range (n + 1),
        ((1 : ℚ) / (j.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n - j + 1),
            ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) / (k.factorial : ℚ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨j, k⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨k, j⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro ⟨k, j⟩ _
      dsimp only
      ring
  rw [hswap]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      ((1 : ℚ) / (j.factorial : ℚ)) *
        (∑ k ∈ Finset.range (n - j + 1),
          ((-1 : ℚ) ^ k * ((k + 1 : ℕ) : ℚ) / (k.factorial : ℚ))) =
      ((n.choose j : ℚ) * (-1 : ℚ) ^ (n - j)) / (n.factorial : ℚ) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [alt_sum_k_plus_one (n - j)]
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hjf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnjf : ((n - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hchj : (n.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjn).ne'
    rw [← hch]
    field_simp [hjf, hnjf, hchj]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
  have hbin : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (-1 : ℚ) ^ (n - j) = 0 := by
    have h := add_pow (1 : ℚ) (-1 : ℚ) n
    simp only [add_neg_cancel, zero_pow (by omega : n ≠ 0), one_pow, one_mul] at h
    trans (∑ j ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - j) * (n.choose j : ℚ))
    · refine Finset.sum_congr rfl fun j _ => by ring
    · exact h.symm
  rw [hbin, zero_div]

/-- Recurrence for `LSeq` matching the Finpartition sum of `dExact`. -/
theorem LSeq_partition_recurrence (n : ℕ) :
    LSeq (n + 1) = ∑ k ∈ Finset.range (n + 1),
      n.choose k * dExact (k + 1) * LSeq (n - k) := by
  suffices hq : (LSeq (n + 1) : ℚ) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (dExact (k + 1) : ℚ) * (LSeq (n - k) : ℚ) by
    exact_mod_cast hq
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  suffices hdiv :
      (LSeq (n + 1) : ℚ) / (n.factorial : ℚ) =
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * (dExact (k + 1) : ℚ) * (LSeq (n - k) : ℚ)) / (n.factorial : ℚ) by
    exact (div_left_inj' hnf).mp hdiv
  rw [Finset.sum_div]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((n.choose k : ℚ) * (dExact (k + 1) : ℚ) * (LSeq (n - k) : ℚ)) / (n.factorial : ℚ) =
      (if k = 0 then (LSeq n : ℚ) / (n.factorial : ℚ) else 0) +
        (LSeq (n - k) : ℚ) / ((n - k).factorial : ℚ) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rcases k with _ | k
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, dExact, Nat.reduceEqDiff,
        ite_false, ite_true, Nat.cast_ofNat, Nat.sub_zero]
      ring
    · simp only [Nat.succ_ne_zero, ite_false, zero_add]
      have hd : dExact (k + 1 + 1) = (k + 1).factorial := by simp [dExact]
      have hchk : (n.choose (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      rw [hd, ← hch]
      field_simp [hkf, hnkf, hchk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have h0 : ∑ k ∈ Finset.range (n + 1),
      (if k = 0 then (LSeq n : ℚ) / (n.factorial : ℚ) else 0) =
      (LSeq n : ℚ) / (n.factorial : ℚ) := by
    rw [Finset.sum_ite_eq']
    simp
  rw [h0]
  have hrev : ∑ k ∈ Finset.range (n + 1), (LSeq (n - k) : ℚ) / ((n - k).factorial : ℚ) =
      ∑ m ∈ Finset.range (n + 1), (LSeq m : ℚ) / (m.factorial : ℚ) := by
    refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h
      dsimp only at h
      simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂; omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_range] at hm
      refine ⟨n - m, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · intro _ _; rfl
  rw [hrev]
  clear hterm h0 hrev hnf
  induction n with
  | zero => simp [LSeq]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep_lhs :
        (LSeq (n + 2) : ℚ) / ((n + 1).factorial : ℚ) -
        (LSeq (n + 1) : ℚ) / (n.factorial : ℚ) =
        (LSeq (n + 1) : ℚ) / ((n + 1).factorial : ℚ) +
        (1 : ℚ) / ((n + 1).factorial : ℚ) := by
      have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hL2 : (LSeq (n + 2) : ℚ) = ((n + 2 : ℕ) : ℚ) * (LSeq (n + 1) : ℚ) + 1 := by
        simp only [LSeq, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
        push_cast; ring
      rw [hL2, Nat.factorial_succ, Nat.cast_mul]
      field_simp [hnf, hn1]
      push_cast
      ring
    have hstep_rhs :
        (LSeq (n + 1) : ℚ) / ((n + 1).factorial : ℚ) -
        (LSeq n : ℚ) / (n.factorial : ℚ) =
        (1 : ℚ) / ((n + 1).factorial : ℚ) := by
      rw [LSeq_div_fact (n + 1), LSeq_div_fact n, Finset.sum_range_succ]
      ring
    linarith

/-- The set-partition weighted sum of `dExact` over any finite set `S` equals `LSeq S.card`. -/
theorem finpartition_sum_dExact :
    ∀ n : ℕ, ∀ S : Finset PNat, S.card = n →
      ∑ P : Finpartition S, ∏ B ∈ P.parts, dExact B.card = LSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    rcases n with _ | m
    · have hS : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hS
      let P0 : Finpartition (∅ : Finset PNat) :=
        { parts := ∅
          supIndep := by simp
          sup_parts := by simp
          bot_notMem := by simp }
      have huniq : ∀ P : Finpartition (∅ : Finset PNat), P = P0 := by
        intro P
        ext B
        simp only [P0, Finset.notMem_empty, iff_false]
        intro hB
        have hBe : B = ⊥ := Finset.subset_empty.mp (P.le hB)
        exact P.bot_notMem (hBe ▸ hB)
      rw [Finset.sum_eq_single P0]
      · simp [P0, LSeq]
      · intro P _ hne; exact absurd (huniq P) hne
      · intro h; exact absurd (Finset.mem_univ P0) h
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      let S' := S.erase a
      have hS'card : S'.card = m := by rw [Finset.card_erase_of_mem ha, hScard]; omega
      -- Group partitions by T = (P.part a).erase a ∈ S'.powerset
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S'.powerset)
        (g := fun P : Finpartition S => (P.part a).erase a)]
      swap
      · intro P _
        rw [Finset.mem_powerset]
        intro x hx
        rw [Finset.mem_erase] at hx ⊢
        exact ⟨hx.1, P.le (P.part_mem.mpr ha) hx.2⟩
      -- For each T ∈ S'.powerset, the fiber bijects with Finpartition (S' \ T)
      have hfiber : ∀ T ∈ S'.powerset,
          ∑ P ∈ Finset.univ.filter (fun P : Finpartition S => (P.part a).erase a = T),
            ∏ B ∈ P.parts, dExact B.card =
          dExact (T.card + 1) * LSeq (m - T.card) := by
        intro T hTmem
        have hTsub : T ⊆ S' := Finset.mem_powerset.mp hTmem
        have haT : a ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
        have hrest_card : (S' \ T).card = m - T.card := by
          rw [Finset.card_sdiff_of_subset hTsub, hS'card]
        have hrest_lt : m - T.card < m + 1 := by omega
        rw [← ih (m - T.card) hrest_lt (S' \ T) hrest_card, Finset.mul_sum]
        -- Bijection from Finpartition (S' \ T) to the fiber
        let mkP (Q : Finpartition (S' \ T)) : Finpartition S :=
          let B := insert a T
          have hBne : B ≠ ⊥ := Finset.insert_ne_empty a T
          have hdisjB : ∀ C ∈ Q.parts, Disjoint B C := by
            intro C hC
            rw [Finset.disjoint_left]
            intro x hxB hxC
            have hxrest := Q.le hC hxC
            rw [Finset.mem_sdiff, Finset.mem_erase] at hxrest
            rw [Finset.mem_insert] at hxB
            rcases hxB with rfl | hxT
            · exact hxrest.1.1 rfl
            · exact hxrest.2 hxT
          { parts := insert B Q.parts
            supIndep := by
              rw [Finset.supIndep_iff_pairwiseDisjoint]
              intro C hC D hD hCD
              rw [Finset.mem_coe, Finset.mem_insert] at hC hD
              rcases hC with rfl | hCQ <;> rcases hD with rfl | hDQ
              · exact absurd rfl hCD
              · exact hdisjB D hDQ
              · exact (hdisjB C hCQ).symm
              · exact Q.supIndep.pairwiseDisjoint hCQ hDQ hCD
            sup_parts := by
              rw [Finset.sup_insert, id_eq, Q.sup_parts]
              ext x
              change x ∈ insert a T ∪ (S.erase a \ T) ↔ x ∈ S
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ((rfl | hxT) | ⟨⟨_, hxS⟩, _⟩)
                · exact ha
                · exact (Finset.mem_erase.mp (hTsub hxT)).2
                · exact hxS
              · intro hxS
                by_cases hxa : x = a
                · exact Or.inl (Or.inl hxa)
                · by_cases hxT : x ∈ T
                  · exact Or.inl (Or.inr hxT)
                  · exact Or.inr ⟨⟨hxa, hxS⟩, hxT⟩
            bot_notMem := by
              rw [Finset.mem_insert, not_or]
              exact ⟨hBne.symm, Q.bot_notMem⟩ }
        have hBnotQ : ∀ Q : Finpartition (S' \ T), insert a T ∉ Q.parts := by
          intro Q hBQ
          have hx : a ∈ S' \ T := Q.le hBQ (Finset.mem_insert_self a T)
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 rfl
        have hmkP_part : ∀ Q : Finpartition (S' \ T), (mkP Q).part a = insert a T := by
          intro Q
          exact (mkP Q).eq_of_mem_parts ((mkP Q).part_mem.mpr ha) (Finset.mem_insert_self _ _)
            ((mkP Q).mem_part ha) (Finset.mem_insert_self a T)
        symm
        refine Finset.sum_nbij mkP ?_ ?_ ?_ ?_
        · intro Q _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmkP_part]
          exact Finset.erase_insert haT
        · intro Q₁ _ Q₂ _ hEq
          ext C
          have hparts : insert (insert a T) Q₁.parts = insert (insert a T) Q₂.parts :=
            congrArg Finpartition.parts hEq
          have hmem : C ∈ insert (insert a T) Q₁.parts ↔ C ∈ insert (insert a T) Q₂.parts := by
            rw [hparts]
          simp only [Finset.mem_insert] at hmem
          constructor
          · intro hC1
            have hne : C ≠ insert a T := fun h => hBnotQ Q₁ (h ▸ hC1)
            exact (hmem.mp (Or.inr hC1)).resolve_left hne
          · intro hC2
            have hne : C ≠ insert a T := fun h => hBnotQ Q₂ (h ▸ hC2)
            exact (hmem.mpr (Or.inr hC2)).resolve_left hne
        · intro P hP
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          have hPa : P.part a = insert a T := by
            rw [← hP, Finset.insert_erase (P.mem_part ha)]
          have hsup : (P.parts.erase (P.part a)).sup id = S' \ T := by
            ext x
            simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff, S']
            constructor
            · rintro ⟨C, ⟨hCP, hCmem⟩, hxC⟩
              have hxS : x ∈ S := P.le hCmem hxC
              have hdisj : Disjoint C (P.part a) :=
                P.supIndep.pairwiseDisjoint hCmem (P.part_mem.mpr ha) hCP
              have hxnotB : x ∉ P.part a := Finset.disjoint_left.mp hdisj hxC
              refine ⟨⟨fun hxa => hxnotB (hxa.symm ▸ P.mem_part ha), hxS⟩, fun hxT => ?_⟩
              exact hxnotB (hPa.symm ▸ Finset.mem_insert_of_mem hxT)
            · rintro ⟨⟨hxa, hxS⟩, hxnotT⟩
              have hxnotB : x ∉ P.part a := by
                rw [hPa, Finset.mem_insert]
                rintro (rfl | hxT)
                · exact hxa rfl
                · exact hxnotT hxT
              refine ⟨P.part x, ⟨fun h => hxnotB (h ▸ P.mem_part hxS), P.part_mem.mpr hxS⟩,
                P.mem_part hxS⟩
          refine ⟨P.ofSubset (Finset.erase_subset _ _) hsup, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          ext C
          simp only [mkP, Finpartition.ofSubset_parts, Finset.mem_insert, Finset.mem_erase]
          rw [← hPa]
          constructor
          · rintro (rfl | ⟨_, hC⟩); exact P.part_mem.mpr ha; exact hC
          · intro hC; by_cases h : C = P.part a; exact Or.inl h; exact Or.inr ⟨h, hC⟩
        · intro Q _
          change dExact (T.card + 1) * ∏ B ∈ Q.parts, dExact B.card =
                 ∏ B ∈ insert (insert a T) Q.parts, dExact B.card
          rw [Finset.prod_insert (hBnotQ Q), Finset.card_insert_of_notMem haT]
      rw [Finset.sum_congr rfl hfiber]
      -- Group subsets T ∈ S'.powerset by card k ∈ range (m + 1)
      rw [← Finset.sum_fiberwise_of_maps_to (s := S'.powerset) (t := Finset.range (m + 1))
        (g := Finset.card)]
      swap
      · intro T hT
        rw [Finset.mem_range, Nat.lt_succ_iff]
        rw [← hS'card]
        exact Finset.card_le_card (Finset.mem_powerset.mp hT)
      rw [LSeq_partition_recurrence m]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcard_eq : (S'.powerset.filter (fun T => T.card = k)).card = m.choose k := by
        rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard, hS'card]
      rw [Finset.sum_const_nat (fun T hT => by
        rw [(Finset.mem_filter.mp hT).2]), hcard_eq]
      ring

/-! ### Multilinear Normal Words and Chains (Proposition 8.2 at `y = z = 1`) -/

def isChain : List Letter → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => isBad a b && isChain (b :: rest)

def isMultilinear (S : Finset PNat) (w : List Letter) : Prop :=
  (w.map Prod.fst).Nodup ∧ ∀ i : PNat, i ∈ w.map Prod.fst ↔ i ∈ S

instance decIsMultilinear (S : Finset PNat) (w : List Letter) : Decidable (isMultilinear S w) := by
  unfold isMultilinear
  have : (∀ i : PNat, i ∈ w.map Prod.fst ↔ i ∈ S) ↔ (w.map Prod.fst).toFinset = S := by
    constructor
    · intro h; ext i; simpa using h i
    · intro h i; rw [← h]; simp
  exact decidable_of_iff ((w.map Prod.fst).Nodup ∧ (w.map Prod.fst).toFinset = S)
    (and_congr_right fun _ => this.symm)

lemma isMultilinear_length {S : Finset PNat} {w : List Letter} (h : isMultilinear S w) :
    w.length = S.card := by
  have hfs : (w.map Prod.fst).toFinset = S := by
    ext i; simpa using h.2 i
  rw [← hfs, List.toFinset_card_of_nodup h.1, List.length_map]

/-- Finite set of all multilinear words with index set `S`. -/
def mlWords (S : Finset PNat) : Finset (List Letter) :=
  (S.toList.permutations.toFinset).biUnion fun p =>
    (Fintype.piFinset fun _ : Fin p.length => (Finset.univ : Finset Bool)).image fun bs =>
      List.ofFn fun idx : Fin p.length => (p.get idx, bs idx)

lemma mem_mlWords {S : Finset PNat} {w : List Letter} :
    w ∈ mlWords S ↔ isMultilinear S w := by
  simp only [mlWords, Finset.mem_biUnion, List.mem_toFinset, List.mem_permutations,
    Finset.mem_image, Fintype.mem_piFinset, Finset.mem_univ]
  constructor
  · rintro ⟨p, hp, bs, _, rfl⟩
    have hmap : (List.ofFn fun idx : Fin p.length => (p.get idx, bs idx)).map Prod.fst = p := by
      rw [List.map_ofFn]
      exact List.ofFn_get p
    rw [isMultilinear, hmap]
    refine ⟨hp.nodup_iff.mpr S.nodup_toList, fun i => ?_⟩
    rw [hp.mem_iff, Finset.mem_toList]
  · intro ⟨hnod, hmem⟩
    refine ⟨w.map Prod.fst, ?_, fun idx => (w.get (idx.cast (List.length_map _))).2,
      fun _ => trivial, ?_⟩
    · rw [List.perm_ext_iff_of_nodup hnod S.nodup_toList]
      intro i
      rw [hmem, Finset.mem_toList]
    · apply List.ext_get
      · simp
      · intro k h1 h2
        simp [List.getElem_ofFn]

def normalWords (S : Finset PNat) : Finset (List Letter) :=
  (mlWords S).filter fun w => isNormal w = true

def chains (S : Finset PNat) : Finset (List Letter) :=
  (mlWords S).filter fun w => isChain w = true

lemma isNormal_tail {a : Letter} {w : List Letter} (h : isNormal (a :: w) = true) :
    isNormal w = true := by
  cases w with
  | nil => rfl
  | cons b rest =>
    simp only [isNormal, Bool.and_eq_true] at h
    exact h.2

lemma isChain_dropLast {c : List Letter} {l : Letter} (h : isChain (c ++ [l]) = true) :
    isChain c = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.cons_append, isChain, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, ih h.2⟩

lemma isChain_append_singleton {c : List Letter} {f : Letter}
    (hc : isChain c = true) (hpair : ∀ hne : c ≠ [], isBad (c.getLast hne) f = true) :
    isChain (c ++ [f]) = true := by
  induction c with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, isChain, Bool.and_true]
      exact hpair (List.cons_ne_nil a [])
    | cons b rest' =>
      simp only [isChain, Bool.and_eq_true] at hc
      simp only [List.cons_append, isChain, Bool.and_eq_true]
      refine ⟨hc.1, ih hc.2 fun hne => ?_⟩
      simpa [List.getLast_cons hne] using hpair (List.cons_ne_nil a _)

lemma isChain_getLast_bad {c : List Letter} {l : Letter}
    (h : isChain (c ++ [l]) = true) (hne : c ≠ []) :
    isBad (c.getLast hne) l = true := by
  induction c with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simpa [isChain] using h
    | cons b rest' =>
      simp only [List.cons_append, isChain, Bool.and_eq_true] at h
      simpa [List.getLast_cons (List.cons_ne_nil b rest')] using ih h.2 (List.cons_ne_nil b rest')

lemma isChain_fst_sorted : ∀ w : List Letter, isChain w = true → (w.map Prod.fst).Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isChain, Bool.and_eq_true] at h
    have hba : b.1 < a.1 := by
      simp only [isBad, Bool.and_eq_true] at h
      exact of_decide_eq_true h.1.1
    have ih := isChain_fst_sorted (b :: rest) h.2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hxrest
    · exact hba
    · exact lt_trans (List.rel_of_pairwise_cons ih hxrest) hba

lemma isChain_bools_no_ft : ∀ w : List Letter, isChain w = true →
    (w.map Prod.snd).Pairwise (fun x y => x = true ∨ y = false)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isChain, Bool.and_eq_true] at h
    have hab : a.2 = true ∨ b.2 = false := by
      simp only [isBad, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        beq_eq_false_iff_ne] at h
      cases ha : a.2 <;> cases hb : b.2 <;> simp_all
    have ih := isChain_bools_no_ft (b :: rest) h.2
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hxrest
    · exact hab
    · rcases hab with ha | hb
      · exact Or.inl ha
      · have hbx := List.rel_of_pairwise_cons ih hxrest
        rcases hbx with hb' | hx'
        · rw [hb] at hb'; cases hb'
        · exact Or.inr hx'

lemma bool_list_eq_replicate : ∀ bs : List Bool,
    bs.Pairwise (fun x y => x = true ∨ y = false) →
    ∃ k ≤ bs.length, bs = List.replicate k true ++ List.replicate (bs.length - k) false
  | [], _ => ⟨0, le_rfl, rfl⟩
  | true :: rest, h => by
    obtain ⟨k, hk, heq⟩ := bool_list_eq_replicate rest (List.Pairwise.of_cons h)
    refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
    simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.replicate_succ, List.cons_append]
    exact congrArg (true :: ·) heq
  | false :: rest, h => by
    have hall : ∀ x ∈ rest, x = false := by
      intro x hx
      rcases List.rel_of_pairwise_cons h hx with hf | hx'
      · cases hf
      · exact hx'
    refine ⟨0, Nat.zero_le _, ?_⟩
    simp only [List.replicate_zero, List.nil_append, Nat.sub_zero, List.length_cons]
    exact List.eq_replicate_iff.mpr ⟨rfl, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · exact hall x hx'⟩

lemma isChain_zip_of_gt : ∀ (is : List PNat) (bs : List Bool),
    is.length = bs.length → is.Pairwise (· > ·) →
    bs.Pairwise (fun x y => x = true ∨ y = false) →
    isChain (is.zip bs) = true
  | [], [], _, _, _ => rfl
  | [_], [_], _, _, _ => rfl
  | a :: b :: is, x :: y :: bs, hlen, his, hbs => by
    simp only [List.zip_cons_cons, isChain, Bool.and_eq_true]
    have hba : b < a := List.rel_of_pairwise_cons his List.mem_cons_self
    have hxy : x = true ∨ y = false := List.rel_of_pairwise_cons hbs List.mem_cons_self
    refine ⟨?_, isChain_zip_of_gt (b :: is) (y :: bs) (by simpa using hlen)
      (List.Pairwise.of_cons his) (List.Pairwise.of_cons hbs)⟩
    simp only [isBad, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨hba, ?_⟩
    rcases hxy with rfl | rfl <;> simp
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | [_], _ :: _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _ :: _, [_], hlen, _, _ => by simp at hlen

lemma pairwise_replicate_tf (a b : ℕ) :
    (List.replicate a true ++ List.replicate b false).Pairwise (fun x y => x = true ∨ y = false) := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · exact List.pairwise_replicate.mpr (Or.inr (Or.inl rfl))
  · exact List.pairwise_replicate.mpr (Or.inr (Or.inr rfl))
  · intro x hx y hy
    rw [List.mem_replicate] at hx hy
    exact Or.inl hx.2

lemma list_zip_fst_snd : ∀ w : List Letter, (w.map Prod.fst).zip (w.map Prod.snd) = w
  | [] => rfl
  | (a, b) :: t => congrArg ((a, b) :: ·) (list_zip_fst_snd t)

/-- Lemma 8.1 at `y = z = 1`: there are exactly `|S| + 1` chains of content `S`. -/
lemma card_chains (S : Finset PNat) : (chains S).card = S.card + 1 := by
  let idxList : List PNat := S.sort (· ≥ ·)
  have hidx_len : idxList.length = S.card := S.length_sort _
  have hidx_nodup : idxList.Nodup := S.sort_nodup _
  have hidx_mem : ∀ i, i ∈ idxList ↔ i ∈ S := fun i => S.mem_sort _
  have hidx_gt : idxList.Pairwise (· > ·) :=
    ((S.pairwise_sort (· ≥ ·)).and hidx_nodup).imp fun h => lt_of_le_of_ne h.1 (Ne.symm h.2)
  let f : ℕ → List Letter := fun k =>
    idxList.zip (List.replicate k true ++ List.replicate (S.card - k) false)
  have hf_card : (Finset.range (S.card + 1)).card = S.card + 1 := Finset.card_range _
  rw [← hf_card]
  symm
  refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
  · intro k hk
    have hkS : k ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hblen : (List.replicate k true ++ List.replicate (S.card - k) false).length = S.card := by
      simp [hkS]
    simp only [chains, Finset.mem_filter, mem_mlWords]
    refine ⟨?_, isChain_zip_of_gt idxList _ (by omega) hidx_gt (pairwise_replicate_tf k (S.card - k))⟩
    have hfst : (f k).map Prod.fst = idxList :=
      List.map_fst_zip (l₁ := idxList) (le_of_eq (by rw [hidx_len, hblen]))
    rw [isMultilinear, hfst]
    exact ⟨hidx_nodup, hidx_mem⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁S : k₁ ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have hk₂S : k₂ ≤ S.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    have hsnd : (f k₁).map Prod.snd = (f k₂).map Prod.snd := congrArg (List.map Prod.snd) heq
    have hlen1 : (List.replicate k₁ true ++ List.replicate (S.card - k₁) false).length ≤ idxList.length := by
      simp [hidx_len, hk₁S]
    have hlen2 : (List.replicate k₂ true ++ List.replicate (S.card - k₂) false).length ≤ idxList.length := by
      simp [hidx_len, hk₂S]
    have h1 := List.map_snd_zip (l₁ := idxList) hlen1
    have h2 := List.map_snd_zip (l₁ := idxList) hlen2
    dsimp only [f] at hsnd
    rw [h1, h2] at hsnd
    have hcnt := congrArg (List.count true) hsnd
    simp [List.count_append, List.count_replicate] at hcnt
    exact hcnt
  · intro w hw
    simp only [chains, Finset.mem_filter, mem_mlWords] at hw
    rcases hw with ⟨hml, hch⟩
    have hwfst_gt : (w.map Prod.fst).Pairwise (· > ·) := isChain_fst_sorted w hch
    have hwfst_eq : w.map Prod.fst = idxList := by
      have hperm : (w.map Prod.fst).Perm idxList := by
        rw [List.perm_ext_iff_of_nodup hml.1 hidx_nodup]
        intro i; rw [hml.2, hidx_mem]
      exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1)
        (hwfst_gt.imp fun h => le_of_lt h) (S.pairwise_sort (· ≥ ·))
    obtain ⟨k, hk, hwsnd_eq⟩ := bool_list_eq_replicate (w.map Prod.snd) (isChain_bools_no_ft w hch)
    have hwlen : w.length = S.card := isMultilinear_length hml
    rw [List.length_map, hwlen] at hk hwsnd_eq
    refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ?_⟩
    change idxList.zip (List.replicate k true ++ List.replicate (S.card - k) false) = w
    rw [← hwfst_eq, ← hwsnd_eq]
    exact list_zip_fst_snd w

/-- Proposition 8.2 at `y = z = 1`: alternating signed count over `(chain, normal word)` pairs
vanishes for every nonempty `S`. -/
lemma normalWords_alt_sum {S : Finset PNat} (hS : S.Nonempty) :
    ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card * ((chains A).card : ℤ) * ((normalWords (S \ A)).card : ℤ) = 0 := by
  let Ω : Finset (Σ A : Finset PNat, List Letter × List Letter) :=
    S.powerset.sigma fun A => chains A ×ˢ normalWords (S \ A)
  have hsum_eq :
      ∑ A ∈ S.powerset, (-1 : ℤ) ^ A.card * ((chains A).card : ℤ) * ((normalWords (S \ A)).card : ℤ) =
      ∑ x ∈ Ω, (-1 : ℤ) ^ x.1.card := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum_eq]
  -- Fixed-point-free sign-reversing involution Φ on Ω
  let stepCaseI (c w : List Letter) : Bool :=
    match w with
    | [] => false
    | f :: _ =>
      match c.getLast? with
      | none => true
      | some last => isBad last f
  let phi : (Σ A : Finset PNat, List Letter × List Letter) →
            (Σ A : Finset PNat, List Letter × List Letter) := fun ⟨A, c, w⟩ =>
    match w with
    | f :: w' =>
      if stepCaseI c (f :: w') then
        ⟨insert f.1 A, (c ++ [f], w')⟩
      else
        match c.reverse with
        | [] => ⟨A, (c, f :: w')⟩ -- unreachable for S nonempty
        | l :: rev' => ⟨A.erase l.1, (rev'.reverse, l :: f :: w')⟩
    | [] =>
      match c.reverse with
      | [] => ⟨A, (c, [])⟩ -- unreachable for S nonempty
      | l :: rev' => ⟨A.erase l.1, (rev'.reverse, [l])⟩
  have hphi_mem : ∀ x ∈ Ω, phi x ∈ Ω := by
    rintro ⟨A, c, w⟩ hx
    simp only [Ω, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product,
      chains, normalWords, Finset.mem_filter, mem_mlWords] at hx ⊢
    rcases hx with ⟨hAS, ⟨hmlc, hchc⟩, ⟨hmlw, hnmw⟩⟩
    cases w with
    | cons f w' =>
      by_cases hI : stepCaseI c (f :: w') = true
      · simp only [phi, hI, ↓reduceIte]
        have hfS : f.1 ∈ S \ A := (hmlw.2 f.1).mp (by simp)
        have hfA : f.1 ∉ A := (Finset.mem_sdiff.mp hfS).2
        have hSdiff : S \ insert f.1 A = (S \ A).erase f.1 := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        refine ⟨Finset.insert_subset (Finset.mem_sdiff.mp hfS).1 hAS, ⟨?_, ?_⟩, ⟨?_, isNormal_tail hnmw⟩⟩
        · -- isMultilinear (insert f.1 A) (c ++ [f])
          constructor
          · rw [List.map_append, List.nodup_append]
            refine ⟨hmlc.1, by simp, fun i hi j hj => ?_⟩
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hj
            subst hj
            intro heq; subst heq
            exact hfA ((hmlc.2 f.1).mp hi)
          · intro i
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_singleton, Finset.mem_insert, hmlc.2, or_comm]
        · -- isChain (c ++ [f])
          refine isChain_append_singleton hchc fun hne => ?_
          simp only [stepCaseI, List.getLast?_eq_some_getLast hne] at hI
          exact hI
        · -- isMultilinear (S \ insert f.1 A) w'
          rw [hSdiff]
          have hnod_w : f.1 ∉ w'.map Prod.fst ∧ (w'.map Prod.fst).Nodup := by
            simpa [List.nodup_cons] using hmlw.1
          refine ⟨hnod_w.2, fun i => ?_⟩
          rw [Finset.mem_erase, ← hmlw.2]
          simp only [List.map_cons, List.mem_cons]
          constructor
          · intro hi; exact ⟨fun h => hnod_w.1 (h ▸ hi), Or.inr hi⟩
          · rintro ⟨hne, rfl | hi⟩
            · exact absurd rfl hne
            · exact hi
      · -- Case II with w = f :: w' nonempty: c must be nonempty (else stepCaseI would be true!)
        have hcne : c ≠ [] := by
          intro hc0; subst hc0
          exact hI (by simp [stepCaseI])
        have hrev_ne : c.reverse ≠ [] := by simpa using hcne
        obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil hrev_ne
        have hc_eq : c = rev'.reverse ++ [l] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hlast : c.getLast? = some l := by
          rw [hc_eq]; simp
        have hnb : isBad l f = false := by
          have hI' : stepCaseI c (f :: w') = false := Bool.eq_false_iff.mpr hI
          simpa [stepCaseI, hlast] using hI'
        simp only [phi, Bool.eq_false_iff.mpr hI, Bool.false_eq_true, ↓reduceIte, hrev]
        have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
        have hlS : l.1 ∈ S := hAS hlA
        have hSdiff : S \ A.erase l.1 = insert l.1 (S \ A) := by
          ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hil : i = l.1
          · subst hil; simp [hlS]
          · simp [hil]
        refine ⟨(Finset.erase_subset l.1 A).trans hAS, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · -- isMultilinear (A.erase l.1) rev'.reverse
          rw [hc_eq] at hmlc
          have hnod_c : (rev'.reverse.map Prod.fst).Nodup ∧ l.1 ∉ rev'.reverse.map Prod.fst := by
            have := hmlc.1
            rw [List.map_append, List.nodup_append] at this
            refine ⟨this.1, fun hmem => this.2.2 l.1 hmem l.1 (by simp) rfl⟩
          refine ⟨hnod_c.1, fun i => ?_⟩
          rw [Finset.mem_erase, ← hmlc.2]
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton]
          constructor
          · intro hi; exact ⟨fun h => hnod_c.2 (h ▸ hi), Or.inl hi⟩
          · rintro ⟨hne, hi | rfl⟩
            · exact hi
            · exact absurd rfl hne
        · rw [hc_eq] at hchc; exact isChain_dropLast hchc
        · -- isMultilinear (S \ A.erase l.1) (l :: f :: w')
          rw [hSdiff]
          have hlnotw : l.1 ∉ (f :: w').map Prod.fst := fun h =>
            (Finset.mem_sdiff.mp ((hmlw.2 l.1).mp h)).2 hlA
          refine ⟨List.nodup_cons.mpr ⟨hlnotw, hmlw.1⟩, fun i => ?_⟩
          rw [List.map_cons, List.mem_cons, Finset.mem_insert, hmlw.2]
        · simp [isNormal, hnb, hnmw]
    | nil =>
      -- w = []: c must be nonempty since S is nonempty
      have hcne : c ≠ [] := by
        intro hc0; subst hc0
        have hA0 : A = ∅ := by
          ext i; rw [← hmlc.2]; simp
        have hSA0 : S \ A = ∅ := by
          ext i; rw [← hmlw.2]; simp
        rw [hA0, Finset.sdiff_empty] at hSA0
        exact hS.ne_empty hSA0
      have hrev_ne : c.reverse ≠ [] := by simpa using hcne
      obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil hrev_ne
      have hc_eq : c = rev'.reverse ++ [l] := by
        have := congrArg List.reverse hrev
        simpa using this
      simp only [phi, hrev]
      have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
      have hlS : l.1 ∈ S := hAS hlA
      have hSdiff : S \ A.erase l.1 = insert l.1 (S \ A) := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        by_cases hil : i = l.1
        · subst hil; simp [hlS]
        · simp [hil]
      refine ⟨(Finset.erase_subset l.1 A).trans hAS, ⟨?_, ?_⟩, ⟨?_, rfl⟩⟩
      · rw [hc_eq] at hmlc
        have hnod_c : (rev'.reverse.map Prod.fst).Nodup ∧ l.1 ∉ rev'.reverse.map Prod.fst := by
          have := hmlc.1
          rw [List.map_append, List.nodup_append] at this
          refine ⟨this.1, fun hmem => this.2.2 l.1 hmem l.1 (by simp) rfl⟩
        refine ⟨hnod_c.1, fun i => ?_⟩
        rw [Finset.mem_erase, ← hmlc.2]
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
        constructor
        · intro hi; exact ⟨fun h => hnod_c.2 (h ▸ hi), Or.inl hi⟩
        · rintro ⟨hne, hi | rfl⟩
          · exact hi
          · exact absurd rfl hne
      · rw [hc_eq] at hchc; exact isChain_dropLast hchc
      · rw [hSdiff]
        have hSA0 : S \ A = ∅ := by ext i; rw [← hmlw.2]; simp
        rw [hSA0]
        constructor
        · simp
        · intro i; simp
  have hphi_inv : ∀ x ∈ Ω, phi (phi x) = x := by
    rintro ⟨A, c, w⟩ hx
    simp only [Ω, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product,
      chains, normalWords, Finset.mem_filter, mem_mlWords] at hx
    rcases hx with ⟨hAS, ⟨hmlc, hchc⟩, ⟨hmlw, hnmw⟩⟩
    cases w with
    | cons f w' =>
      by_cases hI : stepCaseI c (f :: w') = true
      · simp only [phi, hI, ↓reduceIte]
        have hfA : f.1 ∉ A := (Finset.mem_sdiff.mp ((hmlw.2 f.1).mp (by simp))).2
        have hrev_cf : (c ++ [f]).reverse = f :: c.reverse := by simp
        cases w' with
        | nil =>
          simp only [phi, hrev_cf, List.reverse_reverse, Finset.erase_insert hfA]
        | cons g w'' =>
          have hnb : isBad f g = false := by
            simp only [isNormal, Bool.and_eq_true, Bool.not_eq_true'] at hnmw
            exact hnmw.1
          have hstep2 : stepCaseI (c ++ [f]) (g :: w'') = false := by
            simp [stepCaseI, hnb]
          simp only [phi, hstep2, Bool.false_eq_true, ↓reduceIte, hrev_cf, List.reverse_reverse,
            Finset.erase_insert hfA]
      · have hcne : c ≠ [] := fun hc0 => hI (by subst hc0; simp [stepCaseI])
        obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil (by simpa using hcne : c.reverse ≠ [])
        have hc_eq : c = rev'.reverse ++ [l] := by have := congrArg List.reverse hrev; simpa using this
        have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
        have hstep2 : stepCaseI rev'.reverse (l :: f :: w') = true := by
          cases hrev' : rev'.reverse with
          | nil => simp [stepCaseI]
          | cons u us =>
            have hne' : rev'.reverse ≠ [] := by rw [hrev']; simp
            have hbad' : isBad (rev'.reverse.getLast hne') l = true := by
              rw [hc_eq] at hchc
              exact isChain_getLast_bad hchc hne'
            have hlast' : (u :: us).getLast? = some (rev'.reverse.getLast hne') := by
              rw [← hrev', List.getLast?_eq_some_getLast hne']
            simp only [stepCaseI, hlast']
            exact hbad'
        simp only [phi, Bool.eq_false_iff.mpr hI, Bool.false_eq_true, ↓reduceIte, hrev,
          hstep2, Finset.insert_erase hlA, ← hc_eq]
    | nil =>
      have hcne : c ≠ [] := by
        intro hc0; subst hc0
        have hA0 : A = ∅ := by ext i; rw [← hmlc.2]; simp
        have hSA0 : S \ A = ∅ := by ext i; rw [← hmlw.2]; simp
        rw [hA0, Finset.sdiff_empty] at hSA0
        exact hS.ne_empty hSA0
      obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil (by simpa using hcne : c.reverse ≠ [])
      have hc_eq : c = rev'.reverse ++ [l] := by have := congrArg List.reverse hrev; simpa using this
      have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
      have hstep2 : stepCaseI rev'.reverse [l] = true := by
        cases hrev' : rev'.reverse with
        | nil => simp [stepCaseI]
        | cons u us =>
          have hne' : rev'.reverse ≠ [] := by rw [hrev']; simp
          have hbad' : isBad (rev'.reverse.getLast hne') l = true := by
            rw [hc_eq] at hchc
            exact isChain_getLast_bad hchc hne'
          have hlast' : (u :: us).getLast? = some (rev'.reverse.getLast hne') := by
            rw [← hrev', List.getLast?_eq_some_getLast hne']
          simp only [stepCaseI, hlast']
          exact hbad'
      simp only [phi, hrev, hstep2, ↓reduceIte, Finset.insert_erase hlA, ← hc_eq]
  have hphi_sign : ∀ x ∈ Ω, (-1 : ℤ) ^ (phi x).1.card = -((-1 : ℤ) ^ x.1.card) := by
    rintro ⟨A, c, w⟩ hx
    simp only [Ω, Finset.mem_sigma, Finset.mem_powerset, Finset.mem_product,
      chains, normalWords, Finset.mem_filter, mem_mlWords] at hx
    rcases hx with ⟨hAS, ⟨hmlc, _⟩, ⟨hmlw, _⟩⟩
    cases w with
    | cons f w' =>
      by_cases hI : stepCaseI c (f :: w') = true
      · simp only [phi, hI, ↓reduceIte]
        have hfA : f.1 ∉ A := (Finset.mem_sdiff.mp ((hmlw.2 f.1).mp (by simp))).2
        rw [Finset.card_insert_of_notMem hfA, pow_succ]
        ring
      · have hcne : c ≠ [] := fun hc0 => hI (by subst hc0; simp [stepCaseI])
        obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil (by simpa using hcne : c.reverse ≠ [])
        have hc_eq : c = rev'.reverse ++ [l] := by have := congrArg List.reverse hrev; simpa using this
        have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
        simp only [phi, Bool.eq_false_iff.mpr hI, Bool.false_eq_true, ↓reduceIte, hrev]
        have hcard : (A.erase l.1).card + 1 = A.card := by
          rw [Finset.card_erase_of_mem hlA]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨l.1, hlA⟩)
        conv_rhs => rw [← hcard, pow_succ]
        ring
    | nil =>
      have hcne : c ≠ [] := by
        intro hc0; subst hc0
        have hA0 : A = ∅ := by ext i; rw [← hmlc.2]; simp
        have hSA0 : S \ A = ∅ := by ext i; rw [← hmlw.2]; simp
        rw [hA0, Finset.sdiff_empty] at hSA0
        exact hS.ne_empty hSA0
      obtain ⟨l, rev', hrev⟩ := List.exists_cons_of_ne_nil (by simpa using hcne : c.reverse ≠ [])
      have hc_eq : c = rev'.reverse ++ [l] := by have := congrArg List.reverse hrev; simpa using this
      have hlA : l.1 ∈ A := (hmlc.2 l.1).mp (by rw [hc_eq]; simp)
      simp only [phi, hrev]
      have hcard : (A.erase l.1).card + 1 = A.card := by
        rw [Finset.card_erase_of_mem hlA]; exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨l.1, hlA⟩)
      conv_rhs => rw [← hcard, pow_succ]
      ring
  have hdouble : ∑ x ∈ Ω, (-1 : ℤ) ^ x.1.card = -(∑ x ∈ Ω, (-1 : ℤ) ^ x.1.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij phi hphi_mem ?_ ?_ (fun x hx => by
      have hs := hphi_sign x hx; omega)
    · intro x hx y hy hxy
      have := congrArg phi hxy
      rwa [hphi_inv x hx, hphi_inv y hy] at this
    · intro y hy
      exact ⟨phi y, hphi_mem y hy, hphi_inv y hy⟩
  omega

/-- Exact count of multilinear normal words of content `S`: `|normalWords S| = LSeq |S|`. -/
theorem card_normalWords_eq : ∀ n : ℕ, ∀ S : Finset PNat, S.card = n →
    (normalWords S).card = LSeq n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard
    rcases n with _ | m
    · have hS : S = ∅ := Finset.card_eq_zero.mp hScard
      subst hS
      have hnw : normalWords ∅ = {[]} := by
        ext w
        simp only [normalWords, Finset.mem_filter, mem_mlWords, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hmem⟩, _⟩
          cases w with
          | nil => rfl
          | cons a _ => exact absurd ((hmem a.1).mp (by simp)) (Finset.notMem_empty _)
        · rintro rfl
          exact ⟨⟨List.nodup_nil, by simp⟩, rfl⟩
      rw [hnw]; simp [LSeq]
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have h1 := normalWords_alt_sum hSne
      have h2 := LSeq_alt_recurrence (n := m + 1) (by omega)
      -- Split off A = ∅ from h1 and k = 0 from h2
      have h1_split :
          ((normalWords S).card : ℤ) +
          ∑ A ∈ S.powerset.erase ∅,
            (-1 : ℤ) ^ A.card * ((A.card + 1 : ℕ) : ℤ) * ((LSeq (m + 1 - A.card) : ℕ) : ℤ) = 0 := by
        rw [← h1]
        have h0mem : (∅ : Finset PNat) ∈ S.powerset := Finset.empty_mem_powerset S
        rw [← Finset.add_sum_erase _ _ h0mem]
        have h0term : (-1 : ℤ) ^ (∅ : Finset PNat).card * ((chains ∅).card : ℤ) *
            ((normalWords (S \ ∅)).card : ℤ) = ((normalWords S).card : ℤ) := by
          rw [Finset.card_empty, card_chains, Finset.card_empty, Finset.sdiff_empty]
          simp
        rw [h0term]
        congr 1
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
        have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_erase.mp hA).2
        have hApos : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)
        have hrest_card : (S \ A).card = m + 1 - A.card := by
          rw [Finset.card_sdiff_of_subset hAS, hScard]
        rw [card_chains, ih (m + 1 - A.card) (by omega) (S \ A) hrest_card]
      -- Group the sum over S.powerset.erase ∅ by card k ∈ (range (m + 2)).erase 0
      have hgroup :
          ∑ A ∈ S.powerset.erase ∅,
            (-1 : ℤ) ^ A.card * ((A.card + 1 : ℕ) : ℤ) * ((LSeq (m + 1 - A.card) : ℕ) : ℤ) =
          ∑ k ∈ (Finset.range (m + 2)).erase 0,
            (-1 : ℤ) ^ k * ((m + 1).choose k : ℤ) * ((k + 1 : ℕ) : ℤ) * (LSeq (m + 1 - k) : ℤ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S.powerset.erase ∅)
          (t := (Finset.range (m + 2)).erase 0) (g := Finset.card)]
        swap
        · intro A hA
          rw [Finset.mem_erase] at hA ⊢
          refine ⟨Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hA.1), ?_⟩
          rw [Finset.mem_range, Nat.lt_succ_iff, ← hScard]
          exact Finset.card_le_card (Finset.mem_powerset.mp hA.2)
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hfilt : (S.powerset.erase ∅).filter (fun A => A.card = k) = S.powersetCard k := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨_, hAS⟩, hcard⟩; exact ⟨hAS, hcard⟩
          · rintro ⟨hAS, hcard⟩; exact ⟨⟨fun h => hk0 (hcard ▸ h ▸ Finset.card_empty), hAS⟩, hcard⟩
        rw [hfilt, Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2])]
        rw [Finset.sum_const, Finset.card_powersetCard, hScard, nsmul_eq_mul]
        ring
      rw [hgroup] at h1_split
      have h2_split :
          (LSeq (m + 1) : ℤ) +
          ∑ k ∈ (Finset.range (m + 2)).erase 0,
            (-1 : ℤ) ^ k * ((m + 1).choose k : ℤ) * ((k + 1 : ℕ) : ℤ) * (LSeq (m + 1 - k) : ℤ) = 0 := by
        rw [← h2]
        have h0mem : 0 ∈ Finset.range (m + 2) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp
      omega

/-! ### Right-Normed Bracket Count for `k_top` (`(n - 1)!` via 3-line telescoping sum) -/

/-- Exact telescoping identity for the number of right-normed brackets in `k_top` of content `[n]` (`n ≥ 2`):
`(n - 1) + ∑_{k=2}^{n-2} C(n - 1, k) * (k - 1) * (n - k - 1)! = (n - 1)!`. -/
theorem rightNormed_recurrence {n : ℕ} (hn : 2 ≤ n) :
    (n - 1) + ∑ k ∈ Finset.Icc 2 (n - 2), (n - 1).choose k * (k - 1) * (n - k - 1).factorial =
      (n - 1).factorial := by
  rcases eq_or_lt_of_le hn with rfl | h3
  · simp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h3) with rfl | h4
  · simp
  -- Now n ≥ 4
  suffices hq :
      ((n - 1 : ℕ) : ℚ) +
      ∑ k ∈ Finset.Icc 2 (n - 2),
        ((n - 1).choose k : ℚ) * ((k - 1 : ℕ) : ℚ) * ((n - k - 1).factorial : ℚ) =
      ((n - 1).factorial : ℚ) by
    exact_mod_cast hq
  have hterm : ∀ k ∈ Finset.Icc 2 (n - 2),
      ((n - 1).choose k : ℚ) * ((k - 1 : ℕ) : ℚ) * ((n - k - 1).factorial : ℚ) =
      ((n - 1).factorial : ℚ) *
        ((1 : ℚ) / ((k - 1).factorial : ℚ) - (1 : ℚ) / (k.factorial : ℚ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : k ≤ n - 1 := by omega
    have hch : ((n - 1).choose k : ℚ) * (k.factorial : ℚ) * ((n - 1 - k).factorial : ℚ) =
        ((n - 1).factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk1
    have hsub : n - k - 1 = n - 1 - k := by omega
    rw [hsub]
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkm1f : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    have hnkf : ((n - 1 - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - k))
    have hkfact : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      have hk0 : k ≠ 0 := by omega
      have : k.factorial = k * (k - 1).factorial := (Nat.mul_factorial_pred hk0).symm
      exact_mod_cast this
    have hksub : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    rw [← hch, hksub]
    field_simp [hkf, hkm1f, hnkf]
    rw [hkfact]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  -- Telescoping sum ∑_{k=2}^{n-2} (1/(k-1)! - 1/k!) = 1 - 1/(n-2)!
  have htele : ∀ m : ℕ, 2 ≤ m →
      ∑ k ∈ Finset.Icc 2 m, ((1 : ℚ) / ((k - 1).factorial : ℚ) - (1 : ℚ) / (k.factorial : ℚ)) =
        1 - (1 : ℚ) / (m.factorial : ℚ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htele (n - 2) (by omega)]
  have hnm2 : ((n - 1).factorial : ℚ) = ((n - 1 : ℕ) : ℚ) * ((n - 2).factorial : ℚ) := by
    have : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have h := Nat.mul_factorial_pred (n := n - 1) (by omega)
      simpa [show n - 1 - 1 = n - 2 by omega] using h.symm
    exact_mod_cast this
  have hnm2f : ((n - 2).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 2))
  rw [mul_sub, mul_one, hnm2]
  field_simp [hnm2f]
  ring

end

end OMA.P_mo_464808

-- Module Polarization

namespace OMA.P_mo_464808

noncomputable section

open OMA.S_mo_464808

/-! ### 1. Easy Inclusion and Quotient Map `θ : Subalg → Ambient` -/

/-- Quotient projection as a Lie algebra homomorphism (definitionally equal to `I.mkQ`). -/
def mkQLie {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) : L →ₗ⁅ℝ⁆ (L ⧸ I) :=
  { I.toSubmodule.mkQ with map_lie' := rfl }

lemma mkQLie_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) (x : L) :
    mkQLie I x = I.mkQ x := rfl

lemma mkQ_eq_zero_iff {L : Type*} [LieRing L] [LieAlgebra ℝ L] (I : LieIdeal ℝ L) (x : L) :
    I.mkQ x = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

def subIdeal : LieIdeal ℝ SubalgebraFree :=
  LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators

abbrev Subalg := SubalgebraFree ⧸ subIdeal

lemma subIdeal_le_ker : subIdeal ≤ substitution.ker := by
  rw [subIdeal, LieSubmodule.lieSpan_le]
  intro r hr
  change r ∈ substitution.ker
  rw [LieHom.mem_ker]
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
  · -- F i j - F j i ↦ [D i, E j] - [D j, E i] = 0
    rw [map_sub]
    simp only [substitution, F, FreeLieAlgebra.lift_of_apply, ← map_sub]
    rw [mkQ_eq_zero_iff]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨i, j, rfl⟩))
  · -- [ε i, ε j] ↦ [E i, E j] = 0
    rw [LieHom.map_lie]
    simp only [substitution, ε, FreeLieAlgebra.lift_of_apply]
    change (mkQLie ambientIdeal) ⁅E i, E j⁆ = 0
    rw [mkQLie_apply, mkQ_eq_zero_iff]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))
  · -- [ε i, F j k] - [ε k, F j i] ↦ 0 in Ambient
    rw [map_sub, LieHom.map_lie, LieHom.map_lie]
    simp only [substitution, ε, F, FreeLieAlgebra.lift_of_apply]
    let d_j : Ambient := ambientIdeal.mkQ (D j)
    let e_i : Ambient := ambientIdeal.mkQ (E i)
    let e_k : Ambient := ambientIdeal.mkQ (E k)
    change ⁅e_i, ⁅d_j, e_k⁆⁆ - ⁅e_k, ⁅d_j, e_i⁆⁆ = 0
    have hEE : ⁅e_i, e_k⁆ = 0 := by
      change ambientIdeal.mkQ ⁅E i, E k⁆ = 0
      rw [mkQ_eq_zero_iff]
      exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, k, rfl⟩))
    have hjac : ⁅e_i, ⁅d_j, e_k⁆⁆ = ⁅⁅e_i, d_j⁆, e_k⁆ + ⁅d_j, ⁅e_i, e_k⁆⁆ :=
      leibniz_lie e_i d_j e_k
    rw [hjac, hEE, lie_zero, add_zero, ← lie_skew d_j e_i, lie_neg, ← lie_skew e_k ⁅e_i, d_j⁆]
    abel

def theta : Subalg →ₗ⁅ℝ⁆ Ambient :=
  liftLieQuot subIdeal substitution subIdeal_le_ker

lemma theta_mkQ (x : SubalgebraFree) : theta (subIdeal.mkQ x) = substitution x := rfl

lemma main_of_theta_injective (hinj : Function.Injective theta) :
    LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators = substitution.ker := by
  apply le_antisymm subIdeal_le_ker
  intro x hx
  change x ∈ subIdeal
  rw [← mkQ_eq_zero_iff]
  apply hinj
  rw [map_zero, theta_mkQ]
  exact hx

/-! ### 2. Linear Substitutions and Content Grading -/

abbrev Content := PNat →₀ ℕ

def contentWeight (μ : Content) (t : PNat → ℝ) : ℝ :=
  μ.prod fun i k => (t i) ^ k

lemma contentWeight_zero (t : PNat → ℝ) : contentWeight 0 t = 1 := by
  simp [contentWeight]

lemma contentWeight_single (i : PNat) (k : ℕ) (t : PNat → ℝ) :
    contentWeight (Finsupp.single i k) t = (t i) ^ k := by
  simp [contentWeight]

lemma contentWeight_add (μ ν : Content) (t : PNat → ℝ) :
    contentWeight (μ + ν) t = contentWeight μ t * contentWeight ν t := by
  simp only [contentWeight]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma eval_monomial_eq_contentWeight (μ : Content) (a : ℝ) (t : PNat → ℝ) :
    MvPolynomial.eval t (MvPolynomial.monomial μ a) = a * contentWeight μ t := by
  rw [MvPolynomial.eval_monomial, contentWeight]

/-- Polynomial identity principle for content-graded vectors over `ℝ`. -/
lemma eq_zero_of_sum_contentWeight_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Finset Content} {v : Content → V}
    (h : ∀ t : PNat → ℝ, ∑ μ ∈ s, contentWeight μ t • v μ = 0) :
    ∀ μ ∈ s, v μ = 0 := by
  intro μ hμ
  let b := Module.Basis.ofVectorSpace ℝ V
  apply b.ext_elem
  intro coord
  let f : V →ₗ[ℝ] ℝ := (Finsupp.lapply coord).comp b.repr.toLinearMap
  let p : MvPolynomial PNat ℝ := ∑ ν ∈ s, MvPolynomial.monomial ν (f (v ν))
  have hp0 : p = 0 := by
    apply MvPolynomial.funext
    intro t
    rw [map_zero, map_sum]
    have hft := congrArg f (h t)
    rw [map_zero, map_sum] at hft
    rw [← hft]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [eval_monomial_eq_contentWeight, map_smul, smul_eq_mul, mul_comm]
  have hc := congrArg (MvPolynomial.coeff μ) hp0
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hμ, ↓reduceIte] at hc
  simpa [f] using hc

/-- Finitely-supported linear substitutions `v_i ↦ ∑_p c i p • v_p`. -/
abbrev Subst := PNat → (PNat →₀ ℝ)

def compSubst (α β : Subst) : Subst :=
  fun i => (β i).sum fun p a => a • α p

def diagSubst (t : PNat → ℝ) : Subst :=
  fun i => Finsupp.single i (t i)

lemma compSubst_diag_right (α : Subst) (t : PNat → ℝ) (i : PNat) :
    compSubst α (diagSubst t) i = t i • α i := by
  simp [compSubst, diagSubst]

lemma compSubst_diag_left (t : PNat → ℝ) (β : Subst) (i : PNat) :
    compSubst (diagSubst t) β i = (β i).sum fun p a => Finsupp.single p (a * t p) := by
  simp only [compSubst, diagSubst, Finsupp.smul_single, smul_eq_mul]

/-- Substitution endomorphism on `AmbientFree`. -/
def ambientFreeSub (c : Subst) : AmbientFree →ₗ⁅ℝ⁆ AmbientFree :=
  FreeLieAlgebra.lift ℝ fun
    | Sum.inl i => (c i).sum fun p a => a • D p
    | Sum.inr i => (c i).sum fun p a => a • E p

lemma ambientFreeSub_preserves_ideal (c : Subst) :
    ambientIdeal ≤ ((mkQLie ambientIdeal).comp (ambientFreeSub c)).ker := by
  rw [ambientIdeal, LieSubmodule.lieSpan_le]
  intro r hr
  change ambientIdeal.mkQ (ambientFreeSub c r) = 0
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · -- [D i, D j]
    rw [LieHom.map_lie]
    change ambientIdeal.mkQ ⁅ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl i)), ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl j))⁆ = 0
    simp only [ambientFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [sum_lie, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [lie_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_lie, lie_smul, map_smul, map_smul]
    have h0 : ambientIdeal.mkQ ⁅D p, D q⁆ = 0 :=
      (mkQ_eq_zero_iff ambientIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inl ⟨p, q, rfl⟩))
    rw [h0, smul_zero, smul_zero]
  · -- [E i, E j]
    rw [LieHom.map_lie]
    change ambientIdeal.mkQ ⁅ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr i)), ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr j))⁆ = 0
    simp only [ambientFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [sum_lie, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [lie_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_lie, lie_smul, map_smul, map_smul]
    have h0 : ambientIdeal.mkQ ⁅E p, E q⁆ = 0 :=
      (mkQ_eq_zero_iff ambientIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨p, q, rfl⟩)))
    rw [h0, smul_zero, smul_zero]
  · -- [D i, E j] - [D j, E i]
    rw [map_sub, LieHom.map_lie, LieHom.map_lie]
    change ambientIdeal.mkQ (⁅ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl i)), ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr j))⁆ - ⁅ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl j)), ambientFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr i))⁆) = 0
    simp only [ambientFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [sum_lie, sum_lie, map_sub, map_sum, map_sum]
    simp_rw [lie_sum, map_sum, smul_lie, lie_smul, map_smul]
    rw [Finset.sum_comm (s := (c j).support)]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_comm (c j q) (c i p), ← smul_sub, ← smul_sub, ← map_sub]
    have h0 : ambientIdeal.mkQ (⁅D p, E q⁆ - ⁅D q, E p⁆) = 0 :=
      (mkQ_eq_zero_iff ambientIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨p, q, rfl⟩)))
    rw [h0, smul_zero, smul_zero]

def ambientSub (c : Subst) : Ambient →ₗ⁅ℝ⁆ Ambient :=
  liftLieQuot ambientIdeal ((mkQLie ambientIdeal).comp (ambientFreeSub c)) (ambientFreeSub_preserves_ideal c)

lemma ambientSub_mkQ (c : Subst) (x : AmbientFree) :
    ambientSub c (ambientIdeal.mkQ x) = ambientIdeal.mkQ (ambientFreeSub c x) := rfl

/-- Substitution endomorphism on `SubalgebraFree`. -/
def subFreeSub (c : Subst) : SubalgebraFree →ₗ⁅ℝ⁆ SubalgebraFree :=
  FreeLieAlgebra.lift ℝ fun
    | Sum.inl (i, j) => (c i).sum fun p a => (c j).sum fun q b => (a * b) • F p q
    | Sum.inr i => (c i).sum fun p a => a • ε p

lemma subFreeSub_preserves_ideal (c : Subst) :
    subIdeal ≤ ((mkQLie subIdeal).comp (subFreeSub c)).ker := by
  rw [subIdeal, LieSubmodule.lieSpan_le]
  intro r hr
  change subIdeal.mkQ (subFreeSub c r) = 0
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
  · -- F i j - F j i
    rw [map_sub]
    change subIdeal.mkQ (subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl (i, j))) - subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl (j, i)))) = 0
    simp only [subFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [map_sub, map_sum, map_sum]
    simp_rw [map_sum, map_smul]
    rw [Finset.sum_comm (s := (c j).support), ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [mul_comm (c j q) (c i p), ← smul_sub, ← map_sub]
    have h0 : subIdeal.mkQ (F p q - F q p) = 0 :=
      (mkQ_eq_zero_iff subIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inl ⟨p, q, rfl⟩))
    rw [h0, smul_zero]
  · -- [ε i, ε j]
    rw [LieHom.map_lie]
    change subIdeal.mkQ ⁅subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr i)), subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr j))⁆ = 0
    simp only [subFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [sum_lie, map_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [lie_sum, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [smul_lie, lie_smul, map_smul, map_smul]
    have h0 : subIdeal.mkQ ⁅ε p, ε q⁆ = 0 :=
      (mkQ_eq_zero_iff subIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨p, q, rfl⟩)))
    rw [h0, smul_zero, smul_zero]
  · -- [ε i, F j k] - [ε k, F j i]
    rw [map_sub, LieHom.map_lie, LieHom.map_lie]
    change subIdeal.mkQ (⁅subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr i)), subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl (j, k)))⁆ - ⁅subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inr k)), subFreeSub c (FreeLieAlgebra.of ℝ (Sum.inl (j, i)))⁆) = 0
    simp only [subFreeSub, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    rw [map_sub]
    simp_rw [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, map_smul]
    have hreord : ∀ p ∈ (c i).support,
        ∑ q ∈ (c j).support, ∑ r ∈ (c k).support,
          (c i p) • ((c j q * c k r) • subIdeal.mkQ ⁅ε p, F q r⁆) =
        ∑ r ∈ (c k).support, ∑ q ∈ (c j).support,
          (c k r) • ((c j q * c i p) • subIdeal.mkQ ⁅ε p, F q r⁆) := by
      intro p _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
      rw [smul_smul, smul_smul]; congr 1; ring
    have hreord2 :
        ∑ p ∈ (c i).support, ∑ q ∈ (c j).support, ∑ r ∈ (c k).support,
          (c i p) • ((c j q * c k r) • subIdeal.mkQ ⁅ε p, F q r⁆) =
        ∑ p ∈ (c i).support, ∑ r ∈ (c k).support, ∑ q ∈ (c j).support,
          (c k r) • ((c j q * c i p) • subIdeal.mkQ ⁅ε p, F q r⁆) :=
      Finset.sum_congr rfl hreord
    have hreord3 :
        ∑ r ∈ (c k).support, ∑ q ∈ (c j).support, ∑ p ∈ (c i).support,
          (c k r) • ((c j q * c i p) • subIdeal.mkQ ⁅ε r, F q p⁆) =
        ∑ p ∈ (c i).support, ∑ r ∈ (c k).support, ∑ q ∈ (c j).support,
          (c k r) • ((c j q * c i p) • subIdeal.mkQ ⁅ε r, F q p⁆) := by
      trans (∑ r ∈ (c k).support, ∑ p ∈ (c i).support, ∑ q ∈ (c j).support,
        (c k r) • ((c j q * c i p) • subIdeal.mkQ ⁅ε r, F q p⁆))
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hreord2, hreord3, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← smul_sub, ← smul_sub, ← map_sub]
    have h0 : subIdeal.mkQ (⁅ε p, F q r⁆ - ⁅ε r, F q p⁆) = 0 :=
      (mkQ_eq_zero_iff subIdeal _).mpr (LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨p, q, r, rfl⟩)))
    rw [h0, smul_zero, smul_zero]

def subSub (c : Subst) : Subalg →ₗ⁅ℝ⁆ Subalg :=
  liftLieQuot subIdeal ((mkQLie subIdeal).comp (subFreeSub c)) (subFreeSub_preserves_ideal c)

lemma subSub_mkQ (c : Subst) (x : SubalgebraFree) :
    subSub c (subIdeal.mkQ x) = subIdeal.mkQ (subFreeSub c x) := rfl

lemma theta_comp_subSub (c : Subst) :
    theta.comp (subSub c) = (ambientSub c).comp theta := by
  have h1 : (theta.comp (subSub c)).comp (mkQLie subIdeal) =
      ((ambientSub c).comp theta).comp (mkQLie subIdeal) := by
    apply FreeLieAlgebra.hom_ext
    rintro (⟨i, j⟩ | i)
    · simp only [LieHom.comp_apply, mkQLie_apply, subSub_mkQ, theta_mkQ, subFreeSub, substitution,
        FreeLieAlgebra.lift_of_apply, ambientSub_mkQ, ambientFreeSub, Finsupp.sum,
        map_sum, map_smul, LieHom.map_lie]
      simp_rw [F, D, E, FreeLieAlgebra.lift_of_apply, sum_lie, lie_sum,
        smul_lie, lie_smul, map_sum, map_smul, smul_smul]
    · simp only [LieHom.comp_apply, mkQLie_apply, subSub_mkQ, theta_mkQ, subFreeSub, substitution,
        FreeLieAlgebra.lift_of_apply, ambientSub_mkQ, ambientFreeSub, Finsupp.sum,
        map_sum, map_smul]
      simp_rw [ε, E, FreeLieAlgebra.lift_of_apply, map_sum, map_smul]
  ext x
  induction x using Quotient.inductionOn' with
  | h y => exact LieHom.congr_fun h1 y

lemma subFreeSub_comp (α β : Subst) :
    (subFreeSub α).comp (subFreeSub β) = subFreeSub (compSubst α β) := by
  apply FreeLieAlgebra.hom_ext
  rintro (⟨i, j⟩ | i)
  · simp only [LieHom.comp_apply, subFreeSub, FreeLieAlgebra.lift_of_apply,
      map_sum, map_smul, Finsupp.sum]
    simp only [F, FreeLieAlgebra.lift_of_apply, Finsupp.sum]
    change ∑ p ∈ (β i).support, ∑ q ∈ (β j).support, (β i p * β j q) •
        ∑ r ∈ (α p).support, ∑ s ∈ (α q).support, (α p r * α q s) • F r s =
      ∑ r ∈ (compSubst α β i).support, ∑ s ∈ (compSubst α β j).support,
        (compSubst α β i r * compSubst α β j s) • F r s
    let R := (compSubst α β i).support ∪ (β i).support.biUnion (fun p => (α p).support)
    let S := (compSubst α β j).support ∪ (β j).support.biUnion (fun q => (α q).support)
    have hR : ∀ p ∈ (β i).support, (α p).support ⊆ R := fun p hp =>
      (Finset.subset_biUnion_of_mem (fun p => (α p).support) hp).trans Finset.subset_union_right
    have hS : ∀ q ∈ (β j).support, (α q).support ⊆ S := fun q hq =>
      (Finset.subset_biUnion_of_mem (fun q => (α q).support) hq).trans Finset.subset_union_right
    have h1 : ∀ p ∈ (β i).support, ∀ q ∈ (β j).support,
        (β i p * β j q) • ∑ r ∈ (α p).support, ∑ s ∈ (α q).support, (α p r * α q s) • F r s =
        ∑ r ∈ R, ∑ s ∈ S, ((β i p * α p r) * (β j q * α q s)) • F r s := by
      intro p hp q hq
      rw [Finset.smul_sum]
      rw [Finset.sum_subset (hR p hp) (by
        intro r _ hr
        rw [Finsupp.notMem_support_iff.mp hr]
        simp)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      rw [Finset.sum_subset (hS q hq) (by
        intro s _ hs
        rw [Finsupp.notMem_support_iff.mp hs]
        simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [smul_smul]; congr 1; ring
    have hlhs :
        ∑ p ∈ (β i).support, ∑ q ∈ (β j).support, (β i p * β j q) •
          ∑ r ∈ (α p).support, ∑ s ∈ (α q).support, (α p r * α q s) • F r s =
        ∑ r ∈ R, ∑ s ∈ S, (compSubst α β i r * compSubst α β j s) • F r s := by
      calc
        ∑ p ∈ (β i).support, ∑ q ∈ (β j).support, (β i p * β j q) •
            ∑ r ∈ (α p).support, ∑ s ∈ (α q).support, (α p r * α q s) • F r s
          = ∑ p ∈ (β i).support, ∑ q ∈ (β j).support,
              ∑ r ∈ R, ∑ s ∈ S, ((β i p * α p r) * (β j q * α q s)) • F r s :=
            Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => h1 p hp q hq
        _ = ∑ r ∈ R, ∑ s ∈ S, ∑ p ∈ (β i).support, ∑ q ∈ (β j).support,
              ((β i p * α p r) * (β j q * α q s)) • F r s := by
            trans (∑ p ∈ (β i).support, ∑ r ∈ R, ∑ q ∈ (β j).support, ∑ s ∈ S,
              ((β i p * α p r) * (β j q * α q s)) • F r s)
            · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              trans (∑ p ∈ (β i).support, ∑ s ∈ S, ∑ q ∈ (β j).support,
                ((β i p * α p r) * (β j q * α q s)) • F r s)
              · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · exact Finset.sum_comm
        _ = ∑ r ∈ R, ∑ s ∈ S, (compSubst α β i r * compSubst α β j s) • F r s := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
            simp_rw [← Finset.sum_smul]
            congr 1
            have hci : compSubst α β i r = ∑ p ∈ (β i).support, β i p * α p r := by
              simp [compSubst, Finsupp.sum, Finsupp.finsetSum_apply]
            have hcj : compSubst α β j s = ∑ q ∈ (β j).support, β j q * α q s := by
              simp [compSubst, Finsupp.sum, Finsupp.finsetSum_apply]
            rw [hci, hcj, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [hlhs]
    symm
    rw [Finset.sum_subset Finset.subset_union_left (by
      intro r _ hr; simp [Finsupp.notMem_support_iff.mp hr])]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_subset Finset.subset_union_left (by
      intro s _ hs; simp [Finsupp.notMem_support_iff.mp hs])]
  · simp only [LieHom.comp_apply, subFreeSub, FreeLieAlgebra.lift_of_apply,
      map_sum, map_smul, Finsupp.sum]
    have hε : ∀ p : PNat,
        (FreeLieAlgebra.lift ℝ (fun x : (PNat × PNat) ⊕ PNat =>
          match x with
          | Sum.inl (i, j) => ∑ p ∈ (α i).support, ∑ q ∈ (α j).support, (α i p * α j q) • F p q
          | Sum.inr i => ∑ p ∈ (α i).support, α i p • ε p)) (ε p) =
        ∑ r ∈ (α p).support, α p r • ε r := fun p => by
      simp [ε]
    simp_rw [hε]
    change ∑ p ∈ (β i).support, β i p • ∑ r ∈ (α p).support, α p r • ε r =
      ∑ r ∈ (compSubst α β i).support, (compSubst α β i r) • ε r
    let R := (compSubst α β i).support ∪ (β i).support.biUnion (fun p => (α p).support)
    have hR : ∀ p ∈ (β i).support, (α p).support ⊆ R := fun p hp =>
      (Finset.subset_biUnion_of_mem (fun p => (α p).support) hp).trans Finset.subset_union_right
    calc
      ∑ p ∈ (β i).support, β i p • ∑ r ∈ (α p).support, α p r • ε r
        = ∑ p ∈ (β i).support, ∑ r ∈ R, (β i p * α p r) • ε r := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [Finset.smul_sum]
          rw [Finset.sum_subset (hR p hp) (by
            intro r _ hr; simp [Finsupp.notMem_support_iff.mp hr])]
          refine Finset.sum_congr rfl fun r _ => by rw [smul_smul]
      _ = ∑ r ∈ R, (∑ p ∈ (β i).support, β i p * α p r) • ε r := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_smul]
      _ = ∑ r ∈ R, (compSubst α β i r) • ε r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          congr 1; simp [compSubst, Finsupp.sum, Finsupp.finsetSum_apply]
      _ = ∑ r ∈ (compSubst α β i).support, (compSubst α β i r) • ε r := by
          symm
          exact Finset.sum_subset Finset.subset_union_left (by
            intro r _ hr; simp [Finsupp.notMem_support_iff.mp hr])

lemma subSub_comp (α β : Subst) :
    (subSub α).comp (subSub β) = subSub (compSubst α β) := by
  ext x
  induction x using Quotient.inductionOn' with
  | h y =>
    change subSub α (subSub β (subIdeal.mkQ y)) = subSub (compSubst α β) (subIdeal.mkQ y)
    rw [subSub_mkQ, subSub_mkQ, subSub_mkQ, ← LieHom.comp_apply, subFreeSub_comp]

lemma subFreeSub_diag_F (t : PNat → ℝ) (i j : PNat) :
    subFreeSub (diagSubst t) (F i j) = (t i * t j) • F i j := by
  simp [subFreeSub, diagSubst, F]

lemma subFreeSub_diag_eps (t : PNat → ℝ) (i : PNat) :
    subFreeSub (diagSubst t) (ε i) = t i • ε i := by
  simp [subFreeSub, diagSubst, ε]

lemma ambientFreeSub_diag_D (t : PNat → ℝ) (i : PNat) :
    ambientFreeSub (diagSubst t) (D i) = t i • D i := by
  simp [ambientFreeSub, diagSubst, D]

lemma ambientFreeSub_diag_E (t : PNat → ℝ) (i : PNat) :
    ambientFreeSub (diagSubst t) (E i) = t i • E i := by
  simp [ambientFreeSub, diagSubst, E]

/-- Content-`μ` eigenspace in `Subalg`, `Ambient`, and `U(g)`. -/
def subContent (μ : Content) : Submodule ℝ Subalg where
  carrier := { x | ∀ t : PNat → ℝ, subSub (diagSubst t) x = contentWeight μ t • x }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

def ambientContent (μ : Content) : Submodule ℝ Ambient where
  carrier := { x | ∀ t : PNat → ℝ, ambientSub (diagSubst t) x = contentWeight μ t • x }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

section UgGrading
local instance packedPolarizationLieRing {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing
local instance packedPolarizationLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

def ugDiagSub (t : PNat → ℝ) :
    UniversalEnvelopingAlgebra ℝ Ambient →ₐ[ℝ] UniversalEnvelopingAlgebra ℝ Ambient :=
  UniversalEnvelopingAlgebra.lift ℝ ((UniversalEnvelopingAlgebra.ι ℝ).comp (ambientSub (diagSubst t)))

end UgGrading

def ugContent (μ : Content) : Submodule ℝ (UniversalEnvelopingAlgebra ℝ Ambient) where
  carrier := { x | ∀ t : PNat → ℝ, ugDiagSub t x = contentWeight μ t • x }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

lemma theta_maps_content {μ : Content} {x : Subalg} (hx : x ∈ subContent μ) :
    theta x ∈ ambientContent μ := by
  intro t
  rw [← LieHom.comp_apply, ← theta_comp_subSub, LieHom.comp_apply, hx t, map_smul]

/-- Every element of `Subalg` is a finite sum of content-homogeneous components. -/
lemma subalg_exists_content_decomp (x : Subalg) :
    ∃ (s : Finset Content) (v : Content → Subalg),
      (∀ μ ∈ s, v μ ∈ subContent μ) ∧ x = ∑ μ ∈ s, v μ := by
  induction x using Quotient.inductionOn' with
  | h y =>
    -- Prove by induction on the Lie subalgebra generated by generators of `SubalgebraFree`
    let P : LieSubalgebra ℝ SubalgebraFree :=
      { carrier := { z | ∃ (s : Finset Content) (v : Content → Subalg),
          (∀ μ ∈ s, v μ ∈ subContent μ) ∧ subIdeal.mkQ z = ∑ μ ∈ s, v μ }
        add_mem' := by
          rintro a b ⟨sa, va, hva, ha⟩ ⟨sb, vb, hvb, hb⟩
          refine ⟨sa ∪ sb, fun μ => (if μ ∈ sa then va μ else 0) + (if μ ∈ sb then vb μ else 0), ?_, ?_⟩
          · intro μ _
            refine Submodule.add_mem _ ?_ ?_
            · split_ifs with h; exact hva μ h; exact Submodule.zero_mem _
            · split_ifs with h; exact hvb μ h; exact Submodule.zero_mem _
          · rw [map_add, ha, hb, Finset.sum_add_distrib]
            congr 1
            · rw [← Finset.sum_subset Finset.subset_union_left (fun μ _ h => by simp [h])]
              refine Finset.sum_congr rfl fun μ hμ => by simp [hμ]
            · rw [← Finset.sum_subset Finset.subset_union_right (fun μ _ h => by simp [h])]
              refine Finset.sum_congr rfl fun μ hμ => by simp [hμ]
        zero_mem' := ⟨∅, fun _ => 0, by simp, by simp⟩
        smul_mem' := by
          rintro c a ⟨s, v, hv, ha⟩
          refine ⟨s, fun μ => c • v μ, fun μ hμ => Submodule.smul_mem _ c (hv μ hμ), ?_⟩
          rw [map_smul, ha, Finset.smul_sum]
        lie_mem' := by
          rintro a b ⟨sa, va, hva, ha⟩ ⟨sb, vb, hvb, hb⟩
          -- Expand [∑ va, ∑ vb] and group by μ₁ + μ₂
          let s := (sa ×ˢ sb).image fun p => p.1 + p.2
          let v : Content → Subalg := fun μ =>
            ∑ p ∈ (sa ×ˢ sb).filter (fun p => p.1 + p.2 = μ), ⁅va p.1, vb p.2⁆
          refine ⟨s, v, ?_, ?_⟩
          · intro μ _
            refine Submodule.sum_mem _ fun p hp => ?_
            rw [Finset.mem_filter, Finset.mem_product] at hp
            intro t
            rw [LieHom.map_lie, hva p.1 hp.1.1 t, hvb p.2 hp.1.2 t, smul_lie, lie_smul,
              smul_smul, ← contentWeight_add, hp.2]
          · change (mkQLie subIdeal) ⁅a, b⁆ = ∑ μ ∈ s, v μ
            rw [LieHom.map_lie, mkQLie_apply, mkQLie_apply, ha, hb, sum_lie]
            simp_rw [lie_sum]
            rw [← Finset.sum_product']
            exact (Finset.sum_fiberwise_of_maps_to (s := sa ×ˢ sb) (t := s)
              (g := fun p => p.1 + p.2) (f := fun p => ⁅va p.1, vb p.2⁆) (fun p hp => Finset.mem_image_of_mem _ hp)).symm }
    have htop : P = ⊤ := by
      rw [eq_top_iff]
      have hgen : LieSubalgebra.lieSpan ℝ SubalgebraFree (Set.range (FreeLieAlgebra.of ℝ)) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        let incl : LieSubalgebra.lieSpan ℝ SubalgebraFree (Set.range (FreeLieAlgebra.of ℝ)) →ₗ⁅ℝ⁆ SubalgebraFree :=
          LieSubalgebra.incl _
        let back : SubalgebraFree →ₗ⁅ℝ⁆ LieSubalgebra.lieSpan ℝ SubalgebraFree (Set.range (FreeLieAlgebra.of ℝ)) :=
          FreeLieAlgebra.lift ℝ fun g => ⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩
        have hcomp : incl.comp back = LieHom.id := by
          apply FreeLieAlgebra.hom_ext
          intro g; simp [incl, back]
        have hz : z = incl (back z) := (LieHom.congr_fun hcomp z).symm
        rw [hz]
        exact (back z).2
      rw [← hgen, LieSubalgebra.lieSpan_le]
      rintro _ ⟨(⟨i, j⟩ | i), rfl⟩
      · refine ⟨{Finsupp.single i 1 + Finsupp.single j 1}, fun _ => subIdeal.mkQ (F i j), ?_, by simp [F]⟩
        intro μ hμ t
        rw [Finset.mem_singleton.mp hμ, subSub_mkQ, subFreeSub_diag_F, map_smul,
          contentWeight_add, contentWeight_single, contentWeight_single, pow_one, pow_one]
      · refine ⟨{Finsupp.single i 1}, fun _ => subIdeal.mkQ (ε i), ?_, by simp [ε]⟩
        intro μ hμ t
        rw [Finset.mem_singleton.mp hμ, subSub_mkQ, subFreeSub_diag_eps, map_smul,
          contentWeight_single, pow_one]
    have hy : y ∈ P := by rw [htop]; trivial
    exact hy

/-! ### 3. Polarization (Proposition 3.1) -/

def finsetContent (S : Finset PNat) : Content :=
  ∑ i ∈ S, Finsupp.single i 1

lemma finsetContent_empty : finsetContent ∅ = 0 := by simp [finsetContent]

lemma finsetContent_insert {a : PNat} {S : Finset PNat} (ha : a ∉ S) :
    finsetContent (insert a S) = Finsupp.single a 1 + finsetContent S := by
  simp [finsetContent, Finset.sum_insert ha]

lemma finsetContent_union {S T : Finset PNat} (h : Disjoint S T) :
    finsetContent (S ∪ T) = finsetContent S + finsetContent T := by
  simp [finsetContent, Finset.sum_union h]

/-- Coefficient of the multilinear monomial `∏_{x ∈ A} X x` in `(∑_{x ∈ A} X x) ^ |A|` is `|A|!`. -/
lemma coeff_finsetContent_pow_sum (A : Finset PNat) :
    MvPolynomial.coeff (finsetContent A) ((∑ x ∈ A, MvPolynomial.X x : MvPolynomial PNat ℝ) ^ A.card) =
      (A.card.factorial : ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp [finsetContent]
  | insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, add_pow, MvPolynomial.coeff_sum]
    -- Every term with m ≠ 1 has exponent m of `a`, whereas finsetContent (insert a S) has exponent 1 at `a`!
    have hcoeff_a : ∀ m ∈ Finset.range (S.card + 2), m ≠ 1 →
        MvPolynomial.coeff (finsetContent (insert a S))
          ((MvPolynomial.X a : MvPolynomial PNat ℝ) ^ m *
            (∑ x ∈ S, MvPolynomial.X x) ^ (S.card + 1 - m) *
            ((S.card + 1).choose m : MvPolynomial PNat ℝ)) = 0 := by
      intro m _ hm1
      rw [← map_natCast (MvPolynomial.C (σ := PNat) (R := ℝ)), mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul]
      have hterm0 : MvPolynomial.coeff (finsetContent (insert a S))
          ((MvPolynomial.X a : MvPolynomial PNat ℝ) ^ m *
            (∑ x ∈ S, MvPolynomial.X x) ^ (S.card + 1 - m)) = 0 := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
        split_ifs with hle
        · -- `Finsupp.single a m ≤ finsetContent (insert a S)` forces `m ≤ 1`, so `m = 0`
          have hmle : m ≤ 1 := by
            have := hle a
            simp only [Finsupp.single_eq_same, finsetContent_insert ha, Finsupp.add_apply] at this
            have hSa : finsetContent S a = 0 := by
              simp [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply, ha]
            omega
          have hm0 : m = 0 := by omega
          subst hm0
          simp only [Finsupp.single_zero, tsub_zero, Nat.sub_zero]
          have hsupp : ∀ q : MvPolynomial PNat ℝ, (∀ ν ∈ q.support, ν a = 0) →
              MvPolynomial.coeff (finsetContent (insert a S)) q = 0 := by
            intro q hq
            by_contra hne
            have hmem : finsetContent (insert a S) ∈ q.support := MvPolynomial.mem_support_iff.mpr hne
            have ha0 := hq _ hmem
            have ha1 : finsetContent (insert a S) a = 1 := by
              simp [finsetContent_insert ha, finsetContent, Finsupp.finsetSum_apply,
                Finsupp.single_apply, ha]
            omega
          rw [one_mul]
          apply hsupp
          have hpow : ∀ k : ℕ, ∀ ν ∈ ((∑ x ∈ S, MvPolynomial.X x : MvPolynomial PNat ℝ) ^ k).support, ν a = 0 := by
            intro k
            induction k with
            | zero =>
              intro ν hν
              simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hν
              simp [hν]
            | succ k ihk =>
              intro ν hν
              rw [pow_succ] at hν
              have hmul := MvPolynomial.support_mul _ _ hν
              rw [Finset.mem_add] at hmul
              rcases hmul with ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
              rw [Finsupp.add_apply, ihk ν₁ hν₁, zero_add]
              have hsum := MvPolynomial.support_sum hν₂
              rw [Finset.mem_biUnion] at hsum
              rcases hsum with ⟨x, hxS, hν₂x⟩
              have hxeq : ν₂ = Finsupp.single x 1 := by
                rw [MvPolynomial.X, MvPolynomial.support_monomial] at hν₂x
                simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hν₂x
                exact hν₂x
              rw [hxeq, Finsupp.single_apply]
              have : x ≠ a := fun h => ha (h ▸ hxS)
              simp [this]
          exact hpow _
        · rfl
      rw [hterm0, mul_zero]
    rw [Finset.sum_eq_single 1]
    · simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right]
      rw [← map_natCast (MvPolynomial.C (σ := PNat) (R := ℝ)), mul_comm _ (MvPolynomial.C _),
        MvPolynomial.coeff_C_mul]
      have hX : (MvPolynomial.X a : MvPolynomial PNat ℝ) = MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl
      rw [hX, MvPolynomial.coeff_monomial_mul', if_pos (by
        rw [finsetContent_insert ha]; exact le_add_right le_rfl)]
      have hsub : finsetContent (insert a S) - Finsupp.single a 1 = finsetContent S := by
        rw [finsetContent_insert ha, add_tsub_cancel_left]
      rw [hsub, ih, one_mul, Nat.factorial_succ, Nat.cast_mul]
    · intro m hm hm1; exact hcoeff_a m hm hm1
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- Product of polynomials supported on pairwise disjoint variable sets: coefficient of the union
multilinear monomial equals the product of the individual multilinear coefficients. -/
lemma coeff_finsetContent_prod_disjoint {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (P : ι → Finset PNat)
    (hdisj : (I : Set ι).PairwiseDisjoint P)
    (f : ι → MvPolynomial PNat ℝ)
    (hsupp : ∀ i ∈ I, ∀ ν ∈ (f i).support, ν.support ⊆ P i) :
    MvPolynomial.coeff (finsetContent (I.biUnion P)) (∏ i ∈ I, f i) =
      ∏ i ∈ I, MvPolynomial.coeff (finsetContent (P i)) (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [finsetContent]
  | insert j J hj ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hj, Finset.prod_insert hj]
    have hdisjJ : (J : Set ι).PairwiseDisjoint P := hdisj.subset (Finset.subset_insert j J)
    have hdisj_jU : Disjoint (P j) (J.biUnion P) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self j J) (Finset.mem_insert_of_mem hi) (fun h => hj (h ▸ hi))
    rw [finsetContent_union hdisj_jU, MvPolynomial.coeff_mul]
    have hsuppJ : ∀ ν ∈ (∏ i ∈ J, f i).support, ν.support ⊆ J.biUnion P := by
      have : ∀ (K : Finset ι), K ⊆ J → ∀ ν ∈ (∏ i ∈ K, f i).support, ν.support ⊆ K.biUnion P := by
        intro K
        induction K using Finset.induction_on with
        | empty =>
          intro _ ν hν
          simp only [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hν
          simp [hν]
        | insert a K ha ihK =>
          intro hsub ν hν
          rw [Finset.prod_insert ha] at hν
          have hmul := MvPolynomial.support_mul _ _ hν
          rw [Finset.mem_add] at hmul
          rcases hmul with ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
          rw [Finset.biUnion_insert]
          exact (Finsupp.support_add).trans (Finset.union_subset_union
            (hsupp a (Finset.mem_insert_of_mem (hsub (Finset.mem_insert_self a K))) ν₁ hν₁)
            (ihK ((Finset.subset_insert a K).trans hsub) ν₂ hν₂))
      exact this J (Finset.Subset.refl J)
    -- Only the pair (finsetContent (P j), finsetContent (J.biUnion P)) can contribute!
    rw [Finset.sum_eq_single (finsetContent (P j), finsetContent (J.biUnion P))]
    · rw [ih hdisjJ (fun i hi => hsupp i (Finset.mem_insert_of_mem hi))]
    · rintro ⟨ν₁, ν₂⟩ hmem hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
      dsimp only at hmem
      by_cases h1 : MvPolynomial.coeff ν₁ (f j) = 0
      · simp [h1]
      by_cases h2 : MvPolynomial.coeff ν₂ (∏ i ∈ J, f i) = 0
      · simp [h2]
      exfalso
      have hs1 : ν₁.support ⊆ P j := hsupp j (Finset.mem_insert_self j J) ν₁ (MvPolynomial.mem_support_iff.mpr h1)
      have hs2 : ν₂.support ⊆ J.biUnion P := hsuppJ ν₂ (MvPolynomial.mem_support_iff.mpr h2)
      have hν1_eq : ν₁ = finsetContent (P j) := by
        ext x
        have hx := DFunLike.congr_fun hmem x
        rw [Finsupp.add_apply, Finsupp.add_apply] at hx
        by_cases hxj : x ∈ P j
        · have hx2 : ν₂ x = 0 := Finsupp.notMem_support_iff.mp fun h =>
            Finset.disjoint_left.mp hdisj_jU hxj (hs2 h)
          have hfc2 : finsetContent (J.biUnion P) x = 0 := by
            simp [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply,
              Finset.disjoint_left.mp hdisj_jU hxj]
          omega
        · have hx1 : ν₁ x = 0 := Finsupp.notMem_support_iff.mp fun h => hxj (hs1 h)
          have hfc1 : finsetContent (P j) x = 0 := by
            simp [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply, hxj]
          omega
      have hν2_eq : ν₂ = finsetContent (J.biUnion P) := by
        rw [hν1_eq] at hmem
        exact add_left_cancel hmem
      exact hne (Prod.ext hν1_eq hν2_eq)
    · intro hnot
      exact absurd (by simp [Finset.HasAntidiagonal.mem_antidiagonal]) hnot

/-- Proposition 3.1 (Polarization): to prove `theta` is injective, it suffices to prove
its restriction to every multilinear content `finsetContent S` is injective. -/
theorem theta_injective_of_multilinear
    (hml : ∀ (S : Finset PNat) (y : Subalg), y ∈ subContent (finsetContent S) → theta y = 0 → y = 0) :
    Function.Injective theta := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, v, hv, rfl⟩ := subalg_exists_content_decomp x
  -- Every homogeneous component `v μ` lies in `ker theta`
  have hvker : ∀ μ ∈ s, theta (v μ) = 0 := by
    apply eq_zero_of_sum_contentWeight_smul_eq_zero
    intro t
    have h1 : ambientSub (diagSubst t) (theta (∑ μ ∈ s, v μ)) = 0 := by rw [hx, map_zero]
    rw [map_sum, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    exact (theta_maps_content (hv μ hμ) t).symm
  -- Show each `v μ = 0` by polarizing `μ` to a multilinear set `S` of size `n = ∑_i μ i`
  refine Finset.sum_eq_zero fun μ hμ => ?_
  by_contra hvne
  let n : ℕ := μ.sum fun _ k => k
  -- Partition `Fin n` into blocks `P i` of size `μ i` for `i ∈ μ.support`
  let idxType := Σ i : μ.support, Fin (μ i.1)
  have hcard : Fintype.card idxType = n := by
    simp only [idxType, Fintype.card_sigma, Fintype.card_fin, n, Finsupp.sum]
    rw [Finset.sum_coe_sort]
  let e : Fin n ≃ idxType := (Fintype.equivFinOfCardEq hcard).symm
  let pnatOfFin : Fin n → PNat := fun p => ⟨p.1 + 1, Nat.succ_pos _⟩
  have hpnat_inj : Function.Injective pnatOfFin := fun p q h =>
    Fin.ext (by have := congrArg PNat.val h; dsimp [pnatOfFin] at this; omega)
  let P : PNat → Finset PNat := fun i =>
    (Finset.univ.filter fun p : Fin n => (e p).1.1 = i).image pnatOfFin
  let S : Finset PNat := Finset.univ.image pnatOfFin
  have hPcard : ∀ i ∈ μ.support, (P i).card = μ i := by
    intro i hi
    rw [Finset.card_image_of_injective _ hpnat_inj]
    have hbij : (Finset.univ.filter fun p : Fin n => (e p).1.1 = i).card =
        (Finset.univ : Finset (Fin (μ i))).card := by
      refine Finset.card_bij (fun p hp => by
        have heq : (e p).1.1 = i := (Finset.mem_filter.mp hp).2
        exact Fin.cast (congrArg μ heq) (e p).2) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have heq1 : (e p₁).1.1 = i := (Finset.mem_filter.mp hp₁).2
        have heq2 : (e p₂).1.1 = i := (Finset.mem_filter.mp hp₂).2
        have hval : (e p₁).2.1 = (e p₂).2.1 := by
          have := congrArg Fin.val h; simpa using this
        apply e.injective
        rcases h1 : e p₁ with ⟨⟨i₁, hi₁⟩, k₁⟩
        rcases h2 : e p₂ with ⟨⟨i₂, hi₂⟩, k₂⟩
        rw [h1] at heq1 hval
        rw [h2] at heq2 hval
        dsimp only at heq1 heq2 hval
        subst heq1; subst heq2
        congr 1
        exact Fin.ext hval
      · intro k _
        let p := e.symm ⟨⟨i, hi⟩, k⟩
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [p]⟩, ?_⟩
        apply Fin.ext; dsimp [p]; rw [Equiv.apply_symm_apply]
    simpa using hbij
  have hPdisj : (μ.support : Set PNat).PairwiseDisjoint P := by
    intro i _ j _ hij
    change Disjoint (P i) (P j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rcases Finset.mem_image.mp hxi with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hxj with ⟨p₂, hp₂, hpeq⟩
    have hp12 : p₁ = p₂ := hpnat_inj hpeq.symm
    subst hp12
    exact hij ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hPunion : μ.support.biUnion P = S := by
    ext x
    simp only [Finset.mem_biUnion, P, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, p, _, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨(e p).1.1, (e p).1.2, p, rfl, rfl⟩
  -- Define β₁ and α
  let β1 : Subst := fun i => ∑ q ∈ P i, Finsupp.single q (1 : ℝ)
  let α : Subst := fun q =>
    if hq : q ∈ S then
      let p := Classical.choose (Finset.mem_image.mp hq)
      Finsupp.single (e p).1.1 (1 : ℝ)
    else 0
  have hα_apply : ∀ (i : PNat) (q : PNat), q ∈ P i → α q = Finsupp.single i (1 : ℝ) := by
    intro i q hqP
    rcases Finset.mem_image.mp hqP with ⟨p, hp, rfl⟩
    have hqS : pnatOfFin p ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ p)
    simp only [α, dif_pos hqS]
    have hch := (Classical.choose_spec (Finset.mem_image.mp hqS)).2
    have hpeq : Classical.choose (Finset.mem_image.mp hqS) = p := hpnat_inj hch
    rw [hpeq, (Finset.mem_filter.mp hp).2]
  -- Decompose `subSub β1 (v μ)` into content components `z ν`
  obtain ⟨sz, z, hz_cont, hz_eq⟩ := subalg_exists_content_decomp (subSub β1 (v μ))
  -- Every component `z ν` lies in `ker theta`
  have hz_ker : ∀ ν ∈ sz, theta (z ν) = 0 := by
    apply eq_zero_of_sum_contentWeight_smul_eq_zero
    intro t
    have h0 : theta (subSub β1 (v μ)) = 0 := by
      rw [← LieHom.comp_apply, theta_comp_subSub, LieHom.comp_apply, hvker μ hμ, map_zero]
    have h1 : ambientSub (diagSubst t) (theta (∑ ν ∈ sz, z ν)) = 0 := by
      rw [← hz_eq, h0, map_zero]
    rw [map_sum, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun ν hν => (theta_maps_content (hz_cont ν hν) t).symm
  -- By hypothesis `hml`, `z (finsetContent S) = 0` if `finsetContent S ∈ sz`
  have hzS0 : ∀ hmem : finsetContent S ∈ sz, z (finsetContent S) = 0 := fun hmem =>
    hml S (z (finsetContent S)) (hz_cont _ hmem) (hz_ker _ hmem)
  -- Now compare `subSub α (subSub (diagSubst t) (subSub β1 (v μ)))` two ways!
  have hcomp_diag : ∀ t : PNat → ℝ, ∀ i : PNat,
      compSubst (compSubst α (diagSubst t)) β1 i =
        Finsupp.single i (∑ q ∈ P i, t q) := by
    intro t i
    ext r
    have hβ1_eval : ∀ q : PNat, β1 i q = if q ∈ P i then 1 else 0 := fun q => by
      simp [β1, Finsupp.finsetSum_apply, Finsupp.single_apply]
    have hβ1_supp : (β1 i).support = P i := by
      ext q; simp [Finsupp.mem_support_iff, hβ1_eval]
    simp only [compSubst, Finsupp.sum, hβ1_supp, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    trans (∑ q ∈ P i, t q * (α q r))
    · refine Finset.sum_congr rfl fun q hq => ?_
      rw [hβ1_eval q, if_pos hq, one_mul]
      by_cases ht : t q = 0
      · simp [diagSubst, ht]
      · simp [diagSubst, Finsupp.support_single_ne_zero _ ht]
    · trans (∑ q ∈ P i, if i = r then t q else 0)
      · refine Finset.sum_congr rfl fun q hq => ?_
        rw [hα_apply i q hq, Finsupp.single_apply]
        split_ifs <;> ring
      · split_ifs <;> simp
  have hpoly_eq : ∀ t : PNat → ℝ,
      ∑ ν ∈ sz, contentWeight ν t • subSub α (z ν) =
        (μ.prod fun i k => (∑ q ∈ P i, t q) ^ k) • v μ := by
    intro t
    have h1 : subSub α (subSub (diagSubst t) (subSub β1 (v μ))) =
        ∑ ν ∈ sz, contentWeight ν t • subSub α (z ν) := by
      rw [hz_eq, map_sum, map_sum]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [hz_cont ν hν t, map_smul]
    have h2 : subSub α (subSub (diagSubst t) (subSub β1 (v μ))) =
        subSub (diagSubst fun i => ∑ q ∈ P i, t q) (v μ) := by
      rw [← LieHom.comp_apply, subSub_comp, ← LieHom.comp_apply, subSub_comp]
      have heq : compSubst (compSubst α (diagSubst t)) β1 =
          diagSubst (fun i => ∑ q ∈ P i, t q) := funext (hcomp_diag t)
      rw [heq]
    rw [← h1, h2, hv μ hμ]
    rfl
  -- Apply a nonzero linear functional `f` with `f (v μ) ≠ 0` and equate `MvPolynomial.coeff (finsetContent S)`!
  let b := Module.Basis.ofVectorSpace ℝ Subalg
  have hcoord : ∃ coord, b.repr (v μ) coord ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hvne
    apply b.ext_elem
    intro c; rw [map_zero, Finsupp.zero_apply]; exact hall c
  obtain ⟨coord, hcoord_ne⟩ := hcoord
  let f : Subalg →ₗ[ℝ] ℝ := (Finsupp.lapply coord).comp b.repr.toLinearMap
  have hfne : f (v μ) ≠ 0 := hcoord_ne
  let pL : MvPolynomial PNat ℝ := ∑ ν ∈ sz, MvPolynomial.monomial ν (f (subSub α (z ν)))
  let pR : MvPolynomial PNat ℝ :=
    MvPolynomial.C (f (v μ)) * ∏ i ∈ μ.support, (∑ q ∈ P i, MvPolynomial.X q) ^ (μ i)
  have hp_eq : pL = pR := by
    apply MvPolynomial.funext
    intro t
    have hft := congrArg f (hpoly_eq t)
    rw [map_sum, map_smul, smul_eq_mul] at hft
    have hL : MvPolynomial.eval t pL = ∑ ν ∈ sz, contentWeight ν t * f (subSub α (z ν)) := by
      simp only [pL, map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [eval_monomial_eq_contentWeight, mul_comm]
    have hR : MvPolynomial.eval t pR = f (v μ) * (μ.prod fun i k => (∑ q ∈ P i, t q) ^ k) := by
      simp only [pR, map_mul, MvPolynomial.eval_C, map_prod, map_pow, map_sum,
        MvPolynomial.eval_X, Finsupp.prod]
    rw [hL, hR]
    have hft' : ∑ ν ∈ sz, contentWeight ν t * f (subSub α (z ν)) =
        (μ.prod fun i k => (∑ q ∈ P i, t q) ^ k) * f (v μ) := by
      simpa only [map_smul, smul_eq_mul] using hft
    rw [hft', mul_comm]
  have hc_eq := congrArg (MvPolynomial.coeff (finsetContent S)) hp_eq
  have hcL : MvPolynomial.coeff (finsetContent S) pL = 0 := by
    simp only [pL, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hmem
    · rw [hzS0 hmem, map_zero, map_zero]
    · rfl
  have hcR : MvPolynomial.coeff (finsetContent S) pR =
      f (v μ) * ∏ i ∈ μ.support, ((μ i).factorial : ℝ) := by
    simp only [pR, MvPolynomial.coeff_C_mul]
    congr 1
    rw [← hPunion]
    rw [coeff_finsetContent_prod_disjoint μ.support P hPdisj]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [← hPcard i hi, coeff_finsetContent_pow_sum]
    · intro i hi ν hν
      have hpow : ∀ k : ℕ, ∀ ν ∈ ((∑ q ∈ P i, MvPolynomial.X q : MvPolynomial PNat ℝ) ^ k).support,
          ν.support ⊆ P i := by
        intro k
        induction k with
        | zero =>
          intro ν hν
          simp only [pow_zero, MvPolynomial.support_one, Finset.mem_singleton] at hν
          simp [hν]
        | succ k ihk =>
          intro ν hν
          rw [pow_succ] at hν
          have hmul := MvPolynomial.support_mul _ _ hν
          rw [Finset.mem_add] at hmul
          rcases hmul with ⟨ν₁, hν₁, ν₂, hν₂, rfl⟩
          refine Finsupp.support_add.trans (Finset.union_subset (ihk ν₁ hν₁) ?_)
          have hsum := MvPolynomial.support_sum hν₂
          rw [Finset.mem_biUnion] at hsum
          rcases hsum with ⟨q, hq, hν₂q⟩
          have hqeq : ν₂ = Finsupp.single q 1 := by
            rw [MvPolynomial.X, MvPolynomial.support_monomial] at hν₂q
            simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hν₂q
            exact hν₂q
          rw [hqeq]
          exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hq)
      exact hpow (μ i) ν hν
  rw [hcL, hcR] at hc_eq
  have hprod_ne : (∏ i ∈ μ.support, ((μ i).factorial : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_ne_zero hfne hprod_ne hc_eq.symm

end

end OMA.P_mo_464808

-- Module IdealPres

namespace OMA.P_mo_464808

noncomputable section

open OMA.S_mo_464808

/-! ### 1. Nonempty Multisets and the Free Lie Algebra `BigFree = L(G_T)` -/

abbrev NEContent := { T : Content // T ≠ 0 }

def neCard (T : NEContent) : ℕ := T.1.sum fun _ k => k

lemma neCard_pos (T : NEContent) : 1 ≤ neCard T := by
  have hne : T.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr T.2
  obtain ⟨i, hi⟩ := hne
  have hpos : 0 < T.1 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle : T.1 i ≤ T.1.sum fun _ k => k :=
    Finset.single_le_sum (f := fun j => T.1 j) (fun _ _ => Nat.zero_le _) hi
  exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos hle)

def neSingle (i : PNat) : NEContent :=
  ⟨Finsupp.single i 1, by simp⟩

def neAdd (T : NEContent) (k : PNat) : NEContent :=
  ⟨T.1 + Finsupp.single k 1, by
    intro h
    have h0 := DFunLike.congr_fun h k
    simp at h0⟩

def nePair (i j : PNat) : NEContent := neAdd (neSingle i) j

lemma neCard_single (i : PNat) : neCard (neSingle i) = 1 := by
  simp [neCard, neSingle]

lemma neCard_add (T : NEContent) (k : PNat) : neCard (neAdd T k) = neCard T + 1 := by
  simp only [neCard, neAdd]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

lemma neCard_pair (i j : PNat) : neCard (nePair i j) = 2 := by
  simp [nePair, neCard_add, neCard_single]

lemma neAdd_comm (T : NEContent) (k l : PNat) : neAdd (neAdd T k) l = neAdd (neAdd T l) k := by
  apply Subtype.ext
  change T.1 + Finsupp.single k 1 + Finsupp.single l 1 = T.1 + Finsupp.single l 1 + Finsupp.single k 1
  rw [add_right_comm]

lemma nePair_comm (i j : PNat) : nePair i j = nePair j i := by
  apply Subtype.ext
  change Finsupp.single i 1 + Finsupp.single j 1 = Finsupp.single j 1 + Finsupp.single i 1
  rw [add_comm]

abbrev BigFree := FreeLieAlgebra ℝ NEContent

def G (T : NEContent) : BigFree := FreeLieAlgebra.of ℝ T

/-! ### 2. Split-Square-Zero Extension and Free Derivations `∂_k` -/

/-- Split square-zero extension `L ⋉ L` with bracket `[(a,b),(c,d)] = ([a,c], [a,d] + [b,c])`,
used to construct and equate derivations on `FreeLieAlgebra` via `FreeLieAlgebra.lift`. -/
structure SplitDer (L : Type*) where
  fst : L
  snd : L

namespace SplitDer

lemma ext {L : Type*} {x y : SplitDer L} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; simp_all

section Ops
variable {L : Type*} [LieRing L]

instance : Zero (SplitDer L) := ⟨⟨0, 0⟩⟩
instance : Add (SplitDer L) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (SplitDer L) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (SplitDer L) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Bracket (SplitDer L) (SplitDer L) :=
  ⟨fun x y => ⟨⁅x.fst, y.fst⁆, ⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆⟩⟩

@[simp] lemma zero_fst : (0 : SplitDer L).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : SplitDer L).snd = 0 := rfl
@[simp] lemma add_fst (x y : SplitDer L) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : SplitDer L) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : SplitDer L) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : SplitDer L) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : SplitDer L) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : SplitDer L) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma lie_fst (x y : SplitDer L) : ⁅x, y⁆.fst = ⁅x.fst, y.fst⁆ := rfl
@[simp] lemma lie_snd (x y : SplitDer L) : ⁅x, y⁆.snd = ⁅x.fst, y.snd⁆ + ⁅x.snd, y.fst⁆ := rfl

end Ops

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

instance : SMul ℝ (SplitDer L) := ⟨fun c x => ⟨c • x.fst, c • x.snd⟩⟩
@[simp] lemma smul_fst (c : ℝ) (x : SplitDer L) : (c • x).fst = c • x.fst := rfl
@[simp] lemma smul_snd (c : ℝ) (x : SplitDer L) : (c • x).snd = c • x.snd := rfl

instance : AddCommGroup (SplitDer L) where
  add_assoc a b c := by apply SplitDer.ext <;> exact add_assoc _ _ _
  zero_add a := by apply SplitDer.ext <;> exact zero_add _
  add_zero a := by apply SplitDer.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply SplitDer.ext <;> exact neg_add_cancel _
  add_comm a b := by apply SplitDer.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply SplitDer.ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ (SplitDer L) where
  one_smul a := by apply SplitDer.ext <;> exact one_smul _ _
  mul_smul r s a := by apply SplitDer.ext <;> exact mul_smul _ _ _
  smul_zero r := by apply SplitDer.ext <;> exact smul_zero _
  smul_add r a b := by apply SplitDer.ext <;> exact smul_add _ _ _
  add_smul r s a := by apply SplitDer.ext <;> exact add_smul _ _ _
  zero_smul a := by apply SplitDer.ext <;> exact zero_smul _ _

instance : LieRing (SplitDer L) where
  add_lie a b c := by
    apply SplitDer.ext
    · exact add_lie _ _ _
    · change ⁅a.fst + b.fst, c.snd⁆ + ⁅a.snd + b.snd, c.fst⁆ =
        (⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆) + (⁅b.fst, c.snd⁆ + ⁅b.snd, c.fst⁆)
      rw [add_lie, add_lie]; abel
  lie_add a b c := by
    apply SplitDer.ext
    · exact lie_add _ _ _
    · change ⁅a.fst, b.snd + c.snd⁆ + ⁅a.snd, b.fst + c.fst⁆ =
        (⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆) + (⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆)
      rw [lie_add, lie_add]; abel
  lie_self a := by
    apply SplitDer.ext
    · exact lie_self _
    · change ⁅a.fst, a.snd⁆ + ⁅a.snd, a.fst⁆ = 0
      rw [← lie_skew a.fst a.snd]; abel
  leibniz_lie a b c := by
    apply SplitDer.ext
    · exact leibniz_lie _ _ _
    · change ⁅a.fst, ⁅b.fst, c.snd⁆ + ⁅b.snd, c.fst⁆⁆ + ⁅a.snd, ⁅b.fst, c.fst⁆⁆ =
        (⁅⁅a.fst, b.fst⁆, c.snd⁆ + ⁅⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆, c.fst⁆) +
        (⁅b.fst, ⁅a.fst, c.snd⁆ + ⁅a.snd, c.fst⁆⁆ + ⁅b.snd, ⁅a.fst, c.fst⁆⁆)
      rw [lie_add, add_lie, lie_add, leibniz_lie a.fst b.fst c.snd,
        leibniz_lie a.fst b.snd c.fst, leibniz_lie a.snd b.fst c.fst]
      abel

instance : LieAlgebra ℝ (SplitDer L) where
  lie_smul r a b := by
    apply SplitDer.ext
    · exact lie_smul _ _ _
    · change ⁅a.fst, r • b.snd⁆ + ⁅a.snd, r • b.fst⁆ = r • (⁅a.fst, b.snd⁆ + ⁅a.snd, b.fst⁆)
      rw [lie_smul, lie_smul, smul_add]

def fstHom : SplitDer L →ₗ⁅ℝ⁆ L where
  toFun := SplitDer.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

def sndLin : SplitDer L →ₗ[ℝ] L where
  toFun := SplitDer.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SplitDer

/-- Lift a map `f : NEContent → BigFree` to the unique derivation of `BigFree` sending `G T ↦ f T`. -/
def freeDerLift (f : NEContent → BigFree) : BigFree →ₗ⁅ℝ⁆ SplitDer BigFree :=
  FreeLieAlgebra.lift ℝ fun T => ⟨G T, f T⟩

lemma freeDerLift_fst (f : NEContent → BigFree) (x : BigFree) :
    (freeDerLift f x).fst = x := by
  have h : SplitDer.fstHom.comp (freeDerLift f) = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro T
    simp [SplitDer.fstHom, freeDerLift, G]
  exact LieHom.congr_fun h x

def mkFreeDer (f : NEContent → BigFree) : BigFree →ₗ[ℝ] BigFree :=
  SplitDer.sndLin.comp (freeDerLift f).toLinearMap

lemma mkFreeDer_G (f : NEContent → BigFree) (T : NEContent) :
    mkFreeDer f (G T) = f T := by
  simp [mkFreeDer, freeDerLift, G, SplitDer.sndLin]

lemma mkFreeDer_lie (f : NEContent → BigFree) (x y : BigFree) :
    mkFreeDer f ⁅x, y⁆ = ⁅x, mkFreeDer f y⁆ + ⁅mkFreeDer f x, y⁆ := by
  change (freeDerLift f ⁅x, y⁆).snd = _
  rw [LieHom.map_lie]
  change ⁅(freeDerLift f x).fst, (freeDerLift f y).snd⁆ +
    ⁅(freeDerLift f x).snd, (freeDerLift f y).fst⁆ = _
  rw [freeDerLift_fst, freeDerLift_fst]
  rfl

/-- Uniqueness of derivations on `BigFree`: two derivations agreeing on all `G T` are equal. -/
lemma freeDer_ext {δ₁ δ₂ : BigFree →ₗ[ℝ] BigFree}
    (h1 : ∀ x y, δ₁ ⁅x, y⁆ = ⁅x, δ₁ y⁆ + ⁅δ₁ x, y⁆)
    (h2 : ∀ x y, δ₂ ⁅x, y⁆ = ⁅x, δ₂ y⁆ + ⁅δ₂ x, y⁆)
    (hgen : ∀ T : NEContent, δ₁ (G T) = δ₂ (G T)) :
    δ₁ = δ₂ := by
  let φ₁ : BigFree →ₗ⁅ℝ⁆ SplitDer BigFree :=
    { toFun := fun x => ⟨x, δ₁ x⟩
      map_add' := fun x y => by apply SplitDer.ext <;> simp
      map_smul' := fun r x => by apply SplitDer.ext <;> simp
      map_lie' := fun {x y} => by apply SplitDer.ext; rfl; exact h1 x y }
  let φ₂ : BigFree →ₗ⁅ℝ⁆ SplitDer BigFree :=
    { toFun := fun x => ⟨x, δ₂ x⟩
      map_add' := fun x y => by apply SplitDer.ext <;> simp
      map_smul' := fun r x => by apply SplitDer.ext <;> simp
      map_lie' := fun {x y} => by apply SplitDer.ext; rfl; exact h2 x y }
  have hφ : φ₁ = φ₂ := by
    apply FreeLieAlgebra.hom_ext
    intro T
    apply SplitDer.ext
    · rfl
    · exact hgen T
  ext x
  exact congrArg SplitDer.snd (LieHom.congr_fun hφ x)

/-- The commuting derivations `∂_k` on `BigFree` sending `G_T ↦ G_{T + k}`. -/
def derivOp (k : PNat) : BigFree →ₗ[ℝ] BigFree :=
  mkFreeDer fun T => G (neAdd T k)

lemma derivOp_G (k : PNat) (T : NEContent) : derivOp k (G T) = G (neAdd T k) :=
  mkFreeDer_G _ T

lemma derivOp_lie (k : PNat) (x y : BigFree) :
    derivOp k ⁅x, y⁆ = ⁅x, derivOp k y⁆ + ⁅derivOp k x, y⁆ :=
  mkFreeDer_lie _ x y

lemma derivOp_comm (k l : PNat) :
    (derivOp k).comp (derivOp l) = (derivOp l).comp (derivOp k) := by
  have hdiff : ((derivOp k).comp (derivOp l) - (derivOp l).comp (derivOp k)) = (0 : BigFree →ₗ[ℝ] BigFree) := by
    apply freeDer_ext
    · intro x y
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, derivOp_lie, map_add]
      rw [lie_sub, sub_lie]
      abel
    · intro x y; simp
    · intro T
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, derivOp_G,
        neAdd_comm T l k, sub_self]
  exact sub_eq_zero.mp hdiff

def derivList : List PNat → BigFree →ₗ[ℝ] BigFree
  | [] => LinearMap.id
  | s :: rest => (derivOp s).comp (derivList rest)

lemma derivList_nil (x : BigFree) : derivList [] x = x := rfl

lemma derivList_cons (s : PNat) (rest : List PNat) (x : BigFree) :
    derivList (s :: rest) x = derivOp s (derivList rest x) := rfl

lemma derivList_perm {L₁ L₂ : List PNat} (h : L₁.Perm L₂) : derivList L₁ = derivList L₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [derivList, ih]
  | swap a b L =>
    ext x
    simp only [derivList_cons]
    exact LinearMap.congr_fun (derivOp_comm b a) (derivList L x)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### 3. Relators `r(i, j, L)`, Ideal `I`, Quotient `kAlg`, and Semidirect Product `k ⋊ a_D` -/

def bigRel (i j : PNat) (L : List PNat) : BigFree :=
  derivList L ⁅G (neSingle i), G (neSingle j)⁆

def bigRelSet : Set BigFree :=
  { r | ∃ (i j : PNat) (L : List PNat), r = bigRel i j L }

def bigIdeal : LieIdeal ℝ BigFree :=
  LieSubmodule.lieSpan ℝ BigFree bigRelSet

abbrev KAlg := BigFree ⧸ bigIdeal

lemma derivOp_mem_bigIdeal (k : PNat) {x : BigFree} (hx : x ∈ bigIdeal) :
    derivOp k x ∈ bigIdeal := by
  let N : LieIdeal ℝ BigFree :=
    { carrier := { x | x ∈ bigIdeal ∧ derivOp k x ∈ bigIdeal }
      add_mem' := fun ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ =>
        ⟨bigIdeal.add_mem hx1 hy1, by rw [map_add]; exact bigIdeal.add_mem hx2 hy2⟩
      zero_mem' := ⟨bigIdeal.zero_mem, by rw [map_zero]; exact bigIdeal.zero_mem⟩
      smul_mem' := fun c _ ⟨hx1, hx2⟩ =>
        ⟨bigIdeal.smul_mem c hx1, by rw [map_smul]; exact bigIdeal.smul_mem c hx2⟩
      lie_mem := fun {a _} ⟨hx1, hx2⟩ =>
        ⟨bigIdeal.lie_mem hx1, by
          rw [derivOp_lie]
          exact bigIdeal.add_mem (bigIdeal.lie_mem hx2) (bigIdeal.lie_mem hx1)⟩ }
  have hle : bigIdeal ≤ N := by
    rw [bigIdeal, LieSubmodule.lieSpan_le]
    rintro _ ⟨i, j, L, rfl⟩
    refine ⟨LieSubmodule.subset_lieSpan ⟨i, j, L, rfl⟩, ?_⟩
    exact LieSubmodule.subset_lieSpan ⟨i, j, k :: L, rfl⟩
  exact (hle hx).2

/-- Descended commuting derivations `kDeriv k` on `KAlg = BigFree / bigIdeal`. -/
def kDeriv (k : PNat) : KAlg →ₗ[ℝ] KAlg :=
  bigIdeal.toSubmodule.liftQ ((mkQLie bigIdeal).toLinearMap.comp (derivOp k)) (by
    intro x hx
    change mkQLie bigIdeal (derivOp k x) = 0
    rw [mkQLie_apply, mkQ_eq_zero_iff]
    exact derivOp_mem_bigIdeal k hx)

lemma kDeriv_mkQ (k : PNat) (x : BigFree) :
    kDeriv k (mkQLie bigIdeal x) = mkQLie bigIdeal (derivOp k x) := rfl

lemma kDeriv_lie (k : PNat) (u v : KAlg) :
    kDeriv k ⁅u, v⁆ = ⁅u, kDeriv k v⁆ + ⁅kDeriv k u, v⁆ := by
  refine Quotient.inductionOn₂' u v fun x y => ?_
  change mkQLie bigIdeal (derivOp k ⁅x, y⁆) =
    mkQLie bigIdeal ⁅x, derivOp k y⁆ + mkQLie bigIdeal ⁅derivOp k x, y⁆
  rw [derivOp_lie, map_add]

lemma kDeriv_comm (k l : PNat) (u : KAlg) :
    kDeriv k (kDeriv l u) = kDeriv l (kDeriv k u) := by
  refine Quotient.inductionOn' u fun x => ?_
  change mkQLie bigIdeal (derivOp k (derivOp l x)) = mkQLie bigIdeal (derivOp l (derivOp k x))
  exact congrArg (mkQLie bigIdeal) (LinearMap.congr_fun (derivOp_comm k l) x)

/-- The semidirect product `KSemi = KAlg ⋊ a_D` where `a_D = PNat →₀ ℝ` is abelian
and `D_k` acts on `KAlg` by `kDeriv k`. -/
structure KSemi where
  kpart : KAlg
  dpart : PNat →₀ ℝ

namespace KSemi

lemma ext {x y : KSemi} (h1 : x.kpart = y.kpart) (h2 : x.dpart = y.dpart) : x = y := by
  cases x; cases y; simp_all

def actD (a : PNat →₀ ℝ) (v : KAlg) : KAlg :=
  a.sum fun k c => c • kDeriv k v

lemma actD_zero_left (v : KAlg) : actD 0 v = 0 := by simp [actD]
lemma actD_zero_right (a : PNat →₀ ℝ) : actD a 0 = 0 := by simp [actD]
lemma actD_add_left (a b : PNat →₀ ℝ) (v : KAlg) :
    actD (a + b) v = actD a v + actD b v := by
  simp only [actD]
  exact Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
lemma actD_add_right (a : PNat →₀ ℝ) (u v : KAlg) :
    actD a (u + v) = actD a u + actD a v := by
  simp only [actD, Finsupp.sum, map_add, smul_add, Finset.sum_add_distrib]
lemma actD_smul_left (r : ℝ) (a : PNat →₀ ℝ) (v : KAlg) :
    actD (r • a) v = r • actD a v := by
  simp only [actD]
  rw [Finsupp.sum_of_support_subset (r • a) Finsupp.support_smul (fun k c => c • kDeriv k v)
    (fun _ _ => zero_smul _ _)]
  simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]
lemma actD_smul_right (r : ℝ) (a : PNat →₀ ℝ) (v : KAlg) :
    actD a (r • v) = r • actD a v := by
  simp only [actD, Finsupp.sum, map_smul, smul_comm _ r, Finset.smul_sum]
lemma actD_lie (a : PNat →₀ ℝ) (u v : KAlg) :
    actD a ⁅u, v⁆ = ⁅u, actD a v⁆ + ⁅actD a u, v⁆ := by
  simp only [actD, Finsupp.sum, kDeriv_lie, smul_add, Finset.sum_add_distrib, lie_sum, sum_lie,
    lie_smul, smul_lie]
lemma actD_comm (a b : PNat →₀ ℝ) (v : KAlg) :
    actD a (actD b v) = actD b (actD a v) := by
  simp only [actD, Finsupp.sum, map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm (a l), kDeriv_comm]

instance : Zero KSemi := ⟨⟨0, 0⟩⟩
instance : Add KSemi := ⟨fun x y => ⟨x.kpart + y.kpart, x.dpart + y.dpart⟩⟩
instance : Neg KSemi := ⟨fun x => ⟨-x.kpart, -x.dpart⟩⟩
instance : Sub KSemi := ⟨fun x y => ⟨x.kpart - y.kpart, x.dpart - y.dpart⟩⟩
instance : SMul ℝ KSemi := ⟨fun c x => ⟨c • x.kpart, c • x.dpart⟩⟩
instance : Bracket KSemi KSemi :=
  ⟨fun x y => ⟨⁅x.kpart, y.kpart⁆ + actD x.dpart y.kpart - actD y.dpart x.kpart, 0⟩⟩

@[simp] lemma zero_kpart : (0 : KSemi).kpart = 0 := rfl
@[simp] lemma zero_dpart : (0 : KSemi).dpart = 0 := rfl
@[simp] lemma add_kpart (x y : KSemi) : (x + y).kpart = x.kpart + y.kpart := rfl
@[simp] lemma add_dpart (x y : KSemi) : (x + y).dpart = x.dpart + y.dpart := rfl
@[simp] lemma neg_kpart (x : KSemi) : (-x).kpart = -x.kpart := rfl
@[simp] lemma neg_dpart (x : KSemi) : (-x).dpart = -x.dpart := rfl
@[simp] lemma sub_kpart (x y : KSemi) : (x - y).kpart = x.kpart - y.kpart := rfl
@[simp] lemma sub_dpart (x y : KSemi) : (x - y).dpart = x.dpart - y.dpart := rfl
@[simp] lemma smul_kpart (c : ℝ) (x : KSemi) : (c • x).kpart = c • x.kpart := rfl
@[simp] lemma smul_dpart (c : ℝ) (x : KSemi) : (c • x).dpart = c • x.dpart := rfl
@[simp] lemma lie_kpart (x y : KSemi) :
    ⁅x, y⁆.kpart = ⁅x.kpart, y.kpart⁆ + actD x.dpart y.kpart - actD y.dpart x.kpart := rfl
@[simp] lemma lie_dpart (x y : KSemi) : ⁅x, y⁆.dpart = 0 := rfl

instance : AddCommGroup KSemi where
  add_assoc a b c := by apply KSemi.ext <;> exact add_assoc _ _ _
  zero_add a := by apply KSemi.ext <;> exact zero_add _
  add_zero a := by apply KSemi.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply KSemi.ext <;> exact neg_add_cancel _
  add_comm a b := by apply KSemi.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply KSemi.ext <;> exact sub_eq_add_neg _ _

instance : Module ℝ KSemi where
  one_smul a := by apply KSemi.ext <;> exact one_smul _ _
  mul_smul r s a := by apply KSemi.ext <;> exact mul_smul _ _ _
  smul_zero r := by apply KSemi.ext <;> exact smul_zero _
  smul_add r a b := by apply KSemi.ext <;> exact smul_add _ _ _
  add_smul r s a := by apply KSemi.ext <;> exact add_smul _ _ _
  zero_smul a := by apply KSemi.ext <;> exact zero_smul _ _

instance : LieRing KSemi where
  add_lie a b c := by
    apply KSemi.ext
    · change ⁅a.kpart + b.kpart, c.kpart⁆ + actD (a.dpart + b.dpart) c.kpart -
          actD c.dpart (a.kpart + b.kpart) =
        (⁅a.kpart, c.kpart⁆ + actD a.dpart c.kpart - actD c.dpart a.kpart) +
        (⁅b.kpart, c.kpart⁆ + actD b.dpart c.kpart - actD c.dpart b.kpart)
      rw [add_lie, actD_add_left, actD_add_right]; abel
    · simp
  lie_add a b c := by
    apply KSemi.ext
    · change ⁅a.kpart, b.kpart + c.kpart⁆ + actD a.dpart (b.kpart + c.kpart) -
          actD (b.dpart + c.dpart) a.kpart =
        (⁅a.kpart, b.kpart⁆ + actD a.dpart b.kpart - actD b.dpart a.kpart) +
        (⁅a.kpart, c.kpart⁆ + actD a.dpart c.kpart - actD c.dpart a.kpart)
      rw [lie_add, actD_add_right, actD_add_left]; abel
    · simp
  lie_self a := by
    apply KSemi.ext
    · change ⁅a.kpart, a.kpart⁆ + actD a.dpart a.kpart - actD a.dpart a.kpart = 0
      rw [lie_self, zero_add, sub_self]
    · rfl
  leibniz_lie a b c := by
    apply KSemi.ext
    · change ⁅a.kpart, ⁅b.kpart, c.kpart⁆ + actD b.dpart c.kpart - actD c.dpart b.kpart⁆ +
          actD a.dpart (⁅b.kpart, c.kpart⁆ + actD b.dpart c.kpart - actD c.dpart b.kpart) -
          actD 0 a.kpart =
        (⁅⁅a.kpart, b.kpart⁆ + actD a.dpart b.kpart - actD b.dpart a.kpart, c.kpart⁆ +
          actD 0 c.kpart - actD c.dpart (⁅a.kpart, b.kpart⁆ + actD a.dpart b.kpart - actD b.dpart a.kpart)) +
        (⁅b.kpart, ⁅a.kpart, c.kpart⁆ + actD a.dpart c.kpart - actD c.dpart a.kpart⁆ +
          actD b.dpart (⁅a.kpart, c.kpart⁆ + actD a.dpart c.kpart - actD c.dpart a.kpart) -
          actD 0 b.kpart)
      have hact_sub : ∀ (d : PNat →₀ ℝ) (u v : KAlg), actD d (u - v) = actD d u - actD d v := by
        intro d u v
        rw [sub_eq_add_neg, actD_add_right, ← neg_one_smul ℝ v, actD_smul_right, neg_one_smul, ← sub_eq_add_neg]
      simp only [actD_zero_left, lie_add, lie_sub, add_lie, sub_lie, actD_add_right, hact_sub,
        actD_lie, leibniz_lie a.kpart b.kpart c.kpart,
        actD_comm a.dpart b.dpart c.kpart, actD_comm a.dpart c.dpart b.kpart,
        actD_comm b.dpart c.dpart a.kpart]
      rw [← lie_skew b.kpart (actD c.dpart a.kpart)]
      abel
    · simp

instance : LieAlgebra ℝ KSemi where
  lie_smul r a b := by
    apply KSemi.ext
    · change ⁅a.kpart, r • b.kpart⁆ + actD a.dpart (r • b.kpart) - actD (r • b.dpart) a.kpart =
        r • (⁅a.kpart, b.kpart⁆ + actD a.dpart b.kpart - actD b.dpart a.kpart)
      rw [lie_smul, actD_smul_right, actD_smul_left, smul_sub, smul_add]
    · simp

end KSemi

/-! ### 4. Isomorphism `Ambient ≃ₗ⁅ℝ⁆ KSemi` (Proposition 4.1) -/

def dBar (i : PNat) : Ambient := ambientIdeal.mkQ (D i)
def eBar (i : PNat) : Ambient := ambientIdeal.mkQ (E i)

lemma dBar_comm (i j : PNat) : ⁅dBar i, dBar j⁆ = 0 := by
  change ambientIdeal.mkQ ⁅D i, D j⁆ = 0
  rw [mkQ_eq_zero_iff]
  exact LieSubmodule.subset_lieSpan (Or.inl ⟨i, j, rfl⟩)

lemma eBar_comm (i j : PNat) : ⁅eBar i, eBar j⁆ = 0 := by
  change ambientIdeal.mkQ ⁅E i, E j⁆ = 0
  rw [mkQ_eq_zero_iff]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))

lemma dBar_eBar_symm (i j : PNat) : ⁅dBar i, eBar j⁆ = ⁅dBar j, eBar i⁆ := by
  rw [← sub_eq_zero]
  change ambientIdeal.mkQ (⁅D i, E j⁆ - ⁅D j, E i⁆) = 0
  rw [mkQ_eq_zero_iff]
  exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨i, j, rfl⟩))

lemma ad_dBar_comm (i j : PNat) (x : Ambient) : ⁅dBar i, ⁅dBar j, x⁆⁆ = ⁅dBar j, ⁅dBar i, x⁆⁆ := by
  rw [leibniz_lie, dBar_comm, zero_lie, zero_add]

def adDList : List PNat → Ambient → Ambient
  | [] => id
  | k :: rest => fun x => ⁅dBar k, adDList rest x⁆

lemma adDList_perm {L₁ L₂ : List PNat} (h : L₁.Perm L₂) (x : Ambient) :
    adDList L₁ x = adDList L₂ x := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [adDList, ih]
  | swap a b L => exact ad_dBar_comm b a (adDList L x)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma adDList_zero (L : List PNat) : adDList L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [adDList, ih]

/-- Proposition 4.1(1): `ad(D_{t_1}) ⋯ ad(D_{t_m}) E_t` in `Ambient` depends only on the multiset `T`. -/
def gElemOfList (L : List PNat) (t : PNat) : Ambient := adDList L (eBar t)

lemma gElemOfList_eq {L₁ L₂ : List PNat} {t₁ t₂ : PNat}
    (h : (t₁ :: L₁).Perm (t₂ :: L₂)) :
    gElemOfList L₁ t₁ = gElemOfList L₂ t₂ := by
  by_cases ht : t₁ = t₂
  · subst ht
    exact adDList_perm ((List.perm_cons t₁).mp h) (eBar t₁)
  · have ht2_mem : t₂ ∈ L₁ := by
      have : t₂ ∈ t₁ :: L₁ := h.symm.mem_iff.mp List.mem_cons_self
      exact (List.mem_cons.mp this).resolve_left (Ne.symm ht)
    have hL1 : L₁.Perm (t₂ :: L₁.erase t₂) := List.perm_cons_erase ht2_mem
    let L' := L₁.erase t₂
    have hL2 : L₂.Perm (t₁ :: L') := by
      have h1 : (t₂ :: t₁ :: L').Perm (t₂ :: L₂) :=
        ((List.Perm.swap t₁ t₂ L').trans (List.Perm.cons t₁ hL1.symm)).trans h
      exact ((List.perm_cons t₂).mp h1).symm
    have hstep : gElemOfList (t₂ :: L') t₁ = gElemOfList (t₁ :: L') t₂ := by
      simp only [gElemOfList, adDList]
      have hrev1 : (t₂ :: L').Perm (L' ++ [t₂]) := (List.perm_append_singleton t₂ L').symm
      have hrev2 : (t₁ :: L').Perm (L' ++ [t₁]) := (List.perm_append_singleton t₁ L').symm
      have h1' : ⁅dBar t₂, adDList L' (eBar t₁)⁆ = adDList L' ⁅dBar t₂, eBar t₁⁆ := by
        have hcomp : ∀ M : List PNat, ∀ x : Ambient, adDList (M ++ [t₂]) x = adDList M ⁅dBar t₂, x⁆ := by
          intro M x; induction M with | nil => rfl | cons a r ih => simp [adDList, ih]
        rw [← hcomp L' (eBar t₁)]
        exact adDList_perm hrev1 (eBar t₁)
      have h2' : ⁅dBar t₁, adDList L' (eBar t₂)⁆ = adDList L' ⁅dBar t₁, eBar t₂⁆ := by
        have hcomp : ∀ M : List PNat, ∀ x : Ambient, adDList (M ++ [t₁]) x = adDList M ⁅dBar t₁, x⁆ := by
          intro M x; induction M with | nil => rfl | cons a r ih => simp [adDList, ih]
        rw [← hcomp L' (eBar t₂)]
        exact adDList_perm hrev2 (eBar t₂)
      rw [h1', h2', dBar_eBar_symm]
    calc
      gElemOfList L₁ t₁ = gElemOfList (t₂ :: L') t₁ := adDList_perm hL1 (eBar t₁)
      _ = gElemOfList (t₁ :: L') t₂ := hstep
      _ = gElemOfList L₂ t₂ := adDList_perm hL2.symm (eBar t₂)

lemma list_sum_map_toList {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Convert `T : Content` to a canonical `List PNat` with multiplicity `T i` for each `i`. -/
def contentToList (T : Content) : List PNat :=
  T.support.toList.flatMap fun i => List.replicate (T i) i

lemma count_contentToList (T : Content) (i : PNat) :
    (contentToList T).count i = T i := by
  simp only [contentToList, List.count_flatMap]
  rw [list_sum_map_toList]
  by_cases hi : i ∈ T.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [List.count_replicate, hji]
    · intro h; exact absurd hi h
  · rw [Finsupp.notMem_support_iff.mp hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [List.count_replicate, hji]

lemma contentToList_ne_nil (T : NEContent) : contentToList T.1 ≠ [] := by
  intro h
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr T.2
  have h0 : (contentToList T.1).count i = 0 := by rw [h]; simp
  rw [count_contentToList] at h0
  exact Finsupp.mem_support_iff.mp hi h0

lemma contentToList_add_perm (T : Content) (k : PNat) :
    (contentToList (T + Finsupp.single k 1)).Perm (k :: contentToList T) := by
  rw [List.perm_iff_count]
  intro i
  rw [count_contentToList, List.count_cons, count_contentToList, Finsupp.add_apply,
    Finsupp.single_apply]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, beq_iff_eq]

/-- The canonical element `G_T ∈ Ambient` for any nonempty multiset `T`. -/
def gElem (T : NEContent) : Ambient :=
  match h : contentToList T.1 with
  | [] => absurd h (contentToList_ne_nil T)
  | t :: rest => gElemOfList rest t

lemma gElem_eq_of_perm (T : NEContent) {t : PNat} {L : List PNat}
    (h : (contentToList T.1).Perm (t :: L)) :
    gElem T = gElemOfList L t := by
  unfold gElem
  split
  · next heq => exact absurd heq (contentToList_ne_nil T)
  · next t' rest heq =>
    exact gElemOfList_eq (heq ▸ h)

lemma gElem_single (i : PNat) : gElem (neSingle i) = eBar i := by
  apply gElem_eq_of_perm (neSingle i) (t := i) (L := [])
  rw [List.perm_iff_count]
  intro j
  rw [count_contentToList]
  simp [neSingle, Finsupp.single_apply, List.count_cons]

lemma gElem_add (T : NEContent) (k : PNat) :
    gElem (neAdd T k) = ⁅dBar k, gElem T⁆ := by
  obtain ⟨t, rest, hT⟩ := List.exists_cons_of_ne_nil (contentToList_ne_nil T)
  have h1 : gElem T = gElemOfList rest t := gElem_eq_of_perm T (hT ▸ List.Perm.refl _)
  have h2 : (contentToList (neAdd T k).1).Perm (t :: k :: rest) := by
    have hp := contentToList_add_perm T.1 k
    rw [hT] at hp
    exact hp.trans (List.Perm.swap t k rest)
  rw [gElem_eq_of_perm (neAdd T k) h2, h1]
  rfl

lemma gElem_pair (i j : PNat) : gElem (nePair i j) = ⁅dBar j, eBar i⁆ := by
  rw [nePair, gElem_add, gElem_single]

/-- Map `psi0 : BigFree → Ambient` sending `G T ↦ gElem T`. -/
def psi0 : BigFree →ₗ⁅ℝ⁆ Ambient :=
  FreeLieAlgebra.lift ℝ gElem

lemma psi0_G (T : NEContent) : psi0 (G T) = gElem T := by
  simp [psi0, G]

lemma psi0_derivOp (k : PNat) (x : BigFree) :
    psi0 (derivOp k x) = ⁅dBar k, psi0 x⁆ := by
  -- Both `x ↦ (psi0 x, psi0 (derivOp k x))` and `x ↦ (psi0 x, [dBar k, psi0 x])` are Lie homs `BigFree → SplitDer Ambient`!
  let φ₁ : BigFree →ₗ⁅ℝ⁆ SplitDer Ambient :=
    { toFun := fun z => ⟨psi0 z, psi0 (derivOp k z)⟩
      map_add' := fun a b => by apply SplitDer.ext <;> simp
      map_smul' := fun r a => by apply SplitDer.ext <;> simp
      map_lie' := fun {a b} => by
        apply SplitDer.ext
        · exact LieHom.map_lie psi0 a b
        · change psi0 (derivOp k ⁅a, b⁆) = ⁅psi0 a, psi0 (derivOp k b)⁆ + ⁅psi0 (derivOp k a), psi0 b⁆
          rw [derivOp_lie, map_add, LieHom.map_lie, LieHom.map_lie] }
  let φ₂ : BigFree →ₗ⁅ℝ⁆ SplitDer Ambient :=
    { toFun := fun z => ⟨psi0 z, ⁅dBar k, psi0 z⁆⟩
      map_add' := fun a b => by apply SplitDer.ext <;> simp
      map_smul' := fun r a => by apply SplitDer.ext <;> simp
      map_lie' := fun {a b} => by
        apply SplitDer.ext
        · exact LieHom.map_lie psi0 a b
        · change ⁅dBar k, psi0 ⁅a, b⁆⁆ = ⁅psi0 a, ⁅dBar k, psi0 b⁆⁆ + ⁅⁅dBar k, psi0 a⁆, psi0 b⁆
          rw [LieHom.map_lie, leibniz_lie, add_comm] }
  have hφ : φ₁ = φ₂ := by
    apply FreeLieAlgebra.hom_ext
    intro T
    apply SplitDer.ext
    · rfl
    · change psi0 (derivOp k (G T)) = ⁅dBar k, psi0 (G T)⁆
      rw [derivOp_G, psi0_G, psi0_G, gElem_add]
  exact congrArg SplitDer.snd (LieHom.congr_fun hφ x)

lemma psi0_derivList (L : List PNat) (x : BigFree) :
    psi0 (derivList L x) = adDList L (psi0 x) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [derivList_cons, adDList, psi0_derivOp, ih]

lemma psi0_kills_bigIdeal : bigIdeal ≤ psi0.ker := by
  rw [bigIdeal, LieSubmodule.lieSpan_le]
  rintro _ ⟨i, j, L, rfl⟩
  change psi0 (bigRel i j L) = 0
  rw [bigRel, psi0_derivList, LieHom.map_lie, psi0_G, psi0_G, gElem_single, gElem_single,
    eBar_comm, adDList_zero]

def psiK : KAlg →ₗ⁅ℝ⁆ Ambient :=
  liftLieQuot bigIdeal psi0 psi0_kills_bigIdeal

lemma psiK_mkQ (x : BigFree) : psiK (bigIdeal.mkQ x) = psi0 x := rfl

lemma psiK_kDeriv (k : PNat) (u : KAlg) :
    psiK (kDeriv k u) = ⁅dBar k, psiK u⁆ := by
  refine Quotient.inductionOn' u fun x => ?_
  change psi0 (derivOp k x) = ⁅dBar k, psi0 x⁆
  exact psi0_derivOp k x

/-- Lie homomorphism `psi : KSemi → Ambient` sending `(u, a) ↦ psiK u + ∑_k a_k • dBar k`. -/
def psi : KSemi →ₗ⁅ℝ⁆ Ambient where
  toFun x := psiK x.kpart + x.dpart.sum fun k c => c • dBar k
  map_add' x y := by
    change psiK (x.kpart + y.kpart) + (x.dpart + y.dpart).sum (fun k c => c • dBar k) =
      (psiK x.kpart + x.dpart.sum fun k c => c • dBar k) +
      (psiK y.kpart + y.dpart.sum fun k c => c • dBar k)
    have hsum : (x.dpart + y.dpart).sum (fun k c => c • dBar k) =
        x.dpart.sum (fun k c => c • dBar k) + y.dpart.sum (fun k c => c • dBar k) :=
      Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)
    rw [map_add, hsum]; abel
  map_smul' r x := by
    change psiK (r • x.kpart) + (r • x.dpart).sum (fun k c => c • dBar k) =
      r • (psiK x.kpart + x.dpart.sum fun k c => c • dBar k)
    rw [map_smul, Finsupp.sum_of_support_subset (r • x.dpart) Finsupp.support_smul
      (fun k c => c • dBar k) (fun _ _ => zero_smul _ _)]
    simp only [Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, mul_smul]
  map_lie' {x y} := by
    change psiK (⁅x.kpart, y.kpart⁆ + KSemi.actD x.dpart y.kpart - KSemi.actD y.dpart x.kpart) + 0 =
      ⁅psiK x.kpart + x.dpart.sum (fun k c => c • dBar k),
       psiK y.kpart + y.dpart.sum (fun k c => c • dBar k)⁆
    rw [add_zero, map_sub, map_add, LieHom.map_lie]
    have hact : ∀ (a : PNat →₀ ℝ) (v : KAlg),
        psiK (KSemi.actD a v) = ⁅a.sum (fun k c => c • dBar k), psiK v⁆ := by
      intro a v
      simp only [KSemi.actD, Finsupp.sum, map_sum, map_smul, psiK_kDeriv, sum_lie, smul_lie]
    have hdd : ⁅x.dpart.sum (fun k c => c • dBar k), y.dpart.sum (fun k c => c • dBar k)⁆ = 0 := by
      simp only [Finsupp.sum, sum_lie, lie_sum, smul_lie, lie_smul, dBar_comm, smul_zero,
        Finset.sum_const_zero]
    rw [hact x.dpart y.kpart, hact y.dpart x.kpart, add_lie, lie_add, lie_add, hdd, add_zero]
    rw [← lie_skew (y.dpart.sum fun k c => c • dBar k) (psiK x.kpart)]
    abel

/-- Inverse Lie homomorphism `phi : Ambient → KSemi` sending `D i ↦ (0, single i 1)`, `E i ↦ (G {i}, 0)`. -/
def phiFree : AmbientFree →ₗ⁅ℝ⁆ KSemi :=
  FreeLieAlgebra.lift ℝ fun
    | Sum.inl i => ⟨0, Finsupp.single i 1⟩
    | Sum.inr i => ⟨mkQLie bigIdeal (G (neSingle i)), 0⟩

lemma phiFree_kills_ambientIdeal : ambientIdeal ≤ phiFree.ker := by
  rw [ambientIdeal, LieSubmodule.lieSpan_le]
  intro r hr
  change phiFree r = 0
  rcases hr with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · -- [D i, D j]
    rw [LieHom.map_lie]
    simp only [phiFree, D, FreeLieAlgebra.lift_of_apply]
    apply KSemi.ext
    · change ⁅(0 : KAlg), 0⁆ + KSemi.actD _ 0 - KSemi.actD _ 0 = 0
      simp [KSemi.actD_zero_right]
    · rfl
  · -- [E i, E j]
    rw [LieHom.map_lie]
    simp only [phiFree, E, FreeLieAlgebra.lift_of_apply]
    apply KSemi.ext
    · change ⁅mkQLie bigIdeal (G (neSingle i)), mkQLie bigIdeal (G (neSingle j))⁆ +
        KSemi.actD 0 _ - KSemi.actD 0 _ = 0
      simp only [KSemi.actD_zero_left, add_zero, sub_zero, ← LieHom.map_lie]
      change mkQLie bigIdeal (bigRel i j []) = 0
      rw [mkQLie_apply, mkQ_eq_zero_iff]
      exact LieSubmodule.subset_lieSpan ⟨i, j, [], rfl⟩
    · rfl
  · -- [D i, E j] - [D j, E i]
    rw [map_sub, LieHom.map_lie, LieHom.map_lie]
    simp only [phiFree, D, E, FreeLieAlgebra.lift_of_apply]
    apply KSemi.ext
    · change (⁅(0 : KAlg), mkQLie bigIdeal (G (neSingle j))⁆ +
          KSemi.actD (Finsupp.single i 1) (mkQLie bigIdeal (G (neSingle j))) - KSemi.actD 0 0) -
        (⁅(0 : KAlg), mkQLie bigIdeal (G (neSingle i))⁆ +
          KSemi.actD (Finsupp.single j 1) (mkQLie bigIdeal (G (neSingle i))) - KSemi.actD 0 0) = 0
      have hact1 : ∀ a b : PNat,
          KSemi.actD (Finsupp.single a 1) (mkQLie bigIdeal (G (neSingle b))) =
          mkQLie bigIdeal (G (nePair b a)) := fun a b => by
        simp only [KSemi.actD]
        rw [Finsupp.sum_single_index (h := fun k c => c • kDeriv k (mkQLie bigIdeal (G (neSingle b))))
          (zero_smul ℝ _)]
        simp [one_smul, kDeriv_mkQ, derivOp_G, nePair]
      simp only [zero_lie, zero_add, KSemi.actD_zero_left, sub_zero, hact1, nePair_comm j i, sub_self]
    · simp

def phi : Ambient →ₗ⁅ℝ⁆ KSemi :=
  liftLieQuot ambientIdeal phiFree phiFree_kills_ambientIdeal

lemma phi_dBar (i : PNat) : phi (dBar i) = ⟨0, Finsupp.single i 1⟩ := by
  change phiFree (D i) = _
  simp [phiFree, D]

lemma phi_eBar (i : PNat) : phi (eBar i) = ⟨mkQLie bigIdeal (G (neSingle i)), 0⟩ := by
  change phiFree (E i) = _
  simp [phiFree, E]

lemma psi_comp_phi : psi.comp phi = LieHom.id := by
  have h : (psi.comp phi).comp (mkQLie ambientIdeal) = mkQLie ambientIdeal := by
    apply FreeLieAlgebra.hom_ext
    rintro (i | i)
    · change psi (phi (dBar i)) = dBar i
      rw [phi_dBar]
      change psiK 0 + (Finsupp.single i (1 : ℝ)).sum (fun k c => c • dBar k) = dBar i
      rw [map_zero, zero_add, Finsupp.sum_single_index (h := fun k c => c • dBar k) (zero_smul ℝ _),
        one_smul]
    · change psi (phi (eBar i)) = eBar i
      rw [phi_eBar]
      change psiK (mkQLie bigIdeal (G (neSingle i))) + (0 : PNat →₀ ℝ).sum (fun k c => c • dBar k) = eBar i
      rw [Finsupp.sum_zero_index, add_zero]
      exact (psi0_G (neSingle i)).trans (gElem_single i)
  ext x
  induction x using Quotient.inductionOn' with
  | h y => exact LieHom.congr_fun h y

lemma phi_gElem (T : NEContent) : phi (gElem T) = ⟨mkQLie bigIdeal (G T), 0⟩ := by
  -- Induction on `neCard T`!
  generalize hn : neCard T = n
  induction n generalizing T with
  | zero => have := neCard_pos T; omega
  | succ m ih =>
    rcases m with _ | m'
    · -- neCard T = 1: T = neSingle i
      obtain ⟨t, rest, hlist⟩ := List.exists_cons_of_ne_nil (contentToList_ne_nil T)
      have hlen : (contentToList T.1).length = 1 := by
        have hsum : (contentToList T.1).length = neCard T := by
          simp only [contentToList, neCard, List.length_flatMap, List.length_replicate, Finsupp.sum]
          exact list_sum_map_toList _ _
        omega
      have hrest : rest = [] := by rw [hlist] at hlen; simpa using hlen
      subst hrest
      have hTeq : T = neSingle t := by
        apply Subtype.ext; ext j
        rw [← count_contentToList, hlist]
        simp [neSingle, Finsupp.single_apply, List.count_cons]
      subst hTeq
      rw [gElem_single, phi_eBar]
    · -- neCard T = m' + 2 ≥ 2: peel off one element `k` from `T`
      obtain ⟨t, rest, hlist⟩ := List.exists_cons_of_ne_nil (contentToList_ne_nil T)
      have hlen : (contentToList T.1).length = m' + 2 := by
        have hsum : (contentToList T.1).length = neCard T := by
          simp only [contentToList, neCard, List.length_flatMap, List.length_replicate, Finsupp.sum]
          exact list_sum_map_toList _ _
        omega
      have hrest_ne : rest ≠ [] := by intro hr; rw [hlist, hr] at hlen; simp at hlen
      obtain ⟨k, rest', hrest⟩ := List.exists_cons_of_ne_nil hrest_ne
      let T' : NEContent := ⟨T.1 - Finsupp.single k 1, by
        intro h0
        have ht_ge : 1 ≤ T.1 t := by
          rw [← count_contentToList, hlist, List.count_cons]; simp
        by_cases htk : t = k
        · subst htk
          have h2 : 2 ≤ T.1 t := by
            rw [← count_contentToList, hlist, hrest, List.count_cons, List.count_cons]; simp
          have := DFunLike.congr_fun h0 t
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.zero_apply] at this
          omega
        · have := DFunLike.congr_fun h0 t
          have hkt : k ≠ t := Ne.symm htk
          simp only [Finsupp.tsub_apply, Finsupp.single_apply, hkt, ↓reduceIte, tsub_zero,
            Finsupp.zero_apply] at this
          omega⟩
      have hTk : T.1 k ≥ 1 := by
        rw [← count_contentToList, hlist, hrest, List.count_cons, List.count_cons]
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      have hT_eq : T = neAdd T' k := by
        apply Subtype.ext; ext j
        simp only [neAdd, T', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hjk
        · subst hjk; omega
        · omega
      have hcard' : neCard T' = m' + 1 := by
        have := neCard_add T' k
        rw [← hT_eq, hn] at this; omega
      rw [hT_eq, gElem_add, LieHom.map_lie, ih T' hcard', phi_dBar]
      apply KSemi.ext
      · change ⁅(0 : KAlg), mkQLie bigIdeal (G T')⁆ +
          KSemi.actD (Finsupp.single k 1) (mkQLie bigIdeal (G T')) - KSemi.actD 0 0 =
          mkQLie bigIdeal (G (neAdd T' k))
        simp [KSemi.actD, Finsupp.sum_single_index, kDeriv_mkQ, derivOp_G]
      · rfl

lemma phi_comp_psi : phi.comp psi = LieHom.id := by
  have hK : ∀ w : BigFree, phi (psiK (mkQLie bigIdeal w)) = ⟨mkQLie bigIdeal w, 0⟩ := by
    let embK : BigFree →ₗ⁅ℝ⁆ KSemi :=
      { toFun := fun w => ⟨mkQLie bigIdeal w, 0⟩
        map_add' := fun a b => by apply KSemi.ext <;> simp
        map_smul' := fun r a => by apply KSemi.ext <;> simp
        map_lie' := fun {a b} => by
          apply KSemi.ext
          · simp [KSemi.actD_zero_left]
          · simp }
    have hhom : phi.comp psi0 = embK := by
      apply FreeLieAlgebra.hom_ext
      intro T
      change phi (psi0 (G T)) = ⟨mkQLie bigIdeal (G T), 0⟩
      rw [psi0_G, phi_gElem]
    intro w
    exact LieHom.congr_fun hhom w
  have hD : ∀ a : PNat →₀ ℝ, phi (a.sum fun k c => c • dBar k) = ⟨0, a⟩ := by
    intro a
    simp only [Finsupp.sum, map_sum, map_smul, phi_dBar]
    apply KSemi.ext
    · have hk : ∀ (s : Finset PNat) (f : PNat → KSemi), (∑ k ∈ s, f k).kpart = ∑ k ∈ s, (f k).kpart := by
        intro s f; induction s using Finset.induction_on with | empty => rfl | insert x s hx ih => simp [Finset.sum_insert hx, ih]
      rw [hk]
      refine Finset.sum_eq_zero fun k _ => by simp
    · have hd : ∀ (s : Finset PNat) (f : PNat → KSemi), (∑ k ∈ s, f k).dpart = ∑ k ∈ s, (f k).dpart := by
        intro s f; induction s using Finset.induction_on with | empty => rfl | insert x s hx ih => simp [Finset.sum_insert hx, ih]
      change (∑ k ∈ a.support, a k • (⟨0, Finsupp.single k 1⟩ : KSemi)).dpart = a
      rw [hd]
      trans (∑ k ∈ a.support, Finsupp.single k (a k))
      · refine Finset.sum_congr rfl fun k _ => by simp
      · exact Finsupp.sum_single a
  apply LieHom.ext
  rintro ⟨u, a⟩
  apply KSemi.ext
  · induction u using Quotient.inductionOn' with
    | h z =>
      change (phi (psiK (mkQLie bigIdeal z) + a.sum fun k c => c • dBar k)).kpart = mkQLie bigIdeal z
      rw [map_add, hK z, hD a]
      simp
  · induction u using Quotient.inductionOn' with
    | h z =>
      change (phi (psiK (mkQLie bigIdeal z) + a.sum fun k c => c • dBar k)).dpart = a
      rw [map_add, hK z, hD a]
      simp

lemma psiK_injective : Function.Injective psiK := by
  intro u v huv
  have h1 : psi ⟨u, 0⟩ = psi ⟨v, 0⟩ := by
    change psiK u + (0 : PNat →₀ ℝ).sum _ = psiK v + (0 : PNat →₀ ℝ).sum _
    simpa using huv
  have h2 := congrArg (fun z => (phi z).kpart) h1
  have hu : (phi (psi ⟨u, 0⟩)).kpart = u := congrArg KSemi.kpart (LieHom.congr_fun phi_comp_psi ⟨u, 0⟩)
  have hv : (phi (psi ⟨v, 0⟩)).kpart = v := congrArg KSemi.kpart (LieHom.congr_fun phi_comp_psi ⟨v, 0⟩)
  rwa [hu, hv] at h2

/-! ### 5. Excess Grading, `k_top`, `projToSubalg`, and Lemma A (Section 5) -/

def excessOf (T : NEContent) : ℕ := neCard T - 2

/-- Combined content + excess diagonal scaling on `BigFree`:
`G T ↦ (contentWeight T.1 t * u ^ excessOf T) • G T`. -/
def bigScale (t : PNat → ℝ) (u : ℝ) : BigFree →ₗ⁅ℝ⁆ BigFree :=
  FreeLieAlgebra.lift ℝ fun T => (contentWeight T.1 t * u ^ excessOf T) • G T

lemma bigScale_G (t : PNat → ℝ) (u : ℝ) (T : NEContent) :
    bigScale t u (G T) = (contentWeight T.1 t * u ^ excessOf T) • G T := by
  simp [bigScale, G]

lemma bigScale_content_derivOp (t : PNat → ℝ) (k : PNat) (x : BigFree) :
    bigScale t 1 (derivOp k x) = t k • derivOp k (bigScale t 1 x) := by
  -- Both `z ↦ (bigScale t 1 z, bigScale t 1 (derivOp k z))` and `z ↦ (bigScale t 1 z, t k • derivOp k (bigScale t 1 z))`
  -- are Lie homs `BigFree → SplitDer BigFree`!
  let φ₁ : BigFree →ₗ⁅ℝ⁆ SplitDer BigFree :=
    { toFun := fun z => ⟨bigScale t 1 z, bigScale t 1 (derivOp k z)⟩
      map_add' := fun a b => by apply SplitDer.ext <;> simp
      map_smul' := fun r a => by apply SplitDer.ext <;> simp
      map_lie' := fun {a b} => by
        apply SplitDer.ext
        · exact LieHom.map_lie _ a b
        · change bigScale t 1 (derivOp k ⁅a, b⁆) =
            ⁅bigScale t 1 a, bigScale t 1 (derivOp k b)⁆ +
            ⁅bigScale t 1 (derivOp k a), bigScale t 1 b⁆
          rw [derivOp_lie, map_add, LieHom.map_lie, LieHom.map_lie] }
  let φ₂ : BigFree →ₗ⁅ℝ⁆ SplitDer BigFree :=
    { toFun := fun z => ⟨bigScale t 1 z, t k • derivOp k (bigScale t 1 z)⟩
      map_add' := fun a b => by
        apply SplitDer.ext
        · exact map_add _ a b
        · change t k • derivOp k (bigScale t 1 (a + b)) =
            t k • derivOp k (bigScale t 1 a) + t k • derivOp k (bigScale t 1 b)
          rw [map_add, map_add, smul_add]
      map_smul' := fun r a => by
        apply SplitDer.ext
        · exact map_smul _ r a
        · change t k • derivOp k (bigScale t 1 (r • a)) = r • (t k • derivOp k (bigScale t 1 a))
          rw [map_smul, map_smul, smul_comm]
      map_lie' := fun {a b} => by
        apply SplitDer.ext
        · exact LieHom.map_lie _ a b
        · change t k • derivOp k (bigScale t 1 ⁅a, b⁆) =
            ⁅bigScale t 1 a, t k • derivOp k (bigScale t 1 b)⁆ +
            ⁅t k • derivOp k (bigScale t 1 a), bigScale t 1 b⁆
          rw [LieHom.map_lie, derivOp_lie, smul_add, lie_smul, smul_lie] }
  have hφ : φ₁ = φ₂ := by
    apply FreeLieAlgebra.hom_ext
    intro T
    apply SplitDer.ext
    · rfl
    · change bigScale t 1 (derivOp k (G T)) = t k • derivOp k (bigScale t 1 (G T))
      rw [derivOp_G, bigScale_G, bigScale_G, map_smul, derivOp_G, smul_smul]
      congr 1
      simp only [one_pow, mul_one, neAdd, contentWeight_add, contentWeight_single, pow_one]
      ring
  exact congrArg SplitDer.snd (LieHom.congr_fun hφ x)

/-- Leading excess part `λ_{i,j,L}` of `bigRel i j L`. -/
def topRel (i j : PNat) (L : List PNat) : BigFree :=
  match L with
  | [] => ⁅G (neSingle i), G (neSingle j)⁆
  | _ :: _ =>
    let S : Content := (L.map fun k => Finsupp.single k 1).sum
    let Ti : NEContent := ⟨S + Finsupp.single i 1, by
      intro h; have := DFunLike.congr_fun h i; simp at this⟩
    let Tj : NEContent := ⟨S + Finsupp.single j 1, by
      intro h; have := DFunLike.congr_fun h j; simp at this⟩
    ⁅G Ti, G (neSingle j)⁆ + ⁅G (neSingle i), G Tj⁆

def topRelSet : Set BigFree :=
  { r | ∃ (i j : PNat) (L : List PNat), r = topRel i j L }

def topIdeal : LieIdeal ℝ BigFree :=
  LieSubmodule.lieSpan ℝ BigFree topRelSet

abbrev KTop := BigFree ⧸ topIdeal

/-- Embedding of `SubalgebraFree` into `BigFree` (excess 0): `ε i ↦ G {i}`, `F i j ↦ G {i, j}`. -/
def embSub : SubalgebraFree →ₗ⁅ℝ⁆ BigFree :=
  FreeLieAlgebra.lift ℝ fun
    | Sum.inl (i, j) => G (nePair i j)
    | Sum.inr i => G (neSingle i)

lemma psi0_comp_embSub : psi0.comp embSub = substitution := by
  apply FreeLieAlgebra.hom_ext
  rintro (⟨i, j⟩ | i)
  · simp only [LieHom.comp_apply, embSub, substitution, FreeLieAlgebra.lift_of_apply, psi0_G, gElem_pair]
    exact dBar_eBar_symm j i
  · simp only [LieHom.comp_apply, embSub, substitution, FreeLieAlgebra.lift_of_apply, psi0_G, gElem_single]
    rfl

/-- Retraction `projToSubalg : BigFree → Subalg` sending small `G_T` to `ε_bar` / `F_bar` and big `G_T` to `0`.
Kills `topIdeal` and satisfies `projToSubalg (embSub y) = subIdeal.mkQ y`! -/
def projToSubalg : BigFree →ₗ⁅ℝ⁆ Subalg :=
  FreeLieAlgebra.lift ℝ fun T =>
    if neCard T = 1 then
      match contentToList T.1 with
      | [i] => mkQLie subIdeal (ε i)
      | _ => 0
    else if neCard T = 2 then
      match contentToList T.1 with
      | [i, j] => mkQLie subIdeal (F i j)
      | _ => 0
    else 0

lemma projToSubalg_single (i : PNat) : projToSubalg (G (neSingle i)) = mkQLie subIdeal (ε i) := by
  simp only [projToSubalg, G, FreeLieAlgebra.lift_of_apply, neCard_single, ↓reduceIte]
  have hp : (contentToList (neSingle i).1).Perm [i] := by
    rw [List.perm_iff_count]; intro j
    rw [count_contentToList]; simp [neSingle, Finsupp.single_apply, List.count_cons]
  have hlen := hp.length_eq
  rcases h : contentToList (neSingle i).1 with _ | ⟨a, _ | ⟨b, c⟩⟩
  · rw [h] at hlen; simp at hlen
  · have ha : a ∈ [i] := hp.mem_iff.mp (by rw [h]; simp)
    rw [List.mem_singleton.mp ha]
  · rw [h] at hlen; simp at hlen

lemma projToSubalg_pair (i j : PNat) : projToSubalg (G (nePair i j)) = mkQLie subIdeal (F i j) := by
  simp only [projToSubalg, G, FreeLieAlgebra.lift_of_apply, neCard_pair]
  split_ifs with h1
  · omega
  · have hp : (contentToList (nePair i j).1).Perm [i, j] := by
      rw [List.perm_iff_count]; intro k
      rw [count_contentToList]
      simp [nePair, neAdd, neSingle, Finsupp.single_apply, List.count_cons]
      split_ifs <;> omega
    have hlen := hp.length_eq
    rcases h : contentToList (nePair i j).1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, d⟩⟩⟩
    · rw [h] at hlen; simp at hlen
    · rw [h] at hlen; simp at hlen
    · rw [h] at hp
      have hab : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
        have h1' : a ∈ [i, j] := hp.mem_iff.mp List.mem_cons_self
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1'
        rcases h1' with hai | haj
        · subst hai; left; refine ⟨rfl, ?_⟩
          have hp2 := (List.perm_cons a).mp hp
          have : b ∈ [j] := hp2.mem_iff.mp List.mem_cons_self
          exact List.mem_singleton.mp this
        · subst haj; right; refine ⟨rfl, ?_⟩
          have hp2 := (List.perm_cons a).mp (hp.trans (List.Perm.swap a i []))
          have : b ∈ [i] := hp2.mem_iff.mp List.mem_cons_self
          exact List.mem_singleton.mp this
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [← sub_eq_zero, ← map_sub, mkQLie_apply, mkQ_eq_zero_iff]
        exact LieSubmodule.subset_lieSpan (Or.inl ⟨a, b, rfl⟩)
    · rw [h] at hlen; simp at hlen

lemma projToSubalg_big {T : NEContent} (hT : 3 ≤ neCard T) : projToSubalg (G T) = 0 := by
  have h1 : neCard T ≠ 1 := by omega
  have h2 : neCard T ≠ 2 := by omega
  simp only [projToSubalg, G, FreeLieAlgebra.lift_of_apply, h1, h2, ↓reduceIte]

lemma projToSubalg_comp_embSub : projToSubalg.comp embSub = mkQLie subIdeal := by
  apply FreeLieAlgebra.hom_ext
  rintro (⟨i, j⟩ | i)
  · simp [LieHom.comp_apply, embSub, projToSubalg_pair, F]
  · simp [LieHom.comp_apply, embSub, projToSubalg_single, ε]

lemma projToSubalg_kills_topIdeal : topIdeal ≤ projToSubalg.ker := by
  rw [topIdeal, LieSubmodule.lieSpan_le]
  rintro _ ⟨i, j, L, rfl⟩
  change projToSubalg (topRel i j L) = 0
  cases L with
  | nil =>
    simp only [topRel, LieHom.map_lie, projToSubalg_single]
    change mkQLie subIdeal ⁅ε i, ε j⁆ = 0
    rw [mkQLie_apply, mkQ_eq_zero_iff]
    exact LieSubmodule.subset_lieSpan (Or.inr (Or.inl ⟨i, j, rfl⟩))
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [topRel, map_add, LieHom.map_lie, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      have hTi : (⟨Finsupp.single s 1 + Finsupp.single i 1, _⟩ : NEContent) = nePair s i := rfl
      have hTj : (⟨Finsupp.single s 1 + Finsupp.single j 1, _⟩ : NEContent) = nePair s j := rfl
      rw [hTi, hTj, projToSubalg_pair, projToSubalg_pair, projToSubalg_single, projToSubalg_single]
      rw [← lie_skew (mkQLie subIdeal (F s i)) (mkQLie subIdeal (ε j)), add_comm, ← sub_eq_add_neg]
      change mkQLie subIdeal (⁅ε i, F s j⁆ - ⁅ε j, F s i⁆) = 0
      rw [mkQLie_apply, mkQ_eq_zero_iff]
      exact LieSubmodule.subset_lieSpan (Or.inr (Or.inr ⟨i, s, j, rfl⟩))
    | cons s₂ rest' =>
      simp only [topRel, map_add, LieHom.map_lie]
      have hcard_sum : ∀ M : List PNat, (M.map fun k => Finsupp.single k 1).sum.sum (fun _ m => m) = M.length := by
        intro M
        induction M with
        | nil => simp
        | cons a r ihr =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          simp [ihr, add_comm]
      have h3i : 3 ≤ neCard ⟨((s :: s₂ :: rest').map fun k => Finsupp.single k 1).sum + Finsupp.single i 1,
          by intro h; have := DFunLike.congr_fun h i; simp at this⟩ := by
        simp only [neCard]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hcard_sum]
        simp
      have h3j : 3 ≤ neCard ⟨((s :: s₂ :: rest').map fun k => Finsupp.single k 1).sum + Finsupp.single j 1,
          by intro h; have := DFunLike.congr_fun h j; simp at this⟩ := by
        simp only [neCard]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hcard_sum]
        simp
      rw [projToSubalg_big h3i, projToSubalg_big h3j, zero_lie, lie_zero, add_zero]

end

end OMA.P_mo_464808

-- Module AmbientDiagonal

/-! Diagonal substitutions scale a generator by its content weight. -/
namespace OMA.P_mo_464808
noncomputable section
open OMA.S_mo_464808

lemma ambientSub_diag_dBar (t : PNat → ℝ) (i : PNat) :
    ambientSub (diagSubst t) (dBar i) = t i • dBar i := by
  change ambientIdeal.mkQ (ambientFreeSub (diagSubst t) (D i)) = t i • ambientIdeal.mkQ (D i)
  rw [ambientFreeSub_diag_D, map_smul]

lemma ambientSub_diag_eBar (t : PNat → ℝ) (i : PNat) :
    ambientSub (diagSubst t) (eBar i) = t i • eBar i := by
  change ambientIdeal.mkQ (ambientFreeSub (diagSubst t) (E i)) = t i • ambientIdeal.mkQ (E i)
  rw [ambientFreeSub_diag_E, map_smul]

lemma ambientSub_diag_adDList (t : PNat → ℝ) (L : List PNat) (x : Ambient) :
    ambientSub (diagSubst t) (adDList L x) = (L.map t).prod • adDList L (ambientSub (diagSubst t) x) := by
  induction L with
  | nil => simp [adDList]
  | cons a rest ih =>
    simp only [adDList, List.map_cons, List.prod_cons, LieHom.map_lie, ambientSub_diag_dBar, ih,
      smul_lie, lie_smul, smul_smul, mul_comm (rest.map t).prod (t a)]

theorem adDList_smul (L : List PNat) (c : ℝ) (x : Ambient) :
    adDList L (c • x) = c • adDList L x := by
  induction L with
  | nil => rfl
  | cons k l ih => simp only [adDList,ih,lie_smul]
theorem contentToList_prod_weight (μ : Content) (t : PNat → ℝ) :
    ((contentToList μ).map t).prod = contentWeight μ t := by
  classical
  have hs : (contentToList μ).toFinset = μ.support := by
    ext i
    simp only [List.mem_toFinset, Finsupp.mem_support_iff]
    rw [← count_contentToList μ i, ← Nat.pos_iff_ne_zero]
    exact List.count_pos_iff.symm
  rw [Finset.prod_list_map_count,hs]
  simp only [count_contentToList,contentWeight,Finsupp.prod]
lemma ambientSub_diag_gElem (t : PNat → ℝ) (T : NEContent) :
    ambientSub (diagSubst t) (gElem T) = contentWeight T.1 t • gElem T := by
  obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil (contentToList_ne_nil T)
  have hg : gElem T = gElemOfList l a := gElem_eq_of_perm T (h ▸ List.Perm.refl _)
  have hw := contentToList_prod_weight T.1 t
  rw [h, List.map_cons, List.prod_cons] at hw
  rw [hg, gElemOfList, ambientSub_diag_adDList, ambientSub_diag_eBar, adDList_smul,
    smul_smul, ←hw, mul_comm]

end

end OMA.P_mo_464808

-- Module ExcessFiltration

namespace OMA.P_mo_464808

noncomputable section

open OMA.S_mo_464808

/-! ### 1. Content + Excess Bigrading on `BigFree` -/

def contentCard (μ : Content) : ℕ := μ.sum fun _ k => k

lemma contentCard_zero : contentCard 0 = 0 := by simp [contentCard]

lemma contentCard_single (i : PNat) : contentCard (Finsupp.single i 1) = 1 := by
  simp [contentCard]

lemma contentCard_add (μ ν : Content) : contentCard (μ + ν) = contentCard μ + contentCard ν := by
  simp only [contentCard]
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma contentCard_finsetContent (S : Finset PNat) : contentCard (finsetContent S) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp [finsetContent_empty, contentCard_zero]
  | insert a s ha ih =>
    rw [finsetContent_insert ha, contentCard_add, contentCard_single, ih,
      Finset.card_insert_of_notMem ha, add_comm]

lemma contentCard_eq_zero_iff (μ : Content) : contentCard μ = 0 ↔ μ = 0 := by
  constructor
  · intro h
    ext i
    by_contra hi
    have hmem : i ∈ μ.support := Finsupp.mem_support_iff.mpr hi
    have hpos : 0 < μ i := Nat.pos_of_ne_zero hi
    have hle : μ i ≤ contentCard μ :=
      Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl; exact contentCard_zero

/-- Encode `(μ, d) : Content × ℕ` into a single `Content` by shifting `μ` up by 1 and placing `d` at `1`. -/
def encBiGrade (p : Content × ℕ) : Content :=
  Finsupp.single (1 : PNat) p.2 + p.1.mapDomain (fun k : PNat => k + 1)

lemma encBiGrade_injective : Function.Injective encBiGrade := by
  intro ⟨μ₁, d₁⟩ ⟨μ₂, d₂⟩ h
  have h1 := DFunLike.congr_fun h (1 : PNat)
  have hmap1 : ∀ μ : Content, (μ.mapDomain (fun k : PNat => k + 1)) (1 : PNat) = 0 := by
    intro μ
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    have hv := congrArg PNat.val hk
    change (k:ℕ) + 1 = 1 at hv
    have := k.pos
    omega
  simp only [encBiGrade, Finsupp.add_apply, Finsupp.single_eq_same, hmap1, add_zero] at h1
  have hμ : μ₁ = μ₂ := by
    ext k
    have hk := DFunLike.congr_fun h (k + 1)
    have hne : (1 : PNat) ≠ k + 1 := by
      intro heq
      have hval := congrArg PNat.val heq
      have hpos : (0 : ℕ) < (k : ℕ) := k.pos
      change 1 = (k : ℕ) + 1 at hval
      omega
    have hinj : Function.Injective (fun j : PNat => j + 1) := fun x y hxy => PNat.eq (by
      have := congrArg PNat.val hxy
      change (x : ℕ) + 1 = (y : ℕ) + 1 at this
      omega)
    simp only [encBiGrade, Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, zero_add,
      Finsupp.mapDomain_apply hinj] at hk
    exact hk
  exact Prod.ext hμ h1

lemma contentWeight_encBiGrade (p : Content × ℕ) (t' : PNat → ℝ) :
    contentWeight (encBiGrade p) t' = (t' 1) ^ p.2 * contentWeight p.1 (fun k => t' (k + 1)) := by
  simp only [encBiGrade, contentWeight_add, contentWeight_single]
  congr 1
  simp only [contentWeight]
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

/-- Linear independence of `(contentWeight μ t * u ^ d)` over `(μ, d) : Content × ℕ`. -/
lemma eq_zero_of_sum_content_excess_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset (Content × ℕ)) (v : Content × ℕ → V)
    (h : ∀ (t : PNat → ℝ) (u : ℝ), ∑ p ∈ s, (contentWeight p.1 t * u ^ p.2) • v p = 0) :
    ∀ p ∈ s, v p = 0 := by
  let s' : Finset Content := s.image encBiGrade
  let w : Content → V := fun ν =>
    if hν : ∃ p ∈ s, encBiGrade p = ν then v (Classical.choose hν) else 0
  have hw_eq : ∀ p ∈ s, w (encBiGrade p) = v p := by
    intro p hp
    have hex : ∃ q ∈ s, encBiGrade q = encBiGrade p := ⟨p, hp, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    have hch := (Classical.choose_spec hex).2
    rw [encBiGrade_injective hch]
  have hsum : ∀ t' : PNat → ℝ, ∑ ν ∈ s', contentWeight ν t' • w ν = 0 := by
    intro t'
    rw [Finset.sum_image (fun a _ b _ hab => encBiGrade_injective hab)]
    have hcongr : ∑ p ∈ s, contentWeight (encBiGrade p) t' • w (encBiGrade p) =
        ∑ p ∈ s, (contentWeight p.1 (fun k => t' (k + 1)) * (t' 1) ^ p.2) • v p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [contentWeight_encBiGrade, hw_eq p hp, mul_comm]
    rw [hcongr]
    exact h (fun k => t' (k + 1)) (t' 1)
  have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero (v:=w) hsum
  intro p hp
  rw [← hw_eq p hp]
  exact h0 (encBiGrade p) (Finset.mem_image_of_mem encBiGrade hp)

/-- Linear independence of `u ^ d` over `d : ℕ` (specialization at `μ = 0`). -/
lemma eq_zero_of_sum_pow_smul_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ℕ) (v : ℕ → V)
    (h : ∀ u : ℝ, ∑ d ∈ s, (u ^ d) • v d = 0) :
    ∀ d ∈ s, v d = 0 := by
  let s' : Finset (Content × ℕ) := s.image fun d => (0, d)
  have h0 := eq_zero_of_sum_content_excess_smul_eq_zero s' (fun p => v p.2) (by
    intro t u
    rw [Finset.sum_image (fun a _ b _ hab => congrArg Prod.snd hab)]
    simp only [contentWeight_zero, one_mul]
    exact h u)
  intro d hd
  exact h0 (0, d) (Finset.mem_image_of_mem _ hd)

def bigBiGrade (μ : Content) (p : ℕ) : Submodule ℝ BigFree where
  carrier := { x | ∀ (t : PNat → ℝ) (u : ℝ), bigScale t u x = (contentWeight μ t * u ^ p) • x }
  add_mem' hx hy t u := by rw [map_add, hx t u, hy t u, smul_add]
  zero_mem' t u := by simp
  smul_mem' c x hx t u := by rw [map_smul, hx t u, smul_comm]

def bigContent (μ : Content) : Submodule ℝ BigFree where
  carrier := { x | ∀ t : PNat → ℝ, bigScale t 1 x = contentWeight μ t • x }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

def bigExcess (p : ℕ) : Submodule ℝ BigFree where
  carrier := { x | ∀ u : ℝ, bigScale (fun _ => 1) u x = (u ^ p) • x }
  add_mem' hx hy u := by rw [map_add, hx u, hy u, smul_add]
  zero_mem' u := by simp
  smul_mem' c x hx u := by rw [map_smul, hx u, smul_comm]

lemma bigBiGrade_le_bigContent (μ : Content) (p : ℕ) : bigBiGrade μ p ≤ bigContent μ := by
  intro x hx t
  have := hx t 1
  simpa using this

lemma bigBiGrade_le_bigExcess (μ : Content) (p : ℕ) : bigBiGrade μ p ≤ bigExcess p := by
  intro x hx u
  have := hx (fun _ => 1) u
  have hw : contentWeight μ (fun _ => 1) = 1 := by simp [contentWeight]
  simpa [hw] using this

lemma bigFree_exists_biGrade_decomp (x : BigFree) :
    ∃ (s : Finset (Content × ℕ)) (v : Content × ℕ → BigFree),
      (∀ q ∈ s, v q ∈ bigBiGrade q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≤ contentCard q.1) ∧
      x = ∑ q ∈ s, v q := by
  let P : LieSubalgebra ℝ BigFree :=
    { carrier := { z | ∃ (s : Finset (Content × ℕ)) (v : Content × ℕ → BigFree),
        (∀ q ∈ s, v q ∈ bigBiGrade q.1 q.2 ∧ q.1 ≠ 0 ∧ q.2 ≤ contentCard q.1) ∧
        z = ∑ q ∈ s, v q }
      add_mem' := by
        rintro a b ⟨sa, va, hva, ha⟩ ⟨sb, vb, hvb, hb⟩
        refine ⟨sa ∪ sb, fun q => (if q ∈ sa then va q else 0) + (if q ∈ sb then vb q else 0), ?_, ?_⟩
        · intro q hq
          have hne_le : q.1 ≠ 0 ∧ q.2 ≤ contentCard q.1 := by
            rcases Finset.mem_union.mp hq with hqa | hqb
            · exact (hva q hqa).2
            · exact (hvb q hqb).2
          refine ⟨Submodule.add_mem _ ?_ ?_, hne_le.1, hne_le.2⟩
          · split_ifs with h; exact (hva q h).1; exact Submodule.zero_mem _
          · split_ifs with h; exact (hvb q h).1; exact Submodule.zero_mem _
        · rw [ha, hb, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left (fun q _ h => by simp [h])]
            refine Finset.sum_congr rfl fun q hq => by simp [hq]
          · rw [← Finset.sum_subset Finset.subset_union_right (fun q _ h => by simp [h])]
            refine Finset.sum_congr rfl fun q hq => by simp [hq]
      zero_mem' := ⟨∅, fun _ => 0, by simp, by simp⟩
      smul_mem' := by
        rintro c a ⟨s, v, hv, ha⟩
        refine ⟨s, fun q => c • v q, fun q hq => ⟨Submodule.smul_mem _ c (hv q hq).1, (hv q hq).2⟩, ?_⟩
        rw [ha, Finset.smul_sum]
      lie_mem' := by
        rintro a b ⟨sa, va, hva, ha⟩ ⟨sb, vb, hvb, hb⟩
        let s := (sa ×ˢ sb).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)
        let v : Content × ℕ → BigFree := fun q =>
          ∑ p ∈ (sa ×ˢ sb).filter (fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2) = q), ⁅va p.1, vb p.2⁆
        refine ⟨s, v, ?_, ?_⟩
        · intro q hq
          obtain ⟨⟨q1, q2⟩, hq12, hqeq⟩ := Finset.mem_image.mp hq
          rw [Finset.mem_product] at hq12
          have h1 := hva q1 hq12.1
          have h2 := hvb q2 hq12.2
          refine ⟨?_, ?_, ?_⟩
          · refine Submodule.sum_mem _ fun p hp => ?_
            rw [Finset.mem_filter, Finset.mem_product] at hp
            intro t u
            rw [LieHom.map_lie, (hva p.1 hp.1.1).1 t u, (hvb p.2 hp.1.2).1 t u,
              smul_lie, lie_smul, smul_smul]
            have hq1 : p.1.1 + p.2.1 = q.1 := congrArg Prod.fst hp.2
            have hq2 : p.1.2 + p.2.2 = q.2 := congrArg Prod.snd hp.2
            rw [← hq1, ← hq2, contentWeight_add, pow_add]
            congr 1; ring
          · have hq1 : q1.1 + q2.1 = q.1 := congrArg Prod.fst hqeq
            rw [← hq1]
            intro h0
            have hc := contentCard_add q1.1 q2.1
            rw [h0, contentCard_zero] at hc
            have hc1 : contentCard q1.1 = 0 := by omega
            exact h1.2.1 ((contentCard_eq_zero_iff q1.1).mp hc1)
          · have hq1 : q1.1 + q2.1 = q.1 := congrArg Prod.fst hqeq
            have hq2 : q1.2 + q2.2 = q.2 := congrArg Prod.snd hqeq
            rw [← hq1, ← hq2, contentCard_add]
            omega
        · rw [ha, hb, sum_lie]
          simp_rw [lie_sum]
          rw [← Finset.sum_product']
          exact (Finset.sum_fiberwise_of_maps_to (s := sa ×ˢ sb) (t := s)
            (g := fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2))
            (f := fun p => ⁅va p.1, vb p.2⁆) (fun p hp => Finset.mem_image_of_mem _ hp)).symm }
  have htop : P = ⊤ := by
    rw [eq_top_iff]
    have hgen : LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      let incl : LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) →ₗ⁅ℝ⁆ BigFree :=
        LieSubalgebra.incl _
      let back : BigFree →ₗ⁅ℝ⁆ LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) :=
        FreeLieAlgebra.lift ℝ fun g => ⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩
      have hcomp : incl.comp back = LieHom.id := by
        apply FreeLieAlgebra.hom_ext
        intro g; simp [incl, back]
      have hz : z = incl (back z) := (LieHom.congr_fun hcomp z).symm
      rw [hz]; exact (back z).2
    rw [← hgen, LieSubalgebra.lieSpan_le]
    rintro _ ⟨T, rfl⟩
    refine ⟨{(T.1, excessOf T)}, fun _ => G T, ?_, by simp [G]⟩
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    refine ⟨?_, T.2, ?_⟩
    · intro t u; exact bigScale_G t u T
    · change neCard T - 2 ≤ neCard T; omega
  have hx : x ∈ P := by rw [htop]; trivial
  exact hx

/-- Canonical projection onto the `(μ, p)` bi-graded component of `BigFree`. -/
def projBiFun (μ : Content) (p : ℕ) (x : BigFree) : BigFree :=
  let h := bigFree_exists_biGrade_decomp x
  let s := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  if (μ, p) ∈ s then v (μ, p) else 0

lemma projBiFun_eq_of_decomp {x : BigFree} {s : Finset (Content × ℕ)} {v : Content × ℕ → BigFree}
    (hv : ∀ q ∈ s, v q ∈ bigBiGrade q.1 q.2) (hx : x = ∑ q ∈ s, v q) (μ : Content) (p : ℕ) :
    projBiFun μ p x = if (μ, p) ∈ s then v (μ, p) else 0 := by
  unfold projBiFun
  set h := bigFree_exists_biGrade_decomp x
  set s₀ := Classical.choose h
  set v₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hv₀ := hspec.1
  have hx₀ := hspec.2
  let U := insert (μ, p) (s₀ ∪ s)
  let diff : Content × ℕ → BigFree := fun q =>
    (if q ∈ s₀ then v₀ q else 0) - (if q ∈ s then v q else 0)
  have hsum : ∀ (t : PNat → ℝ) (u : ℝ),
      ∑ q ∈ U, (contentWeight q.1 t * u ^ q.2) • diff q = 0 := by
    intro t u
    have hdiff_eq : ∀ q ∈ U, (contentWeight q.1 t * u ^ q.2) • diff q =
        bigScale t u (if q ∈ s₀ then v₀ q else 0) - bigScale t u (if q ∈ s then v q else 0) := by
      intro q _
      simp only [diff, smul_sub]
      congr 1
      · split_ifs with hq
        · exact ((hv₀ q hq).1 t u).symm
        · simp
      · split_ifs with hq
        · exact (hv q hq t u).symm
        · simp
    rw [Finset.sum_congr rfl hdiff_eq, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
    change x = ∑ q ∈ s₀, v₀ q at hx₀
    have hs0 : ∑ q ∈ U, (if q ∈ s₀ then v₀ q else 0) = x := by
      refine Eq.trans ?_ hx₀.symm
      symm
      rw [← Finset.sum_subset (Finset.subset_union_left.trans (Finset.subset_insert _ _))
        (fun q _ hq => by simp [hq])]
      exact Finset.sum_congr rfl fun q hq => by simp [hq]
    have hs1 : ∑ q ∈ U, (if q ∈ s then v q else 0) = x := by
      rw [hx]
      symm
      rw [← Finset.sum_subset (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        (fun q _ hq => by simp [hq])]
      exact Finset.sum_congr rfl fun q hq => by simp [hq]
    rw [hs0, hs1, sub_self]
  have h0 := eq_zero_of_sum_content_excess_smul_eq_zero U diff hsum (μ, p) (Finset.mem_insert_self _ _)
  exact sub_eq_zero.mp h0

def projBi (μ : Content) (p : ℕ) : BigFree →ₗ[ℝ] BigFree where
  toFun := projBiFun μ p
  map_add' x y := by
    obtain ⟨sx, vx, hvx, hx⟩ := bigFree_exists_biGrade_decomp x
    obtain ⟨sy, vy, hvy, hy⟩ := bigFree_exists_biGrade_decomp y
    have hxy : x + y = ∑ q ∈ sx ∪ sy, ((if q ∈ sx then vx q else 0) + (if q ∈ sy then vy q else 0)) := by
      rw [hx, hy, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun q _ h => by simp [h])]
        exact Finset.sum_congr rfl fun q hq => by simp [hq]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun q _ h => by simp [h])]
        exact Finset.sum_congr rfl fun q hq => by simp [hq]
    rw [projBiFun_eq_of_decomp (s := sx ∪ sy) (by
      intro q _
      refine Submodule.add_mem _ ?_ ?_
      · split_ifs with h; exact (hvx q h).1; exact Submodule.zero_mem _
      · split_ifs with h; exact (hvy q h).1; exact Submodule.zero_mem _) hxy,
      projBiFun_eq_of_decomp (fun q hq => (hvx q hq).1) hx,
      projBiFun_eq_of_decomp (fun q hq => (hvy q hq).1) hy]
    by_cases h1 : (μ, p) ∈ sx <;> by_cases h2 : (μ, p) ∈ sy <;> simp [h1, h2]
  map_smul' c x := by
    obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
    have hcx : c • x = ∑ q ∈ s, c • v q := by rw [hx, Finset.smul_sum]
    rw [projBiFun_eq_of_decomp (fun q hq => Submodule.smul_mem _ c (hv q hq).1) hcx,
      projBiFun_eq_of_decomp (fun q hq => (hv q hq).1) hx]
    simp only [RingHom.id_apply]
    split_ifs <;> simp

lemma projBi_mem (μ : Content) (p : ℕ) (x : BigFree) : projBi μ p x ∈ bigBiGrade μ p := by
  obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
  change projBiFun μ p x ∈ _
  rw [projBiFun_eq_of_decomp (fun q hq => (hv q hq).1) hx]
  split_ifs with h
  · exact (hv _ h).1
  · exact Submodule.zero_mem _

lemma projBi_zero_of_eq_zero (p : ℕ) (x : BigFree) : projBi 0 p x = 0 := by
  obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
  change projBiFun 0 p x = 0
  rw [projBiFun_eq_of_decomp (fun q hq => (hv q hq).1) hx]
  split_ifs with h
  · exact absurd rfl (hv _ h).2.1
  · rfl

lemma projBi_zero_of_gt_card (μ : Content) {p : ℕ} (hp : contentCard μ < p) (x : BigFree) :
    projBi μ p x = 0 := by
  obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
  change projBiFun μ p x = 0
  rw [projBiFun_eq_of_decomp (fun q hq => (hv q hq).1) hx]
  split_ifs with h
  · have hbound : p ≤ contentCard μ := (hv _ h).2.2; omega
  · rfl

lemma projBi_of_mem {μ : Content} {p : ℕ} {x : BigFree} (hx : x ∈ bigBiGrade μ p) :
    projBi μ p x = x := by
  change projBiFun μ p x = x
  rw [projBiFun_eq_of_decomp (s := {(μ, p)}) (v := fun _ => x) (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact hx) (by simp)]
  simp

lemma projBi_of_mem_ne {μ μ' : Content} {p p' : ℕ} {x : BigFree} (hx : x ∈ bigBiGrade μ' p')
    (hne : (μ, p) ≠ (μ', p')) : projBi μ p x = 0 := by
  change projBiFun μ p x = 0
  rw [projBiFun_eq_of_decomp (s := {(μ', p')}) (v := fun _ => x) (by intro q hq; rw [Finset.mem_singleton.mp hq]; exact hx) (by simp)]
  simp [hne]

/-- Projection onto the content-`μ` component of `BigFree`. -/
def projContent (μ : Content) : BigFree →ₗ[ℝ] BigFree :=
  ∑ p ∈ Finset.range (contentCard μ + 1), projBi μ p

lemma projContent_mem (μ : Content) (x : BigFree) : projContent μ x ∈ bigContent μ := by
  simp only [projContent, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun p _ => bigBiGrade_le_bigContent μ p (projBi_mem μ p x)

lemma projContent_zero (x : BigFree) : projContent 0 x = 0 := by
  simp [projContent, contentCard_zero, projBi_zero_of_eq_zero]

lemma projBi_projContent_same (μ : Content) (p : ℕ) (x : BigFree) :
    projBi μ p (projContent μ x) = projBi μ p x := by
  simp only [projContent, LinearMap.sum_apply, map_sum]
  by_cases hp : p ∈ Finset.range (contentCard μ + 1)
  · rw [Finset.sum_eq_single p]
    · exact projBi_of_mem (projBi_mem μ p x)
    · intro q _ hqp
      exact projBi_of_mem_ne (projBi_mem μ q x) (by intro h; exact hqp (congrArg Prod.snd h).symm)
    · intro h; exact absurd hp h
  · rw [Finset.mem_range] at hp
    rw [projBi_zero_of_gt_card μ (by omega) x]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [Finset.mem_range] at hq
    exact projBi_of_mem_ne (projBi_mem μ q x) (by intro h; have := congrArg Prod.snd h; omega)

lemma projContent_sum_decomp (x : BigFree) :
    ∃ s : Finset Content, x = ∑ μ ∈ s, projContent μ x := by
  obtain ⟨s0, v0, hv0, hx⟩ := bigFree_exists_biGrade_decomp x
  refine ⟨s0.image Prod.fst, ?_⟩
  have h1 : ∀ μ ∈ s0.image Prod.fst, projContent μ x = ∑ q ∈ s0.filter (fun q => q.1 = μ), v0 q := by
    intro μ _
    simp only [projContent, LinearMap.sum_apply]
    have hbi : ∀ p ∈ Finset.range (contentCard μ + 1),
        projBi μ p x = if (μ, p) ∈ s0 then v0 (μ, p) else 0 := fun p _ =>
      projBiFun_eq_of_decomp (fun q hq => (hv0 q hq).1) hx μ p
    rw [Finset.sum_congr rfl hbi]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q _ => q.2) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_range.mpr (by have := (hv0 q hq.1).2.2; rw [hq.2] at this; omega), ?_⟩
      rw [← hq.2]
      exact hq.1
    · intro q₁ hq₁ q₂ hq₂ h2
      rw [Finset.mem_filter] at hq₁ hq₂
      exact Prod.ext (hq₁.2.trans hq₂.2.symm) h2
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨(μ, p), Finset.mem_filter.mpr ⟨hp.2, rfl⟩, rfl⟩
    · intro q hq
      rw [Finset.mem_filter] at hq
      rcases q with ⟨μ', p'⟩
      dsimp at hq ⊢
      obtain ⟨_,rfl⟩ := hq; rfl
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem Prod.fst hq) v0]
  exact hx

lemma projContent_of_mem {μ : Content} {x : BigFree} (hx : x ∈ bigContent μ) :
    projContent μ x = x := by
  obtain ⟨s, hs⟩ := projContent_sum_decomp x
  let U := insert μ s
  have hsum : ∀ t : PNat → ℝ,
      ∑ ν ∈ U, contentWeight ν t • ((if ν = μ then x else 0) - (if ν ∈ s then projContent ν x else 0)) = 0 := by
    intro t
    have hterm : ∀ ν ∈ U,
        contentWeight ν t • ((if ν = μ then x else 0) - (if ν ∈ s then projContent ν x else 0)) =
        bigScale t 1 (if ν = μ then x else 0) - bigScale t 1 (if ν ∈ s then projContent ν x else 0) := by
      intro ν _
      rw [smul_sub]
      congr 1
      · split_ifs with h
        · subst h; exact (hx t).symm
        · simp
      · split_ifs with h
        · exact (projContent_mem ν x t).symm
        · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
    have hL : ∑ ν ∈ U, (if ν = μ then x else 0) = x := by
      simp [U, Finset.sum_ite_eq']
    have hR : ∑ ν ∈ U, (if ν ∈ s then projContent ν x else 0) = x := by
      refine Eq.trans ?_ hs.symm
      symm
      rw [← Finset.sum_subset (Finset.subset_insert μ s) (fun ν _ hν => by simp [hν])]
      exact Finset.sum_congr rfl fun ν hν => by simp [hν]
    rw [hL, hR, sub_self]
  have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero hsum μ (Finset.mem_insert_self _ _)
  by_cases hμs : μ ∈ s
  · simp only [↓reduceIte, hμs] at h0
    exact (sub_eq_zero.mp h0).symm
  · simp only [↓reduceIte, hμs, sub_zero] at h0
    rw [h0, map_zero]

lemma bigContent_eq_sum_projBi {μ : Content} {x : BigFree} (hx : x ∈ bigContent μ) :
    x = ∑ p ∈ Finset.range (contentCard μ + 1), projBi μ p x := by
  have h := projContent_of_mem hx
  simpa [projContent, LinearMap.sum_apply] using h.symm

lemma projContent_of_mem_ne {μ ν : Content} {x : BigFree} (hx : x ∈ bigContent ν) (hne : μ ≠ ν) :
    projContent μ x = 0 := by
  calc
    projContent μ x = projContent μ (∑ p ∈ Finset.range (contentCard ν + 1), projBi ν p x) :=
      congrArg _ (bigContent_eq_sum_projBi hx)
    _ = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro p _
      simp only [projContent, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun q _ => projBi_of_mem_ne (projBi_mem ν p x) (fun h => hne (congrArg Prod.fst h))

open scoped Classical

/-- Canonical projection onto the excess-`p` component of `BigFree`. -/
def excessPartFun (p : ℕ) (x : BigFree) : BigFree :=
  let h := bigFree_exists_biGrade_decomp x
  let s := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  ∑ q ∈ s.filter (fun q => q.2 = p), v q

lemma excessPartFun_eq_of_decomp {x : BigFree} {s : Finset ℕ} {w : ℕ → BigFree}
    (hw : ∀ d ∈ s, w d ∈ bigExcess d) (hx : x = ∑ d ∈ s, w d) (p : ℕ) :
    excessPartFun p x = if p ∈ s then w p else 0 := by
  unfold excessPartFun
  set h := bigFree_exists_biGrade_decomp x
  set s₀ := Classical.choose h
  set v₀ := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  have hv₀ := hspec.1
  have hx₀ := hspec.2
  let s1 : Finset ℕ := s₀.image Prod.snd
  let w₀ : ℕ → BigFree := fun d => ∑ q ∈ s₀.filter (fun q => q.2 = d), v₀ q
  have hw₀_mem : ∀ d, w₀ d ∈ bigExcess d := fun d =>
    Submodule.sum_mem _ fun q hq => by
      rw [Finset.mem_filter] at hq
      rw [← hq.2]
      exact bigBiGrade_le_bigExcess q.1 q.2 (hv₀ q hq.1).1
  have hx₀' : x = ∑ d ∈ s1, w₀ d := by
    rw [hx₀]
    exact (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem Prod.snd hq) v₀).symm
  let U := insert p (s1 ∪ s)
  let diff : ℕ → BigFree := fun d =>
    (if d ∈ s1 then w₀ d else 0) - (if d ∈ s then w d else 0)
  have hsum : ∀ u : ℝ, ∑ d ∈ U, (u ^ d) • diff d = 0 := by
    intro u
    have hterm : ∀ d ∈ U, (u ^ d) • diff d =
        bigScale (fun _ => 1) u (if d ∈ s1 then w₀ d else 0) -
        bigScale (fun _ => 1) u (if d ∈ s then w d else 0) := by
      intro d _
      simp only [diff, smul_sub]
      congr 1
      · split_ifs with hd; exact (hw₀_mem d u).symm; simp
      · split_ifs with hd; exact (hw d hd u).symm; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
    have hL : ∑ d ∈ U, (if d ∈ s1 then w₀ d else 0) = x := by
      rw [hx₀']; symm
      rw [← Finset.sum_subset (Finset.subset_union_left.trans (Finset.subset_insert _ _))
        (fun d _ hd => by simp [hd])]
      exact Finset.sum_congr rfl fun d hd => by simp [hd]
    have hR : ∑ d ∈ U, (if d ∈ s then w d else 0) = x := by
      rw [hx]; symm
      rw [← Finset.sum_subset (Finset.subset_union_right.trans (Finset.subset_insert _ _))
        (fun d _ hd => by simp [hd])]
      exact Finset.sum_congr rfl fun d hd => by simp [hd]
    rw [hL, hR, sub_self]
  have h0 := eq_zero_of_sum_pow_smul_eq_zero U diff hsum p (Finset.mem_insert_self _ _)
  have hw0_eq : w₀ p = if p ∈ s1 then w₀ p else 0 := by
    by_cases hp : p ∈ s1
    · simp [hp]
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.mem_filter] at hq
      exfalso; exact hp (hq.2 ▸ Finset.mem_image_of_mem Prod.snd hq.1)
  change w₀ p = if p ∈ s then w p else 0
  rw [hw0_eq]
  exact sub_eq_zero.mp h0

lemma bigFree_exists_excess_decomp (x : BigFree) :
    ∃ (s : Finset ℕ) (w : ℕ → BigFree), (∀ d ∈ s, w d ∈ bigExcess d) ∧ x = ∑ d ∈ s, w d := by
  obtain ⟨s₀, v₀, hv₀, hx⟩ := bigFree_exists_biGrade_decomp x
  refine ⟨s₀.image Prod.snd, fun d => ∑ q ∈ s₀.filter (fun q => q.2 = d), v₀ q, ?_, ?_⟩
  · intro d _
    exact Submodule.sum_mem _ fun q hq => by
      rw [Finset.mem_filter] at hq
      rw [← hq.2]
      exact bigBiGrade_le_bigExcess q.1 q.2 (hv₀ q hq.1).1
  · rw [hx]
    exact (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem Prod.snd hq) v₀).symm

def excessPart (p : ℕ) : BigFree →ₗ[ℝ] BigFree where
  toFun := excessPartFun p
  map_add' x y := by
    obtain ⟨sx, wx, hwx, hx⟩ := bigFree_exists_excess_decomp x
    obtain ⟨sy, wy, hwy, hy⟩ := bigFree_exists_excess_decomp y
    have hxy : x + y = ∑ d ∈ sx ∪ sy, ((if d ∈ sx then wx d else 0) + (if d ∈ sy then wy d else 0)) := by
      rw [hx, hy, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ h => by simp [h])]
        exact Finset.sum_congr rfl fun d hd => by simp [hd]
      · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ h => by simp [h])]
        exact Finset.sum_congr rfl fun d hd => by simp [hd]
    rw [excessPartFun_eq_of_decomp (s := sx ∪ sy) (by
      intro d _
      refine Submodule.add_mem _ ?_ ?_
      · split_ifs with h; exact hwx d h; exact Submodule.zero_mem _
      · split_ifs with h; exact hwy d h; exact Submodule.zero_mem _) hxy,
      excessPartFun_eq_of_decomp hwx hx, excessPartFun_eq_of_decomp hwy hy]
    by_cases h1 : p ∈ sx <;> by_cases h2 : p ∈ sy <;> simp [h1, h2]
  map_smul' c x := by
    obtain ⟨s, w, hw, hx⟩ := bigFree_exists_excess_decomp x
    have hcx : c • x = ∑ d ∈ s, c • w d := by rw [hx, Finset.smul_sum]
    rw [excessPartFun_eq_of_decomp (fun d hd => Submodule.smul_mem _ c (hw d hd)) hcx,
      excessPartFun_eq_of_decomp hw hx]
    simp only [RingHom.id_apply]
    split_ifs <;> simp

lemma excessPart_mem (p : ℕ) (x : BigFree) : excessPart p x ∈ bigExcess p := by
  obtain ⟨s, w, hw, hx⟩ := bigFree_exists_excess_decomp x
  change excessPartFun p x ∈ _
  rw [excessPartFun_eq_of_decomp hw hx]
  split_ifs with h; exact hw p h; exact Submodule.zero_mem _

lemma excessPart_of_mem {p : ℕ} {x : BigFree} (hx : x ∈ bigExcess p) :
    excessPart p x = x := by
  change excessPartFun p x = x
  rw [excessPartFun_eq_of_decomp (s := {p}) (w := fun _ => x)
    (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hx) (by simp)]
  simp

lemma excessPart_of_mem_ne {p q : ℕ} {x : BigFree} (hx : x ∈ bigExcess q) (hne : p ≠ q) :
    excessPart p x = 0 := by
  change excessPartFun p x = 0
  rw [excessPartFun_eq_of_decomp (s := {q}) (w := fun _ => x)
    (fun d hd => by rw [Finset.mem_singleton.mp hd]; exact hx) (by simp)]
  simp [hne]

lemma excessPart_sum_decomp (x : BigFree) :
    ∃ s : Finset ℕ, x = ∑ d ∈ s, excessPart d x := by
  obtain ⟨s, w, hw, hx⟩ := bigFree_exists_excess_decomp x
  refine ⟨s, ?_⟩
  conv_lhs => rw [hx]
  refine Finset.sum_congr rfl fun d hd => ?_
  change w d = excessPartFun d x
  rw [excessPartFun_eq_of_decomp hw hx, if_pos hd]

lemma projContent_excessPart (μ : Content) (p : ℕ) (x : BigFree) :
    projContent μ (excessPart p x) = projBi μ p x := by
  obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
  rw [hx, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hp : p = q.2
  · subst hp
    rw [excessPart_of_mem (bigBiGrade_le_bigExcess q.1 q.2 (hv q hq).1)]
    by_cases hμ : μ = q.1
    · subst hμ
      rw [projContent_of_mem (bigBiGrade_le_bigContent q.1 q.2 (hv q hq).1),
        projBi_of_mem (hv q hq).1]
    · rw [projContent_of_mem_ne (bigBiGrade_le_bigContent q.1 q.2 (hv q hq).1) hμ,
        projBi_of_mem_ne (hv q hq).1 (fun h => hμ (congrArg Prod.fst h))]
  · rw [excessPart_of_mem_ne (bigBiGrade_le_bigExcess q.1 q.2 (hv q hq).1) hp, map_zero,
      projBi_of_mem_ne (hv q hq).1 (fun h => hp (congrArg Prod.snd h))]

lemma excessPart_projContent (μ : Content) (p : ℕ) (x : BigFree) :
    excessPart p (projContent μ x) = projBi μ p x := by
  obtain ⟨s, v, hv, hx⟩ := bigFree_exists_biGrade_decomp x
  rw [hx, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  by_cases hμ : μ = q.1
  · subst hμ
    rw [projContent_of_mem (bigBiGrade_le_bigContent q.1 q.2 (hv q hq).1)]
    by_cases hp : p = q.2
    · subst hp
      rw [excessPart_of_mem (bigBiGrade_le_bigExcess q.1 q.2 (hv q hq).1),
        projBi_of_mem (hv q hq).1]
    · rw [excessPart_of_mem_ne (bigBiGrade_le_bigExcess q.1 q.2 (hv q hq).1) hp,
        projBi_of_mem_ne (hv q hq).1 (fun h => hp (congrArg Prod.snd h))]
  · rw [projContent_of_mem_ne (bigBiGrade_le_bigContent q.1 q.2 (hv q hq).1) hμ, map_zero,
      projBi_of_mem_ne (hv q hq).1 (fun h => hμ (congrArg Prod.fst h))]

/-- `hasExcessLe p x` means all excess components of `x` above `p` vanish. -/
def hasExcessLe (p : ℕ) (x : BigFree) : Prop :=
  ∀ q : ℕ, p < q → excessPart q x = 0

lemma hasExcessLe_zero_mem (p : ℕ) : hasExcessLe p 0 := fun q _ => by simp

lemma hasExcessLe_add {p : ℕ} {x y : BigFree} (hx : hasExcessLe p x) (hy : hasExcessLe p y) :
    hasExcessLe p (x + y) := fun q hq => by rw [map_add, hx q hq, hy q hq, add_zero]

lemma hasExcessLe_smul {p : ℕ} (c : ℝ) {x : BigFree} (hx : hasExcessLe p x) :
    hasExcessLe p (c • x) := fun q hq => by rw [map_smul, hx q hq, smul_zero]

lemma hasExcessLe_of_mem {p : ℕ} {x : BigFree} (hx : x ∈ bigExcess p) :
    hasExcessLe p x := fun q hq => excessPart_of_mem_ne hx (by omega)

lemma hasExcessLe_mono {p₁ p₂ : ℕ} (h : p₁ ≤ p₂) {x : BigFree} (hx : hasExcessLe p₁ x) :
    hasExcessLe p₂ x := fun q hq => hx q (by omega)

lemma hasExcessLe_sum {ι : Type*} {p : ℕ} {s : Finset ι} {f : ι → BigFree}
    (hf : ∀ i ∈ s, hasExcessLe p (f i)) : hasExcessLe p (∑ i ∈ s, f i) := fun q hq => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hf i hi q hq

lemma excessPart_lie_of_mem_left {q : ℕ} {a : BigFree} (ha : a ∈ bigExcess q) (b : BigFree) (p : ℕ) :
    excessPart p ⁅a, b⁆ = if q ≤ p then ⁅a, excessPart (p - q) b⁆ else 0 := by
  obtain ⟨sb, hb⟩ := excessPart_sum_decomp b
  conv_lhs => rw [hb, lie_sum, map_sum]
  have hmem : ∀ d : ℕ, ⁅a, excessPart d b⁆ ∈ bigExcess (q + d) := fun d u => by
    rw [LieHom.map_lie, ha u, excessPart_mem d b u, smul_lie, lie_smul, smul_smul, ← pow_add]
  by_cases hqp : q ≤ p
  · rw [if_pos hqp]
    by_cases hmem_sb : p - q ∈ sb
    · rw [Finset.sum_eq_single (p - q)]
      · have hqd : q + (p - q) = p := by omega
        have hm := hmem (p - q)
        rw [hqd] at hm
        exact excessPart_of_mem hm
      · intro d _ hne
        exact excessPart_of_mem_ne (hmem d) (by omega)
      · intro h; exact absurd hmem_sb h
    · have h0 : excessPart (p - q) b = 0 := by
        have hdecomp : excessPart (p - q) b = excessPart (p - q) (∑ d ∈ sb, excessPart d b) :=
          congrArg (excessPart (p - q)) hb
        rw [hdecomp, map_sum]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hne : p - q ≠ d := fun heq => hmem_sb (heq ▸ hd)
        exact excessPart_of_mem_ne (excessPart_mem d b) hne
      rw [h0, lie_zero]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hne : p ≠ q + d := by
        intro heq; apply hmem_sb
        have : p - q = d := by omega
        rwa [this]
      exact excessPart_of_mem_ne (hmem d) hne
  · rw [if_neg hqp]
    refine Finset.sum_eq_zero fun d _ => ?_
    exact excessPart_of_mem_ne (hmem d) (by omega)

lemma hasExcessLe_lie_of_mem_left {q r : ℕ} {a b : BigFree} (ha : a ∈ bigExcess q)
    (hb : hasExcessLe r b) : hasExcessLe (q + r) ⁅a, b⁆ := by
  intro d hd
  rw [excessPart_lie_of_mem_left ha b d]
  split_ifs with hqd
  · rw [hb (d - q) (by omega), lie_zero]
  · rfl

lemma hasExcessLe_projContent {p : ℕ} (μ : Content) {x : BigFree} (hx : hasExcessLe p x) :
    hasExcessLe p (projContent μ x) := by
  intro q hq
  rw [excessPart_projContent, ← projContent_excessPart, hx q hq, map_zero]

/-! ### 2. Finite-Dimensionality of Multilinear `bigContent (finsetContent S)` -/

lemma finsetContent_eq_add_iff {S : Finset PNat} {μ₁ μ₂ : Content}
    (h : μ₁ + μ₂ = finsetContent S) :
    μ₁ = finsetContent μ₁.support ∧ μ₂ = finsetContent (S \ μ₁.support) ∧ μ₁.support ⊆ S := by
  have hval : ∀ i : PNat, (finsetContent S) i = if i ∈ S then 1 else 0 := by
    intro i
    simp only [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hi : i ∈ S
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h'; exact absurd hi h'
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun heq => hi (heq ▸ hj)]
  have hsub : μ₁.support ⊆ S := by
    intro i hi
    have hpos : 0 < μ₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hsum := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, hval i] at hsum
    by_contra hnot
    rw [if_neg hnot] at hsum
    omega
  have hμ1 : μ₁ = finsetContent μ₁.support := by
    ext i
    have hsum := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, hval i] at hsum
    have h1 := hval i
    have hsup : (finsetContent μ₁.support) i = if i ∈ μ₁.support then 1 else 0 := by
      simp only [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hi : i ∈ μ₁.support
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h'; exact absurd hi h'
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun heq => hi (heq ▸ hj)]
    rw [hsup]
    by_cases hi : i ∈ μ₁.support
    · rw [if_pos hi]
      have hpos : 0 < μ₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hiS : i ∈ S := hsub hi
      rw [if_pos hiS] at hsum
      omega
    · rw [if_neg hi]
      exact Finsupp.notMem_support_iff.mp hi
  have hμ2 : μ₂ = finsetContent (S \ μ₁.support) := by
    ext i
    have hsum := DFunLike.congr_fun h i
    rw [Finsupp.add_apply, hval i] at hsum
    have hsup2 : (finsetContent (S \ μ₁.support)) i = if i ∈ S \ μ₁.support then 1 else 0 := by
      simp only [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hi : i ∈ S \ μ₁.support
      · rw [if_pos hi, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro h'; exact absurd hi h'
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun heq => hi (heq ▸ hj)]
    rw [hsup2]
    by_cases hiS : i ∈ S
    · rw [if_pos hiS] at hsum
      by_cases hi1 : i ∈ μ₁.support
      · have hpos : 0 < μ₁ i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi1)
        simp only [Finset.mem_sdiff, hiS, hi1, not_true_eq_false, and_false, ↓reduceIte]
        omega
      · have h0 : μ₁ i = 0 := Finsupp.notMem_support_iff.mp hi1
        simp only [Finset.mem_sdiff, hiS, hi1, not_false_eq_true, and_self, ↓reduceIte]
        omega
    · rw [if_neg hiS] at hsum
      simp only [Finset.mem_sdiff, hiS, false_and, ↓reduceIte]
      omega
  exact ⟨hμ1, hμ2, hsub⟩

lemma finsetContent_ne_zero {S : Finset PNat} (hS : S.Nonempty) : finsetContent S ≠ 0 := by
  intro h0
  have := contentCard_finsetContent S
  rw [h0, contentCard_zero] at this
  have := hS.card_pos
  omega

/-- Finite spanning set for `bigContent (finsetContent S)` using fuel recursion. -/
def mlBigSpanAux : ℕ → Finset PNat → Finset BigFree
  | 0, _ => ∅
  | fuel + 1, S =>
    if hS : S.Nonempty then
      insert (G ⟨finsetContent S, finsetContent_ne_zero hS⟩)
        ((S.powerset.filter fun A => A.Nonempty ∧ A ≠ S).biUnion fun A =>
          (mlBigSpanAux fuel A ×ˢ mlBigSpanAux fuel (S \ A)).image fun p => ⁅p.1, p.2⁆)
    else ∅

lemma mlBigSpanAux_eq_of_ge {f1 f2 : ℕ} {S : Finset PNat} (h1 : S.card ≤ f1) (h2 : S.card ≤ f2) :
    mlBigSpanAux f1 S = mlBigSpanAux f2 S := by
  induction f1 generalizing f2 S with
  | zero =>
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hS0
    cases f2 <;> simp [mlBigSpanAux]
  | succ m1 ih =>
    cases f2 with
    | zero =>
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hS0; simp [mlBigSpanAux]
    | succ m2 =>
      simp only [mlBigSpanAux]
      split_ifs with hS
      · congr 1
        refine Finset.biUnion_congr rfl fun A hA => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hA
        have hAlt : A.card < S.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA.1, hA.2.2⟩)
        have hSAlt : (S \ A).card < S.card := by
          rw [Finset.card_sdiff_of_subset hA.1]
          have := hA.2.1.card_pos; omega
        rw [ih (f2 := m2) (S := A) (by omega) (by omega),
          ih (f2 := m2) (S := S \ A) (by omega) (by omega)]
      · rfl

def mlBigSpan (S : Finset PNat) : Finset BigFree :=
  mlBigSpanAux S.card S

lemma mlBigSpan_G {S : Finset PNat} (hS : S.Nonempty) :
    G ⟨finsetContent S, finsetContent_ne_zero hS⟩ ∈ mlBigSpan S := by
  unfold mlBigSpan
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hS).ne'
  rw [hk, mlBigSpanAux, dif_pos hS]
  exact Finset.mem_insert_self _ _

lemma mlBigSpan_lie {S A : Finset PNat} (hAS : A ⊆ S) (hAne : A.Nonempty) (hAneS : A ≠ S)
    {x y : BigFree} (hx : x ∈ mlBigSpan A) (hy : y ∈ mlBigSpan (S \ A)) :
    ⁅x, y⁆ ∈ mlBigSpan S := by
  have hSne : S.Nonempty := hAne.mono hAS
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hSne).ne'
  have hAlt : A.card ≤ k := by
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, hAneS⟩); omega
  have hSAlt : (S \ A).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hAS]; have := hAne.card_pos; omega
  unfold mlBigSpan at hx hy ⊢
  rw [hk, mlBigSpanAux, dif_pos hSne]
  refine Finset.mem_insert_of_mem ?_
  rw [Finset.mem_biUnion]
  refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, hAne, hAneS⟩, ?_⟩
  rw [Finset.mem_image]
  refine ⟨(x, y), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
  · rwa [mlBigSpanAux_eq_of_ge hAlt (le_refl A.card)]
  · rwa [mlBigSpanAux_eq_of_ge hSAlt (le_refl (S \ A).card)]

lemma projContent_eq_zero_of_notMem_decomp {x : BigFree} {s : Finset Content}
    (hx : x = ∑ μ ∈ s, projContent μ x) {ν : Content} (hν : ν ∉ s) :
    projContent ν x = 0 := by
  conv_lhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_eq_zero fun μ hμ =>
    projContent_of_mem_ne (projContent_mem μ x) (fun h => hν (h ▸ hμ))

lemma support_finsetContent (S : Finset PNat) : (finsetContent S).support = S := by
  ext i
  rw [Finsupp.mem_support_iff]
  have hval : (finsetContent S) i = if i ∈ S then 1 else 0 := by
    simp only [finsetContent, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hi : i ∈ S
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h'; exact absurd hi h'
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun j hj => by simp [show j ≠ i from fun heq => hi (heq ▸ hj)]
  rw [hval]
  split_ifs with hi <;> simp [hi]

lemma projContent_lie_finsetContent (x y : BigFree) (S : Finset PNat) :
    projContent (finsetContent S) ⁅x, y⁆ =
      ∑ A ∈ S.powerset.filter (fun A => A.Nonempty ∧ A ≠ S),
        ⁅projContent (finsetContent A) x, projContent (finsetContent (S \ A)) y⁆ := by
  obtain ⟨sx0, hx0⟩ := projContent_sum_decomp x
  obtain ⟨sy0, hy0⟩ := projContent_sum_decomp y
  let sx := sx0 ∪ S.powerset.image finsetContent
  let sy := sy0 ∪ S.powerset.image finsetContent
  have hx : x = ∑ μ ∈ sx, projContent μ x := by
    conv_lhs => rw [hx0]
    exact Finset.sum_subset Finset.subset_union_left fun μ _ hμ =>
      projContent_eq_zero_of_notMem_decomp hx0 hμ
  have hy : y = ∑ μ ∈ sy, projContent μ y := by
    conv_lhs => rw [hy0]
    exact Finset.sum_subset Finset.subset_union_left fun μ _ hμ =>
      projContent_eq_zero_of_notMem_decomp hy0 hμ
  conv_lhs => rw [hx, hy]
  rw [sum_lie]
  simp_rw [lie_sum]
  rw [map_sum]
  simp_rw [map_sum]
  have hterm : ∀ μ₁ μ₂ : Content,
      projContent (finsetContent S) ⁅projContent μ₁ x, projContent μ₂ y⁆ =
      if μ₁ + μ₂ = finsetContent S then ⁅projContent μ₁ x, projContent μ₂ y⁆ else 0 := by
    intro μ₁ μ₂
    have hmem : ⁅projContent μ₁ x, projContent μ₂ y⁆ ∈ bigContent (μ₁ + μ₂) := fun t => by
      rw [LieHom.map_lie, projContent_mem μ₁ x t, projContent_mem μ₂ y t, smul_lie, lie_smul,
        smul_smul, contentWeight_add]
    split_ifs with h
    · rw [← h]; exact projContent_of_mem hmem
    · exact projContent_of_mem_ne hmem (Ne.symm h)
  simp_rw [hterm]
  rw [← Finset.sum_product', ← Finset.sum_filter]
  let F := (sx ×ˢ sy).filter (fun p : Content × Content => p.1 + p.2 = finsetContent S)
  let Gf := S.powerset.filter (fun A : Finset PNat => A.Nonempty ∧ A ≠ S)
  have hF_trim : ∑ p ∈ F, ⁅projContent p.1 x, projContent p.2 y⁆ =
      ∑ p ∈ F.filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0), ⁅projContent p.1 x, projContent p.2 y⁆ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpF hp => ?_
    rw [Finset.mem_filter] at hp
    by_cases h1 : p.1 = 0
    · rw [h1, projContent_zero, zero_lie]
    · by_cases h2 : p.2 = 0
      · rw [h2, projContent_zero, lie_zero]
      · exfalso; exact hp ⟨hpF, h1, h2⟩
  rw [hF_trim]
  refine Finset.sum_nbij' (fun p => p.1.support) (fun A => (finsetContent A, finsetContent (S \ A)))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨_, hμ2, hsub⟩ := finsetContent_eq_add_iff hp.1.2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hsub, Finsupp.support_nonempty_iff.mpr hp.2.1, ?_⟩
    intro heq
    rw [heq, Finset.sdiff_self, finsetContent_empty] at hμ2
    exact hp.2.2 hμ2
  · intro A hA
    rw [Finset.mem_filter, Finset.mem_powerset] at hA
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
    have hSA : S \ A ⊆ S := Finset.sdiff_subset
    have hSA_ne : (S \ A).Nonempty := Finset.sdiff_nonempty.mpr fun hsub =>
      hA.2.2 (Finset.Subset.antisymm hA.1 hsub)
    refine ⟨⟨⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hA.1)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hSA))⟩, ?_⟩,
      finsetContent_ne_zero hA.2.1, finsetContent_ne_zero hSA_ne⟩
    rw [← finsetContent_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hA.1]
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨hμ1, hμ2, _⟩ := finsetContent_eq_add_iff hp.1.2
    exact Prod.ext hμ1.symm hμ2.symm
  · intro A _; exact support_finsetContent A
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨hμ1, hμ2, _⟩ := finsetContent_eq_add_iff hp.1.2
    rw [← hμ1, ← hμ2]

lemma bigContent_le_span_mlBigSpan (S : Finset PNat) :
    bigContent (finsetContent S) ≤ Submodule.span ℝ (mlBigSpan S : Set BigFree) := by
  have hall : ∀ x : BigFree, ∀ T : Finset PNat,
      projContent (finsetContent T) x ∈ Submodule.span ℝ (mlBigSpan T : Set BigFree) := by
    let P : LieSubalgebra ℝ BigFree :=
      { carrier := { x | ∀ T : Finset PNat,
          projContent (finsetContent T) x ∈ Submodule.span ℝ (mlBigSpan T : Set BigFree) }
        add_mem' := fun hx hy T => by rw [map_add]; exact Submodule.add_mem _ (hx T) (hy T)
        zero_mem' := fun T => by rw [map_zero]; exact Submodule.zero_mem _
        smul_mem' := fun c x hx T => by rw [map_smul]; exact Submodule.smul_mem _ c (hx T)
        lie_mem' := fun {x y} hx hy T => by
          rw [projContent_lie_finsetContent]
          refine Submodule.sum_mem _ fun A hA => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hA
          have hxA := hx A
          have hyA := hy (T \ A)
          refine Submodule.span_induction (p := fun a _ =>
            ⁅a, projContent (finsetContent (T \ A)) y⁆ ∈ Submodule.span ℝ (mlBigSpan T : Set BigFree))
            ?_ ?_ ?_ ?_ hxA
          · intro a ha
            refine Submodule.span_induction (p := fun b _ =>
              ⁅a, b⁆ ∈ Submodule.span ℝ (mlBigSpan T : Set BigFree))
              ?_ ?_ ?_ ?_ hyA
            · intro b hb
              exact Submodule.subset_span (mlBigSpan_lie hA.1 hA.2.1 hA.2.2 ha hb)
            · rw [lie_zero]; exact Submodule.zero_mem _
            · intro b₁ b₂ _ _ h1 h2; rw [lie_add]; exact Submodule.add_mem _ h1 h2
            · intro c b _ h1; rw [lie_smul]; exact Submodule.smul_mem _ c h1
          · rw [zero_lie]; exact Submodule.zero_mem _
          · intro a₁ a₂ _ _ h1 h2; rw [add_lie]; exact Submodule.add_mem _ h1 h2
          · intro c a _ h1; rw [smul_lie]; exact Submodule.smul_mem _ c h1 }
    have htop : P = ⊤ := by
      rw [eq_top_iff]
      have hgen : LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) = ⊤ := by
        rw [eq_top_iff]
        intro z _
        let incl : LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) →ₗ⁅ℝ⁆ BigFree :=
          LieSubalgebra.incl _
        let back : BigFree →ₗ⁅ℝ⁆ LieSubalgebra.lieSpan ℝ BigFree (Set.range (FreeLieAlgebra.of ℝ)) :=
          FreeLieAlgebra.lift ℝ fun g => ⟨FreeLieAlgebra.of ℝ g, LieSubalgebra.subset_lieSpan ⟨g, rfl⟩⟩
        have hcomp : incl.comp back = LieHom.id := by
          apply FreeLieAlgebra.hom_ext; intro g; simp [incl, back]
        have hz : z = incl (back z) := (LieHom.congr_fun hcomp z).symm
        rw [hz]; exact (back z).2
      rw [← hgen, LieSubalgebra.lieSpan_le]
      rintro _ ⟨U, rfl⟩ T
      change projContent (finsetContent T) (G U) ∈ Submodule.span ℝ (mlBigSpan T : Set BigFree)
      have hU : G U ∈ bigContent U.1 := fun t => by
        simpa [one_pow, mul_one] using bigScale_G t 1 U
      by_cases hEq : finsetContent T = U.1
      · have hTne : T.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty] at h
          rw [h, finsetContent_empty] at hEq
          exact U.2 hEq.symm
        have hUeq : U = ⟨finsetContent T, finsetContent_ne_zero hTne⟩ := Subtype.ext hEq.symm
        rw [hEq, projContent_of_mem hU, hUeq]
        exact Submodule.subset_span (mlBigSpan_G hTne)
      · rw [projContent_of_mem_ne hU hEq]
        exact Submodule.zero_mem _
    intro x T
    have hx : x ∈ P := by rw [htop]; trivial
    exact hx T
  intro x hx
  rw [← projContent_of_mem hx]
  exact hall x S

instance bigContent_finite (S : Finset PNat) : Module.Finite ℝ (bigContent (finsetContent S)) := by
  have hfin : Module.Finite ℝ (Submodule.span ℝ (mlBigSpan S : Set BigFree)) :=
    FiniteDimensional.span_of_finite ℝ (mlBigSpan S).finite_toSet
  exact Module.Finite.of_injective (Submodule.inclusion (bigContent_le_span_mlBigSpan S))
    (Submodule.inclusion_injective _)

/-! ### 3. Content Gradings on `KAlg`, `KTop`, and `Ambient`, and Exact Dimension Relations -/

lemma bigScale_content_derivList (t : PNat → ℝ) (L : List PNat) (x : BigFree) :
    bigScale t 1 (derivList L x) = (L.map t).prod • derivList L (bigScale t 1 x) := by
  induction L with
  | nil => simp [derivList]
  | cons a rest ih =>
    simp only [derivList_cons, List.map_cons, List.prod_cons]
    rw [bigScale_content_derivOp, ih, map_smul, smul_smul]

lemma bigScale_preserves_bigIdeal (t : PNat → ℝ) :
    bigIdeal ≤ ((mkQLie bigIdeal).comp (bigScale t 1)).ker := by
  rw [bigIdeal, LieSubmodule.lieSpan_le]
  rintro _ ⟨i, j, L, rfl⟩
  change mkQLie bigIdeal (bigScale t 1 (bigRel i j L)) = 0
  rw [bigRel, bigScale_content_derivList, LieHom.map_lie, bigScale_G, bigScale_G,
    smul_lie, lie_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
  have h0 : mkQLie bigIdeal (bigRel i j L) = 0 := by
    rw [mkQLie_apply, mkQ_eq_zero_iff]
    exact LieSubmodule.subset_lieSpan ⟨i, j, L, rfl⟩
  change _ • (_ • (_ • mkQLie bigIdeal (bigRel i j L))) = 0
  rw [h0, smul_zero, smul_zero, smul_zero]

def kScale (t : PNat → ℝ) : KAlg →ₗ⁅ℝ⁆ KAlg :=
  liftLieQuot bigIdeal ((mkQLie bigIdeal).comp (bigScale t 1)) (bigScale_preserves_bigIdeal t)

lemma kScale_mkQ (t : PNat → ℝ) (x : BigFree) :
    kScale t (mkQLie bigIdeal x) = mkQLie bigIdeal (bigScale t 1 x) := rfl

def kContent (μ : Content) : Submodule ℝ KAlg where
  carrier := { u | ∀ t : PNat → ℝ, kScale t u = contentWeight μ t • u }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

lemma bigIdeal_projContent_mem (μ : Content) {x : BigFree} (hx : x ∈ bigIdeal) :
    projContent μ x ∈ bigIdeal := by
  obtain ⟨s, hs⟩ := projContent_sum_decomp x
  by_cases hμ : μ ∈ s
  · have hsum : ∀ t : PNat → ℝ, ∑ ν ∈ s, contentWeight ν t • mkQLie bigIdeal (projContent ν x) = 0 := by
      intro t
      have hterm : ∀ ν ∈ s, contentWeight ν t • mkQLie bigIdeal (projContent ν x) =
          kScale t (mkQLie bigIdeal (projContent ν x)) := fun ν _ => by
        rw [kScale_mkQ, projContent_mem ν x t, map_smul]
      rw [Finset.sum_congr rfl hterm, ← map_sum, ← map_sum, ← hs]
      have hx0 : mkQLie bigIdeal x = 0 := (mkQ_eq_zero_iff bigIdeal x).mpr hx
      rw [hx0, map_zero]
    have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero hsum μ hμ
    exact (mkQ_eq_zero_iff bigIdeal _).mp h0
  · rw [projContent_eq_zero_of_notMem_decomp hs hμ]
    exact bigIdeal.zero_mem

lemma topRel_mem_biGrade (i j : PNat) (L : List PNat) :
    topRel i j L ∈ bigBiGrade
      ((L.map fun k => Finsupp.single k 1).sum + Finsupp.single i 1 + Finsupp.single j 1)
      (L.length - 1) := by
  have hsingle (k : PNat) : excessOf (neSingle k) = 0 := by
    rw [excessOf, neCard_single]
  cases L with
  | nil =>
    intro t u
    simp only [topRel, List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.zero_sub,
      pow_zero, mul_one, LieHom.map_lie, bigScale_G, hsingle,
      smul_lie, lie_smul, smul_smul, contentWeight_add]
    rw [mul_comm]
    rfl
  | cons a rest =>
    intro t u
    have hcard_sum : ∀ M : List PNat,
        contentCard (M.map fun k => Finsupp.single k 1).sum = M.length := by
      intro M
      induction M with
      | nil => simp [contentCard_zero]
      | cons b r ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [contentCard_add, contentCard_single, ihr, add_comm]
    have hex1 : excessOf ⟨((a :: rest).map fun k => Finsupp.single k 1).sum + Finsupp.single i 1,
        by intro h; have := DFunLike.congr_fun h i; simp at this⟩ = (a :: rest).length - 1 := by
      simp only [excessOf, neCard]
      change contentCard (((a :: rest).map fun k => Finsupp.single k 1).sum + Finsupp.single i 1) - 2 = _
      rw [contentCard_add, contentCard_single, hcard_sum]; simp
    have hex2 : excessOf ⟨((a :: rest).map fun k => Finsupp.single k 1).sum + Finsupp.single j 1,
        by intro h; have := DFunLike.congr_fun h j; simp at this⟩ = (a :: rest).length - 1 := by
      simp only [excessOf, neCard]
      change contentCard (((a :: rest).map fun k => Finsupp.single k 1).sum + Finsupp.single j 1) - 2 = _
      rw [contentCard_add, contentCard_single, hcard_sum]; simp
    simp only [topRel, map_add, LieHom.map_lie, bigScale_G, hex1, hex2, hsingle, pow_zero, mul_one, smul_lie, lie_smul, smul_smul, smul_add]
    simp only [neSingle, contentWeight_add]
    congr 1 <;> congr 1 <;> ring

lemma bigScale_preserves_topIdeal (t : PNat → ℝ) (u : ℝ) :
    topIdeal ≤ ((mkQLie topIdeal).comp (bigScale t u)).ker := by
  rw [topIdeal, LieSubmodule.lieSpan_le]
  rintro _ ⟨i, j, L, rfl⟩
  change mkQLie topIdeal (bigScale t u (topRel i j L)) = 0
  rw [topRel_mem_biGrade i j L t u, map_smul]
  have h0 : mkQLie topIdeal (topRel i j L) = 0 := by
    rw [mkQLie_apply, mkQ_eq_zero_iff]
    exact LieSubmodule.subset_lieSpan ⟨i, j, L, rfl⟩
  rw [h0, smul_zero]

def kTopScale (t : PNat → ℝ) (u : ℝ) : KTop →ₗ⁅ℝ⁆ KTop :=
  liftLieQuot topIdeal ((mkQLie topIdeal).comp (bigScale t u)) (bigScale_preserves_topIdeal t u)

lemma kTopScale_mkQ (t : PNat → ℝ) (u : ℝ) (x : BigFree) :
    kTopScale t u (mkQLie topIdeal x) = mkQLie topIdeal (bigScale t u x) := rfl

def kTopContent (μ : Content) : Submodule ℝ KTop where
  carrier := { v | ∀ t : PNat → ℝ, kTopScale t 1 v = contentWeight μ t • v }
  add_mem' hx hy t := by rw [map_add, hx t, hy t, smul_add]
  zero_mem' t := by simp
  smul_mem' c x hx t := by rw [map_smul, hx t, smul_comm]

/-- Submodules of `bigContent (finsetContent S)` corresponding to `bigIdeal` and `topIdeal`. -/
def bigIdealSub (S : Finset PNat) : Submodule ℝ (bigContent (finsetContent S)) :=
  bigIdeal.toSubmodule.comap (bigContent (finsetContent S)).subtype

def topIdealSub (S : Finset PNat) : Submodule ℝ (bigContent (finsetContent S)) :=
  topIdeal.toSubmodule.comap (bigContent (finsetContent S)).subtype

def mkQToKContent (μ : Content) : bigContent μ →ₗ[ℝ] kContent μ where
  toFun x := ⟨mkQLie bigIdeal x.1, fun t => by
    rw [kScale_mkQ, x.2 t, map_smul]⟩
  map_add' _ _ := by ext; exact map_add _ _ _
  map_smul' c _ := by ext; exact map_smul _ c _

lemma mkQToKContent_surjective (μ : Content) : Function.Surjective (mkQToKContent μ) := by
  rintro ⟨u, hu⟩
  induction u using Quotient.inductionOn' with
  | h x =>
    refine ⟨⟨projContent μ x, projContent_mem μ x⟩, ?_⟩
    apply Subtype.ext
    change mkQLie bigIdeal (projContent μ x) = mkQLie bigIdeal x
    obtain ⟨s, hs⟩ := projContent_sum_decomp x
    let U := insert μ s
    have hsum : ∀ t : PNat → ℝ,
        ∑ ν ∈ U, contentWeight ν t •
          ((if ν = μ then mkQLie bigIdeal x else 0) -
           (if ν ∈ s then mkQLie bigIdeal (projContent ν x) else 0)) = 0 := by
      intro t
      have hterm : ∀ ν ∈ U,
          contentWeight ν t •
            ((if ν = μ then mkQLie bigIdeal x else 0) -
             (if ν ∈ s then mkQLie bigIdeal (projContent ν x) else 0)) =
          kScale t (if ν = μ then mkQLie bigIdeal x else 0) -
          kScale t (if ν ∈ s then mkQLie bigIdeal (projContent ν x) else 0) := by
        intro ν _
        rw [smul_sub]
        congr 1
        · split_ifs with h
          · subst h; exact (hu t).symm
          · simp
        · split_ifs with h
          · rw [kScale_mkQ, projContent_mem ν x t, map_smul]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
      have hL : ∑ ν ∈ U, (if ν = μ then mkQLie bigIdeal x else 0) = mkQLie bigIdeal x := by
        simp [U, Finset.sum_ite_eq']
      have hR : ∑ ν ∈ U, (if ν ∈ s then mkQLie bigIdeal (projContent ν x) else 0) = mkQLie bigIdeal x := by
        rw [← Finset.sum_subset (Finset.subset_insert μ s) (fun ν _ hν => by simp [hν])]
        have : ∑ ν ∈ s, (if ν ∈ s then mkQLie bigIdeal (projContent ν x) else 0) =
            ∑ ν ∈ s, mkQLie bigIdeal (projContent ν x) :=
          Finset.sum_congr rfl fun ν hν => by simp [hν]
        rw [this, ← map_sum, ← hs]
      rw [hL, hR, sub_self]
    have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero hsum μ (Finset.mem_insert_self _ _)
    by_cases hμs : μ ∈ s
    · simp only [↓reduceIte, hμs] at h0
      exact (sub_eq_zero.mp h0).symm
    · simp only [↓reduceIte, hμs, sub_zero] at h0
      rw [projContent_eq_zero_of_notMem_decomp hs hμs, map_zero, h0]

lemma ker_mkQToKContent (S : Finset PNat) :
    LinearMap.ker (mkQToKContent (finsetContent S)) = bigIdealSub S := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, bigIdealSub, Submodule.mem_comap, Submodule.coe_subtype,
    LieSubmodule.mem_toSubmodule]
  change (⟨mkQLie bigIdeal x, _⟩ : kContent (finsetContent S)) = 0 ↔ x ∈ bigIdeal
  rw [Subtype.ext_iff]
  exact mkQ_eq_zero_iff bigIdeal x

def mkQToKTopContent (μ : Content) : bigContent μ →ₗ[ℝ] kTopContent μ where
  toFun x := ⟨mkQLie topIdeal x.1, fun t => by
    rw [kTopScale_mkQ, x.2 t, map_smul]⟩
  map_add' _ _ := by ext; exact map_add _ _ _
  map_smul' c _ := by ext; exact map_smul _ c _

lemma mkQToKTopContent_surjective (μ : Content) : Function.Surjective (mkQToKTopContent μ) := by
  rintro ⟨u, hu⟩
  induction u using Quotient.inductionOn' with
  | h x =>
    refine ⟨⟨projContent μ x, projContent_mem μ x⟩, ?_⟩
    apply Subtype.ext
    change mkQLie topIdeal (projContent μ x) = mkQLie topIdeal x
    obtain ⟨s, hs⟩ := projContent_sum_decomp x
    let U := insert μ s
    have hsum : ∀ t : PNat → ℝ,
        ∑ ν ∈ U, contentWeight ν t •
          ((if ν = μ then mkQLie topIdeal x else 0) -
           (if ν ∈ s then mkQLie topIdeal (projContent ν x) else 0)) = 0 := by
      intro t
      have hterm : ∀ ν ∈ U,
          contentWeight ν t •
            ((if ν = μ then mkQLie topIdeal x else 0) -
             (if ν ∈ s then mkQLie topIdeal (projContent ν x) else 0)) =
          kTopScale t 1 (if ν = μ then mkQLie topIdeal x else 0) -
          kTopScale t 1 (if ν ∈ s then mkQLie topIdeal (projContent ν x) else 0) := by
        intro ν _
        rw [smul_sub]
        congr 1
        · split_ifs with h
          · subst h; exact (hu t).symm
          · simp
        · split_ifs with h
          · rw [kTopScale_mkQ, projContent_mem ν x t, map_smul]
          · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← map_sum, ← map_sum]
      have hL : ∑ ν ∈ U, (if ν = μ then mkQLie topIdeal x else 0) = mkQLie topIdeal x := by
        simp [U, Finset.sum_ite_eq']
      have hR : ∑ ν ∈ U, (if ν ∈ s then mkQLie topIdeal (projContent ν x) else 0) = mkQLie topIdeal x := by
        rw [← Finset.sum_subset (Finset.subset_insert μ s) (fun ν _ hν => by simp [hν])]
        have : ∑ ν ∈ s, (if ν ∈ s then mkQLie topIdeal (projContent ν x) else 0) =
            ∑ ν ∈ s, mkQLie topIdeal (projContent ν x) :=
          Finset.sum_congr rfl fun ν hν => by simp [hν]
        rw [this, ← map_sum, ← hs]
      rw [hL, hR, sub_self]
    have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero hsum μ (Finset.mem_insert_self _ _)
    by_cases hμs : μ ∈ s
    · simp only [↓reduceIte, hμs] at h0
      exact (sub_eq_zero.mp h0).symm
    · simp only [↓reduceIte, hμs, sub_zero] at h0
      rw [projContent_eq_zero_of_notMem_decomp hs hμs, map_zero, h0]

lemma ker_mkQToKTopContent (S : Finset PNat) :
    LinearMap.ker (mkQToKTopContent (finsetContent S)) = topIdealSub S := by
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, topIdealSub, Submodule.mem_comap, Submodule.coe_subtype,
    LieSubmodule.mem_toSubmodule]
  change (⟨mkQLie topIdeal x, _⟩ : kTopContent (finsetContent S)) = 0 ↔ x ∈ topIdeal
  rw [Subtype.ext_iff]
  exact mkQ_eq_zero_iff topIdeal x

instance kContent_finite (S : Finset PNat) : Module.Finite ℝ (kContent (finsetContent S)) :=
  Module.Finite.of_surjective (mkQToKContent (finsetContent S)) (mkQToKContent_surjective _)

instance kTopContent_finite (S : Finset PNat) : Module.Finite ℝ (kTopContent (finsetContent S)) :=
  Module.Finite.of_surjective (mkQToKTopContent (finsetContent S)) (mkQToKTopContent_surjective _)

lemma finrank_kContent_add_bigIdealSub (S : Finset PNat) :
    Module.finrank ℝ (kContent (finsetContent S)) + Module.finrank ℝ (bigIdealSub S) =
      Module.finrank ℝ (bigContent (finsetContent S)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (mkQToKContent (finsetContent S))
  rw [LinearMap.range_eq_top.mpr (mkQToKContent_surjective _), finrank_top, ker_mkQToKContent] at h
  exact h

lemma finrank_kTopContent_add_topIdealSub (S : Finset PNat) :
    Module.finrank ℝ (kTopContent (finsetContent S)) + Module.finrank ℝ (topIdealSub S) =
      Module.finrank ℝ (bigContent (finsetContent S)) := by
  have h := LinearMap.finrank_range_add_finrank_ker (mkQToKTopContent (finsetContent S))
  rw [LinearMap.range_eq_top.mpr (mkQToKTopContent_surjective _), finrank_top, ker_mkQToKTopContent] at h
  exact h

end

end OMA.P_mo_464808

-- Module DerivativeExcess

/-! The derivation adding an index is the sum of its excess-zero and excess-one components. -/

namespace OMA.P_mo_464808

noncomputable section

open OMA.S_mo_464808

/-- Adding an index preserves excess on singleton generators and raises it on every other generator. -/
def derivExcessShift (T : NEContent) : ℕ := if neCard T = 1 then 0 else 1

lemma excessOf_neAdd (T : NEContent) (k : PNat) :
    excessOf (neAdd T k) = excessOf T + derivExcessShift T := by
  simp only [excessOf, neCard_add, derivExcessShift]
  have := neCard_pos T
  split <;> omega

def derivComponent (r : ℕ) (k : PNat) : BigFree →ₗ[ℝ] BigFree :=
  mkFreeDer fun T => if derivExcessShift T = r then G (neAdd T k) else 0

lemma derivComponent_G (r : ℕ) (k : PNat) (T : NEContent) :
    derivComponent r k (G T) = if derivExcessShift T = r then G (neAdd T k) else 0 :=
  mkFreeDer_G _ T

lemma derivComponent_lie (r : ℕ) (k : PNat) (x y : BigFree) :
    derivComponent r k ⁅x, y⁆ = ⁅x, derivComponent r k y⁆ + ⁅derivComponent r k x, y⁆ :=
  mkFreeDer_lie _ x y

theorem derivOp_eq_components (k : PNat) :
    derivOp k = derivComponent 0 k + derivComponent 1 k := by
  apply freeDer_ext (derivOp_lie k)
  · intro x y
    simp only [LinearMap.add_apply, derivComponent_lie, add_lie, lie_add]
    abel
  · intro T
    simp only [LinearMap.add_apply, derivOp_G, derivComponent_G, derivExcessShift]
    by_cases h : neCard T = 1 <;> simp [h]

private lemma bigFree_mem_of_generators (P : LieSubalgebra ℝ BigFree)
    (h : ∀ T : NEContent, G T ∈ P) (x : BigFree) : x ∈ P := by
  let lift : BigFree →ₗ⁅ℝ⁆ P := FreeLieAlgebra.lift ℝ fun T => ⟨G T, h T⟩
  have hcomp : P.incl.comp lift = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro T
    simp [lift, G]
  have hx : P.incl (lift x) = x := LieHom.congr_fun hcomp x
  rw [← hx]
  exact (lift x).2

theorem bigScale_derivComponent (r : ℕ) (k : PNat) (t : PNat → ℝ) (u : ℝ) (x : BigFree) :
    bigScale t u (derivComponent r k x) = (t k * u ^ r) • derivComponent r k (bigScale t u x) := by
  let P : LieSubalgebra ℝ BigFree :=
    { carrier := { z | bigScale t u (derivComponent r k z) =
                        (t k * u ^ r) • derivComponent r k (bigScale t u z) }
      add_mem' := fun hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        simp only [map_smul, hz]
        rw [smul_comm]
      lie_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        simp only [derivComponent_lie, map_add, LieHom.map_lie, ha, hb, lie_smul, smul_lie, smul_add] }
  apply bigFree_mem_of_generators P _ x
  intro T
  change bigScale t u (derivComponent r k (G T)) = (t k * u ^ r) • derivComponent r k (bigScale t u (G T))
  rw [bigScale_G, map_smul, derivComponent_G]
  by_cases h : derivExcessShift T = r
  · rw [if_pos h, bigScale_G, excessOf_neAdd, h, pow_add, smul_smul]
    congr 1
    simp only [neAdd, contentWeight_add, contentWeight_single, pow_one]
    ring
  · simp [h]

theorem derivComponent_mem_biGrade {μ : Content} {p : ℕ} {x : BigFree}
    (hx : x ∈ bigBiGrade μ p) (r : ℕ) (k : PNat) :
    derivComponent r k x ∈ bigBiGrade (μ + Finsupp.single k 1) (p + r) := by
  intro t u
  rw [bigScale_derivComponent, hx t u, map_smul, smul_smul, contentWeight_add, contentWeight_single,
    pow_one, pow_add]
  congr 1
  ring

theorem derivComponent_mem_excess {p : ℕ} {x : BigFree} (hx : x ∈ bigExcess p) (r : ℕ) (k : PNat) :
    derivComponent r k x ∈ bigExcess (p + r) := by
  intro u
  rw [bigScale_derivComponent, hx u, map_smul, smul_smul, one_mul, pow_add, mul_comm]

theorem hasExcessLe_derivComponent {p : ℕ} {x : BigFree} (hx : hasExcessLe p x)
    (r : ℕ) (k : PNat) : hasExcessLe (p + r) (derivComponent r k x) := by
  obtain ⟨s, hs⟩ := excessPart_sum_decomp x
  conv in derivComponent r k x => rw [hs, map_sum]
  apply hasExcessLe_sum
  intro d _
  by_cases hd : d ≤ p
  · exact hasExcessLe_mono (Nat.add_le_add_right hd r)
      (hasExcessLe_of_mem (derivComponent_mem_excess (excessPart_mem d x) r k))
  · rw [hx d (by omega), map_zero]
    exact hasExcessLe_zero_mem _

theorem hasExcessLe_derivOp {p : ℕ} {x : BigFree} (hx : hasExcessLe p x) (k : PNat) :
    hasExcessLe (p + 1) (derivOp k x) := by
  rw [derivOp_eq_components, LinearMap.add_apply]
  exact hasExcessLe_add (hasExcessLe_mono (by omega : p + 0 ≤ p + 1) (hasExcessLe_derivComponent hx 0 k))
    (hasExcessLe_derivComponent hx 1 k)

theorem hasExcessLe_derivList {p : ℕ} {x : BigFree} (hx : hasExcessLe p x) (L : List PNat) :
    hasExcessLe (p + L.length) (derivList L x) := by
  induction L with
  | nil => simpa only [derivList_nil, List.length_nil, Nat.add_zero] using hx
  | cons k L ih =>
    simpa only [derivList_cons, List.length_cons, Nat.add_assoc] using hasExcessLe_derivOp ih k

theorem excessPart_derivComponent (x : BigFree) (p r : ℕ) (k : PNat) :
    excessPart (p + r) (derivComponent r k x) = derivComponent r k (excessPart p x) := by
  obtain ⟨s, hs⟩ := excessPart_sum_decomp x
  rw [hs, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have hd := excessPart_mem d x
  have hder := derivComponent_mem_excess hd r k
  by_cases h : d = p
  · subst d
    rw [excessPart_of_mem hd, excessPart_of_mem hder]
  · rw [excessPart_of_mem_ne hd (Ne.symm h), map_zero, excessPart_of_mem_ne hder (by omega)]

theorem excessPart_derivOp_succ {x : BigFree} {p : ℕ} (hx : hasExcessLe p x) (k : PNat) :
    excessPart (p + 1) (derivOp k x) = derivComponent 1 k (excessPart p x) := by
  rw [derivOp_eq_components, LinearMap.add_apply, map_add, excessPart_derivComponent]
  have hzero := hasExcessLe_derivComponent hx 0 k (p+1) (by omega)
  rw [hzero, zero_add]

private def relContent (L : List PNat) (i : PNat) : NEContent :=
  ⟨(L.map fun k => Finsupp.single k 1).sum + Finsupp.single i 1, by
    intro h
    have := DFunLike.congr_fun h i
    simp at this⟩

private lemma relContent_nil (i : PNat) : relContent [] i = neSingle i := by
  apply Subtype.ext
  simp [relContent, neSingle]

private lemma relContent_cons (k : PNat) (L : List PNat) (i : PNat) :
    relContent (k :: L) i = neAdd (relContent L i) k := by
  apply Subtype.ext
  simp only [relContent, neAdd, List.map_cons, List.sum_cons]
  ac_rfl

private lemma relContent_card (L : List PNat) (i : PNat) :
    neCard (relContent L i) = L.length + 1 := by
  induction L with
  | nil => rw [relContent_nil, neCard_single]; rfl
  | cons k L ih => rw [relContent_cons, neCard_add, ih, List.length_cons]

private lemma topRel_cons (k i j : PNat) (L : List PNat) :
    topRel i j (k :: L) =
      ⁅G (relContent (k :: L) i), G (neSingle j)⁆ + ⁅G (neSingle i), G (relContent (k :: L) j)⁆ := rfl

lemma derivComponent_one_topRel (k a i j : PNat) (L : List PNat) :
    derivComponent 1 k (topRel i j (a :: L)) = topRel i j (k :: a :: L) := by
  have hext (z : PNat) : derivExcessShift (relContent (a :: L) z) = 1 := by
    simp [derivExcessShift, relContent_card]
  have hsingle (z : PNat) : derivExcessShift (neSingle z) = 0 := by
    simp [derivExcessShift, neCard_single]
  rw [topRel_cons a i j L, topRel_cons k i j (a :: L)]
  simp only [map_add, derivComponent_lie, derivComponent_G, hext, hsingle, if_true, Nat.zero_ne_one,
    if_false, lie_zero, zero_lie, zero_add, add_zero, relContent_cons k]

private lemma bigRel_singleton (i j k : PNat) : bigRel i j [k] = topRel i j [k] := by
  rw [bigRel, derivList_cons, derivList_nil, derivOp_lie, derivOp_G, derivOp_G, topRel_cons,
    relContent_cons, relContent_cons, relContent_nil, relContent_nil, add_comm]

theorem bigRel_excess (i j : PNat) (L : List PNat) :
    hasExcessLe (L.length - 1) (bigRel i j L) ∧
    excessPart (L.length - 1) (bigRel i j L) = topRel i j L := by
  have htop (M : List PNat) := bigBiGrade_le_bigExcess _ _ (topRel_mem_biGrade i j M)
  induction L with
  | nil =>
    change hasExcessLe 0 (topRel i j []) ∧ excessPart 0 (topRel i j []) = topRel i j []
    exact ⟨hasExcessLe_of_mem (htop []), excessPart_of_mem (htop [])⟩
  | cons k L ih =>
    cases L with
    | nil =>
      rw [bigRel_singleton]
      exact ⟨hasExcessLe_of_mem (htop [k]), excessPart_of_mem (htop [k])⟩
    | cons a L =>
      have hlen : (k :: a :: L).length - 1 = ((a :: L).length - 1) + 1 := by simp
      have hr : bigRel i j (k :: a :: L) = derivOp k (bigRel i j (a :: L)) := rfl
      rw [hlen, hr]
      refine ⟨hasExcessLe_derivOp ih.1 k, ?_⟩
      rw [excessPart_derivOp_succ ih.1, ih.2, derivComponent_one_topRel]

end
end OMA.P_mo_464808

-- Module GradedIdeal

/-! Leading excess components of the defining ideal, and comparison of quotient dimensions. -/

namespace OMA.P_mo_464808
noncomputable section
open OMA.S_mo_464808

/-- Degree-`p` symbols represented by ideal elements of excess at most `p`. -/
def initialPiece (p : ℕ) : Submodule ℝ BigFree where
  carrier := { x | ∃ y ∈ bigIdeal, hasExcessLe p y ∧ excessPart p y = x }
  add_mem' := by
    rintro x z ⟨y, hy, hpy, rfl⟩ ⟨w, hw, hpw, rfl⟩
    exact ⟨y + w, bigIdeal.add_mem hy hw, hasExcessLe_add hpy hpw, map_add _ _ _⟩
  zero_mem' := ⟨0, bigIdeal.zero_mem, hasExcessLe_zero_mem p, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨y, hy, hpy, rfl⟩
    exact ⟨c • y, bigIdeal.smul_mem c hy, hasExcessLe_smul c hpy, map_smul _ c y⟩

private lemma initialPiece_lie_homogeneous {a b : BigFree} {q : ℕ} (ha : a ∈ bigExcess q)
    (hb : ∀ d, excessPart d b ∈ initialPiece d) (p : ℕ) :
    excessPart p ⁅a,b⁆ ∈ initialPiece p := by
  rw [excessPart_lie_of_mem_left ha]
  by_cases hqp : q ≤ p
  · rw [if_pos hqp]
    obtain ⟨w, hw, hpw, heq⟩ := hb (p-q)
    have hsum : q + (p-q) = p := by omega
    refine ⟨⁅a,w⁆, bigIdeal.lie_mem hw, ?_, ?_⟩
    · simpa only [hsum] using hasExcessLe_lie_of_mem_left ha hpw
    · rw [excessPart_lie_of_mem_left ha w p, if_pos hqp, heq]
  · rw [if_neg hqp]
    exact (initialPiece p).zero_mem

/-- The ideal of elements whose every homogeneous component has a filtered lift in `bigIdeal`. -/
def initialBigIdeal : LieIdeal ℝ BigFree where
  carrier := { x | ∀ p, excessPart p x ∈ initialPiece p }
  add_mem' := fun hx hy p => by rw [map_add]; exact (initialPiece p).add_mem (hx p) (hy p)
  zero_mem' := fun p => by rw [map_zero]; exact (initialPiece p).zero_mem
  smul_mem' := fun c _ hx p => by rw [map_smul]; exact (initialPiece p).smul_mem c (hx p)
  lie_mem := by
    intro a b hb p
    obtain ⟨s, hs⟩ := excessPart_sum_decomp a
    conv in ⁅a,b⁆ => rw [hs, sum_lie]
    rw [map_sum]
    exact (initialPiece p).sum_mem fun d _ => initialPiece_lie_homogeneous (excessPart_mem d a) hb p

theorem topIdeal_le_initialBigIdeal : topIdeal ≤ initialBigIdeal := by
  rw [topIdeal, LieSubmodule.lieSpan_le]
  rintro _ ⟨i,j,L,rfl⟩ p
  have h := bigRel_excess i j L
  have htop := bigBiGrade_le_bigExcess _ _ (topRel_mem_biGrade i j L)
  by_cases heq : p = L.length-1
  · subst p
    rw [excessPart_of_mem htop]
    exact ⟨bigRel i j L, LieSubmodule.subset_lieSpan ⟨i,j,L,rfl⟩, h.1, h.2⟩
  · rw [excessPart_of_mem_ne htop heq]
    exact (initialPiece p).zero_mem

/-- The strict excess filtration on a subspace of a fixed multilinear component. -/
private def filteredSub {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S)))
    (d : ℕ) : Submodule ℝ (bigContent (finsetContent S)) where
  carrier := { x | x ∈ I ∧ ∀ p, d ≤ p → excessPart p x.val = 0 }
  zero_mem' := ⟨I.zero_mem, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨hx, hx'⟩ ⟨hy, hy'⟩ => ⟨I.add_mem hx hy, fun p hp => by
    rw [Submodule.coe_add, map_add, hx' p hp, hy' p hp, zero_add]⟩
  smul_mem' := fun c _ ⟨hx, hx'⟩ => ⟨I.smul_mem c hx, fun p hp => by
    rw [Submodule.coe_smul_of_tower, map_smul, hx' p hp, smul_zero]⟩

private def pieceMap {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S)))
    (d : ℕ) : filteredSub I (d+1) →ₗ[ℝ] BigFree :=
  (excessPart d).comp ((bigContent (finsetContent S)).subtype.comp (filteredSub I (d+1)).subtype)

private def filteredSubKerEquiv {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S)))
    (d : ℕ) : filteredSub I d ≃ₗ[ℝ] LinearMap.ker (pieceMap I d) where
  toFun x := ⟨⟨x.val, x.property.1, fun q hq => x.property.2 q (by omega)⟩, x.property.2 d le_rfl⟩
  invFun y := ⟨y.val.val, y.val.property.1, fun q hq => by
    rcases eq_or_lt_of_le hq with rfl | h
    · exact y.property
    · exact y.val.property.2 q h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem filteredSub_rank_step {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S)))
    (d : ℕ) : Module.finrank ℝ (LinearMap.range (pieceMap I d)) + Module.finrank ℝ (filteredSub I d) =
      Module.finrank ℝ (filteredSub I (d+1)) := by
  rw [(filteredSubKerEquiv I d).finrank_eq]
  exact LinearMap.finrank_range_add_finrank_ker _

private theorem filteredSub_zero {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S))) :
    filteredSub I 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply Subtype.ext
  obtain ⟨s, h⟩ := excessPart_sum_decomp x.val
  refine h.trans ?_
  exact Finset.sum_eq_zero fun d _ => hx.2 d (Nat.zero_le d)

private theorem filteredSub_full {S : Finset PNat} (I : Submodule ℝ (bigContent (finsetContent S))) :
    filteredSub I (contentCard (finsetContent S) + 1) = I := by
  ext x
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, fun p hp => ?_⟩
    calc
      excessPart p x.val = excessPart p (projContent (finsetContent S) x.val) := congrArg _ (projContent_of_mem x.property).symm
      _ = 0 := (excessPart_projContent _ _ _).trans (projBi_zero_of_gt_card _ (by omega) _)

private theorem topPiece_le_bigPiece (S : Finset PNat) (d : ℕ) :
    LinearMap.range (pieceMap (topIdealSub S) d) ≤ LinearMap.range (pieceMap (bigIdealSub S) d) := by
  rintro _ ⟨x, rfl⟩
  have hx : x.val.val ∈ topIdeal := x.property.1
  obtain ⟨y, hy, hf, he⟩ := topIdeal_le_initialBigIdeal hx d
  let μ := finsetContent S
  let z : bigContent μ := ⟨projContent μ y, projContent_mem μ y⟩
  have hz : z ∈ bigIdealSub S := bigIdeal_projContent_mem μ hy
  refine ⟨⟨z, hz, fun p hp => hasExcessLe_projContent μ hf p hp⟩, ?_⟩
  change excessPart d (projContent μ y) = excessPart d x.val.val
  calc
    excessPart d (projContent μ y) = projContent μ (excessPart d y) :=
      (excessPart_projContent _ _ _).trans (projContent_excessPart _ _ _).symm
    _ = projContent μ (excessPart d x.val.val) := congrArg _ he
    _ = excessPart d (projContent μ x.val.val) :=
      (projContent_excessPart _ _ _).trans (excessPart_projContent _ _ _).symm
    _ = excessPart d x.val.val := congrArg _ (projContent_of_mem x.val.property)

theorem finrank_topIdealSub_le_bigIdealSub (S : Finset PNat) :
    Module.finrank ℝ (topIdealSub S) ≤ Module.finrank ℝ (bigIdealSub S) := by
  have h (d : ℕ) : Module.finrank ℝ (filteredSub (topIdealSub S) d) ≤
      Module.finrank ℝ (filteredSub (bigIdealSub S) d) := by
    induction d with
    | zero => rw [filteredSub_zero, filteredSub_zero]
    | succ d ih =>
      rw [← filteredSub_rank_step, ← filteredSub_rank_step]
      exact Nat.add_le_add (Submodule.finrank_mono (topPiece_le_bigPiece S d)) ih
  have hf := h (contentCard (finsetContent S) + 1)
  rw [filteredSub_full (topIdealSub S), filteredSub_full (bigIdealSub S)] at hf
  exact hf

theorem finrank_kContent_le_kTopContent (S : Finset PNat) :
    Module.finrank ℝ (kContent (finsetContent S)) ≤ Module.finrank ℝ (kTopContent (finsetContent S)) := by
  have h := finrank_topIdealSub_le_bigIdealSub S
  have hK := finrank_kContent_add_bigIdealSub S
  have hTop := finrank_kTopContent_add_topIdealSub S
  omega

end
end OMA.P_mo_464808

-- Module EqualityCase

/-! Equality of the multilinear dimensions implies injectivity on the corresponding subalgebra component. -/
namespace OMA.P_mo_464808
noncomputable section
open OMA.S_mo_464808
open scoped Classical

private def initialIdealSub (S : Finset PNat) : Submodule ℝ (bigContent (finsetContent S)) :=
  initialBigIdeal.toSubmodule.comap (bigContent (finsetContent S)).subtype

private lemma initialPiece_le_bigPiece (S : Finset PNat) (d : ℕ) :
    LinearMap.range (pieceMap (initialIdealSub S) d) ≤ LinearMap.range (pieceMap (bigIdealSub S) d) := by
  rintro _ ⟨x, rfl⟩
  have hx : x.val.val ∈ initialBigIdeal := x.property.1
  obtain ⟨y, hy, hf, he⟩ := hx d
  let μ := finsetContent S
  let z : bigContent μ := ⟨projContent μ y, projContent_mem μ y⟩
  have hz : z ∈ bigIdealSub S := bigIdeal_projContent_mem μ hy
  refine ⟨⟨z, hz, fun p hp => hasExcessLe_projContent μ hf p hp⟩, ?_⟩
  change excessPart d (projContent μ y) = excessPart d x.val.val
  calc
    excessPart d (projContent μ y) = projContent μ (excessPart d y) :=
      (excessPart_projContent _ _ _).trans (projContent_excessPart _ _ _).symm
    _ = projContent μ (excessPart d x.val.val) := congrArg _ he
    _ = excessPart d (projContent μ x.val.val) :=
      (projContent_excessPart _ _ _).trans (excessPart_projContent _ _ _).symm
    _ = excessPart d x.val.val := congrArg _ (projContent_of_mem x.val.property)

private lemma finrank_initial_le (S : Finset PNat) :
    Module.finrank ℝ (initialIdealSub S) ≤ Module.finrank ℝ (bigIdealSub S) := by
  have h (d : ℕ) : Module.finrank ℝ (filteredSub (initialIdealSub S) d) ≤
      Module.finrank ℝ (filteredSub (bigIdealSub S) d) := by
    induction d with
    | zero => rw [filteredSub_zero, filteredSub_zero]
    | succ d ih =>
      rw [← filteredSub_rank_step, ← filteredSub_rank_step]
      exact Nat.add_le_add (Submodule.finrank_mono (initialPiece_le_bigPiece S d)) ih
  have hf := h (contentCard (finsetContent S) + 1)
  rw [filteredSub_full (initialIdealSub S), filteredSub_full (bigIdealSub S)] at hf
  exact hf

private lemma topIdealSub_eq_initialIdealSub (S : Finset PNat)
    (heq : Module.finrank ℝ (kContent (finsetContent S)) = Module.finrank ℝ (kTopContent (finsetContent S))) :
    topIdealSub S = initialIdealSub S := by
  apply Submodule.eq_of_le_of_finrank_le (S₁ := topIdealSub S) (S₂ := initialIdealSub S)
    (fun _ hx => topIdeal_le_initialBigIdeal hx)
  have h := finrank_initial_le S
  have hK := finrank_kContent_add_bigIdealSub S
  have hTop := finrank_kTopContent_add_topIdealSub S
  omega

private lemma bigScale_embSub (t : PNat → ℝ) (u : ℝ) (z : SubalgebraFree) :
    bigScale t u (embSub z) = embSub (subFreeSub (diagSubst t) z) := by
  have h : (bigScale t u).comp embSub = embSub.comp (subFreeSub (diagSubst t)) := by
    apply FreeLieAlgebra.hom_ext
    rintro (⟨i,j⟩ | i)
    · have hemb : embSub (F i j) = G (nePair i j) := by simp [embSub, F]
      change bigScale t u (embSub (F i j)) = embSub (subFreeSub (diagSubst t) (F i j))
      rw [subFreeSub_diag_F, map_smul, hemb, bigScale_G]
      rw [excessOf, neCard_pair, Nat.sub_self, pow_zero, mul_one]
      simp only [nePair, neAdd, neSingle, contentWeight_add, contentWeight_single, pow_one]
    · have hemb : embSub (ε i) = G (neSingle i) := by simp [embSub, ε]
      change bigScale t u (embSub (ε i)) = embSub (subFreeSub (diagSubst t) (ε i))
      rw [subFreeSub_diag_eps, map_smul, hemb, bigScale_G]
      have he : excessOf (neSingle i) = 0 := by rw [excessOf, neCard_single]
      rw [he, pow_zero, mul_one]
      simp only [neSingle, contentWeight_single, pow_one]
  exact LieHom.congr_fun h z

private lemma embSub_excess_zero (z : SubalgebraFree) : embSub z ∈ bigExcess 0 := by
  intro u
  rw [bigScale_embSub, ← bigScale_embSub (fun _ => 1) 1, pow_zero, one_smul]
  have h : bigScale (fun _ => 1) 1 = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro T
    change bigScale (fun _ => 1) 1 (G T) = G T
    rw [bigScale_G]
    simp [contentWeight]
  rw [h]
  rfl

private lemma projToSubalg_projContent_embSub (μ : Content) (z : SubalgebraFree)
    (hz : subIdeal.mkQ z ∈ subContent μ) :
    projToSubalg (projContent μ (embSub z)) = subIdeal.mkQ z := by
  let w := embSub z
  let y := subIdeal.mkQ z
  obtain ⟨s₀,h₀⟩ := projContent_sum_decomp w
  let s := insert μ s₀
  have hμ : μ ∈ s := Finset.mem_insert_self _ _
  have hs : w = ∑ ν ∈ s, projContent ν w := by
    by_cases hm : μ ∈ s₀
    · simpa only [s, Finset.insert_eq_of_mem hm] using h₀
    · simpa only [s, Finset.sum_insert hm, projContent_eq_zero_of_notMem_decomp h₀ hm, zero_add] using h₀
  let F := fun ν => projToSubalg (projContent ν w)
  have hsum (t : PNat → ℝ) : ∑ ν ∈ s, contentWeight ν t • F ν = contentWeight μ t • y := by
    have ht (ν : Content) : contentWeight ν t • F ν = projToSubalg (bigScale t 1 (projContent ν w)) := by
      rw [projContent_mem ν w t, map_smul]
    simp_rw [ht]
    rw [← map_sum, ← map_sum, ← hs, bigScale_embSub, ← LieHom.comp_apply, projToSubalg_comp_embSub]
    exact hz t
  let Δ := fun ν => F ν - if ν = μ then y else 0
  have hd (t : PNat → ℝ) : ∑ ν ∈ s, contentWeight ν t • Δ ν = 0 := by
    simp only [Δ, smul_sub, Finset.sum_sub_distrib, hsum, smul_ite, smul_zero]
    rw [Finset.sum_ite_eq' _ _ _, if_pos hμ, sub_self]
  have h0 := eq_zero_of_sum_contentWeight_smul_eq_zero hd μ hμ
  apply sub_eq_zero.mp
  simpa [Δ, F, y, w] using h0

theorem eq_zero_of_theta_eq_zero_of_finrank_eq (S : Finset PNat)
    (heq : Module.finrank ℝ (kContent (finsetContent S)) = Module.finrank ℝ (kTopContent (finsetContent S)))
    (y : Subalg) (hy : y ∈ subContent (finsetContent S)) (hker : theta y = 0) : y = 0 := by
  induction y using Quotient.inductionOn' with
  | h z =>
    let μ := finsetContent S
    let w := embSub z
    let wμ := projContent μ w
    have hw : w ∈ bigIdeal := by
      apply (mkQ_eq_zero_iff bigIdeal w).mp
      apply psiK_injective
      rw [psiK_mkQ, map_zero]
      exact (LieHom.congr_fun psi0_comp_embSub z).trans hker
    have hwμ := bigIdeal_projContent_mem μ hw
    have hzero : wμ ∈ bigExcess 0 := by
      have hw0 : excessPart 0 w = w := excessPart_of_mem (embSub_excess_zero z)
      have hwμ0 : excessPart 0 wμ = wμ :=
        (excessPart_projContent _ _ _).trans ((projContent_excessPart _ _ _).symm.trans (congrArg _ hw0))
      rw [← hwμ0]
      exact excessPart_mem _ _
    have hi : wμ ∈ initialBigIdeal := by
      intro p
      by_cases hp : p = 0
      · subst p
        exact ⟨wμ,hwμ,hasExcessLe_of_mem hzero,rfl⟩
      · rw [excessPart_of_mem_ne hzero hp]
        exact (initialPiece p).zero_mem
    have hcontent : wμ ∈ bigContent μ := projContent_mem μ w
    have ht : (⟨wμ,hcontent⟩ : bigContent μ) ∈ topIdealSub S := by
      rw [topIdealSub_eq_initialIdealSub S heq]
      exact hi
    have hp : projToSubalg wμ = 0 := projToSubalg_kills_topIdeal ht
    exact (projToSubalg_projContent_embSub μ z hy).symm.trans hp

/-- For the full presentation it is enough to match the two quotient dimensions on every finite set. -/
theorem main_of_multilinear_finrank_eq
    (h : ∀ S : Finset PNat, Module.finrank ℝ (kContent (finsetContent S)) =
      Module.finrank ℝ (kTopContent (finsetContent S))) :
    LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators = substitution.ker :=
  main_of_theta_injective (theta_injective_of_multilinear
    (fun S => eq_zero_of_theta_eq_zero_of_finrank_eq S (h S)))

end
end OMA.P_mo_464808

-- Module AmbientComparison

namespace OMA.P_mo_464808

noncomputable section
open OMA.S_mo_464808

/-- The inclusion of the quotient generated by the E-terms intertwines diagonal substitutions. -/
theorem ambientSub_diag_psiK (t : PNat → ℝ) (u : KAlg) :
    ambientSub (diagSubst t) (psiK u) = psiK (kScale t u) := by
  have h : (ambientSub (diagSubst t)).comp psi0 = psi0.comp (bigScale t 1) := by
    apply FreeLieAlgebra.hom_ext
    intro T
    change ambientSub (diagSubst t) (psi0 (G T)) = psi0 (bigScale t 1 (G T))
    rw [psi0_G, ambientSub_diag_gElem, bigScale_G, map_smul, psi0_G, one_pow, mul_one]
  induction u using Quotient.inductionOn' with
  | h x => exact LieHom.congr_fun h x

theorem psiK_mem_ambientContent_iff (μ : Content) (u : KAlg) :
    psiK u ∈ ambientContent μ ↔ u ∈ kContent μ := by
  constructor
  · intro hu t
    apply psiK_injective
    rw [← ambientSub_diag_psiK, hu t, map_smul]
  · intro hu t
    rw [ambientSub_diag_psiK, hu t, map_smul]

/-- The homogeneous component of the quotient maps injectively into the corresponding
component of the ambient algebra. -/
def psiKContent (μ : Content) : kContent μ →ₗ[ℝ] ambientContent μ :=
  (psiK.toLinearMap.comp (kContent μ).subtype).codRestrict (ambientContent μ)
    (fun u => (psiK_mem_ambientContent_iff μ u).2 u.property)

theorem psiKContent_injective (μ : Content) : Function.Injective (psiKContent μ) := by
  intro x y h
  exact Subtype.ext (psiK_injective (congrArg Subtype.val h))


/-- A constant substitution acts on a multidegree by its total degree. -/
lemma contentWeight_const (μ : Content) (c : ℝ) :
    contentWeight μ (fun _ => c) = c ^ contentCard μ :=
  Finset.prod_pow_eq_pow_sum μ.support (fun i => μ i) c

/-- The ambient component outside the E-generated ideal consists of linear D-terms.
Consequently every ambient weight space of total degree different from one is in the image. -/
theorem psiKContent_surjective_of_degree_ne_one (μ : Content) (hμ : contentCard μ ≠ 1) :
    Function.Surjective (psiKContent μ) := by
  rintro ⟨x, hx⟩
  let k := (phi x).kpart
  let a := (phi x).dpart
  let d : Ambient := a.sum (fun i c => c • dBar i)
  let w := (2 : ℝ) ^ contentCard μ
  have hw : w - 2 ≠ 0 := sub_ne_zero.mpr fun h => hμ <|
    pow_right_injective₀ (by norm_num : 0 < (2 : ℝ)) (by norm_num) (by simpa [w] using h)
  have hsplit : psiK k + d = x := LieHom.congr_fun psi_comp_phi x
  have hd : ambientSub (diagSubst fun _ => (2 : ℝ)) d = (2 : ℝ) • d := by
    change ambientSub _ (∑ i ∈ a.support, a i • dBar i) = (2 : ℝ) • ∑ i ∈ a.support, a i • dBar i
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ambientSub_diag_dBar]
    exact smul_comm _ _ _
  have hx₂ : psiK (kScale (fun _ => (2 : ℝ)) k) + (2 : ℝ) • d = w • x := by
    rw [← hd, ← ambientSub_diag_psiK, ← map_add, hsplit, hx, contentWeight_const]
  let v := kScale (fun _ => (2 : ℝ)) k - (2 : ℝ) • k
  have hv : psiK v = (w - 2) • x := calc
    psiK v = (psiK (kScale (fun _ => (2 : ℝ)) k) + (2 : ℝ) • d) -
        ((2 : ℝ) • psiK k + (2 : ℝ) • d) := by
      dsimp [v]
      rw [map_sub, map_smul]
      abel
    _ = (w - 2) • x := by rw [hx₂, ← smul_add, hsplit, sub_smul]
  have hpre : psiK ((w - 2)⁻¹ • v) = x := by rw [map_smul, hv, inv_smul_smul₀ hw]
  exact ⟨⟨_, (psiK_mem_ambientContent_iff μ _).mp (hpre ▸ hx)⟩, Subtype.ext hpre⟩

/-- Outside degree one, the homogeneous components are linearly isomorphic. -/
def kContentEquivAmbient (μ : Content) (hμ : contentCard μ ≠ 1) :
    kContent μ ≃ₗ[ℝ] ambientContent μ :=
  LinearEquiv.ofBijective (psiKContent μ)
    ⟨psiKContent_injective μ, psiKContent_surjective_of_degree_ne_one μ hμ⟩

theorem ambientContent_finite_of_card_ne_one (S : Finset PNat) (hS : S.card ≠ 1) :
    Module.Finite ℝ (ambientContent (finsetContent S)) :=
  Module.Finite.of_surjective (psiKContent (finsetContent S))
    (psiKContent_surjective_of_degree_ne_one _ (by rwa [contentCard_finsetContent]))

theorem finrank_ambientContent_eq_kContent (S : Finset PNat) (hS : S.card ≠ 1) :
    Module.finrank ℝ (ambientContent (finsetContent S)) =
      Module.finrank ℝ (kContent (finsetContent S)) :=
  (kContentEquivAmbient _ (by rwa [contentCard_finsetContent])).finrank_eq.symm


/-- The coefficient of Dⱼ in the semidirect decomposition of the ambient algebra. -/
def dCoord (j : PNat) : Ambient →ₗ[ℝ] ℝ where
  toFun x := (phi x).dpart j
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

lemma dCoord_psiK (j : PNat) (k : KAlg) : dCoord j (psiK k) = 0 := by
  have h : psi ⟨k, 0⟩ = psiK k := by
    change psiK k + (0 : PNat →₀ ℝ).sum (fun i c => c • dBar i) = psiK k
    simp
  change (phi (psiK k)).dpart j = 0
  rw [← h]
  exact congrArg (fun z : KSemi => z.dpart j) (LieHom.congr_fun phi_comp_psi ⟨k, 0⟩)

lemma dCoord_dBar (j i : PNat) : dCoord j (dBar i) = if i = j then 1 else 0 := by
  change (phi (dBar i)).dpart j = _
  rw [phi_dBar, Finsupp.single_apply]

lemma dCoord_diag (j : PNat) (t : PNat → ℝ) (x : Ambient) :
    dCoord j (ambientSub (diagSubst t) x) = t j * dCoord j x := by
  let k := (phi x).kpart
  let a := (phi x).dpart
  have hsplit : psiK k + (∑ i ∈ a.support, a i • dBar i) = x := LieHom.congr_fun psi_comp_phi x
  rw [← hsplit, map_add, ambientSub_diag_psiK, map_add, dCoord_psiK, zero_add, map_add,
    dCoord_psiK, zero_add, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ambientSub_diag_dBar, map_smul, map_smul, map_smul, dCoord_dBar]
  split_ifs with h
  · subst i; simp [smul_eq_mul, mul_comm]
  · simp

lemma dCoord_eq_zero_of_mem_singleton {i j : PNat} (hij : i ≠ j) {x : Ambient}
    (hx : x ∈ ambientContent (Finsupp.single i 1)) : dCoord j x = 0 := by
  let t : PNat → ℝ := fun k => if k = j then 1 else 0
  have h := congrArg (dCoord j) (hx t)
  rw [dCoord_diag, map_smul, contentWeight_single] at h
  simpa [t, hij] using h

lemma dBar_mem_singleton (i : PNat) : dBar i ∈ ambientContent (Finsupp.single i 1) := by
  intro t
  rw [ambientSub_diag_dBar, contentWeight_single, pow_one]

/-- The linear map adjoining the one D-generator of singleton content. -/
def psiKContentWithD (i : PNat) :
    (kContent (Finsupp.single i 1) × ℝ) →ₗ[ℝ] ambientContent (Finsupp.single i 1) where
  toFun p := psiKContent _ p.1 + p.2 • ⟨dBar i, dBar_mem_singleton i⟩
  map_add' x y := by
    apply Subtype.ext
    change psiK (x.1.val + y.1.val) + (x.2 + y.2) • dBar i =
      (psiK x.1.val + x.2 • dBar i) + (psiK y.1.val + y.2 • dBar i)
    rw [map_add, add_smul]
    abel
  map_smul' c x := by simp [smul_add, smul_smul]

lemma psiKContentWithD_injective (i : PNat) : Function.Injective (psiKContentWithD i) := by
  intro p q h
  have he : psiK p.1.val + p.2 • dBar i = psiK q.1.val + q.2 • dBar i := congrArg Subtype.val h
  have hc := congrArg (dCoord i) he
  simp [map_add, map_smul, dCoord_psiK, dCoord_dBar] at hc
  apply Prod.ext _ hc
  exact Subtype.ext (psiK_injective (add_right_cancel (hc ▸ he)))

lemma psiKContentWithD_surjective (i : PNat) : Function.Surjective (psiKContentWithD i) := by
  rintro ⟨x, hx⟩
  let c := dCoord i x
  let k := (phi x).kpart
  have ha : (phi x).dpart = Finsupp.single i c := by
    ext j
    by_cases hij : i = j
    · subst j; simp [c, dCoord]
    · rw [Finsupp.single_apply, if_neg hij]
      exact dCoord_eq_zero_of_mem_singleton hij hx
  have hsplit : psiK k + c • dBar i = x := by
    have h := LieHom.congr_fun psi_comp_phi x
    change psiK k + (phi x).dpart.sum (fun j b => b • dBar j) = x at h
    rwa [ha, Finsupp.sum_single_index (h := fun j b => b • dBar j) (zero_smul ℝ _)] at h
  have hk : psiK k ∈ ambientContent (Finsupp.single i 1) := by
    rw [eq_sub_of_add_eq hsplit]
    exact (ambientContent _).sub_mem hx ((ambientContent _).smul_mem _ (dBar_mem_singleton i))
  exact ⟨(⟨k, (psiK_mem_ambientContent_iff _ _).mp hk⟩, c), Subtype.ext hsplit⟩

def kContentProdRealEquivAmbient (i : PNat) :
    (kContent (Finsupp.single i 1) × ℝ) ≃ₗ[ℝ] ambientContent (Finsupp.single i 1) :=
  LinearEquiv.ofBijective (psiKContentWithD i)
    ⟨psiKContentWithD_injective i, psiKContentWithD_surjective i⟩


lemma finsetContent_singleton (i : PNat) :
    finsetContent {i} = Finsupp.single i 1 := by simp [finsetContent]

lemma kContent_singleton_finite (i : PNat) : Module.Finite ℝ (kContent (Finsupp.single i 1)) := by
  rw [← finsetContent_singleton]
  infer_instance

theorem finrank_ambientContent_singleton (i : PNat) :
    Module.finrank ℝ (ambientContent (Finsupp.single i 1)) =
      Module.finrank ℝ (kContent (Finsupp.single i 1)) + 1 := by
  let _ := kContent_singleton_finite i
  rw [← (kContentProdRealEquivAmbient i).finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem ambientContent_finite (S : Finset PNat) :
    Module.Finite ℝ (ambientContent (finsetContent S)) := by
  by_cases hS : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
    rw [finsetContent_singleton]
    let _ := kContent_singleton_finite i
    exact Module.Finite.of_surjective _ (psiKContentWithD_surjective i)
  · exact ambientContent_finite_of_card_ne_one S hS

/-- The ambient multilinear component has precisely one additional dimension in degree one. -/
theorem finrank_ambientContent (S : Finset PNat) :
    Module.finrank ℝ (ambientContent (finsetContent S)) =
      Module.finrank ℝ (kContent (finsetContent S)) + (if S.card = 1 then 1 else 0) := by
  by_cases hS : S.card = 1
  · rw [if_pos hS]
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
    rw [finsetContent_singleton, finrank_ambientContent_singleton]
  · rw [if_neg hS, add_zero, finrank_ambientContent_eq_kContent S hS]

end
end OMA.P_mo_464808

-- Module EnvelopingLower

namespace OMA.P_mo_464808

noncomputable section
open OMA.S_mo_464808
local instance packedEnvelopingLowerLieRing {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing
local instance packedEnvelopingLowerLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

lemma ugDiagSub_letter (t : PNat → ℝ) (a : Letter) :
    ugDiagSub t (letterToUg a) = t a.1 • letterToUg a := by
  rcases a with ⟨i, b⟩
  cases b
  · change ugDiagSub t (UniversalEnvelopingAlgebra.ι ℝ (dBar i)) = _
    rw [ugDiagSub, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
      ambientSub_diag_dBar, map_smul]
    rfl
  · change ugDiagSub t (UniversalEnvelopingAlgebra.ι ℝ (eBar i)) = _
    rw [ugDiagSub, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
      ambientSub_diag_eBar, map_smul]
    rfl

def letterWordContent (w : List Letter) : Content :=
  (w.map fun a => Finsupp.single a.1 1).sum

lemma ugDiagSub_word (t : PNat → ℝ) (w : List Letter) :
    ugDiagSub t (wordToUg w) = contentWeight (letterWordContent w) t • wordToUg w := by
  induction w with
  | nil => simp [wordToUg, letterWordContent, contentWeight]
  | cons a w ih =>
    change ugDiagSub t (letterToUg a * wordToUg w) =
      contentWeight (Finsupp.single a.1 1 + letterWordContent w) t • (letterToUg a * wordToUg w)
    rw [map_mul, ugDiagSub_letter, ih, contentWeight_add, contentWeight_single]
    simp [smul_smul, mul_comm]

lemma letterWordContent_of_nodup (w : List Letter) (hw : (w.map Prod.fst).Nodup) :
    letterWordContent w = finsetContent (w.map Prod.fst).toFinset := by
  induction w with
  | nil => simp [letterWordContent, finsetContent_empty]
  | cons a w ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hw
    simp only [List.map_cons, List.toFinset_cons]
    change Finsupp.single a.1 1 + letterWordContent w = finsetContent (insert a.1 (w.map Prod.fst).toFinset)
    rw [ih htail, finsetContent_insert (by simpa using ha)]

lemma wordToUg_mem {S : Finset PNat} {w : List Letter} (hw : isMultilinear S w) :
    wordToUg w ∈ ugContent (finsetContent S) := by
  intro t
  have hS : (w.map Prod.fst).toFinset = S := by ext i; simpa using hw.2 i
  rw [ugDiagSub_word, letterWordContent_of_nodup w hw.1, hS]

def mlNormalVector (S : Finset PNat) (w : ↥(normalWords S)) : ugContent (finsetContent S) :=
  ⟨wordToUg w.1, wordToUg_mem (mem_mlWords.mp (Finset.mem_filter.mp w.2).1)⟩

theorem linearIndependent_mlNormalVector (S : Finset PNat) :
    LinearIndependent ℝ (mlNormalVector S) := by
  apply LinearIndependent.of_comp (ugContent (finsetContent S)).subtype
  let f : ↥(normalWords S) → {w : List Letter // isNormal w = true} :=
    fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
  exact linearIndependent_normal_words.comp f (fun _ _ h => Subtype.ext (congrArg (fun z : {w : List Letter // isNormal w = true} => z.1) h))

theorem lSeq_le_finrank_ugContent (S : Finset PNat)
    [Module.Finite ℝ (ugContent (finsetContent S))] :
    LSeq S.card ≤ Module.finrank ℝ (ugContent (finsetContent S)) := by
  simpa only [Fintype.card_coe, card_normalWords_eq _ S rfl] using
    (linearIndependent_mlNormalVector S).fintype_card_le_finrank

end
end OMA.P_mo_464808

-- Module DimensionSqueeze

/-! The two spanning bounds force equality in every multilinear degree. -/
namespace OMA.P_mo_464808
noncomputable section
open OMA.S_mo_464808
open scoped Classical

private theorem kTop_le_card_mlBigSpan (S : Finset PNat) :
    Module.finrank ℝ (kTopContent (finsetContent S)) ≤ (mlBigSpan S).card := by
  have : Module.Finite ℝ (Submodule.span ℝ (mlBigSpan S : Set BigFree)) :=
    FiniteDimensional.span_of_finite ℝ (mlBigSpan S).finite_toSet
  have hQ := finrank_kTopContent_add_topIdealSub S
  have hspan := Submodule.finrank_mono (bigContent_le_span_mlBigSpan S)
  have hcard : Module.finrank ℝ (Submodule.span ℝ (mlBigSpan S : Set BigFree)) ≤ (mlBigSpan S).card := by
    simpa using finrank_span_le_card (R := ℝ) (mlBigSpan S : Set BigFree)
  omega

private theorem kTop_with_singleton_le_dExact
    (hTop : ∀ S : Finset PNat, 2 ≤ S.card →
      Module.finrank ℝ (kTopContent (finsetContent S)) ≤ (S.card - 1).factorial)
    (S : Finset PNat) : Module.finrank ℝ (kTopContent (finsetContent S)) +
      (if S.card = 1 then 1 else 0) ≤ dExact S.card := by
  by_cases h0 : S.card = 0
  · obtain rfl := Finset.card_eq_zero.mp h0
    simpa [mlBigSpan, mlBigSpanAux, dExact] using kTop_le_card_mlBigSpan (∅ : Finset PNat)
  by_cases h1 : S.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    have h := kTop_le_card_mlBigSpan {i}
    have hb (s : Finset (Finset PNat)) : (s.biUnion fun _ => (∅ : Finset BigFree)) = ∅ := by
      ext x
      simp
    simp [mlBigSpan, mlBigSpanAux, hb] at h
    simpa [dExact] using Nat.add_le_add_right h 1
  · simpa [dExact,h0,h1] using hTop S (by omega)

/-- The lower bound by normal words and the two upper bounds imply exact block dimensions.
The indiscrete partition recovers the single-block factor when `S` is nonempty. -/
theorem multilinear_finrank_eq_of_bounds
    (hPBW : ∀ S : Finset PNat, Module.Finite ℝ (ugContent (finsetContent S)) ∧
      Module.finrank ℝ (ugContent (finsetContent S)) ≤
        ∑ P : Finpartition S, ∏ B ∈ P.parts, Module.finrank ℝ (ambientContent (finsetContent B)))
    (hTop : ∀ S : Finset PNat, 2 ≤ S.card →
      Module.finrank ℝ (kTopContent (finsetContent S)) ≤ (S.card - 1).factorial)
    (S : Finset PNat) :
    Module.finrank ℝ (kContent (finsetContent S)) = Module.finrank ℝ (kTopContent (finsetContent S)) := by
  have hkt := finrank_kContent_le_kTopContent S
  by_cases hempty : S = ∅
  · subst S
    have hz := kTop_with_singleton_le_dExact hTop ∅
    change Module.finrank ℝ (kTopContent (finsetContent ∅)) ≤ 0 at hz
    omega
  let a (B : Finset PNat) := Module.finrank ℝ (ambientContent (finsetContent B))
  have hA (B : Finset PNat) : a B ≤ dExact B.card := by
    dsimp only [a]
    rw [finrank_ambientContent]
    exact (Nat.add_le_add_right (finrank_kContent_le_kTopContent B) _).trans
      (kTop_with_singleton_le_dExact hTop B)
  have hprod (P : Finpartition S) : (∏ B ∈ P.parts, a B) ≤ ∏ B ∈ P.parts, dExact B.card :=
    Finset.prod_le_prod' fun B _ => hA B
  have := (hPBW S).1
  have hsum : (∑ P : Finpartition S, ∏ B ∈ P.parts, a B) =
      ∑ P : Finpartition S, ∏ B ∈ P.parts, dExact B.card := by
    apply le_antisymm (Finset.sum_le_sum fun P _ => hprod P)
    rw [finpartition_sum_dExact S.card S rfl]
    exact (lSeq_le_finrank_ugContent S).trans (hPBW S).2
  have hevery := (Finset.sum_eq_sum_iff_of_le (fun P _ => hprod P)).mp hsum
  let P : Finpartition S := Finpartition.indiscrete hempty
  have hone : P.parts = {S} := rfl
  have hblock := hevery P (Finset.mem_univ _)
  rw [hone, Finset.prod_singleton, Finset.prod_singleton] at hblock
  change Module.finrank ℝ (ambientContent (finsetContent S)) = dExact S.card at hblock
  rw [finrank_ambientContent] at hblock
  have hTopS := kTop_with_singleton_le_dExact hTop S
  omega

/-- The official presentation follows from the enveloping-algebra spanning bound and the
right-normed spanning bound in cardinality at least two. -/
theorem main_of_multilinear_bounds
    (hPBW : ∀ S : Finset PNat, Module.Finite ℝ (ugContent (finsetContent S)) ∧
      Module.finrank ℝ (ugContent (finsetContent S)) ≤
        ∑ P : Finpartition S, ∏ B ∈ P.parts, Module.finrank ℝ (ambientContent (finsetContent B)))
    (hTop : ∀ S : Finset PNat, 2 ≤ S.card →
      Module.finrank ℝ (kTopContent (finsetContent S)) ≤ (S.card - 1).factorial) :
    LieSubmodule.lieSpan ℝ SubalgebraFree subalgebraRelators = substitution.ker :=
  main_of_multilinear_finrank_eq (multilinear_finrank_eq_of_bounds hPBW hTop)

end
end OMA.P_mo_464808

-- Module KTopExchange

namespace OMA.P_mo_464808

noncomputable section

/-- Image of a generator in the quotient by the leading relations. -/
def gTop (T : NEContent) : KTop := mkQLie topIdeal (G T)

def eTop (i : PNat) : KTop := gTop (neSingle i)

private lemma mkQ_topRel_zero (i j : PNat) (L : List PNat) :
    mkQLie topIdeal (topRel i j L) = 0 := by
  rw [mkQLie_apply, mkQ_eq_zero_iff]
  exact LieSubmodule.subset_lieSpan ⟨i, j, L, rfl⟩

lemma eTop_comm (i j : PNat) : ⁅eTop i, eTop j⁆ = 0 := by
  exact (mkQ_topRel_zero i j []).trans rfl

def wordContent (L : List PNat) : Content :=
  (L.map fun k => Finsupp.single k 1).sum

private def markedContent (i : PNat) (L : List PNat) : NEContent :=
  ⟨wordContent L + Finsupp.single i 1, by
    intro h
    have := DFunLike.congr_fun h i
    simp at this⟩

/-- The empty list has no generator in the free Lie algebra. -/
def topListElem : List PNat → KTop
  | [] => 0
  | i :: L => gTop (markedContent i L)

lemma topListElem_perm {L M : List PNat} (h : L.Perm M) :
    topListElem L = topListElem M := by
  cases L with
  | nil => have hM := h.length_eq; cases M <;> simp_all
  | cons i I =>
    cases M with
    | nil => simpa using h.length_eq
    | cons j J =>
      apply congrArg gTop
      apply Subtype.ext
      have he := (h.map (fun k : PNat => (Finsupp.single k 1 : Content))).sum_eq
      simpa [markedContent, wordContent, add_comm] using he

/-- Exchange the index of an outer adjoint with any marked index of the generator. -/
lemma topListElem_exchange (i j a : PNat) (rest : List PNat) :
    ⁅eTop i, topListElem (j :: a :: rest)⁆ =
    ⁅eTop j, topListElem (i :: a :: rest)⁆ := by
  have h := mkQ_topRel_zero i j (a :: rest)
  rw [show topRel i j (a :: rest) =
    ⁅G (markedContent i (a :: rest)), G (neSingle j)⁆ +
    ⁅G (neSingle i), G (markedContent j (a :: rest))⁆ from rfl,
    map_add, LieHom.map_lie, LieHom.map_lie] at h
  change ⁅eTop i, topListElem (j :: a :: rest)⁆ =
    ⁅eTop j, topListElem (i :: a :: rest)⁆
  change ⁅topListElem (i :: a :: rest), eTop j⁆ +
    ⁅eTop i, topListElem (j :: a :: rest)⁆ = 0 at h
  rw [← lie_skew (topListElem (i :: a :: rest)) (eTop j)] at h
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h)

/-- Interpret the first r entries as successive adjoints and the rest as one generator. -/
def topAdCut : ℕ → List PNat → KTop
  | 0, L => topListElem L
  | _ + 1, [] => 0
  | r + 1, i :: L => ⁅eTop i, topAdCut r L⁆

/-- Ma, Lemma 6.1(1), in list form. Once the inner generator has at least two
indices, all permutations of the complete list preserve the bracket expression. -/
theorem topAdCut_perm {L M : List PNat} (h : L.Perm M) (r : ℕ)
    (hr : r + 2 ≤ L.length) : topAdCut r L = topAdCut r M := by
  induction h generalizing r with
  | nil => rfl
  | cons a h ih =>
    cases r with
    | zero => exact topListElem_perm (h.cons a)
    | succ r =>
      change ⁅eTop a, topAdCut r _⁆ = ⁅eTop a, topAdCut r _⁆
      rw [ih r (by simpa using hr)]
  | swap a b tail =>
    cases r with
    | zero => exact topListElem_perm (.swap a b tail)
    | succ r =>
      cases r with
      | zero =>
        cases tail with
        | nil => simp at hr
        | cons c rest => exact topListElem_exchange b a c rest
      | succ r =>
        change ⁅eTop b, ⁅eTop a, topAdCut r tail⁆⁆ =
          ⁅eTop a, ⁅eTop b, topAdCut r tail⁆⁆
        rw [leibniz_lie, eTop_comm, zero_lie, zero_add]
  | trans h₁ _ ih₁ ih₂ =>
    exact (ih₁ r hr).trans (ih₂ r (h₁.length_eq ▸ hr))

/-- The multilinear generator indexed by a finite set and the inner block size. -/
def yTop (S : Finset PNat) (s : ℕ) : KTop :=
  topAdCut (S.card - s) S.toList

theorem yTop_eq_of_perm (S : Finset PNat) {L : List PNat} (h : S.toList.Perm L)
    {s : ℕ} (hs : 2 ≤ s) (hsS : s ≤ S.card) :
    yTop S s = topAdCut (S.card - s) L := by
  apply topAdCut_perm h
  rw [Finset.length_toList]
  omega

theorem lie_eTop_yTop {S : Finset PNat} {k : PNat} (hk : k ∉ S)
    {s : ℕ} (hs : 2 ≤ s) (hsS : s ≤ S.card) :
    ⁅eTop k, yTop S s⁆ = yTop (insert k S) s := by
  have hcard := Finset.card_insert_of_notMem hk
  rw [yTop_eq_of_perm (insert k S) (Finset.toList_insert hk) hs (by omega)]
  rw [show (insert k S).card - s = S.card - s + 1 by omega]
  rfl

end
end OMA.P_mo_464808

-- Module KTopBrackets

namespace OMA.P_mo_464808

noncomputable section

abbrev TopBlock := Finset PNat × ℕ

def blockGen (b : TopBlock) : KTop := yTop b.1 b.2

def blockAdjoints : List TopBlock → KTop → KTop
  | [], x => x
  | a :: rest, x => ⁅blockGen a, blockAdjoints rest x⁆

def blockBracket : List TopBlock → KTop
  | [] => 0
  | [a] => blockGen a
  | a :: b :: rest => ⁅blockGen a, blockBracket (b :: rest)⁆

lemma blockAdjoints_append (L M : List TopBlock) (v : KTop) :
    blockAdjoints (L ++ M) v = blockAdjoints L (blockAdjoints M v) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.cons_append, blockAdjoints, ih]

/-- Straighten a bracket by Jacobi while keeping the final factor v fixed. -/
theorem bracket_mem_of_permuted_adjoints (L : List TopBlock) (v : KTop) (U : Submodule ℝ KTop)
    (hU : ∀ M, M.Perm L → blockAdjoints M v ∈ U) : ⁅blockBracket L, v⁆ ∈ U := by
  induction L generalizing v U with
  | nil => simp [blockBracket]
  | cons a L ih =>
    cases L with
    | nil => exact hU [a] (.refl _)
    | cons b rest =>
      change ⁅⁅blockGen a, blockBracket (b :: rest)⁆, v⁆ ∈ U
      rw [lie_lie]
      apply U.sub_mem
      · let A : KTop →ₗ[ℝ] KTop := (LieAlgebra.ad ℝ KTop) (blockGen a)
        change ⁅blockBracket (b :: rest), v⁆ ∈ U.comap A
        exact ih v (U.comap A) (fun M hM => hU (a :: M) (hM.cons a))
      · apply ih ⁅blockGen a, v⁆ U
        intro M hM
        have h := hU (M ++ [a]) ((List.perm_append_singleton a M).trans (hM.cons a))
        simpa only [blockAdjoints_append, blockAdjoints] using h

end
end OMA.P_mo_464808

-- Module KTopPacking

namespace OMA.P_mo_464808

noncomputable section

/-- A list of disjoint labelled blocks with prescribed union. -/
inductive Packed : Finset PNat → List TopBlock → Prop
  | nil : Packed ∅ []
  | cons {B S : Finset PNat} {s : ℕ} {L : List TopBlock}
      (hs : 2 ≤ s) (hB : s ≤ B.card) (hd : Disjoint B S) (ht : Packed S L) :
      Packed (B ∪ S) ((B,s) :: L)

lemma Packed.permute {S : Finset PNat} {L M : List TopBlock} (h : L.Perm M) :
    Packed S L → Packed S M := by
  induction h generalizing S with
  | nil => exact id
  | cons a h ih =>
    intro hP
    cases hP with
    | cons hs hB hd ht => exact .cons hs hB hd (ih ht)
  | swap a b t =>
    intro hP
    cases hP with
    | cons hs hB hd ht =>
     cases ht with
     | cons hs' hB' hd' ht' =>
      rw [Finset.disjoint_union_right] at hd
      rw [Finset.union_left_comm]
      exact .cons hs' hB' (Finset.disjoint_union_right.mpr ⟨hd.1.symm, hd'⟩)
        (.cons hs hB hd.2 ht')
  | trans _ _ ih ih' => exact ih' ∘ ih

lemma Packed.append {S T : Finset PNat} {L M : List TopBlock}
    (hL : Packed S L) (hM : Packed T M) (hd : Disjoint S T) :
    Packed (S ∪ T) (L ++ M) := by
  induction hL with
  | nil => simpa using hM
  | cons hs hB hBST hTail ih =>
    rw [Finset.disjoint_union_left] at hd
    rw [Finset.union_assoc]
    exact .cons hs hB (Finset.disjoint_union_right.mpr ⟨hBST,hd.1⟩) (ih hd.2)

lemma Packed.card_ge_two {S : Finset PNat} {a : TopBlock} {L : List TopBlock}
    (h : Packed S (a :: L)) : 2 ≤ S.card := by
  cases h with
  | cons hs hB _ _ => exact hs.trans (hB.trans (Finset.card_le_card Finset.subset_union_left))

/-- Span of all right-nested brackets on disjoint blocks covering S. -/
def packedSpan (S : Finset PNat) : Submodule ℝ KTop :=
  Submodule.span ℝ {x | ∃ L, Packed S L ∧ x = blockBracket L}

lemma packedSpan_gen {S : Finset PNat} {L : List TopBlock} (h : Packed S L) :
    blockBracket L ∈ packedSpan S := Submodule.subset_span ⟨L,h,rfl⟩

lemma blockAdjoints_eq_append (L : List TopBlock) {a : TopBlock} {M : List TopBlock} :
    blockAdjoints L (blockBracket (a::M)) = blockBracket (L ++ a :: M) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.cons_append]
    change ⁅blockGen b, blockAdjoints L (blockBracket (a::M))⁆ = _
    rw [ih]
    cases L <;> rfl

lemma blockBracket_lie_mem {S T : Finset PNat} {L M : List TopBlock}
    (hL : Packed S L) (hM : Packed T M) (hd : Disjoint S T) :
    ⁅blockBracket L, blockBracket M⁆ ∈ packedSpan (S ∪ T) := by
  cases M with
  | nil => simp [blockBracket]
  | cons a M =>
    apply bracket_mem_of_permuted_adjoints
    intro w hw
    rw [blockAdjoints_eq_append]
    exact packedSpan_gen ((Packed.permute hw.symm hL).append hM hd)

end
end OMA.P_mo_464808

-- Module KTopCount

/-! Ordered partitions into labelled blocks of size at least two. The anchor
belongs to the final block. A block B has labels 2,...,|B|. -/
namespace OMA.P_mo_464808
open Finset
noncomputable section

def rnTuples (S : Finset PNat) (a : PNat) : Finset (List TopBlock) :=
  if a ∈ S then
    ((Icc 2 S.card).image (fun m => [(S,m)])) ∪
      ((Icc 2 (S.card-2)).biUnion fun k =>
        ((S.erase a).powersetCard k).biUnion fun B =>
          if h : (S \ B).card < S.card then
            (Icc 2 k).biUnion fun m =>
              (rnTuples (S \ B) a).image (List.cons (B,m))
          else ∅)
  else ∅
termination_by S.card

theorem rnTuples_singleton {S : Finset PNat} {a : PNat} {m : ℕ}
    (ha : a ∈ S) (hm : 2 ≤ m) (hs : m ≤ S.card) : [(S,m)] ∈ rnTuples S a := by
  rw [rnTuples,if_pos ha]
  exact mem_union_left _ (mem_image.mpr ⟨m,mem_Icc.mpr ⟨hm,hs⟩,rfl⟩)

theorem rnTuples_cons {S B : Finset PNat} {a : PNat} {m : ℕ} {L : List TopBlock}
    (ha : a ∈ S) (hB : B ⊆ S) (hab : a ∉ B) (hm : 2 ≤ m) (hmB : m ≤ B.card)
    (hr : 2 ≤ (S \ B).card) (ht : L ∈ rnTuples (S \ B) a) :
    (B,m)::L ∈ rnTuples S a := by
  have hc := card_sdiff_add_card_eq_card hB
  have dec : (S \ B).card < S.card := by omega
  have sub : B ⊆ S.erase a := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => hab (h ▸ hx),hB hx⟩
  rw [rnTuples,if_pos ha]
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨B.card,mem_Icc.mpr ⟨by omega,by omega⟩,mem_biUnion.mpr ?_⟩
  refine ⟨B,mem_powersetCard.mpr ⟨sub,rfl⟩,?_⟩
  simp only [dif_pos dec]
  exact mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨hm,hmB⟩,mem_image.mpr ⟨L,ht,rfl⟩⟩

theorem card_rnTuples_le (S : Finset PNat) (a : PNat) (hs : 2 ≤ S.card) :
    (rnTuples S a).card ≤ (S.card-1).factorial := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ha : a ∈ S
    swap
    · rw [rnTuples,if_neg ha]; simp
    let C (k : ℕ) (B : Finset PNat) : Finset (List TopBlock) :=
      if h : (S \ B).card < S.card then
        (Icc 2 k).biUnion fun m => (rnTuples (S \ B) a).image (List.cons (B,m))
      else ∅
    have row (k : ℕ) (hk : k∈Icc 2 (S.card-2)) (B : Finset PNat)
        (hb : B∈(S.erase a).powersetCard k) :
        (C k B).card ≤ (k-1)*(S.card-k-1).factorial := by
      obtain ⟨hsub,he⟩ := mem_powersetCard.mp hb
      have sub := hsub.trans (erase_subset a S)
      have rc := card_sdiff_add_card_eq_card sub
      obtain ⟨kl,ku⟩ := mem_Icc.mp hk
      have dec : (S \ B).card<S.card := by omega
      have strict : S \ B ⊂ S := (ssubset_iff_subset_ne).mpr
        ⟨sdiff_subset,fun h => by rw [h] at dec; omega⟩
      have lower : 2≤(S \ B).card := by omega
      have hi := ih (S \ B) strict lower
      have eqr : (S \ B).card = S.card-k := by omega
      dsimp only [C]
      rw [dif_pos dec]
      calc
        _ ≤ ∑ m∈Icc 2 k, ((rnTuples (S \ B) a).image (List.cons (B,m))).card := card_biUnion_le
        _ ≤ ∑ _m∈Icc 2 k, (S.card-k-1).factorial := sum_le_sum (fun _ _ =>
          card_image_le.trans (eqr ▸ hi))
        _ = _ := by rw [sum_const,Nat.card_Icc,nsmul_eq_mul]; congr 1
    have sizes (k : ℕ) (hk : k∈Icc 2 (S.card-2)) :
        (((S.erase a).powersetCard k).biUnion (C k)).card ≤
          (S.card-1).choose k * (k-1) * (S.card-k-1).factorial := by
      calc
        _ ≤ ∑ B∈(S.erase a).powersetCard k,(C k B).card := card_biUnion_le
        _ ≤ ∑ _B∈(S.erase a).powersetCard k,(k-1)*(S.card-k-1).factorial :=
          sum_le_sum (row k hk)
        _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_erase_of_mem ha,mul_assoc]; rfl
    rw [rnTuples,if_pos ha]
    change (_ ∪ ((Icc 2 (S.card-2)).biUnion (fun k => ((S.erase a).powersetCard k).biUnion (C k)))).card ≤ _
    refine (Finset.card_union_le _ _).trans ?_
    rw [← rightNormed_recurrence hs]
    apply Nat.add_le_add
    · apply card_image_le.trans
      rw [Nat.card_Icc]
      omega
    · exact card_biUnion_le.trans (sum_le_sum sizes)

end
end OMA.P_mo_464808

-- Module KTopAnchor

namespace OMA.P_mo_464808

noncomputable section
open scoped Classical

lemma Packed.anchor_split {S : Finset PNat} {L : List TopBlock} {a : PNat}
    (h : Packed S L) (ha : a ∈ S) :
    ∃ (P : List TopBlock) (b : TopBlock) (D : List TopBlock), L = P ++ b :: D ∧ a ∈ b.1 := by
  induction h with
  | nil => simp at ha
  | cons hs hB hd ht ih =>
    rcases Finset.mem_union.mp ha with hhead | htail
    · exact ⟨[], _, _, rfl, hhead⟩
    · obtain ⟨P,b,D,rfl,hb⟩ := ih htail
      exact ⟨_ :: P,b,D,rfl,hb⟩

lemma Packed.anchorLast {S : Finset PNat} {a : PNat} (P : List TopBlock) (b : TopBlock)
    (h : Packed S (P ++ [b])) (hb : a ∈ b.1) :
    a ∈ S ∧ P ++ [b] ∈ rnTuples S a := by
  induction P generalizing S with
  | nil =>
    cases h with
    | cons hs hB hd ht =>
      cases ht
      simp only [Finset.union_empty, List.nil_append]
      exact ⟨hb,rnTuples_singleton hb hs hB⟩
  | cons c P ih =>
    cases h with
    | cons hs hB hd ht =>
      rename_i B T s
      obtain ⟨haT,hT⟩ := ih ht
      have haU := Finset.mem_union_right B haT
      have hc : 2 ≤ T.card := by cases P <;> exact Packed.card_ge_two ht
      refine ⟨haU,rnTuples_cons haU Finset.subset_union_left
        (fun hx => Finset.disjoint_left.mp hd hx haT) hs hB ?_ ?_⟩
      · rwa [Finset.union_sdiff_cancel_left hd]
      · rwa [Finset.union_sdiff_cancel_left hd]

/-- The successive adjoints of an ordered prefix form a linear operator. -/
def blockAdjointMap : List TopBlock → KTop →ₗ[ℝ] KTop
  | [] => LinearMap.id
  | b :: P => ((LieAlgebra.ad ℝ KTop) (blockGen b)).comp (blockAdjointMap P)

lemma blockAdjointMap_apply (P : List TopBlock) (x : KTop) :
    blockAdjointMap P x = blockAdjoints P x := by
  induction P with
  | nil => rfl
  | cons c P ih => change ⁅blockGen c,blockAdjointMap P x⁆ = _; rw [ih]; rfl

/-- Jacobi and antisymmetry move the block containing a to the innermost position. -/
theorem packedSpan_le_anchorSpan (S : Finset PNat) (a : PNat) (ha : a ∈ S) :
    packedSpan S ≤ Submodule.span ℝ (↑((rnTuples S a).image blockBracket) : Set KTop) := by
  classical
  apply Submodule.span_le.mpr
  rintro x ⟨L,hP,rfl⟩
  let U := Submodule.span ℝ (↑((rnTuples S a).image blockBracket) : Set KTop)
  change blockBracket L ∈ U
  obtain ⟨P,b,D,rfl,hb⟩ := hP.anchor_split ha
  have last_mem (M : List TopBlock) (hM : Packed S (M ++ [b])) : blockBracket (M ++ [b]) ∈ U :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨_,(hM.anchorLast M b hb).2,rfl⟩)
  cases D with
  | nil => exact last_mem P hP
  | cons d D =>
    rw [← blockAdjoints_eq_append, ← blockAdjointMap_apply]
    change ⁅blockGen b, blockBracket (d :: D)⁆ ∈ U.comap (blockAdjointMap P)
    rw [← lie_skew (blockGen b) (blockBracket (d :: D))]
    apply (U.comap (blockAdjointMap P)).neg_mem
    apply bracket_mem_of_permuted_adjoints
    intro M hM
    change blockAdjointMap P (blockAdjoints M (blockGen b)) ∈ U
    rw [blockAdjointMap_apply, ← blockAdjoints_append]
    change blockAdjoints (P ++ M) (blockBracket [b]) ∈ U
    rw [blockAdjoints_eq_append]
    apply last_mem
    rw [List.append_assoc]
    exact Packed.permute (((List.perm_append_singleton b M).trans (hM.cons b)).symm.append_left P) hP

/-- Cardinality of the anchored spanning family bounds every subspace of the packed span. -/
theorem finrank_le_factorial_of_le_packedSpan {S : Finset PNat} (hs : 2 ≤ S.card)
    (V : Submodule ℝ KTop) (hV : V ≤ packedSpan S) :
    Module.finrank ℝ V ≤ (S.card - 1).factorial := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := (rnTuples S a).image blockBracket
  have : Module.Finite ℝ (Submodule.span ℝ (T : Set KTop)) :=
    FiniteDimensional.span_of_finite ℝ T.finite_toSet
  have inc : V ≤ Submodule.span ℝ (T : Set KTop) := hV.trans (packedSpan_le_anchorSpan S a ha)
  have bound : Module.finrank ℝ (Submodule.span ℝ (T : Set KTop)) ≤ T.card := by
    simpa using finrank_span_le_card (R := ℝ) (T : Set KTop)
  exact (Submodule.finrank_mono inc).trans
    (bound.trans (Finset.card_image_le.trans (card_rnTuples_le S a hs)))

end
end OMA.P_mo_464808

-- Module KTopGeneration

namespace OMA.P_mo_464808

noncomputable section

private lemma span_bracket {A B : Set KTop} {U : Submodule ℝ KTop}
    (h : ∀ a ∈ A, ∀ b ∈ B, ⁅a,b⁆ ∈ U)
    {x y : KTop} (hx : x ∈ Submodule.span ℝ A) (hy : y ∈ Submodule.span ℝ B) :
    ⁅x,y⁆ ∈ U := by
  refine Submodule.span_induction (p := fun a _ => ⁅a,y⁆ ∈ U) ?_ ?_ ?_ ?_ hx
  · intro a ha
    have hspan : Submodule.span ℝ B ≤ U.comap (LieAlgebra.ad ℝ KTop a) :=
      Submodule.span_le.mpr (fun b hb => h a ha b hb)
    exact hspan hy
  · simp
  · intro u v _ _ hu hv
    simpa only [add_lie] using U.add_mem hu hv
  · intro c x _ h
    simpa only [smul_lie] using U.smul_mem c h

lemma packedSpan_lie {S T : Finset PNat} {x y : KTop}
    (hx : x ∈ packedSpan S) (hy : y ∈ packedSpan T) (hd : Disjoint S T) :
    ⁅x,y⁆ ∈ packedSpan (S ∪ T) := by
  apply span_bracket (A := {z | ∃ L, Packed S L ∧ z = blockBracket L})
    (B := {z | ∃ L, Packed T L ∧ z = blockBracket L}) _ hx hy
  rintro _ ⟨L,hL,rfl⟩ _ ⟨M,hM,rfl⟩
  exact blockBracket_lie_mem hL hM hd

lemma packedSpan_yTop {B : Finset PNat} {s : ℕ} (hs : 2 ≤ s) (hB : s ≤ B.card) :
    yTop B s ∈ packedSpan B := by
  have h : Packed (B ∪ ∅) [(B,s)] := .cons hs hB (by simp) .nil
  exact packedSpan_gen (L := [(B,s)]) (by simpa using h)

lemma packed_eTop_lie {k : PNat} {S : Finset PNat} {L : List TopBlock}
    (h : Packed S L) (hk : k ∉ S) :
    ⁅eTop k, blockBracket L⁆ ∈ packedSpan (insert k S) := by
  induction h with
  | nil => simp [blockBracket]
  | @cons B S s L hs hB hd hL ih =>
    have hkB : k ∉ B := fun h => hk (Finset.mem_union_left _ h)
    have hkS : k ∉ S := fun h => hk (Finset.mem_union_right _ h)
    cases L with
    | nil =>
      cases hL
      simpa [blockBracket,blockGen,lie_eTop_yTop hkB hs hB] using
        (packedSpan_yTop hs (hB.trans (Finset.card_le_card (Finset.subset_insert _ _))) :
          yTop (insert k B) s ∈ packedSpan (insert k B))
    | cons a rest =>
      change ⁅eTop k, ⁅yTop B s, blockBracket (a :: rest)⁆⁆ ∈ _
      rw [leibniz_lie, lie_eTop_yTop hkB hs hB]
      apply Submodule.add_mem
      · rw [← Finset.insert_union]
        exact packedSpan_lie (packedSpan_yTop hs (hB.trans (Finset.card_le_card (Finset.subset_insert _ _))))
          (packedSpan_gen hL) (Finset.disjoint_insert_left.mpr ⟨hkS,hd⟩)
      · have heq : insert k (B ∪ S) = B ∪ insert k S := by ext i; simp
        rw [heq]
        exact packedSpan_lie (packedSpan_yTop hs hB) (ih hkS) (Finset.disjoint_insert_right.mpr ⟨hkB,hd⟩)

inductive TopGenerator : Finset PNat → KTop → Prop
  | single (i : PNat) : TopGenerator {i} (eTop i)
  | blocks {S : Finset PNat} {L : List TopBlock} (h : Packed S L) :
      TopGenerator S (blockBracket L)

def topGeneratorSpan (S : Finset PNat) : Submodule ℝ KTop := Submodule.span ℝ (TopGenerator S)

lemma packedSpan_le_topGeneratorSpan (S : Finset PNat) : packedSpan S ≤ topGeneratorSpan S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨L,hL,rfl⟩
  exact Submodule.subset_span (.blocks hL)

lemma topGeneratorSpan_le_packedSpan {S : Finset PNat} (hS : 2 ≤ S.card) :
    topGeneratorSpan S ≤ packedSpan S := by
  apply Submodule.span_le.mpr
  intro x h
  cases h with
  | single => simp at hS
  | blocks h => exact packedSpan_gen h

lemma topGeneratorSpan_lie {S T : Finset PNat} {x y : KTop}
    (hx : x ∈ topGeneratorSpan S) (hy : y ∈ topGeneratorSpan T) (hd : Disjoint S T) :
    ⁅x,y⁆ ∈ topGeneratorSpan (S ∪ T) := by
  apply span_bracket (A := TopGenerator S) (B := TopGenerator T) _ hx hy
  intro u hu v hv
  cases hu with
  | single i =>
    cases hv with
    | single j => simp [eTop_comm]
    | blocks h => simpa using packedSpan_le_topGeneratorSpan _ (packed_eTop_lie h (Finset.disjoint_singleton_left.mp hd))
  | blocks h =>
    cases hv with
    | single j =>
      rw [← lie_skew _ (eTop j), Finset.union_comm]
      apply Submodule.neg_mem
      simpa using packedSpan_le_topGeneratorSpan _ (packed_eTop_lie h (Finset.disjoint_singleton_right.mp hd))
    | blocks h' => exact packedSpan_le_topGeneratorSpan _ (blockBracket_lie_mem h h' hd)

private lemma wordContent_toFinset {L : List PNat} (h : L.Nodup) :
    wordContent L = finsetContent L.toFinset := by
  induction L with
  | nil => simp [wordContent, finsetContent_empty]
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, finsetContent_insert (by simpa using ha)]
    change Finsupp.single a 1 + wordContent L = _
    rw [ih hL]

lemma yTop_full (S : Finset PNat) (hS : S.Nonempty) :
    yTop S S.card = gTop ⟨finsetContent S, finsetContent_ne_zero hS⟩ := by
  rw [yTop, Nat.sub_self, topAdCut]
  have h := wordContent_toFinset S.nodup_toList
  rw [Finset.toList_toFinset] at h
  cases he : S.toList with
  | nil =>
    have hn := congrArg List.length he
    simp only [Finset.length_toList, List.length_nil] at hn
    exact False.elim ((Finset.card_ne_zero.mpr hS) hn)
  | cons a L =>
    apply congrArg gTop
    apply Subtype.ext
    rw [he] at h
    change Finsupp.single a 1 + wordContent L = finsetContent S at h
    change wordContent L + Finsupp.single a 1 = finsetContent S
    simpa [add_comm] using h

lemma gTop_finset_mem {S : Finset PNat} (hS : S.Nonempty) :
    gTop ⟨finsetContent S, finsetContent_ne_zero hS⟩ ∈ topGeneratorSpan S := by
  by_cases h1 : S.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    have he : finsetContent {i} = Finsupp.single i 1 := by simp [finsetContent]
    have hT : (⟨finsetContent {i}, finsetContent_ne_zero hS⟩ : NEContent) = neSingle i :=
      Subtype.ext he
    rw [hT]
    exact Submodule.subset_span (TopGenerator.single i)
  · have hpos := hS.card_pos
    rw [← yTop_full S hS]
    exact packedSpan_le_topGeneratorSpan _ (packedSpan_yTop (by omega) le_rfl)

lemma mkQ_mlBigSpanAux_mem (n : ℕ) (S : Finset PNat) {x : BigFree}
    (hx : x ∈ mlBigSpanAux n S) :
    mkQLie topIdeal x ∈ topGeneratorSpan S := by
  induction n generalizing S x with
  | zero => simp [mlBigSpanAux] at hx
  | succ n ih =>
    classical
    simp only [mlBigSpanAux] at hx
    split_ifs at hx with hS
    · rcases Finset.mem_insert.mp hx with rfl | hbr
      · exact gTop_finset_mem hS
      · obtain ⟨A,hA,hm⟩ := Finset.mem_biUnion.mp hbr
        obtain ⟨⟨y,z⟩,hyz,rfl⟩ := Finset.mem_image.mp hm
        obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
        have hAS := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
        have h := topGeneratorSpan_lie (ih A hy) (ih (S \ A) hz) Finset.disjoint_sdiff
        simpa only [LieHom.map_lie, Finset.union_sdiff_of_subset hAS] using h
    · simp at hx

theorem kTopContent_le_topGeneratorSpan (S : Finset PNat) :
    kTopContent (finsetContent S) ≤ topGeneratorSpan S := by
  intro u hu
  obtain ⟨x,hx⟩ := mkQToKTopContent_surjective (finsetContent S) ⟨u,hu⟩
  have he : mkQLie topIdeal x.1 = u := congrArg Subtype.val hx
  rw [← he]
  have hspan : Submodule.span ℝ (mlBigSpan S : Set BigFree) ≤
      (topGeneratorSpan S).comap (mkQLie topIdeal).toLinearMap :=
    Submodule.span_le.mpr (fun _ hx => mkQ_mlBigSpanAux_mem S.card S hx)
  exact hspan (bigContent_le_span_mlBigSpan S x.2)

end
end OMA.P_mo_464808

-- Module KTopBound

namespace OMA.P_mo_464808

noncomputable section

/-- In squarefree degree n at least two, the leading quotient has dimension
at most (n-1)!, by spanning with anchored labelled blocks. -/
theorem finrank_kTopContent_le_factorial (S : Finset PNat) (hS : 2 ≤ S.card) :
    Module.finrank ℝ (kTopContent (finsetContent S)) ≤ (S.card - 1).factorial :=
  finrank_le_factorial_of_le_packedSpan hS _
    ((kTopContent_le_topGeneratorSpan S).trans (topGeneratorSpan_le_packedSpan hS))

end
end OMA.P_mo_464808

-- Module PartitionRecurrence

namespace OMA.P_mo_464808
open Finset
noncomputable section
open scoped Classical

/-- Sum over all set partitions, with multiplicative block weights. -/
def weightedPartitions (w : Finset PNat → ℕ) (S : Finset PNat) : ℕ :=
  ∑ P : Finpartition S, ∏ B ∈ P.parts, w B

@[simp] theorem weightedPartitions_empty (w : Finset PNat → ℕ) :
    weightedPartitions w ∅ = 1 := by
  let P₀ : Finpartition (∅ : Finset PNat) := Finpartition.empty _
  have huniq : ∀ P : Finpartition (∅ : Finset PNat), P = P₀ := by
    intro P
    apply Finpartition.ext
    ext B
    simp only [P₀, Finpartition.empty_parts, notMem_empty, iff_false]
    intro h
    have he : B = ⊥ := subset_empty.mp (P.le h)
    exact P.bot_notMem (he ▸ h)
  unfold weightedPartitions
  rw [sum_eq_single P₀]
  · simp [P₀]
  · intro P _ h; exact (h (huniq P)).elim
  · simp

/-- Choose the block containing a fixed element, then partition its complement. -/
theorem weightedPartitions_split (w : Finset PNat → ℕ) (S : Finset PNat) (a : PNat)
    (ha : a ∈ S) : weightedPartitions w S =
    ∑ B ∈ S.powerset.filter (fun B => a ∈ B), w B * weightedPartitions w (S \ B) := by
  unfold weightedPartitions
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := S.powerset.filter (fun B => a ∈ B))
    (g := fun P : Finpartition S => P.part a)]
  swap
  · intro P _
    exact mem_filter.mpr ⟨mem_powerset.mpr (P.le (P.part_mem.mpr ha)), P.mem_part ha⟩
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨hsub,haB⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hsub
  have hnon : B ≠ ⊥ := by intro hz; simp [hz] at haB
  let addBlock (Q : Finpartition (S \ B)) : Finpartition S :=
    Q.extend hnon disjoint_sdiff_self_left (sdiff_union_of_subset sub)
  have hparts (Q : Finpartition (S \ B)) : (addBlock Q).parts = insert B Q.parts := rfl
  have hnot (Q : Finpartition (S \ B)) : B ∉ Q.parts :=
    fun h => (mem_sdiff.mp (Q.le h haB)).2 haB
  have anchor (Q : Finpartition (S \ B)) : (addBlock Q).part a = B :=
    (addBlock Q).eq_of_mem_parts ((addBlock Q).part_mem.mpr ha) (mem_insert_self _ _)
      ((addBlock Q).mem_part ha) haB
  rw [mul_sum]
  symm
  refine sum_nbij addBlock ?_ ?_ ?_ ?_
  · intro Q _
    simp [anchor]
  · intro Q₁ _ Q₂ _ hEq
    have ins := congrArg Finpartition.parts hEq
    change insert B Q₁.parts = insert B Q₂.parts at ins
    have he := congrArg (fun t : Finset (Finset PNat) => t.erase B) ins
    simp only [erase_insert (hnot _)] at he
    exact Finpartition.ext he
  · intro P hP
    have hPa : P.part a = B := (mem_filter.mp hP).2
    have hbP : B ∈ P.parts := hPa ▸ (P.part_mem.mpr ha)
    have hs : (P.parts.erase B).sup id = S \ B := by
      ext x
      simp only [mem_sup, id_eq, mem_erase, mem_sdiff]
      constructor
      · rintro ⟨C, ⟨hne, hC⟩, hx⟩
        exact ⟨P.le hC hx, disjoint_left.mp (P.supIndep.pairwiseDisjoint hC hbP hne) hx⟩
      · rintro ⟨hx, hxB⟩
        refine ⟨P.part x, ⟨?_,P.part_mem.mpr hx⟩,P.mem_part hx⟩
        exact fun eq => hxB (eq ▸ P.mem_part hx)
    refine ⟨P.ofSubset (erase_subset _ _) hs,mem_univ _,?_⟩
    apply Finpartition.ext
    rw [hparts, Finpartition.ofSubset_parts, insert_erase hbP]
  · intro Q _
    change w B * ∏ C ∈ Q.parts, w C = ∏ C ∈ (addBlock Q).parts, w C
    rw [hparts, prod_insert (hnot Q)]

end
end OMA.P_mo_464808

-- Module PBWBound

namespace OMA.P_mo_464808

noncomputable section
open OMA.S_mo_464808
open scoped Classical
local instance packedPBWBoundLieRing {A : Type*} [Ring A] : LieRing A :=
  LieRing.ofAssociativeRing
local instance packedPBWBoundLieAlgebra {R A : Type*} [CommRing R] [Ring A] [Algebra R A] :
    LieAlgebra R A := LieAlgebra.ofAssociativeAlgebra

abbrev Ug := UniversalEnvelopingAlgebra ℝ Ambient

lemma wordToUg_append (a b : List Letter) : wordToUg (a ++ b) = wordToUg a * wordToUg b := by
  induction a with
  | nil => simp [wordToUg]
  | cons i a ih => simp [wordToUg, ih, mul_assoc]

/-- Every element in the enveloping algebra is a linear combination of words in D and E. -/
theorem wordToUg_span : Submodule.span ℝ (Set.range wordToUg) = ⊤ := by
  let W := Algebra.adjoin ℝ (Set.range letterToUg)
  have mem_ι (x : Ambient) : UniversalEnvelopingAlgebra.ι ℝ x ∈ W := by
    let f : AmbientFree →ₗ⁅ℝ⁆ W := FreeLieAlgebra.lift ℝ fun
      | Sum.inl i => ⟨letterToUg (letterD i), Algebra.subset_adjoin ⟨_, rfl⟩⟩
      | Sum.inr i => ⟨letterToUg (letterE i), Algebra.subset_adjoin ⟨_, rfl⟩⟩
    have hf : W.val.toLieHom.comp f = (UniversalEnvelopingAlgebra.ι ℝ).comp (mkQLie ambientIdeal) := by
      apply FreeLieAlgebra.hom_ext
      rintro (i | i) <;> simp [f, letterToUg, letterD, letterE, mkQLie, D, E] <;> rfl
    induction x using Quotient.inductionOn' with
    | h y => exact (LieHom.congr_fun hf y) ▸ (f y).property
  have htop : W = ⊤ := by
    apply top_unique
    intro x hx
    clear hx
    induction x using Quotient.inductionOn' with
    | h y =>
      change (UniversalEnvelopingAlgebra.mkAlgHom ℝ Ambient) y ∈ W
      induction y using TensorAlgebra.induction with
      | algebraMap c => rw [AlgHom.commutes]; exact W.algebraMap_mem c
      | ι x => exact mem_ι x
      | mul x y hx hy => rw [map_mul]; exact W.mul_mem hx hy
      | add x y hx hy => rw [map_add]; exact W.add_mem hx hy
  apply top_unique
  have hs : W.toSubmodule ≤ Submodule.span ℝ (Set.range wordToUg) := by
    rw [show W = Algebra.adjoin ℝ (Set.range letterToUg) from rfl, Algebra.adjoin_eq_span, Submodule.span_le]
    intro z hz
    apply Submodule.subset_span
    induction hz using Submonoid.closure_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact ⟨[a], by simp [wordToUg]⟩
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a ++ b, wordToUg_append a b⟩
  simpa [htop] using hs


/-- The weight space is spanned by exactly the words with that multidegree. -/
theorem ugContent_eq_wordSpan (μ : Content) :
    ugContent μ = Submodule.span ℝ (wordToUg '' {w | letterWordContent w = μ}) := by
  apply le_antisymm
  · intro x hx
    have hxspan : x ∈ Submodule.span ℝ (Set.range wordToUg) := by rw [wordToUg_span]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hxspan
    let s := insert μ (c.support.image letterWordContent)
    let v (ν : Content) : Ug :=
      ∑ w ∈ c.support.filter (letterWordContent · = ν), c w • wordToUg w
    have hvsum : ∑ ν ∈ s, v ν = x := by
      change ∑ ν ∈ s, ∑ w ∈ c.support.filter (letterWordContent · = ν), c w • wordToUg w = x
      rw [Finset.sum_fiberwise_of_maps_to (fun w hw => Finset.mem_insert_of_mem <|
        Finset.mem_image_of_mem letterWordContent hw) (fun w => c w • wordToUg w)]
      exact hc
    have hv (ν : Content) : v ν ∈ ugContent ν := by
      apply Submodule.sum_mem
      intro w hw
      refine (ugContent ν).smul_mem _ ?_
      intro t
      rw [ugDiagSub_word, (Finset.mem_filter.mp hw).2]
    let d (ν : Content) := v ν - if ν = μ then x else 0
    have hd : ∀ t, ∑ ν ∈ s, contentWeight ν t • d ν = 0 := by
      intro t
      have hterm ν : contentWeight ν t • d ν =
          ugDiagSub t (v ν) - ugDiagSub t (if ν = μ then x else 0) := by
        dsimp only [d]
        rw [smul_sub, hv ν t]
        split_ifs with h
        · rw [h, hx t]
        · simp
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, hvsum]
      simp [s, Finset.sum_ite_eq']
    have he := eq_zero_of_sum_contentWeight_smul_eq_zero hd μ (Finset.mem_insert_self _ _)
    simp [d] at he
    rw [← sub_eq_zero.mp he]
    apply Submodule.sum_mem
    intro w hw
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩ t
    rw [ugDiagSub_word, (show letterWordContent w = μ from hw)]


lemma letterWordContent_apply (w : List Letter) (i : PNat) :
    letterWordContent w i = (w.map Prod.fst).count i := by
  induction w with
  | nil => simp [letterWordContent]
  | cons a w ih =>
    change (Finsupp.single a.1 1 + letterWordContent w : Content) i = (a.1 :: w.map Prod.fst).count i
    by_cases h : a.1 = i <;> simp [h, ih, Nat.add_comm]

lemma finsetContent_apply (S : Finset PNat) (i : PNat) :
    finsetContent S i = if i ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [finsetContent_empty]
  | @insert j S hj ih =>
    rw [finsetContent_insert hj, Finsupp.add_apply, Finsupp.single_apply, ih]
    by_cases h : j = i
    · subst j; simp [hj]
    · simp [h, Ne.symm h]

lemma letterWordContent_eq_iff_mlWords (w : List Letter) (S : Finset PNat) :
    letterWordContent w = finsetContent S ↔ w ∈ mlWords S := by
  rw [mem_mlWords]
  constructor
  · intro h
    have hw i : (w.map Prod.fst).count i = if i ∈ S then 1 else 0 := by
      rw [← letterWordContent_apply, h, finsetContent_apply]
    constructor
    · apply List.nodup_iff_count_le_one.mpr
      intro i
      rw [hw]; split <;> omega
    · intro i
      rw [← List.count_pos_iff, hw]
      split <;> simp_all
  · rintro ⟨hN, hM⟩
    rw [letterWordContent_of_nodup w hN]
    congr 1
    ext i
    exact (List.mem_toFinset).trans (hM i) 

theorem ugContent_finite (S : Finset PNat) : Module.Finite ℝ (ugContent (finsetContent S)) := by
  rw [ugContent_eq_wordSpan]
  apply Module.Finite.span_of_finite
  apply Set.Finite.image
  exact (mlWords S).finite_toSet.subset fun w hw => (letterWordContent_eq_iff_mlWords w S).mp hw


private def lieLetter (a : Letter) : Ambient := if a.2 then eBar a.1 else dBar a.1

private lemma iota_lieLetter (a : Letter) :
    UniversalEnvelopingAlgebra.ι ℝ (lieLetter a) = letterToUg a := by
  rcases a with ⟨i, b⟩; cases b <;> rfl

private lemma lieLetter_mem (a : Letter) : lieLetter a ∈ ambientContent (Finsupp.single a.1 1) := by
  rcases a with ⟨i, b⟩
  intro t
  cases b <;> simp [lieLetter, ambientSub_diag_eBar, ambientSub_diag_dBar, contentWeight_single]

private lemma ambientContent_lie {κ ν : Content} {x y : Ambient}
    (hx : x ∈ ambientContent κ) (hy : y ∈ ambientContent ν) :
    ⁅x, y⁆ ∈ ambientContent (κ + ν) := by
  intro t
  rw [LieHom.map_lie, hx t, hy t, smul_lie, lie_smul, smul_smul, contentWeight_add]

private lemma letterWordContent_append (w v : List Letter) :
    letterWordContent (w ++ v) = letterWordContent w + letterWordContent v := by
  simp [letterWordContent]

private lemma letterWordContent_cons (b : Letter) (w : List Letter) :
    letterWordContent (b :: w) = Finsupp.single b.1 1 + letterWordContent w := rfl

/-- Products whose first factor is a homogeneous Lie element carrying the marked index. -/
private def markedSpan (μ : Content) (a : PNat) : Submodule ℝ Ug :=
  Submodule.span ℝ {u | ∃ (κ ν : Content) (z : Ambient) (y : Ug),
    κ + ν = μ ∧ κ a ≠ 0 ∧ z ∈ ambientContent κ ∧ y ∈ ugContent ν ∧
      u = UniversalEnvelopingAlgebra.ι ℝ z * y}

private lemma moveMarked {μ : Content} {a : PNat} (pre : List Letter) (κ : Content)
    (z : Ambient) (post : List Letter) (hz : z ∈ ambientContent κ) (ha : κ a ≠ 0)
    (h : letterWordContent pre + κ + letterWordContent post = μ) :
    wordToUg pre * UniversalEnvelopingAlgebra.ι ℝ z * wordToUg post ∈ markedSpan μ a := by
  induction pre using List.reverseRecOn generalizing κ z post with
  | nil =>
    rw [wordToUg, one_mul]
    exact Submodule.subset_span ⟨κ, letterWordContent post, z, wordToUg post,
      by simpa [letterWordContent] using h, ha, hz, fun t => ugDiagSub_word t post, rfl⟩
  | append_singleton pre b ih =>
    rw [letterWordContent_append] at h
    have hsingle : letterWordContent [b] = Finsupp.single b.1 1 := by simp [letterWordContent]
    rw [hsingle] at h
    have h₁ := ih κ z (b :: post) hz ha (by rw [letterWordContent_cons, ← h]; abel)
    have h₂ := ih (Finsupp.single b.1 1 + κ) ⁅lieLetter b, z⁆ post
      (ambientContent_lie (lieLetter_mem b) hz) (by
        rw [Finsupp.add_apply]; omega) (by rw [← h]; abel)
    convert (markedSpan μ a).add_mem h₁ h₂ using 1
    rw [wordToUg_append, show wordToUg [b] = letterToUg b by simp [wordToUg],
      wordToUg, LieHom.map_lie, LieRing.of_associative_ring_bracket, iota_lieLetter]
    noncomm_ring

private theorem ugContent_le_markedSpan {S : Finset PNat} {a : PNat} (ha : a ∈ S) :
    ugContent (finsetContent S) ≤ markedSpan (finsetContent S) a := by
  rw [ugContent_eq_wordSpan, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  have hcontent : letterWordContent w = finsetContent S := hw
  have hwm := mem_mlWords.mp ((letterWordContent_eq_iff_mlWords w S).mp hcontent)
  obtain ⟨b, hbw, hb⟩ := List.mem_map.mp ((hwm.2 a).mpr ha)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hbw
  have h := moveMarked (μ := finsetContent S) pre (Finsupp.single b.1 1) (lieLetter b) post (lieLetter_mem b)
    (a := a) (by simp [hb]) (by
      rw [← hcontent, letterWordContent_append, letterWordContent_cons, add_assoc])
  change wordToUg (pre ++ b :: post) ∈ markedSpan (finsetContent S) a
  simpa only [wordToUg_append, wordToUg, iota_lieLetter, mul_assoc] using h


open scoped TensorProduct

private abbrev markedBlocks (S : Finset PNat) (a : PNat) := S.powerset.filter (a ∈ ·)

private abbrev blockTensor (S B : Finset PNat) :=
  ambientContent (finsetContent B) ⊗[ℝ] ugContent (finsetContent (S \ B))

private def blockMul (S B : Finset PNat) : blockTensor S B →ₗ[ℝ] Ug :=
  TensorProduct.lift <| LinearMap.mk₂ ℝ (fun (x : ambientContent (finsetContent B))
    (y : ugContent (finsetContent (S \ B))) => UniversalEnvelopingAlgebra.ι ℝ x.val * y.val)
    (fun x₁ x₂ y => by simp [add_mul])
    (fun c x y => by simp)
    (fun x y₁ y₂ => by simp [mul_add])
    (fun c x y => by simp)

private def markedMul (S : Finset PNat) (a : PNat) :
    ((B : markedBlocks S a) → blockTensor S B) →ₗ[ℝ] Ug :=
  LinearMap.lsum ℝ _ ℝ (fun B => blockMul S B.val)

private theorem ugContent_le_range_markedMul {S : Finset PNat} {a : PNat} (ha : a ∈ S) :
    ugContent (finsetContent S) ≤ LinearMap.range (markedMul S a) := by
  refine (ugContent_le_markedSpan ha).trans ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨κ, ν, z, y, hsum, hk, hz, hy, rfl⟩
  obtain ⟨hκ, hν, hsub⟩ := finsetContent_eq_add_iff hsum
  let B : markedBlocks S a := ⟨κ.support, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hsub, Finsupp.mem_support_iff.mpr hk⟩⟩
  let z' : ambientContent (finsetContent B.val) := ⟨z, hκ ▸ hz⟩
  let y' : ugContent (finsetContent (S \ B.val)) := ⟨y, hν ▸ hy⟩
  use Pi.single B (z' ⊗ₜ[ℝ] y')
  unfold markedMul
  rw [LinearMap.lsum_piSingle]
  rfl

/-- Upper PBW recurrence obtained by collecting the Lie block containing one marked index. -/
theorem finrank_ugContent_split_le (S : Finset PNat) (a : PNat) (ha : a ∈ S) :
    Module.finrank ℝ (ugContent (finsetContent S)) ≤
      ∑ B ∈ S.powerset.filter (a ∈ ·), Module.finrank ℝ (ambientContent (finsetContent B)) *
        Module.finrank ℝ (ugContent (finsetContent (S \ B))) := by
  let _ (B : Finset PNat) := ambientContent_finite B
  let _ (B : Finset PNat) := ugContent_finite B
  refine (Submodule.finrank_mono (ugContent_le_range_markedMul ha)).trans ?_
  refine (LinearMap.finrank_range_le (markedMul S a)).trans ?_
  rw [Module.finrank_pi_fintype]
  simp only [blockTensor, Module.finrank_tensorProduct]
  exact (Finset.sum_coe_sort (markedBlocks S a) (fun B : Finset PNat =>
    Module.finrank ℝ (ambientContent (finsetContent B)) *
    Module.finrank ℝ (ugContent (finsetContent (S \ B))))).le


private lemma finrank_ugContent_empty_le : Module.finrank ℝ (ugContent (finsetContent ∅)) ≤ 1 := by
  have hs : ugContent (finsetContent ∅) ≤ LinearMap.range (Algebra.linearMap ℝ Ug) := by
    rw [ugContent_eq_wordSpan, Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    have hm := mem_mlWords.mp ((letterWordContent_eq_iff_mlWords w ∅).mp hw)
    have hn : w = [] := by
      cases w with
      | nil => rfl
      | cons b w => exact False.elim ((Finset.notMem_empty b.1) <| (hm.2 b.1).mp (List.mem_cons_self ..))
    rw [hn]
    exact ⟨1, by simp [wordToUg]⟩
  refine (Submodule.finrank_mono hs).trans ?_
  simpa using (LinearMap.finrank_range_le (Algebra.linearMap ℝ Ug))

/-- The multilinear PBW upper bound, indexed by partitions of the set of letters. -/
theorem finrank_ugContent_le_weightedPartitions (S : Finset PNat) :
    Module.finrank ℝ (ugContent (finsetContent S)) ≤
      weightedPartitions (fun B => Module.finrank ℝ (ambientContent (finsetContent B))) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · rw [weightedPartitions_empty]
      exact finrank_ugContent_empty_le
    · rw [weightedPartitions_split _ S a ha]
      refine (finrank_ugContent_split_le S a ha).trans (Finset.sum_le_sum fun B hB => ?_)
      apply Nat.mul_le_mul_left
      apply ih
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
      intro he
      have hn : a ∉ S \ B := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mp hB).2
      rw [he] at hn
      exact hn ha

end
end OMA.P_mo_464808

-- Module MainProof

/-! A formalization of the affirmative presentation from Qiyuan Ma's preprint
on Terence Tao's MathOverflow question 464808, over the real numbers. -/

theorem OMA.solution : type_of% @OMA.S_mo_464808.main := by
  apply OMA.P_mo_464808.main_of_multilinear_bounds
  · intro S
    exact ⟨OMA.P_mo_464808.ugContent_finite S,
      OMA.P_mo_464808.finrank_ugContent_le_weightedPartitions S⟩
  · exact OMA.P_mo_464808.finrank_kTopContent_le_factorial
