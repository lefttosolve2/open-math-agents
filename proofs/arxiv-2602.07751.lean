import OMAStatements.S_arxiv_2602_07751

namespace OMA.P_arxiv_2602_07751

open OMA.S_arxiv_2602_07751

/-! ### 1. Basic geometry of `Collinear3` and `90°`/`180°` rotations -/

private lemma collinear3_comm12 {p q r : ℕ × ℕ} (h : Collinear3 p q r) : Collinear3 q p r := by
  unfold Collinear3 at h ⊢; linear_combination -h

private lemma collinear3_comm23 {p q r : ℕ × ℕ} (h : Collinear3 p q r) : Collinear3 p r q := by
  unfold Collinear3 at h ⊢; linear_combination -h

private lemma collinear3_comm13 {p q r : ℕ × ℕ} (h : Collinear3 p q r) : Collinear3 r q p := by
  unfold Collinear3 at h ⊢; linear_combination -h

private def rot4 (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.2, n - 1 - p.1)

private def rot2 (n : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (n - 1 - p.1, n - 1 - p.2)

private lemma rot4_rot4 {n : ℕ} {p : ℕ × ℕ} (_h1 : p.1 < n) (_h2 : p.2 < n) :
    rot4 n (rot4 n p) = rot2 n p := rfl

private lemma rot4_inj {n : ℕ} {p q : ℕ × ℕ}
    (hp1 : p.1 < n) (hp2 : p.2 < n) (hq1 : q.1 < n) (hq2 : q.2 < n)
    (h : rot4 n p = rot4 n q) : p = q := by
  cases p; cases q
  simp only [rot4, Prod.mk.injEq] at h ⊢
  omega

private lemma rot2_inj {n : ℕ} {p q : ℕ × ℕ}
    (hp1 : p.1 < n) (hp2 : p.2 < n) (hq1 : q.1 < n) (hq2 : q.2 < n)
    (h : rot2 n p = rot2 n q) : p = q := by
  cases p; cases q
  simp only [rot2, Prod.mk.injEq] at h ⊢
  omega

private lemma collinear3_rot4 {n : ℕ} {p q r : ℕ × ℕ}
    (hp1 : p.1 < n) (hq1 : q.1 < n) (hr1 : r.1 < n)
    (h : Collinear3 p q r) : Collinear3 (rot4 n p) (rot4 n q) (rot4 n r) := by
  unfold Collinear3 at h ⊢
  simp only [rot4]
  have hp' : ((n - 1 - p.1 : ℕ) : ℤ) = (n : ℤ) - 1 - p.1 := by omega
  have hq' : ((n - 1 - q.1 : ℕ) : ℤ) = (n : ℤ) - 1 - q.1 := by omega
  have hr' : ((n - 1 - r.1 : ℕ) : ℤ) = (n : ℤ) - 1 - r.1 := by omega
  rw [hp', hq', hr']
  linear_combination h

private lemma collinear3_rot2 {n : ℕ} {p q r : ℕ × ℕ}
    (hp1 : p.1 < n) (hp2 : p.2 < n) (hq1 : q.1 < n) (hq2 : q.2 < n) (hr1 : r.1 < n) (hr2 : r.2 < n)
    (h : Collinear3 p q r) : Collinear3 (rot2 n p) (rot2 n q) (rot2 n r) := by
  rw [← rot4_rot4 hp1 hp2, ← rot4_rot4 hq1 hq2, ← rot4_rot4 hr1 hr2]
  exact collinear3_rot4 hp2 hq2 hr2 (collinear3_rot4 hp1 hq1 hr1 h)

/-! ### 2. Pure structural bottom-up merge sort & `Perm` soundness -/

private def mergeFuel {α : Type} (le : α → α → Bool) : ℕ → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if le x y then x :: mergeFuel le k xs (y :: ys)
    else y :: mergeFuel le k (x :: xs) ys

private lemma mergeFuel_perm {α : Type} (le : α → α → Bool) :
    ∀ k (xs ys : List α), List.Perm (xs ++ ys) (mergeFuel le k xs ys)
  | 0, xs, ys => List.Perm.refl _
  | k + 1, [], ys => by simp [mergeFuel]
  | k + 1, x :: xs, [] => by simp [mergeFuel]
  | k + 1, x :: xs, y :: ys => by
    simp only [mergeFuel]
    split_ifs
    · exact (mergeFuel_perm le k xs (y :: ys)).cons x
    · have h1 : List.Perm ((x :: xs) ++ (y :: ys)) (y :: ((x :: xs) ++ ys)) := by
        simpa using List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)
      exact h1.trans ((mergeFuel_perm le k (x :: xs) ys).cons y)

private def mergePairs {α : Type} (le : α → α → Bool) (f : ℕ) : List (List α) → List (List α)
  | a :: b :: rest => mergeFuel le f a b :: mergePairs le f rest
  | xs => xs

private lemma mergePairs_perm {α : Type} (le : α → α → Bool) (f : ℕ) :
    ∀ xss : List (List α), List.Perm xss.flatten (mergePairs le f xss).flatten
  | [] => List.Perm.refl _
  | [_] => List.Perm.refl _
  | a :: b :: rest => by
    simp only [mergePairs, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeFuel_perm le f a b).append (mergePairs_perm le f rest)

private lemma mergePairs_length {α : Type} (le : α → α → Bool) (f : ℕ) :
    ∀ xss : List (List α), (mergePairs le f xss).length = (xss.length + 1) / 2
  | [] => by simp [mergePairs]
  | [_] => by simp [mergePairs]
  | _ :: _ :: rest => by
    simp only [mergePairs, List.length_cons]
    rw [mergePairs_length le f rest]
    omega

private def mergeAll {α : Type} (le : α → α → Bool) : ℕ → ℕ → List (List α) → List α
  | 0, _, x :: _ => x
  | 0, _, [] => []
  | _, _, [] => []
  | _, _, [x] => x
  | k + 1, f, xs => mergeAll le k (2 * f) (mergePairs le (2 * f) xs)

private lemma mergeAll_perm {α : Type} (le : α → α → Bool) :
    ∀ k f (xss : List (List α)), xss.length ≤ 2 ^ k → List.Perm xss.flatten (mergeAll le k f xss)
  | 0, _, [], _ => List.Perm.refl _
  | 0, _, [_], _ => by simp [mergeAll]
  | 0, _, _ :: _ :: _, hlen => by simp at hlen
  | k + 1, _, [], _ => List.Perm.refl _
  | k + 1, _, [_], _ => by simp [mergeAll]
  | k + 1, f, a :: b :: rest, hlen => by
    have hsub : (mergePairs le (2 * f) (a :: b :: rest)).length ≤ 2 ^ k := by
      rw [mergePairs_length]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    exact (mergePairs_perm le (2 * f) (a :: b :: rest)).trans
      (mergeAll_perm le k (2 * f) _ hsub)

private def singletons {α : Type} : List α → List (List α)
  | [] => []
  | x :: xs => [x] :: singletons xs

private lemma singletons_flatten {α : Type} : ∀ xs : List α, (singletons xs).flatten = xs
  | [] => rfl
  | x :: xs => by simp [singletons, singletons_flatten xs]

private lemma singletons_length {α : Type} : ∀ xs : List α, (singletons xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [singletons, singletons_length xs]

private def fastSort7 {α : Type} (le : α → α → Bool) (xs : List α) : List α :=
  mergeAll le 7 1 (singletons xs)

private lemma fastSort7_perm {α : Type} (le : α → α → Bool) {xs : List α} (hlen : xs.length ≤ 128) :
    List.Perm xs (fastSort7 le xs) := by
  have h1 : (singletons xs).length ≤ 2 ^ 7 := by rw [singletons_length]; omega
  simpa [fastSort7, singletons_flatten] using mergeAll_perm le 7 1 (singletons xs) h1

/-! ### 3. Strict-chain, lex-ordering, grid membership, and closure checks -/

private def chainBool {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => if r a b then chainBool r (b :: rest) else false

private lemma chainBool_pairwise_pred {α : Type} {P : α → Prop} {r : α → α → Bool}
    (htrans : ∀ a b c, P a → P b → P c → r a b = true → r b c = true → r a c = true) :
    ∀ {xs : List α}, (∀ x ∈ xs, P x) → chainBool r xs = true →
      xs.Pairwise (fun a b => r a b = true)
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: rest, hP, h => by
    simp only [chainBool] at h
    split_ifs at h with hab
    have hPb : ∀ x ∈ b :: rest, P x := fun x hx => hP x (List.mem_cons_of_mem a hx)
    have hp := chainBool_pairwise_pred htrans hPb h
    refine List.Pairwise.cons ?_ hp
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hcrest
    · exact hab
    · exact htrans a b c (hP a (by simp)) (hP b (by simp)) (hP c (by simp [hcrest]))
        hab ((List.pairwise_cons.mp hp).1 c hcrest)

private lemma pairwise_rel_of_chainBool_perm {α : Type} {P : α → Prop} {r : α → α → Bool}
    (htrans : ∀ a b c, P a → P b → P c → r a b = true → r b c = true → r a c = true)
    (_hirr : ∀ a, P a → r a a = false)
    {xs ys : List α} (hPxs : ∀ x ∈ xs, P x) (hperm : List.Perm xs ys)
    (hch : chainBool r ys = true) :
    ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → r x y = true ∨ r y x = true := by
  have hPys : ∀ y ∈ ys, P y := fun y hy => hPxs y (hperm.symm.subset hy)
  have hpw := chainBool_pairwise_pred htrans hPys hch
  intro x hx y hy hxy
  have hx' := hperm.subset hx
  have hy' := hperm.subset hy
  clear hperm hx hy hch hPxs
  induction ys with
  | nil => cases hx'
  | cons a t ih =>
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp hx' with rfl | hxt
    · rcases List.mem_cons.mp hy' with rfl | hyt
      · exact absurd rfl hxy
      · exact Or.inl (hpw.1 y hyt)
    · rcases List.mem_cons.mp hy' with rfl | hyt
      · exact Or.inr (hpw.1 x hxt)
      · exact ih (fun z hz => hPys z (List.mem_cons_of_mem a hz)) hpw.2 hxt hyt

private def lexLt (p q : ℕ × ℕ) : Bool :=
  Nat.blt p.1 q.1 || (Nat.beq p.1 q.1 && Nat.blt p.2 q.2)

private lemma lexLt_iff (p q : ℕ × ℕ) :
    lexLt p q = true ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  simp [lexLt, Nat.blt_eq, Nat.beq_eq]

private lemma lexLt_trans : ∀ a b c, True → True → True →
    lexLt a b = true → lexLt b c = true → lexLt a c = true := by
  intro a b c _ _ _ hab hbc
  rw [lexLt_iff] at hab hbc ⊢
  omega

private lemma lexLt_irrefl : ∀ a, lexLt a a = false := by
  intro a
  cases h : lexLt a a
  · rfl
  · rw [lexLt_iff] at h; omega

private lemma lex_pairwise_of_chain {pts : List (ℕ × ℕ)} (h : chainBool lexLt pts = true) :
    pts.Pairwise (fun a b => lexLt a b = true) :=
  chainBool_pairwise_pred (P := fun _ => True) lexLt_trans (fun _ _ => trivial) h

private lemma nodup_of_lexChain {pts : List (ℕ × ℕ)} (h : chainBool lexLt pts = true) :
    pts.Nodup :=
  (lex_pairwise_of_chain h).imp fun {a b} hab heq => by
    subst heq; rw [lexLt_irrefl] at hab; cases hab

private def allInGrid (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: rest => if Nat.blt p.1 n && Nat.blt p.2 n then allInGrid n rest else false

private lemma allInGrid_sound {n : ℕ} :
    ∀ {pts : List (ℕ × ℕ)}, allInGrid n pts = true → ∀ p ∈ pts, p.1 < n ∧ p.2 < n
  | [], _, _, hp => by cases hp
  | a :: rest, h, p, hp => by
    simp only [allInGrid] at h
    split_ifs at h with ha
    rcases List.mem_cons.mp hp with rfl | hr
    · simpa [Nat.blt_eq] using ha
    · exact allInGrid_sound h p hr

private def noThreeEqFst : List (ℕ × ℕ) → Bool
  | a :: b :: c :: rest =>
    if Nat.beq a.1 b.1 && Nat.beq b.1 c.1 then false else noThreeEqFst (b :: c :: rest)
  | _ => true

private lemma noThreeEqFst_sound {pts : List (ℕ × ℕ)}
    (hlex : chainBool lexLt pts = true) (hcol : noThreeEqFst pts = true) :
    ∀ p ∈ pts, ∀ q ∈ pts, ∀ r ∈ pts, p ≠ q → p ≠ r → q ≠ r → ¬ (p.1 = q.1 ∧ q.1 = r.1) := by
  have hpw := lex_pairwise_of_chain hlex
  have haux : ∀ {l : List (ℕ × ℕ)}, l.Pairwise (fun x y => lexLt x y = true) →
      noThreeEqFst l = true →
      ∀ p q r, p ∈ l → q ∈ l → r ∈ l → lexLt p q = true → lexLt q r = true →
      ¬ (p.1 = q.1 ∧ q.1 = r.1) := by
    intro l
    induction l with
    | nil => intro _ _ _ _ _ hp; cases hp
    | cons a t ih =>
      intro hpwl hcl p q r hp hq hr hpq hqr ⟨h1, h2⟩
      rw [List.pairwise_cons] at hpwl
      rcases List.mem_cons.mp hp with rfl | hpt
      · rcases List.mem_cons.mp hq with rfl | hqt
        · rw [lexLt_irrefl] at hpq; cases hpq
        · rcases List.mem_cons.mp hr with rfl | hrt
          · have := lexLt_trans _ _ _ trivial trivial trivial hpq hqr
            rw [lexLt_irrefl] at this; cases this
          · cases t with
            | nil => cases hqt
            | cons b t' =>
              cases t' with
              | nil =>
                simp only [List.mem_singleton] at hqt hrt
                subst hqt; subst hrt; rw [lexLt_irrefl] at hqr; cases hqr
              | cons c rest =>
                have hpb : p.1 ≤ b.1 := by
                  have := (lexLt_iff p b).mp (hpwl.1 b (by simp)); omega
                have hbc : b.1 ≤ c.1 := by
                  have hbt := (List.pairwise_cons.mp hpwl.2).1 c (by simp)
                  have := (lexLt_iff b c).mp hbt; omega
                have hcr : c.1 ≤ r.1 := by
                  rcases List.mem_cons.mp hrt with rfl | hr'
                  · rcases List.mem_cons.mp hqt with rfl | hq'
                    · rw [lexLt_irrefl] at hqr; cases hqr
                    · have hbq := (List.pairwise_cons.mp hpwl.2).1 q hq'
                      have := lexLt_trans _ _ _ trivial trivial trivial hbq hqr
                      rw [lexLt_irrefl] at this; cases this
                  · rcases List.mem_cons.mp hr' with rfl | hr''
                    · exact le_rfl
                    · have hct := (List.pairwise_cons.mp (List.pairwise_cons.mp hpwl.2).2).1 r hr''
                      have := (lexLt_iff c r).mp hct; omega
                simp only [noThreeEqFst] at hcl
                have heq1 : Nat.beq p.1 b.1 = true := by rw [Nat.beq_eq]; omega
                have heq2 : Nat.beq b.1 c.1 = true := by rw [Nat.beq_eq]; omega
                simp [heq1, heq2] at hcl
      · rcases List.mem_cons.mp hq with rfl | hqt
        · have := lexLt_trans q p q trivial trivial trivial (hpwl.1 p hpt) hpq
          rw [lexLt_irrefl] at this; cases this
        · rcases List.mem_cons.mp hr with rfl | hrt
          · have := lexLt_trans r p r trivial trivial trivial (hpwl.1 p hpt)
              (lexLt_trans p q r trivial trivial trivial hpq hqr)
            rw [lexLt_irrefl] at this; cases this
          · have hcl' : noThreeEqFst t = true := by
              cases t with
              | nil => rfl
              | cons b t' =>
                cases t' with
                | nil => rfl
                | cons c rest =>
                  simp only [noThreeEqFst] at hcl
                  split_ifs at hcl
                  exact hcl
            exact ih hpwl.2 hcl' p q r hpt hqt hrt hpq hqr ⟨h1, h2⟩
  intro p hp q hq r hr hpq hpr hqr hcol_eq
  have htri : ∀ x y : ℕ × ℕ, x ≠ y → lexLt x y = true ∨ lexLt y x = true := by
    intro x y hxy
    by_cases h1 : x.1 < y.1
    · exact Or.inl ((lexLt_iff x y).mpr (Or.inl h1))
    · by_cases h2 : y.1 < x.1
      · exact Or.inr ((lexLt_iff y x).mpr (Or.inl h2))
      · have heq : x.1 = y.1 := by omega
        by_cases h3 : x.2 < y.2
        · exact Or.inl ((lexLt_iff x y).mpr (Or.inr ⟨heq, h3⟩))
        · have h4 : y.2 < x.2 := by
            have : x.2 ≠ y.2 := fun h => hxy (Prod.ext heq h)
            omega
          exact Or.inr ((lexLt_iff y x).mpr (Or.inr ⟨heq.symm, h4⟩))
  rcases htri p q hpq with h1 | h1 <;> rcases htri q r hqr with h2 | h2 <;> rcases htri p r hpr with h3 | h3
  · exact haux hpw hcol p q r hp hq hr h1 h2 hcol_eq
  · have := lexLt_trans p q r trivial trivial trivial h1 h2
    have := lexLt_trans p r p trivial trivial trivial this h3
    rw [lexLt_irrefl] at this; cases this
  · exact haux hpw hcol p r q hp hr hq h3 h2 ⟨by omega, by omega⟩
  · exact haux hpw hcol r p q hr hp hq h3 h1 ⟨by omega, by omega⟩
  · exact haux hpw hcol q p r hq hp hr h1 h3 ⟨by omega, by omega⟩
  · exact haux hpw hcol q r p hq hr hp h2 h3 ⟨by omega, by omega⟩
  · have := lexLt_trans q p r trivial trivial trivial h1 h3
    have := lexLt_trans q r q trivial trivial trivial this h2
    rw [lexLt_irrefl] at this; cases this
  · exact haux hpw hcol r q p hr hq hp h2 h1 ⟨by omega, by omega⟩

private def memList (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | q :: qs => if Nat.beq p.1 q.1 && Nat.beq p.2 q.2 then true else memList p qs

private lemma memList_sound {p : ℕ × ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, memList p qs = true → p ∈ qs
  | [], h => by cases h
  | q :: qs, h => by
    simp only [memList] at h
    split_ifs at h with heq
    · simp only [Bool.and_eq_true, Nat.beq_eq] at heq
      have hpq : p = q := Prod.ext heq.1 heq.2
      exact hpq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem q (memList_sound h)

private def allRot4Closed (n : ℕ) (pts : List (ℕ × ℕ)) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: rest => if memList (rot4 n p) pts then allRot4Closed n pts rest else false

private lemma allRot4Closed_sound {n : ℕ} {pts : List (ℕ × ℕ)} :
    ∀ {l : List (ℕ × ℕ)}, allRot4Closed n pts l = true → ∀ p ∈ l, rot4 n p ∈ pts
  | [], _, _, hp => by cases hp
  | a :: rest, h, p, hp => by
    simp only [allRot4Closed] at h
    split_ifs at h with ha
    rcases List.mem_cons.mp hp with rfl | hr
    · exact memList_sound ha
    · exact allRot4Closed_sound h p hr

/-! ### 4. Positive-slope `rot4` checker & soundness -/

private def slopeLePos (p q₁ q₂ : ℕ × ℕ) : Bool :=
  Nat.ble ((q₁.2 - p.2) * (q₂.1 - p.1)) ((q₂.2 - p.2) * (q₁.1 - p.1))

private def slopeLtPos (p q₁ q₂ : ℕ × ℕ) : Bool :=
  Nat.blt ((q₁.2 - p.2) * (q₂.1 - p.1)) ((q₂.2 - p.2) * (q₁.1 - p.1))

private lemma slopeLtPos_trans (p : ℕ × ℕ) :
    ∀ a b c, (p.1 < a.1 ∧ p.2 < a.2) → (p.1 < b.1 ∧ p.2 < b.2) → (p.1 < c.1 ∧ p.2 < c.2) →
      slopeLtPos p a b = true → slopeLtPos p b c = true → slopeLtPos p a c = true := by
  intro a b c ⟨hax, _⟩ ⟨_, _⟩ ⟨hcx, _⟩ hab hbc
  simp only [slopeLtPos, Nat.blt_eq] at hab hbc ⊢
  have h1 : (a.2 - p.2) * (b.1 - p.1) * (c.1 - p.1) < (b.2 - p.2) * (a.1 - p.1) * (c.1 - p.1) :=
    Nat.mul_lt_mul_of_pos_right hab (by omega)
  have h2 : (b.2 - p.2) * (c.1 - p.1) * (a.1 - p.1) < (c.2 - p.2) * (b.1 - p.1) * (a.1 - p.1) :=
    Nat.mul_lt_mul_of_pos_right hbc (by omega)
  have h3 : (a.2 - p.2) * (c.1 - p.1) * (b.1 - p.1) < (c.2 - p.2) * (a.1 - p.1) * (b.1 - p.1) := by
    calc (a.2 - p.2) * (c.1 - p.1) * (b.1 - p.1)
        = (a.2 - p.2) * (b.1 - p.1) * (c.1 - p.1) := by ring
      _ < (b.2 - p.2) * (a.1 - p.1) * (c.1 - p.1) := h1
      _ = (b.2 - p.2) * (c.1 - p.1) * (a.1 - p.1) := by ring
      _ < (c.2 - p.2) * (b.1 - p.1) * (a.1 - p.1) := h2
      _ = (c.2 - p.2) * (a.1 - p.1) * (b.1 - p.1) := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma slopeLtPos_irrefl (p : ℕ × ℕ) :
    ∀ a, (p.1 < a.1 ∧ p.2 < a.2) → slopeLtPos p a a = false := by
  intro a _
  rw [Bool.eq_false_iff]
  simp [slopeLtPos, Nat.blt_eq]

private def filterPos (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | q :: qs => if Nat.blt p.1 q.1 && Nat.blt p.2 q.2 then q :: filterPos p qs else filterPos p qs

private lemma mem_filterPos {p q : ℕ × ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, q ∈ filterPos p qs ↔ q ∈ qs ∧ p.1 < q.1 ∧ p.2 < q.2
  | [] => by simp [filterPos]
  | a :: rest => by
    simp only [filterPos]
    split_ifs with ha
    · simp only [Bool.and_eq_true, Nat.blt_eq] at ha
      simp only [List.mem_cons, mem_filterPos]
      constructor
      · rintro (rfl | ⟨hr, h1, h2⟩)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr hr, h1, h2⟩
      · rintro ⟨rfl | hr, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hr, h1, h2⟩
    · simp only [Bool.and_eq_true, Nat.blt_eq, not_and] at ha
      simp only [List.mem_cons, mem_filterPos]
      constructor
      · rintro ⟨hr, h1, h2⟩; exact ⟨Or.inr hr, h1, h2⟩
      · rintro ⟨rfl | hr, h1, h2⟩
        · exact absurd h2 (ha h1)
        · exact ⟨hr, h1, h2⟩

private lemma filterPos_length_le (p : ℕ × ℕ) :
    ∀ qs : List (ℕ × ℕ), (filterPos p qs).length ≤ qs.length
  | [] => le_rfl
  | q :: qs => by
    have ih := filterPos_length_le p qs
    simp only [filterPos]
    split_ifs <;> simp <;> omega

private def checkPosOne (n : ℕ) (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) : Bool :=
  if Nat.ble (p.1 + p.2 + 2) n then
    chainBool (slopeLtPos p) (fastSort7 (slopeLePos p) (filterPos p rest))
  else true

private def checkPosBatch (n : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, p :: rest => if checkPosOne n p rest then checkPosBatch n k rest else false

private def dropN {α : Type} : ℕ → List α → List α
  | 0, xs => xs
  | _, [] => []
  | k + 1, _ :: xs => dropN k xs

private lemma dropN_eq_drop {α : Type} : ∀ k (xs : List α), dropN k xs = xs.drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => by simpa [dropN] using dropN_eq_drop k xs

private def checkPosChunked (n : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, pts => if checkPosBatch n 12 pts then checkPosChunked n k (dropN 12 pts) else false

private lemma checkPosBatch_sound {n : ℕ} :
    ∀ k {pts : List (ℕ × ℕ)}, checkPosBatch n k pts = true →
      ∀ i < k, ∀ h : i < pts.length, checkPosOne n (pts[i]'h) (pts.drop (i + 1)) = true
  | 0, _, _, _, hi, _ => by omega
  | k + 1, [], _, _, _, h => by simp at h
  | k + 1, p :: rest, hc, 0, _, _ => by
    simp only [checkPosBatch] at hc
    split_ifs at hc with hp
    simpa using hp
  | k + 1, p :: rest, hc, i + 1, hi, h => by
    simp only [checkPosBatch] at hc
    split_ifs at hc with hp
    have hi' : i < k := by omega
    have h' : i < rest.length := by simpa using h
    simpa using checkPosBatch_sound k hc i hi' h'

private lemma checkPosChunked_sound {n : ℕ} :
    ∀ k {pts : List (ℕ × ℕ)}, checkPosChunked n k pts = true →
      ∀ i < 12 * k, ∀ h : i < pts.length, checkPosOne n (pts[i]'h) (pts.drop (i + 1)) = true
  | 0, _, _, _, hi, _ => by omega
  | k + 1, [], _, _, _, h => by simp at h
  | k + 1, p :: rest, hc, i, hi, h => by
    simp only [checkPosChunked] at hc
    split_ifs at hc with hb
    by_cases hi12 : i < 12
    · exact checkPosBatch_sound 12 hb i hi12 h
    · have hi' : i - 12 < 12 * k := by omega
      have hdrop : dropN 12 (p :: rest) = (p :: rest).drop 12 := dropN_eq_drop 12 (p :: rest)
      rw [hdrop] at hc
      have hlen' : i - 12 < ((p :: rest).drop 12).length := by
        simp only [List.length_drop]; omega
      have hrec := checkPosChunked_sound k hc (i - 12) hi' hlen'
      have heq1 : ((p :: rest).drop 12)[i - 12]'hlen' = (p :: rest)[i]'h := by
        rw [List.getElem_drop]; congr 1; omega
      have heq2 : ((p :: rest).drop 12).drop (i - 12 + 1) = (p :: rest).drop (i + 1) := by
        rw [List.drop_drop]; congr 1; omega
      rwa [heq1, heq2] at hrec

/-- Core theorem: any `rot4`-closed lex-sorted list passing `noThreeEqFst` and `checkPosChunked`
has no three collinear points! -/
private lemma rot4_noThreeCollinear {n : ℕ} {pts : List (ℕ × ℕ)}
    (hlen : pts.length ≤ 128)
    (hgrid : allInGrid n pts = true)
    (hlex : chainBool lexLt pts = true)
    (hcol : noThreeEqFst pts = true)
    (hrot : allRot4Closed n pts pts = true)
    (hpos : checkPosChunked n 12 pts = true) :
    NoThreeCollinear pts.toFinset := by
  have hgrid' := allInGrid_sound hgrid
  have hrot' := allRot4Closed_sound hrot
  have hcol' := noThreeEqFst_sound hlex hcol
  have hpw := lex_pairwise_of_chain hlex
  -- Key positive-slope impossibility for `a, b, c ∈ pts` with `a.1 < b.1 < c.1`, `a.2 < b.2 < c.2`, `a.1 + a.2 + 2 ≤ n`:
  have hno_pos : ∀ a ∈ pts, ∀ b ∈ pts, ∀ c ∈ pts,
      a.1 + a.2 + 2 ≤ n → a.1 < b.1 → b.1 < c.1 → a.2 < b.2 → b.2 < c.2 → ¬ Collinear3 a b c := by
    intro a ha b hb c hc hasum habx hbcx haby hbcy hcoll
    rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
    have hi12 : i < 12 * 12 := by omega
    have hone := checkPosChunked_sound 12 hpos i hi12 hi
    simp only [checkPosOne, show Nat.ble (pts[i].1 + pts[i].2 + 2) n = true by rw [Nat.ble_eq]; omega,
      ite_true] at hone
    -- Show `b ∈ pts.drop (i + 1)` and `c ∈ pts.drop (i + 1)` because `pts` is lex-sorted and `pts[i].1 < b.1, c.1`!
    have hmem_drop : ∀ x ∈ pts, pts[i].1 < x.1 → x ∈ pts.drop (i + 1) := by
      intro x hx hlt
      rcases List.getElem_of_mem hx with ⟨j, hj, rfl⟩
      have hij : i < j := by
        by_contra hle
        rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | hji
        · omega
        · have hlexji : lexLt pts[j] pts[i] = true := List.pairwise_iff_getElem.mp hpw j i hj hi hji
          have := (lexLt_iff pts[j] pts[i]).mp hlexji
          omega
      have hj' : j - (i + 1) < (pts.drop (i + 1)).length := by simp; omega
      have heq : (pts.drop (i + 1))[j - (i + 1)]'hj' = pts[j]'hj := by
        simp [Nat.add_sub_cancel' hij]
      rw [← heq]
      exact List.getElem_mem hj'
    have hb_filt : b ∈ filterPos pts[i] (pts.drop (i + 1)) :=
      mem_filterPos.mpr ⟨hmem_drop b hb habx, habx, haby⟩
    have hc_filt : c ∈ filterPos pts[i] (pts.drop (i + 1)) :=
      mem_filterPos.mpr ⟨hmem_drop c hc (by omega), by omega, by omega⟩
    have hflen : (filterPos pts[i] (pts.drop (i + 1))).length ≤ 128 :=
      (filterPos_length_le _ _).trans (by simp; omega)
    have hperm := fastSort7_perm (slopeLePos pts[i]) hflen
    have hPfilt : ∀ x ∈ filterPos pts[i] (pts.drop (i + 1)), pts[i].1 < x.1 ∧ pts[i].2 < x.2 :=
      fun x hx => (mem_filterPos.mp hx).2
    have hbc_ne : b ≠ c := fun h => by subst h; omega
    have hord := pairwise_rel_of_chainBool_perm
      (slopeLtPos_trans pts[i]) (slopeLtPos_irrefl pts[i]) hPfilt hperm hone b hb_filt c hc_filt hbc_ne
    unfold Collinear3 at hcoll
    have heq_nat : (b.2 - pts[i].2) * (c.1 - pts[i].1) = (c.2 - pts[i].2) * (b.1 - pts[i].1) := by
      have h1 : ((b.1 - pts[i].1 : ℕ) : ℤ) = (b.1 : ℤ) - pts[i].1 := by omega
      have h2 : ((b.2 - pts[i].2 : ℕ) : ℤ) = (b.2 : ℤ) - pts[i].2 := by omega
      have h3 : ((c.1 - pts[i].1 : ℕ) : ℤ) = (c.1 : ℤ) - pts[i].1 := by omega
      have h4 : ((c.2 - pts[i].2 : ℕ) : ℤ) = (c.2 : ℤ) - pts[i].2 := by omega
      have hz : (((b.2 - pts[i].2) * (c.1 - pts[i].1) : ℕ) : ℤ) =
          (((c.2 - pts[i].2) * (b.1 - pts[i].1) : ℕ) : ℤ) := by
        push_cast; rw [h1, h2, h3, h4]; linarith
      exact Int.ofNat.inj hz
    rcases hord with hlt | hlt <;> simp only [slopeLtPos, Nat.blt_eq] at hlt <;> omega
  -- Now reduce ANY collinear triple `p, q, r ∈ pts` via `rot4` and `rot2` to `hno_pos`!
  intro p hp q hq r hr hpq hpr hqr hcoll
  rw [List.mem_toFinset] at hp hq hr
  have hp_g := hgrid' p hp
  have hq_g := hgrid' q hq
  have hr_g := hgrid' r hr
  -- First rule out equal `.1` or equal `.2`!
  have hne_x : p.1 ≠ q.1 ∧ p.1 ≠ r.1 ∧ q.1 ≠ r.1 := by
    have hnot_eq : ∀ u v w : ℕ × ℕ, u ∈ pts → v ∈ pts → w ∈ pts →
        u ≠ v → u ≠ w → v ≠ w → Collinear3 u v w → u.1 ≠ v.1 := by
      intro u v w hu hv hw huv huw hvw hcw hux
      unfold Collinear3 at hcw
      have h1 : (v.1 : ℤ) - u.1 = 0 := by omega
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hcw
      rcases mul_eq_zero.mp hcw with hy | hx
      · exact huv (Prod.ext hux (by omega))
      · exact hcol' u hu v hv w hw huv huw hvw ⟨hux, by omega⟩
    exact ⟨hnot_eq p q r hp hq hr hpq hpr hqr hcoll,
           hnot_eq p r q hp hr hq hpr hpq hqr.symm (collinear3_comm23 hcoll),
           hnot_eq q r p hq hr hp hqr hpq.symm hpr.symm (collinear3_comm23 (collinear3_comm12 hcoll))⟩
  have hne_y : p.2 ≠ q.2 ∧ p.2 ≠ r.2 ∧ q.2 ≠ r.2 := by
    have hnot_eq : ∀ u v w : ℕ × ℕ, u ∈ pts → v ∈ pts → w ∈ pts →
        u ≠ v → u ≠ w → v ≠ w → Collinear3 u v w → u.2 ≠ v.2 := by
      intro u v w hu hv hw huv huw hvw hcw huy
      have hug := hgrid' u hu; have hvg := hgrid' v hv; have hwg := hgrid' w hw
      have hru := hrot' u hu; have hrv := hrot' v hv; have hrw := hrot' w hw
      have hrc := collinear3_rot4 hug.1 hvg.1 hwg.1 hcw
      have hruv : rot4 n u ≠ rot4 n v := fun h => huv (rot4_inj hug.1 hug.2 hvg.1 hvg.2 h)
      have hruw : rot4 n u ≠ rot4 n w := fun h => huw (rot4_inj hug.1 hug.2 hwg.1 hwg.2 h)
      have hrvw : rot4 n v ≠ rot4 n w := fun h => hvw (rot4_inj hvg.1 hvg.2 hwg.1 hwg.2 h)
      unfold Collinear3 at hrc
      have h1 : ((rot4 n v).1 : ℤ) - (rot4 n u).1 = 0 := by simp [rot4]; omega
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at hrc
      rcases mul_eq_zero.mp hrc with hy | hx
      · exact hruv (Prod.ext (by simp [rot4]; omega) (by omega))
      · exact hcol' _ hru _ hrv _ hrw hruv hruw hrvw ⟨by simp [rot4]; omega, by simp [rot4] at hx ⊢; omega⟩
    exact ⟨hnot_eq p q r hp hq hr hpq hpr hqr hcoll,
           hnot_eq p r q hp hr hq hpr hpq hqr.symm (collinear3_comm23 hcoll),
           hnot_eq q r p hq hr hp hqr hpq.symm hpr.symm (collinear3_comm23 (collinear3_comm12 hcoll))⟩
  -- Helper: given `a, b, c ∈ pts` with `a.1 < b.1 < c.1`, `a.2 ≠ b.2`, `b.2 ≠ c.2`, `Collinear3 a b c` → False!
  have hkill_ordered : ∀ a b c : ℕ × ℕ, a ∈ pts → b ∈ pts → c ∈ pts →
      a.1 < b.1 → b.1 < c.1 → a.2 ≠ b.2 → b.2 ≠ c.2 → Collinear3 a b c → False := by
    intro a b c ha hb hc habx hbcx haby hbcy hcab
    have hag := hgrid' a ha; have hbg := hgrid' b hb; have hcg := hgrid' c hc
    -- First handle positive-slope case (`a.2 < b.2 < c.2`) via `rot2` if `a.1 + a.2 + 2 > n`!
    have hkill_pos : ∀ u v w : ℕ × ℕ, u ∈ pts → v ∈ pts → w ∈ pts →
        u.1 < v.1 → v.1 < w.1 → u.2 < v.2 → v.2 < w.2 → Collinear3 u v w → False := by
      intro u v w hu hv hw huvx hvwx huvy hvwy hcu
      by_cases hsum : u.1 + u.2 + 2 ≤ n
      · exact hno_pos u hu v hv w hw hsum huvx hvwx huvy hvwy hcu
      · have hug := hgrid' u hu; have hvg := hgrid' v hv; have hwg := hgrid' w hw
        have hrot2 : ∀ x ∈ pts, rot2 n x ∈ pts := fun x hx => by
          have hxg := hgrid' x hx
          rw [← rot4_rot4 hxg.1 hxg.2]
          exact hrot' _ (hrot' x hx)
        have hru := hrot2 u hu; have hrv := hrot2 v hv; have hrw := hrot2 w hw
        have hrc := collinear3_comm13 (collinear3_rot2 hug.1 hug.2 hvg.1 hvg.2 hwg.1 hwg.2 hcu)
        exact hno_pos (rot2 n w) hrw (rot2 n v) hrv (rot2 n u) hru
          (by simp [rot2]; omega) (by simp [rot2]; omega) (by simp [rot2]; omega)
          (by simp [rot2]; omega) (by simp [rot2]; omega) hrc
    -- Either `a.2 < b.2` (then collinearity forces `b.2 < c.2`) or `b.2 < a.2` (forces `c.2 < b.2`, rotate by `rot4`!)
    by_cases h1 : a.2 < b.2
    · have h2 : b.2 < c.2 := by
        unfold Collinear3 at hcab
        have : ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) = ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1) := by linarith
        nlinarith
      exact hkill_pos a b c ha hb hc habx hbcx h1 h2 hcab
    · have h1' : b.2 < a.2 := by omega
      have h2' : c.2 < b.2 := by
        unfold Collinear3 at hcab
        have : ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) = ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1) := by linarith
        nlinarith
      -- Apply `rot4 n` and reverse `(a, b, c) ↦ (rot4 c, rot4 b, rot4 a)`!
      have hrc := collinear3_comm13 (collinear3_rot4 hag.1 hbg.1 hcg.1 hcab)
      exact hkill_pos (rot4 n c) (rot4 n b) (rot4 n a) (hrot' c hc) (hrot' b hb) (hrot' a ha)
        (by simp [rot4]; omega) (by simp [rot4]; omega)
        (by simp [rot4]; omega) (by simp [rot4]; omega) hrc
  -- Sort `(p, q, r)` by `.1` (6 permutations):
  by_cases h1 : p.1 < q.1
  · by_cases h2 : q.1 < r.1
    · exact hkill_ordered p q r hp hq hr h1 h2 hne_y.1 hne_y.2.2 hcoll
    · by_cases h3 : p.1 < r.1
      · exact hkill_ordered p r q hp hr hq h3 (by omega) hne_y.2.1 hne_y.2.2.symm (collinear3_comm23 hcoll)
      · exact hkill_ordered r p q hr hp hq (by omega) h1 hne_y.2.1.symm hne_y.1 (collinear3_comm12 (collinear3_comm23 hcoll))
  · by_cases h2 : p.1 < r.1
    · exact hkill_ordered q p r hq hp hr (by omega) h2 hne_y.1.symm hne_y.2.1 (collinear3_comm12 hcoll)
    · by_cases h3 : q.1 < r.1
      · exact hkill_ordered q r p hq hr hp h3 (by omega) hne_y.2.2 hne_y.2.1.symm (collinear3_comm23 (collinear3_comm12 hcoll))
      · exact hkill_ordered r q p hr hq hp (by omega) (by omega) hne_y.2.2.symm hne_y.1.symm (collinear3_comm13 hcoll)

/-! ### 5. Soundness wrapper for even `rot4` grids -/

private def checkRot4Grid (n : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
  Nat.beq pts.length (2 * n) &&
  Nat.ble pts.length 128 &&
  allInGrid n pts &&
  chainBool lexLt pts &&
  noThreeEqFst pts &&
  allRot4Closed n pts pts &&
  checkPosChunked n 12 pts

private lemma checkRot4Grid_sound {n : ℕ} {pts : List (ℕ × ℕ)} (h : checkRot4Grid n pts = true) :
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range n ×ˢ Finset.range n ∧ S.card = 2 * n ∧
      NoThreeCollinear S := by
  simp only [checkRot4Grid, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hlen, h128⟩, hgrid⟩, hlex⟩, hcol⟩, hrot⟩, hpos⟩
  refine ⟨pts.toFinset, ?_, ?_, rot4_noThreeCollinear h128 hgrid hlex hcol hrot hpos⟩
  · intro p hp
    rw [List.mem_toFinset] at hp
    have := allInGrid_sound hgrid p hp
    simp [Finset.mem_product, Finset.mem_range, this]
  · rw [List.toFinset_card_of_nodup (nodup_of_lexChain hlex), hlen]

/-! ### 6. Single-anchor normalized-slope checker & odd `rot4`-off-diag soundness -/

private def normVec (n d : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  if Nat.blt d q.1 then (q.1 - d, q.2 + n - d)
  else (d - q.1, d + n - q.2)

private def vecLe (n : ℕ) (v₁ v₂ : ℕ × ℕ) : Bool :=
  Nat.ble (v₁.2 * v₂.1 + n * v₁.1) (v₂.2 * v₁.1 + n * v₂.1)

private def vecLt (n : ℕ) (v₁ v₂ : ℕ × ℕ) : Bool :=
  Nat.blt (v₁.2 * v₂.1 + n * v₁.1) (v₂.2 * v₁.1 + n * v₂.1)

private lemma vecLt_trans (n : ℕ) :
    ∀ a b c, (0 < a.1) → (0 < b.1) → (0 < c.1) →
      vecLt n a b = true → vecLt n b c = true → vecLt n a c = true := by
  intro a b c _ hb _ hab hbc
  simp only [vecLt, Nat.blt_eq] at hab hbc ⊢
  nlinarith

private lemma vecLt_irrefl (n : ℕ) : ∀ a, (0 < a.1) → vecLt n a a = false := by
  intro a _
  rw [Bool.eq_false_iff]
  simp [vecLt, Nat.blt_eq]

private def countFstEq (d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | q :: qs => (if Nat.beq q.1 d then 1 else 0) + countFstEq d qs

private lemma countFstEq_le_one_sound {d : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, l.Nodup → countFstEq d l ≤ 1 →
      ∀ q ∈ l, ∀ r ∈ l, q ≠ r → q.1 = d → r.1 ≠ d
  | [], _, _, _, hq, _, _, _, _, _ => by cases hq
  | a :: rest, hnd, hcnt, q, hq, r, hr, hqr, hqd, hrd => by
    rw [List.nodup_cons] at hnd
    simp only [countFstEq] at hcnt
    have hcount_pos : ∀ {xs : List (ℕ × ℕ)} {x : ℕ × ℕ}, x ∈ xs → x.1 = d → 1 ≤ countFstEq d xs := by
      intro xs
      induction xs with
      | nil => intro _ hx; cases hx
      | cons b bs ih =>
        intro x hx hxd
        simp only [countFstEq]
        rcases List.mem_cons.mp hx with rfl | hbs
        · simp [hxd]
        · have := ih hbs hxd; omega
    rcases List.mem_cons.mp hq with rfl | hqr'
    · rcases List.mem_cons.mp hr with rfl | hrr'
      · exact absurd rfl hqr
      · have h1 : Nat.beq q.1 d = true := by rw [Nat.beq_eq]; exact hqd
        have h2 := hcount_pos hrr' hrd
        simp [h1] at hcnt; omega
    · rcases List.mem_cons.mp hr with rfl | hrr'
      · have h1 : Nat.beq r.1 d = true := by rw [Nat.beq_eq]; exact hrd
        have h2 := hcount_pos hqr' hqd
        simp [h1] at hcnt; omega
      · exact countFstEq_le_one_sound hnd.2 (by omega) q hqr' r hrr' hqr hqd hrd

private def isShallow (d : ℕ) (q : ℕ × ℕ) : Bool :=
  let dx := if Nat.blt d q.1 then q.1 - d else d - q.1
  let dy := if Nat.blt d q.2 then q.2 - d else d - q.2
  Nat.ble dy dx

private lemma isShallow_eq_of_collinear {d : ℕ} {q r : ℕ × ℕ}
    (hqd : q.1 ≠ d) (hrd : r.1 ≠ d) (hcoll : Collinear3 (d, d) q r) :
    isShallow d q = isShallow d r := by
  unfold Collinear3 at hcoll
  have hmul : ((q.1 : ℤ) - d) * ((r.2 : ℤ) - d) = ((q.2 : ℤ) - d) * ((r.1 : ℤ) - d) := by
    linarith
  have habs : |(q.1 : ℤ) - d| * |(r.2 : ℤ) - d| = |(q.2 : ℤ) - d| * |(r.1 : ℤ) - d| := by
    rw [← abs_mul, ← abs_mul, hmul]
  have hax : ∀ x : ℕ, ((if Nat.blt d x then x - d else d - x : ℕ) : ℤ) = |(x : ℤ) - d| := by
    intro x
    simp only [Nat.blt_eq]
    split_ifs with h
    · rw [abs_of_pos (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have hqx_pos : 0 < |(q.1 : ℤ) - d| := abs_pos.mpr (by omega)
  have hrx_pos : 0 < |(r.1 : ℤ) - d| := abs_pos.mpr (by omega)
  have hiff : |(q.2 : ℤ) - d| ≤ |(q.1 : ℤ) - d| ↔ |(r.2 : ℤ) - d| ≤ |(r.1 : ℤ) - d| := by
    constructor <;> intro h <;> nlinarith
  apply Bool.eq_iff_iff.mpr
  simp only [isShallow, Nat.ble_eq]
  constructor <;> intro h
  · have hq : |(q.2 : ℤ) - d| ≤ |(q.1 : ℤ) - d| := by rw [← hax q.2, ← hax q.1]; exact_mod_cast h
    have hr := hiff.mp hq
    rw [← hax r.2, ← hax r.1] at hr
    exact_mod_cast hr
  · have hr : |(r.2 : ℤ) - d| ≤ |(r.1 : ℤ) - d| := by rw [← hax r.2, ← hax r.1]; exact_mod_cast h
    have hq := hiff.mpr hr
    rw [← hax q.2, ← hax q.1] at hq
    exact_mod_cast hq

private def matchBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

private lemma matchBool_eq_true (a b : Bool) : matchBool a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private def mapNonVert (n d : ℕ) (wantShallow : Bool) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | q :: qs =>
    if Nat.beq q.1 d || !(matchBool (isShallow d q) wantShallow) then
      mapNonVert n d wantShallow qs
    else
      normVec n d q :: mapNonVert n d wantShallow qs

private lemma mapNonVert_length_le (n d : ℕ) (ws : Bool) :
    ∀ qs : List (ℕ × ℕ), (mapNonVert n d ws qs).length ≤ qs.length
  | [] => le_rfl
  | q :: qs => by
    have ih := mapNonVert_length_le n d ws qs
    simp only [mapNonVert]
    split_ifs <;> simp <;> omega

private lemma mem_mapNonVert {n d : ℕ} {ws : Bool} {q : ℕ × ℕ} :
    ∀ {l : List (ℕ × ℕ)}, q ∈ l → q.1 ≠ d → isShallow d q = ws →
      normVec n d q ∈ mapNonVert n d ws l
  | [], hq, _, _ => by cases hq
  | a :: rest, hq, hqd, hws => by
    simp only [mapNonVert]
    rcases List.mem_cons.mp hq with rfl | hrest
    · have h1 : Nat.beq q.1 d = false := by
        rw [Bool.eq_false_iff]; simp [Nat.beq_eq, hqd]
      have h2 : matchBool (isShallow d q) ws = true := (matchBool_eq_true _ _).mpr hws
      simp [h1, h2]
    · split_ifs
      · exact mem_mapNonVert hrest hqd hws
      · exact List.mem_cons_of_mem _ (mem_mapNonVert hrest hqd hws)

private lemma mapNonVert_pos {n d : ℕ} {ws : Bool} :
    ∀ {l : List (ℕ × ℕ)} {v : ℕ × ℕ}, v ∈ mapNonVert n d ws l → 0 < v.1
  | [], _, hv => by cases hv
  | a :: rest, v, hv => by
    simp only [mapNonVert] at hv
    split_ifs at hv with ha
    · exact mapNonVert_pos hv
    · rcases List.mem_cons.mp hv with rfl | hrest
      · simp only [Bool.or_eq_true, Nat.beq_eq, not_or] at ha
        simp only [normVec, Nat.blt_eq]
        split_ifs <;> omega
      · exact mapNonVert_pos hrest

private lemma mapNonVert_inj_of_nodup {n d : ℕ} {ws : Bool} :
    ∀ {l : List (ℕ × ℕ)}, l.Nodup → (mapNonVert n d ws l).Nodup →
      ∀ q ∈ l, ∀ r ∈ l, q ≠ r → q.1 ≠ d → r.1 ≠ d →
        isShallow d q = ws → isShallow d r = ws → normVec n d q ≠ normVec n d r
  | [], _, _, _, hq, _, _, _, _, _, _, _ => by cases hq
  | a :: rest, hnd, hnd_map, q, hq, r, hr, hqr, hqd, hrd, hqws, hrws => by
    rw [List.nodup_cons] at hnd
    simp only [mapNonVert] at hnd_map
    by_cases had : (Nat.beq a.1 d || !(matchBool (isShallow d a) ws)) = true
    · rw [if_pos had] at hnd_map
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        matchBool_eq_true, Nat.beq_eq] at had
      rcases List.mem_cons.mp hq with rfl | hqt
      · rcases had with h1 | h2
        · exact absurd h1 hqd
        · exact absurd hqws h2
      · rcases List.mem_cons.mp hr with rfl | hrt
        · rcases had with h1 | h2
          · exact absurd h1 hrd
          · exact absurd hrws h2
        · exact mapNonVert_inj_of_nodup hnd.2 hnd_map q hqt r hrt hqr hqd hrd hqws hrws
    · rw [if_neg had] at hnd_map
      rw [List.nodup_cons] at hnd_map
      rcases List.mem_cons.mp hq with rfl | hqt
      · rcases List.mem_cons.mp hr with rfl | hrt
        · exact absurd rfl hqr
        · intro heq
          apply hnd_map.1
          rw [heq]
          exact mem_mapNonVert hrt hrd hrws
      · rcases List.mem_cons.mp hr with rfl | hrt
        · intro heq
          apply hnd_map.1
          rw [← heq]
          exact mem_mapNonVert hqt hqd hqws
        · exact mapNonVert_inj_of_nodup hnd.2 hnd_map.2 q hqt r hrt hqr hqd hrd hqws hrws

private lemma checkAnchorDiag_bucket {n d : ℕ} {ws : Bool} {l : List (ℕ × ℕ)}
    (hlen : l.length ≤ 128) (hnd : l.Nodup)
    (hgrid : ∀ q ∈ l, q.1 < n ∧ q.2 < n)
    (hch : chainBool (vecLt n) (fastSort7 (vecLe n) (mapNonVert n d ws l)) = true) :
    ∀ q ∈ l, ∀ r ∈ l, q ≠ r → q.1 ≠ d → r.1 ≠ d →
      isShallow d q = ws → isShallow d r = ws → ¬ Collinear3 (d, d) q r := by
  have hP : ∀ v ∈ mapNonVert n d ws l, 0 < v.1 := fun _ hv => mapNonVert_pos hv
  have hperm := fastSort7_perm (vecLe n) ((mapNonVert_length_le n d ws l).trans hlen)
  have hpw := pairwise_rel_of_chainBool_perm (vecLt_trans n) (vecLt_irrefl n) hP hperm hch
  have hnd_sorted : (fastSort7 (vecLe n) (mapNonVert n d ws l)).Nodup := by
    have hP' : ∀ v ∈ fastSort7 (vecLe n) (mapNonVert n d ws l), 0 < v.1 :=
      fun v hv => hP v (hperm.symm.subset hv)
    exact (chainBool_pairwise_pred (vecLt_trans n) hP' hch).imp fun {a b} hab heq => by
      subst heq
      simp [vecLt, Nat.blt_eq] at hab
  have hnd_map : (mapNonVert n d ws l).Nodup := (hperm.nodup_iff).mpr hnd_sorted
  intro q hq r hr hqr hqd hrd hqws hrws hcoll
  have hmq := mem_mapNonVert (n := n) hq hqd hqws
  have hmr := mem_mapNonVert (n := n) hr hrd hrws
  have hne := mapNonVert_inj_of_nodup hnd hnd_map q hq r hr hqr hqd hrd hqws hrws
  have hord := hpw _ hmq _ hmr hne
  have hqg := hgrid q hq; have hrg := hgrid r hr
  have hnv : ∀ x : ℕ × ℕ, x.1 < n → x.2 < n → x.1 ≠ d →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
        ((normVec n d x).1 : ℤ) = s * ((x.1 : ℤ) - d) ∧
        ((normVec n d x).2 : ℤ) - n = s * ((x.2 : ℤ) - d) := by
    intro x hx1 hx2 hxd
    simp only [normVec, Nat.blt_eq]
    split_ifs with hlt
    · exact ⟨1, Or.inl rfl, by omega, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega, by omega⟩
  rcases hnv q hqg.1 hqg.2 hqd with ⟨sq, _, hq1, hq2⟩
  rcases hnv r hrg.1 hrg.2 hrd with ⟨sr, _, hr1, hr2⟩
  unfold Collinear3 at hcoll
  have hz_eq : ((normVec n d q).2 : ℤ) * (normVec n d r).1 + (n : ℤ) * (normVec n d q).1 =
      ((normVec n d r).2 : ℤ) * (normVec n d q).1 + (n : ℤ) * (normVec n d r).1 := by
    have hprod : (((normVec n d q).2 : ℤ) - n) * (normVec n d r).1 =
        (((normVec n d r).2 : ℤ) - n) * (normVec n d q).1 := by
      rw [hq1, hq2, hr1, hr2]
      linear_combination -sq * sr * hcoll
    linarith
  have hnat_eq : (normVec n d q).2 * (normVec n d r).1 + n * (normVec n d q).1 =
      (normVec n d r).2 * (normVec n d q).1 + n * (normVec n d r).1 := by
    exact Int.ofNat.inj (by push_cast; exact hz_eq)
  rcases hord with hlt | hlt <;> simp only [vecLt, Nat.blt_eq] at hlt <;> omega

private lemma checkAnchorDiag_sound {n d : ℕ} {l : List (ℕ × ℕ)}
    (hlen : l.length ≤ 128) (hnd : l.Nodup)
    (hd₁_not_l : (d, d) ∉ l)
    (hgrid : ∀ q ∈ l, q.1 < n ∧ q.2 < n)
    (hvert : countFstEq d l ≤ 1)
    (hchT : chainBool (vecLt n) (fastSort7 (vecLe n) (mapNonVert n d true l)) = true)
    (hchF : chainBool (vecLt n) (fastSort7 (vecLe n) (mapNonVert n d false l)) = true) :
    ∀ q ∈ l, ∀ r ∈ l, q ≠ r → ¬ Collinear3 (d, d) q r := by
  intro q hq r hr hqr hcoll
  by_cases hqd : q.1 = d
  · have hrd : r.1 ≠ d := countFstEq_le_one_sound hnd hvert q hq r hr hqr hqd
    unfold Collinear3 at hcoll
    have h1 : (q.1 : ℤ) - d = 0 := by omega
    rw [h1, zero_mul, zero_sub, neg_eq_zero] at hcoll
    rcases mul_eq_zero.mp hcoll with hy | hx
    · exact hd₁_not_l (by rwa [show (d, d) = q from Prod.ext hqd.symm (by omega)])
    · exact hrd (by omega)
  · by_cases hrd : r.1 = d
    · unfold Collinear3 at hcoll
      have h1 : (r.1 : ℤ) - d = 0 := by omega
      rw [h1, mul_zero, sub_zero] at hcoll
      rcases mul_eq_zero.mp hcoll with hx | hy
      · exact hqd (by omega)
      · exact hd₁_not_l (by rwa [show (d, d) = r from Prod.ext hrd.symm (by omega)])
    · have hsh := isShallow_eq_of_collinear hqd hrd hcoll
      cases hqsh : isShallow d q
      · exact checkAnchorDiag_bucket hlen hnd hgrid hchF q hq r hr hqr hqd hrd hqsh
          (hsh.symm.trans hqsh) hcoll
      · exact checkAnchorDiag_bucket hlen hnd hgrid hchT q hq r hr hqr hqd hrd hqsh
          (hsh.symm.trans hqsh) hcoll

private def notMemDiag (n d : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: rest =>
    if (Nat.beq p.1 d && Nat.beq p.2 d) ||
       (Nat.beq p.1 (n - 1 - d) && Nat.beq p.2 (n - 1 - d)) then false
    else notMemDiag n d rest

private lemma notMemDiag_sound {n d : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, notMemDiag n d l = true →
      (d, d) ∉ l ∧ (n - 1 - d, n - 1 - d) ∉ l
  | [], _ => ⟨by simp, by simp⟩
  | p :: rest, h => by
    simp only [notMemDiag] at h
    split_ifs at h with hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, not_or, not_and] at hp
    have hrec := notMemDiag_sound h
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · rw [← h1] at hp; exact hp.1 rfl rfl
      · exact hrec.1 h2
    · intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · rw [← h1] at hp; exact hp.2 rfl rfl
      · exact hrec.2 h2

private def checkOddRot4Grid (n d : ℕ) (off : List (ℕ × ℕ)) : Bool :=
  Nat.ble 2 n &&
  Nat.blt (2 * d + 1) n &&
  Nat.beq off.length (2 * n - 2) &&
  Nat.ble (off.length + 1) 128 &&
  allInGrid n off &&
  chainBool lexLt off &&
  noThreeEqFst off &&
  allRot4Closed n off off &&
  checkPosChunked n 12 off &&
  notMemDiag n d off &&
  Nat.ble (countFstEq d ((n - 1 - d, n - 1 - d) :: off)) 1 &&
  chainBool (vecLt n) (fastSort7 (vecLe n) (mapNonVert n d true ((n - 1 - d, n - 1 - d) :: off))) &&
  chainBool (vecLt n) (fastSort7 (vecLe n) (mapNonVert n d false ((n - 1 - d, n - 1 - d) :: off)))

private lemma checkOddRot4Grid_sound {n d : ℕ} {off : List (ℕ × ℕ)}
    (h : checkOddRot4Grid n d off = true) :
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range n ×ˢ Finset.range n ∧ S.card = 2 * n ∧
      NoThreeCollinear S := by
  simp only [checkOddRot4Grid, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn2, hd2⟩, hlen⟩, h128⟩, hgrid⟩, hlex⟩, hcol⟩, hrot⟩, hpos⟩, hnd_diag⟩, hvert⟩, hchT⟩, hchF⟩
  let d₁ : ℕ × ℕ := (d, d)
  let d₂ : ℕ × ℕ := (n - 1 - d, n - 1 - d)
  have hd_lt : d < n := by omega
  have hd₂_lt : n - 1 - d < n := by omega
  have hd_ne : d₁ ≠ d₂ := fun heq => by simp [d₁, d₂] at heq; omega
  have ⟨hd₁_not, hd₂_not⟩ := notMemDiag_sound hnd_diag
  have hoff_nd : off.Nodup := nodup_of_lexChain hlex
  have hl_nd : (d₂ :: off).Nodup := List.nodup_cons.mpr ⟨hd₂_not, hoff_nd⟩
  have hoff_grid := allInGrid_sound hgrid
  have hl_grid : ∀ q ∈ d₂ :: off, q.1 < n ∧ q.2 < n := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ho
    · exact ⟨hd₂_lt, hd₂_lt⟩
    · exact hoff_grid q ho
  -- Note: `checkAnchorDiag_sound` needed `(d, d) ∉ d₂ :: off` for the vertical branch (`q.2 = d`)!
  -- Wait: let's handle vertical branch directly cleanly inside `checkAnchorDiag_sound` above —
  -- actually we can pass `hd₁_not_l : (d, d) ∉ l`! Let's check below!
  let S : Finset (ℕ × ℕ) := insert d₁ (insert d₂ off.toFinset)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro p hp
    simp only [S, Finset.mem_insert, List.mem_toFinset] at hp
    rcases hp with rfl | rfl | ho
    · simp [d₁, Finset.mem_product, Finset.mem_range, hd_lt]
    · simp [d₂, Finset.mem_product, Finset.mem_range, hd₂_lt]
    · have := hoff_grid p ho; simp [Finset.mem_product, Finset.mem_range, this]
  · have h1 : d₁ ∉ insert d₂ off.toFinset := by
      simp [d₁, hd_ne, hd₁_not]
    have h2 : d₂ ∉ off.toFinset := by simp [d₂, hd₂_not]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      List.toFinset_card_of_nodup hoff_nd, hlen]
    omega
  · have hoff_no3 : NoThreeCollinear off.toFinset :=
      rot4_noThreeCollinear (by omega) hgrid hlex hcol hrot hpos
    have hrot2_S : ∀ p ∈ S, rot2 n p ∈ S := by
      intro p hp
      simp only [S, Finset.mem_insert, List.mem_toFinset] at hp ⊢
      rcases hp with rfl | rfl | ho
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (by simp [rot2, d₁, d₂]; omega)
      · right; right
        have hpg := hoff_grid p ho
        rw [← rot4_rot4 hpg.1 hpg.2]
        exact allRot4Closed_sound hrot _ (allRot4Closed_sound hrot p ho)
    have hS_grid : ∀ p ∈ S, p.1 < n ∧ p.2 < n := by
      intro p hp
      simp only [S, Finset.mem_insert, List.mem_toFinset] at hp
      rcases hp with rfl | rfl | ho
      · exact ⟨hd_lt, hd_lt⟩
      · exact ⟨hd₂_lt, hd₂_lt⟩
      · exact hoff_grid p ho
    have hd₁_not_l : (d, d) ∉ d₂ :: off := by
      simp [d₁, d₂] at hd_ne ⊢
      exact ⟨hd_ne, hd₁_not⟩
    have hdiag_no3 : ∀ q ∈ d₂ :: off, ∀ r ∈ d₂ :: off, q ≠ r → ¬ Collinear3 d₁ q r :=
      checkAnchorDiag_sound (by simpa using h128) hl_nd hd₁_not_l hl_grid hvert hchT hchF
    have hno_d1 : ∀ q ∈ S, ∀ r ∈ S, d₁ ≠ q → d₁ ≠ r → q ≠ r → ¬ Collinear3 d₁ q r := by
      intro q hq r hr h1q h1r hqr
      have hq' : q ∈ d₂ :: off := by
        simp only [S, Finset.mem_insert, List.mem_toFinset] at hq
        rcases hq with rfl | rfl | ho
        · exact absurd rfl h1q
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ho
      have hr' : r ∈ d₂ :: off := by
        simp only [S, Finset.mem_insert, List.mem_toFinset] at hr
        rcases hr with rfl | rfl | ho
        · exact absurd rfl h1r
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ho
      exact hdiag_no3 q hq' r hr' hqr
    intro p hp q hq r hr hpq hpr hqr hcoll
    by_cases hp1 : p = d₁
    · subst hp1; exact hno_d1 q hq r hr hpq hpr hqr hcoll
    · by_cases hq1 : q = d₁
      · subst hq1; exact hno_d1 p hp r hr hpq.symm hqr hpr (collinear3_comm12 hcoll)
      · by_cases hr1 : r = d₁
        · subst hr1; exact hno_d1 q hq p hp hqr.symm hpr.symm hpq.symm (collinear3_comm13 hcoll)
        · by_cases hp2 : p = d₂
          · subst hp2
            have hpg := hS_grid d₂ hp; have hqg := hS_grid q hq; have hrg := hS_grid r hr
            have hrc := collinear3_rot2 hpg.1 hpg.2 hqg.1 hqg.2 hrg.1 hrg.2 hcoll
            have hrp : rot2 n d₂ = d₁ := by simp [rot2, d₁, d₂]; omega
            rw [hrp] at hrc
            exact hno_d1 (rot2 n q) (hrot2_S q hq) (rot2 n r) (hrot2_S r hr)
              (fun h => hpq (rot2_inj hpg.1 hpg.2 hqg.1 hqg.2 (hrp.trans h)))
              (fun h => hpr (rot2_inj hpg.1 hpg.2 hrg.1 hrg.2 (hrp.trans h)))
              (fun h => hqr (rot2_inj hqg.1 hqg.2 hrg.1 hrg.2 h)) hrc
          · by_cases hq2 : q = d₂
            · subst hq2
              have hpg := hS_grid p hp; have hqg := hS_grid d₂ hq; have hrg := hS_grid r hr
              have hrc := collinear3_comm12 (collinear3_rot2 hpg.1 hpg.2 hqg.1 hqg.2 hrg.1 hrg.2 hcoll)
              have hrq : rot2 n d₂ = d₁ := by simp [rot2, d₁, d₂]; omega
              rw [hrq] at hrc
              exact hno_d1 (rot2 n p) (hrot2_S p hp) (rot2 n r) (hrot2_S r hr)
                (fun h => hpq.symm (rot2_inj hqg.1 hqg.2 hpg.1 hpg.2 (hrq.trans h)))
                (fun h => hqr (rot2_inj hqg.1 hqg.2 hrg.1 hrg.2 (hrq.trans h)))
                (fun h => hpr (rot2_inj hpg.1 hpg.2 hrg.1 hrg.2 h)) hrc
            · by_cases hr2 : r = d₂
              · subst hr2
                have hpg := hS_grid p hp; have hqg := hS_grid q hq; have hrg := hS_grid d₂ hr
                have hrc := collinear3_comm13 (collinear3_rot2 hpg.1 hpg.2 hqg.1 hqg.2 hrg.1 hrg.2 hcoll)
                have hrr : rot2 n d₂ = d₁ := by simp [rot2, d₁, d₂]; omega
                rw [hrr] at hrc
                exact hno_d1 (rot2 n q) (hrot2_S q hq) (rot2 n p) (hrot2_S p hp)
                  (fun h => hqr.symm (rot2_inj hrg.1 hrg.2 hqg.1 hqg.2 (hrr.trans h)))
                  (fun h => hpr.symm (rot2_inj hrg.1 hrg.2 hpg.1 hpg.2 (hrr.trans h)))
                  (fun h => hpq.symm (rot2_inj hqg.1 hqg.2 hpg.1 hpg.2 h)) hrc
              · have hp' : p ∈ off.toFinset := by
                  simp only [S, Finset.mem_insert] at hp
                  rcases hp with rfl | rfl | ho
                  · exact absurd rfl hp1
                  · exact absurd rfl hp2
                  · exact ho
                have hq' : q ∈ off.toFinset := by
                  simp only [S, Finset.mem_insert] at hq
                  rcases hq with rfl | rfl | ho
                  · exact absurd rfl hq1
                  · exact absurd rfl hq2
                  · exact ho
                have hr' : r ∈ off.toFinset := by
                  simp only [S, Finset.mem_insert] at hr
                  rcases hr with rfl | rfl | ho
                  · exact absurd rfl hr1
                  · exact absurd rfl hr2
                  · exact ho
                exact hoff_no3 p hp' q hq' r hr' hpq hpr hqr hcoll

/-! ### 7. Direct triple checker for the 5 tiny odd grids (`n ∈ {5, 7, 11, 13, 15}`) -/

private def nonCollinearBool (p q r : ℕ × ℕ) : Bool :=
  !(Nat.beq (q.1 * r.2 + p.1 * q.2 + r.1 * p.2) (p.1 * r.2 + q.1 * p.2 + r.1 * q.2))

private lemma nonCollinearBool_sound {p q r : ℕ × ℕ} (h : nonCollinearBool p q r = true) :
    ¬ Collinear3 p q r := by
  simp only [nonCollinearBool, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq] at h
  intro hc
  unfold Collinear3 at hc
  apply h
  have hz : ((q.1 * r.2 + p.1 * q.2 + r.1 * p.2 : ℕ) : ℤ) =
      ((p.1 * r.2 + q.1 * p.2 + r.1 * q.2 : ℕ) : ℤ) := by
    push_cast; linear_combination hc
  exact_mod_cast hz

private def checkWith2 (p q : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | r :: rs => if nonCollinearBool p q r then checkWith2 p q rs else false

private lemma checkWith2_sound {p q : ℕ × ℕ} :
    ∀ {rs : List (ℕ × ℕ)}, checkWith2 p q rs = true → ∀ r ∈ rs, ¬ Collinear3 p q r
  | [], _, _, hr => by cases hr
  | a :: rs, h, r, hr => by
    simp only [checkWith2] at h
    split_ifs at h with ha
    rcases List.mem_cons.mp hr with rfl | hrest
    · exact nonCollinearBool_sound ha
    · exact checkWith2_sound h r hrest

private def checkWith1 (p : ℕ × ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | q :: qs => if checkWith2 p q qs then checkWith1 p qs else false

private lemma checkWith1_sound {p : ℕ × ℕ} :
    ∀ {qs : List (ℕ × ℕ)}, qs.Nodup → checkWith1 p qs = true →
      ∀ q ∈ qs, ∀ r ∈ qs, q ≠ r → ¬ Collinear3 p q r
  | [], _, _, _, hq, _, _, _ => by cases hq
  | a :: qs, hnd, h, q, hq, r, hr, hqr => by
    rw [List.nodup_cons] at hnd
    simp only [checkWith1] at h
    split_ifs at h with ha
    rcases List.mem_cons.mp hq with rfl | hqt
    · rcases List.mem_cons.mp hr with rfl | hrt
      · exact absurd rfl hqr
      · exact checkWith2_sound ha r hrt
    · rcases List.mem_cons.mp hr with rfl | hrt
      · exact fun hc => checkWith2_sound ha q hqt (collinear3_comm23 hc)
      · exact checkWith1_sound hnd.2 h q hqt r hrt hqr

private def checkTriples : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: ps => if checkWith1 p ps then checkTriples ps else false

private lemma checkTriples_sound :
    ∀ {pts : List (ℕ × ℕ)}, pts.Nodup → checkTriples pts = true →
      NoThreeCollinear pts.toFinset
  | [], _, _, _, hp, _, _, _, _, _, _, _ => by simp at hp
  | a :: ps, hnd, h, p, hp, q, hq, r, hr, hpq, hpr, hqr => by
    rw [List.nodup_cons] at hnd
    simp only [checkTriples] at h
    split_ifs at h with ha
    rw [List.mem_toFinset] at hp hq hr
    rcases List.mem_cons.mp hp with rfl | hpt
    · rcases List.mem_cons.mp hq with rfl | hqt
      · exact absurd rfl hpq
      · rcases List.mem_cons.mp hr with rfl | hrt
        · exact absurd rfl hpr
        · exact checkWith1_sound hnd.2 ha q hqt r hrt hqr
    · rcases List.mem_cons.mp hq with rfl | hqt
      · rcases List.mem_cons.mp hr with rfl | hrt
        · exact absurd rfl hqr
        · exact fun hc => checkWith1_sound hnd.2 ha p hpt r hrt hpr (collinear3_comm12 hc)
      · rcases List.mem_cons.mp hr with rfl | hrt
        · exact fun hc => checkWith1_sound hnd.2 ha q hqt p hpt hpq.symm (collinear3_comm13 hc)
        · exact checkTriples_sound hnd.2 h p (List.mem_toFinset.mpr hpt)
            q (List.mem_toFinset.mpr hqt) r (List.mem_toFinset.mpr hrt) hpq hpr hqr

private def checkGeneralGrid (n : ℕ) (pts : List (ℕ × ℕ)) : Bool :=
  Nat.beq pts.length (2 * n) &&
  allInGrid n pts &&
  chainBool lexLt pts &&
  checkTriples pts

private lemma checkGeneralGrid_sound {n : ℕ} {pts : List (ℕ × ℕ)} (h : checkGeneralGrid n pts = true) :
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range n ×ˢ Finset.range n ∧ S.card = 2 * n ∧
      NoThreeCollinear S := by
  simp only [checkGeneralGrid, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨hlen, hgrid⟩, hlex⟩, htri⟩
  have hnd := nodup_of_lexChain hlex
  refine ⟨pts.toFinset, ?_, ?_, checkTriples_sound hnd htri⟩
  · intro p hp
    rw [List.mem_toFinset] at hp
    have := allInGrid_sound hgrid p hp
    simp [Finset.mem_product, Finset.mem_range, this]
  · rw [List.toFinset_card_of_nodup hnd, hlen]

/-! ### 8. Certified grid configurations for `2 ≤ n ≤ 60` -/

private def pts_2 : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 0), (1, 1)]

private lemma ok_2 : checkRot4Grid 2 pts_2 = true := rfl

private def off_3 : List (ℕ × ℕ) :=
  [(0, 1), (1, 0), (1, 2), (2, 1)]

private lemma ok_3 : checkOddRot4Grid 3 0 off_3 = true := rfl

private def pts_4 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 0), (1, 3), (2, 0), (2, 3), (3, 1), (3, 2)]

private lemma ok_4 : checkRot4Grid 4 pts_4 = true := rfl

private def pts_5 : List (ℕ × ℕ) :=
  [(0, 0), (0, 2), (1, 2), (1, 4), (2, 0), (2, 1), (3, 3), (3, 4), (4, 1), (4, 3)]

private lemma ok_5 : checkGeneralGrid 5 pts_5 = true := rfl

private def pts_6 : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (1, 2), (1, 5), (2, 0), (2, 4), (3, 1), (3, 5), (4, 0), (4, 3), (5, 2), (5, 4)]

private lemma ok_6 : checkRot4Grid 6 pts_6 = true := rfl

private def pts_7 : List (ℕ × ℕ) :=
  [(0, 1), (0, 3), (1, 0), (1, 5), (2, 3), (2, 5), (3, 0), (3, 2), (4, 4), (4, 6), (5, 1), (5, 2), (6, 4), (6, 6)]

private lemma ok_7 : checkGeneralGrid 7 pts_7 = true := rfl

private def pts_8 : List (ℕ × ℕ) :=
  [(0, 2), (0, 4), (1, 2), (1, 3), (2, 6), (2, 7), (3, 0), (3, 6), (4, 1), (4, 7), (5, 0), (5, 1), (6, 4), (6, 5), (7, 3), (7, 5)]

private lemma ok_8 : checkRot4Grid 8 pts_8 = true := rfl

private def off_9 : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (1, 6), (2, 1), (2, 3), (3, 6), (3, 8), (4, 0), (4, 8), (5, 0), (5, 2), (6, 5), (6, 7), (7, 2), (8, 4), (8, 5)]

private lemma ok_9 : checkOddRot4Grid 9 1 off_9 = true := rfl

private def pts_10 : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (1, 2), (1, 7), (2, 1), (2, 8), (3, 3), (3, 6), (4, 0), (4, 9), (5, 0), (5, 9), (6, 3), (6, 6), (7, 1), (7, 8), (8, 2), (8, 7), (9, 4), (9, 5)]

private lemma ok_10 : checkRot4Grid 10 pts_10 = true := rfl

private def pts_11 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (1, 0), (1, 6), (2, 0), (2, 2), (3, 6), (3, 7), (4, 4), (4, 7), (5, 9), (5, 10), (6, 1), (6, 3), (7, 3), (7, 4), (8, 9), (8, 10), (9, 5), (9, 8)]
  ++ [(10, 5), (10, 8)]

private lemma ok_11 : checkGeneralGrid 11 pts_11 = true := rfl

private def pts_12 : List (ℕ × ℕ) :=
  [(0, 3), (0, 9), (1, 1), (1, 10), (2, 0), (2, 5), (3, 7), (3, 11), (4, 3), (4, 5), (5, 7), (5, 9), (6, 2), (6, 4), (7, 6), (7, 8), (8, 0), (8, 4), (9, 6), (9, 11)]
  ++ [(10, 1), (10, 10), (11, 2), (11, 8)]

private lemma ok_12 : checkRot4Grid 12 pts_12 = true := rfl

private def pts_13 : List (ℕ × ℕ) :=
  [(0, 4), (0, 6), (1, 1), (1, 9), (2, 5), (2, 9), (3, 10), (3, 11), (4, 0), (4, 5), (5, 2), (5, 4), (6, 0), (6, 12), (7, 8), (7, 10), (8, 7), (8, 12), (9, 1), (9, 2)]
  ++ [(10, 3), (10, 7), (11, 3), (11, 11), (12, 6), (12, 8)]

private lemma ok_13 : checkGeneralGrid 13 pts_13 = true := rfl

private def pts_14 : List (ℕ × ℕ) :=
  [(0, 4), (0, 8), (1, 8), (1, 10), (2, 3), (2, 4), (3, 1), (3, 11), (4, 11), (4, 13), (5, 0), (5, 1), (6, 6), (6, 7), (7, 6), (7, 7), (8, 12), (8, 13), (9, 0), (9, 2)]
  ++ [(10, 2), (10, 12), (11, 9), (11, 10), (12, 3), (12, 5), (13, 5), (13, 9)]

private lemma ok_14 : checkRot4Grid 14 pts_14 = true := rfl

private def pts_15 : List (ℕ × ℕ) :=
  [(0, 3), (0, 9), (1, 7), (1, 12), (2, 4), (2, 13), (3, 0), (3, 8), (4, 2), (4, 8), (5, 5), (5, 14), (6, 10), (6, 11), (7, 1), (7, 13), (8, 3), (8, 4), (9, 0), (9, 9)]
  ++ [(10, 6), (10, 12), (11, 6), (11, 14), (12, 1), (12, 10), (13, 2), (13, 7), (14, 5), (14, 11)]

private lemma ok_15 : checkGeneralGrid 15 pts_15 = true := rfl

private def pts_16 : List (ℕ × ℕ) :=
  [(0, 11), (0, 12), (1, 3), (1, 6), (2, 5), (2, 7), (3, 0), (3, 14), (4, 0), (4, 10), (5, 4), (5, 13), (6, 7), (6, 14), (7, 9), (7, 13), (8, 2), (8, 6), (9, 1), (9, 8)]
  ++ [(10, 2), (10, 11), (11, 5), (11, 15), (12, 1), (12, 15), (13, 8), (13, 10), (14, 9), (14, 12), (15, 3), (15, 4)]

private lemma ok_16 : checkRot4Grid 16 pts_16 = true := rfl

private def off_17 : List (ℕ × ℕ) :=
  [(0, 10), (0, 13), (1, 7), (2, 5), (2, 7), (3, 0), (3, 12), (4, 3), (4, 5), (5, 12), (5, 14), (6, 0), (6, 8), (7, 14), (7, 15), (8, 6), (8, 10), (9, 1), (9, 2), (10, 8)]
  ++ [(10, 16), (11, 2), (11, 4), (12, 11), (12, 13), (13, 4), (13, 16), (14, 9), (14, 11), (15, 9), (16, 3), (16, 6)]

private lemma ok_17 : checkOddRot4Grid 17 1 off_17 = true := rfl

private def pts_18 : List (ℕ × ℕ) :=
  [(0, 6), (0, 10), (1, 12), (1, 13), (2, 6), (2, 8), (3, 12), (3, 13), (4, 1), (4, 3), (5, 1), (5, 3), (6, 15), (6, 17), (7, 0), (7, 8), (8, 10), (8, 15), (9, 2), (9, 7)]
  ++ [(10, 9), (10, 17), (11, 0), (11, 2), (12, 14), (12, 16), (13, 14), (13, 16), (14, 4), (14, 5), (15, 9), (15, 11), (16, 4), (16, 5), (17, 7), (17, 11)]

private lemma ok_18 : checkRot4Grid 18 pts_18 = true := rfl

private def off_19 : List (ℕ × ℕ) :=
  [(0, 5), (0, 8), (1, 11), (1, 14), (2, 8), (3, 4), (3, 6), (4, 1), (4, 15), (5, 6), (5, 18), (6, 13), (6, 15), (7, 1), (7, 9), (8, 16), (8, 18), (9, 7), (9, 11), (10, 0)]
  ++ [(10, 2), (11, 9), (11, 17), (12, 3), (12, 5), (13, 0), (13, 12), (14, 3), (14, 17), (15, 12), (15, 14), (16, 10), (17, 4), (17, 7), (18, 10), (18, 13)]

private lemma ok_19 : checkOddRot4Grid 19 2 off_19 = true := rfl

private def pts_20 : List (ℕ × ℕ) :=
  [(0, 5), (0, 11), (1, 3), (1, 12), (2, 2), (2, 17), (3, 4), (3, 18), (4, 8), (4, 16), (5, 13), (5, 19), (6, 5), (6, 9), (7, 1), (7, 9), (8, 0), (8, 15), (9, 12), (9, 13)]
  ++ [(10, 6), (10, 7), (11, 4), (11, 19), (12, 10), (12, 18), (13, 10), (13, 14), (14, 0), (14, 6), (15, 3), (15, 11), (16, 1), (16, 15), (17, 2), (17, 17), (18, 7), (18, 16), (19, 8), (19, 14)]

private lemma ok_20 : checkRot4Grid 20 pts_20 = true := rfl

private def off_21 : List (ℕ × ℕ) :=
  [(0, 5), (0, 12), (1, 11), (1, 13), (2, 5), (2, 12), (3, 16), (4, 3), (4, 9), (5, 18), (5, 20), (6, 7), (6, 10), (7, 1), (7, 14), (8, 0), (8, 2), (9, 1), (9, 16), (10, 6)]
  ++ [(10, 14), (11, 4), (11, 19), (12, 18), (12, 20), (13, 6), (13, 19), (14, 10), (14, 13), (15, 0), (15, 2), (16, 11), (16, 17), (17, 4), (18, 8), (18, 15), (19, 7), (19, 9), (20, 8), (20, 15)]

private lemma ok_21 : checkOddRot4Grid 21 3 off_21 = true := rfl

private def pts_22 : List (ℕ × ℕ) :=
  [(0, 13), (0, 15), (1, 8), (1, 9), (2, 15), (2, 17), (3, 7), (3, 9), (4, 2), (4, 16), (5, 4), (5, 7), (6, 0), (6, 2), (7, 16), (7, 18), (8, 0), (8, 20), (9, 18), (9, 20)]
  ++ [(10, 10), (10, 11), (11, 10), (11, 11), (12, 1), (12, 3), (13, 1), (13, 21), (14, 3), (14, 5), (15, 19), (15, 21), (16, 14), (16, 17), (17, 5), (17, 19), (18, 12), (18, 14), (19, 4), (19, 6)]
  ++ [(20, 12), (20, 13), (21, 6), (21, 8)]

private lemma ok_22 : checkRot4Grid 22 pts_22 = true := rfl

private def off_23 : List (ℕ × ℕ) :=
  [(0, 5), (0, 10), (1, 14), (2, 10), (2, 14), (3, 4), (3, 5), (4, 9), (4, 19), (5, 19), (5, 22), (6, 7), (6, 9), (7, 11), (7, 16), (8, 1), (8, 2), (9, 16), (9, 18), (10, 20)]
  ++ [(10, 22), (11, 7), (11, 15), (12, 0), (12, 2), (13, 4), (13, 6), (14, 20), (14, 21), (15, 6), (15, 11), (16, 13), (16, 15), (17, 0), (17, 3), (18, 3), (18, 13), (19, 17), (19, 18), (20, 8)]
  ++ [(20, 12), (21, 8), (22, 12), (22, 17)]

private lemma ok_23 : checkOddRot4Grid 23 1 off_23 = true := rfl

private def pts_24 : List (ℕ × ℕ) :=
  [(0, 7), (0, 10), (1, 6), (1, 16), (2, 13), (2, 15), (3, 6), (3, 18), (4, 11), (4, 15), (5, 3), (5, 14), (6, 20), (6, 22), (7, 1), (7, 23), (8, 2), (8, 4), (9, 5), (9, 11)]
  ++ [(10, 2), (10, 23), (11, 14), (11, 19), (12, 4), (12, 9), (13, 0), (13, 21), (14, 12), (14, 18), (15, 19), (15, 21), (16, 0), (16, 22), (17, 1), (17, 3), (18, 9), (18, 20), (19, 8), (19, 12)]
  ++ [(20, 5), (20, 17), (21, 8), (21, 10), (22, 7), (22, 17), (23, 13), (23, 16)]

private lemma ok_24 : checkRot4Grid 24 pts_24 = true := rfl

private def off_25 : List (ℕ × ℕ) :=
  [(0, 11), (0, 15), (1, 6), (1, 16), (2, 6), (2, 12), (3, 4), (4, 16), (4, 21), (5, 7), (5, 10), (6, 22), (6, 23), (7, 15), (7, 19), (8, 1), (8, 4), (9, 0), (9, 7), (10, 11)]
  ++ [(10, 19), (11, 14), (11, 24), (12, 2), (12, 22), (13, 0), (13, 10), (14, 5), (14, 13), (15, 17), (15, 24), (16, 20), (16, 23), (17, 5), (17, 9), (18, 1), (18, 2), (19, 14), (19, 17), (20, 3)]
  ++ [(20, 8), (21, 20), (22, 12), (22, 18), (23, 8), (23, 18), (24, 9), (24, 13)]

private lemma ok_25 : checkOddRot4Grid 25 3 off_25 = true := rfl

private def pts_26 : List (ℕ × ℕ) :=
  [(0, 17), (0, 21), (1, 9), (1, 21), (2, 7), (2, 12), (3, 17), (3, 19), (4, 0), (4, 1), (5, 7), (5, 11), (6, 3), (6, 10), (7, 20), (7, 23), (8, 0), (8, 3), (9, 10), (9, 24)]
  ++ [(10, 16), (10, 19), (11, 12), (11, 20), (12, 14), (12, 23), (13, 2), (13, 11), (14, 5), (14, 13), (15, 6), (15, 9), (16, 1), (16, 15), (17, 22), (17, 25), (18, 2), (18, 5), (19, 15), (19, 22)]
  ++ [(20, 14), (20, 18), (21, 24), (21, 25), (22, 6), (22, 8), (23, 13), (23, 18), (24, 4), (24, 16), (25, 4), (25, 8)]

private lemma ok_26 : checkRot4Grid 26 pts_26 = true := rfl

private def off_27 : List (ℕ × ℕ) :=
  [(0, 18), (0, 20), (1, 17), (1, 20), (2, 7), (2, 11), (3, 22), (4, 3), (4, 18), (5, 11), (5, 12), (6, 0), (6, 1), (7, 9), (7, 24), (8, 0), (8, 4), (9, 1), (9, 19), (10, 12)]
  ++ [(10, 13), (11, 21), (11, 24), (12, 16), (12, 21), (13, 10), (13, 16), (14, 5), (14, 10), (15, 2), (15, 5), (16, 13), (16, 14), (17, 7), (17, 25), (18, 22), (18, 26), (19, 2), (19, 17), (20, 25)]
  ++ [(20, 26), (21, 14), (21, 15), (22, 8), (22, 23), (23, 4), (24, 15), (24, 19), (25, 6), (25, 9), (26, 6), (26, 8)]

private lemma ok_27 : checkOddRot4Grid 27 3 off_27 = true := rfl

private def pts_28 : List (ℕ × ℕ) :=
  [(0, 8), (0, 17), (1, 5), (1, 21), (2, 10), (2, 15), (3, 19), (3, 21), (4, 5), (4, 16), (5, 23), (5, 26), (6, 1), (6, 3), (7, 16), (7, 18), (8, 3), (8, 27), (9, 7), (9, 12)]
  ++ [(10, 0), (10, 25), (11, 4), (11, 7), (12, 2), (12, 18), (13, 13), (13, 14), (14, 13), (14, 14), (15, 9), (15, 25), (16, 20), (16, 23), (17, 2), (17, 27), (18, 15), (18, 20), (19, 0), (19, 24)]
  ++ [(20, 9), (20, 11), (21, 24), (21, 26), (22, 1), (22, 4), (23, 11), (23, 22), (24, 6), (24, 8), (25, 12), (25, 17), (26, 6), (26, 22), (27, 10), (27, 19)]

private lemma ok_28 : checkRot4Grid 28 pts_28 = true := rfl

private def off_29 : List (ℕ × ℕ) :=
  [(0, 6), (0, 13), (1, 10), (1, 20), (2, 16), (2, 21), (3, 9), (3, 15), (4, 17), (5, 6), (5, 9), (6, 23), (6, 28), (7, 2), (7, 18), (8, 1), (8, 11), (9, 23), (9, 25), (10, 7)]
  ++ [(10, 27), (11, 4), (11, 20), (12, 2), (12, 14), (13, 3), (13, 28), (14, 12), (14, 16), (15, 0), (15, 25), (16, 14), (16, 26), (17, 8), (17, 24), (18, 1), (18, 21), (19, 3), (19, 5), (20, 17)]
  ++ [(20, 27), (21, 10), (21, 26), (22, 0), (22, 5), (23, 19), (23, 22), (24, 11), (25, 13), (25, 19), (26, 7), (26, 12), (27, 8), (27, 18), (28, 15), (28, 22)]

private lemma ok_29 : checkOddRot4Grid 29 4 off_29 = true := rfl

private def pts_30 : List (ℕ × ℕ) :=
  [(0, 20), (0, 26), (1, 12), (1, 13), (2, 7), (2, 8), (3, 0), (3, 5), (4, 17), (4, 22), (5, 20), (5, 26), (6, 11), (6, 13), (7, 4), (7, 27), (8, 19), (8, 27), (9, 0), (9, 5)]
  ++ [(10, 8), (10, 11), (11, 19), (11, 23), (12, 4), (12, 28), (13, 23), (13, 28), (14, 14), (14, 15), (15, 14), (15, 15), (16, 1), (16, 6), (17, 1), (17, 25), (18, 6), (18, 10), (19, 18), (19, 21)]
  ++ [(20, 24), (20, 29), (21, 2), (21, 10), (22, 2), (22, 25), (23, 16), (23, 18), (24, 3), (24, 9), (25, 7), (25, 12), (26, 24), (26, 29), (27, 21), (27, 22), (28, 16), (28, 17), (29, 3), (29, 9)]

private lemma ok_30 : checkRot4Grid 30 pts_30 = true := rfl

private def off_31 : List (ℕ × ℕ) :=
  [(0, 11), (0, 16), (1, 10), (1, 16), (2, 20), (2, 22), (3, 13), (3, 19), (4, 8), (4, 25), (5, 4), (6, 7), (6, 21), (7, 12), (7, 24), (8, 2), (8, 26), (9, 6), (9, 12), (10, 2)]
  ++ [(10, 29), (11, 3), (11, 30), (12, 21), (12, 23), (13, 15), (13, 27), (14, 0), (14, 1), (15, 13), (15, 17), (16, 29), (16, 30), (17, 3), (17, 15), (18, 7), (18, 9), (19, 0), (19, 27), (20, 1)]
  ++ [(20, 28), (21, 18), (21, 24), (22, 4), (22, 28), (23, 6), (23, 18), (24, 9), (24, 23), (25, 26), (26, 5), (26, 22), (27, 11), (27, 17), (28, 8), (28, 10), (29, 14), (29, 20), (30, 14), (30, 19)]

private lemma ok_31 : checkOddRot4Grid 31 5 off_31 = true := rfl

private def pts_32 : List (ℕ × ℕ) :=
  [(0, 12), (0, 20), (1, 5), (1, 8), (2, 18), (2, 23), (3, 10), (3, 11), (4, 17), (4, 18), (5, 9), (5, 30), (6, 7), (6, 19), (7, 10), (7, 25), (8, 2), (8, 30), (9, 14), (9, 26)]
  ++ [(10, 24), (10, 28), (11, 0), (11, 28), (12, 6), (12, 31), (13, 2), (13, 4), (14, 4), (14, 22), (15, 15), (15, 16), (16, 15), (16, 16), (17, 9), (17, 27), (18, 27), (18, 29), (19, 0), (19, 25)]
  ++ [(20, 3), (20, 31), (21, 3), (21, 7), (22, 5), (22, 17), (23, 1), (23, 29), (24, 6), (24, 21), (25, 12), (25, 24), (26, 1), (26, 22), (27, 13), (27, 14), (28, 20), (28, 21), (29, 8), (29, 13)]
  ++ [(30, 23), (30, 26), (31, 11), (31, 19)]

private lemma ok_32 : checkRot4Grid 32 pts_32 = true := rfl

private def off_33 : List (ℕ × ℕ) :=
  [(0, 15), (0, 23), (1, 10), (1, 18), (2, 8), (2, 29), (3, 2), (3, 22), (4, 8), (4, 18), (5, 6), (5, 20), (6, 27), (7, 11), (7, 20), (8, 28), (8, 30), (9, 0), (9, 15), (10, 3)]
  ++ [(10, 31), (11, 13), (11, 25), (12, 5), (12, 7), (13, 16), (13, 21), (14, 1), (14, 4), (15, 23), (15, 32), (16, 13), (16, 19), (17, 0), (17, 9), (18, 28), (18, 31), (19, 11), (19, 16), (20, 25)]
  ++ [(20, 27), (21, 7), (21, 19), (22, 1), (22, 29), (23, 17), (23, 32), (24, 2), (24, 4), (25, 12), (25, 21), (26, 5), (27, 12), (27, 26), (28, 14), (28, 24), (29, 10), (29, 30), (30, 3), (30, 24)]
  ++ [(31, 14), (31, 22), (32, 9), (32, 17)]

private lemma ok_33 : checkOddRot4Grid 33 6 off_33 = true := rfl

private def pts_34 : List (ℕ × ℕ) :=
  [(0, 24), (0, 27), (1, 6), (1, 19), (2, 10), (2, 13), (3, 15), (3, 22), (4, 7), (4, 25), (5, 14), (5, 21), (6, 0), (6, 32), (7, 24), (7, 29), (8, 4), (8, 21), (9, 0), (9, 7)]
  ++ [(10, 11), (10, 31), (11, 3), (11, 23), (12, 5), (12, 8), (13, 15), (13, 31), (14, 1), (14, 28), (15, 20), (15, 30), (16, 16), (16, 17), (17, 16), (17, 17), (18, 3), (18, 13), (19, 5), (19, 32)]
  ++ [(20, 2), (20, 18), (21, 25), (21, 28), (22, 10), (22, 30), (23, 2), (23, 22), (24, 26), (24, 33), (25, 12), (25, 29), (26, 4), (26, 9), (27, 1), (27, 33), (28, 12), (28, 19), (29, 8), (29, 26)]
  ++ [(30, 11), (30, 18), (31, 20), (31, 23), (32, 14), (32, 27), (33, 6), (33, 9)]

private lemma ok_34 : checkRot4Grid 34 pts_34 = true := rfl

private def off_35 : List (ℕ × ℕ) :=
  [(0, 13), (0, 22), (1, 9), (1, 24), (2, 18), (2, 27), (3, 20), (3, 21), (4, 11), (4, 26), (5, 15), (6, 8), (6, 9), (7, 2), (7, 14), (8, 4), (8, 28), (9, 28), (9, 33), (10, 1)]
  ++ [(10, 12), (11, 15), (11, 30), (12, 0), (12, 24), (13, 3), (13, 34), (14, 3), (14, 27), (15, 23), (15, 29), (16, 2), (16, 17), (17, 16), (17, 18), (18, 17), (18, 32), (19, 5), (19, 11), (20, 7)]
  ++ [(20, 31), (21, 0), (21, 31), (22, 10), (22, 34), (23, 4), (23, 19), (24, 22), (24, 33), (25, 1), (25, 6), (26, 6), (26, 30), (27, 20), (27, 32), (28, 25), (28, 26), (29, 19), (30, 8), (30, 23)]
  ++ [(31, 13), (31, 14), (32, 7), (32, 16), (33, 10), (33, 25), (34, 12), (34, 21)]

private lemma ok_35 : checkOddRot4Grid 35 5 off_35 = true := rfl

private def pts_36 : List (ℕ × ℕ) :=
  [(0, 21), (0, 22), (1, 15), (1, 26), (2, 11), (2, 23), (3, 21), (3, 27), (4, 6), (4, 30), (5, 4), (5, 25), (6, 9), (6, 31), (7, 22), (7, 24), (8, 3), (8, 15), (9, 1), (9, 29)]
  ++ [(10, 5), (10, 16), (11, 7), (11, 33), (12, 2), (12, 16), (13, 0), (13, 7), (14, 0), (14, 3), (15, 27), (15, 34), (16, 23), (16, 25), (17, 17), (17, 18), (18, 17), (18, 18), (19, 10), (19, 12)]
  ++ [(20, 1), (20, 8), (21, 32), (21, 35), (22, 28), (22, 35), (23, 19), (23, 33), (24, 2), (24, 28), (25, 19), (25, 30), (26, 6), (26, 34), (27, 20), (27, 32), (28, 11), (28, 13), (29, 4), (29, 26)]
  ++ [(30, 10), (30, 31), (31, 5), (31, 29), (32, 8), (32, 14), (33, 12), (33, 24), (34, 9), (34, 20), (35, 13), (35, 14)]

private lemma ok_36 : checkRot4Grid 36 pts_36 = true := rfl

private def off_37 : List (ℕ × ℕ) :=
  [(0, 14), (0, 15), (1, 9), (1, 17), (2, 14), (3, 26), (3, 29), (4, 25), (4, 27), (5, 6), (5, 20), (6, 8), (6, 31), (7, 3), (7, 23), (8, 20), (8, 30), (9, 4), (9, 35), (10, 3)]
  ++ [(10, 24), (11, 4), (11, 12), (12, 10), (12, 25), (13, 7), (13, 17), (14, 34), (14, 36), (15, 18), (15, 36), (16, 5), (16, 8), (17, 23), (17, 35), (18, 15), (18, 21), (19, 1), (19, 13), (20, 28)]
  ++ [(20, 31), (21, 0), (21, 18), (22, 0), (22, 2), (23, 19), (23, 29), (24, 11), (24, 26), (25, 24), (25, 32), (26, 12), (26, 33), (27, 1), (27, 32), (28, 6), (28, 16), (29, 13), (29, 33), (30, 5)]
  ++ [(30, 28), (31, 16), (31, 30), (32, 9), (32, 11), (33, 7), (33, 10), (34, 22), (35, 19), (35, 27), (36, 21), (36, 22)]

private lemma ok_37 : checkOddRot4Grid 37 2 off_37 = true := rfl

private def pts_38 : List (ℕ × ℕ) :=
  [(0, 15), (0, 27), (1, 12), (1, 15), (2, 6), (2, 20), (3, 24), (3, 32), (4, 16), (4, 26), (5, 3), (5, 24), (6, 29), (6, 35), (7, 23), (7, 26), (8, 6), (8, 21), (9, 10), (9, 12)]
  ++ [(10, 0), (10, 28), (11, 4), (11, 7), (12, 28), (12, 36), (13, 3), (13, 5), (14, 7), (14, 17), (15, 36), (15, 37), (16, 8), (16, 33), (17, 2), (17, 23), (18, 18), (18, 19), (19, 18), (19, 19)]
  ++ [(20, 14), (20, 35), (21, 4), (21, 29), (22, 0), (22, 1), (23, 20), (23, 30), (24, 32), (24, 34), (25, 1), (25, 9), (26, 30), (26, 33), (27, 9), (27, 37), (28, 25), (28, 27), (29, 16), (29, 31)]
  ++ [(30, 11), (30, 14), (31, 2), (31, 8), (32, 13), (32, 34), (33, 11), (33, 21), (34, 5), (34, 13), (35, 17), (35, 31), (36, 22), (36, 25), (37, 10), (37, 22)]

private lemma ok_38 : checkRot4Grid 38 pts_38 = true := rfl

private def off_39 : List (ℕ × ℕ) :=
  [(0, 23), (0, 31), (1, 24), (1, 32), (2, 8), (2, 11), (3, 14), (3, 17), (4, 13), (4, 21), (5, 23), (5, 31), (6, 1), (6, 22), (7, 0), (7, 5), (8, 28), (8, 36), (9, 12), (10, 8)]
  ++ [(10, 13), (11, 22), (11, 36), (12, 18), (12, 29), (13, 28), (13, 34), (14, 1), (14, 35), (15, 0), (15, 5), (16, 6), (16, 11), (17, 4), (17, 35), (18, 19), (18, 26), (19, 18), (19, 20), (20, 12)]
  ++ [(20, 19), (21, 3), (21, 34), (22, 27), (22, 32), (23, 33), (23, 38), (24, 3), (24, 37), (25, 4), (25, 10), (26, 9), (26, 20), (27, 2), (27, 16), (28, 25), (28, 30), (29, 26), (30, 2), (30, 10)]
  ++ [(31, 33), (31, 38), (32, 16), (32, 37), (33, 7), (33, 15), (34, 17), (34, 25), (35, 21), (35, 24), (36, 27), (36, 30), (37, 6), (37, 14), (38, 7), (38, 15)]

private lemma ok_39 : checkOddRot4Grid 39 9 off_39 = true := rfl

private def pts_40 : List (ℕ × ℕ) :=
  [(0, 18), (0, 25), (1, 23), (1, 29), (2, 13), (2, 35), (3, 8), (3, 10), (4, 2), (4, 33), (5, 17), (5, 28), (6, 4), (6, 28), (7, 15), (7, 23), (8, 27), (8, 36), (9, 12), (9, 22)]
  ++ [(10, 1), (10, 36), (11, 5), (11, 6), (12, 8), (12, 30), (13, 25), (13, 37), (14, 0), (14, 13), (15, 18), (15, 32), (16, 1), (16, 7), (17, 9), (17, 34), (18, 24), (18, 39), (19, 19), (19, 20)]
  ++ [(20, 19), (20, 20), (21, 0), (21, 15), (22, 5), (22, 30), (23, 32), (23, 38), (24, 7), (24, 21), (25, 26), (25, 39), (26, 2), (26, 14), (27, 9), (27, 31), (28, 33), (28, 34), (29, 3), (29, 38)]
  ++ [(30, 17), (30, 27), (31, 3), (31, 12), (32, 16), (32, 24), (33, 11), (33, 35), (34, 11), (34, 22), (35, 6), (35, 37), (36, 29), (36, 31), (37, 4), (37, 26), (38, 10), (38, 16), (39, 14), (39, 21)]

private lemma ok_40 : checkRot4Grid 40 pts_40 = true := rfl

private def off_41 : List (ℕ × ℕ) :=
  [(0, 17), (0, 27), (1, 19), (1, 25), (2, 31), (3, 11), (3, 22), (4, 14), (4, 34), (5, 14), (5, 23), (6, 4), (6, 8), (7, 10), (7, 11), (8, 24), (8, 34), (9, 2), (9, 28), (10, 15)]
  ++ [(10, 33), (11, 33), (11, 37), (12, 9), (12, 24), (13, 0), (13, 18), (14, 35), (14, 36), (15, 1), (15, 30), (16, 8), (16, 12), (17, 5), (17, 40), (18, 3), (18, 27), (19, 20), (19, 39), (20, 19)]
  ++ [(20, 21), (21, 1), (21, 20), (22, 13), (22, 37), (23, 0), (23, 35), (24, 28), (24, 32), (25, 10), (25, 39), (26, 4), (26, 5), (27, 22), (27, 40), (28, 16), (28, 31), (29, 3), (29, 7), (30, 7)]
  ++ [(30, 25), (31, 12), (31, 38), (32, 6), (32, 16), (33, 29), (33, 30), (34, 32), (34, 36), (35, 17), (35, 26), (36, 6), (36, 26), (37, 18), (37, 29), (38, 9), (39, 15), (39, 21), (40, 13), (40, 23)]

private lemma ok_41 : checkOddRot4Grid 41 2 off_41 = true := rfl

private def pts_42 : List (ℕ × ℕ) :=
  [(0, 11), (0, 23), (1, 14), (1, 19), (2, 25), (2, 30), (3, 10), (3, 33), (4, 17), (4, 31), (5, 7), (5, 27), (6, 25), (6, 33), (7, 17), (7, 36), (8, 3), (8, 6), (9, 12), (9, 13)]
  ++ [(10, 4), (10, 38), (11, 2), (11, 41), (12, 28), (12, 32), (13, 12), (13, 32), (14, 5), (14, 40), (15, 18), (15, 19), (16, 2), (16, 6), (17, 34), (17, 37), (18, 0), (18, 26), (19, 26), (19, 40)]
  ++ [(20, 20), (20, 21), (21, 20), (21, 21), (22, 1), (22, 15), (23, 15), (23, 41), (24, 4), (24, 7), (25, 35), (25, 39), (26, 22), (26, 23), (27, 1), (27, 36), (28, 9), (28, 29), (29, 9), (29, 13)]
  ++ [(30, 0), (30, 39), (31, 3), (31, 37), (32, 28), (32, 29), (33, 35), (33, 38), (34, 5), (34, 24), (35, 8), (35, 16), (36, 14), (36, 34), (37, 10), (37, 24), (38, 8), (38, 31), (39, 11), (39, 16)]
  ++ [(40, 22), (40, 27), (41, 18), (41, 30)]

private lemma ok_42 : checkRot4Grid 42 pts_42 = true := rfl

private def off_43 : List (ℕ × ℕ) :=
  [(0, 16), (0, 20), (1, 15), (1, 24), (2, 9), (2, 30), (3, 6), (3, 27), (4, 23), (4, 26), (5, 9), (5, 29), (6, 39), (7, 14), (7, 32), (8, 19), (8, 24), (9, 37), (9, 40), (10, 7)]
  ++ [(10, 28), (11, 13), (11, 25), (12, 2), (12, 17), (13, 5), (13, 31), (14, 10), (14, 35), (15, 3), (15, 41), (16, 4), (16, 42), (17, 11), (17, 30), (18, 1), (18, 8), (19, 4), (19, 34), (20, 21)]
  ++ [(20, 42), (21, 20), (21, 22), (22, 0), (22, 21), (23, 8), (23, 38), (24, 34), (24, 41), (25, 12), (25, 31), (26, 0), (26, 38), (27, 1), (27, 39), (28, 7), (28, 32), (29, 11), (29, 37), (30, 25)]
  ++ [(30, 40), (31, 17), (31, 29), (32, 14), (32, 35), (33, 2), (33, 5), (34, 18), (34, 23), (35, 10), (35, 28), (36, 3), (37, 13), (37, 33), (38, 16), (38, 19), (39, 15), (39, 36), (40, 12), (40, 33)]
  ++ [(41, 18), (41, 27), (42, 22), (42, 26)]

private lemma ok_43 : checkOddRot4Grid 43 6 off_43 = true := rfl

private def pts_44 : List (ℕ × ℕ) :=
  [(0, 17), (0, 27), (1, 9), (1, 24), (2, 7), (2, 34), (3, 17), (3, 30), (4, 5), (4, 37), (5, 20), (5, 39), (6, 4), (6, 12), (7, 27), (7, 41), (8, 13), (8, 28), (9, 2), (9, 42)]
  ++ [(10, 20), (10, 32), (11, 10), (11, 28), (12, 18), (12, 37), (13, 3), (13, 35), (14, 14), (14, 29), (15, 8), (15, 11), (16, 0), (16, 7), (17, 40), (17, 43), (18, 21), (18, 31), (19, 1), (19, 21)]
  ++ [(20, 33), (20, 38), (21, 24), (21, 25), (22, 18), (22, 19), (23, 5), (23, 10), (24, 22), (24, 42), (25, 12), (25, 22), (26, 0), (26, 3), (27, 36), (27, 43), (28, 32), (28, 35), (29, 14), (29, 29)]
  ++ [(30, 8), (30, 40), (31, 6), (31, 25), (32, 15), (32, 33), (33, 11), (33, 23), (34, 1), (34, 41), (35, 15), (35, 30), (36, 2), (36, 16), (37, 31), (37, 39), (38, 4), (38, 23), (39, 6), (39, 38)]
  ++ [(40, 13), (40, 26), (41, 9), (41, 36), (42, 19), (42, 34), (43, 16), (43, 26)]

private lemma ok_44 : checkRot4Grid 44 pts_44 = true := rfl

private def off_45 : List (ℕ × ℕ) :=
  [(0, 18), (0, 22), (1, 25), (1, 32), (2, 15), (2, 30), (3, 7), (3, 8), (4, 24), (4, 28), (5, 6), (5, 32), (6, 21), (6, 39), (7, 14), (7, 41), (8, 10), (8, 41), (9, 10), (9, 24)]
  ++ [(10, 35), (10, 36), (11, 13), (11, 27), (12, 1), (12, 5), (13, 17), (13, 33), (14, 2), (14, 37), (15, 42), (16, 4), (16, 19), (17, 11), (17, 31), (18, 21), (18, 44), (19, 1), (19, 28), (20, 4)]
  ++ [(20, 9), (21, 26), (21, 38), (22, 0), (22, 44), (23, 6), (23, 18), (24, 35), (24, 40), (25, 16), (25, 43), (26, 0), (26, 23), (27, 13), (27, 33), (28, 25), (28, 40), (29, 2), (30, 7), (30, 42)]
  ++ [(31, 11), (31, 27), (32, 39), (32, 43), (33, 17), (33, 31), (34, 8), (34, 9), (35, 20), (35, 34), (36, 3), (36, 34), (37, 3), (37, 30), (38, 5), (38, 23), (39, 12), (39, 38), (40, 16), (40, 20)]
  ++ [(41, 36), (41, 37), (42, 14), (42, 29), (43, 12), (43, 19), (44, 22), (44, 26)]

private lemma ok_45 : checkOddRot4Grid 45 15 off_45 = true := rfl

private def pts_46 : List (ℕ × ℕ) :=
  [(0, 20), (0, 27), (1, 13), (1, 16), (2, 26), (2, 35), (3, 5), (3, 37), (4, 30), (4, 33), (5, 28), (5, 42), (6, 15), (6, 33), (7, 23), (7, 27), (8, 3), (8, 9), (9, 14), (9, 37)]
  ++ [(10, 2), (10, 17), (11, 11), (11, 34), (12, 4), (12, 6), (13, 16), (13, 44), (14, 21), (14, 36), (15, 4), (15, 39), (16, 32), (16, 44), (17, 5), (17, 35), (18, 0), (18, 7), (19, 2), (19, 23)]
  ++ [(20, 21), (20, 45), (21, 25), (21, 31), (22, 7), (22, 19), (23, 26), (23, 38), (24, 14), (24, 20), (25, 0), (25, 24), (26, 22), (26, 43), (27, 38), (27, 45), (28, 10), (28, 40), (29, 1), (29, 13)]
  ++ [(30, 6), (30, 41), (31, 9), (31, 24), (32, 1), (32, 29), (33, 39), (33, 41), (34, 11), (34, 34), (35, 28), (35, 43), (36, 8), (36, 31), (37, 36), (37, 42), (38, 18), (38, 22), (39, 12), (39, 30)]
  ++ [(40, 3), (40, 17), (41, 12), (41, 15), (42, 8), (42, 40), (43, 10), (43, 19), (44, 29), (44, 32), (45, 18), (45, 25)]

private lemma ok_46 : checkRot4Grid 46 pts_46 = true := rfl

private def off_47 : List (ℕ × ℕ) :=
  [(0, 20), (0, 36), (1, 12), (1, 32), (2, 13), (2, 41), (3, 15), (3, 21), (4, 27), (4, 28), (5, 2), (5, 22), (6, 30), (6, 35), (7, 11), (7, 25), (8, 12), (9, 17), (9, 31), (10, 0)]
  ++ [(10, 27), (11, 6), (11, 39), (12, 38), (12, 45), (13, 20), (13, 44), (14, 1), (14, 17), (15, 9), (15, 43), (16, 6), (16, 18), (17, 32), (17, 37), (18, 4), (18, 30), (19, 4), (19, 10), (20, 33)]
  ++ [(20, 46), (21, 7), (21, 43), (22, 23), (22, 41), (23, 22), (23, 24), (24, 5), (24, 23), (25, 3), (25, 39), (26, 0), (26, 13), (27, 36), (27, 42), (28, 16), (28, 42), (29, 9), (29, 14), (30, 28)]
  ++ [(30, 40), (31, 3), (31, 37), (32, 29), (32, 45), (33, 2), (33, 26), (34, 1), (34, 8), (35, 7), (35, 40), (36, 19), (36, 46), (37, 15), (37, 29), (38, 34), (39, 21), (39, 35), (40, 11), (40, 16)]
  ++ [(41, 24), (41, 44), (42, 18), (42, 19), (43, 25), (43, 31), (44, 5), (44, 33), (45, 14), (45, 34), (46, 10), (46, 26)]

private lemma ok_47 : checkOddRot4Grid 47 8 off_47 = true := rfl

private def pts_48 : List (ℕ × ℕ) :=
  [(0, 15), (0, 30), (1, 12), (1, 22), (2, 26), (2, 38), (3, 8), (3, 33), (4, 12), (4, 29), (5, 15), (5, 27), (6, 16), (6, 23), (7, 8), (7, 34), (8, 40), (8, 44), (9, 2), (9, 30)]
  ++ [(10, 14), (10, 23), (11, 13), (11, 27), (12, 43), (12, 46), (13, 7), (13, 36), (14, 3), (14, 37), (15, 42), (15, 47), (16, 29), (16, 41), (17, 0), (17, 9), (18, 4), (18, 16), (19, 19), (19, 28)]
  ++ [(20, 5), (20, 11), (21, 2), (21, 22), (22, 26), (22, 46), (23, 37), (23, 41), (24, 6), (24, 10), (25, 1), (25, 21), (26, 25), (26, 45), (27, 36), (27, 42), (28, 19), (28, 28), (29, 31), (29, 43)]
  ++ [(30, 38), (30, 47), (31, 6), (31, 18), (32, 0), (32, 5), (33, 10), (33, 44), (34, 11), (34, 40), (35, 1), (35, 4), (36, 20), (36, 34), (37, 24), (37, 33), (38, 17), (38, 45), (39, 3), (39, 7)]
  ++ [(40, 13), (40, 39), (41, 24), (41, 31), (42, 20), (42, 32), (43, 18), (43, 35), (44, 14), (44, 39), (45, 9), (45, 21), (46, 25), (46, 35), (47, 17), (47, 32)]

private lemma ok_48 : checkRot4Grid 48 pts_48 = true := rfl

private def off_49 : List (ℕ × ℕ) :=
  [(0, 12), (0, 22), (1, 18), (1, 28), (2, 15), (2, 29), (3, 13), (3, 36), (4, 23), (4, 28), (5, 17), (5, 39), (6, 34), (6, 37), (7, 23), (7, 32), (8, 10), (8, 18), (9, 5), (9, 24)]
  ++ [(10, 35), (10, 40), (11, 6), (11, 32), (12, 3), (12, 48), (13, 10), (13, 45), (14, 6), (14, 27), (15, 26), (15, 46), (16, 7), (16, 11), (17, 43), (18, 40), (18, 47), (19, 2), (19, 21), (20, 1)]
  ++ [(20, 4), (21, 14), (21, 29), (22, 15), (22, 48), (23, 41), (23, 44), (24, 9), (24, 39), (25, 4), (25, 7), (26, 0), (26, 33), (27, 19), (27, 34), (28, 44), (28, 47), (29, 27), (29, 46), (30, 1)]
  ++ [(30, 8), (31, 5), (32, 37), (32, 41), (33, 2), (33, 22), (34, 21), (34, 42), (35, 3), (35, 38), (36, 0), (36, 45), (37, 16), (37, 42), (38, 8), (38, 13), (39, 24), (39, 43), (40, 30), (40, 38)]
  ++ [(41, 16), (41, 25), (42, 11), (42, 14), (43, 9), (43, 31), (44, 20), (44, 25), (45, 12), (45, 35), (46, 19), (46, 33), (47, 20), (47, 30), (48, 26), (48, 36)]

private lemma ok_49 : checkOddRot4Grid 49 17 off_49 = true := rfl

private def pts_50 : List (ℕ × ℕ) :=
  [(0, 20), (0, 31), (1, 15), (1, 38), (2, 14), (2, 33), (3, 10), (3, 39), (4, 20), (4, 36), (5, 25), (5, 27), (6, 9), (6, 33), (7, 12), (7, 18), (8, 23), (8, 35), (9, 25), (9, 43)]
  ++ [(10, 3), (10, 46), (11, 1), (11, 37), (12, 11), (12, 42), (13, 4), (13, 17), (14, 8), (14, 47), (15, 28), (15, 48), (16, 2), (16, 6), (17, 30), (17, 36), (18, 0), (18, 42), (19, 17), (19, 27)]
  ++ [(20, 45), (20, 49), (21, 15), (21, 23), (22, 5), (22, 19), (23, 28), (23, 41), (24, 5), (24, 9), (25, 40), (25, 44), (26, 8), (26, 21), (27, 30), (27, 44), (28, 26), (28, 34), (29, 0), (29, 4)]
  ++ [(30, 22), (30, 32), (31, 7), (31, 49), (32, 13), (32, 19), (33, 43), (33, 47), (34, 1), (34, 21), (35, 2), (35, 41), (36, 32), (36, 45), (37, 7), (37, 38), (38, 12), (38, 48), (39, 3), (39, 46)]
  ++ [(40, 6), (40, 24), (41, 14), (41, 26), (42, 31), (42, 37), (43, 16), (43, 40), (44, 22), (44, 24), (45, 13), (45, 29), (46, 10), (46, 39), (47, 16), (47, 35), (48, 11), (48, 34), (49, 18), (49, 29)]

private lemma ok_50 : checkRot4Grid 50 pts_50 = true := rfl

private def off_51 : List (ℕ × ℕ) :=
  [(0, 26), (0, 34), (1, 11), (1, 16), (2, 15), (2, 23), (3, 7), (4, 32), (4, 36), (5, 32), (5, 40), (6, 25), (6, 26), (7, 41), (7, 47), (8, 35), (8, 36), (9, 7), (9, 39), (10, 5)]
  ++ [(10, 22), (11, 9), (11, 49), (12, 29), (12, 33), (13, 21), (13, 33), (14, 4), (14, 8), (15, 8), (15, 48), (16, 0), (16, 49), (17, 12), (17, 13), (18, 4), (18, 5), (19, 22), (19, 30), (20, 19)]
  ++ [(20, 23), (21, 12), (21, 37), (22, 31), (22, 40), (23, 30), (23, 48), (24, 0), (24, 6), (25, 6), (25, 44), (26, 44), (26, 50), (27, 2), (27, 20), (28, 10), (28, 19), (29, 13), (29, 38), (30, 27)]
  ++ [(30, 31), (31, 20), (31, 28), (32, 45), (32, 46), (33, 37), (33, 38), (34, 1), (34, 50), (35, 2), (35, 42), (36, 42), (36, 46), (37, 17), (37, 29), (38, 17), (38, 21), (39, 1), (39, 41), (40, 28)]
  ++ [(40, 45), (41, 11), (41, 43), (42, 14), (42, 15), (43, 3), (43, 9), (44, 24), (44, 25), (45, 10), (45, 18), (46, 14), (46, 18), (47, 43), (48, 27), (48, 35), (49, 34), (49, 39), (50, 16), (50, 24)]

private lemma ok_51 : checkOddRot4Grid 51 3 off_51 = true := rfl

private def pts_52 : List (ℕ × ℕ) :=
  [(0, 23), (0, 25), (1, 12), (1, 35), (2, 9), (2, 12), (3, 30), (3, 41), (4, 18), (4, 25), (5, 16), (5, 45), (6, 5), (6, 29), (7, 8), (7, 40), (8, 18), (8, 44), (9, 22), (9, 49)]
  ++ [(10, 3), (10, 15), (11, 7), (11, 13), (12, 49), (12, 50), (13, 32), (13, 40), (14, 20), (14, 32), (15, 17), (15, 41), (16, 1), (16, 46), (17, 30), (17, 36), (18, 43), (18, 47), (19, 13), (19, 14)]
  ++ [(20, 23), (20, 37), (21, 3), (21, 17), (22, 6), (22, 42), (23, 31), (23, 51), (24, 24), (24, 27), (25, 47), (25, 51), (26, 0), (26, 4), (27, 24), (27, 27), (28, 0), (28, 20), (29, 9), (29, 45)]
  ++ [(30, 34), (30, 48), (31, 14), (31, 28), (32, 37), (32, 38), (33, 4), (33, 8), (34, 15), (34, 21), (35, 5), (35, 50), (36, 10), (36, 34), (37, 19), (37, 31), (38, 11), (38, 19), (39, 1), (39, 2)]
  ++ [(40, 38), (40, 44), (41, 36), (41, 48), (42, 2), (42, 29), (43, 7), (43, 33), (44, 11), (44, 43), (45, 22), (45, 46), (46, 6), (46, 35), (47, 26), (47, 33), (48, 10), (48, 21), (49, 39), (49, 42)]
  ++ [(50, 16), (50, 39), (51, 26), (51, 28)]

private lemma ok_52 : checkRot4Grid 52 pts_52 = true := rfl

private def off_53 : List (ℕ × ℕ) :=
  [(0, 16), (0, 20), (1, 34), (1, 37), (2, 20), (2, 25), (3, 24), (3, 41), (4, 31), (4, 33), (5, 8), (6, 14), (6, 24), (7, 8), (7, 21), (8, 45), (8, 47), (9, 10), (9, 39), (10, 29)]
  ++ [(10, 43), (11, 3), (11, 30), (12, 34), (12, 35), (13, 9), (13, 19), (14, 17), (14, 46), (15, 1), (15, 22), (16, 26), (16, 52), (17, 12), (17, 38), (18, 1), (18, 12), (19, 4), (19, 39), (20, 50)]
  ++ [(20, 52), (21, 4), (21, 45), (22, 11), (22, 37), (23, 10), (23, 25), (24, 46), (24, 49), (25, 29), (25, 50), (26, 16), (26, 36), (27, 2), (27, 23), (28, 3), (28, 6), (29, 27), (29, 42), (30, 15)]
  ++ [(30, 41), (31, 7), (31, 48), (32, 0), (32, 2), (33, 13), (33, 48), (34, 40), (34, 51), (35, 14), (35, 40), (36, 0), (36, 26), (37, 30), (37, 51), (38, 6), (38, 35), (39, 33), (39, 43), (40, 17)]
  ++ [(40, 18), (41, 22), (41, 49), (42, 9), (42, 23), (43, 13), (43, 42), (44, 5), (44, 7), (45, 31), (45, 44), (46, 28), (46, 38), (47, 44), (48, 19), (48, 21), (49, 11), (49, 28), (50, 27), (50, 32)]
  ++ [(51, 15), (51, 18), (52, 32), (52, 36)]

private lemma ok_53 : checkOddRot4Grid 53 5 off_53 = true := rfl

private def pts_54 : List (ℕ × ℕ) :=
  [(0, 22), (0, 24), (1, 31), (1, 34), (2, 16), (2, 41), (3, 7), (3, 24), (4, 15), (4, 36), (5, 11), (5, 44), (6, 17), (6, 44), (7, 30), (7, 50), (8, 25), (8, 33), (9, 5), (9, 6)]
  ++ [(10, 34), (10, 35), (11, 14), (11, 48), (12, 2), (12, 13), (13, 21), (13, 41), (14, 30), (14, 42), (15, 33), (15, 49), (16, 35), (16, 51), (17, 4), (17, 47), (18, 10), (18, 16), (19, 1), (19, 10)]
  ++ [(20, 8), (20, 15), (21, 27), (21, 40), (22, 1), (22, 53), (23, 7), (23, 14), (24, 50), (24, 53), (25, 26), (25, 45), (26, 21), (26, 28), (27, 25), (27, 32), (28, 8), (28, 27), (29, 0), (29, 3)]
  ++ [(30, 39), (30, 46), (31, 0), (31, 52), (32, 13), (32, 26), (33, 38), (33, 45), (34, 43), (34, 52), (35, 37), (35, 43), (36, 6), (36, 49), (37, 2), (37, 18), (38, 4), (38, 20), (39, 11), (39, 23)]
  ++ [(40, 12), (40, 32), (41, 40), (41, 51), (42, 5), (42, 39), (43, 18), (43, 19), (44, 47), (44, 48), (45, 20), (45, 28), (46, 3), (46, 23), (47, 9), (47, 36), (48, 9), (48, 42), (49, 17), (49, 38)]
  ++ [(50, 29), (50, 46), (51, 12), (51, 37), (52, 19), (52, 22), (53, 29), (53, 31)]

private lemma ok_54 : checkRot4Grid 54 pts_54 = true := rfl

private def off_55 : List (ℕ × ℕ) :=
  [(0, 28), (0, 29), (1, 31), (1, 35), (2, 14), (2, 48), (3, 18), (3, 42), (4, 18), (5, 9), (5, 32), (6, 2), (6, 11), (7, 26), (7, 32), (8, 19), (8, 20), (9, 25), (9, 49), (10, 13)]
  ++ [(10, 39), (11, 13), (11, 48), (12, 3), (12, 21), (13, 43), (13, 44), (14, 16), (14, 52), (15, 10), (15, 31), (16, 30), (16, 40), (17, 20), (17, 24), (18, 50), (18, 51), (19, 1), (19, 46), (20, 37)]
  ++ [(20, 46), (21, 27), (21, 42), (22, 5), (22, 7), (23, 1), (23, 15), (24, 16), (24, 37), (25, 0), (25, 45), (26, 0), (26, 47), (27, 21), (27, 33), (28, 7), (28, 54), (29, 9), (29, 54), (30, 17)]
  ++ [(30, 38), (31, 39), (31, 53), (32, 47), (32, 49), (33, 12), (33, 27), (34, 8), (34, 17), (35, 8), (35, 53), (36, 3), (36, 4), (37, 30), (37, 34), (38, 14), (38, 24), (39, 23), (39, 44), (40, 2)]
  ++ [(40, 38), (41, 10), (41, 11), (42, 33), (42, 51), (43, 6), (43, 41), (44, 15), (44, 41), (45, 5), (45, 29), (46, 34), (46, 35), (47, 22), (47, 28), (48, 43), (48, 52), (49, 22), (49, 45), (50, 36)]
  ++ [(51, 12), (51, 36), (52, 6), (52, 40), (53, 19), (53, 23), (54, 25), (54, 26)]

private lemma ok_55 : checkOddRot4Grid 55 4 off_55 = true := rfl

private def pts_56 : List (ℕ × ℕ) :=
  [(0, 28), (0, 43), (1, 5), (1, 52), (2, 13), (2, 33), (3, 1), (3, 27), (4, 33), (4, 37), (5, 26), (5, 54), (6, 17), (6, 39), (7, 23), (7, 35), (8, 20), (8, 30), (9, 10), (9, 14)]
  ++ [(10, 19), (10, 46), (11, 37), (11, 41), (12, 0), (12, 21), (13, 29), (13, 53), (14, 11), (14, 46), (15, 30), (15, 36), (16, 6), (16, 21), (17, 24), (17, 49), (18, 4), (18, 11), (19, 15), (19, 45)]
  ++ [(20, 7), (20, 47), (21, 39), (21, 43), (22, 2), (22, 4), (23, 24), (23, 48), (24, 32), (24, 38), (25, 8), (25, 15), (26, 13), (26, 50), (27, 0), (27, 52), (28, 3), (28, 55), (29, 5), (29, 42)]
  ++ [(30, 40), (30, 47), (31, 17), (31, 23), (32, 7), (32, 31), (33, 51), (33, 53), (34, 12), (34, 16), (35, 8), (35, 48), (36, 10), (36, 40), (37, 44), (37, 51), (38, 6), (38, 31), (39, 34), (39, 49)]
  ++ [(40, 19), (40, 25), (41, 9), (41, 44), (42, 2), (42, 26), (43, 34), (43, 55), (44, 14), (44, 18), (45, 9), (45, 36), (46, 41), (46, 45), (47, 25), (47, 35), (48, 20), (48, 32), (49, 16), (49, 38)]
  ++ [(50, 1), (50, 29), (51, 18), (51, 22), (52, 28), (52, 54), (53, 22), (53, 42), (54, 3), (54, 50), (55, 12), (55, 27)]

private lemma ok_56 : checkRot4Grid 56 pts_56 = true := rfl

private def off_57 : List (ℕ × ℕ) :=
  [(0, 12), (0, 25), (1, 20), (1, 33), (2, 9), (2, 23), (3, 6), (3, 32), (4, 32), (4, 50), (5, 38), (5, 40), (6, 4), (6, 53), (7, 13), (7, 45), (8, 30), (8, 40), (9, 27), (9, 54)]
  ++ [(10, 19), (11, 7), (11, 19), (12, 35), (12, 56), (13, 39), (13, 49), (14, 30), (14, 41), (15, 14), (15, 39), (16, 5), (16, 8), (17, 13), (17, 15), (18, 5), (18, 28), (19, 45), (19, 46), (20, 31)]
  ++ [(20, 55), (21, 12), (21, 22), (22, 27), (22, 35), (23, 1), (23, 54), (24, 3), (24, 4), (25, 20), (25, 56), (26, 8), (26, 14), (27, 34), (27, 47), (28, 18), (28, 38), (29, 9), (29, 22), (30, 42)]
  ++ [(30, 48), (31, 0), (31, 36), (32, 52), (32, 53), (33, 2), (33, 55), (34, 21), (34, 29), (35, 34), (35, 44), (36, 1), (36, 25), (37, 10), (37, 11), (38, 28), (38, 51), (39, 41), (39, 43), (40, 48)]
  ++ [(40, 51), (41, 17), (41, 42), (42, 15), (42, 26), (43, 7), (43, 17), (44, 0), (44, 21), (45, 37), (45, 49), (46, 37), (47, 2), (47, 29), (48, 16), (48, 26), (49, 11), (49, 43), (50, 3), (50, 52)]
  ++ [(51, 16), (51, 18), (52, 6), (52, 24), (53, 24), (53, 50), (54, 33), (54, 47), (55, 23), (55, 36), (56, 31), (56, 44)]

private lemma ok_57 : checkOddRot4Grid 57 10 off_57 = true := rfl

private def pts_58 : List (ℕ × ℕ) :=
  [(0, 21), (0, 27), (1, 38), (1, 43), (2, 17), (2, 38), (3, 30), (3, 31), (4, 8), (4, 11), (5, 6), (5, 42), (6, 20), (6, 52), (7, 10), (7, 39), (8, 17), (8, 53), (9, 25), (9, 28)]
  ++ [(10, 25), (10, 50), (11, 13), (11, 53), (12, 28), (12, 42), (13, 39), (13, 46), (14, 1), (14, 35), (15, 5), (15, 12), (16, 22), (16, 36), (17, 49), (17, 55), (18, 7), (18, 13), (19, 1), (19, 2)]
  ++ [(20, 33), (20, 51), (21, 16), (21, 57), (22, 14), (22, 41), (23, 23), (23, 34), (24, 20), (24, 26), (25, 47), (25, 48), (26, 3), (26, 33), (27, 3), (27, 57), (28, 45), (28, 48), (29, 9), (29, 12)]
  ++ [(30, 0), (30, 54), (31, 24), (31, 54), (32, 9), (32, 10), (33, 31), (33, 37), (34, 23), (34, 34), (35, 16), (35, 43), (36, 0), (36, 41), (37, 6), (37, 24), (38, 55), (38, 56), (39, 44), (39, 50)]
  ++ [(40, 2), (40, 8), (41, 21), (41, 35), (42, 45), (42, 52), (43, 22), (43, 56), (44, 11), (44, 18), (45, 15), (45, 29), (46, 4), (46, 44), (47, 7), (47, 32), (48, 29), (48, 32), (49, 4), (49, 40)]
  ++ [(50, 18), (50, 47), (51, 5), (51, 37), (52, 15), (52, 51), (53, 46), (53, 49), (54, 26), (54, 27), (55, 19), (55, 40), (56, 14), (56, 19), (57, 30), (57, 36)]

private lemma ok_58 : checkRot4Grid 58 pts_58 = true := rfl

private def off_59 : List (ℕ × ℕ) :=
  [(0, 24), (0, 46), (1, 20), (1, 32), (2, 29), (2, 31), (3, 23), (3, 43), (4, 10), (4, 51), (5, 33), (5, 37), (6, 13), (6, 19), (7, 4), (7, 44), (8, 32), (8, 42), (9, 47), (10, 31)]
  ++ [(10, 54), (11, 9), (11, 21), (12, 0), (12, 42), (13, 24), (13, 52), (14, 7), (14, 40), (15, 3), (15, 33), (16, 8), (16, 12), (17, 18), (17, 22), (18, 14), (18, 41), (19, 28), (19, 52), (20, 23)]
  ++ [(20, 57), (21, 5), (21, 47), (22, 28), (22, 41), (23, 38), (23, 55), (24, 45), (24, 58), (25, 5), (25, 15), (26, 1), (26, 8), (27, 2), (27, 10), (28, 36), (28, 39), (29, 2), (29, 56), (30, 19)]
  ++ [(30, 22), (31, 48), (31, 56), (32, 50), (32, 57), (33, 43), (33, 53), (34, 0), (34, 13), (35, 3), (35, 20), (36, 17), (36, 30), (37, 11), (37, 53), (38, 1), (38, 35), (39, 6), (39, 30), (40, 17)]
  ++ [(40, 44), (41, 36), (41, 40), (42, 46), (42, 50), (43, 25), (43, 55), (44, 18), (44, 51), (45, 6), (45, 34), (46, 16), (46, 58), (47, 37), (47, 49), (48, 4), (48, 27), (49, 11), (50, 16), (50, 26)]
  ++ [(51, 14), (51, 54), (52, 39), (52, 45), (53, 21), (53, 25), (54, 7), (54, 48), (55, 15), (55, 35), (56, 27), (56, 29), (57, 26), (57, 38), (58, 12), (58, 34)]

private lemma ok_59 : checkOddRot4Grid 59 9 off_59 = true := rfl

private def pts_60 : List (ℕ × ℕ) :=
  [(0, 20), (0, 46), (1, 35), (1, 39), (2, 31), (2, 42), (3, 15), (3, 19), (4, 26), (4, 41), (5, 9), (5, 49), (6, 8), (6, 23), (7, 29), (7, 46), (8, 18), (8, 53), (9, 37), (9, 54)]
  ++ [(10, 5), (10, 31), (11, 21), (11, 42), (12, 12), (12, 47), (13, 0), (13, 7), (14, 30), (14, 40), (15, 27), (15, 56), (16, 23), (16, 25), (17, 2), (17, 11), (18, 4), (18, 51), (19, 14), (19, 56)]
  ++ [(20, 1), (20, 59), (21, 24), (21, 48), (22, 9), (22, 33), (23, 43), (23, 53), (24, 1), (24, 38), (25, 27), (25, 43), (26, 22), (26, 55), (27, 34), (27, 44), (28, 2), (28, 10), (29, 14), (29, 52)]
  ++ [(30, 7), (30, 45), (31, 49), (31, 57), (32, 15), (32, 25), (33, 4), (33, 37), (34, 16), (34, 32), (35, 21), (35, 58), (36, 6), (36, 16), (37, 26), (37, 50), (38, 11), (38, 35), (39, 0), (39, 58)]
  ++ [(40, 3), (40, 45), (41, 8), (41, 55), (42, 48), (42, 57), (43, 34), (43, 36), (44, 3), (44, 32), (45, 19), (45, 29), (46, 52), (46, 59), (47, 12), (47, 47), (48, 17), (48, 38), (49, 28), (49, 54)]
  ++ [(50, 5), (50, 22), (51, 6), (51, 41), (52, 13), (52, 30), (53, 36), (53, 51), (54, 10), (54, 50), (55, 18), (55, 33), (56, 40), (56, 44), (57, 17), (57, 28), (58, 20), (58, 24), (59, 13), (59, 39)]

private lemma ok_60 : checkRot4Grid 60 pts_60 = true := rfl

theorem main_proof : ∀ n : ℕ, 2 ≤ n → n ≤ 60 →
    ∃ S : Finset (ℕ × ℕ), S ⊆ Finset.range n ×ˢ Finset.range n ∧ S.card = 2 * n ∧
      NoThreeCollinear S := by
  intro n h2 h60
  interval_cases n
  · exact checkRot4Grid_sound ok_2
  · exact checkOddRot4Grid_sound ok_3
  · exact checkRot4Grid_sound ok_4
  · exact checkGeneralGrid_sound ok_5
  · exact checkRot4Grid_sound ok_6
  · exact checkGeneralGrid_sound ok_7
  · exact checkRot4Grid_sound ok_8
  · exact checkOddRot4Grid_sound ok_9
  · exact checkRot4Grid_sound ok_10
  · exact checkGeneralGrid_sound ok_11
  · exact checkRot4Grid_sound ok_12
  · exact checkGeneralGrid_sound ok_13
  · exact checkRot4Grid_sound ok_14
  · exact checkGeneralGrid_sound ok_15
  · exact checkRot4Grid_sound ok_16
  · exact checkOddRot4Grid_sound ok_17
  · exact checkRot4Grid_sound ok_18
  · exact checkOddRot4Grid_sound ok_19
  · exact checkRot4Grid_sound ok_20
  · exact checkOddRot4Grid_sound ok_21
  · exact checkRot4Grid_sound ok_22
  · exact checkOddRot4Grid_sound ok_23
  · exact checkRot4Grid_sound ok_24
  · exact checkOddRot4Grid_sound ok_25
  · exact checkRot4Grid_sound ok_26
  · exact checkOddRot4Grid_sound ok_27
  · exact checkRot4Grid_sound ok_28
  · exact checkOddRot4Grid_sound ok_29
  · exact checkRot4Grid_sound ok_30
  · exact checkOddRot4Grid_sound ok_31
  · exact checkRot4Grid_sound ok_32
  · exact checkOddRot4Grid_sound ok_33
  · exact checkRot4Grid_sound ok_34
  · exact checkOddRot4Grid_sound ok_35
  · exact checkRot4Grid_sound ok_36
  · exact checkOddRot4Grid_sound ok_37
  · exact checkRot4Grid_sound ok_38
  · exact checkOddRot4Grid_sound ok_39
  · exact checkRot4Grid_sound ok_40
  · exact checkOddRot4Grid_sound ok_41
  · exact checkRot4Grid_sound ok_42
  · exact checkOddRot4Grid_sound ok_43
  · exact checkRot4Grid_sound ok_44
  · exact checkOddRot4Grid_sound ok_45
  · exact checkRot4Grid_sound ok_46
  · exact checkOddRot4Grid_sound ok_47
  · exact checkRot4Grid_sound ok_48
  · exact checkOddRot4Grid_sound ok_49
  · exact checkRot4Grid_sound ok_50
  · exact checkOddRot4Grid_sound ok_51
  · exact checkRot4Grid_sound ok_52
  · exact checkOddRot4Grid_sound ok_53
  · exact checkRot4Grid_sound ok_54
  · exact checkOddRot4Grid_sound ok_55
  · exact checkRot4Grid_sound ok_56
  · exact checkOddRot4Grid_sound ok_57
  · exact checkRot4Grid_sound ok_58
  · exact checkOddRot4Grid_sound ok_59
  · exact checkRot4Grid_sound ok_60

end OMA.P_arxiv_2602_07751

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_07751.main :=
  OMA.P_arxiv_2602_07751.main_proof
