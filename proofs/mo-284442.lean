import OMAStatements.S_mo_284442
import Mathlib

/-!
# Proof of MathOverflow 284442

Refutes `∀ G S ..., cone x ∩ cone y = ⋃ z ∈ roots, cone z` using `G = FreeGroup Bool × C₂`
with `S = {(a, 1), (a⁻¹, 1), (b, 1), (b⁻¹, 1), (b, σ), (b⁻¹, σ)}` (`a = FreeGroup.of false`,
`b = FreeGroup.of true`, `σ` the nontrivial element of `C₂`). Every graph distance stays within
additive error `2` of the tree distance on `FreeGroup Bool`, giving `FourPointHyperbolic`, while
the infinite family `z n = (b * a^n * b, 1)` lies in `cone (b, 1) ∩ cone (b, σ)` with each `z n`
the unique element of `cone (b, 1) ∩ cone (b, σ)` whose cone contains `z n`.
-/

namespace OMA.P_mo_284442

open OMA.S_mo_284442

private abbrev C2 := Multiplicative (ZMod 2)
private abbrev G := FreeGroup Bool × C2

private def a0 : FreeGroup Bool := FreeGroup.of false
private def b0 : FreeGroup Bool := FreeGroup.of true
private def σ : C2 := Multiplicative.ofAdd (1 : ZMod 2)

private lemma σ_ne_one : σ ≠ 1 := by decide
private lemma σ_inv : σ⁻¹ = σ := by decide

private lemma c2_cases (c : C2) : c = 1 ∨ c = σ := by
  fin_cases c <;> decide

private def genSet : Finset G :=
  {(a0, 1), (a0⁻¹, 1), (b0, 1), (b0⁻¹, 1), (b0, σ), (b0⁻¹, σ)}

private lemma genSet_symm : ∀ s ∈ genSet, s⁻¹ ∈ genSet := by
  intro s hs
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · right; left; simp
  · left; simp
  · right; right; right; left; simp
  · right; right; left; simp
  · right; right; right; right; right; simp [σ_inv]
  · right; right; right; right; left; simp [σ_inv]

private lemma genSet_closure : Subgroup.closure (genSet : Set G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have ha : (a0, (1 : C2)) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have hb0 : (b0, (1 : C2)) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have hb1 : (b0, σ) ∈ Subgroup.closure (genSet : Set G) :=
    Subgroup.subset_closure (by simp [genSet])
  have h1σ : ((1 : FreeGroup Bool), σ) ∈ Subgroup.closure (genSet : Set G) := by
    have hmul : (b0, (1 : C2))⁻¹ * (b0, σ) = (1, σ) := by
      ext <;> simp
    rw [← hmul]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hb0) hb1
  have hw : ∀ w : FreeGroup Bool, (w, (1 : C2)) ∈ Subgroup.closure (genSet : Set G) := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of g => cases g <;> [exact ha; exact hb0]
    | inv_of g =>
      cases g
      · have : ((FreeGroup.of false)⁻¹, (1 : C2)) = (a0, 1)⁻¹ := by ext <;> simp [a0]
        rw [this]
        exact Subgroup.inv_mem _ ha
      · have : ((FreeGroup.of true)⁻¹, (1 : C2)) = (b0, 1)⁻¹ := by ext <;> simp [b0]
        rw [this]
        exact Subgroup.inv_mem _ hb0
    | mul u v hu hv =>
      have : (u * v, (1 : C2)) = (u, 1) * (v, 1) := by ext <;> simp
      rw [this]
      exact Subgroup.mul_mem _ hu hv
  rcases x with ⟨w, c⟩
  rcases c2_cases c with rfl | rfl
  · exact hw w
  · have : (w, σ) = (w, (1 : C2)) * (1, σ) := by ext <;> simp
    rw [this]
    exact Subgroup.mul_mem _ (hw w) h1σ

/-! ### Word reduction and longest common prefix in `FreeGroup Bool` -/

private def isInvPair (p q : Bool × Bool) : Bool :=
  decide (p.1 = q.1) && decide (p.2 = !q.2)

private lemma isInvPair_iff (p q : Bool × Bool) :
    isInvPair p q = true ↔ p.1 = q.1 ∧ p.2 = !q.2 := by
  simp [isInvPair]

private def isRed : List (Bool × Bool) → Prop
  | [] => True
  | [_] => True
  | p :: q :: xs => isInvPair p q = false ∧ isRed (q :: xs)

private lemma isRed_cons {p : Bool × Bool} {L : List (Bool × Bool)} (h : isRed (p :: L)) :
    isRed L := by
  cases L with
  | nil => trivial
  | cons q xs => exact h.2

private lemma reduce_cons_nil (p : Bool × Bool) {L : List (Bool × Bool)}
    (h : FreeGroup.reduce L = []) :
    FreeGroup.reduce (p :: L) = [p] := by
  change List.rec [p] (fun head tail _ =>
    if p.1 = head.1 ∧ p.2 = !head.2 then tail else p :: head :: tail)
    (FreeGroup.reduce L) = [p]
  rw [h]

private lemma reduce_cons_cons (p q : Bool × Bool) {L qs : List (Bool × Bool)}
    (h : FreeGroup.reduce L = q :: qs) :
    FreeGroup.reduce (p :: L) =
      if p.1 = q.1 ∧ p.2 = !q.2 then qs else p :: q :: qs := by
  change List.rec [p] (fun head tail _ =>
    if p.1 = head.1 ∧ p.2 = !head.2 then tail else p :: head :: tail)
    (FreeGroup.reduce L) = if p.1 = q.1 ∧ p.2 = !q.2 then qs else p :: q :: qs
  rw [h]

private lemma reduce_length_le (L : List (Bool × Bool)) : (FreeGroup.reduce L).length ≤ L.length := by
  induction L with
  | nil => simp [FreeGroup.reduce]
  | cons p xs ih =>
    cases hred : FreeGroup.reduce xs with
    | nil => rw [reduce_cons_nil p hred]; simp
    | cons q qs =>
      rw [hred] at ih
      rw [reduce_cons_cons p q hred]
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

private lemma reduce_all_false (L : List (Bool × Bool)) (h : ∀ q ∈ L, q.1 = false) :
    ∀ q ∈ FreeGroup.reduce L, q.1 = false := by
  induction L with
  | nil => simp [FreeGroup.reduce]
  | cons a as ih =>
    intro q hq
    have ha : a.1 = false := h a (by simp)
    have has := ih (fun r hr => h r (by simp [hr]))
    cases hred : FreeGroup.reduce as with
    | nil =>
      rw [reduce_cons_nil a hred] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact ha
    | cons b bs =>
      rw [hred] at has
      rw [reduce_cons_cons a b hred] at hq
      split_ifs at hq
      · exact has q (by simp [hq])
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact ha
        · exact has q (by simp [hq])

private lemma reduce_length_drop_of_b (L : List (Bool × Bool))
    (hb : ∃ p ∈ L, p.1 = true) (hno : ∀ q ∈ FreeGroup.reduce L, q.1 = false) :
    (FreeGroup.reduce L).length + 2 ≤ L.length := by
  induction L with
  | nil =>
    rcases hb with ⟨_, hmem, _⟩
    simp at hmem
  | cons p xs ih =>
    by_cases hR : ∃ q ∈ FreeGroup.reduce xs, q.1 = true
    · rcases hred : FreeGroup.reduce xs with _ | ⟨q, qs⟩
      · rw [hred] at hR
        rcases hR with ⟨_, hmem, _⟩
        simp at hmem
      · rw [hred] at hR
        have hle := reduce_length_le xs
        rw [hred] at hle
        rw [reduce_cons_cons p q hred] at hno ⊢
        by_cases hinv : p.1 = q.1 ∧ p.2 = !q.2
        · rw [if_pos hinv]
          simp only [List.length_cons] at hle ⊢
          omega
        · exfalso
          rw [if_neg hinv] at hno
          rcases hR with ⟨r, hr, hr1⟩
          have hr' : r ∈ p :: q :: qs := List.mem_cons_of_mem p hr
          have := hno r hr'
          rw [this] at hr1
          cases hr1
    · have hR_false : ∀ q ∈ FreeGroup.reduce xs, q.1 = false := by
        intro q hq
        cases hq1 : q.1 with
        | false => rfl
        | true => exact False.elim (hR ⟨q, hq, hq1⟩)
      by_cases hxs_b : ∃ q ∈ xs, q.1 = true
      · have ih' := ih hxs_b hR_false
        cases hred : FreeGroup.reduce xs with
        | nil =>
          rw [hred] at ih'
          rw [reduce_cons_nil p hred]
          simp only [List.length_nil, List.length_cons] at ih' ⊢
          omega
        | cons q qs =>
          rw [hred] at ih'
          rw [reduce_cons_cons p q hred]
          split_ifs <;> simp only [List.length_cons] at ih' ⊢ <;> omega
      · have hp1 : p.1 = true := by
          rcases hb with ⟨r, hr, hr1⟩
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact hr1
          · exact False.elim (hxs_b ⟨r, hr, hr1⟩)
        exfalso
        cases hred : FreeGroup.reduce xs with
        | nil =>
          rw [reduce_cons_nil p hred] at hno
          have := hno p (by simp)
          rw [this] at hp1
          cases hp1
        | cons q qs =>
          rw [hred] at hR_false
          rw [reduce_cons_cons p q hred] at hno
          have hq1 : q.1 = false := hR_false q (by simp)
          have hne : ¬ (p.1 = q.1 ∧ p.2 = !q.2) := by
            intro ⟨h, _⟩
            rw [hp1, hq1] at h
            cases h
          rw [if_neg hne] at hno
          have := hno p (by simp)
          rw [this] at hp1
          cases hp1

private lemma isRed_reduce (L : List (Bool × Bool)) : isRed (FreeGroup.reduce L) := by
  induction L with
  | nil => simp [FreeGroup.reduce, isRed]
  | cons p xs ih =>
    rcases hred : FreeGroup.reduce xs with _ | ⟨q, qs⟩
    · rw [reduce_cons_nil p hred]
      simp [isRed]
    · rw [hred] at ih
      rw [reduce_cons_cons p q hred]
      by_cases hinv : p.1 = q.1 ∧ p.2 = !q.2
      · rw [if_pos hinv]
        exact isRed_cons ih
      · rw [if_neg hinv]
        refine ⟨?_, ih⟩
        rw [Bool.eq_false_iff]
        intro htrue
        exact hinv ((isInvPair_iff p q).1 htrue)

private lemma reduce_eq_of_isRed : ∀ {L : List (Bool × Bool)}, isRed L → FreeGroup.reduce L = L
  | [], _ => rfl
  | [_], _ => by simp [FreeGroup.reduce]
  | p :: q :: xs, h => by
    have h1 : isInvPair p q = false := h.1
    have h2 : FreeGroup.reduce (q :: xs) = q :: xs := reduce_eq_of_isRed h.2
    rw [reduce_cons_cons p q h2]
    have hne : ¬ (p.1 = q.1 ∧ p.2 = !q.2) := by
      intro hinv
      have := (isInvPair_iff p q).2 hinv
      rw [this] at h1
      cases h1
    simp [hne]

private lemma isRed_toWord (w : FreeGroup Bool) : isRed w.toWord := by
  rw [← FreeGroup.mk_toWord (x := w), FreeGroup.toWord_mk]
  exact isRed_reduce _

private lemma invRev_cons (p : Bool × Bool) (L : List (Bool × Bool)) :
    FreeGroup.invRev (p :: L) = FreeGroup.invRev L ++ [(p.1, !p.2)] := by
  simp [FreeGroup.invRev]

private lemma isRed_invRev_append {u v : List (Bool × Bool)}
    (hu : isRed u) (hv : isRed v)
    (hne : ∀ p q, u.head? = some p → v.head? = some q → p ≠ q) :
    isRed (FreeGroup.invRev u ++ v) := by
  induction u generalizing v with
  | nil => simpa [FreeGroup.invRev] using hv
  | cons p xs ih =>
    rw [invRev_cons, List.append_assoc]
    have hxs_v : isRed ((p.1, !p.2) :: v) := by
      cases v with
      | nil => simp [isRed]
      | cons q ys =>
        refine ⟨?_, hv⟩
        rw [Bool.eq_false_iff]
        intro htrue
        rcases (isInvPair_iff (p.1, !p.2) q).1 htrue with ⟨h1, h2⟩
        have h2' : p.2 = q.2 := by simpa using h2
        exact hne p q rfl rfl (Prod.ext h1 h2')
    apply ih (isRed_cons hu) hxs_v
    intro a b ha hb
    cases xs with
    | nil => cases ha
    | cons p' xs' =>
      simp only [List.head?_cons, Option.some.injEq] at ha hb
      subst ha hb
      intro heq
      have hfalse := hu.1
      have h1 : p.1 = p'.1 := (congrArg Prod.fst heq).symm
      have h2 : p.2 = !p'.2 := by
        have := congrArg Prod.snd heq
        simpa using this.symm
      have htrue := (isInvPair_iff p p').2 ⟨h1, h2⟩
      rw [htrue] at hfalse
      cases hfalse

private def lcp : List (Bool × Bool) → List (Bool × Bool) → ℕ
  | p :: xs, q :: ys => if p = q then 1 + lcp xs ys else 0
  | _, _ => 0

private lemma lcp_comm (L₁ L₂ : List (Bool × Bool)) : lcp L₁ L₂ = lcp L₂ L₁ := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp [lcp]
  | cons a xs ih =>
    cases L₂ with
    | nil => simp [lcp]
    | cons b ys =>
      simp only [lcp]
      by_cases hab : a = b
      · subst hab; simp [ih]
      · have hba : b ≠ a := Ne.symm hab
        simp [hab, hba]

private lemma lcp_le_left (L₁ L₂ : List (Bool × Bool)) : lcp L₁ L₂ ≤ L₁.length := by
  induction L₁ generalizing L₂ with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases L₂ with
    | nil => simp [lcp]
    | cons b ys =>
      simp only [lcp, List.length_cons]
      split_ifs
      · have := ih ys; omega
      · omega

private lemma lcp_le_right (L₁ L₂ : List (Bool × Bool)) : lcp L₁ L₂ ≤ L₂.length := by
  rw [lcp_comm]
  exact lcp_le_left L₂ L₁

private lemma lcp_ultrametric (L₁ L₂ L₃ : List (Bool × Bool)) :
    min (lcp L₁ L₂) (lcp L₂ L₃) ≤ lcp L₁ L₃ := by
  induction L₁ generalizing L₂ L₃ with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases L₂ with
    | nil => simp [lcp]
    | cons b ys =>
      cases L₃ with
      | nil => simp [lcp]
      | cons c zs =>
        simp only [lcp]
        split_ifs with h12 h23 h13
        · have := ih ys zs; omega
        · exfalso; exact h13 (h12.trans h23)
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega

private lemma lcp_four_point (A B C D : List (Bool × Bool)) :
    min (lcp A C + lcp B D) (lcp A D + lcp B C) ≤ lcp A B + lcp C D := by
  have u1 := lcp_ultrametric A C B
  have u2 := lcp_ultrametric A D B
  have u3 := lcp_ultrametric C A D
  have u4 := lcp_ultrametric C B D
  rw [lcp_comm C A] at u3
  rw [lcp_comm C B] at u4
  rw [lcp_comm C B] at u1
  rw [lcp_comm D B] at u2
  omega

private lemma prefix_of_lcp_eq {L₁ L₂ : List (Bool × Bool)} (h : lcp L₁ L₂ = L₁.length) :
    L₁ <+: L₂ := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons a xs ih =>
    cases L₂ with
    | nil => simp [lcp] at h
    | cons b ys =>
      simp only [lcp, List.length_cons] at h
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte] at h
        have hxs : lcp xs ys = xs.length := by omega
        exact List.cons_prefix_cons.2 ⟨rfl, ih hxs⟩
      · simp [hab] at h

private def wordLen (w : FreeGroup Bool) : ℕ := w.toWord.length

private lemma wordLen_inv_mul_eq (x y : FreeGroup Bool) :
    wordLen (x⁻¹ * y) = wordLen x + wordLen y - 2 * lcp x.toWord y.toWord := by
  have hsplit : ∀ L₁ L₂ : List (Bool × Bool), isRed L₁ → isRed L₂ →
      ((FreeGroup.mk L₁)⁻¹ * FreeGroup.mk L₂).toWord.length =
        L₁.length + L₂.length - 2 * lcp L₁ L₂ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂ _ h2
      simp [lcp, FreeGroup.toWord_mk, reduce_eq_of_isRed h2]
    | cons p xs ih =>
      intro L₂ h1 h2
      cases L₂ with
      | nil =>
        simp only [lcp, List.length_cons, List.length_nil, mul_zero, Nat.sub_zero]
        have hmk : (FreeGroup.mk (p :: xs))⁻¹ * FreeGroup.mk ([] : List (Bool × Bool)) =
            (FreeGroup.mk (p :: xs))⁻¹ := by
          simp
        rw [hmk, FreeGroup.toWord_inv, FreeGroup.toWord_mk, reduce_eq_of_isRed h1]
        simp [FreeGroup.invRev]
      | cons q ys =>
        by_cases hpq : p = q
        · subst hpq
          have hcancel : (FreeGroup.mk (p :: xs))⁻¹ * FreeGroup.mk (p :: ys) =
              (FreeGroup.mk xs)⁻¹ * FreeGroup.mk ys := by
            have hx : FreeGroup.mk (p :: xs) = FreeGroup.mk [p] * FreeGroup.mk xs := rfl
            have hy : FreeGroup.mk (p :: ys) = FreeGroup.mk [p] * FreeGroup.mk ys := rfl
            rw [hx, hy, mul_inv_rev, mul_assoc, ← mul_assoc (FreeGroup.mk [p])⁻¹,
              inv_mul_cancel, one_mul]
          rw [hcancel, ih ys (isRed_cons h1) (isRed_cons h2)]
          simp only [lcp, ↓reduceIte, List.length_cons]
          have hl1 := lcp_le_left xs ys
          have hl2 := lcp_le_right xs ys
          omega
        · have hne : ∀ a b, (p :: xs).head? = some a → (q :: ys).head? = some b → a ≠ b := by
            intro a b ha hb
            simp only [List.head?_cons, Option.some.injEq] at ha hb
            subst ha hb
            exact hpq
          have hred := isRed_invRev_append h1 h2 hne
          have hword : ((FreeGroup.mk (p :: xs))⁻¹ * FreeGroup.mk (q :: ys)).toWord =
              FreeGroup.invRev (p :: xs) ++ q :: ys := by
            have h1' : (FreeGroup.mk (p :: xs))⁻¹ = FreeGroup.mk (FreeGroup.invRev (p :: xs)) := by
              rw [← FreeGroup.mk_toWord (x := (FreeGroup.mk (p :: xs))⁻¹),
                FreeGroup.toWord_inv, FreeGroup.toWord_mk, reduce_eq_of_isRed h1]
            rw [h1']
            change (FreeGroup.mk (FreeGroup.invRev (p :: xs) ++ q :: ys)).toWord = _
            rw [FreeGroup.toWord_mk, reduce_eq_of_isRed hred]
          rw [hword]
          simp [lcp, hpq, FreeGroup.invRev]
          omega
  have hx := FreeGroup.mk_toWord (x := x)
  have hy := FreeGroup.mk_toWord (x := y)
  calc
    wordLen (x⁻¹ * y)
        = ((FreeGroup.mk x.toWord)⁻¹ * FreeGroup.mk y.toWord).toWord.length := by
      rw [hx, hy]; rfl
    _ = x.toWord.length + y.toWord.length - 2 * lcp x.toWord y.toWord :=
      hsplit x.toWord y.toWord (isRed_toWord x) (isRed_toWord y)

private lemma wordLen_four_point (a b c d : FreeGroup Bool) :
    wordLen (a⁻¹ * b) + wordLen (c⁻¹ * d) ≤
      max (wordLen (a⁻¹ * c) + wordLen (b⁻¹ * d)) (wordLen (a⁻¹ * d) + wordLen (b⁻¹ * c)) := by
  rw [wordLen_inv_mul_eq a b, wordLen_inv_mul_eq c d, wordLen_inv_mul_eq a c,
    wordLen_inv_mul_eq b d, wordLen_inv_mul_eq a d, wordLen_inv_mul_eq b c]
  have hab1 := lcp_le_left a.toWord b.toWord
  have hab2 := lcp_le_right a.toWord b.toWord
  have hcd1 := lcp_le_left c.toWord d.toWord
  have hcd2 := lcp_le_right c.toWord d.toWord
  have hac1 := lcp_le_left a.toWord c.toWord
  have hac2 := lcp_le_right a.toWord c.toWord
  have hbd1 := lcp_le_left b.toWord d.toWord
  have hbd2 := lcp_le_right b.toWord d.toWord
  have had1 := lcp_le_left a.toWord d.toWord
  have had2 := lcp_le_right a.toWord d.toWord
  have hbc1 := lcp_le_left b.toWord c.toWord
  have hbc2 := lcp_le_right b.toWord c.toWord
  have h4 := lcp_four_point a.toWord b.toWord c.toWord d.toWord
  dsimp only [wordLen] at *
  omega

private lemma wordLen_mul_le (x y : FreeGroup Bool) : wordLen (x * y) ≤ wordLen x + wordLen y := by
  have h := wordLen_inv_mul_eq x⁻¹ y
  have hinv : wordLen x⁻¹ = wordLen x := by
    simp [wordLen, FreeGroup.toWord_inv, FreeGroup.invRev]
  simp only [inv_inv] at h
  omega

/-! ### Exact Cayley graph distances and walks -/

private noncomputable def stepWord (s : G) : Bool × Bool :=
  if s.1 = a0 then (false, true)
  else if s.1 = a0⁻¹ then (false, false)
  else if s.1 = b0 then (true, true)
  else (true, false)

private lemma stepWord_spec {s : G} (hs : s ∈ genSet) :
    FreeGroup.mk [stepWord s] = s.1 ∧ (s.2 = σ → (stepWord s).1 = true) := by
  simp only [genSet, Finset.mem_insert, Finset.mem_singleton] at hs
  have ha_ne1 : a0 ≠ a0⁻¹ := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [a0, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hb_ne1 : b0 ≠ b0⁻¹ := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [b0, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hab : a0 ≠ b0 := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [a0, b0, FreeGroup.toWord_of] at this
  have hab' : a0 ≠ b0⁻¹ := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [a0, b0, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have ha'b : a0⁻¹ ≠ b0 := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [a0, b0, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have ha'b' : a0⁻¹ ≠ b0⁻¹ := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [a0, b0, FreeGroup.toWord_of, FreeGroup.toWord_inv, FreeGroup.invRev] at this
  have hmk_ft : FreeGroup.mk [(false, true)] = a0 := rfl
  have hmk_ff : FreeGroup.mk [(false, false)] = a0⁻¹ := rfl
  have hmk_tt : FreeGroup.mk [(true, true)] = b0 := rfl
  have hmk_tf : FreeGroup.mk [(true, false)] = b0⁻¹ := rfl
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [stepWord, hmk_ft, σ_ne_one.symm]
  · simp [stepWord, ha_ne1.symm, hmk_ff, σ_ne_one.symm]
  · simp [stepWord, hab.symm, ha'b.symm, hmk_tt, σ_ne_one.symm]
  · simp [stepWord, hab'.symm, ha'b'.symm, hb_ne1.symm, hmk_tf, σ_ne_one.symm]
  · simp [stepWord, hab.symm, ha'b.symm, hmk_tt]
  · simp [stepWord, hab'.symm, ha'b'.symm, hb_ne1.symm, hmk_tf]

private noncomputable def walkWords {u v : G} :
    (cayleyGraph genSet).Walk u v → List (Bool × Bool)
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ x y _ _ p =>
    let s := x⁻¹ * y
    stepWord s :: walkWords p

private lemma walkWords_spec {u v : G} (p : (cayleyGraph genSet).Walk u v) :
    (walkWords p).length = p.length ∧
    FreeGroup.mk (walkWords p) = u.1⁻¹ * v.1 ∧
    (u.2 ≠ v.2 → ∃ q ∈ walkWords p, q.1 = true) := by
  induction p with
  | nil =>
    refine ⟨rfl, ?_, fun h => False.elim (h rfl)⟩
    simp [walkWords]
    rfl
  | @cons x y z hxy pyz ih =>
    have hs : x⁻¹ * y ∈ genSet := by
      rcases hxy.2 with h | h
      · exact h
      · simpa using genSet_symm _ h
    rcases stepWord_spec hs with ⟨hmk, hb⟩
    refine ⟨by simp [walkWords, ih.1], ?_, ?_⟩
    · change FreeGroup.mk [stepWord (x⁻¹ * y)] * FreeGroup.mk (walkWords pyz) = x.1⁻¹ * z.1
      rw [hmk, ih.2.1]
      change (x.1⁻¹ * y.1) * (y.1⁻¹ * z.1) = x.1⁻¹ * z.1
      group
    · intro hne
      by_cases hxy2 : x.2 = y.2
      · have hyz2 : y.2 ≠ z.2 := fun h => hne (hxy2.trans h)
        rcases ih.2.2 hyz2 with ⟨q, hq1, hq2⟩
        exact ⟨q, by simp [walkWords, hq1], hq2⟩
      · have hdiff : (x⁻¹ * y).2 ≠ 1 := by
          intro h1
          apply hxy2
          have : x.2⁻¹ * y.2 = 1 := h1
          exact (inv_mul_eq_one.1 this)
        have hcσ : (x⁻¹ * y).2 = σ := (c2_cases (x⁻¹ * y).2).resolve_left hdiff
        exact ⟨stepWord (x⁻¹ * y), by simp [walkWords], hb hcσ⟩

private lemma wordLen_le_walk_length {u v : G} (p : (cayleyGraph genSet).Walk u v) :
    wordLen (u.1⁻¹ * v.1) ≤ p.length := by
  rcases walkWords_spec p with ⟨hlen, hmk, _⟩
  rw [← hlen]
  unfold wordLen
  rw [← hmk, FreeGroup.toWord_mk]
  exact reduce_length_le _

private lemma wordLen_add_two_le_walk_length {u v : G} (p : (cayleyGraph genSet).Walk u v)
    (h2 : u.2 ≠ v.2) (hno : ∀ q ∈ (u.1⁻¹ * v.1).toWord, q.1 = false) :
    wordLen (u.1⁻¹ * v.1) + 2 ≤ p.length := by
  rcases walkWords_spec p with ⟨hlen, hmk, hb⟩
  rw [← hlen]
  unfold wordLen
  rw [← hmk, FreeGroup.toWord_mk] at hno ⊢
  exact reduce_length_drop_of_b (walkWords p) (hb h2) hno

private lemma adj_of_letter (u : G) (p : Bool × Bool) (c : C2)
    (hc : c = 1 ∨ (p.1 = true ∧ c = σ)) :
    (cayleyGraph genSet).Adj u (u.1 * FreeGroup.mk [p], u.2 * c) := by
  let s : G := (FreeGroup.mk [p], c)
  have hs_ne : s ≠ 1 := by
    intro h1
    have hp1 : FreeGroup.mk [p] = 1 := congrArg Prod.fst h1
    have hw := congrArg FreeGroup.toWord hp1
    simp [FreeGroup.toWord_mk, FreeGroup.reduce] at hw
  have hstep : u⁻¹ * (u.1 * FreeGroup.mk [p], u.2 * c) = s := by
    ext <;> simp [s]
  have hmk_ft : FreeGroup.mk [(false, true)] = a0 := rfl
  have hmk_ff : FreeGroup.mk [(false, false)] = a0⁻¹ := rfl
  have hmk_tt : FreeGroup.mk [(true, true)] = b0 := rfl
  have hmk_tf : FreeGroup.mk [(true, false)] = b0⁻¹ := rfl
  have hs_mem : s ∈ genSet := by
    rcases p with ⟨g, d⟩
    cases g <;> cases d <;> rcases hc with rfl | ⟨hp1, rfl⟩
    · simp [s, genSet, hmk_ff]
    · cases hp1
    · simp [s, genSet, hmk_ft]
    · cases hp1
    · simp [s, genSet, hmk_tf]
    · simp [s, genSet, hmk_tf]
    · simp [s, genSet, hmk_tt]
    · simp [s, genSet, hmk_tt]
  refine ⟨?_, Or.inl (by rw [hstep]; exact hs_mem)⟩
  intro heq
  apply hs_ne
  have h1 : u⁻¹ * u = s := by
    conv_lhs => rhs; rw [heq]
    exact hstep
  rw [inv_mul_cancel] at h1
  exact h1.symm

private lemma exists_walk_same_c2 (u : FreeGroup Bool) (L : List (Bool × Bool)) (c : C2) :
    ∃ p : (cayleyGraph genSet).Walk (u, c) (u * FreeGroup.mk L, c), p.length = L.length := by
  induction L generalizing u with
  | nil =>
    have heq : (u, c) = (u * FreeGroup.mk ([] : List (Bool × Bool)), c) := by
      have h1 : FreeGroup.mk ([] : List (Bool × Bool)) = 1 := rfl
      rw [h1, mul_one]
    refine ⟨SimpleGraph.Walk.nil.copy rfl heq, ?_⟩
    simp [SimpleGraph.Walk.length_copy]
  | cons a xs ih =>
    have hadj := adj_of_letter (u, c) a 1 (Or.inl rfl)
    simp only [mul_one] at hadj
    rcases ih (u * FreeGroup.mk [a]) with ⟨pxs, hlen⟩
    have heq : (u * FreeGroup.mk [a]) * FreeGroup.mk xs = u * FreeGroup.mk (a :: xs) := by
      have hmk : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs := rfl
      rw [hmk, mul_assoc]
    refine ⟨SimpleGraph.Walk.cons hadj (pxs.copy rfl (by simp [heq])), ?_⟩
    simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hlen]

private lemma exists_walk_flip_if_b (u : FreeGroup Bool) (L : List (Bool × Bool)) (c : C2)
    (hb : ∃ q ∈ L, q.1 = true) :
    ∃ p : (cayleyGraph genSet).Walk (u, c) (u * FreeGroup.mk L, c * σ), p.length = L.length := by
  induction L generalizing u c with
  | nil =>
    rcases hb with ⟨_, hmem, _⟩
    simp at hmem
  | cons a xs ih =>
    by_cases ha : a.1 = true
    · have hadj := adj_of_letter (u, c) a σ (Or.inr ⟨ha, rfl⟩)
      rcases exists_walk_same_c2 (u * FreeGroup.mk [a]) xs (c * σ) with ⟨pxs, hlen⟩
      have heq : (u * FreeGroup.mk [a]) * FreeGroup.mk xs = u * FreeGroup.mk (a :: xs) := by
        have hmk : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs := rfl
        rw [hmk, mul_assoc]
      refine ⟨SimpleGraph.Walk.cons hadj (pxs.copy rfl (by simp [heq])), ?_⟩
      simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hlen]
    · have hxs : ∃ q ∈ xs, q.1 = true := by
        rcases hb with ⟨q, hq, hq1⟩
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact False.elim (ha hq1)
        · exact ⟨q, hq, hq1⟩
      have hadj := adj_of_letter (u, c) a 1 (Or.inl rfl)
      simp only [mul_one] at hadj
      rcases ih (u * FreeGroup.mk [a]) c hxs with ⟨pxs, hlen⟩
      have heq : (u * FreeGroup.mk [a]) * FreeGroup.mk xs = u * FreeGroup.mk (a :: xs) := by
        have hmk : FreeGroup.mk (a :: xs) = FreeGroup.mk [a] * FreeGroup.mk xs := rfl
        rw [hmk, mul_assoc]
      refine ⟨SimpleGraph.Walk.cons hadj (pxs.copy rfl (by simp [heq])), ?_⟩
      simp [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_copy, hlen]

private lemma exists_walk_flip_two (u : FreeGroup Bool) (c : C2) :
    ∃ p : (cayleyGraph genSet).Walk (u, c) (u, c * σ), p.length = 2 := by
  have h1 := adj_of_letter (u, c) (true, true) σ (Or.inr ⟨rfl, rfl⟩)
  have h2 := adj_of_letter (u * FreeGroup.mk [(true, true)], c * σ) (true, false) 1 (Or.inl rfl)
  simp only [mul_one] at h2
  have hprod : (u * FreeGroup.mk [(true, true)]) * FreeGroup.mk [(true, false)] = u := by
    have hinv : FreeGroup.mk [(true, true)] * FreeGroup.mk [(true, false)] = 1 := by
      change b0 * b0⁻¹ = 1
      simp
    rw [mul_assoc, hinv, mul_one]
  let p : (cayleyGraph genSet).Walk (u, c)
      ((u * FreeGroup.mk [(true, true)]) * FreeGroup.mk [(true, false)], c * σ) :=
    SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil)
  have heq : ((u * FreeGroup.mk [(true, true)]) * FreeGroup.mk [(true, false)], c * σ) =
      (u, c * σ) := by rw [hprod]
  refine ⟨p.copy rfl heq, ?_⟩
  simp [p, SimpleGraph.Walk.length_copy]

private lemma reachable_all (u v : G) : (cayleyGraph genSet).Reachable u v := by
  rcases u with ⟨u1, c1⟩
  rcases v with ⟨v1, c2⟩
  let L := (u1⁻¹ * v1).toWord
  have hmk : u1 * FreeGroup.mk L = v1 := by
    dsimp [L]
    rw [FreeGroup.mk_toWord]
    group
  rcases exists_walk_same_c2 u1 L c1 with ⟨p1, _⟩
  have hpt : (u1 * FreeGroup.mk L, c1) = (v1, c1) := by rw [hmk]
  let p1' := p1.copy rfl hpt
  by_cases hc : c1 = c2
  · subst hc
    exact ⟨p1'⟩
  · have hc2 : c2 = c1 * σ := by
      rcases c2_cases c1 with rfl | rfl <;> rcases c2_cases c2 with rfl | rfl
      · exact False.elim (hc rfl)
      · simp
      · simp [show σ * σ = 1 by decide]
      · exact False.elim (hc rfl)
    subst hc2
    rcases exists_walk_flip_two v1 c1 with ⟨p2, _⟩
    exact ⟨p1'.append p2⟩

private lemma dist_bounds (u v : G) :
    wordLen (u.1⁻¹ * v.1) ≤ (cayleyGraph genSet).dist u v ∧
    (cayleyGraph genSet).dist u v ≤ wordLen (u.1⁻¹ * v.1) + 2 := by
  constructor
  · rcases (reachable_all u v).exists_walk_length_eq_dist with ⟨p, hp⟩
    rw [← hp]
    exact wordLen_le_walk_length p
  · rcases u with ⟨u1, c1⟩
    rcases v with ⟨v1, c2⟩
    let L := (u1⁻¹ * v1).toWord
    have hmk : u1 * FreeGroup.mk L = v1 := by
      dsimp [L]
      rw [FreeGroup.mk_toWord]
      group
    rcases exists_walk_same_c2 u1 L c1 with ⟨p1, hlen1⟩
    have hpt : (u1 * FreeGroup.mk L, c1) = (v1, c1) := by rw [hmk]
    let p1' := p1.copy rfl hpt
    have hlen1' : p1'.length = wordLen (u1⁻¹ * v1) := by
      rw [SimpleGraph.Walk.length_copy, hlen1]
      rfl
    by_cases hc : c1 = c2
    · subst hc
      have hd := SimpleGraph.dist_le p1'
      dsimp only [wordLen] at *
      omega
    · have hc2 : c2 = c1 * σ := by
        rcases c2_cases c1 with rfl | rfl <;> rcases c2_cases c2 with rfl | rfl
        · exact False.elim (hc rfl)
        · simp
        · simp [show σ * σ = 1 by decide]
        · exact False.elim (hc rfl)
      subst hc2
      rcases exists_walk_flip_two v1 c1 with ⟨p2, hlen2⟩
      have hd := SimpleGraph.dist_le (p1'.append p2)
      rw [SimpleGraph.Walk.length_append, hlen1', hlen2] at hd
      exact hd

private lemma dist_eq_wordLen_of_eq_or_b (u v : G)
    (h : u.2 = v.2 ∨ ∃ q ∈ (u.1⁻¹ * v.1).toWord, q.1 = true) :
    (cayleyGraph genSet).dist u v = wordLen (u.1⁻¹ * v.1) := by
  apply le_antisymm _ (dist_bounds u v).1
  rcases u with ⟨u1, c1⟩
  rcases v with ⟨v1, c2⟩
  let L := (u1⁻¹ * v1).toWord
  have hmk : u1 * FreeGroup.mk L = v1 := by
    dsimp [L]
    rw [FreeGroup.mk_toWord]
    group
  rcases h with hc | hb
  · dsimp at hc
    subst hc
    rcases exists_walk_same_c2 u1 L c1 with ⟨p, hlen⟩
    have hpt : (u1 * FreeGroup.mk L, c1) = (v1, c1) := by rw [hmk]
    let p' := p.copy rfl hpt
    have hlen' : p'.length = wordLen ((u1, c1).1⁻¹ * (v1, c1).1) := by
      rw [SimpleGraph.Walk.length_copy, hlen]
      rfl
    exact (SimpleGraph.dist_le p').trans hlen'.le
  · by_cases hc : c1 = c2
    · subst hc
      rcases exists_walk_same_c2 u1 L c1 with ⟨p, hlen⟩
      have hpt : (u1 * FreeGroup.mk L, c1) = (v1, c1) := by rw [hmk]
      let p' := p.copy rfl hpt
      have hlen' : p'.length = wordLen ((u1, c1).1⁻¹ * (v1, c1).1) := by
        rw [SimpleGraph.Walk.length_copy, hlen]
        rfl
      exact (SimpleGraph.dist_le p').trans hlen'.le
    · have hc2 : c2 = c1 * σ := by
        rcases c2_cases c1 with rfl | rfl <;> rcases c2_cases c2 with rfl | rfl
        · exact False.elim (hc rfl)
        · simp
        · simp [show σ * σ = 1 by decide]
        · exact False.elim (hc rfl)
      subst hc2
      rcases exists_walk_flip_if_b u1 L c1 hb with ⟨p, hlen⟩
      have hpt : (u1 * FreeGroup.mk L, c1 * σ) = (v1, c1 * σ) := by rw [hmk]
      let p' := p.copy rfl hpt
      have hlen' : p'.length = wordLen ((u1, c1).1⁻¹ * (v1, c1 * σ).1) := by
        rw [SimpleGraph.Walk.length_copy, hlen]
        rfl
      exact (SimpleGraph.dist_le p').trans hlen'.le

private lemma dist_eq_wordLen_add_two (u v : G)
    (h2 : u.2 ≠ v.2) (hno : ∀ q ∈ (u.1⁻¹ * v.1).toWord, q.1 = false) :
    (cayleyGraph genSet).dist u v = wordLen (u.1⁻¹ * v.1) + 2 := by
  apply le_antisymm (dist_bounds u v).2
  rcases (reachable_all u v).exists_walk_length_eq_dist with ⟨p, hp⟩
  rw [← hp]
  exact wordLen_add_two_le_walk_length p h2 hno

private lemma cayleyGraph_hyperbolic : FourPointHyperbolic (cayleyGraph genSet) := by
  refine ⟨4, fun a b c d => ?_⟩
  have hab := dist_bounds a b
  have hcd := dist_bounds c d
  have hac := dist_bounds a c
  have hbd := dist_bounds b d
  have had := dist_bounds a d
  have hbc := dist_bounds b c
  have htree := wordLen_four_point a.1 b.1 c.1 d.1
  omega

/-! ### Explicit counterexample family `z n = (b₀ * a₀^n * b₀, 1)` -/

private def z (n : ℕ) : G := (b0 * a0 ^ n * b0, 1)

private lemma a0_pow_toWord (n : ℕ) : (a0 ^ n).toWord = List.replicate n (false, true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← FreeGroup.mk_toWord (x := a0 ^ n), ih]
    have hred : isRed (List.replicate n (false, true) ++ [(false, true)]) := by
      clear ih
      induction n with
      | zero => simp [isRed]
      | succ m ihm =>
        cases m with
        | zero => simp [isRed, isInvPair]
        | succ k => exact ⟨by simp [isInvPair], ihm⟩
    have ha0 : a0 = FreeGroup.mk [(false, true)] := rfl
    have hmk : FreeGroup.mk (List.replicate n (false, true)) * a0 =
        FreeGroup.mk (List.replicate n (false, true) ++ [(false, true)]) := by
      rw [ha0]; rfl
    rw [hmk, FreeGroup.toWord_mk, reduce_eq_of_isRed hred, List.replicate_succ']

private lemma isRed_replicate_false_b (n : ℕ) :
    isRed (List.replicate n (false, true) ++ [(true, true)]) := by
  induction n with
  | zero => simp [isRed]
  | succ m ih =>
    cases m with
    | zero => simp [isRed, isInvPair]
    | succ k =>
      refine ⟨by simp [isInvPair], ?_⟩
      simpa [List.replicate_succ] using ih

private lemma isRed_b_aPow_b (n : ℕ) :
    isRed ((true, true) :: (List.replicate n (false, true) ++ [(true, true)])) := by
  have htail := isRed_replicate_false_b n
  cases n with
  | zero => simp [isRed, isInvPair]
  | succ k => exact ⟨by simp [isInvPair], htail⟩

private lemma z_toWord (n : ℕ) :
    (z n).1.toWord = (true, true) :: (List.replicate n (false, true) ++ [(true, true)]) := by
  dsimp [z]
  have hred := isRed_b_aPow_b n
  have hmk : b0 * a0 ^ n * b0 =
      FreeGroup.mk ((true, true) :: (List.replicate n (false, true) ++ [(true, true)])) := by
    rw [← FreeGroup.mk_toWord (x := a0 ^ n), a0_pow_toWord]
    have hb0 : b0 = FreeGroup.mk [(true, true)] := rfl
    rw [hb0]
    rfl
  rw [hmk, FreeGroup.toWord_mk, reduce_eq_of_isRed hred]

private lemma z_wordLen (n : ℕ) : wordLen (z n).1 = n + 2 := by
  unfold wordLen
  rw [z_toWord]
  simp

private lemma b0_aPow_toWord (m : ℕ) :
    (b0 * a0 ^ m).toWord = (true, true) :: List.replicate m (false, true) := by
  have hred : isRed ((true, true) :: List.replicate m (false, true)) := by
    induction m with
    | zero => simp [isRed]
    | succ k ih =>
      cases k with
      | zero => simp [isRed, isInvPair]
      | succ j => exact ⟨by simp [isInvPair], by simp only [List.replicate_succ] at ih; exact ih⟩
  have hmk : b0 * a0 ^ m = FreeGroup.mk ((true, true) :: List.replicate m (false, true)) := by
    rw [← FreeGroup.mk_toWord (x := a0 ^ m), a0_pow_toWord]
    have hb0 : b0 = FreeGroup.mk [(true, true)] := rfl
    rw [hb0]
    rfl
  rw [hmk, FreeGroup.toWord_mk, reduce_eq_of_isRed hred]

private lemma aPow_b_toWord (n : ℕ) :
    (a0 ^ n * b0).toWord = List.replicate n (false, true) ++ [(true, true)] := by
  have hred := isRed_replicate_false_b n
  have hmk : a0 ^ n * b0 = FreeGroup.mk (List.replicate n (false, true) ++ [(true, true)]) := by
    rw [← FreeGroup.mk_toWord (x := a0 ^ n), a0_pow_toWord]
    have hb0 : b0 = FreeGroup.mk [(true, true)] := rfl
    rw [hb0]
    rfl
  rw [hmk, FreeGroup.toWord_mk, reduce_eq_of_isRed hred]

private lemma z_mem_cones (n : ℕ) :
    z n ∈ cone (cayleyGraph genSet) (b0, 1) ∩ cone (cayleyGraph genSet) (b0, σ) := by
  have hz1 : (cayleyGraph genSet).dist 1 (z n) = n + 2 := by
    have h := dist_eq_wordLen_of_eq_or_b 1 (z n) (Or.inl rfl)
    simpa [z_wordLen] using h
  have hb0_1 : (cayleyGraph genSet).dist 1 (b0, (1 : C2)) = 1 := by
    have h := dist_eq_wordLen_of_eq_or_b 1 (b0, (1 : C2)) (Or.inl rfl)
    simpa [wordLen, b0, FreeGroup.toWord_of] using h
  have hb1_1 : (cayleyGraph genSet).dist 1 (b0, σ) = 1 := by
    have h := dist_eq_wordLen_of_eq_or_b 1 (b0, σ)
      (Or.inr ⟨(true, true), by simp [b0, FreeGroup.toWord_of], rfl⟩)
    simpa [wordLen, b0, FreeGroup.toWord_of] using h
  have hmul : b0⁻¹ * (z n).1 = a0 ^ n * b0 := by
    dsimp [z]; group
  have hb0_z : (cayleyGraph genSet).dist (b0, (1 : C2)) (z n) = n + 1 := by
    have h := dist_eq_wordLen_of_eq_or_b (b0, (1 : C2)) (z n) (Or.inl rfl)
    have hl : wordLen ((b0, (1 : C2)).1⁻¹ * (z n).1) = n + 1 := by
      change wordLen (b0⁻¹ * (z n).1) = n + 1
      rw [hmul]
      unfold wordLen
      rw [aPow_b_toWord]
      simp
    omega
  have hb1_z : (cayleyGraph genSet).dist (b0, σ) (z n) = n + 1 := by
    have hhas : ∃ q ∈ ((b0, σ).1⁻¹ * (z n).1).toWord, q.1 = true := by
      change ∃ q ∈ (b0⁻¹ * (z n).1).toWord, q.1 = true
      rw [hmul, aPow_b_toWord]
      exact ⟨(true, true), by simp, rfl⟩
    have h := dist_eq_wordLen_of_eq_or_b (b0, σ) (z n) (Or.inr hhas)
    have hl : wordLen ((b0, σ).1⁻¹ * (z n).1) = n + 1 := by
      change wordLen (b0⁻¹ * (z n).1) = n + 1
      rw [hmul]
      unfold wordLen
      rw [aPow_b_toWord]
      simp
    omega
  refine ⟨?_, ?_⟩ <;> simp only [cone, Set.mem_ofPred_eq] <;> omega

private lemma list_prefix_replicate_append {α : Type*} (x y : α) :
    ∀ (n : ℕ) (xs : List α), xs <+: List.replicate n x ++ [y] →
      (xs.length ≤ n → xs = List.replicate xs.length x) ∧
      (n + 1 ≤ xs.length → xs = List.replicate n x ++ [y])
  | 0, [], _ => ⟨fun _ => rfl, fun h => by simp at h⟩
  | 0, a :: xs, h => by
    simp only [List.replicate_zero, List.nil_append] at h
    rcases h with ⟨t, ht⟩
    cases xs with
    | nil =>
      simp only [List.singleton_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, _⟩
      exact ⟨fun h0 => by simp at h0, fun _ => rfl⟩
    | cons b ys =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨_, ht'⟩
      cases ht'
  | n + 1, [], _ => ⟨fun _ => rfl, fun h => by simp at h⟩
  | n + 1, a :: xs, h => by
    simp only [List.replicate_succ, List.cons_append] at h
    rcases h with ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    rcases ht with ⟨hax, ht'⟩
    have ih := list_prefix_replicate_append x y n xs ⟨t, ht'⟩
    rw [hax]
    refine ⟨fun hle => ?_, fun hge => ?_⟩
    · simp only [List.length_cons] at hle ⊢
      rw [List.replicate_succ]
      exact congrArg (x :: ·) (ih.1 (by omega))
    · simp only [List.length_cons] at hge
      rw [List.replicate_succ, List.cons_append]
      exact congrArg (x :: ·) (ih.2 (by omega))

private lemma prefix_of_z_toWord {L : List (Bool × Bool)} {n : ℕ}
    (hpre : L <+: (z n).1.toWord) :
    L = [] ∨ (∃ m : ℕ, m ≤ n ∧ L = (true, true) :: List.replicate m (false, true)) ∨
      L = (z n).1.toWord := by
  rw [z_toWord] at hpre ⊢
  rcases hpre with ⟨t, ht⟩
  cases L with
  | nil => exact Or.inl rfl
  | cons p xs =>
    simp only [List.cons_append, List.cons.injEq] at ht
    rcases ht with ⟨rfl, ht'⟩
    have hsplit := list_prefix_replicate_append (false, true) (true, true) n xs ⟨t, ht'⟩
    by_cases hlen : xs.length ≤ n
    · right; left
      have hrep := hsplit.1 hlen
      refine ⟨xs.length, hlen, ?_⟩
      rw [← hrep]
    · right; right
      rw [hsplit.2 (by omega)]

private lemma only_z_in_cones {n : ℕ} {r : G}
    (hr : r ∈ cone (cayleyGraph genSet) (b0, 1) ∩ cone (cayleyGraph genSet) (b0, σ))
    (hz : z n ∈ cone (cayleyGraph genSet) r) : r = z n := by
  have hz1 : (cayleyGraph genSet).dist 1 (z n) = n + 2 := by
    have h := dist_eq_wordLen_of_eq_or_b 1 (z n) (Or.inl rfl)
    simpa [z_wordLen] using h
  simp only [cone, Set.mem_inter_iff, Set.mem_ofPred_eq] at hr hz
  rcases hr with ⟨hr0, hr1⟩
  have hr_le : wordLen r.1 ≤ (cayleyGraph genSet).dist 1 r := by
    simpa [wordLen] using (dist_bounds 1 r).1
  have hrz_le : wordLen (r.1⁻¹ * (z n).1) ≤ (cayleyGraph genSet).dist r (z n) :=
    (dist_bounds r (z n)).1
  have htri : wordLen (z n).1 ≤ wordLen r.1 + wordLen (r.1⁻¹ * (z n).1) := by
    have hmul : (z n).1 = r.1 * (r.1⁻¹ * (z n).1) := by group
    conv_lhs => rw [hmul]
    exact wordLen_mul_le _ _
  have heq_len : wordLen r.1 + wordLen (r.1⁻¹ * (z n).1) = n + 2 := by
    rw [z_wordLen] at htri
    omega
  have hdr : (cayleyGraph genSet).dist 1 r = wordLen r.1 := by omega
  have hdrz : (cayleyGraph genSet).dist r (z n) = wordLen (r.1⁻¹ * (z n).1) := by omega
  have hlcp : lcp r.1.toWord (z n).1.toWord = r.1.toWord.length := by
    have hinv := wordLen_inv_mul_eq r.1 (z n).1
    have hle := lcp_le_left r.1.toWord (z n).1.toWord
    have hzn : wordLen (z n).1 = n + 2 := z_wordLen n
    unfold wordLen at heq_len hinv hzn
    rw [hzn] at hinv
    omega
  have hpre : r.1.toWord <+: (z n).1.toWord := prefix_of_lcp_eq hlcp
  rcases prefix_of_z_toWord hpre with hnil | ⟨m, _, hm⟩ | hfull
  · have hr1_eq : r.1 = 1 := by
      rw [← FreeGroup.mk_toWord (x := r.1), hnil]
      rfl
    have hd0 : (cayleyGraph genSet).dist 1 r = 0 := by
      rw [hdr]
      simp [wordLen, hr1_eq]
    have hb0_1 : (cayleyGraph genSet).dist 1 (b0, (1 : C2)) = 1 := by
      have h := dist_eq_wordLen_of_eq_or_b 1 (b0, (1 : C2)) (Or.inl rfl)
      simpa [wordLen, b0, FreeGroup.toWord_of] using h
    omega
  · have hr1_eq : r.1 = b0 * a0 ^ m := by
      rw [← FreeGroup.mk_toWord (x := r.1), hm, ← b0_aPow_toWord m, FreeGroup.mk_toWord]
    have hlen_r : wordLen r.1 = m + 1 := by
      unfold wordLen; rw [hm]; simp
    have hno : ∀ q ∈ (a0 ^ m).toWord, q.1 = false := by
      rw [a0_pow_toWord]
      intro q hq
      rcases List.mem_replicate.1 hq with ⟨_, rfl⟩
      rfl
    have hmul_b : b0⁻¹ * r.1 = a0 ^ m := by
      rw [hr1_eq]; group
    rcases c2_cases r.2 with hc1 | hcσ
    · have hdist_b1 : (cayleyGraph genSet).dist (b0, σ) r = m + 2 := by
        have hne : (b0, σ).2 ≠ r.2 := by dsimp; rw [hc1]; exact σ_ne_one
        have h := dist_eq_wordLen_add_two (b0, σ) r hne (by
          change ∀ q ∈ (b0⁻¹ * r.1).toWord, q.1 = false
          rw [hmul_b]; exact hno)
        have hl : wordLen ((b0, σ).1⁻¹ * r.1) = m := by
          change wordLen (b0⁻¹ * r.1) = m
          rw [hmul_b]
          unfold wordLen
          rw [a0_pow_toWord]
          simp
        omega
      have hb1_1 : (cayleyGraph genSet).dist 1 (b0, σ) = 1 := by
        have h := dist_eq_wordLen_of_eq_or_b 1 (b0, σ)
          (Or.inr ⟨(true, true), by simp [b0, FreeGroup.toWord_of], rfl⟩)
        simpa [wordLen, b0, FreeGroup.toWord_of] using h
      omega
    · have hdist_b0 : (cayleyGraph genSet).dist (b0, (1 : C2)) r = m + 2 := by
        have hne : (b0, (1 : C2)).2 ≠ r.2 := by dsimp; rw [hcσ]; exact σ_ne_one.symm
        have h := dist_eq_wordLen_add_two (b0, (1 : C2)) r hne (by
          change ∀ q ∈ (b0⁻¹ * r.1).toWord, q.1 = false
          rw [hmul_b]; exact hno)
        have hl : wordLen ((b0, (1 : C2)).1⁻¹ * r.1) = m := by
          change wordLen (b0⁻¹ * r.1) = m
          rw [hmul_b]
          unfold wordLen
          rw [a0_pow_toWord]
          simp
        omega
      have hb0_1 : (cayleyGraph genSet).dist 1 (b0, (1 : C2)) = 1 := by
        have h := dist_eq_wordLen_of_eq_or_b 1 (b0, (1 : C2)) (Or.inl rfl)
        simpa [wordLen, b0, FreeGroup.toWord_of] using h
      omega
  · have hr1_eq : r.1 = (z n).1 := by
      rw [← FreeGroup.mk_toWord (x := r.1), hfull, FreeGroup.mk_toWord]
    rcases c2_cases r.2 with hc1 | hcσ
    · ext <;> [exact hr1_eq; exact hc1]
    · exfalso
      have hne : r.2 ≠ (z n).2 := by dsimp [z]; rw [hcσ]; exact σ_ne_one
      have hno : ∀ q ∈ (r.1⁻¹ * (z n).1).toWord, q.1 = false := by
        rw [hr1_eq, inv_mul_cancel]
        simp
      have h := dist_eq_wordLen_add_two r (z n) hne hno
      omega

private lemma main_proof :
    ¬ ∀ (G : Type) [Group G] (S : Finset G),
      (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
      FourPointHyperbolic (cayleyGraph S) →
      ∀ x y : G, ∃ roots : Finset G,
        cone (cayleyGraph S) x ∩ cone (cayleyGraph S) y =
          ⋃ z ∈ roots, cone (cayleyGraph S) z := by
  intro hfor
  rcases hfor G genSet genSet_symm genSet_closure cayleyGraph_hyperbolic (b0, 1) (b0, σ) with
    ⟨roots, hroots⟩
  have hz_mem : ∀ n : ℕ, z n ∈ roots := by
    intro n
    have hz := z_mem_cones n
    rw [hroots, Set.mem_iUnion₂] at hz
    rcases hz with ⟨r, hr_mem, hz_cone⟩
    have hr_inter : r ∈ cone (cayleyGraph genSet) (b0, 1) ∩ cone (cayleyGraph genSet) (b0, σ) := by
      rw [hroots]
      refine Set.mem_iUnion₂.2 ⟨r, hr_mem, ?_⟩
      simp [cone]
    have heq := only_z_in_cones hr_inter hz_cone
    rwa [← heq]
  have hinj : Function.Injective z := by
    intro m n hmn
    have := congrArg (fun g : G => wordLen g.1) hmn
    rw [z_wordLen m, z_wordLen n] at this
    omega
  have hinf : (Set.range z).Infinite := Set.infinite_range_of_injective hinj
  have hsub : Set.range z ⊆ (roots : Set G) := by
    rintro _ ⟨n, rfl⟩
    exact hz_mem n
  exact hinf (roots.finite_toSet.subset hsub)

end OMA.P_mo_284442

/-- Affirmative proof of `OMA.S_mo_284442.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_284442.main := OMA.P_mo_284442.main_proof
