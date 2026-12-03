import OMAStatements.S_mo_13364
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace OMA.S_mo_13364

open Finset

section WorkBound

open Polynomial

private noncomputable def budget : Expr → Polynomial ℕ
  | .lit n => C n + 1
  | .var _ => X + 1
  | .read t r c => X + 1 + (budget t + budget r + budget c)
  | .add a b => budget a + budget b + 1 + (budget a + budget b)
  | .mul a b => budget a * budget b + 1 + (budget a + budget b)
  | .sub a b => budget a + 1 + (budget a + budget b)
  | .ifEq a b y n | .ifLe a b y n =>
      budget y + budget n + 1 + (budget a + budget b + budget y + budget n)
  | .sum bound body =>
      let loop := budget bound * (budget body).comp (X + budget bound)
      loop + 1 + (budget bound + loop)

private theorem eval_le_work (e : Expr) (input : ℕ → ℕ → ℕ → ℕ) (vars : List ℕ) :
    e.eval input vars ≤ e.work input vars := by
  unfold Expr.work
  omega

private theorem work_le_budget (e : Expr) (input : ℕ → ℕ → ℕ → ℕ) (B : ℕ) (vars : List ℕ)
    (hinput : ∀ s r c, input s r c ≤ B) (hvars : ∀ x ∈ vars, x ≤ B) :
    e.work input vars ≤ (budget e).eval B := by
  induction e generalizing B vars with
  | lit n => simp [Expr.work, Expr.eval, budget]
  | var i =>
    have hv : vars[i]?.getD 0 ≤ B := by
      cases h : vars[i]? with
      | none => exact Nat.zero_le _
      | some x => exact hvars x (List.mem_of_getElem? h)
    simp only [Expr.work, Expr.eval, budget, add_zero, eval_add, eval_X, eval_one]
    omega
  | read t r c ht hr hc =>
    have he := hinput (t.eval input vars) (r.eval input vars) (c.eval input vars)
    have ht' := ht B vars hinput hvars
    have hr' := hr B vars hinput hvars
    have hc' := hc B vars hinput hvars
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_X, eval_one]
    omega
  | add a b ha hb =>
    have hva := eval_le_work a input vars
    have hvb := eval_le_work b input vars
    have ha' := ha B vars hinput hvars
    have hb' := hb B vars hinput hvars
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_one]
    omega
  | mul a b ha hb =>
    have ha' := ha B vars hinput hvars
    have hb' := hb B vars hinput hvars
    have hm := Nat.mul_le_mul ((eval_le_work a input vars).trans ha')
      ((eval_le_work b input vars).trans hb')
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_mul, eval_one]
    omega
  | sub a b ha hb =>
    have hva := eval_le_work a input vars
    have ha' := ha B vars hinput hvars
    have hb' := hb B vars hinput hvars
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_one]
    omega
  | ifEq a b y n ha hb hy hn | ifLe a b y n ha hb hy hn =>
    have hvy := eval_le_work y input vars
    have hvn := eval_le_work n input vars
    have ha' := ha B vars hinput hvars
    have hb' := hb B vars hinput hvars
    have hy' := hy B vars hinput hvars
    have hn' := hn B vars hinput hvars
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_one]
    split <;> omega
  | sum bound body hbound hbody =>
    let count := bound.eval input vars
    let P := (budget bound).eval B
    let Q := (budget body).eval (B + P)
    have hb : bound.work input vars ≤ P := hbound B vars hinput hvars
    have hc : count ≤ P := (eval_le_work bound input vars).trans hb
    have hloop : (∑ i ∈ range count, body.work input (i :: vars)) ≤ P * Q := by
      calc
        _ ≤ ∑ _ ∈ range count, Q := by
          apply sum_le_sum
          intro i hi
          simp only [mem_range] at hi
          apply hbody (B + P) (i :: vars)
          · exact fun s r c => (hinput s r c).trans (Nat.le_add_right B P)
          · intro v hv
            rcases List.mem_cons.mp hv with rfl | hv
            · omega
            · exact (hvars v hv).trans (Nat.le_add_right B P)
        _ = count * Q := by simp
        _ ≤ P * Q := Nat.mul_le_mul_right Q hc
    have hval : (∑ i ∈ range count, body.eval input (i :: vars)) ≤
        ∑ i ∈ range count, body.work input (i :: vars) :=
      sum_le_sum fun i _ => eval_le_work body input (i :: vars)
    simp only [Expr.work, Expr.eval, budget, eval_add, eval_mul, eval_comp, eval_X, eval_one]
    change (∑ i ∈ range count, body.eval input (i :: vars)) + 1 +
      (bound.work input vars + ∑ i ∈ range count, body.work input (i :: vars)) ≤
      P * Q + 1 + (P + P * Q)
    omega

private theorem expression_work (e : Expr) : e.hasPolynomialWork :=
  ⟨budget e, fun B input vars => work_le_budget e input B vars⟩

end WorkBound

private def collisionExpr : Expr :=
  .sum (.var 0) <| .sum (.var 3) <| .sum (.var 4) <|
    .ifEq (.var 0) (.var 1) (.lit 0) <|
      .ifEq (.read (.lit 1) (.var 2) (.var 0)) (.read (.lit 1) (.var 2) (.var 1))
        (.lit 1) (.lit 0)

private def firstExpr : Expr :=
  .sum (.var 0) <| .sum (.var 3) <|
    .ifEq (.var 1) (.lit 0)
      (.ifEq (.read (.lit 1) (.var 1) (.var 0)) (.var 0) (.lit 0) (.lit 1)) (.lit 0)

private def costExpr : Expr :=
  .sum (.var 2) <| .sum (.var 2) <|
    .ifEq (.sum (.var 2) <|
      .ifEq (.read (.lit 1) (.var 0) (.read (.lit 0) (.var 0) (.var 1))) (.var 2)
        (.lit 1) (.lit 0)) (.lit 0) (.lit 0) (.lit 1)

private def verifyExpr : Expr :=
  .ifEq (.add collisionExpr firstExpr) (.lit 0)
    (.ifLe costExpr (.var 3) (.lit 1) (.lit 0)) (.lit 0)

section Verifier

variable {k n p t : ℕ} (I : Instance k n p) (a : Fin k → Fin p → Fin p)

@[local simp] private theorem readBlock (j : Fin k) (x : Fin n) :
    verifierInput I a 0 j.val x.val = (I.block j x).val := by
  simp [verifierInput, j.isLt, x.isLt]

@[local simp] private theorem readCert (j : Fin k) (i : Fin p) :
    verifierInput I a 1 j.val i.val = (a j i).val := by
  simp [verifierInput, j.isLt, i.isLt]

private theorem collisions_zero :
    collisionExpr.eval (verifierInput I a) [k, n, p, t] = 0 ↔
      ∀ j, Function.Injective (a j) := by
  classical
  have he : collisionExpr.eval (verifierInput I a) [k, n, p, t] =
      ∑ j : Fin k, ∑ y : Fin p, ∑ z : Fin p,
        if z = y then 0 else if a j z = a j y then 1 else 0 := by
    simp [collisionExpr, Expr.eval, ← Fin.sum_univ_eq_sum_range, Fin.ext_iff]
  rw [he]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_implies]
  constructor
  · intro h j x y hxy
    by_contra hne
    simpa [hne, hxy] using h j y x
  · intro h j y z
    by_cases hzy : z = y
    · simp [hzy]
    · have hn : a j z ≠ a j y := fun heq => hzy (h j heq)
      simp [hzy, hn]

private theorem first_zero : firstExpr.eval (verifierInput I a) [k, n, p, t] = 0 ↔
    ∀ (j : Fin k), j.val = 0 → ∀ y, a j y = y := by
  classical
  have he : firstExpr.eval (verifierInput I a) [k, n, p, t] =
      ∑ j : Fin k, ∑ y : Fin p,
        if j.val = 0 then (if a j y = y then 0 else 1) else 0 := by
    simp only [firstExpr, Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ← Fin.sum_univ_eq_sum_range]
    simp [Fin.ext_iff]
  rw [he]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_implies]
  constructor
  · intro h j hj y
    specialize h j y
    by_contra hne
    simp [hj, hne] at h
  · intro h j y
    by_cases hj : j.val = 0
    · simp [hj, h j hj]
    · simp [hj]

private def arrayCost : ℕ :=
  open Classical in
  ∑ i : Fin p, (univ.filter fun x : Fin n => ∃ j, a j (I.block j x) = i).card

private theorem cost_eval : costExpr.eval (verifierInput I a) [k, n, p, t] = arrayCost I a := by
  classical
  have he : costExpr.eval (verifierInput I a) [k, n, p, t] =
      ∑ i : Fin p, ∑ x : Fin n,
        if (∑ j : Fin k, if a j (I.block j x) = i then 1 else 0) = 0 then 0 else 1 := by
    simp only [costExpr, Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, ← Fin.sum_univ_eq_sum_range]
    simp [Fin.ext_iff]
  rw [he]
  unfold arrayCost
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  refine sum_congr rfl fun x _ => ?_
  have hz : (∑ j : Fin k, if a j (I.block j x) = i then 1 else 0) = 0 ↔
      ¬ ∃ j, a j (I.block j x) = i := by
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ, true_implies, not_exists]
    simp
  by_cases h : ∃ j, a j (I.block j x) = i
  · have hn := fun hs => (hz.mp hs) h
    rw [if_neg hn, if_pos h]
  · simp [h, hz.mpr h]

private theorem verifier : hasVerifier := by
  classical
  refine ⟨verifyExpr, expression_work _, fun k n p t I => ?_⟩
  have check (a : Fin k → Fin p → Fin p) : verifyExpr.eval (verifierInput I a) [k, n, p, t] = 1 ↔
      (∀ j, Function.Injective (a j)) ∧
      (∀ (j : Fin k), j.val = 0 → ∀ y, a j y = y) ∧ arrayCost I a ≤ t := by
    change (if collisionExpr.eval (verifierInput I a) [k, n, p, t] +
      firstExpr.eval (verifierInput I a) [k, n, p, t] = 0 then
      (if costExpr.eval (verifierInput I a) [k, n, p, t] ≤ t then 1 else 0) else 0) = 1 ↔ _
    simp only [Nat.add_eq_zero_iff, collisions_zero, first_zero, cost_eval]
    by_cases hcost : arrayCost I a ≤ t <;> simp [hcost]
  constructor
  · rintro ⟨a, hfirst, hcost⟩
    exact ⟨fun j => a j, (check _).2 ⟨fun j => (a j).injective,
      fun j hj y => by simp [hfirst j hj], hcost⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨hinj, hfirst, hcost⟩ := (check a).1 ha
    let b (j : Fin k) : Equiv.Perm (Fin p) :=
      Equiv.ofBijective (a j) ⟨hinj j, Finite.surjective_of_injective (hinj j)⟩
    exact ⟨b, fun j hj => Equiv.ext (hfirst j hj), hcost⟩

end Verifier


-- Use an extra label in every partition. Anchor rows force these labels to
-- agree. Filler rows give every vertex label a nonempty part.
private abbrev Fillers (q : ℕ) := Fin 3 × Fin q
private abbrev Pairs (q : ℕ) := Fin 3 × (Fin q × Fin q)
private abbrev OtherRows (q : ℕ) := Fillers q ⊕ Pairs q
private abbrev Anchors (q : ℕ) := Fin 1 ⊕ (Fin 3 × OtherRows q)
private abbrev Rows (q : ℕ) := Anchors q ⊕ OtherRows q

private def shape : Shape :=
  let others := Shape.sum (.prod (.fixed 3) .vertices) (.prod (.fixed 3) (.prod .vertices .vertices))
  .sum (.sum (.fixed 1) (.prod (.fixed 3) others)) others

private def leftPart (s : Fin 3) : Fin 3 := if s = 2 then 1 else 0
private def rightPart (s : Fin 3) : Fin 3 := if s = 0 then 1 else 2

-- Each present edge gets its endpoint labels and the extra label. An absent
-- edge uses the extra label in all three partitions.
private def table {q : ℕ} (G : Graph q) (j : Fin 3) : Rows q → Option (Fin q)
  | .inl _ => none
  | .inr (.inl (s, x)) => if j = s then some x else none
  | .inr (.inr (s, x, y)) =>
      if G s x y then
        if j = leftPart s then some x else if j = rightPart s then some y else none
      else none

private theorem table_onto {q : ℕ} (G : Graph q) (j : Fin 3) : Function.Surjective (table G j) := by
  intro x
  cases x with
  | none => exact ⟨.inl (.inl 0), rfl⟩
  | some x => exact ⟨.inr (.inl (j, x)), by simp [table]⟩

private def threeCard {α : Type*} [DecidableEq α] (x y z : α) : ℕ :=
  ({x, y, z} : Finset α).card

private theorem image_three {α : Type*} [DecidableEq α] (f : Fin 3 → α) :
    (univ.image f).card = threeCard (f 0) (f 1) (f 2) := by
  have h : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h]
  simp [threeCard]

private theorem threeCard_pos {α : Type*} [DecidableEq α] (x y z : α) :
    1 ≤ threeCard x y z := by
  exact card_pos.mpr ⟨x, by simp⟩

private theorem threeCard_bound {α : Type*} [DecidableEq α] (x y z : α) :
    threeCard x y z ≤ 3 := by
  unfold threeCard
  calc
    _ ≤ ({y, z} : Finset α).card + 1 := card_insert_le _ _
    _ ≤ (({z} : Finset α).card + 1) + 1 := Nat.add_le_add_right (card_insert_le _ _) _
    _ = 3 := by simp

private theorem threeCard_ge_two {α : Type*} [DecidableEq α] {x y z : α}
    (h : x ≠ y ∨ x ≠ z) : 2 ≤ threeCard x y z := by
  rcases h with h | h
  · calc
      2 = ({x, y} : Finset α).card := by simp [h, card_insert_of_notMem]
      _ ≤ threeCard x y z := card_le_card (by intro a ha; simp at ha ⊢; tauto)
  · calc
      2 = ({x, z} : Finset α).card := by simp [h, card_insert_of_notMem]
      _ ≤ threeCard x y z := card_le_card (by intro a ha; simp at ha ⊢; tauto)

private theorem some_some_none {α : Type*} [DecidableEq α] (x y : α) :
    threeCard (some x) (some y) none + (if x = y then 1 else 0) = 3 := by
  by_cases h : x = y
  · simp [threeCard, h, card_insert_of_notMem]
  · simp [threeCard, h, card_insert_of_notMem]

private theorem swap_tail {α : Type*} [DecidableEq α] (x y z : α) :
    threeCard x y z = threeCard x z y := by
  unfold threeCard
  congr 1
  ext a
  simp [or_comm]

private theorem rotate_card {α : Type*} [DecidableEq α] (x y z : α) :
    threeCard x y z = threeCard y z x := by
  unfold threeCard
  congr 1
  ext a
  simp [or_left_comm, or_comm]

private def cost3 {q : ℕ} (G : Graph q) (a : Fin 3 → Equiv.Perm (Option (Fin q))) : ℕ :=
  ∑ r : Rows q, threeCard (a 0 (table G 0 r)) (a 1 (table G 1 r)) (a 2 (table G 2 r))

private def anchorCount (q : ℕ) := 1 + 3 * (3 * q + 3 * (q * q))

private def edgeBase {q : ℕ} (G : Graph q) (s : Fin 3) (x y : Fin q) : ℕ :=
  if G s x y then 3 else 1

private def base {q : ℕ} (G : Graph q) : ℕ :=
  anchorCount q + 6 * q + ∑ s : Fin 3, ∑ x : Fin q, ∑ y : Fin q, edgeBase G s x y

private def cutoff {q : ℕ} (G : Graph q) : ℕ := base G - 3 * q

private theorem anchor_card (q : ℕ) : Fintype.card (Anchors q) = anchorCount q := by
  simp [anchorCount]

private theorem cutoff_lt_double {q : ℕ} (G : Graph q) : cutoff G < 2 * anchorCount q := by
  have h : (∑ s : Fin 3, ∑ x : Fin q, ∑ y : Fin q, edgeBase G s x y) ≤ 3 * (3 * (q * q)) := by
    calc
      _ ≤ ∑ _s : Fin 3, ∑ _x : Fin q, ∑ _y : Fin q, 3 := by
        apply sum_le_sum
        intro s _
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        simp only [edgeBase]
        split <;> decide
      _ = _ := by simp; ring
  unfold cutoff base anchorCount
  omega

private theorem anchors_fixed {q : ℕ} {G : Graph q}
    {a : Fin 3 → Equiv.Perm (Option (Fin q))} (ha : a 0 = Equiv.refl _)
    (hc : cost3 G a ≤ cutoff G) : a 1 none = none ∧ a 2 none = none := by
  have ha0 : a 0 none = none := by simp [ha]
  by_contra hn
  have htwo : 2 ≤ threeCard (a 0 none) (a 1 none) (a 2 none) := by
    apply threeCard_ge_two
    rw [ha0]
    tauto
  have hcost : 2 * anchorCount q ≤ cost3 G a := by
    unfold cost3
    rw [Fintype.sum_sum_type]
    calc
      2 * anchorCount q = ∑ _r : Anchors q, 2 := by
        rw [sum_const, card_univ, anchor_card, nsmul_eq_mul, Nat.mul_comm]
        rfl
      _ ≤ ∑ r : Anchors q, threeCard (a 0 (table G 0 (.inl r)))
          (a 1 (table G 1 (.inl r))) (a 2 (table G 2 (.inl r))) := by
        exact sum_le_sum fun _ _ => htwo
      _ ≤ _ := Nat.le_add_right _ _
  exact (not_le_of_gt (cutoff_lt_double G)) (hcost.trans hc)

private def alignment {q : ℕ} (a b : Equiv.Perm (Fin q)) (j : Fin 3) :
    Equiv.Perm (Option (Fin q)) :=
  if j = 1 then a.symm.optionCongr else if j = 2 then b.symm.optionCongr else Equiv.refl _

@[local simp] private theorem option_symm_apply {α β : Type*} (e : α ≃ β) (x : Option β) :
    e.optionCongr.symm x = x.map e.symm := rfl

private def mate {q : ℕ} (a b : Equiv.Perm (Fin q)) (s : Fin 3) (x : Fin q) : Fin q :=
  if s = 0 then a x else if s = 1 then b x else b (a.symm x)

-- A present edge saves one unit of union cost when its endpoints are aligned.
private def saved {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q))
    (s : Fin 3) (x y : Fin q) : ℕ :=
  if y = mate a b s x then (G s x y).toNat else 0

private theorem filler_cost {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q))
    (s : Fin 3) (x : Fin q) :
    let r : Rows q := .inr (.inl (s, x))
    threeCard (alignment a b 0 (table G 0 r)) (alignment a b 1 (table G 1 r))
      (alignment a b 2 (table G 2 r)) = 2 := by
  fin_cases s <;> simp [alignment, table, threeCard, card_insert_of_notMem]

private theorem pair_cost {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q))
    (s : Fin 3) (x y : Fin q) :
    let r : Rows q := .inr (.inr (s, x, y))
    threeCard (alignment a b 0 (table G 0 r)) (alignment a b 1 (table G 1 r))
      (alignment a b 2 (table G 2 r)) + saved G a b s x y = edgeBase G s x y := by
  fin_cases s
  · cases h : G 0 x y
    · simp [alignment, table, saved, edgeBase, threeCard, h]
    · have he : x = a.symm y ↔ y = a x := by
        rw [Equiv.eq_symm_apply]
        exact eq_comm
      simpa [alignment, table, saved, edgeBase, mate, leftPart, rightPart, h, he] using
        some_some_none x (a.symm y)
  · cases h : G 1 x y
    · simp [alignment, table, saved, edgeBase, threeCard, h]
    · have he : x = b.symm y ↔ y = b x := by
        rw [Equiv.eq_symm_apply]
        exact eq_comm
      simpa [alignment, table, saved, edgeBase, mate, leftPart, rightPart, h, he,
        swap_tail (some x) none (some (b.symm y))] using some_some_none x (b.symm y)
  · cases h : G 2 x y
    · simp [alignment, table, saved, edgeBase, threeCard, h]
    · have he : a.symm x = b.symm y ↔ y = b (a.symm x) := by
        rw [Equiv.eq_symm_apply]
        exact eq_comm
      simpa [alignment, table, saved, edgeBase, mate, leftPart, rightPart, h, he,
        rotate_card none (some (a.symm x)) (some (b.symm y))] using some_some_none (a.symm x) (b.symm y)

private theorem cost_plus_savings {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q)) :
    cost3 G (alignment a b) + (∑ s : Fin 3, ∑ x : Fin q, ∑ y : Fin q, saved G a b s x y) = base G := by
  unfold cost3 base
  rw [Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type (fun r : OtherRows q => threeCard
    (alignment a b 0 (table G 0 (.inr r))) (alignment a b 1 (table G 1 (.inr r)))
    (alignment a b 2 (table G 2 (.inr r))))]
  have han : (∑ r : Anchors q,
      threeCard (alignment a b 0 (table G 0 (.inl r))) (alignment a b 1 (table G 1 (.inl r)))
        (alignment a b 2 (table G 2 (.inl r)))) = anchorCount q := by
    have hc (r : Anchors q) : threeCard (alignment a b 0 (table G 0 (.inl r)))
        (alignment a b 1 (table G 1 (.inl r))) (alignment a b 2 (table G 2 (.inl r))) = 1 := by
      simp [alignment, table, threeCard]
    simp only [hc, sum_const, card_univ, anchor_card, nsmul_eq_mul, mul_one]
    rfl
  have hfill : (∑ r : Fillers q,
      threeCard (alignment a b 0 (table G 0 (.inr (.inl r)))) (alignment a b 1 (table G 1 (.inr (.inl r))))
        (alignment a b 2 (table G 2 (.inr (.inl r))))) = 6 * q := by
    rw [Fintype.sum_prod_type]
    simp only [filler_cost, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 3 * (q * 2) = 6 * q
    omega
  rw [han, hfill, ← Nat.add_assoc (anchorCount q) (6 * q), Nat.add_assoc (anchorCount q + 6 * q)]
  congr 1
  simp only [Fintype.sum_prod_type, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _ => pair_cost G a b s x y

private theorem saving_sum {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q)) :
    (∑ s : Fin 3, ∑ x : Fin q, ∑ y : Fin q, saved G a b s x y) =
      ∑ x : Fin q, ((G 0 x (a x)).toNat + (G 1 x (b x)).toNat + (G 2 (a x) (b x)).toNat) := by
  have h (s : Fin 3) (x : Fin q) :
      (∑ y : Fin q, saved G a b s x y) = (G s x (mate a b s x)).toNat := by
    simp [saved, sum_ite_eq']
  have h₀ (x : Fin q) : mate a b 0 x = a x := by simp [mate]
  have h₁ (x : Fin q) : mate a b 1 x = b x := by simp [mate]
  have h₂ (x : Fin q) : mate a b 2 x = b (a.symm x) := by simp [mate]
  simp only [h, Fin.sum_univ_three, h₀, h₁, h₂]
  have he := Equiv.sum_comp a (fun x => (G 2 x (b (a.symm x))).toNat)
  simp only [Equiv.symm_apply_apply] at he
  rw [sum_add_distrib, sum_add_distrib, he]

private theorem enough_hits {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q)) :
    (3 * q ≤ ∑ x : Fin q, ((G 0 x (a x)).toNat + (G 1 x (b x)).toNat + (G 2 (a x) (b x)).toNat)) ↔
      ∀ x, G 0 x (a x) = true ∧ G 1 x (b x) = true ∧ G 2 (a x) (b x) = true := by
  let hits (x : Fin q) := (G 0 x (a x)).toNat + (G 1 x (b x)).toNat + (G 2 (a x) (b x)).toNat
  have h3 (x : Fin q) : hits x ≤ 3 := by
    simp only [hits]
    cases G 0 x (a x) <;> cases G 1 x (b x) <;> cases G 2 (a x) (b x) <;> decide
  have he (x : Fin q) : hits x = 3 ↔
      G 0 x (a x) = true ∧ G 1 x (b x) = true ∧ G 2 (a x) (b x) = true := by
    simp only [hits]
    cases G 0 x (a x) <;> cases G 1 x (b x) <;> cases G 2 (a x) (b x) <;> decide
  have hc : (∑ _ : Fin q, 3) = 3 * q := by simp [Nat.mul_comm]
  change (3 * q ≤ ∑ x, hits x) ↔ _
  constructor
  · intro h x
    apply (he x).1
    by_contra hn
    have hs : (∑ x, hits x) < ∑ _ : Fin q, 3 :=
      sum_lt_sum (fun x _ => h3 x) ⟨x, mem_univ _, lt_of_le_of_ne (h3 x) hn⟩
    exact (not_lt_of_ge h) (hc ▸ hs)
  · intro h
    simp only [fun x => (he x).2 (h x), hc, le_refl]

private theorem aligned_cost_iff {q : ℕ} (G : Graph q) (a b : Equiv.Perm (Fin q)) :
    cost3 G (alignment a b) ≤ cutoff G ↔
      ∀ x, G 0 x (a x) = true ∧ G 1 x (b x) = true ∧ G 2 (a x) (b x) = true := by
  have hs := cost_plus_savings G a b
  rw [saving_sum] at hs
  have hbase : 3 * q ≤ base G := by unfold base; omega
  rw [cutoff, Nat.le_sub_iff_add_le hbase, ← enough_hits]
  omega

private theorem cost3_iff {q : ℕ} (G : Graph q) : trianglePartition G ↔
    ∃ c : Fin 3 → Equiv.Perm (Option (Fin q)), c 0 = Equiv.refl _ ∧ cost3 G c ≤ cutoff G := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨alignment a b, by simp [alignment], (aligned_cost_iff G a b).2 h⟩
  · rintro ⟨c, hzero, hc⟩
    obtain ⟨h₁, h₂⟩ := anchors_fixed hzero hc
    have hremove₁ : (Equiv.removeNone (c 1)).optionCongr = c 1 := by simp [h₁, Equiv.Perm.one_def]
    have hremove₂ : (Equiv.removeNone (c 2)).optionCongr = c 2 := by simp [h₂, Equiv.Perm.one_def]
    let a := (Equiv.removeNone (c 1)).symm
    let b := (Equiv.removeNone (c 2)).symm
    have he : c = alignment a b := by
      funext j
      fin_cases j <;> simp [alignment, hzero, a, b, hremove₁, hremove₂]
    exact ⟨a, b, (aligned_cost_iff G a b).1 (he ▸ hc)⟩

-- Each additional partition duplicates the first partition.
private def kindNat (j : ℕ) := if j = 1 then 1 else if j = 2 then 2 else 0

private def kind {k : ℕ} (j : Fin k) : Fin 3 :=
  ⟨kindNat j.val, by
    unfold kindNat
    split
    · decide
    · split <;> decide⟩

private def firstThree {k : ℕ} (hk : 3 ≤ k) (j : Fin 3) : Fin k := Fin.castLE hk j

private theorem kind_firstThree {k : ℕ} (hk : 3 ≤ k) (j : Fin 3) : kind (firstThree hk j) = j := by
  fin_cases j <;> rfl

private theorem kind_zero {k : ℕ} (j : Fin k) (hj : j.val = 0) : kind j = 0 := by
  apply Fin.ext
  simp [kind, kindNat, hj]

private def clustering {q n k : ℕ} (G : Graph q) (e : Fin n ≃ Rows q) : Instance k n (q + 1) where
  block j x := (finSuccEquiv q).symm (table G (kind j) (e x))
  onto j := (finSuccEquiv q).symm.surjective.comp ((table_onto G (kind j)).comp e.surjective)

private theorem cost_by_rows {k n p : ℕ} (I : Instance k n p) (a : Fin k → Equiv.Perm (Fin p)) :
    unionCost I a = ∑ x : Fin n, (univ.image fun j : Fin k => a j (I.block j x)).card := by
  classical
  unfold unionCost
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have he : (univ.filter fun i => ∃ j, a j (I.block j x) = i) =
      univ.image (fun j : Fin k => a j (I.block j x)) := by
    ext i
    simp
  rw [← he, card_filter]

private theorem clustering_cost {q n k : ℕ} (G : Graph q) (e : Fin n ≃ Rows q)
    (a : Fin k → Equiv.Perm (Fin (q + 1))) :
    unionCost (clustering G e) a = ∑ r : Rows q, (univ.image fun j : Fin k =>
      (finSuccEquiv q).permCongr (a j) (table G (kind j) r)).card := by
  rw [cost_by_rows, ← e.sum_comp]
  refine sum_congr rfl fun x _ => ?_
  change (univ.image fun j : Fin k => a j ((finSuccEquiv q).symm (table G (kind j) (e x)))).card =
    (univ.image (fun j : Fin k => (finSuccEquiv q) (a j ((finSuccEquiv q).symm (table G (kind j) (e x)))))).card
  let f (j : Fin k) := a j ((finSuccEquiv q).symm (table G (kind j) (e x)))
  change (univ.image f).card = (univ.image ((finSuccEquiv q) ∘ f)).card
  rw [← image_image, card_image_of_injective _ (finSuccEquiv q).injective]

private theorem clustering_iff {q n k : ℕ} (hk : 3 ≤ k) (G : Graph q) (e : Fin n ≃ Rows q) :
    trianglePartition G ↔ accepts (clustering (k := k) G e) (cutoff G) := by
  rw [cost3_iff]
  constructor
  · rintro ⟨c, hc0, hc⟩
    let a (j : Fin k) := (finSuccEquiv q).symm.permCongr (c (kind j))
    refine ⟨a, fun j hj => ?_, ?_⟩
    · simp [a, kind_zero j hj, hc0]
    rw [clustering_cost]
    refine le_trans (le_of_eq ?_) hc
    unfold cost3
    refine sum_congr rfl fun r _ => ?_
    rw [← image_three (fun j => c j (table G j r))]
    congr 1
    ext z
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨kind j, by simpa [a] using hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨firstThree hk j, by simpa [a, kind_firstThree hk j] using hj⟩
  · rintro ⟨a, ha, hcost⟩
    let c (j : Fin 3) := (finSuccEquiv q).permCongr (a (firstThree hk j))
    refine ⟨c, ?_, ?_⟩
    · have hz : (firstThree hk 0).val = 0 := rfl
      simp [c, ha _ hz]
    rw [clustering_cost] at hcost
    refine le_trans ?_ hcost
    unfold cost3
    refine sum_le_sum fun r _ => ?_
    rw [← image_three (fun j => c j (table G j r))]
    apply card_le_card
    intro z hz
    obtain ⟨j, _, hj⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨firstThree hk j, mem_univ _, by simpa [c, kind_firstThree hk j] using hj⟩

private def kindExpr : Expr :=
  .ifEq (.var 1) (.lit 1) (.lit 1) (.ifEq (.var 1) (.lit 2) (.lit 2) (.lit 0))

private def labelExpr : Expr :=
  .ifEq (.var 2) (.lit 0) (.lit 0) <|
    .ifEq (.var 3) (.lit 0)
      (.ifEq kindExpr (.var 4) (.add (.var 5) (.lit 1)) (.lit 0)) <|
      .ifEq (.read (.var 4) (.var 5) (.var 6)) (.lit 1)
        (.ifEq kindExpr (.ifEq (.var 4) (.lit 2) (.lit 1) (.lit 0)) (.add (.var 5) (.lit 1))
          (.ifEq kindExpr (.ifEq (.var 4) (.lit 0) (.lit 1) (.lit 2)) (.add (.var 6) (.lit 1)) (.lit 0)))
        (.lit 0)

private def thresholdExpr : Expr :=
  let q := Expr.var 0
  let m := Expr.add (.lit 1) (.mul (.lit 3) (.add (.mul (.lit 3) q) (.mul (.lit 3) (.mul q q))))
  let edges := Expr.sum (.lit 3) <| .sum (.var 1) <| .sum (.var 2) <|
    .ifEq (.read (.var 2) (.var 1) (.var 0)) (.lit 1) (.lit 3) (.lit 1)
  .sub (.add (.add m (.mul (.lit 6) q)) edges) (.mul (.lit 3) q)

private def constructor : Constructor :=
  ⟨shape, .add (.var 0) (.lit 1), thresholdExpr, labelExpr⟩

@[local simp] private theorem readEdge {q : ℕ} (G : Graph q) (s : Fin 3) (x y : Fin q) :
    graphInput G s.val x.val y.val = (G s x y).toNat := by
  simp [graphInput, s.isLt, x.isLt, y.isLt]

private theorem cutoff_eval {q : ℕ} (G : Graph q) :
    thresholdExpr.eval (graphInput G) [q] = cutoff G := by
  have h (s : Fin 3) (x y : Fin q) : (if (G s x y).toNat = 1 then 3 else 1) = edgeBase G s x y := by
    cases hb : G s x y <;> simp [edgeBase, hb]
  simp only [thresholdExpr, Expr.eval, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, ← Fin.sum_univ_eq_sum_range, readEdge, h]
  rfl

private theorem label_eval {q k : ℕ} (G : Graph q) (j : Fin k) (r : Rows q) :
    labelExpr.eval (graphInput G) (q :: j.val :: shape.address r) =
      ((finSuccEquiv q).symm (table G (kind j) r)).val := by
  rcases r with r | (⟨s, x⟩ | ⟨s, x, y⟩)
  · simp [labelExpr, shape, Shape.address, Expr.eval, table]
  · simp [labelExpr, kindExpr, kind, kindNat, shape, Shape.address, Expr.eval, table, Fin.ext_iff]
    split_ifs <;> rfl
  · fin_cases s <;>
      simp [labelExpr, kindExpr, kind, kindNat, shape, Shape.address, Expr.eval, table,
        leftPart, rightPart, Fin.ext_iff, graphInput, x.isLt, y.isLt] <;>
      split_ifs <;> rfl

private theorem reduction : hasReduction := by
  classical
  let X : Polynomial ℕ := Polynomial.X
  let rows := 1 + 4 * (3 * X + 3 * (X * X))
  refine ⟨constructor, rows, expression_work _, expression_work _, expression_work _, fun k hk q G => ?_⟩
  let e := (Fintype.equivFin (Rows q)).symm
  have hn : Fintype.card (Rows q) = rows.eval q := by
    simp [rows, X]
    ring
  exact ⟨Fintype.card (Rows q), q + 1, cutoff G, clustering G e, e, hn, rfl,
    (cutoff_eval G).symm, fun j x => (label_eval G j (e x)).symm, clustering_iff hk G e⟩

end OMA.S_mo_13364

open OMA.S_mo_13364 in
theorem OMA.solution : type_of% @OMA.S_mo_13364.main := by
  exact ⟨verifier, reduction⟩
