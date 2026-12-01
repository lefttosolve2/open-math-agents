import OMAStatements.S_oeis_a266471
import Mathlib

namespace OMA.P_oeis_a266471

open OMA.S_oeis_a266471 Finset PowerSeries

abbrev R := Fin 4 → Fin 2

lemma lexle (r s : R) : toLex r ≤ toLex s ↔
    (r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ (r 2 < s 2 ∨ (r 2 = s 2 ∧ r 3 ≤ s 3)))))) := by
  rw [le_iff_lt_or_eq]
  change (∃ i, (∀ j, j < i → r j = s j) ∧ r i < s i) ∨ r = s ↔ _
  rw [funext_iff]
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, IsEmpty.exists_iff, IsEmpty.forall_iff]
  simp +decide only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue,
    false_imp_iff, true_imp_iff, and_true, true_and, or_false]
  rw [le_iff_lt_or_eq (a := r 3)]; tauto

lemma sumk {α : Type*} [AddCommMonoid α] (g : R → α) :
    ∑ s : R, g s = ∑ y0 : Fin 2, ∑ y1 : Fin 2, ∑ y2 : Fin 2, ∑ y3 : Fin 2, g ![y0, y1, y2, y3] := by
  let e : Fin 2 × Fin 2 × Fin 2 × Fin 2 ≃ R :=
    ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2], fun f => (f 0, f 1, f 2, f 3), fun p => by simp,
      fun f => by ext i; fin_cases i <;> rfl⟩
  rw [← e.sum_comp]; simp only [Fintype.sum_prod_type]; rfl

def adj (r s : R) : Prop := toLex r ≤ toLex s ∧ ∑ i, (s i : ℕ) ≤ ∑ i, (r i : ℕ)

def adjB (r s : R) : Bool :=
  decide ((r 0 < s 0 ∨ (r 0 = s 0 ∧ (r 1 < s 1 ∨ (r 1 = s 1 ∧ (r 2 < s 2 ∨ (r 2 = s 2 ∧ r 3 ≤ s 3)))))) ∧
    (s 0).1 + (s 1).1 + (s 2).1 + (s 3).1 ≤ (r 0).1 + (r 1).1 + (r 2).1 + (r 3).1)

lemma adj_iff (r s : R) : adj r s ↔ adjB r s = true := by
  simp only [adj, adjB, lexle, Fin.sum_univ_four, Fin.isValue, decide_eq_true_eq]

lemma lcons (a b : Fin 2) (l m : List (Fin 2)) : a :: l ≤ b :: m ↔ a < b ∨ (a = b ∧ l ≤ m) := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
  change (List.Lex (· < ·) _ _ ∨ _) ↔ (_ ∨ _ ∧ (List.Lex (· < ·) _ _ ∨ _))
  rw [List.cons_lex_cons_iff, List.cons.injEq]; tauto

lemma aux (b : Bool) (x y : Fin 2) (C : Prop) :
    (b = true → (x < y ∨ (x = y ∧ C))) ↔ (b = true → x ≤ y) ∧ ((b && decide (x = y)) = true → C) := by
  cases b
  · simp
  · simp only [true_imp_iff, Bool.true_and, decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun h => ⟨h.le, fun e => absurd e h.ne⟩) fun ⟨e, hc⟩ => ⟨e.le, fun _ => hc⟩,
      fun ⟨h, hc⟩ => (lt_or_eq_of_le h).elim .inl fun e => .inr ⟨e, hc e⟩⟩

open Classical in
noncomputable def LL : ℕ → Finset (List R)
  | 0 => {[]}
  | n + 1 => ((univ : Finset R) ×ˢ LL n).image fun p => p.1 :: p.2

lemma mem_LL (n : ℕ) (l : List R) : l ∈ LL n ↔ l.length = n := by
  classical
  induction n generalizing l with
  | zero => simp [LL]
  | succ n ih => cases l <;> simp [LL, ih]

def Q (b0 b1 b2 : Bool) (l : List R) : Prop :=
  l.IsChain adj ∧
    (b0 = true → l.map (· 0) ≤ l.map (· 1)) ∧
    (b1 = true → l.map (· 1) ≤ l.map (· 2)) ∧
    (b2 = true → l.map (· 2) ≤ l.map (· 3))

def okB (b0 b1 b2 : Bool) (r : R) : Bool :=
  (!b0 || decide (r 0 ≤ r 1)) && (!b1 || decide (r 1 ≤ r 2)) && (!b2 || decide (r 2 ≤ r 3))

lemma okB_iff (b0 b1 b2 : Bool) (r : R) :
    okB b0 b1 b2 r = true ↔ (b0 = true → r 0 ≤ r 1) ∧ (b1 = true → r 1 ≤ r 2) ∧ (b2 = true → r 2 ≤ r 3) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp [okB, and_assoc]

open Classical in
noncomputable def f (b0 b1 b2 : Bool) (n : ℕ) (r : R) : ℕ :=
  ((LL n).filter fun l => Q b0 b1 b2 (r :: l)).card

lemma card_cons (n : ℕ) (P : List R → Prop) [DecidablePred P] :
    ((LL (n + 1)).filter P).card = ∑ s : R, ((LL n).filter fun m => P (s :: m)).card := by
  classical
  rw [LL, filter_image, card_image_of_injective _ fun p q h => by
    simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2, card_filter, sum_product]
  exact sum_congr rfl fun _ _ => (card_filter _ _).symm

lemma f_zero (b0 b1 b2 : Bool) (r : R) : f b0 b1 b2 0 r = if okB b0 b1 b2 r then 1 else 0 := by
  classical
  unfold f; simp only [LL, filter_singleton]
  have hq : Q b0 b1 b2 [r] ↔ okB b0 b1 b2 r = true := by
    rw [okB_iff]; simp only [Q, List.isChain_singleton, true_and, List.map_cons, List.map_nil, lcons,
      le_refl, and_true, ← le_iff_lt_or_eq]
  by_cases h : okB b0 b1 b2 r = true <;> simp [hq, h]

lemma f_succ (b0 b1 b2 : Bool) (n : ℕ) (r : R) :
    f b0 b1 b2 (n + 1) r = ∑ s : R, if okB b0 b1 b2 r && adjB r s then
      f (b0 && decide (r 0 = r 1)) (b1 && decide (r 1 = r 2)) (b2 && decide (r 2 = r 3)) n s else 0 := by
  classical
  unfold f; rw [card_cons]; refine sum_congr rfl fun s _ => ?_
  have hc (m : List R) : Q b0 b1 b2 (r :: s :: m) ↔ (okB b0 b1 b2 r && adjB r s) = true ∧
      Q (b0 && decide (r 0 = r 1)) (b1 && decide (r 1 = r 2)) (b2 && decide (r 2 = r 3)) (s :: m) := by
    simp only [Q, List.isChain_cons_cons, List.map_cons, lcons, aux, Bool.and_eq_true, okB_iff, ← adj_iff]; tauto
  by_cases h : (okB b0 b1 b2 r && adjB r s) = true
  · rw [if_pos h]; congr 1; ext m; simp [hc, h]
  · rw [if_neg h, card_eq_zero, filter_eq_empty_iff]; intro m _ hm; exact h ((hc m).1 hm).1

structure B (α : Type) where (f t : α)

abbrev State := Bool → Bool → Bool → R → ℤ
abbrev Tab := B (B (B (B (B (B (B ℤ))))))

def mk1 {α : Type} (g : Bool → α) : B α := ⟨g false, g true⟩
def rd1 {α : Type} (b : Bool) (x : B α) : α := if b then x.t else x.f
def mkF {α : Type} (g : Fin 2 → α) : B α := ⟨g 0, g 1⟩
def rdF {α : Type} (i : Fin 2) (x : B α) : α := if i = 1 then x.t else x.f

def toTab (g : State) : Tab :=
  mk1 fun b0 => mk1 fun b1 => mk1 fun b2 =>
    mkF fun x0 => mkF fun x1 => mkF fun x2 => mkF fun x3 => g b0 b1 b2 ![x0, x1, x2, x3]

def ofTab (t : Tab) : State :=
  fun b0 b1 b2 r => rdF (r 3) (rdF (r 2) (rdF (r 1) (rdF (r 0) (rd1 b2 (rd1 b1 (rd1 b0 t))))))

lemma ofTab_toTab (g : State) (b0 b1 b2 : Bool) (r : R) : ofTab (toTab g) b0 b1 b2 r = g b0 b1 b2 r := by
  have hr : ![r 0, r 1, r 2, r 3] = r := by ext i; fin_cases i <;> rfl
  rw [← hr]; generalize r 0 = x0, r 1 = x1, r 2 = x2, r 3 = x3
  cases b0 <;> cases b1 <;> cases b2 <;>
    fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> rfl

def sumR (g : R → ℤ) : ℤ :=
  (g ![0,0,0,0] + g ![0,0,0,1] + g ![0,0,1,0] + g ![0,0,1,1]) +
  (g ![0,1,0,0] + g ![0,1,0,1] + g ![0,1,1,0] + g ![0,1,1,1]) +
  (g ![1,0,0,0] + g ![1,0,0,1] + g ![1,0,1,0] + g ![1,0,1,1]) +
  (g ![1,1,0,0] + g ![1,1,0,1] + g ![1,1,1,0] + g ![1,1,1,1])

lemma sumR_eq (g : R → ℤ) : ∑ s : R, g s = sumR g := by
  rw [sumk]; simp only [Fin.sum_univ_two, sumR]; ring

def stepS (g : State) : State := fun b0 b1 b2 r =>
  sumR fun s => if okB b0 b1 b2 r && adjB r s then
    g (b0 && decide (r 0 = r 1)) (b1 && decide (r 1 = r 2)) (b2 && decide (r 2 = r 3)) s else 0

def g0 : State := fun b0 b1 b2 r => if okB b0 b1 b2 r then 1 else 0

def tabAt : ℕ → Tab
  | 0 => toTab g0
  | n + 1 => let prev := tabAt n; toTab (stepS (ofTab prev))

lemma tabAt_eq (n : ℕ) : ofTab (tabAt n) = stepS^[n] g0 := by
  induction n with
  | zero => funext b0 b1 b2 r; exact ofTab_toTab g0 b0 b1 b2 r
  | succ n ih =>
    funext b0 b1 b2 r
    rw [tabAt, ofTab_toTab, ih, Function.iterate_succ_apply']

lemma f_eq_stepS (n : ℕ) (b0 b1 b2 : Bool) (r : R) :
    (f b0 b1 b2 n r : ℤ) = (stepS^[n] g0) b0 b1 b2 r := by
  induction n generalizing b0 b1 b2 r with
  | zero => rw [f_zero, Function.iterate_zero_apply, g0]; split_ifs <;> rfl
  | succ n ih =>
    rw [f_succ, Nat.cast_sum, sumR_eq, Function.iterate_succ_apply', stepS]
    unfold sumR; simp only [Nat.cast_ite, Nat.cast_zero, ih]

def allZero1 (p : α → Bool) (x : B α) : Bool := p x.f && p x.t

def allZeroTab : Tab → Bool :=
  allZero1 (allZero1 (allZero1 (allZero1 (allZero1 (allZero1 (allZero1 (· == 0)))))))

lemma rd1_spec {α} {p : α → Prop} {q : α → Bool} (hq : ∀ x, q x = true → p x)
    {t : B α} (ht : allZero1 q t = true) (b : Bool) : p (rd1 b t) := by
  rw [allZero1, Bool.and_eq_true] at ht; cases b <;> [exact hq _ ht.1; exact hq _ ht.2]

lemma rdF_spec {α} {p : α → Prop} {q : α → Bool} (hq : ∀ x, q x = true → p x)
    {t : B α} (ht : allZero1 q t = true) (x : Fin 2) : p (rdF x t) := by
  rw [allZero1, Bool.and_eq_true] at ht; fin_cases x <;> [exact hq _ ht.1; exact hq _ ht.2]

lemma allZeroTab_spec (g : State) (h : allZeroTab (toTab g) = true) (b0 b1 b2 : Bool) (r : R) :
    g b0 b1 b2 r = 0 := by
  rw [← ofTab_toTab g b0 b1 b2 r]; unfold ofTab
  have h1 := rd1_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h b0
  have h2 := rd1_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h1 b1
  have h3 := rd1_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h2 b2
  have h4 := rdF_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h3 (r 0)
  have h5 := rdF_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h4 (r 1)
  have h6 := rdF_spec (p := (allZero1 _ · = true)) (fun _ hx => hx) h5 (r 2)
  exact rdF_spec (p := (· = 0)) (fun _ hx => beq_iff_eq.1 hx) h6 (r 3)

def diffTab : Tab :=
  let t0 := tabAt 0; let t1 := tabAt 1; let t2 := tabAt 2; let t3 := tabAt 3
  let t4 := tabAt 4; let t5 := tabAt 5; let t6 := tabAt 6
  toTab fun b0 b1 b2 r =>
    ofTab t6 b0 b1 b2 r - 6 * ofTab t5 b0 b1 b2 r + 15 * ofTab t4 b0 b1 b2 r -
      20 * ofTab t3 b0 b1 b2 r + 15 * ofTab t2 b0 b1 b2 r - 6 * ofTab t1 b0 b1 b2 r + ofTab t0 b0 b1 b2 r

lemma diffTab_zero : allZeroTab diffTab = true := by decide

def D6 (u : State) : State := fun b0 b1 b2 r =>
  (stepS^[6] u) b0 b1 b2 r - 6 * (stepS^[5] u) b0 b1 b2 r + 15 * (stepS^[4] u) b0 b1 b2 r -
    20 * (stepS^[3] u) b0 b1 b2 r + 15 * (stepS^[2] u) b0 b1 b2 r - 6 * (stepS^[1] u) b0 b1 b2 r + u b0 b1 b2 r

lemma stepS_lin (c1 c2 : ℤ) (u w : State) (b0 b1 b2 : Bool) (r : R) :
    stepS (fun x0 x1 x2 y => c1 * u x0 x1 x2 y + c2 * w x0 x1 x2 y) b0 b1 b2 r =
      c1 * stepS u b0 b1 b2 r + c2 * stepS w b0 b1 b2 r := by
  rw [stepS, stepS, stepS, ← sumR_eq, ← sumR_eq, ← sumR_eq, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

lemma D6_zero (n : ℕ) : ∀ b0 b1 b2 r, D6 (stepS^[n] g0) b0 b1 b2 r = 0 := by
  induction n with
  | zero =>
    intro b0 b1 b2 r
    have hz := allZeroTab_spec _ diffTab_zero b0 b1 b2 r
    simpa only [tabAt_eq, Function.iterate_zero_apply, D6] using hz
  | succ n ih =>
    intro b0 b1 b2 r
    have hstep (k : ℕ) : stepS^[k] (stepS (stepS^[n] g0)) = stepS (stepS^[k] (stepS^[n] g0)) :=
      (Function.iterate_succ_apply stepS k _).symm.trans (Function.iterate_succ_apply' stepS k _)
    rw [Function.iterate_succ_apply']
    have h0 : stepS (D6 (stepS^[n] g0)) b0 b1 b2 r = 0 := by
      simp only [stepS, ← sumR_eq, ih, ite_self, sum_const_zero]
    have hadd (u w : State) : stepS (fun x0 x1 x2 y => u x0 x1 x2 y + w x0 x1 x2 y) b0 b1 b2 r =
        stepS u b0 b1 b2 r + stepS w b0 b1 b2 r := by simpa using stepS_lin 1 1 u w b0 b1 b2 r
    have hsub (u w : State) : stepS (fun x0 x1 x2 y => u x0 x1 x2 y - w x0 x1 x2 y) b0 b1 b2 r =
        stepS u b0 b1 b2 r - stepS w b0 b1 b2 r := by simpa [sub_eq_add_neg] using stepS_lin 1 (-1) u w b0 b1 b2 r
    have hmul (c : ℤ) (u : State) : stepS (fun x0 x1 x2 y => c * u x0 x1 x2 y) b0 b1 b2 r =
        c * stepS u b0 b1 b2 r := by simpa using stepS_lin c 0 u u b0 b1 b2 r
    unfold D6 at h0 ⊢
    rw [hadd, hsub, hadd, hsub, hadd, hsub, hmul, hmul, hmul, hmul, hmul] at h0
    simpa only [hstep] using h0

lemma a_eq_sumR (n : ℕ) : (a (n + 1) : ℤ) = sumR ((stepS^[n] g0) true true true) := by
  classical
  have hsol (l : List R) : IsSolution l ↔ Q true true true l := by
    unfold IsSolution Q adj
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      Fin.succ_one_eq_two, Fin.castSucc_one, Fin.reduceSucc, Fin.reduceCastSucc, true_imp_iff]; tauto
  have e : {l : List R // l.length = n + 1 ∧ IsSolution l} ≃ {l // l ∈ (LL (n + 1)).filter (Q true true true)} :=
    Equiv.subtypeEquivRight fun l => by simp [mem_LL, hsol]
  rw [a, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_cons, Nat.cast_sum, ← sumR_eq]
  exact sum_congr rfl fun r _ => f_eq_stepS n true true true r

lemma a_rec (m : ℕ) :
    (a (m + 7) : ℤ) = 6 * a (m + 6) - 15 * a (m + 5) + 20 * a (m + 4) - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) := by
  have hd : ∑ r : R, D6 (stepS^[m] g0) true true true r = 0 := sum_eq_zero fun r _ => D6_zero m true true true r
  have hit (k : ℕ) : stepS^[k] (stepS^[m] g0) = stepS^[m + k] g0 := by
    rw [← Function.iterate_add_apply, Nat.add_comm]
  unfold D6 at hd
  simp only [hit, sub_eq_add_neg, sum_add_distrib, sum_neg_distrib, ← mul_sum, sumR_eq, ← a_eq_sumR] at hd
  linarith

def aVal (n : ℕ) : ℤ := sumR (ofTab (tabAt n) true true true)

lemma a_eq_aVal (n : ℕ) : (a (n + 1) : ℤ) = aVal n := by rw [a_eq_sumR, aVal, tabAt_eq]

lemma init_vals :
    aVal 0 = 5 ∧ aVal 1 = 12 ∧ aVal 2 = 29 ∧ aVal 3 = 66 ∧ aVal 4 = 137 ∧ aVal 5 = 261 := by decide

lemma a_closed (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℚ) = (1 / 120) * n ^ 5 + (1 / 24) * n ^ 4 + (17 / 24) * n ^ 3 - (25 / 24) * n ^ 2 + (257 / 60) * n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k using Nat.strong_induction_on with | _ k ih =>
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := init_vals
  have hq (j : ℕ) : (a (j + 1) : ℚ) = (aVal j : ℤ) := mod_cast a_eq_aVal j
  rcases Nat.lt_or_ge k 6 with hk | hk
  · interval_cases k <;> rw [hq] <;> simp only [v0, v1, v2, v3, v4, v5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
    have hr : (a (m + 7) : ℚ) = 6 * a (m + 6) - 15 * a (m + 5) + 20 * a (m + 4) - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) :=
      mod_cast a_rec m
    have hi (d : ℕ) (hd : d < 6) := ih (m + d) (by omega) (by omega)
    rw [show m + 6 + 1 = m + 7 by omega, hr,
      show m + 6 = m + 5 + 1 by omega, hi 5 (by decide),
      show m + 5 = m + 4 + 1 by omega, hi 4 (by decide),
      show m + 4 = m + 3 + 1 by omega, hi 3 (by decide),
      show m + 3 = m + 2 + 1 by omega, hi 2 (by decide),
      show m + 2 = m + 1 + 1 by omega, hi 1 (by decide),
      show m + 1 = m + 0 + 1 by omega, hi 0 (by decide)]
    push_cast; ring

theorem full : type_of% @OMA.S_oeis_a266471.main := by
  refine ⟨a_closed, ?_, fun n hn => ?_⟩
  · let P : PowerSeries ℚ := PowerSeries.mk fun n => a (n + 1)
    have h6 : (1 - X : PowerSeries ℚ) ^ 6 =
        1 + C (-6) * X ^ 1 + C 15 * X ^ 2 + C (-20) * X ^ 3 + C 15 * X ^ 4 + C (-6) * X ^ 5 + X ^ 6 := by
      simp only [map_neg, map_ofNat]; ring
    have hrhs : (5 - 18 * X + 32 * X ^ 2 - 28 * X ^ 3 + 11 * X ^ 4 - 1 * X ^ 5 : PowerSeries ℚ) =
        C 5 * X ^ 0 + C (-18) * X ^ 1 + C 32 * X ^ 2 + C (-28) * X ^ 3 + C 11 * X ^ 4 + C (-1) * X ^ 5 := by
      simp only [map_neg, map_ofNat, map_one, pow_zero, mul_one]; ring
    change P * (1 - X) ^ 6 = _; rw [h6, hrhs]
    ext k
    have hc : coeff k (P * (1 + C (-6) * X ^ 1 + C 15 * X ^ 2 + C (-20) * X ^ 3 + C 15 * X ^ 4 + C (-6) * X ^ 5 + X ^ 6)) =
        coeff k P - 6 * coeff k (P * X ^ 1) + 15 * coeff k (P * X ^ 2) - 20 * coeff k (P * X ^ 3) +
          15 * coeff k (P * X ^ 4) - 6 * coeff k (P * X ^ 5) + coeff k (P * X ^ 6) := by
      have : P * (1 + C (-6) * X ^ 1 + C 15 * X ^ 2 + C (-20) * X ^ 3 + C 15 * X ^ 4 + C (-6) * X ^ 5 + X ^ 6) =
          P + C (-6) * (P * X ^ 1) + C 15 * (P * X ^ 2) + C (-20) * (P * X ^ 3) +
            C 15 * (P * X ^ 4) + C (-6) * (P * X ^ 5) + P * X ^ 6 := by simp only [map_neg, map_ofNat]; ring
      rw [this]; simp only [map_add, coeff_C_mul]; ring
    rw [hc]; simp only [coeff_mul_X_pow', P, coeff_mk, map_add, coeff_C]
    obtain ⟨v0, v1, v2, v3, v4, v5⟩ := init_vals
    have hq (j : ℕ) : (a (j + 1) : ℚ) = (aVal j : ℤ) := mod_cast a_eq_aVal j
    rcases Nat.lt_or_ge k 6 with hk | hk
    · interval_cases k <;> simp [hq, v0, v1, v2, v3, v4, v5] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
      have hr : (a (m + 7) : ℚ) = 6 * a (m + 6) - 15 * a (m + 5) + 20 * a (m + 4) - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) :=
        mod_cast a_rec m
      simp only [Nat.zero_le, show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega, show 3 ≤ m + 6 by omega,
        show 4 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega, show 6 ≤ m + 6 by omega, if_true,
        Nat.sub_zero, show m + 6 ≠ 0 by omega, show m + 6 - 1 ≠ 0 by omega, show m + 6 - 2 ≠ 0 by omega,
        show m + 6 - 3 ≠ 0 by omega, show m + 6 - 4 ≠ 0 by omega, show m + 6 - 5 ≠ 0 by omega, if_false,
        show m + 6 - 1 + 1 = m + 6 by omega, show m + 6 - 2 + 1 = m + 5 by omega,
        show m + 6 - 3 + 1 = m + 4 by omega, show m + 6 - 4 + 1 = m + 3 by omega,
        show m + 6 - 5 + 1 = m + 2 by omega, show m + 6 - 6 + 1 = m + 1 by omega,
        show m + 6 + 1 = m + 7 by omega]
      linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    simpa [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega, show m + 7 - 6 = m + 1 by omega] using a_rec m

end OMA.P_oeis_a266471

theorem OMA.solution : type_of% @OMA.S_oeis_a266471.main := OMA.P_oeis_a266471.full
