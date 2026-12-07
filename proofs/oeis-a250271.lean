import OMAStatements.S_oeis_a250271
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Dist
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace P
open Finset PowerSeries OMA.S_oeis_a250271
open scoped BigOperators

abbrev L := Fin 3
abbrev St := L × Fin 6 × Fin 2

def diff (p c : L) : L := ⟨Nat.dist p.val c.val, by have := p.isLt; have := c.isLt; simp only [Nat.dist]; omega⟩
def inc (q : Fin 6) : Fin 6 := if h : q.val < 4 then ⟨q.val + 1, by omega⟩ else if q = 4 then 5 else 4
def step (s : St) (c : L) : St :=
  (c, if diff s.1 c = 1 then inc s.2.1 else s.2.1, if diff s.1 c = 2 then ⟨(s.2.2.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ else s.2.2)
def init (c : L) : St := (c, 0, 0)
def fin (s : St) : ℕ := if s.2.1.val % 2 = 0 ∧ (s.2.2 = 0 ∨ s.2.1 = 4) then 1 else 0
def run : St → List L → St
  | s, [] => s
  | s, c :: cs => run (step s c) cs
def Acc {n} (w : Fin (n + 1) → L) : Prop := fin (run (init (w 0)) (List.ofFn fun i : Fin n => w i.succ)) = 1
instance {n} (w : Fin (n + 1) → L) : Decidable (Acc w) := inferInstanceAs (Decidable (_ = _))

def ones {ι} [Fintype ι] (f : ι → L) := (univ.filter (f · = 1)).card
def twos {ι} [Fintype ι] (f : ι → L) := (univ.filter (f · = 2)).card
def sel {ι} [Fintype ι] (f : ι → L) (b : ι → Bool) (v : L) := (univ.filter fun i => f i = v ∧ b i = true).card

lemma signed_zero_iff {ι} [Fintype ι] (f : ι → L) :
    (∃ b : ι → Bool, ∑ i, (if b i then (1 : ℤ) else -1) * (f i).val ^ 2 = 0) ↔
      ones f % 2 = 0 ∧ (twos f % 2 = 0 ∨ 4 ≤ ones f) := by
  classical
  have hsum (b : ι → Bool) : (∑ i, (if b i then (1 : ℤ) else -1) * (f i).val ^ 2) =
      2 * (sel f b 1 : ℤ) + 8 * (sel f b 2 : ℤ) - ones f - 4 * twos f := by
    have hsc (v : L) (c : Bool) : (if c then (1 : ℤ) else -1) * (v.val : ℤ) ^ 2 =
        2 * (if v = 1 ∧ c = true then (1 : ℤ) else 0) + 8 * (if v = 2 ∧ c = true then (1 : ℤ) else 0) -
        (if v = 1 then (1 : ℤ) else 0) - 4 * (if v = 2 then (1 : ℤ) else 0) := by fin_cases v <;> cases c <;> decide
    simp_rw [hsc]; simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]; simp [sel, ones, twos]
  have har (a b : ℕ) : (∃ x ≤ a, ∃ y ≤ b, 2 * x + 8 * y = a + 4 * b) ↔ a % 2 = 0 ∧ (b % 2 = 0 ∨ 4 ≤ a) :=
    ⟨by rintro ⟨x, hxa, y, hyb, he⟩; exact ⟨by omega, if h : 4 ≤ a then .inr h else .inl (by omega)⟩,
     by rintro ⟨ha, hb | ha4⟩
        · exact ⟨a / 2, by omega, b / 2, by omega, by omega⟩
        · by_cases hb : b % 2 = 0
          · exact ⟨a / 2, by omega, b / 2, by omega, by omega⟩
          · exact ⟨(a - 4) / 2, by omega, (b + 1) / 2, by omega, by omega⟩⟩
  rw [← har]; constructor
  · rintro ⟨b, hb⟩; rw [hsum] at hb
    exact ⟨sel f b 1, card_le_card fun _ hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1,
      sel f b 2, card_le_card fun _ hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1, by omega⟩
  · rintro ⟨x, hx, y, hy, he⟩
    obtain ⟨U, hU, hUc⟩ := exists_subset_card_eq (s := univ.filter (f · = 1)) hx
    obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq (s := univ.filter (f · = 2)) hy
    let b : ι → Bool := fun i => decide (i ∈ U ∪ V)
    have h12 : (1 : L) ≠ 2 := by decide
    have hU' : (univ.filter fun i => f i = 1 ∧ b i = true) = U := by
      ext i; simp only [mem_filter, mem_univ, true_and, b, decide_eq_true_eq, mem_union]
      exact ⟨fun ⟨hi, h⟩ => h.elim id fun hV' => (h12 (hi.symm.trans (mem_filter.1 (hV hV')).2)).elim, fun h => ⟨(mem_filter.1 (hU h)).2, .inl h⟩⟩
    have hV' : (univ.filter fun i => f i = 2 ∧ b i = true) = V := by
      ext i; simp only [mem_filter, mem_univ, true_and, b, decide_eq_true_eq, mem_union]
      exact ⟨fun ⟨hi, h⟩ => h.elim (fun hU' => (h12 ((mem_filter.1 (hU hU')).2.symm.trans hi)).elim) id, fun h => ⟨(mem_filter.1 (hV h)).2, .inr h⟩⟩
    exact ⟨b, by rw [hsum, show sel f b 1 = x by simp [sel, hU', hUc], show sel f b 2 = y by simp [sel, hV', hVc]]; omega⟩

def cap (a : ℕ) : Fin 6 := if h : a < 4 then ⟨a, by omega⟩ else ⟨4 + a % 2, by omega⟩
def enc (p : L) (a b : ℕ) : St := (p, cap a, ⟨b % 2, Nat.mod_lt _ (by decide)⟩)
def last : L → List L → L | p, [] => p | _, c :: cs => last c cs
def wts : L → List L → List L | _, [] => [] | p, c :: cs => diff p c :: wts c cs

lemma cap_succ a : cap (a + 1) = inc (cap a) := by
  by_cases h : a < 4; · interval_cases a <;> decide
  have ha : ¬ a + 1 < 4 := by omega
  rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with hm | hm
  · have hs : (a + 1) % 2 = 1 := by omega
    norm_num [cap, h, ha, inc, hm, hs, Fin.ext_iff]
  · have hs : (a + 1) % 2 = 0 := by omega
    norm_num [cap, h, ha, inc, hm, hs, Fin.ext_iff]

lemma run_enc p a b cs : run (enc p a b) cs = enc (last p cs) (a + (wts p cs).count 1) (b + (wts p cs).count 2) := by
  have hst p c a b : step (enc p a b) c = enc c (a + if diff p c = 1 then 1 else 0) (b + if diff p c = 2 then 1 else 0) := by
    fin_cases p <;> fin_cases c <;> simp [step, enc, diff, Nat.dist, cap_succ, Nat.add_mod]
  induction cs generalizing p a b with
  | nil => simp [run, last, wts]
  | cons c cs ih => simp only [run, hst, ih, last, wts, List.count_cons, beq_iff_eq, Nat.add_comm, Nat.add_assoc]

lemma count_eq n : a n = Nat.card {w : Fin (n + 1) → L // Acc w} := by
  classical
  have hwt {m} (w : Fin (m + 1) → L) : wts (w 0) (List.ofFn fun i : Fin m => w i.succ) = List.ofFn fun i : Fin m => diff (w i.castSucc) (w i.succ) := by
    induction m with | zero => simp [wts] | succ m ih => rw [List.ofFn_succ, wts, List.ofFn_succ]; congr 1; simpa only [Fin.castSucc_succ] using ih (w ·.succ)
  have hcnt {m} (f : Fin m → L) (v : L) : (List.ofFn f).count v = (univ.filter (f · = v)).card := by
    induction m with | zero => simp | succ m ih => rw [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ']; simp [ih, Nat.add_comm]
  have hssz (w : Fin (n + 1) → L) : SignedSumZero w ↔ Acc w := by
    unfold SignedSumZero; simp_rw [sign, show ∀ p c : L, ((c.val : ℤ) - p.val) ^ 2 = ((diff p c).val : ℤ) ^ 2 by intro p c; fin_cases p <;> fin_cases c <;> norm_num [diff, Nat.dist]]
    rw [signed_zero_iff]; unfold Acc
    have hfe p a b : fin (enc p a b) = 1 ↔ a % 2 = 0 ∧ (b % 2 = 0 ∨ 4 ≤ a) := by
      by_cases h : a < 4; · interval_cases a <;> simp [fin, enc, cap, Fin.ext_iff]
      simp only [fin, enc, cap, dif_neg h, Fin.ext_iff]; split_ifs <;> simp_all <;> omega
    change _ ↔ fin (run (enc (w 0) 0 0) _) = 1; rw [run_enc, hfe, hwt]; simp only [Nat.zero_add, ones, twos, hcnt]
  rw [Nat.card_eq_fintype_card]; simp only [Fintype.card_subtype, a]; congr 1; ext w; simp only [mem_filter, mem_univ, true_and, hssz]

def adv (f : St → ℤ) (s : St) : ℤ := ∑ c : L, f (step s c)
def cnt : ℕ → St → ℤ | 0 => fun s => fin s | n + 1 => adv (cnt n)
def adm : (n : ℕ) → St → (Fin n → L) → Prop | 0, s, _ => fin s = 1 | n + 1, s, w => adm n (step s (w 0)) (Fin.tail w)

lemma card_adm n s : (Nat.card {w : Fin n → L // adm n s w} : ℤ) = cnt n s := by
  classical induction n generalizing s with
  | zero => by_cases h : s.2.1.val % 2 = 0 ∧ (s.2.2 = 0 ∨ s.2.1 = 4) <;> simp [adm, cnt, fin, h, Nat.card_eq_fintype_card]
  | succ n ih =>
    let e : {w : Fin (n + 1) → L // adm (n + 1) s w} ≃ (c : L) × {w : Fin n → L // adm n (step s c) w} :=
      ⟨fun w => ⟨w.1 0, Fin.tail w.1, w.2⟩, fun w => ⟨Fin.cons w.1 w.2.1, by simpa only [adm, Fin.cons_zero, Fin.tail_cons] using w.2.2⟩,
       fun w => Subtype.ext (Fin.cons_self_tail w.1), fun ⟨_, _⟩ => rfl⟩
    rw [Nat.card_congr e]; simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]; simp only [← Nat.card_eq_fintype_card, ih]; rfl

lemma card_acc n : (Nat.card {w : Fin (n + 1) → L // Acc w} : ℤ) = ∑ c : L, cnt n (init c) := by
  classical
  have hair m s (w : Fin m → L) : adm m s w ↔ fin (run s (List.ofFn w)) = 1 := by
    induction m generalizing s with | zero => simp [adm, run] | succ m ih => rw [adm, List.ofFn_succ, run]; exact ih ..
  let e : {w : Fin (n + 1) → L // Acc w} ≃ (c : L) × {w : Fin n → L // adm n (init c) w} :=
    ⟨fun w => ⟨w.1 0, Fin.tail w.1, (hair n _ _).2 w.2⟩,
     fun w => ⟨Fin.cons w.1 w.2.1, by simpa only [Acc, Fin.cons_zero, Fin.cons_succ] using (hair n _ _).1 w.2.2⟩,
     fun w => Subtype.ext (Fin.cons_self_tail w.1), fun ⟨_, _⟩ => rfl⟩
  rw [Nat.card_congr e]; simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.cast_sum]; simp only [← Nat.card_eq_fintype_card, card_adm]

def u (s : St) : ℤ := match s.1, s.2.1, s.2.2 with
  | 1, 0, 0 => 4 | 1, 0, 1 => 1 | 1, 1, 0 => 2 | 1, 2, 1 => -1 | 0, 0, 1 | 2, 0, 1 => -2 | 0, 1, 0 | 2, 1, 0 => 1 | _, _, _ => 0
def v (s : St) : ℤ := if s.1 = 1 ∧ s.2.1 = 0 ∧ s.2.2 = 0 then 2 else 0
def w (s : St) : ℤ := if s.1 = 1 then (if s.2.1.val < 2 then -4 else 0) else if s.2.1.val < 3 then -2 else 0
def z (s : St) : ℤ := if s.1 ≠ 1 ∧ s.2.1 = 0 then -2 else 0
def y (s : St) : ℤ := if (s.1.val + s.2.1.val) % 2 = 0 then 6 else 3

lemma cert : (∀ s, cnt 2 s = u s + w s + y s) ∧ (∀ s, adv u s = u s + v s) ∧ (∀ s, adv v s = v s) ∧
    (∀ s, adv w s = 2 * (w s + z s)) ∧ (∀ s, adv z s = 2 * z s) ∧ (∀ s, adv y s = 3 * y s) ∧
    (∑ c : L, u (init c)) = 4 ∧ (∑ c : L, v (init c)) = 2 ∧ (∑ c : L, w (init c)) = -8 ∧
    (∑ c : L, z (init c)) = -4 ∧ (∑ c : L, y (init c)) = 15 ∧ (∑ c : L, cnt 1 (init c)) = 3 := by decide +kernel

lemma cnt_form n : cnt (n + 2) = fun s => u s + (n : ℤ) * v s + 2 ^ n * (w s + (n : ℤ) * z s) + 3 ^ n * y s := by
  induction n with
  | zero => funext s; simpa using cert.1 s
  | succ n ih =>
    have ha f g : adv (fun s => f s + g s) = fun s => adv f s + adv g s := funext fun s => by simp [adv, sum_add_distrib]
    have hm (k : ℤ) f : adv (fun s => k * f s) = fun s => k * adv f s := funext fun s => by simp [adv, mul_sum]
    change adv (cnt (n + 2)) = _; rw [ih]; simp only [ha, hm]; funext s
    simp only [cert.2.1, cert.2.2.1, cert.2.2.2.1, cert.2.2.2.2.1, cert.2.2.2.2.2.1, Nat.cast_add, Nat.cast_one, pow_succ]; ring

lemma a_form n (hn : 1 < n) : (a n : ℤ) = 5 * 3 ^ (n - 1) - (2 ^ n - 2) * n := by
  rw [count_eq, card_acc, show n = n - 2 + 2 by omega, cnt_form]
  simp only [sum_add_distrib, ← mul_sum, cert.2.2.2.2.2.2.1, cert.2.2.2.2.2.2.2.1, cert.2.2.2.2.2.2.2.2.1,
    cert.2.2.2.2.2.2.2.2.2.1, cert.2.2.2.2.2.2.2.2.2.2.1, show n - 2 + 2 - 1 = n - 2 + 1 by omega, pow_succ, Nat.cast_add, Nat.cast_ofNat]
  ring

def val : ℕ → ℚ | 0 => 0 | 1 => 3 | n + 2 => 15 * 3 ^ n - (4 * 2 ^ n - 2) * (n + 2 : ℕ)

lemma gf : mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((1 - X) ^ 2 * (1 - 2 * X) ^ 2 * (1 - 3 * X)) =
    X * (3 - 16 * X + 21 * X ^ 2 + 24 * X ^ 3 - 60 * X ^ 4 + 24 * X ^ 5) := by
  have h1 : a 1 = 3 := by exact_mod_cast (by rw [count_eq, card_acc]; exact cert.2.2.2.2.2.2.2.2.2.2.2 : (a 1 : ℤ) = 3)
  have hceq n : (if n = 0 then (0 : ℚ) else a n) = val n := by
    match n with
    | 0 => rfl
    | 1 => simp [val, h1]
    | n + 2 =>
      simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
      have hz := a_form (n + 2) (by omega); rw [show n + 2 - 1 = n + 1 by omega] at hz
      have hq : (a (n + 2) : ℚ) = 5 * (3 : ℚ) ^ (n + 1) - ((2 : ℚ) ^ (n + 2) - 2) * (n + 2 : ℕ) := by exact_mod_cast hz
      rw [hq]; simp only [val, pow_succ, Nat.cast_add, Nat.cast_ofNat]; ring
  have hc (f : ℕ → ℚ) c k n : coeff n (mk f * (C c * X ^ k)) = if k ≤ n then f (n - k) * c else 0 := by
    rw [← mul_assoc, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mul_C]
  simp_rw [hceq]
  rw [show ((1 - X) ^ 2 * (1 - 2 * X) ^ 2 * (1 - 3 * X) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-9) * X ^ 1 + C 31 * X ^ 2 + C (-51) * X ^ 3 + C 40 * X ^ 4 + C (-12) * X ^ 5 by simp only [map_one, map_neg, map_ofNat]; ring,
      show (X * (3 - 16 * X + 21 * X ^ 2 + 24 * X ^ 3 - 60 * X ^ 4 + 24 * X ^ 5) : PowerSeries ℚ) =
        C 3 * X ^ 1 + C (-16) * X ^ 2 + C 21 * X ^ 3 + C 24 * X ^ 4 + C (-60) * X ^ 5 + C 24 * X ^ 6 by simp only [map_neg, map_ofNat]; ring]
  ext n; simp only [mul_add, map_add, hc, coeff_C_mul_X_pow]
  by_cases hn : 6 < n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    simp only [Nat.sub_zero, show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega]
    norm_num [val, pow_add, Nat.cast_add]; ring
  · interval_cases n <;> norm_num [val]

end P

theorem OMA.solution : type_of% @OMA.S_oeis_a250271.main := ⟨P.gf, P.a_form⟩
