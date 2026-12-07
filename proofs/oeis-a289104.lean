import OMAStatements.S_oeis_a289104

namespace A289104P
open OMA.S_oeis_a289104

inductive Sym | bos | eos | u0 | u1 | u00 | u01 | u10 deriving DecidableEq
open Sym

def unitS : Sym → List Bool
  | bos | eos => [] | u0 => [false] | u1 => [true] | u00 => [false, false] | u01 => [false, true] | u10 => [true, false]

def imgS : Sym → List Bool
  | bos | eos => [] | u0 => [false] | u1 => [true] | u00 => [false, false, true, false]
  | u01 => [false, true, true] | u10 => [false, false, false]

structure Info where
  lft : Sym
  mid : Sym
  rgt : Sym
  ci : List Bool
  Z : List Bool
  co : List Bool
  headM : Fin 26
  tailM : List (Fin 26)

def tbl (t : Fin 26) : Info := match t.val with
  | 0  => ⟨u00, u0,  eos, [false], [false], [], 9, []⟩
  | 1  => ⟨u00, u00, u01, [false], [false, false, true], [false], 12, [3]⟩
  | 2  => ⟨u00, u00, u1,  [false], [false, false, true], [false], 12, [4]⟩
  | 3  => ⟨u00, u01, u00, [false], [false, true], [true], 13, [5]⟩
  | 4  => ⟨u00, u01, u01, [false], [false, true], [true], 13, [5]⟩
  | 5  => ⟨u00, u1,  u10, [false], [true], [], 14, []⟩
  | 6  => ⟨u00, u10, eos, [], [false, false, false], [], 18, [0]⟩
  | 7  => ⟨u00, u10, u00, [], [false, false], [false], 19, []⟩
  | 8  => ⟨u01, u0,  eos, [true], [false], [], 15, []⟩
  | 9  => ⟨u01, u00, eos, [true], [false, false, true, false], [], 16, [20, 8]⟩
  | 10 => ⟨u01, u00, u0,  [true], [false, false, true], [false], 16, [21]⟩
  | 11 => ⟨u01, u00, u00, [true], [false, false, true], [false], 16, [21]⟩
  | 12 => ⟨u01, u00, u01, [true], [false, false, true], [false], 16, [21]⟩
  | 13 => ⟨u01, u00, u1,  [true], [false, false, true], [false], 16, [22]⟩
  | 14 => ⟨u01, u01, u00, [true], [false, true], [true], 17, [23]⟩
  | 15 => ⟨u1,  u10, eos, [], [false, false, false], [], 10, [0]⟩
  | 16 => ⟨u1,  u10, u01, [], [false, false], [false], 11, []⟩
  | 17 => ⟨u1,  u10, u1,  [], [false, false], [false], 12, []⟩
  | 18 => ⟨u10, u00, u0,  [false], [false, false, true], [false], 1, [3]⟩
  | 19 => ⟨u10, u00, u00, [false], [false, false, true], [false], 1, [3]⟩
  | 20 => ⟨u10, u01, u0,  [false], [false, true], [true], 2, [5]⟩
  | 21 => ⟨u10, u01, u00, [false], [false, true], [true], 2, [5]⟩
  | 22 => ⟨u10, u01, u01, [false], [false, true], [true], 2, [5]⟩
  | 23 => ⟨u10, u1,  u10, [false], [true], [], 3, []⟩
  | 24 => ⟨bos, u00, eos, [], [false, false, true, false], [], 25, [6]⟩
  | _  => ⟨bos, u00, u10, [], [false, false, true, false], [], 25, [7]⟩

def mu1 (t : Fin 26) : List (Fin 26) := (tbl t).headM :: (tbl t).tailM
def lastM (t : Fin 26) : Fin 26 := ((tbl t).tailM.getLast?).getD (tbl t).headM
def flat (ts : List (Fin 26)) : List Bool := (ts.map fun t => unitS (tbl t).mid).flatten
def mu (ts : List (Fin 26)) : List (Fin 26) := (ts.map mu1).flatten

def adj (a b : Fin 26) : Prop := (tbl a).rgt = (tbl b).mid ∧ (tbl b).lft = (tbl a).mid ∧ (tbl a).co = (tbl b).ci
instance (a b : Fin 26) : Decidable (adj a b) := by unfold adj; infer_instance

def ChainEnd : Fin 26 → List (Fin 26) → Prop
  | a, [] => (tbl a).rgt = eos ∧ (tbl a).co = []
  | a, b :: ts => adj a b ∧ ChainEnd b ts

def ChainTo : Fin 26 → List (Fin 26) → Fin 26 → Prop
  | a, [], l => a = l
  | a, b :: xs, l => adj a b ∧ ChainTo b xs l

instance (a : Fin 26) (xs : List (Fin 26)) (l : Fin 26) : Decidable (ChainTo a xs l) := by
  induction xs generalizing a with
  | nil => unfold ChainTo; infer_instance
  | cons b xs ih => unfold ChainTo; exact instDecidableAnd

def Valid : List (Fin 26) → Prop
  | [] => False
  | t :: ts => (tbl t).lft = bos ∧ (tbl t).ci = [] ∧ ChainEnd t ts

lemma step_unit_adj (a b : Fin 26) (r : List Bool) (h : (tbl a).rgt = (tbl b).mid) :
    step (unitS (tbl a).mid ++ (unitS (tbl b).mid ++ r)) = imgS (tbl a).mid ++ step (unitS (tbl b).mid ++ r) := by
  have hm := (by decide : ∀ t : Fin 26, (tbl t).mid ≠ bos ∧ (tbl t).mid ≠ eos ∧ ((tbl t).mid = u0 → (tbl t).rgt = eos) ∧
      ((tbl t).mid = u1 → (tbl t).rgt = u1 ∨ (tbl t).rgt = u10 ∨ (tbl t).rgt = eos)) a
  have hb := (by decide : ∀ t : Fin 26, (tbl t).mid ≠ eos) b
  cases hma : (tbl a).mid with
  | bos => exact (hm.1 hma).elim
  | eos => exact (hm.2.1 hma).elim
  | u0 => exact (hb (h ▸ hm.2.2.1 hma)).elim
  | u00 | u01 | u10 => rfl
  | u1 => rcases h ▸ hm.2.2.2 hma with h' | h' | h' <;> [rw [h']; rw [h']; exact (hb h').elim] <;> rfl

lemma tok_img (t : Fin 26) : imgS (tbl t).mid = (tbl t).Z ++ (tbl t).co := by revert t; decide
lemma tok_flat (t : Fin 26) : (tbl t).ci ++ (tbl t).Z = flat (mu1 t) := by revert t; decide
lemma adj_mu : ∀ a b : Fin 26, adj a b → adj (lastM a) (tbl b).headM := by decide
lemma start_mu : ∀ t : Fin 26, (tbl t).lft = bos → (tbl (tbl t).headM).lft = bos ∧ (tbl (tbl t).headM).ci = [] := by decide
lemma end_mu : ∀ t : Fin 26, (tbl t).rgt = eos → (tbl (lastM t)).rgt = eos ∧ (tbl (lastM t)).co = [] := by decide
lemma mu1_chain : ∀ t : Fin 26, ChainTo (tbl t).headM (tbl t).tailM (lastM t) := by decide

lemma step_chain : ∀ (a : Fin 26) (ts : List (Fin 26)),
    ChainEnd a ts → (tbl a).ci ++ step (unitS (tbl a).mid ++ flat ts) = flat (mu (a :: ts))
  | a, [], h => by
    have hsu : step (unitS (tbl a).mid) = imgS (tbl a).mid := by cases (tbl a).mid <;> rfl
    simpa [flat, mu, hsu, tok_img a, h.2] using tok_flat a
  | a, b :: ts, ⟨hab, hrest⟩ => by
    have ih := step_chain b ts hrest
    show (tbl a).ci ++ step (unitS (tbl a).mid ++ (unitS (tbl b).mid ++ flat ts)) = flat (mu1 a ++ mu (b :: ts))
    rw [step_unit_adj a b _ hab.1, tok_img a, show flat (mu1 a ++ mu (b :: ts)) = flat (mu1 a) ++ flat (mu (b :: ts)) by simp [flat],
      ← tok_flat a, List.append_assoc, List.append_assoc, hab.2.2, ih]

lemma chainTo_append_end : ∀ (a l b : Fin 26) (xs ys : List (Fin 26)),
    ChainTo a xs l → adj l b → ChainEnd b ys → ChainEnd a (xs ++ b :: ys)
  | _, _, _, [], _, rfl, hab, hys => ⟨hab, hys⟩
  | _, l, b, c :: xs, ys, ⟨hac, hrest⟩, hab, hys => ⟨hac, chainTo_append_end c l b xs ys hrest hab hys⟩

lemma chainTo_end : ∀ (a l : Fin 26) (xs : List (Fin 26)),
    ChainTo a xs l → ((tbl l).rgt = eos ∧ (tbl l).co = []) → ChainEnd a xs
  | _, _, [], rfl, hend => hend
  | _, l, c :: xs, ⟨hac, hrest⟩, hend => ⟨hac, chainTo_end c l xs hrest hend⟩

lemma chainEnd_mu : ∀ (a : Fin 26) (ts : List (Fin 26)), ChainEnd a ts → ChainEnd (tbl a).headM ((tbl a).tailM ++ mu ts)
  | a, [], h => by simpa [mu] using chainTo_end _ (lastM a) _ (mu1_chain a) (end_mu a h.1)
  | a, b :: ts, ⟨hab, hrest⟩ => by
    show ChainEnd (tbl a).headM ((tbl a).tailM ++ ((tbl b).headM :: (tbl b).tailM ++ mu ts))
    rw [List.cons_append]
    exact chainTo_append_end _ (lastM a) _ _ _ (mu1_chain a) (adj_mu a b hab) (chainEnd_mu b ts hrest)

def toks : ℕ → List (Fin 26)
  | 0 => [24]
  | n + 1 => mu (toks n)

lemma toks_valid : ∀ n, Valid (toks n)
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | n + 1 => match hts : toks n, toks_valid n with
    | t :: ts, ⟨hl, _, hce⟩ => by
      show Valid (mu (toks n)); rw [hts]; show Valid (mu1 t ++ mu ts)
      unfold mu1; rw [List.cons_append]; exact ⟨(start_mu t hl).1, (start_mu t hl).2, chainEnd_mu t ts hce⟩

lemma w_eq_flat : ∀ n, w n = flat (toks n)
  | 0 => rfl
  | n + 1 => by
    show step (w n) = flat (mu (toks n))
    rw [w_eq_flat n]; cases hts : toks n with
    | nil => exact (hts ▸ toks_valid n).elim
    | cons t ts =>
      obtain ⟨_, hci, hce⟩ := hts ▸ toks_valid n
      have h := step_chain t ts hce; rwa [hci, List.nil_append] at h

def lsum (f : Fin 26 → ℤ) : List (Fin 26) → ℤ
  | [] => 0
  | x :: xs => f x + lsum f xs

lemma lsum_append (f : Fin 26 → ℤ) : ∀ a b, lsum f (a ++ b) = lsum f a + lsum f b
  | [], _ => (zero_add _).symm
  | x :: a, b => by simp only [List.cons_append, lsum, lsum_append f a b, add_assoc]

def wLen : ℕ → Fin 26 → ℤ
  | 0, t => ((unitS (tbl t).mid).length : ℤ)
  | k + 1, t => lsum (wLen k) (mu1 t)

lemma len_w_add : ∀ k n, ((w (n + k)).length : ℤ) = lsum (wLen k) (toks n)
  | 0, n => by
    rw [Nat.add_zero, w_eq_flat n]
    induction toks n with | nil => rfl | cons t ts ih => rw [flat, List.map_cons, List.flatten_cons, List.length_append, Nat.cast_add]; exact congrArg (_ + ·) ih
  | k + 1, n => by
    have ih := len_w_add k (n + 1); rw [show n + 1 + k = n + (k + 1) by omega] at ih
    rw [ih]; show lsum (wLen k) (mu (toks n)) = lsum (wLen (k + 1)) (toks n)
    induction toks n with | nil => rfl | cons t ts ihs => rw [mu, List.map_cons, List.flatten_cons, lsum_append]; exact congrArg (_ + ·) ihs

lemma wLen_rec : ∀ t : Fin 26, wLen 7 t = 2 * wLen 6 t - wLen 4 t := by decide +kernel

lemma listSum_rec : ∀ ts : List (Fin 26), lsum (wLen 7) ts = 2 * lsum (wLen 6) ts - lsum (wLen 4) ts
  | [] => rfl
  | t :: ts => by simp only [lsum]; linear_combination wLen_rec t + listSum_rec ts

end A289104P

open OMA.S_oeis_a289104 A289104P in
theorem OMA.solution : type_of% @OMA.S_oeis_a289104.main := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have hA : A289107 (m + 7) = 2 * A289107 (m + 6) - A289107 (m + 4) := rfl
      rw [hA, ← ih (m + 6) (by omega), ← ih (m + 4) (by omega), len_w_add 7 m, len_w_add 6 m, len_w_add 4 m]
      exact listSum_rec (toks m)
