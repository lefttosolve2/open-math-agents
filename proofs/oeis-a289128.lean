import OMAStatements.S_oeis_a289128

namespace A289128P
open OMA.S_oeis_a289128

inductive Sym | bos | eos | u0 | u1 | u00 | u01 | u10 deriving DecidableEq
open Sym

def unitS : Sym → List Bool
  | bos | eos => [] | u0 => [false] | u1 => [true] | u00 => [false, false] | u01 => [false, true] | u10 => [true, false]

def imgS : Sym → List Bool
  | bos | eos => [] | u0 => [false] | u1 => [true] | u00 => [false, false, true, false]
  | u01 => [false, true, true] | u10 => [false, true, false]

structure Info where
  lft : Sym
  mid : Sym
  rgt : Sym
  ci : List Bool
  Z : List Bool
  co : List Bool
  headM : Fin 17
  tailM : List (Fin 17)

def tbl (t : Fin 17) : Info := match t.val with
  | 0  => ⟨u00, u1,  u10, [false], [true], [ ], 7, []⟩
  | 1  => ⟨u00, u10, eos, [], [false, true, false], [], 11, [3]⟩
  | 2  => ⟨u00, u10, u01, [], [false, true], [false], 12, []⟩
  | 3  => ⟨u01, u0,  eos, [true], [false], [], 8, []⟩
  | 4  => ⟨u01, u00, u1,  [true], [false, false, true], [false], 9, [13]⟩
  | 5  => ⟨u01, u01, u0,  [true], [false, true], [true], 10, [14]⟩
  | 6  => ⟨u01, u01, u00, [true], [false, true], [true], 10, [14]⟩
  | 7  => ⟨u01, u01, u01, [true], [false, true], [true], 10, [14]⟩
  | 8  => ⟨u1,  u10, eos, [], [false, true, false], [], 5, [3]⟩
  | 9  => ⟨u1,  u10, u01, [], [false, true], [false], 6, []⟩
  | 10 => ⟨u1,  u10, u1,  [], [false, true], [false], 7, []⟩
  | 11 => ⟨u10, u01, u0,  [false], [false, true], [true], 4, [0]⟩
  | 12 => ⟨u10, u01, u00, [false], [false, true], [true], 4, [0]⟩
  | 13 => ⟨u10, u01, u01, [false], [false, true], [true], 4, [0]⟩
  | 14 => ⟨u10, u1,  u10, [false], [true], [], 7, []⟩
  | 15 => ⟨bos, u00, eos, [], [false, false, true, false], [], 16, [1]⟩
  | _  => ⟨bos, u00, u10, [], [false, false, true, false], [], 16, [2]⟩

def mu1 (t : Fin 17) : List (Fin 17) := (tbl t).headM :: (tbl t).tailM
def lastM (t : Fin 17) : Fin 17 := ((tbl t).tailM.getLast?).getD (tbl t).headM
def flat (ts : List (Fin 17)) : List Bool := (ts.map fun t => unitS (tbl t).mid).flatten
def mu (ts : List (Fin 17)) : List (Fin 17) := (ts.map mu1).flatten

def adj (a b : Fin 17) : Prop := (tbl a).rgt = (tbl b).mid ∧ (tbl b).lft = (tbl a).mid ∧ (tbl a).co = (tbl b).ci
instance (a b : Fin 17) : Decidable (adj a b) := by unfold adj; infer_instance

def ChainEnd : Fin 17 → List (Fin 17) → Prop
  | a, [] => (tbl a).rgt = eos ∧ (tbl a).co = []
  | a, b :: ts => adj a b ∧ ChainEnd b ts

def ChainTo : Fin 17 → List (Fin 17) → Fin 17 → Prop
  | a, [], l => a = l
  | a, b :: xs, l => adj a b ∧ ChainTo b xs l

instance (a : Fin 17) (xs : List (Fin 17)) (l : Fin 17) : Decidable (ChainTo a xs l) := by
  induction xs generalizing a with
  | nil => unfold ChainTo; infer_instance
  | cons b xs ih => unfold ChainTo; exact instDecidableAnd

def Valid : List (Fin 17) → Prop
  | [] => False
  | t :: ts => (tbl t).lft = bos ∧ (tbl t).ci = [] ∧ ChainEnd t ts

lemma step_unit_adj (a b : Fin 17) (r : List Bool) (h : (tbl a).rgt = (tbl b).mid) :
    step (unitS (tbl a).mid ++ (unitS (tbl b).mid ++ r)) = imgS (tbl a).mid ++ step (unitS (tbl b).mid ++ r) := by
  have hm := (by decide : ∀ t : Fin 17, (tbl t).mid ≠ bos ∧ (tbl t).mid ≠ eos ∧ ((tbl t).mid = u0 → (tbl t).rgt = eos) ∧
      ((tbl t).mid = u1 → (tbl t).rgt = u1 ∨ (tbl t).rgt = u10 ∨ (tbl t).rgt = eos)) a
  have hb := (by decide : ∀ t : Fin 17, (tbl t).mid ≠ eos) b
  cases hma : (tbl a).mid with
  | bos => exact (hm.1 hma).elim
  | eos => exact (hm.2.1 hma).elim
  | u0 => exact (hb (h ▸ hm.2.2.1 hma)).elim
  | u00 | u01 | u10 => rfl
  | u1 => rcases h ▸ hm.2.2.2 hma with h' | h' | h' <;> [rw [h']; rw [h']; exact (hb h').elim] <;> rfl

lemma tok_img (t : Fin 17) : imgS (tbl t).mid = (tbl t).Z ++ (tbl t).co := by revert t; decide
lemma tok_flat (t : Fin 17) : (tbl t).ci ++ (tbl t).Z = flat (mu1 t) := by revert t; decide
lemma adj_mu : ∀ a b : Fin 17, adj a b → adj (lastM a) (tbl b).headM := by decide
lemma start_mu : ∀ t : Fin 17, (tbl t).lft = bos → (tbl (tbl t).headM).lft = bos ∧ (tbl (tbl t).headM).ci = [] := by decide
lemma end_mu : ∀ t : Fin 17, (tbl t).rgt = eos → (tbl (lastM t)).rgt = eos ∧ (tbl (lastM t)).co = [] := by decide
lemma mu1_chain : ∀ t : Fin 17, ChainTo (tbl t).headM (tbl t).tailM (lastM t) := by decide

lemma step_chain : ∀ (a : Fin 17) (ts : List (Fin 17)),
    ChainEnd a ts → (tbl a).ci ++ step (unitS (tbl a).mid ++ flat ts) = flat (mu (a :: ts))
  | a, [], h => by
    have hsu : step (unitS (tbl a).mid) = imgS (tbl a).mid := by cases (tbl a).mid <;> rfl
    simpa [flat, mu, hsu, tok_img a, h.2] using tok_flat a
  | a, b :: ts, ⟨hab, hrest⟩ => by
    have ih := step_chain b ts hrest
    show (tbl a).ci ++ step (unitS (tbl a).mid ++ (unitS (tbl b).mid ++ flat ts)) = flat (mu1 a ++ mu (b :: ts))
    rw [step_unit_adj a b _ hab.1, tok_img a, show flat (mu1 a ++ mu (b :: ts)) = flat (mu1 a) ++ flat (mu (b :: ts)) by simp [flat],
      ← tok_flat a, List.append_assoc, List.append_assoc, hab.2.2, ih]

lemma chainTo_append_end : ∀ (a l b : Fin 17) (xs ys : List (Fin 17)),
    ChainTo a xs l → adj l b → ChainEnd b ys → ChainEnd a (xs ++ b :: ys)
  | _, _, _, [], _, rfl, hab, hys => ⟨hab, hys⟩
  | _, l, b, c :: xs, ys, ⟨hac, hrest⟩, hab, hys => ⟨hac, chainTo_append_end c l b xs ys hrest hab hys⟩

lemma chainTo_end : ∀ (a l : Fin 17) (xs : List (Fin 17)),
    ChainTo a xs l → ((tbl l).rgt = eos ∧ (tbl l).co = []) → ChainEnd a xs
  | _, _, [], rfl, hend => hend
  | _, l, c :: xs, ⟨hac, hrest⟩, hend => ⟨hac, chainTo_end c l xs hrest hend⟩

lemma chainEnd_mu : ∀ (a : Fin 17) (ts : List (Fin 17)), ChainEnd a ts → ChainEnd (tbl a).headM ((tbl a).tailM ++ mu ts)
  | a, [], h => by simpa [mu] using chainTo_end _ (lastM a) _ (mu1_chain a) (end_mu a h.1)
  | a, b :: ts, ⟨hab, hrest⟩ => by
    show ChainEnd (tbl a).headM ((tbl a).tailM ++ ((tbl b).headM :: (tbl b).tailM ++ mu ts))
    rw [List.cons_append]
    exact chainTo_append_end _ (lastM a) _ _ _ (mu1_chain a) (adj_mu a b hab) (chainEnd_mu b ts hrest)

def toks : ℕ → List (Fin 17)
  | 0 => [15]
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

def lsum (f : Fin 17 → ℤ) : List (Fin 17) → ℤ
  | [] => 0
  | x :: xs => f x + lsum f xs

lemma lsum_append (f : Fin 17 → ℤ) : ∀ a b, lsum f (a ++ b) = lsum f a + lsum f b
  | [], _ => (zero_add _).symm
  | x :: a, b => by simp only [List.cons_append, lsum, lsum_append f a b, add_assoc]

def wLen : ℕ → Fin 17 → ℤ
  | 0, t => ((unitS (tbl t).mid).length : ℤ)
  | k + 1, t => lsum (wLen k) (mu1 t)

lemma len_w_add : ∀ k n, ((w (n + k)).length : ℤ) = lsum (wLen k) (toks n)
  | 0, n => by
    rw [Nat.add_zero, w_eq_flat n]
    induction toks n with
    | nil => rfl
    | cons t ts ih => rw [flat, List.map_cons, List.flatten_cons, List.length_append, Nat.cast_add]; exact congrArg (_ + ·) ih
  | k + 1, n => by
    have ih := len_w_add k (n + 1); rw [show n + 1 + k = n + (k + 1) by omega] at ih
    rw [ih]; show lsum (wLen k) (mu (toks n)) = lsum (wLen (k + 1)) (toks n)
    induction toks n with
    | nil => rfl
    | cons t ts ihs => rw [mu, List.map_cons, List.flatten_cons, lsum_append]; exact congrArg (_ + ·) ihs

lemma wLen_rec : ∀ t : Fin 17, wLen 7 t = wLen 6 t + 3 * wLen 5 t - 3 * wLen 4 t - 2 * wLen 3 t + 2 * wLen 2 t := by decide +kernel

lemma listSum_rec : ∀ ts : List (Fin 17),
    lsum (wLen 7) ts = lsum (wLen 6) ts + 3 * lsum (wLen 5) ts - 3 * lsum (wLen 4) ts - 2 * lsum (wLen 3) ts + 2 * lsum (wLen 2) ts
  | [] => rfl
  | t :: ts => by simp only [lsum]; linear_combination wLen_rec t + listSum_rec ts

end A289128P

open OMA.S_oeis_a289128 A289128P in
theorem OMA.solution : type_of% @OMA.S_oeis_a289128.main := fun n => by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 7
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
      have hA : A289131 (m + 7) = A289131 (m + 6) + 3 * A289131 (m + 5) - 3 * A289131 (m + 4) - 2 * A289131 (m + 3) + 2 * A289131 (m + 2) := rfl
      rw [hA, ← ih (m + 6) (by omega), ← ih (m + 5) (by omega), ← ih (m + 4) (by omega), ← ih (m + 3) (by omega), ← ih (m + 2) (by omega),
        len_w_add 7 m, len_w_add 6 m, len_w_add 5 m, len_w_add 4 m, len_w_add 3 m, len_w_add 2 m]
      exact listSum_rec (toks m)
