import OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.PiLex
import Mathlib.Tactic

section
namespace SixProfile

abbrev Q := Fin 6
abbrev Profile := Q → Q → ℕ

def Compatible (d : Profile) (f : Q → Q) : Prop :=
  ∀ i j, d i j ≤ d (f i) (f j) + 1

def Wins (d : Profile) : ℕ → Finset Q → Prop
  | 0, S => S.card ≤ 1
  | t+1, S => Wins d t S ∨ ∃ x y : Q, x ≠ y ∧ ∀ f : Q → Q,
      Compatible d f → d x y = d (f x) (f y) + 1 → Wins d t (S.image f)

theorem wins_sound {A : Type*} (M : DFA A Q) (d : Profile)
    (compat : ∀ a, Compatible d (fun q => M.step q a))
    (move : ∀ x y : Q, x ≠ y → ∃ a, d x y = d (M.step x a) (M.step y a) + 1)
    (t : ℕ) (S : Finset Q) (win : Wins d t S) :
    ∃ w : List A, w.length ≤ t ∧ (S.image fun q => M.evalFrom q w).card ≤ 1 := by
  induction t generalizing S with
  | zero => exact ⟨[], le_rfl, by simpa [Wins] using win⟩
  | succ t ih =>
    rcases win with h | ⟨x, y, hxy, h⟩
    · obtain ⟨w, hw, hs⟩ := ih S h
      exact ⟨w, by omega, hs⟩
    · obtain ⟨a, ha⟩ := move x y hxy
      obtain ⟨w, hw, hs⟩ := ih _ (h _ (compat a) ha)
      exact ⟨a :: w, by simp; omega, by simpa [Finset.image_image, Function.comp_def] using hs⟩

private theorem has_merge {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    ∃ k, ∃ w : List A, w.length = k ∧ M.evalFrom x w = M.evalFrom y w := by
  obtain ⟨w, z, hw⟩ := sync
  exact ⟨_, w, rfl, (hw x).trans (hw y).symm⟩

noncomputable def distance {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) : ℕ := by
  classical
  exact Nat.find (has_merge M sync x y)

theorem dist_spec {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    ∃ w : List A, w.length = distance M sync x y ∧ M.evalFrom x w = M.evalFrom y w := by
  classical
  exact Nat.find_spec (has_merge M sync x y)

theorem dist_le {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) {x y : Q}
    (w : List A) (h : M.evalFrom x w = M.evalFrom y w) : distance M sync x y ≤ w.length := by
  classical
  exact Nat.find_min' (has_merge M sync x y) ⟨w, rfl, h⟩

theorem dist_symm {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    distance M sync x y = distance M sync y x := by
  have le (i j : Q) : distance M sync i j ≤ distance M sync j i := by
    obtain ⟨w, hw, h⟩ := dist_spec M sync j i
    exact hw ▸ dist_le M sync w h.symm
  exact le_antisymm (le x y) (le y x)

theorem dist_eq_zero {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (x y : Q) :
    distance M sync x y = 0 ↔ x = y := by
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := dist_spec M sync x y
    have hw' : w = [] := List.length_eq_zero_iff.mp (hw.trans h)
    simpa [hw'] using heq
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (dist_le M sync [] (x := x) rfl)

theorem dist_compatible {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) (a : A) :
    Compatible (distance M sync) (fun q => M.step q a) := by
  intro x y
  obtain ⟨w, hw, h⟩ := dist_spec M sync (M.step x a) (M.step y a)
  simpa [hw] using dist_le M sync (x := x) (y := y) (a :: w) h

theorem dist_descent {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing)
    (x y : Q) (hxy : x ≠ y) :
    ∃ a, distance M sync x y = distance M sync (M.step x a) (M.step y a) + 1 := by
  obtain ⟨w, hw, h⟩ := dist_spec M sync x y
  cases w with
  | nil => exact False.elim (hxy h)
  | cons a w =>
    refine ⟨a, le_antisymm (dist_compatible M sync a x y) ?_⟩
    have := dist_le M sync (x := M.step x a) (y := M.step y a) w h
    simp only [List.length_cons] at hw
    omega

def RestrictedWins (allow : (Q → Q) → Prop) (d : Profile) : ℕ → Finset Q → Prop
  | 0, S => S.card ≤ 1
  | t+1, S => RestrictedWins allow d t S ∨ ∃ x y : Q, x ≠ y ∧ ∀ f : Q → Q,
      allow f → Compatible d f → d x y = d (f x) (f y) + 1 →
      RestrictedWins allow d t (S.image f)

theorem restricted_sound {A : Type*} (M : DFA A Q) (d : Profile)
    (allow : (Q → Q) → Prop)
    (ha : ∀ a, allow (fun q => M.step q a))
    (hc : ∀ a, Compatible d (fun q => M.step q a))
    (hd : ∀ x y : Q, x ≠ y → ∃ a, d x y = d (M.step x a) (M.step y a) + 1)
    (t : ℕ) (S : Finset Q) (hw : RestrictedWins allow d t S) :
    ∃ w : List A, w.length ≤ t ∧ (S.image fun q => M.evalFrom q w).card ≤ 1 := by
  induction t generalizing S with
  | zero => exact ⟨[], le_rfl, by simpa [RestrictedWins] using hw⟩
  | succ t ih =>
    rcases hw with h | ⟨x, y, hxy, h⟩
    · obtain ⟨w, hw, hs⟩ := ih S h
      exact ⟨w, by omega, hs⟩
    · obtain ⟨a, hda⟩ := hd x y hxy
      obtain ⟨w, hw, hs⟩ := ih _ (h _ (ha a) (hc a) hda)
      exact ⟨a :: w, by simp; omega, by simpa [Finset.image_image, Function.comp_def] using hs⟩

theorem restricted_reset {A : Type*} (M : DFA A Q) (hs : M.IsSynchronizing)
    (allow : (Q → Q) → Prop) (ha : ∀ a, allow (fun q => M.step q a))
    (t : ℕ) (h : RestrictedWins allow (distance M hs) t Finset.univ) :
    ∃ w : List A, M.IsSynchronizingWord w ∧ w.length ≤ t := by
  obtain ⟨w, hw, hs'⟩ :=
    restricted_sound M (distance M hs) allow ha (dist_compatible M hs) (dist_descent M hs) t _ h
  refine ⟨w, ⟨M.evalFrom M.start w, fun q => ?_⟩, hw⟩
  apply Finset.card_le_one.mp hs' <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem exists_hard_distance {A : Type*} (M : DFA A Q) (hs : M.IsSynchronizing)
    (k : ℕ) (hard : ¬∀ x y : Q, ∃ w : List A, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ k) :
    ∃ x y, k < distance M hs x y := by
  by_contra! hn
  apply hard
  intro x y
  obtain ⟨w, hw, hm⟩ := dist_spec M hs x y
  exact ⟨w, hm, hw.le.trans (hn x y)⟩

def edges : Fin 15 → Q × Q := ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

theorem edges_cover : ∀ x y : Q, x ≠ y →
    ∃ i : Fin 15, edges i = (x,y) ∨ edges i = (y,x) := by decide

structure Feasible (d : Profile) : Prop where
  zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  step : ∀ x y, x ≠ y → ∃ f : Q → Q, Compatible d f ∧ d x y = d (f x) (f y) + 1

theorem feasible_dist {A : Type*} (M : DFA A Q) (sync : M.IsSynchronizing) :
    Feasible (distance M sync) := by
  refine ⟨dist_eq_zero M sync, dist_symm M sync, ?_⟩
  intro x y h
  obtain ⟨a, ha⟩ := dist_descent M sync x y h
  exact ⟨_, dist_compatible M sync a, ha⟩

theorem Feasible.all_levels {d : Profile} (F : Feasible d) (x y : Q) (k : ℕ) (hk : k ≤ d x y) :
    ∃ i j : Q, d i j = k := by
  by_cases h : k = d x y
  · exact ⟨x, y, h.symm⟩
  have ne : x ≠ y := fun he => by have := (F.zero x y).mpr he; omega
  obtain ⟨f, _, hf⟩ := F.step x y ne
  exact F.all_levels (f x) (f y) k (by omega)
termination_by d x y

theorem Feasible.bounded {d : Profile} (F : Feasible d) (x y : Q) : d x y ≤ 15 := by
  classical
  let vals := Finset.univ.image (fun i : Fin 15 => d (edges i).1 (edges i).2)
  have sub : Finset.Icc 1 (d x y) ⊆ vals := by
    intro k hk
    obtain ⟨hp, hl⟩ := Finset.mem_Icc.mp hk
    obtain ⟨a, b, hab⟩ := F.all_levels x y k hl
    have ne : a ≠ b := fun he => by have := (F.zero a b).mpr he; omega
    obtain ⟨i, hi|hi⟩ := edges_cover a b ne
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simpa [hi] using hab⟩
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simpa [hi, F.symm b a] using hab⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simpa [Nat.card_Icc] using h

end SixProfile
end

section
namespace SixProfile.Replay

def coordinate (m q : Nat) : Nat := m / 6^q % 6

def imageMask (m s : Nat) : Nat :=
  (List.range 6).foldl (fun t q => if s.testBit q then t ||| (1 <<< coordinate m q) else t) 0

structure Letter where
  code : Nat

  desc : Nat
deriving Inhabited, Repr

def spoiled (letters : List Letter) (s winning : Nat) : Nat :=
  letters.foldl (fun bad f =>
    if winning.testBit (imageMask f.code s) then bad else bad ||| f.desc) 0

def step (letters : List Letter) (winning : Nat) : Nat :=
  (List.range 64).foldl (fun acc s =>
    if spoiled letters s winning != 32767 then acc ||| (1 <<< s) else acc) winning

def base : Nat := 4295033111

def game (letters : List Letter) : Nat → Nat
  | 0 => base
  | k + 1 => step letters (game letters k)

end SixProfile.Replay

namespace SixProfile.Replay

def action (m : ℕ) (q : Q) : Q :=
  ⟨coordinate m q, Nat.mod_lt _ (by decide : 0 < 6)⟩

def Covers (allow : (Q → Q) → Prop) (d : Profile) (letters : List Letter) : Prop :=
  ∀ (i : Fin 15) (f : Q → Q), allow f → Compatible d f →
    d (edges i).1 (edges i).2 = d (f (edges i).1) (f (edges i).2) + 1 →
      ∃ l ∈ letters, l.desc.testBit i = true ∧ action l.code = f

private theorem bit_fold {α : Type*} (xs : List α) (take : α → Bool) (flags : α → ℕ)
    (i initial : ℕ) :
    (xs.foldl (fun acc x => if take x then acc ||| flags x else acc) initial).testBit i = true ↔
      initial.testBit i = true ∨ ∃ x ∈ xs, take x = true ∧ (flags x).testBit i = true := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih =>
    cases h : take x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

private theorem singleton_bit (i j : ℕ) :
    (1 <<< i : ℕ).testBit j = true ↔ i = j := by
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

def mask (S : Finset Q) : ℕ :=
  (List.finRange 6).foldl
    (fun acc q => if decide (q ∈ S) then acc ||| (1 <<< (q : ℕ)) else acc) 0

theorem mask_bit (S : Finset Q) (i : ℕ) :
    (mask S).testBit i = true ↔ ∃ q ∈ S, (q : ℕ) = i := by
  unfold mask
  rw [bit_fold _ (fun q => decide (q ∈ S)) (fun q => 1 <<< (q : ℕ))]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_finRange, true_and,
    decide_eq_true_eq, singleton_bit]

theorem mask_image (m : ℕ) (S : Finset Q) :
    imageMask m (mask S) = mask (S.image (action m)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [imageMask, bit_fold, mask_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, mask_bit,
    singleton_bit, Finset.mem_image]
  constructor
  · rintro ⟨q, _, ⟨x, hx, rfl⟩, heq⟩
    exact ⟨action m x, ⟨x, hx, rfl⟩, heq⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
    exact ⟨x, x.isLt, ⟨x, hx, rfl⟩, heq⟩

theorem spoiled_bit (letters : List Letter) (s w i : ℕ) :
    (spoiled letters s w).testBit i = true ↔
      ∃ l ∈ letters, w.testBit (imageMask l.code s) = false ∧ l.desc.testBit i = true := by
  unfold spoiled
  have eq : (fun (acc : ℕ) (l : Letter) =>
      if w.testBit (imageMask l.code s) then acc else acc ||| l.desc) =
      (fun acc l => if !(w.testBit (imageMask l.code s)) then acc ||| l.desc else acc) := by
    funext acc l
    cases w.testBit (imageMask l.code s) <;> rfl
  rw [eq, bit_fold]
  simp

private theorem spoiled_lt (ls : List Letter) (hl : ∀ l ∈ ls, l.desc < 32768)
    (s w : ℕ) : spoiled ls s w < 32768 := by
  unfold spoiled
  generalize h : 0 = a
  have ha : a < 32768 := by omega
  clear h
  induction ls generalizing a with
  | nil => simpa
  | cons l ls ih =>
    apply ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    dsimp only
    split
    · exact ha
    · exact Nat.or_lt_two_pow (n := 15) ha (hl l List.mem_cons_self)

private theorem missing_bit (x : ℕ) (hx : x < 32768) (ne : x ≠ 32767) :
    ∃ i : Fin 15, x.testBit i = false := by
  by_contra! h
  apply ne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show 32767 = 2^15 - 1 by decide, Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 15
  · simpa [hj] using h ⟨j,hj⟩
  · rw [decide_eq_false_iff_not.mpr hj]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2^15 from hx)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

private theorem step_bit (ls : List Letter) (w s : ℕ) :
    (step ls w).testBit s = true →
      w.testBit s = true ∨ spoiled ls s w ≠ 32767 := by
  unfold step
  rw [bit_fold]
  intro h
  rcases h with old | ⟨k, _, hk, hit⟩
  · exact Or.inl old
  · have eq := (singleton_bit k s).1 hit
    subst k
    exact Or.inr (by simpa using hk)

theorem step_accepts (ls : List Letter) (w s : ℕ) (hs : s < 64)
    (h : spoiled ls s w ≠ 32767) : (step ls w).testBit s = true := by
  unfold step
  rw [bit_fold]
  exact Or.inr ⟨s, List.mem_range.mpr hs, by simpa using h, (singleton_bit s s).2 rfl⟩

theorem step_preserves (ls : List Letter) (w s : ℕ) (h : w.testBit s = true) :
    (step ls w).testBit s = true := by
  unfold step
  rw [bit_fold]
  exact Or.inl h

theorem imageMask_lt (code s : ℕ) : imageMask code s < 64 := by
  unfold imageMask
  have aux (qs : List ℕ) (a : ℕ) (ha : a < 64) :
      (qs.foldl (fun t q => if s.testBit q then t ||| (1 <<< coordinate code q) else t) a) < 64 := by
    induction qs generalizing a with
    | nil => exact ha
    | cons q qs ih =>
      apply ih
      dsimp only
      split
      · apply Nat.or_lt_two_pow (n := 6) ha
        have hc : coordinate code q < 6 := Nat.mod_lt _ (by decide)
        simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) hc
      · exact ha
  exact aux _ 0 (by decide)

private theorem edges_ne (i : Fin 15) : (edges i).1 ≠ (edges i).2 := by
  exact (by decide : ∀ k, (edges k).1 ≠ (edges k).2) i

theorem wins_of_game {allow : (Q → Q) → Prop} {d : Profile} {ls : List Letter} (covers : Covers allow d ls)
    (small : ∀ l ∈ ls, l.desc < 32768) (t : ℕ) (S : Finset Q)
    (win : (game ls t).testBit (mask S) = true) : RestrictedWins allow d t S := by
  induction t generalizing S with
  | zero =>
    exact (by decide +kernel : ∀ S : Finset Q, base.testBit (mask S) = true → S.card ≤ 1) S win
  | succ t ih =>
    rcases step_bit _ _ _ win with old | move
    · exact Or.inl (ih _ old)
    · obtain ⟨i, hi⟩ := missing_bit _ (spoiled_lt ls small _ _) move
      refine Or.inr ⟨(edges i).1, (edges i).2, edges_ne i, ?_⟩
      intro f hfA hf hstep
      obtain ⟨l, mem, dec, rfl⟩ := covers i f hfA hf hstep
      apply ih
      rw [← mask_image]
      by_contra! lost
      have hit := (spoiled_bit ls (mask S) (game ls t) i).2 ⟨l, mem, Bool.eq_false_iff.mpr lost, dec⟩
      simp [hi] at hit

theorem full_wins_of_game {allow : (Q → Q) → Prop} {d : Profile} {ls : List Letter} (covers : Covers allow d ls)
    (small : ∀ l ∈ ls, l.desc < 32768) (win : (game ls 25).testBit 63 = true) :
    RestrictedWins allow d 25 Finset.univ := by
  have eq : mask Finset.univ = 63 := by decide +kernel
  exact wins_of_game covers small 25 Finset.univ (by simpa only [eq] using win)

end SixProfile.Replay
end

section
namespace SixProfile

def relabel (d : Profile) (p : Equiv.Perm Q) : Profile := fun x y => d (p x) (p y)

def pairMask (p : Fin 15 → Bool) : ℕ :=
  (List.finRange 15).foldr (fun i rest => if p i then (2^i.val) ||| rest else rest) 0

theorem testBit_pairMask (p : Fin 15 → Bool) (j : ℕ) :
    (pairMask p).testBit j = decide (∃ i : Fin 15, i.val = j ∧ p i) := by
  have aux (xs : List (Fin 15)) : (xs.foldr (fun i rest => if p i then (2^i.val) ||| rest else rest) 0).testBit j =
      decide (∃ i ∈ xs, i.val = j ∧ p i) := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      by_cases hp : p i
      · simp [hp, ih, Nat.testBit_or, Nat.testBit_two_pow]
      · simp [hp, ih]
  simpa [pairMask] using aux (List.finRange 15)

def layerMask (d : Profile) (k : Fin 15) : ℕ :=
  pairMask (fun i => decide (d (edges i).1 (edges i).2 = k.val + 1))

def Canonical (d : Profile) : Prop :=
  ∀ (p : Equiv.Perm Q) (k : Fin 15),
    (∀ j < k, layerMask d j = layerMask (relabel d p) j) →
      layerMask d k ≤ layerMask (relabel d p) k

theorem exists_canonical (d : Profile) : ∃ p : Equiv.Perm Q, Canonical (relabel d p) := by
  classical
  let key (p : Equiv.Perm Q) : Lex (Fin 15 → ℕ) := toLex (layerMask (relabel d p))
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ key Finset.univ_nonempty
  refine ⟨p, fun q k h => ?_⟩
  have le := hp (q.trans p) (Finset.mem_univ _)
  exact Pi.apply_le_of_toLex le h

theorem Feasible.relabelled {d : Profile} (F : Feasible d) (p : Equiv.Perm Q) :
    Feasible (relabel d p) := by
  refine ⟨fun x y => (F.zero _ _).trans p.injective.eq_iff, fun x y => F.symm _ _, ?_⟩
  intro x y hxy
  obtain ⟨f, h, heq⟩ := F.step (p x) (p y) (p.injective.ne hxy)
  let g (q : Q) := p.symm (f (p q))
  refine ⟨g, fun i j => ?_, ?_⟩
  · simpa [relabel, g] using h (p i) (p j)
  · simpa [relabel, g] using heq

theorem wins_relabel (d : Profile) (p : Equiv.Perm Q) (t : ℕ) (S : Finset Q)
    (h : Wins (relabel d p) t S) : Wins d t (S.image p) := by
  induction t generalizing S with
  | zero => exact Finset.card_image_le.trans h
  | succ t ih =>
    rcases h with old | ⟨x, y, hxy, next⟩
    · exact Or.inl (ih _ old)
    refine Or.inr ⟨p x, p y, p.injective.ne hxy, ?_⟩
    intro f hf heq
    let g (q : Q) := p.symm (f (p q))
    have hcompat : Compatible (relabel d p) g := by
      intro i j
      simpa [relabel, g] using hf (p i) (p j)
    have hlower : relabel d p x y = relabel d p (g x) (g y) + 1 := by
      simpa [relabel, g] using heq
    simpa [Finset.image_image, Function.comp_def, g] using ih _ (next g hcompat hlower)

theorem layerMask_bit (d : Profile) (k : Fin 15) (i : Fin 15) :
    (layerMask d k).testBit i.val = decide (d (edges i).1 (edges i).2 = k.val + 1) := by
  rw [layerMask, testBit_pairMask]
  congr 1
  apply propext
  constructor
  · rintro ⟨j,hj,h⟩
    obtain rfl := Fin.ext hj
    simpa using h
  · intro h
    exact ⟨i, rfl, by simpa using h⟩

def letterConj (p : Equiv.Perm Q) (f : Q → Q) (x : Q) : Q := p.symm (f (p x))

def AllowedRank (r : Nat) (f : Q → Q) : Prop :=
  r ≤ (Finset.univ.image f).card

theorem card_image_letterConj (p : Equiv.Perm Q) (f : Q → Q) :
    (Finset.univ.image (letterConj p f)).card = (Finset.univ.image f).card := by
  have eq : Finset.univ.image (letterConj p f) = (Finset.univ.image f).image p.symm := by
    calc
      _ = ((Finset.univ.image p).image f).image p.symm := by
        simp only [Finset.image_image, Function.comp_def]
        rfl
      _ = _ := by rw [Finset.image_univ_of_surjective p.surjective]
  rw [eq, Finset.card_image_of_injective _ p.symm.injective]

structure RankFeasible (r : Nat) (d : Profile) : Prop extends Feasible d where
  rankedStep : ∀ x y, x ≠ y → ∃ f : Q → Q,
     AllowedRank r f ∧ Compatible d f ∧ d x y = d (f x) (f y) + 1

theorem rankFeasible_dist {α : Type*} (r : Nat) (M : DFA α Q) (hs : M.IsSynchronizing)
    (hr : ∀ a, AllowedRank r (fun q => M.step q a)) : RankFeasible r (distance M hs) := by
  refine ⟨feasible_dist M hs, ?_⟩
  intro x y hxy
  obtain ⟨a, ha⟩ := dist_descent M hs x y hxy
  exact ⟨_,hr a,dist_compatible M hs a,ha⟩

theorem RankFeasible.relabelled {r : Nat} {d : Profile} (F : RankFeasible r d)
    (p : Equiv.Perm Q) : RankFeasible r (relabel d p) := by
  refine ⟨F.toFeasible.relabelled p, ?_⟩
  intro x y hxy
  obtain ⟨f, hr, hf, hd⟩ := F.rankedStep (p x) (p y) (p.injective.ne hxy)
  refine ⟨letterConj p f, ?_, ?_, ?_⟩
  · simpa only [AllowedRank, card_image_letterConj] using hr
  · intro i j
    simpa [relabel, letterConj] using hf (p i) (p j)
  · simpa [relabel, letterConj] using hd

theorem restricted_wins_relabel (allow : (Q → Q) → Prop) (d : Profile)
    (p : Equiv.Perm Q) (closed : ∀ f, allow f → allow (letterConj p f))
    (t : Nat) (S : Finset Q) (h : RestrictedWins allow (relabel d p) t S) :
    RestrictedWins allow d t (S.image p) := by
  induction t generalizing S with
  | zero => exact Finset.card_image_le.trans h
  | succ t ih =>
    rcases h with old | ⟨x, y, hxy, next⟩
    · exact Or.inl (ih _ old)
    refine Or.inr ⟨p x, p y, p.injective.ne hxy, ?_⟩
    intro f ha hf heq
    have hc : Compatible (relabel d p) (letterConj p f) := by
      intro i j
      simpa [relabel, letterConj] using hf (p i) (p j)
    have hd : relabel d p x y = relabel d p (letterConj p f x) (letterConj p f y) + 1 := by
      simpa [relabel, letterConj] using heq
    simpa [Finset.image_image, Function.comp_def, letterConj] using
      ih _ (next (letterConj p f) (closed f ha) hc hd)

theorem reset_of_canonical_rank_game (r cut : Nat)
    (check : ∀ d, RankFeasible r d → Canonical d → (∃ x y, cut ≤ d x y) →
      RestrictedWins (AllowedRank r) d 25 Finset.univ)
    {α : Type*} (M : DFA α Q) (hs : M.IsSynchronizing)
    (hr : ∀ a, AllowedRank r (fun q => M.step q a))
    (hard : ∃ x y, cut ≤ distance M hs x y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  let d := distance M hs
  obtain ⟨p, hp⟩ := exists_canonical d
  have hard' : ∃ x y, cut ≤ relabel d p x y := by
    obtain ⟨x,y,h⟩ := hard
    exact ⟨p.symm x,p.symm y, by simpa [relabel,d] using h⟩
  have hw := check _ ((rankFeasible_dist r M hs hr).relabelled p) hp hard'
  have closed (f) : AllowedRank r f → AllowedRank r (letterConj p f) := by
    simp only [AllowedRank, card_image_letterConj, imp_self]
  have win : RestrictedWins (AllowedRank r) d 25 Finset.univ := by
    simpa [Finset.image_univ_of_surjective p.surjective] using
      restricted_wins_relabel (AllowedRank r) d p closed 25 Finset.univ hw
  exact restricted_reset M hs (AllowedRank r) hr 25 win
end SixProfile

namespace SixProfile

theorem reset_of_large_profile (cut budget : ℕ)
    (check : ∀ d : Profile, Feasible d → Canonical d → (∃ x y, cut ≤ d x y) →
      Wins d budget Finset.univ)
    {α : Type*} (M : DFA α Q) (hs : M.IsSynchronizing)
    (hard : ∃ x y, cut ≤ distance M hs x y) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ budget := by
  let d := distance M hs
  obtain ⟨p,hp⟩ := exists_canonical d
  have hard' : ∃ x y, cut ≤ relabel d p x y := by
    obtain ⟨x,y,h⟩ := hard
    exact ⟨p.symm x, p.symm y, by simpa [relabel,d] using h⟩
  have winn := check _ ((feasible_dist M hs).relabelled p) hp hard'
  have win : Wins d budget Finset.univ := by
    simpa [Finset.image_univ_of_surjective p.surjective] using wins_relabel d p budget _ winn
  obtain ⟨w, hw, one⟩ := wins_sound M d (dist_compatible M hs) (dist_descent M hs)
    budget _ win
  refine ⟨w, ⟨M.evalFrom M.start w, fun q => ?_⟩, hw⟩
  apply Finset.card_le_one.mp one <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
end SixProfile

namespace SixProfile

theorem all_of_canonical_game (cut budget : ℕ)
    (check : ∀ d : Profile, Feasible d → Canonical d → (∃ x y, cut ≤ d x y) →
      RestrictedWins (fun _ => True) d budget Finset.univ) :
    ∀ d : Profile, Feasible d → (∃ x y, cut ≤ d x y) →
      RestrictedWins (fun _ => True) d budget Finset.univ := by
  intro d F hd
  obtain ⟨p,hp⟩ := exists_canonical d
  obtain ⟨x,y,hxy⟩ := hd
  have hd' : ∃ x y, cut ≤ relabel d p x y :=
    ⟨p.symm x,p.symm y,by simpa [relabel] using hxy⟩
  have win := check _ (F.relabelled p) hp hd'
  simpa [Finset.image_univ_of_surjective p.surjective] using
    restricted_wins_relabel (fun _ => True) d p (fun _ _ => True.intro) budget Finset.univ win
end SixProfile
end

section
namespace SixProfile.Replay

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def endpoints : Array (Nat × Nat) :=
  #[(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pairIndex (q r : Nat) : Nat :=
  (#[15,0,1,2,3,4,0,15,5,6,7,8,1,5,15,9,10,11,2,6,9,15,12,13,3,7,10,12,15,14,4,8,11,13,14,15] : Array Nat)[q*6+r]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pairImage (m p : Nat) : Nat :=
  let e := endpoints[p]!
  pairIndex (coordinate m e.1) (coordinate m e.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def back (m frontier : Nat) : Nat :=
  (List.range 15).foldl (fun x p =>
    if frontier.testBit (pairImage m p) then x ||| (1 <<< p) else x) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def advance (seen frontier layer : Nat) (letters : List Letter) : List Letter :=
  letters.filterMap fun f =>
    let fresh := back f.code frontier &&& (32767 ^^^ seen)
    if fresh &&& layer == fresh then some { f with desc := f.desc ||| fresh } else none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def supported (letters : List Letter) (seen : Nat) : Bool :=
  letters.foldl (fun s f => s ||| f.desc) 0 == seen

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pairCount (s : Nat) : Nat := (List.range 15).countP s.testBit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def submasks (remaining : Nat) : List Nat :=
  (List.range 15).foldl (fun current p =>
    if remaining.testBit p then current ++ current.map (fun z => z ||| (1 <<< p))
    else current) [0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def initialLetters : List Letter := (List.range 46656).map fun c => ⟨c,0⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def isPermutation (code : Nat) : Bool := imageMask code 63 == 63
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def renamings : List Nat := (List.range 46656).filter isPermutation

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def acceptable (group : List Nat) (layer : Nat) : Bool :=
  group.all fun m => layer ≤ back m layer

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def stabilizer (group : List Nat) (layer : Nat) : List Nat :=
  group.filter fun m => layer == back m layer

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def visit (minimumDiameter : Nat) : Nat → Nat → Nat → List Letter → List Nat → Bool
  | 0, seen, _, alphabet, _ =>
      seen != 32767 || (game alphabet 25).testBit 63
  | fuel + 1, seen, frontier, alphabet, group =>
      if seen == 32767 then (game alphabet 25).testBit 63 else
      let remaining := 32767 ^^^ seen
      (submasks remaining).all fun layer =>
        if layer == 0 || pairCount (remaining ^^^ layer) + (15 - fuel) < minimumDiameter ||
            !acceptable group layer then true
        else
          let next := advance seen frontier layer alphabet
          let assigned := seen ||| layer
          !supported next assigned ||
            visit minimumDiameter fuel assigned layer next (stabilizer group layer)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def sixChecked : Bool := visit 8 15 0 32768 initialLetters renamings

end SixProfile.Replay

namespace SixProfile.Replay

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pairDist (d : Profile) (i : Fin 15) := d (edges i).1 (edges i).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
structure InductiveCoverage (d : Profile) (k seen : ℕ) (ls : List Letter) : Prop where
  maps : ∀ f : Q → Q, Compatible d f → ∃ l ∈ ls, action l.code = f ∧
    ∀ i : Fin 15, pairDist d i ≤ k →
      pairDist d i = d (f (edges i).1) (f (edges i).2) + 1 → l.desc.testBit i = true
  assigned : ∀ l ∈ ls, ∀ j, l.desc.testBit j = true → seen.testBit j = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem exists_code (f : Q → Q) : ∃ m < 46656, action m = f := by
  let m := (f 0).val + 6*(f 1).val + 36*(f 2).val + 216*(f 3).val + 1296*(f 4).val + 7776*(f 5).val
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  have h5 := (f 5).isLt
  refine ⟨m, by dsimp [m]; omega, ?_⟩
  funext q
  apply Fin.ext
  have qcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := (by decide : ∀ t : Q,
    t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) q
  rcases qcases with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [action, coordinate, m] <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_initial (d : Profile) : InductiveCoverage d 0 0 initialLetters := by
  constructor
  · intro f _
    obtain ⟨m, hm, hf⟩ := exists_code f
    refine ⟨⟨m, 0⟩, List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩, hf, ?_⟩
    intro i old eq
    omega
  · intro l hl j
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact id

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem filtered_or_bit {α : Type*} (xs : List α) (take : α → Bool)
    (flags : α → ℕ) (j a : ℕ) :
    (xs.foldl (fun z x => if take x then z ||| flags x else z) a).testBit j = true ↔
      a.testBit j = true ∨ ∃ x ∈ xs, take x = true ∧ (flags x).testBit j = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => cases h : take x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem back_bit (m t j : ℕ) :
    (back m t).testBit j = true ↔ j < 15 ∧ t.testBit (pairImage m j) = true := by
  unfold back
  rw [filtered_or_bit _ (fun i => t.testBit (pairImage m i)) (fun i => 1 <<< i)]
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem fresh_bit {seen frontier m j : ℕ} :
    (back m frontier &&& (32767 ^^^ seen)).testBit j = true ↔
    j < 15 ∧ frontier.testBit (pairImage m j) = true ∧ seen.testBit j = false := by
  rw [Nat.testBit_and, Nat.testBit_xor, Bool.and_eq_true, back_bit]
  have all : (32767 : ℕ).testBit j = decide (j < 15) := Nat.testBit_two_pow_sub_one 15 j
  by_cases h : j < 15 <;> simp [h, all]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem add_filter {ls : List Letter} {l : Letter} (hl : l ∈ ls)
    (seen frontier layer : ℕ)
    (h : (back l.code frontier &&& (32767 ^^^ seen)) &&& layer =
      (back l.code frontier &&& (32767 ^^^ seen))) :
    {l with desc := l.desc ||| (back l.code frontier &&& (32767 ^^^ seen))} ∈
      advance seen frontier layer ls := by
  apply List.mem_filterMap.mpr
  exact ⟨l, hl, by simp [h]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_advance {d : Profile} {k seen frontier layer : ℕ} {ls : List Letter}
    (_F : Feasible d) (c : InductiveCoverage d k seen ls)
    (seenSpec : ∀ i : Fin 15, seen.testBit i = true ↔ pairDist d i ≤ k)
    (frontSpec : ∀ (m : ℕ) (i : Fin 15), frontier.testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = k)
    (layerSpec : ∀ i : Fin 15, layer.testBit i = true ↔ pairDist d i = k+1) :
    InductiveCoverage d (k+1) (seen ||| layer) (advance seen frontier layer ls) := by
  constructor
  · intro f hf
    obtain ⟨l, hl, act, prev⟩ := c.maps f hf
    let fresh := back l.code frontier &&& (32767 ^^^ seen)
    have sub (j : ℕ) (hj : fresh.testBit j = true) : layer.testBit j = true := by
      obtain ⟨lt, ht, hs⟩ := fresh_bit.mp hj
      let i : Fin 15 := ⟨j, lt⟩
      have target := (frontSpec l.code i).mp ht
      rw [act] at target
      have xy := hf (edges i).1 (edges i).2
      have above : ¬ pairDist d i ≤ k := fun low => by
        have := (seenSpec i).mpr low
        simp [i, hs] at this
      apply (layerSpec i).mpr
      change pairDist d i ≤ _ at xy
      omega
    have eq : fresh &&& layer = fresh := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      cases v : fresh.testBit j <;> simp [sub, v]
    refine ⟨{l with desc := l.desc ||| fresh}, add_filter hl seen frontier layer eq, act, ?_⟩
    intro i hi heq
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases old : pairDist d i ≤ k
    · exact Or.inl (prev i old heq)
    · right
      apply fresh_bit.mpr
      refine ⟨i.isLt, (frontSpec l.code i).mpr ?_, ?_⟩
      · rw [act]
        omega
      · cases b : seen.testBit i with
        | false => rfl
        | true => exact False.elim (old ((seenSpec i).mp b))
  · intro m hm j hj
    obtain ⟨l, hl, ok⟩ := List.mem_filterMap.mp hm
    simp only at ok
    split at ok
    next keep =>
      obtain rfl := Option.some.inj ok
      rw [Nat.testBit_or, Bool.or_eq_true] at hj ⊢
      rcases hj with prior | fresh
      · exact Or.inl (c.assigned l hl j prior)
      · right
        have h := congrArg (fun x : ℕ => x.testBit j) (eq_of_beq keep)
        simpa only [Nat.testBit_and, fresh, Bool.true_and] using h
    next => contradiction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_terminal {d : Profile} {k seen : ℕ} {ls : List Letter} (_F : Feasible d)
    (c : InductiveCoverage d k seen ls) (ht : ∀ i : Fin 15, pairDist d i ≤ k) :
    Covers (fun _ => True) d ls := by
  intro i f _ hf hd
  obtain ⟨l, hl, act, prev⟩ := c.maps f hf
  exact ⟨l, hl, prev i (ht i) hd, act⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_small {d : Profile} {k seen : ℕ} {ls : List Letter}
    (c : InductiveCoverage d k seen ls) (hseen : seen < 32768) : ∀ l ∈ ls, l.desc < 32768 := by
  intro l hl
  exact (Nat.le_of_testBit (c.assigned l hl)).trans_lt hseen

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pairImage_eq (m : ℕ) (i : Fin 15) :
    pairImage m i = pairIndex (action m (edges i).1).val (action m (edges i).2).val := by
  have same : endpoints[i.val]! = ((edges i).1.val, (edges i).2.val) :=
    (by decide : ∀ t : Fin 15, endpoints[t.val]! = ((edges t).1.val, (edges t).2.val)) i
  simp [pairImage, same, action]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem lookup_pair (x y : Q) (hne : x ≠ y) :
    ∃ t : Fin 15, t.val = pairIndex x y ∧ (edges t = (x,y) ∨ edges t = (y,x)) := by
  exact (by decide : ∀ x y : Q, x ≠ y → ∃ t : Fin 15,
    t.val = pairIndex x y ∧ (edges t = (x,y) ∨ edges t = (y,x))) x y hne

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem diagonal_pairImage {d : Profile} (F : Feasible d) (m : ℕ) (i : Fin 15) :
    (32768 : ℕ).testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = 0 := by
  rw [pairImage_eq, F.zero]
  exact (by decide : ∀ x y : Q, (32768 : ℕ).testBit (pairIndex x y) = true ↔ x = y) _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem layer_pairImage {d : Profile} (F : Feasible d) (j : Fin 15) (m : ℕ) (i : Fin 15) :
    (layerMask d j).testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = j.val + 1 := by
  rw [pairImage_eq]
  generalize action m (edges i).1 = x
  generalize action m (edges i).2 = y
  simp only [layerMask, testBit_pairMask, decide_eq_true_eq]
  by_cases h : x = y
  · subst y
    have hi : pairIndex x x = 15 := (by decide : ∀ q : Q, pairIndex q q = 15) x
    simp only [hi, (F.zero x x).2 rfl, Nat.zero_ne_add_one, iff_false]
    rintro ⟨t, ht, _⟩
    omega
  · obtain ⟨t, ht, edge⟩ := lookup_pair x y h
    have val : d (edges t).1 (edges t).2 = d x y := by
      rcases edge with eq | eq
      · simp [eq]
      · simpa only [eq] using F.symm y x
    constructor
    · rintro ⟨u, hu, eq⟩
      obtain rfl : u = t := Fin.ext (hu.trans ht.symm)
      rwa [val] at eq
    · exact fun eq => ⟨t, ht, val.trans eq⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem coverage_supported {d : Profile} {k seen : ℕ} {ls : List Letter}
    (F : Feasible d) (c : InductiveCoverage d k seen ls) (hseen : seen < 32768)
    (seenSpec : ∀ i : Fin 15, seen.testBit i = true ↔ pairDist d i ≤ k) :
    supported ls seen = true := by
  unfold supported
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have sumBits := filtered_or_bit ls (fun _ => true) Letter.desc j 0
  simp at sumBits
  rw [sumBits]
  constructor
  · rintro ⟨l, hl, hj⟩
    exact c.assigned l hl j hj
  · intro on
    have lt : j < 15 := by
      by_contra! ge
      have b : seen < 2^j := hseen.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) ge)
      simp [Nat.testBit_lt_two_pow b] at on
    let i : Fin 15 := ⟨j, lt⟩
    have neq : (edges i).1 ≠ (edges i).2 := (by decide : ∀ t, (edges t).1 ≠ (edges t).2) i
    obtain ⟨f, hf, hd⟩ := F.step _ _ neq
    obtain ⟨l, hl, _, prev⟩ := c.maps f hf
    exact ⟨l, hl, prev i ((seenSpec i).mp on) hd⟩

end SixProfile.Replay

namespace SixProfile.Replay

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem maskBit (d : Profile) (j i : Fin 15) :
    (layerMask d j).testBit i = true ↔ d (edges i).1 (edges i).2 = j.val + 1 := by
  simp only [layerMask, testBit_pairMask, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, h⟩
    exact Fin.ext hk ▸ h
  · exact fun h => ⟨i, rfl, h⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem layer_small (d : Profile) (j : Fin 15) : layerMask d j < 32768 := by
  apply Nat.lt_pow_two_of_testBit (n := 15)
  intro i hi
  simp only [layerMask, testBit_pairMask, decide_eq_false_iff_not, not_exists]
  rintro k ⟨h, _⟩
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem member_submasks (s t : ℕ) (ht : t < 32768)
    (included : ∀ p : ℕ, t.testBit p = true → s.testBit p = true) :
    t ∈ submasks s := by
  let extend (ps : List Nat) (initial : Nat) :=
    ps.foldl (fun z p => if t.testBit p then z ||| (1 <<< p) else z) initial
  have mem (ps : List Nat) (acc : List Nat) {z : ℕ} (hz : z ∈ acc) :
      extend ps z ∈ ps.foldl (fun (xs : List Nat) p =>
        if s.testBit p then xs ++ xs.map (fun z => z ||| (1 <<< p)) else xs) acc := by
    induction ps generalizing acc z with
    | nil => exact hz
    | cons p ps ih =>
      dsimp [extend] at *
      by_cases hp : t.testBit p = true
      · simp only [hp, included p hp, if_true]
        exact ih _ (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨z, hz, rfl⟩)))
      · have hpt : t.testBit p = false := Bool.eq_false_iff.mpr hp
        cases hsp : s.testBit p
        · simpa [hpt, hsp] using ih acc hz
        · simp [hpt]
          exact ih _ (List.mem_append.mpr (Or.inl hz))
  have assemble : extend (List.range 15) 0 = t := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    change (List.foldl _ 0 (List.range 15)).testBit j = true ↔ _
    rw [filtered_or_bit (List.range 15) (fun i => t.testBit i) (fun i => 1 <<< i)]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨i, _, hi, he⟩
      subst j
      exact hi
    · intro hj
      have jl : j < 15 := by
        by_contra! old
        have h0 := Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) old))
        have hfalse : t.testBit j = false := h0
        simp [hfalse] at hj
      exact ⟨j, jl, hj, rfl⟩
  rw [← assemble]
  exact mem (List.range 15) [0] (List.mem_singleton_self 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem count_filter (s : ℕ) :
    pairCount s = ((Finset.univ : Finset (Fin 15)).filter (fun i : Fin 15 => s.testBit i.val)).card := by
  unfold pairCount
  rw [show List.range 15 = (List.finRange 15).map Fin.val by decide, List.countP_map]
  rw [List.countP_eq_length_filter, ← Finset.length_toList]
  apply List.Perm.length_eq
  apply List.perm_of_nodup_nodup_toFinset_eq (List.Nodup.filter _ (List.nodup_finRange _)) (Finset.nodup_toList _)
  ext p
  simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem bit32767 (j : ℕ) : (32767 : ℕ).testBit j = decide (j < 15) := by
  exact Nat.testBit_two_pow_sub_one 15 j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem xor_remaining (seen layer : Nat) (i : Fin 15)
    (hseen : seen.testBit i = false) (hl : layer.testBit i = false) :
    ((32767 ^^^ seen) ^^^ layer).testBit i = true := by
  simp [Nat.testBit_xor, bit32767, hseen, hl, i.isLt]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem enough_unassigned {d : Profile} (F : Feasible d)
    (hard : ∃ x y, 8 ≤ d x y) {k seen layer : ℕ}
    (old : ∀ i : Fin 15, seen.testBit i = true ↔ d (edges i).1 (edges i).2 ≤ k)
    (next : ∀ i : Fin 15, layer.testBit i = true ↔ d (edges i).1 (edges i).2 = k+1) :
    8 ≤ pairCount ((32767 ^^^ seen) ^^^ layer) + (k+1) := by
  classical
  obtain ⟨x, y, hd⟩ := hard
  let left := (Finset.univ : Finset (Fin 15)).filter
    (fun i : Fin 15 => (((32767 ^^^ seen) ^^^ layer).testBit i.val))
  let remValues := left.image (fun i => d (edges i).1 (edges i).2)
  have cover : Finset.Icc (k+2) 8 ⊆ remValues := by
    intro n hn
    obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨a,b,hab⟩ := F.all_levels x y n (hi.trans hd)
    have ne : a ≠ b := fun he => by have := (F.zero a b).mpr he; omega
    obtain ⟨i, edge⟩ := edges_cover a b ne
    have val : d (edges i).1 (edges i).2 = n := by
      rcases edge with h|h
      · simpa [h] using hab
      · simpa [h, F.symm b a] using hab
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, val⟩
    apply xor_remaining
    · apply Bool.eq_false_iff.mpr
      intro b; have := (old i).mp b; omega
    · apply Bool.eq_false_iff.mpr
      intro b; have := (next i).mp b; omega
  have count := (Finset.card_le_card cover).trans Finset.card_image_le
  change (Finset.Icc (k+2) 8).card ≤ left.card at count
  rw [Nat.card_Icc] at count
  rw [count_filter]
  change 8 ≤ left.card + (k+1)
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem high_bit {n j : ℕ} (hn : n < 32768) (hj : 15 ≤ j) : n.testBit j = false :=
  Nat.testBit_lt_two_pow (hn.trans_le (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem all_seen {seen : ℕ} (hs : seen < 32768)
    (all : ∀ i : Fin 15, seen.testBit i = true) : seen = 32767 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit32767]
  by_cases hj : j < 15
  · simpa [hj] using all ⟨j,hj⟩
  · simp [hj, high_bit hs (by omega : 15 ≤ j)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem some_next {d : Profile} (F : Feasible d) {seen k : ℕ}
    (hs : seen < 32768) (unfinished : seen ≠ 32767) (hk : k < 15)
    (old : ∀ i : Fin 15, seen.testBit i = true ↔ pairDist d i ≤ k) :
    layerMask d ⟨k,hk⟩ ≠ 0 := by
  by_contra hzero
  apply unfinished
  apply all_seen hs
  intro i
  apply (old i).2
  by_contra! h
  obtain ⟨x,y,he⟩ := F.all_levels (edges i).1 (edges i).2 (k+1) h
  have ne : x ≠ y := fun eq => by have := (F.zero x y).mpr eq; omega
  obtain ⟨j, he'⟩ := edges_cover x y ne
  have val : pairDist d j = k+1 := by
    rcases he' with eq|eq
    · simpa [pairDist, eq] using he
    · simpa [pairDist, eq, F.symm y x] using he
  have bit := (maskBit d ⟨k,hk⟩ j).mpr val
  simp [hzero] at bit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def GroupFixed (d : Profile) (k : ℕ) (group : List ℕ) : Prop :=
  ∀ m ∈ group, ∃ p : Equiv.Perm Q, (∀ x, p x = action m x) ∧
    ∀ j : Fin 15, j.val < k → layerMask d j = layerMask (relabel d p) j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem initial_fixed (d : Profile) : GroupFixed d 0 renamings := by
  intro m hm
  have full : imageMask m 63 = 63 := eq_of_beq (List.mem_filter.mp hm).2
  have maskFull : mask Finset.univ = 63 := by decide +kernel
  have surj : Function.Surjective (action m) := by
    intro y
    have h : (mask (Finset.univ.image (action m))).testBit y.val = true := by
      rw [← mask_image, maskFull, full]
      exact (by decide : ∀ y : Q, (63 : ℕ).testBit y.val = true) y
    obtain ⟨z, hz, heq⟩ := (mask_bit _ _).mp h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hz
    exact ⟨x, hx.trans (Fin.ext heq)⟩
  exact ⟨Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp surj), fun _ => rfl,
     fun _ h => (Nat.not_lt_zero _ h).elim⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem back_layer {d : Profile} (F : Feasible d) (j : Fin 15) (m : ℕ)
    (p : Equiv.Perm Q) (hp : ∀ x, p x = action m x) :
    back m (layerMask d j) = layerMask (relabel d p) j := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [back_bit]
  by_cases h : i < 15
  · let t : Fin 15 := ⟨i,h⟩
    change (i < 15 ∧ (layerMask d j).testBit (pairImage m t) = true) ↔
      (layerMask (relabel d p) j).testBit t = true
    rw [layer_pairImage F, maskBit]
    simp [h, relabel, hp]
  · simp [h, high_bit (layer_small (relabel d p) j) (by omega : 15 ≤ i)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem acceptable_actual {d : Profile} (F : Feasible d) (can : Canonical d)
    {k : ℕ} (hk : k < 15) {group : List ℕ} (fixed : GroupFixed d k group) :
    acceptable group (layerMask d ⟨k,hk⟩) = true := by
  apply List.all_eq_true.mpr
  intro m hm
  obtain ⟨p, hp, prior⟩ := fixed m hm
  simp only [decide_eq_true_eq]
  rw [back_layer F _ _ p hp]
  exact can p _ prior

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem stabilizer_fixed {d : Profile} (F : Feasible d)
    {k : ℕ} (hk : k < 15) {group : List ℕ} (fixed : GroupFixed d k group) :
    GroupFixed d (k+1) (stabilizer group (layerMask d ⟨k,hk⟩)) := by
  intro m hm
  obtain ⟨hm, eq⟩ := List.mem_filter.mp hm
  obtain ⟨p, hp, prior⟩ := fixed m hm
  refine ⟨p, hp, fun j hj => ?_⟩
  by_cases h : j.val < k
  · exact prior j h
  have ej : j = ⟨k,hk⟩ := Fin.ext (show j.val = k by omega)
  subst j
  exact (eq_of_beq eq).trans (back_layer F _ _ p hp)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem visit_sound {d : Profile} (F : Feasible d) (can : Canonical d)
    (hard : ∃ x y, 8 ≤ d x y) (fuel k seen frontier : ℕ) (ls : List Letter) (group : List ℕ)
    (time : fuel+k = 15) (hs : seen < 32768) (cov : InductiveCoverage d k seen ls)
    (seenSpec : ∀ i : Fin 15, seen.testBit i = true ↔ pairDist d i ≤ k)
    (frontSpec : ∀ (m : ℕ) (i : Fin 15), frontier.testBit (pairImage m i) = true ↔
      d (action m (edges i).1) (action m (edges i).2) = k)
    (fixed : GroupFixed d k group)
    (check : visit 8 fuel seen frontier ls group = true) : RestrictedWins (fun _ => True) d 25 Finset.univ := by
  have finish (full : seen = 32767) (hit : (game ls 25).testBit 63 = true) : RestrictedWins (fun _ => True) d 25 Finset.univ := by
    apply full_wins_of_game (coverage_terminal F cov ?_) (coverage_small cov hs) hit
    intro i
    apply (seenSpec i).mp
    simp [full, bit32767, i.isLt]
  induction fuel generalizing k seen frontier ls group with
  | zero =>
    have full : seen = 32767 := by
      apply all_seen hs
      intro i
      apply (seenSpec i).2
      have h := F.bounded (edges i).1 (edges i).2
      change d _ _ ≤ k
      omega
    exact finish full (by simpa [visit, full] using check)
  | succ fuel ih =>
    by_cases full : seen = 32767
    · exact finish full (by simpa [visit, full] using check)
    have hk : k < 15 := by omega
    let layer := layerMask d ⟨k,hk⟩
    have layerSpec (i : Fin 15) : layer.testBit i = true ↔ pairDist d i = k+1 :=
      maskBit d ⟨k,hk⟩ i
    have member : layer ∈ submasks (32767 ^^^ seen) := by
      apply member_submasks _ _ (layer_small d _)
      intro j hj
      by_cases lt : j < 15
      · let i : Fin 15 := ⟨j,lt⟩
        have val := (layerSpec i).1 hj
        have off : seen.testBit i = false := Bool.eq_false_iff.mpr
          (fun on => by have := (seenSpec i).mp on; omega)
        change (32767 ^^^ seen).testBit i.val = true
        simp [Nat.testBit_xor, bit32767, off, i.isLt]
      · simp [high_bit (layer_small d ⟨k,hk⟩) (by omega : 15 ≤ j)] at hj
    have valid := acceptable_actual F can hk fixed
    have nonzero : layer ≠ 0 := some_next F hs full hk seenSpec
    have enough := enough_unassigned F hard seenSpec layerSpec
    have pass : ¬ pairCount ((32767 ^^^ seen) ^^^ layer) + (15 - fuel) < 8 := by omega
    have assigned (i : Fin 15) : (seen ||| layer).testBit i = true ↔ pairDist d i ≤ k+1 := by
      rw [Nat.testBit_or, Bool.or_eq_true, seenSpec i, layerSpec i]
      omega
    have small : (seen ||| layer) < 32768 := Nat.or_lt_two_pow (n := 15) hs (layer_small d _)
    have cov' := coverage_advance F cov seenSpec frontSpec layerSpec
    have supported' := coverage_supported F cov' small assigned
    have all := check
    simp only [visit, if_neg (show ¬(seen == 32767) = true by simpa using full)] at all
    obtain step := List.all_eq_true.mp all layer member
    have next : visit 8 fuel (seen ||| layer) layer (advance seen frontier layer ls) (stabilizer group layer) = true := by
      simpa [nonzero, pass, show acceptable group layer = true from valid, supported'] using step
    apply ih (k+1) (seen ||| layer) layer _ _ (by omega) small cov' assigned
      (layer_pairImage F ⟨k,hk⟩) (stabilizer_fixed F hk fixed) next
    intro full' hit
    apply full_wins_of_game (coverage_terminal F cov' ?_) (coverage_small cov' small) hit
    intro i
    apply (assigned i).mp
    simp [full', bit32767, i.isLt]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem profiles_of_visit (checked : sixChecked = true) (d : Profile) (F : Feasible d)
    (can : Canonical d) (hard : ∃ x y, 8 ≤ d x y) : RestrictedWins (fun _ => True) d 25 Finset.univ := by
  apply visit_sound F can hard 15 0 0 32768 initialLetters renamings rfl (by decide)
    (coverage_initial d) ?_ (diagonal_pairImage F) (initial_fixed d) checked
  intro i
  have ne := (by decide : ∀ j : Fin 15, (edges j).1 ≠ (edges j).2) i
  have pos : pairDist d i ≠ 0 := fun h => ne ((F.zero _ _).1 h)
  simp [pos]

end SixProfile.Replay
end

section
namespace Cerny6Finite
universe u v
variable {α σ : Type*} {n : ℕ}

def code (M : DFA α σ) (e : σ ≃ Fin n) (a : α) : Fin n → Fin n :=
  fun q => e (M.step (e.symm q) a)

def codeSet (M : DFA α σ) (e : σ ≃ Fin n) : Set (Fin n → Fin n) :=
  Set.range (code M e)

def machine (S : Set (Fin n → Fin n)) (start : Fin n) : DFA S (Fin n) where
  step q a := a.1 q
  start := start
  accept := ∅

def encode (M : DFA α σ) (e : σ ≃ Fin n) (a : α) : codeSet M e :=
  ⟨code M e a, ⟨a, rfl⟩⟩

noncomputable def decode (M : DFA α σ) (e : σ ≃ Fin n) (a : codeSet M e) : α :=
  Classical.choose a.2

theorem step_decode (M : DFA α σ) (e : σ ≃ Fin n) (a : codeSet M e) (q : σ) :
    e (M.step q (decode M e a)) = a.1 (e q) := by
  have hh := congrFun (Classical.choose_spec a.2) (e q)
  simpa [code, decode] using hh

theorem eval_encode (M : DFA α σ) (e : σ ≃ Fin n) (q : σ) (w : List α) :
    (machine (codeSet M e) (e M.start)).evalFrom (e q) (w.map (encode M e)) =
      e (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simpa [DFA.evalFrom_cons, encode, code, machine] using ih (M.step q a)

theorem eval_decode (M : DFA α σ) (e : σ ≃ Fin n) (q : σ) (w : List (codeSet M e)) :
    e (M.evalFrom q (w.map (decode M e))) =
      (machine (codeSet M e) (e M.start)).evalFrom (e q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, DFA.evalFrom_cons]
    rw [ih, step_decode]
    rfl

def Strong {α σ : Type*} (M : DFA α σ) : Prop :=
  ∀ x y, ∃ w : List α, M.evalFrom x w = y

def AllPairs {α σ : Type*} (M : DFA α σ) (k : ℕ) : Prop :=
  ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ k

def HasTwo {α σ : Type*} (M : DFA α σ) : Prop :=
  ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y

def Reset {α σ : Type*} (M : DFA α σ) (k : ℕ) : Prop :=
  ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ k

theorem sync_iff (M : DFA α σ) (e : σ ≃ Fin n) :
    (machine (codeSet M e) (e M.start)).IsSynchronizing ↔ M.IsSynchronizing := by
  constructor
  · rintro ⟨w, p, hw⟩
    refine ⟨w.map (decode M e), e.symm p, fun q => e.injective ?_⟩
    rw [eval_decode, e.apply_symm_apply, hw]
  · rintro ⟨w, p, hw⟩
    refine ⟨w.map (encode M e), e p, fun q => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective q
    rw [eval_encode, hw]

theorem strong_iff (M : DFA α σ) (e : σ ≃ Fin n) :
    Strong (machine (codeSet M e) (e M.start)) ↔ Strong M := by
  constructor
  · intro h x y
    obtain ⟨w, hw⟩ := h (e x) (e y)
    exact ⟨w.map (decode M e), e.injective (by rwa [eval_decode])⟩
  · intro h x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨w, hw⟩ := h x y
    exact ⟨w.map (encode M e), by rw [eval_encode, hw]⟩

theorem allPairs_iff (M : DFA α σ) (e : σ ≃ Fin n) (k : ℕ) :
    AllPairs (machine (codeSet M e) (e M.start)) k ↔ AllPairs M k := by
  constructor
  · intro h x y
    obtain ⟨w, hm, hl⟩ := h (e x) (e y)
    exact ⟨w.map (decode M e), e.injective (by simpa only [eval_decode] using hm),
      by simpa only [List.length_map] using hl⟩
  · intro h x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    obtain ⟨w, hm, hl⟩ := h x y
    exact ⟨w.map (encode M e), by rw [eval_encode, eval_encode, hm],
      by simpa only [List.length_map] using hl⟩

theorem hasTwo_iff (M : DFA α σ) (e : σ ≃ Fin n) :
    HasTwo (machine (codeSet M e) (e M.start)) ↔ HasTwo M := by
  constructor
  · rintro ⟨a,x,y,h⟩
    refine ⟨decode M e a, e.symm x, e.symm y, fun q => ?_⟩
    have hh : a.1 (e q) = x ∨ a.1 (e q) = y := h (e q)
    rw [← step_decode] at hh
    exact hh.imp (fun he => e.injective (by simpa using he))
      (fun he => e.injective (by simpa using he))
  · rintro ⟨a,x,y,h⟩
    refine ⟨encode M e a, e x, e y, fun q => ?_⟩
    obtain ⟨z,rfl⟩ := e.surjective q
    change e (M.step (e.symm (e z)) a) = e x ∨ e (M.step (e.symm (e z)) a) = e y
    simpa using (h z).imp (congrArg e) (congrArg e)

theorem reset_iff (M : DFA α σ) (e : σ ≃ Fin n) (k : ℕ) :
    Reset (machine (codeSet M e) (e M.start)) k ↔ Reset M k := by
  constructor
  · rintro ⟨w, ⟨p, hw⟩, hl⟩
    refine ⟨w.map (decode M e), ⟨e.symm p, fun q => e.injective ?_⟩,
      by simpa only [List.length_map] using hl⟩
    rw [eval_decode, e.apply_symm_apply, hw]
  · rintro ⟨w, ⟨p, hw⟩, hl⟩
    refine ⟨w.map (encode M e), ⟨e p, fun q => ?_⟩,
      by simpa only [List.length_map] using hl⟩
    obtain ⟨x, rfl⟩ := e.surjective q
    rw [eval_encode, hw]

def FiniteResidual : Prop :=
  ∀ (S : Set (Fin 6 → Fin 6)) (s : Fin 6),
    let B := machine S s
    B.IsSynchronizing → Strong B → ¬ AllPairs B 6 → ¬ HasTwo B → Reset B 25

end Cerny6Finite
end

section
namespace CernySixMath

open Finset
variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

def Merges (M : DFA α Q) (S : Finset Q) (w : List α) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ M.evalFrom x w = M.evalFrom y w

private theorem triangular_dim {l d : ℕ} (v : Fin l → Fin d → ℚ)
    (f : Fin l → Fin d → ℚ)
    (diag : ∀ i, ∑ t, f i t * v i t ≠ 0)
    (lower : ∀ i j : Fin l, j < i → ∑ t, f i t * v j t = 0) : l ≤ d := by
  let A : Matrix (Fin l) (Fin d) ℚ := f
  let B : Matrix (Fin d) (Fin l) ℚ := fun t i => v i t
  have tri : (A * B).IsUpperTriangular := by
    intro i j hij
    exact lower i j hij
  have hd : (A * B).det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular tri, Finset.prod_ne_zero_iff]
    exact fun i _ => diag i
  have rk := Matrix.rank_of_isUnit (A * B)
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd))
  have le := (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)
  rwa [rk, Fintype.card_fin] at le

omit [Fintype Q] in
private theorem word_marks (M : DFA α Q) (S : Finset Q) (u : List α)
    (h : Merges M S u) (min : ∀ w, Merges M S w → u.length ≤ w.length) :
    ∃ (F : Fin u.length → Finset Q) (X Y : Fin u.length → Q),
      (∀ i, (F i).card = S.card) ∧
      (∀ i, X i ∈ F i ∧ Y i ∈ F i) ∧
      (∀ i j, j < i → ¬ (X i ∈ F j ∧ Y i ∈ F j)) := by
  obtain ⟨p, hp, q, hq, hne, hpq⟩ := h
  let E (i : Fin u.length) (x : Q) := M.evalFrom x (u.take i.val)
  let F (i : Fin u.length) := S.image (E i)
  have inj (i : Fin u.length) : Set.InjOn (E i) S := by
    intro x hx y hy he
    by_contra hn
    have hh := min (u.take i.val) ⟨x, hx, y, hy, hn, he⟩
    rw [List.length_take, Nat.min_eq_left i.isLt.le] at hh
    exact (Nat.not_le_of_gt i.isLt) hh
  refine ⟨F, (fun i => E i p), (fun i => E i q), fun i => Finset.card_image_iff.mpr (inj i),
    fun i => ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hq⟩, ?_⟩
  intro i j hji ⟨hx, hy⟩
  obtain ⟨s, hs, hes⟩ := Finset.mem_image.mp hx
  obtain ⟨t, ht, het⟩ := Finset.mem_image.mp hy
  have hxy : E i p ≠ E i q := fun he => hne (inj i hp hq he)
  have hst : s ≠ t := by
    rintro rfl
    exact hxy (hes.symm.trans het)
  let w := u.take j.val ++ u.drop i.val
  have mm : Merges M S w := by
    refine ⟨s, hs, t, ht, hst, ?_⟩
    change M.evalFrom s (u.take j.val ++ u.drop i.val) =
      M.evalFrom t (u.take j.val ++ u.drop i.val)
    simp only [DFA.evalFrom_of_append]
    change M.evalFrom (E j s) _ = M.evalFrom (E j t) _
    rw [hes, het]
    simpa only [E, ← DFA.evalFrom_of_append, List.take_append_drop] using hpq
  have lo := min w mm
  simp only [w, List.length_append, List.length_take,
    Nat.min_eq_left j.isLt.le, List.length_drop] at lo
  have hj : j.val < i.val := hji
  have hi := i.isLt
  omega

omit [Fintype Q] in

theorem compress_of_separator {d k : ℕ} (M : DFA α Q)
    (S : Finset Q) (hk : S.card = k) (hm : ∃ w, Merges M S w)
    (f : Q → Q → Fin d → ℚ)
    (sep : ∀ T : Finset Q, T.card = k → ∃ v : Fin d → ℚ,
      ∀ x y, (∑ t, f x y t * v t) ≠ 0 ↔ x ∈ T ∧ y ∈ T) :
    ∃ w : List α, Merges M S w ∧ w.length ≤ d := by
  classical
  have ex : ∃ n, ∃ u : List α, Merges M S u ∧ u.length = n := by
    obtain ⟨u, hu⟩ := hm
    exact ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, hwlen⟩ := Nat.find_spec ex
  have mn (u) (hu : Merges M S u) : w.length ≤ u.length :=
    hwlen ▸ Nat.find_min' ex ⟨u, hu, rfl⟩
  obtain ⟨F, X, Y, hcard, hdiag, hlow⟩ := word_marks M S w hw mn
  choose v hv using fun i => sep (F i) ((hcard i).trans hk)
  refine ⟨w, hw, triangular_dim v (fun i => f (X i) (Y i)) (fun i => (hv i _ _).2 (hdiag i)) ?_⟩
  intro i j hji
  by_contra h
  exact hlow i j hji ((hv j _ _).1 h)

omit [DecidableEq Q] in
private theorem code_inj (hn : Fintype.card Q = 6) :
    ∃ e : Q → ℚ, Function.Injective e := by
  let p := (Fintype.equivFin Q).trans (finCongr hn)
  refine ⟨fun q => ((p q).val : ℚ), ?_⟩
  intro a b hab
  apply p.injective
  apply Fin.ext
  change (↑(p a).val : ℚ) = ↑(p b).val at hab
  exact_mod_cast hab

private theorem complement_mem_iff {S C : Finset Q} (h : Finset.univ \ S = C) (x : Q) :
    x ∈ S ↔ x ∉ C := by
  rw [← h]
  simp

theorem compress5 (M : DFA α Q) (hn : Fintype.card Q = 6) (S : Finset Q)
    (hs : S.card = 5) (hm : ∃ w, Merges M S w) :
    ∃ w : List α, Merges M S w ∧ w.length ≤ 3 := by
  classical
  obtain ⟨e, he⟩ := code_inj hn
  apply compress_of_separator M S hs hm (fun x y => ![1, e x + e y, e x * e y])
  intro T ht
  have hc : (Finset.univ \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, ht]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
  refine ⟨![(e a)^2, -e a, 1], fun x y => ?_⟩
  have hx := complement_mem_iff ha x
  have hy := complement_mem_iff ha y
  simp only [Finset.mem_singleton] at hx hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul, mul_one]
  have eq : (e a)^2 + ((e x + e y) * -e a + (e x * e y)) =
    (e x - e a) * (e y - e a) := by ring
  rw [eq]
  simp [sub_ne_zero, he.eq_iff, hx, hy]

theorem compress4 (M : DFA α Q) (hn : Fintype.card Q = 6) (S : Finset Q)
    (hs : S.card = 4) (hm : ∃ w, Merges M S w) :
    ∃ w : List α, Merges M S w ∧ w.length ≤ 6 := by
  classical
  obtain ⟨e, he⟩ := code_inj hn
  apply compress_of_separator M S hs hm (fun x y =>
    ![1, e x + e y, (e x)^2 + (e y)^2, e x * e y,
      (e x)^2 * e y + e x * (e y)^2, (e x)^2 * (e y)^2])
  intro T ht
  have hc : (Finset.univ \ T).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hn, ht]
  obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc
  let v := e a * e b
  let u := -(e a + e b)
  refine ⟨![v^2, u*v, v, u^2, u, 1], fun x y => ?_⟩
  have hx := complement_mem_iff hab x
  have hy := complement_mem_iff hab y
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, one_mul, mul_one]
  let z := (e x - e a) * (e x - e b) * ((e y - e a) * (e y - e b))
  have heq : v^2 + ((e x + e y)*(u*v) + (((e x)^2+(e y)^2)*v +
    ((e x*e y)*u^2 + (((e x)^2*e y+e x*(e y)^2)*u + (e x)^2*(e y)^2)))) = z := by
    dsimp [z,u,v]
    ring
  rw [heq]
  simp [z, sub_ne_zero, he.eq_iff, hx, hy]

omit [Fintype Q] in

theorem card_image_lt_of_merges (M : DFA α Q) (S : Finset Q) (w : List α)
    (h : Merges M S w) : (S.image fun x => M.evalFrom x w).card < S.card := by
  obtain ⟨x, hx, y, hy, hne, heq⟩ := h
  exact lt_of_le_of_ne Finset.card_image_le fun eq =>
    hne (Finset.injOn_of_card_image_eq eq hx hy heq)

omit [Fintype Q] [DecidableEq Q] in
private theorem merge_exists (M : DFA α Q) (sync : M.IsSynchronizing) (S : Finset Q)
    (hs : 1 < S.card) : ∃ w, Merges M S w := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  obtain ⟨w, z, hz⟩ := sync
  exact ⟨w, x, hx, y, hy, hxy, (hz x).trans (hz y).symm⟩

theorem compress6 (M : DFA α Q) (hn : Fintype.card Q = 6) (S : Finset Q)
    (hs : S.card = 6) (hm : ∃ w, Merges M S w) :
    ∃ w : List α, Merges M S w ∧ w.length ≤ 1 := by
  apply compress_of_separator M S hs hm (fun _ _ _ => 1)
  intro T ht
  have hU : T = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_univ,hn,ht])
  refine ⟨fun _ => 1, fun x y => ?_⟩
  simp [hU]

def image (M : DFA α Q) (w : List α) := Finset.univ.image (fun q => M.evalFrom q w)

theorem image_append (M : DFA α Q) (u w : List α) :
    image M (u++w) = (image M u).image fun q => M.evalFrom q w := by
  simp [image, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]

theorem step_to_rank {k b : ℕ} (M : DFA α Q) (u : List α) (hs : (image M u).card ≤ k+1)
    (step : ∀ S : Finset Q, S.card = k+1 → ∃ w, Merges M S w ∧ w.length ≤ b) :
    ∃ v, (image M v).card ≤ k ∧ v.length ≤ u.length + b := by
  by_cases h : (image M u).card ≤ k
  · exact ⟨u, h, by omega⟩
  obtain ⟨w, hw, hl⟩ := step (image M u) (by omega)
  have hcard := card_image_lt_of_merges M _ _ hw
  refine ⟨u++w, ?_, ?_⟩
  · rw [image_append]; omega
  · simp; omega

theorem rank_three_in_ten (M : DFA α Q) (hn : Fintype.card Q = 6) (sync : M.IsSynchronizing) :
    ∃ u, (image M u).card ≤ 3 ∧ u.length ≤ 10 := by
  have init : (image M []).card ≤ 5+1 := by simp [image, hn]
  obtain ⟨w5, hw5, l5⟩ := step_to_rank M [] init (b := 1) (fun S hS =>
    compress6 M hn S hS (merge_exists M sync S (by omega)))
  obtain ⟨w4, hw4, l4⟩ := step_to_rank M w5 hw5 (b := 3) (fun S hS =>
    compress5 M hn S hS (merge_exists M sync S (by omega)))
  obtain ⟨w3, hw3, l3⟩ := step_to_rank M w4 hw4 (b := 6) (fun S hS =>
    compress4 M hn S hS (merge_exists M sync S (by omega)))
  simp only [List.length_nil] at l5
  exact ⟨w3, hw3, by omega⟩

omit [Fintype Q] [DecidableEq Q] in

theorem merge_by_diameter (M : DFA α Q) {D : ℕ}
    (diam : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ D)
    (S : Finset Q) (hs : 1 < S.card) : ∃ w, Merges M S w ∧ w.length ≤ D := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hs
  obtain ⟨w, he, hl⟩ := diam x y
  exact ⟨w, ⟨x, hx, y, hy, hxy, he⟩, hl⟩

private theorem reset_of_rank_one (M : DFA α Q) (w : List α) (h : (image M w).card ≤ 1) :
    M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem reset_of_diameter (M : DFA α Q) (hn : Fintype.card Q = 6) (sync : M.IsSynchronizing)
    (D : ℕ) (diam : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ D) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 10+2*D := by
  obtain ⟨u, hu, hul⟩ := rank_three_in_ten M hn sync
  obtain ⟨v, hv, hvl⟩ := step_to_rank M u hu (b := D)
    (fun S h => merge_by_diameter M diam S (by omega))
  obtain ⟨w, hw, hwl⟩ := step_to_rank M v hv (b := D)
    (fun S h => merge_by_diameter M diam S (by omega))
  exact ⟨w, reset_of_rank_one M w hw, by omega⟩

theorem diameter_seven_bound (M : DFA α Q) (hn : Fintype.card Q = 6) (sync : M.IsSynchronizing)
    (diam : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 24 :=
  reset_of_diameter M hn sync 7 diam

end CernySixMath
end

section
namespace Cerny6Residual

def HardGame25 : Prop :=
  ∀ d : SixProfile.Profile, SixProfile.Feasible d → (∃ x y, 8 ≤ d x y) →
    SixProfile.RestrictedWins (fun _ => True) d 25 Finset.univ

theorem finite_residual_of_game (h : HardGame25) : Cerny6Finite.FiniteResidual := by
  intro S s M hs _ _ _
  by_cases h7 : Cerny6Finite.AllPairs M 7
  · obtain ⟨w, hw, hl⟩ := CernySixMath.diameter_seven_bound M (by simp) hs h7
    exact ⟨w, hw, by omega⟩
  · have hh : ∃ x y, 8 ≤ SixProfile.distance M hs x y :=
      SixProfile.exists_hard_distance M hs 7 h7
    exact SixProfile.restricted_reset M hs (fun _ => True) (fun _ => trivial) 25
      (h _ (SixProfile.feasible_dist M hs) hh)

end Cerny6Residual
end

section
namespace Cerny6Residual
theorem finite_residual_of_sixChecked (h : SixProfile.Replay.sixChecked = true) :
    Cerny6Finite.FiniteResidual :=
  finite_residual_of_game (SixProfile.all_of_canonical_game 8 25
    (SixProfile.Replay.profiles_of_visit h))
end Cerny6Residual
end

section
namespace CernySixCompression

variable {α Q : Type*} [Fintype Q]

theorem short_fiber_collision {I : Type*} [Fintype I] (M : DFA α Q) (hsync : M.IsSynchronizing)
    (f : Q → I) (hf : Function.Surjective f) (e : I → Q) (hi : 2 ≤ Fintype.card I) :
    ∃ v : List α, v.length ≤ Fintype.card Q - Fintype.card I + 1 ∧
      ¬ Function.Injective (fun i => f (M.evalFrom (e i) v)) := by
  classical
  let Z : (I → ℚ) →ₗ[ℚ] ℚ := ∑ i : I, LinearMap.proj i
  have Z_apply (g : I → ℚ) : Z g = ∑ i, g i := by simp [Z]
  let H : Submodule ℚ (Q → ℚ) := LinearMap.ker (Z.comp (LinearMap.funLeft ℚ ℚ e))
  have memH (x : Q → ℚ) : x ∈ H ↔ ∑ i : I, x (e i) = 0 := by
    change Z (LinearMap.funLeft ℚ ℚ e x) = 0 ↔ _
    rw [Z_apply]
    rfl
  let lift : Z.ker →ₗ[ℚ] (Q → ℚ) := (LinearMap.funLeft ℚ ℚ f).comp Z.ker.subtype
  let orbit (v : List α) (g : Z.ker) : Q → ℚ := fun q => g.val (f (M.evalFrom q v))
  let V (k : ℕ) : Submodule ℚ (Q → ℚ) :=
    Submodule.span ℚ {x | ∃ (w : List α) (g : Z.ker), w.length ≤ k ∧ x = orbit w g}
  have gen (w : List α) (g : Z.ker) {k} (hw : w.length ≤ k) : orbit w g ∈ V k :=
    Submodule.subset_span ⟨w, g, hw, rfl⟩
  have mono {j k : ℕ} (h : j ≤ k) : V j ≤ V k := by
    apply Submodule.span_mono
    rintro _ ⟨w, g, hl, rfl⟩
    exact ⟨w, g, hl.trans h, rfl⟩
  have lift_inj : Function.Injective lift :=
    (LinearMap.funLeft_injective_of_surjective ℚ ℚ f hf).comp Subtype.val_injective
  have lift_le : LinearMap.range lift ≤ V 0 := by
    rintro _ ⟨g, rfl⟩
    exact gen [] g le_rfl
  have dim0 : Fintype.card I ≤ Module.finrank ℚ (V 0) + 1 := by
    have h1 := Submodule.finrank_mono lift_le
    rw [LinearMap.finrank_range_of_inj lift_inj] at h1
    have h2 := LinearMap.finrank_range_add_finrank_ker Z
    rw [Module.finrank_pi] at h2
    have h3 := Submodule.finrank_le (LinearMap.range Z)
    rw [Module.finrank_self] at h3
    omega
  have Hne : H ≠ ⊤ := by
    intro eq
    have hmem : (fun _ : Q => (1 : ℚ)) ∈ H := eq ▸ Submodule.mem_top
    have hzero := (memH _).mp hmem
    simp at hzero
    omega
  have dimH := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr Hne)
  rw [finrank_top, Module.finrank_pi] at dimH
  obtain ⟨r, z, hz⟩ := hsync
  let s := f z
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ht⟩ := exists_ne s
  let g₀ : I → ℚ := fun i => (if i = s then 1 else 0) - (if i = t then 1 else 0)
  have hg₀ : g₀ ∈ Z.ker := by
    rw [LinearMap.mem_ker, Z_apply]
    simp [g₀, Finset.sum_sub_distrib]
  have escape : orbit r ⟨g₀, hg₀⟩ ∉ H := by
    intro h
    have hzero := (memH _).mp h
    simp [orbit, hz, g₀, s, Ne.symm ht] at hzero
  have ex : ∃ k : ℕ, ¬ V k ≤ H :=
    ⟨r.length, fun h => escape (h (gen r _ le_rfl))⟩
  let d := Nat.find ex
  have bad : ¬ V d ≤ H := Nat.find_spec ex
  have good {j : ℕ} (hj : j < d) : V j ≤ H := by
    by_contra h
    exact Nat.find_min ex hj h
  have strict {j : ℕ} (hj : j < d) : V j < V (j + 1) := by
    refine lt_of_le_of_ne (mono (by omega)) fun eq => ?_
    let T (a : α) := LinearMap.funLeft ℚ ℚ (fun q => M.step q a)
    have step (a : α) (x : Q → ℚ) (hx : x ∈ V j) : T a x ∈ V j := by
      have incl : (V j).map (T a) ≤ V (j+1) := by
        rw [Submodule.map_span_le]
        rintro _ ⟨w, g, hl, rfl⟩
        exact gen (a :: w) g (by simp; omega)
      rw [← eq] at incl
      exact incl ⟨x, hx, rfl⟩
    have all (w : List α) (g : Z.ker) : orbit w g ∈ V j := by
      induction w with
      | nil => exact gen [] g (by simp)
      | cons a w ih => exact step a _ ih
    exact escape (good hj (all r _))
  have dim (j : ℕ) (hj : j ≤ d) : Fintype.card I + j ≤ Module.finrank ℚ (V j) + 1 := by
    induction j with
    | zero => simpa using dim0
    | succ j ih =>
      have h := ih (by omega)
      have h' := Submodule.finrank_lt_finrank_of_lt (strict (show j < d by omega))
      omega
  have dlen : d ≤ Fintype.card Q - Fintype.card I + 1 := by
    by_cases hd : d = 0
    · simp [hd]
    have hl := dim (d-1) (by omega)
    have hr := Submodule.finrank_mono (good (show d-1 < d by omega))
    omega
  have witness : ∃ (w : List α) (g : Z.ker), w.length ≤ d ∧ orbit w g ∉ H := by
    by_contra! h
    apply bad
    apply Submodule.span_le.mpr
    rintro _ ⟨w, g, hl, rfl⟩
    exact h w g hl
  obtain ⟨w, g, hw, hbad⟩ := witness
  refine ⟨w, hw.trans dlen, fun hinj => hbad ((memH _).mpr ?_)⟩
  let p : I ≃ I := Equiv.ofBijective _ ((Finite.injective_iff_bijective).mp hinj)
  calc
    ∑ i, orbit w g (e i) = ∑ i, g.val (p i) := rfl
    _ = ∑ i, g.val i := p.sum_comp _
    _ = 0 := (Z_apply _).symm.trans g.property

end CernySixCompression

namespace CernySixCompression

variable {α Q : Type*} [Fintype Q] [DecidableEq Q]

def outputs (M : DFA α Q) (u : List α) : Finset Q :=
  Finset.univ.image fun q => M.evalFrom q u

theorem pin_image_compression (M : DFA α Q) (hsync : M.IsSynchronizing) (u : List α)
    (hu : 2 ≤ (outputs M u).card) :
    ∃ w : List α, (outputs M w).card < (outputs M u).card ∧
      w.length ≤ 2 * u.length + (Fintype.card Q - (outputs M u).card) + 1 := by
  classical
  let R := outputs M u
  let f (q : Q) : R := ⟨M.evalFrom q u, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨v, hv, hcoll⟩ := short_fiber_collision M hsync f hsurj Subtype.val (by simpa [R] using hu)
  let step (q : Q) := M.evalFrom (M.evalFrom q v) u
  have hnot : ¬ Set.InjOn step R := by
    intro hinj
    apply hcoll
    intro i j h
    exact Subtype.ext (hinj i.property j.property (congrArg Subtype.val h))
  have heq : outputs M (u ++ v ++ u) = R.image step := by
    ext q
    simp [outputs, R, step, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  refine ⟨u ++ v ++ u, ?_, ?_⟩
  · rw [heq]
    exact lt_of_le_of_ne Finset.card_image_le (fun h => hnot (Finset.injOn_of_card_image_eq h))
  · simp only [Fintype.card_coe] at hv
    simp only [List.length_append]
    change v.length ≤ Fintype.card Q - (outputs M u).card + 1 at hv
    omega

private theorem sync_of_one (M : DFA α Q) {w : List α}
    (h : (outputs M w).card ≤ 1) : M.IsSynchronizingWord w := by
  refine ⟨M.evalFrom M.start w, fun q => ?_⟩
  apply Finset.card_le_one.mp h
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · exact Finset.mem_image.mpr ⟨M.start, Finset.mem_univ _, rfl⟩

theorem rank_two_from_four (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ v : List α, (outputs M v).card ≤ 2 ∧ v.length ≤ 3 * Fintype.card Q - 4 := by
  have three : ∃ u : List α, (outputs M u).card ≤ 3 ∧ u.length ≤ Fintype.card Q - 1 := by
    by_cases h : (outputs M [a]).card ≤ 3
    · exact ⟨[a], h, by simp; omega⟩
    obtain ⟨u, hr, hu⟩ := pin_image_compression M hsync [a] (by omega)
    simp only [List.length_singleton] at hu
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hul⟩ := three
  by_cases h : (outputs M u).card ≤ 2
  · exact ⟨u, h, by omega⟩
  obtain ⟨v, hr, hv⟩ := pin_image_compression M hsync u (by omega)
  exact ⟨v, by omega, by omega⟩

theorem rank_four_reset (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 4 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 7 * Fintype.card Q - 9 := by
  obtain ⟨v, hv, hvl⟩ := rank_two_from_four M hsync hn a ha
  by_cases h : (outputs M v).card ≤ 1
  · exact ⟨v, sync_of_one M h, by omega⟩
  obtain ⟨w, hr, hw⟩ := pin_image_compression M hsync v (by omega)
  exact ⟨w, sync_of_one M (by omega), by omega⟩

private theorem cerny_rank_four_of_eight (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 8 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  obtain ⟨w, hs, hl⟩ := rank_four_reset M hsync (by omega) a ha
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨w, hs, hl.trans ?_⟩
  rw [hk]
  have h1 : 8 + k - 1 = k + 7 := by omega
  have h2 : 7 * (8 + k) - 9 = 7*k+47 := by omega
  rw [h1, h2]
  nlinarith [Nat.zero_le (k*k)]

end CernySixCompression

namespace CernySixCompression

variable {α Q : Type*}

private theorem short_exit {S : Type*} (A : DFA α S) (x : S) (D : Finset S)
    (hex : ∃ w : List α, A.evalFrom x w ∉ D) :
    ∃ w : List α, A.evalFrom x w ∉ D ∧ w.length ≤ D.card := by
  classical
  let P (k : ℕ) := ∃ w : List α, w.length = k ∧ A.evalFrom x w ∉ D
  have ex : ∃ k, P k := by
    obtain ⟨w, h⟩ := hex
    exact ⟨_, w, rfl, h⟩
  obtain ⟨w, hl, hout⟩ := Nat.find_spec ex
  have shortest (u : List α) (hu : A.evalFrom x u ∉ D) : w.length ≤ u.length :=
    hl ▸ Nat.find_min' ex ⟨u, rfl, hu⟩
  let s (i : ℕ) := A.evalFrom x (w.take i)
  have inside (i : ℕ) (hi : i < w.length) : s i ∈ D := by
    by_contra h
    have h' := shortest (w.take i) h
    simp [List.length_take, min_eq_left hi.le] at h'
    omega
  have different {i j : ℕ} (hij : i < j) (hj : j < w.length) : s i ≠ s j := by
    intro eq
    have hu : A.evalFrom x (w.take i ++ w.drop j) ∉ D := by
      rw [DFA.evalFrom_of_append, show A.evalFrom x (w.take i) = A.evalFrom x (w.take j) from eq,
        ← DFA.evalFrom_of_append, List.take_append_drop]
      exact hout
    have h' := shortest _ hu
    simp only [List.length_append, List.length_take, min_eq_left (hij.trans hj).le,
      List.length_drop] at h'
    omega
  have inj : Set.InjOn s ↑(Finset.range w.length) := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with h|h|h
    · exact (different h (Finset.mem_range.mp hj) eq).elim
    · exact h
    · exact (different h (Finset.mem_range.mp hi) eq.symm).elim
  have count := Finset.card_le_card_of_injOn s
    (fun i hi => inside i (Finset.mem_range.mp hi)) inj
  exact ⟨w, hout, by simpa using count⟩

variable [Fintype Q] [DecidableEq Q]

private theorem pair_reserve (M : DFA α Q) (a : α) :
    ∃ P : Finset (Finset Q), P.card = Fintype.card Q - (outputs M [a]).card ∧
      P ⊆ Finset.univ.powersetCard 2 ∧
      ∀ p ∈ P, (p.image (fun q => M.step q a)).card ≤ 1 := by
  classical
  let R := outputs M [a]
  let f (q : Q) : R := ⟨M.step q a, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩
  have surj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp ht
    exact ⟨q, Subtype.ext hq⟩
  let g := Function.surjInv surj
  have right : Function.RightInverse g f := Function.rightInverse_surjInv surj
  let reps := Finset.univ.image g
  let rest := Finset.univ \ reps
  let pair (q : Q) : Finset Q := {q, g (f q)}
  have rep_mem (q : Q) : g (f q) ∈ reps := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have different (q : Q) (hq : q ∈ rest) : q ≠ g (f q) := by
    intro eq
    exact (Finset.mem_sdiff.mp hq).2 (eq ▸ rep_mem q)
  have inj : Set.InjOn pair rest := by
    intro p hp q _ eq
    have mem : p ∈ pair q := eq ▸ Finset.mem_insert_self p _
    rcases Finset.mem_insert.mp mem with h | h
    · exact h
    · exact ((Finset.mem_sdiff.mp hp).2 (Finset.mem_singleton.mp h ▸ rep_mem q)).elim
  refine ⟨rest.image pair, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn inj, Finset.card_sdiff_of_subset (Finset.subset_univ reps)]
    simp [reps, Finset.card_image_of_injective _ right.injective, R]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (different q hq)⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    have same : M.step (g (f q)) a = M.step q a := congrArg Subtype.val (right (f q))
    simp [pair, same]

theorem pair_merge_with_reserve (M : DFA α Q) (hsync : M.IsSynchronizing)
    (a : α) (S : Finset Q) (hS : S.card ≤ 2) :
    ∃ w : List α, (S.image fun q => M.evalFrom q w).card ≤ 1 ∧
      w.length ≤ (Fintype.card Q).choose 2 - (Fintype.card Q - (outputs M [a]).card) + 1 := by
  classical
  obtain ⟨P, hP, hsub, hmerge⟩ := pair_reserve M a
  let D := Finset.univ.powersetCard 2 \ P
  let A : DFA α (Finset Q) := {
    step := fun X c => X.image (fun q => M.step q c)
    start := S
    accept := ∅ }
  have eval (X : Finset Q) (w : List α) : A.evalFrom X w = X.image fun q => M.evalFrom q w := by
    induction w generalizing X with
    | nil => simp
    | cons c w ih =>
      rw [DFA.evalFrom_cons, ih]
      simp [A, Finset.image_image, Function.comp_def]
  obtain ⟨r, z, hr⟩ := hsync
  have exit : A.evalFrom S r ∉ D := by
    intro h
    have hc := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp h).1).2
    rw [eval] at hc
    have hle : (S.image fun q => M.evalFrom q r).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      rintro x hx y hy
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy
      exact (hr x').trans (hr y').symm
    omega
  obtain ⟨w, hw, hl⟩ := short_exit A S D ⟨r, exit⟩
  let X := A.evalFrom S w
  have small : X.card ≤ 2 := by
    rw [show X = _ from eval S w]
    exact Finset.card_image_le.trans hS
  have after : (X.image (fun q => M.step q a)).card ≤ 1 := by
    by_cases h : X.card ≤ 1
    · exact Finset.card_image_le.trans h
    have htwo : X ∈ Finset.univ.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by omega⟩
    by_contra bad
    exact hw (Finset.mem_sdiff.mpr ⟨htwo, fun hx => bad (hmerge X hx)⟩)
  refine ⟨w ++ [a], ?_, ?_⟩
  · rw [← eval, DFA.evalFrom_of_append]
    exact after
  · simp only [D, Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ, hP] at hl
    simp only [List.length_append, List.length_singleton]
    omega

theorem cerny_of_rank_four (M : DFA α Q) (hsync : M.IsSynchronizing)
    (hn : 7 ≤ Fintype.card Q) (a : α) (ha : (outputs M [a]).card ≤ 4) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card Q - 1)^2 := by
  by_cases h8 : 8 ≤ Fintype.card Q
  · exact cerny_rank_four_of_eight M hsync h8 a ha
  have h7 : Fintype.card Q = 7 := by omega
  obtain ⟨u, hu, hul⟩ := rank_two_from_four M hsync (by omega) a ha
  obtain ⟨w, hw, hwl⟩ := pair_merge_with_reserve M hsync a (outputs M u) hu
  have hcomp : outputs M (u ++ w) = (outputs M u).image fun q => M.evalFrom q w := by
    simp [outputs, Finset.image_image, DFA.evalFrom_of_append, Function.comp_def]
  refine ⟨u ++ w, sync_of_one M (hcomp ▸ hw), ?_⟩
  rw [h7] at hul hwl ⊢
  norm_num [Nat.choose] at hul hwl ⊢
  omega

end CernySixCompression

namespace CernySixCompression

theorem reset_length_of_rank {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hsync : M.IsSynchronizing) (k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ Fintype.card Q) (u : List α) (hu : (outputs M u).card ≤ k) :
    ∃ w : List α, M.IsSynchronizingWord w ∧
      w.length + Fintype.card Q + 1 ≤ 2^(k-1) * (u.length + (Fintype.card Q-k) + 2) := by
  induction k generalizing u with
  | zero => omega
  | succ k ih =>
    by_cases hzero : k = 0
    · subst k
      refine ⟨u, sync_of_one M hu, ?_⟩
      simp
      omega
    have step : ∃ v : List α, (outputs M v).card ≤ k ∧
        v.length ≤ 2*u.length + (Fintype.card Q-(k+1)) + 1 := by
      by_cases small : (outputs M u).card ≤ k
      · exact ⟨u, small, by omega⟩
      obtain ⟨v, hv, hl⟩ := pin_image_compression M hsync u (by omega)
      exact ⟨v, by omega, by omega⟩
    obtain ⟨v, hv, hl⟩ := step
    obtain ⟨w, hw, hlength⟩ := ih (by omega) (by omega) v hv
    refine ⟨w, hw, hlength.trans ?_⟩
    have capacity : v.length + (Fintype.card Q-k) + 2 ≤
        2 * (u.length + (Fintype.card Q-(k+1)) + 2) := by omega
    have exp : 2^k = 2^(k-1)*2 := by
      conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ]
    simp only [Nat.succ_sub_one, exp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ capacity

end CernySixCompression

namespace CernySixCompression
variable {α Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA α Q)

theorem six_short_rank_three (hn : Fintype.card Q = 6)
    (hs : M.IsSynchronizing) (u : List α) (hu : (outputs M u).card ≤ 3)
    (hl : u.length ≤ 3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  obtain ⟨w, hw, hg⟩ := reset_length_of_rank M hs 3 (by decide) (by omega) u hu
  rw [hn] at hg
  norm_num at hg
  exact ⟨w, hw, by omega⟩

theorem six_rank_three_letter (hn : Fintype.card Q = 6)
    (hs : M.IsSynchronizing) (a : α) (ha : (outputs M [a]).card ≤ 3) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 17 := by
  obtain ⟨w, hw, hg⟩ := reset_length_of_rank M hs 3 (by decide) (by omega) [a] ha
  rw [hn] at hg
  norm_num at hg
  exact ⟨w, hw, by omega⟩

theorem reset_from_small_and_merge_bound (u : List α) (hu : (outputs M u).card ≤ 2)
    (d : ℕ) (hp : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ d) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ u.length + d := by
  classical
  set S := outputs M u with he
  by_cases h1 : S.card ≤ 1
  · exact ⟨u, sync_of_one M (by simpa [he] using h1), by omega⟩
  have hc : S.card = 2 := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hEq : {x, y} = S := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
    rw [hc, Finset.card_pair hxy]
  obtain ⟨v, hv, hvl⟩ := hp x y
  refine ⟨u ++ v, ⟨M.evalFrom x v, fun q => ?_⟩, by simp; omega⟩
  have hq : M.evalFrom q u ∈ S := Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  rw [← hEq] at hq
  rw [DFA.evalFrom_of_append]
  rcases Finset.mem_insert.mp hq with h | h
  · rw [h]
  · rw [Finset.mem_singleton.mp h, ← hv]

theorem six_rank_four_diam_eleven (hn : Fintype.card Q = 6)
    (hs : M.IsSynchronizing) (a : α) (ha : (outputs M [a]).card ≤ 4)
    (hp : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 11) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  obtain ⟨u, hu, hul⟩ := rank_two_from_four M hs (by omega) a ha
  obtain ⟨w, hw, hwL⟩ := reset_from_small_and_merge_bound M u hu 11 hp
  exact ⟨w, hw, by omega⟩

theorem drop_if_internal_pair_merges (u v : List α)
    {a b : Q} (ha : a ∈ outputs M u) (hb : b ∈ outputs M u) (hne : a ≠ b)
    (hm : M.evalFrom a v = M.evalFrom b v) :
    (outputs M (u ++ v)).card < (outputs M u).card := by
  classical
  have hh : outputs M (u ++ v) = (outputs M u).image (fun q => M.evalFrom q v) := by
    simp [outputs, DFA.evalFrom_of_append, Finset.image_image, Function.comp_def]
  rw [hh]
  exact lt_of_le_of_ne Finset.card_image_le (fun h =>
    hne ((Finset.injOn_of_card_image_eq h) ha hb hm))

theorem six_rank_four_internal_merge (hn : Fintype.card Q = 6)
    (hs : M.IsSynchronizing) (a : α) (ha : (outputs M [a]).card ≤ 4)
    {x y : Q} (hx : x ∈ outputs M [a]) (hy : y ∈ outputs M [a]) (hne : x ≠ y)
    (v : List α) (hv : v.length ≤ 2) (hm : M.evalFrom x v = M.evalFrom y v) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  have hdrop := drop_if_internal_pair_merges M [a] v hx hy hne hm
  apply six_short_rank_three M hn hs ([a] ++ v) (by omega)
  simp
  omega

theorem exists_singular_letter (hn : 2 ≤ Fintype.card Q)
    (hs : M.IsSynchronizing) : ∃ a : α, (outputs M [a]).card < Fintype.card Q := by
  classical
  by_contra! h
  have hinj (a : α) : Function.Injective (fun q => M.step q a) := by
    have he : (Finset.univ.image (fun q => M.step q a)).card = Fintype.card Q := by
      have ha := h a
      change Fintype.card Q ≤ (Finset.univ.image (fun q => M.step q a)).card at ha
      exact le_antisymm (Finset.card_image_le.trans (le_of_eq Finset.card_univ)) ha
    have he' : (Finset.univ.image (fun q => M.step q a)).card = (Finset.univ : Finset Q).card := by
      simpa using he
    intro x y hxy
    exact Finset.injOn_of_card_image_eq he' (Finset.mem_univ x) (Finset.mem_univ y) hxy
  have hinjAll (w : List α) : Function.Injective (fun q => M.evalFrom q w) := by
    induction w with
    | nil => exact fun a b e => e
    | cons a w ih => exact ih.comp (hinj a)
  obtain ⟨w, x, hx⟩ := hs
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp
    (by simp only [Finset.card_univ]; omega : 1 < (Finset.univ : Finset Q).card)
  exact hab ((hinjAll w) ((hx a).trans (hx b).symm))

theorem six_rank_three_by_eleven (hn : Fintype.card Q = 6) (hs : M.IsSynchronizing) :
    ∃ u : List α, (outputs M u).card ≤ 3 ∧ u.length ≤ 11 := by
  obtain ⟨a, ha⟩ := exists_singular_letter M (by omega) hs
  have h4 : ∃ u : List α, (outputs M u).card ≤ 4 ∧ u.length ≤ 4 := by
    by_cases he : (outputs M [a]).card ≤ 4
    · exact ⟨[a], he, by simp⟩
    obtain ⟨u, hu, hl⟩ := pin_image_compression M hs [a] (by omega)
    simp only [List.length_singleton] at hl
    exact ⟨u, by omega, by omega⟩
  obtain ⟨u, hu, hul⟩ := h4
  by_cases he : (outputs M u).card ≤ 3
  · exact ⟨u, he, by omega⟩
  obtain ⟨v, hv, hl⟩ := pin_image_compression M hs u (by omega)
  exact ⟨v, by omega, by omega⟩

theorem six_pair_diam_seven (hn : Fintype.card Q = 6) (hs : M.IsSynchronizing)
    (hp : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 7) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  obtain ⟨u, hu, hul⟩ := six_rank_three_by_eleven M hn hs
  by_cases he : (outputs M u).card ≤ 2
  · obtain ⟨w, hw, hl⟩ := reset_from_small_and_merge_bound M u he 7 hp
    exact ⟨w, hw, by omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (outputs M u).card)
  obtain ⟨v, hv, hvl⟩ := hp x y
  have hd := drop_if_internal_pair_merges M u v hx hy hxy hv
  obtain ⟨w, hw, hl⟩ := reset_from_small_and_merge_bound M (u ++ v) (by omega) 7 hp
  simp only [List.length_append] at hl
  exact ⟨w, hw, by omega⟩

theorem six_short_rank_four_diam_eight (hn : Fintype.card Q = 6)
    (hs : M.IsSynchronizing) (u : List α) (hu : (outputs M u).card ≤ 4)
    (hul : u.length ≤ 3)
    (hp : ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ 8) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 25 := by
  have three : ∃ v : List α, (outputs M v).card ≤ 3 ∧ v.length ≤ 9 := by
    by_cases hlow : (outputs M u).card ≤ 3
    · exact ⟨u, hlow, by omega⟩
    obtain ⟨v, hv, hl⟩ := pin_image_compression M hs u (by omega)
    exact ⟨v, by omega, by omega⟩
  obtain ⟨v, hv, hvl⟩ := three
  by_cases he : (outputs M v).card ≤ 2
  · obtain ⟨w, hw, hl⟩ := reset_from_small_and_merge_bound M v he 8 hp
    exact ⟨w, hw, by omega⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (outputs M v).card)
  obtain ⟨t, ht, htl⟩ := hp x y
  have hd := drop_if_internal_pair_merges M v t hx hy hxy ht
  obtain ⟨w, hw, hl⟩ := reset_from_small_and_merge_bound M (v ++ t) (by omega) 8 hp
  simp only [List.length_append] at hl
  exact ⟨w, hw, by omega⟩

end CernySixCompression
end

section
namespace Cerny6Finite
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1

theorem residual_iff_original : FiniteResidual ↔ H2 := by
  constructor
  · intro h α σ _ M hn hs hsc hp h2
    let e := Fintype.equivFinOfCardEq hn
    have hh := h (codeSet M e) (e M.start) ((sync_iff M e).mpr hs)
      ((strong_iff M e).mpr hsc) (fun hp' => hp (by
        rw [hn]
        exact (allPairs_iff M e 6).mp hp')) (fun x => h2 ((hasTwo_iff M e).mp x))
    have out := (reset_iff M e 25).mp hh
    simpa [Reset, hn] using out
  · intro h S s M hs hsc hp h2
    refine h M (by simp) hs hsc ?_ h2
    change ¬ AllPairs M (Fintype.card (Fin 6))
    simpa only [Fintype.card_fin] using hp

end Cerny6Finite

namespace Cerny6Residual

open Cerny6Finite CernySixCompression
open OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1

noncomputable abbrev finiteAlphabet (S : Set (Fin 6 → Fin 6)) : Fintype S :=
  Fintype.ofFinite _

theorem alphabet_card_le (S : Set (Fin 6 → Fin 6)) :
    @Fintype.card S (finiteAlphabet S) ≤ 46656 := by
  classical
  let _ := finiteAlphabet S
  have h := Fintype.card_le_of_injective
    (Subtype.val : S → Fin 6 → Fin 6) Subtype.val_injective
  rw [Fintype.card_pi_const, Fintype.card_fin] at h
  exact h

def SlowCore : Prop :=
  ∀ (S : Set (Fin 6 → Fin 6)) (s : Fin 6),
    let M := machine S s
    M.IsSynchronizing → Strong M → ¬ HasTwo M →
    ¬ AllPairs M 7 →
    (∀ u : List S, u.length ≤ 3 → 3 < (outputs M u).card) →
    ((∃ a : S, (outputs M [a]).card ≤ 4) → ¬ AllPairs M 11) →
    ((∃ u : List S, u.length ≤ 3 ∧ (outputs M u).card ≤ 4) → ¬ AllPairs M 8) →
    Reset M 25

theorem slow_core_iff_H2 : SlowCore ↔ H2 := by
  rw [← residual_iff_original]
  constructor
  · intro h S s M hsync hsc _ hn2
    have h6 : Fintype.card (Fin 6) = 6 := by simp
    by_cases h7 : AllPairs M 7
    · exact six_pair_diam_seven M h6 hsync h7
    by_cases h3 : ∃ u : List S, u.length ≤ 3 ∧ (outputs M u).card ≤ 3
    · obtain ⟨u,hl,hr⟩ := h3
      exact six_short_rank_three M h6 hsync u hr hl
    by_cases h4 : (∃ a : S, (outputs M [a]).card ≤ 4) ∧ AllPairs M 11
    · obtain ⟨⟨a,ha⟩,hp⟩ := h4
      exact six_rank_four_diam_eleven M h6 hsync a ha hp
    by_cases h8 : (∃ u : List S, u.length ≤ 3 ∧ (outputs M u).card ≤ 4) ∧ AllPairs M 8
    · obtain ⟨⟨u,hl,hr⟩,hp⟩ := h8
      exact six_short_rank_four_diam_eight M h6 hsync u hr hl hp
    · exact h S s hsync hsc hn2 h7
        (fun u hu => Nat.lt_of_not_ge (fun hle => h3 ⟨u, hu, hle⟩))
        (fun ha hp => h4 ⟨ha,hp⟩) (fun hu hp => h8 ⟨hu,hp⟩)
  · intro h S s M hsync hsc hn2 h7 _ _ _
    refine h S s hsync hsc ?_ hn2
    intro hh
    apply h7
    intro x y
    obtain ⟨w,hm,hl⟩ := hh x y
    exact ⟨w,hm,by omega⟩

end Cerny6Residual
end

section
namespace Cerny6Residual

theorem h2_of_sixChecked (checked : SixProfile.Replay.sixChecked = true) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.H2 :=
  Cerny6Finite.residual_iff_original.mp (finite_residual_of_sixChecked checked)

theorem small_of_five_and_sixChecked
    (five : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.H1)
    (checked : SixProfile.Replay.sixChecked = true) :
    OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1.H1 :=
  OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.main five (h2_of_sixChecked checked)

end Cerny6Residual
end

section
namespace SixProfile.Replay.Strategy

def entry (packed s : ℕ) : ℕ := packed >>> (9*s)

def height (packed s : ℕ) : ℕ :=
  if base.testBit s then 0 else max 1 (min 25 ((entry packed s) &&& 31))

def request (packed s : ℕ) : ℕ := (entry packed s >>> 5) &&& 15

def verifies (letters : List Letter) (packed : ℕ) : Bool :=
  (List.range 64).all fun s =>
    base.testBit s || (decide (request packed s < 15) && letters.all fun f =>
      !(f.desc.testBit (request packed s)) ||
        decide (height packed (imageMask f.code s) < height packed s))

private theorem terminal_wins (ls : List Letter) (s t : ℕ) (h : base.testBit s = true) :
    (game ls t).testBit s = true := by
  induction t with
  | zero => exact h
  | succ t ih => exact step_preserves _ _ _ ih

private theorem winning_at_height (ls : List Letter) (data : ℕ) (ok : verifies ls data = true)
    (t s : ℕ) (hs : s < 64) (h : height data s ≤ t) : (game ls t).testBit s = true := by
  induction t generalizing s with
  | zero =>
    by_cases stop : base.testBit s = true
    · exact stop
    · simp [height, stop] at h
  | succ t ih =>
    by_cases stop : base.testBit s = true
    · exact terminal_wins ls s _ stop
    · unfold verifies at ok
      have row := (List.all_eq_true.mp ok) s (List.mem_range.mpr hs)
      simp [stop, List.all_eq_true] at row
      obtain ⟨short, lower⟩ := row
      apply step_accepts _ _ _ hs
      intro eq
      have allBits : ∀ j : Fin 15, Nat.testBit 32767 j = true := by decide
      have marked : (spoiled ls s (game ls t)).testBit (request data s) = true := by
        rw [eq]
        exact allBits ⟨_, short⟩
      obtain ⟨f, hf, lost, covers⟩ := (spoiled_bit _ _ _ _).mp marked
      have dec := lower f hf
      simp [covers] at dec
      have won := ih _ (imageMask_lt _ _) (by omega : height data (imageMask f.code s) ≤ t)
      simp [won] at lost

theorem verifies_wins {ls : List Letter} {packed : ℕ} (ok : verifies ls packed = true) :
    (game ls 25).testBit 63 = true := by
  apply winning_at_height ls packed ok 25 63 (by decide)
  unfold height
  split <;> omega

end SixProfile.Replay.Strategy
end

section
namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def bits (n : Nat) (p : Nat → Bool) : Nat :=
  (List.range n).foldr (fun i z => if p i then (1 <<< i) ||| z else z) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def firstFifteen := List.range 15

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def columns : Array (Array Nat) :=
  (firstFifteen.map fun p =>
    ((List.range 16).map fun j => bits 46656 (fun m => pairImage m p == j)).toArray).toArray

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def selectColumns (tab : Array (Array Nat)) (frontier : Nat) : Array Nat :=
  (firstFifteen.map fun p => (List.range 16).foldl (fun acc j =>
    if frontier.testBit j then acc ||| (tab[p]!)[j]! else acc) 0).toArray

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def hitsOutside (hit : Array Nat) (forbidden : Nat) : Nat :=
  firstFifteen.foldl (fun acc i => if forbidden.testBit i then acc ||| hit[i]! else acc) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def nextWitness (old hit : Array Nat) (seen : Nat) : Array Nat :=
  (firstFifteen.map fun p => old[p]! ||| (if seen.testBit p then 0 else hit[p]!)).toArray

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def support (codes seen : Nat) (witness : Array Nat) : Bool :=
  firstFifteen.all fun p => !seen.testBit p || (codes &&& witness[p]!) != 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def toLetters (codes : Nat) (witness : Array Nat) : List Letter :=
  (List.range 46656).filterMap fun m =>
    if codes.testBit m then some ⟨m, bits 15 (fun p => witness[p]!.testBit m)⟩ else none

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def finish (codes : Nat) (witness : Array Nat) : Bool :=
  (game (toLetters codes witness) 25).testBit 63

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def visitBits (tab : Array (Array Nat)) (terminal : Nat → Array Nat → Bool)
    (minimum : Nat) : Nat → Nat → Nat → Nat → Array Nat → List Nat → Bool
  | 0, seen, _, allowed, witnesses, _ => seen != 32767 || terminal allowed witnesses
  | fuel+1, seen, frontier, allowed, witnesses, group =>
    if seen == 32767 then terminal allowed witnesses else
    let hit := selectColumns tab frontier
    let remaining := 32767 ^^^ seen
    (submasks remaining).all fun layer =>
      if layer == 0 || pairCount (remaining ^^^ layer) + (15 - fuel) < minimum ||
          !acceptable group layer then true
      else
        let denied := hitsOutside hit (remaining &&& (32767 ^^^ layer))
        let codes := allowed ^^^ (allowed &&& denied)
        let witnesses' := nextWitness witnesses hit seen
        let assigned := seen ||| layer
        !support codes assigned witnesses' ||
          visitBits tab terminal minimum fuel assigned layer codes witnesses' (stabilizer group layer)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def checked := visitBits columns finish 8 15 0 32768 (2^46656-1) (Array.replicate 15 0) renamings

end SixProfile.Replay.BitParallel

namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem bits_spec (n : ℕ) (p : ℕ → Bool) (i : ℕ) :
    (bits n p).testBit i = true ↔ i < n ∧ p i = true := by
  have single (a j : ℕ) : (1 <<< a : ℕ).testBit j = decide (a = j) := by
    simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
  have fold (xs : List ℕ) :
      (xs.foldr (fun q z => if p q then (1 <<< q) ||| z else z) 0).testBit i = true ↔
      i ∈ xs ∧ p i = true := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases eq : i = a
      · subst a; cases v : p i <;> simp [v, ih, single] at *
      · cases v : p a <;> simp [v, ih, eq, Ne.symm eq, single]
  simpa [bits] using fold (List.range n)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem or_fold (xs : List Nat) (incl : Nat → Bool) (val : Nat → Nat) (a m : Nat) :
    (xs.foldl (fun acc p => if incl p then acc ||| val p else acc) a).testBit m = true ↔
      a.testBit m = true ∨ ∃ p ∈ xs, incl p = true ∧ (val p).testBit m = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => cases h : incl x <;> simp [List.foldl_cons, h, ih, Nat.testBit_or, or_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem cell {α : Type*} [Inhabited α] (n i : ℕ) (hi : i < n) (f : ℕ → α) :
    ((List.range n).map f).toArray[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa)]
  simp

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pairIndex_lt (m p : ℕ) : pairImage m p < 16 := by
  unfold pairImage
  generalize endpoints[p]! = e
  let i : Fin 6 := ⟨coordinate m e.1, Nat.mod_lt _ (by decide : 0 < 6)⟩
  let j : Fin 6 := ⟨coordinate m e.2, Nat.mod_lt _ (by decide : 0 < 6)⟩
  exact (by decide : ∀ x y : Fin 6, pairIndex x y < 16) i j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem hit_spec (t m i : ℕ) (hm : m < 46656) (hi : i < 15) :
    ((selectColumns columns t)[i]!).testBit m = true ↔ t.testBit (pairImage m i) = true := by
  rw [selectColumns, firstFifteen, cell 15 i hi, or_fold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  constructor
  · rintro ⟨j, hj, yes, hit⟩
    rw [columns, firstFifteen, cell 15 i hi, cell 16 j hj, bits_spec] at hit
    simpa [eq_of_beq hit.2] using yes
  · intro yes
    refine ⟨pairImage m i, pairIndex_lt m i, yes, ?_⟩
    rw [columns, firstFifteen, cell 15 i hi, cell 16 _ (pairIndex_lt m i), bits_spec]
    exact ⟨hm, by simp⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem denied_spec (t seen layer m : ℕ) (hm : m < 46656) :
    (hitsOutside (selectColumns columns t) ((32767 ^^^ seen) &&& (32767 ^^^ layer))).testBit m = true ↔
    ∃ i < 15, (back m t &&& (32767 ^^^ seen)).testBit i = true ∧ layer.testBit i = false := by
  unfold hitsOutside
  rw [firstFifteen, or_fold]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range]
  have bit (i : ℕ) (hi : i<15) : (32767 : Nat).testBit i = true :=
    (Nat.testBit_two_pow_sub_one 15 i).trans (decide_eq_true hi)
  constructor
  · rintro ⟨i, hi, both, hit⟩
    have front := (hit_spec t m i hm hi).mp hit
    rw [Nat.testBit_and, Bool.and_eq_true] at both
    simp [Nat.testBit_xor, bit i hi] at both
    exact ⟨i,hi,by simp [Nat.testBit_and, Nat.testBit_xor, back_bit, bit i hi, both.1, front, hi], both.2⟩
  · rintro ⟨i, hi, fresh, off⟩
    rw [Nat.testBit_and, Bool.and_eq_true, back_bit] at fresh
    have absent : seen.testBit i = false := by simpa [Nat.testBit_xor, bit i hi] using fresh.2
    exact ⟨i, hi, by simp [Nat.testBit_xor, bit i hi, off, absent], (hit_spec t m i hm hi).mpr fresh.1.2⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem is_subset (s t : ℕ) : s &&& t = s ↔ ∀ j, s.testBit j = true → t.testBit j = true := by
  constructor
  · intro e j on
    have := congrArg (fun x : Nat => x.testBit j) e
    simpa [on] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    cases v : s.testBit j <;> simp [v, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem allowed_spec (codes seen t layer m : ℕ) (hm : m < 46656) :
    (codes ^^^ (codes &&& hitsOutside (selectColumns columns t)
        ((32767 ^^^ seen) &&& (32767 ^^^ layer)))).testBit m = true ↔
    codes.testBit m = true ∧
      (back m t &&& (32767 ^^^ seen)) &&& layer = (back m t &&& (32767 ^^^ seen)) := by
  set bad := hitsOutside (selectColumns columns t) ((32767 ^^^ seen) &&& (32767 ^^^ layer))
  have logic : (codes ^^^ (codes &&& bad)).testBit m = true ↔
      codes.testBit m = true ∧ bad.testBit m ≠ true := by
    cases hc : codes.testBit m <;> cases hb : bad.testBit m <;> simp [hc,hb]
  rw [logic, is_subset]
  apply and_congr_right
  intro _
  change (¬ bad.testBit m = true) ↔ _
  rw [show bad.testBit m = true ↔ _ from denied_spec t seen layer m hm]
  constructor
  · intro no j on
    have on' : (back m t).testBit j = true ∧ (32767 ^^^ seen).testBit j = true := by
      simpa only [Nat.testBit_and, Bool.and_eq_true] using on
    have lt := (back_bit m t j).mp on'.1
    cases hj : layer.testBit j with
    | true => rfl
    | false => exact False.elim (no ⟨j, lt.1, on, hj⟩)
  · rintro h ⟨j, _, on, off⟩
    simp [h j on] at off

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def letterFlags (w : Array Nat) (m : Nat) := bits 15 (fun p => w[p]!.testBit m)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem advance_flags (w : Array Nat) (seen t m : ℕ) (hm : m < 46656) :
    letterFlags (nextWitness w (selectColumns columns t) seen) m =
      letterFlags w m ||| (back m t &&& (32767 ^^^ seen)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [letterFlags, letterFlags, bits_spec, Nat.testBit_or, Bool.or_eq_true, bits_spec,
    Nat.testBit_and, Bool.and_eq_true, back_bit]
  by_cases hj : j < 15
  · have on : (32767 : Nat).testBit j = true :=
      (Nat.testBit_two_pow_sub_one 15 j).trans (decide_eq_true hj)
    rw [nextWitness, firstFifteen, cell 15 j hj]
    cases hs : seen.testBit j <;>
      simp [hs, hj, on, hit_spec t m j hm hj, Bool.or_eq_true, Nat.testBit_xor]
  · simp [hj]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem advance_list (codes seen t layer : ℕ) (w : Array Nat) :
    advance seen t layer (toLetters codes w) =
    toLetters (codes ^^^ (codes &&& hitsOutside (selectColumns columns t)
      ((32767 ^^^ seen) &&& (32767 ^^^ layer)))) (nextWitness w (selectColumns columns t) seen) := by
  unfold toLetters advance
  rw [List.filterMap_filterMap]
  apply List.filterMap_congr
  intro m mem
  have hm := List.mem_range.mp mem
  have keep := allowed_spec codes seen t layer m hm
  by_cases hc : codes.testBit m = true
  · by_cases sub : (back m t &&& (32767 ^^^ seen)) &&& layer = (back m t &&& (32767 ^^^ seen))
    · have ok := keep.mpr ⟨hc,sub⟩
      rw [if_pos ok]
      simp [hc, sub]
      exact (advance_flags w seen t m hm).symm
    · have no : ¬ _ := fun yes => sub (keep.mp yes).2
      rw [if_neg no]
      simp [hc,sub]
  · have no : ¬ _ := fun yes => hc (keep.mp yes).1
    rw [if_neg no]
    simp [hc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem support_implied (codes s : Nat) (w : Array Nat)
    (sup : supported (toLetters codes w) s = true) : support codes s w = true := by
  apply List.all_eq_true.mpr
  intro p hp
  by_cases on : s.testBit p = true
  · have eq := eq_of_beq sup
    have bit := congrArg (fun x : Nat => x.testBit p) eq
    change ((toLetters codes w).foldl (fun a (l : Letter) => a ||| l.desc) 0).testBit p =
      s.testBit p at bit
    rw [on] at bit
    have find (ls : List Letter) (acc : Nat) :
        (ls.foldl (fun z l => z ||| l.desc) acc).testBit p = true ↔
        acc.testBit p = true ∨ ∃ l ∈ ls, l.desc.testBit p = true := by
      induction ls generalizing acc with
      | nil => simp
      | cons l ls ih => simp [List.foldl_cons, ih, or_assoc]
    obtain ⟨l, hl, hw⟩ : ∃ l ∈ toLetters codes w, l.desc.testBit p = true := by
      simpa [find] using bit
    obtain ⟨m, _, h⟩ := List.mem_filterMap.mp hl
    split at h
    next active =>
      obtain rfl := Option.some.inj h
      have witness := (bits_spec 15 (fun j => w[j]!.testBit m) p).mp hw
      have bitm : (codes &&& w[p]!).testBit m = true := by simp [active, witness.2]
      have nonzero : codes &&& w[p]! ≠ 0 := by
        intro z
        simp [z] at bitm
      simp [on, nonzero]
    next => simp at h
  · simp [Bool.eq_false_iff.mpr on]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem check_of_visitBits (terminal : Nat → Array Nat → Bool)
    (terminalSound : ∀ c w, terminal c w = true → (game (toLetters c w) 25).testBit 63 = true)
    (minimum fuel seen t codes : Nat) (w : Array Nat) (group : List Nat)
    (h : visitBits columns terminal minimum fuel seen t codes w group = true) :
    visit minimum fuel seen t (toLetters codes w) group = true := by
  induction fuel generalizing seen t codes w group with
  | zero =>
    by_cases full : seen = 32767
    · exact (by simpa [visit, full] using terminalSound codes w (by simpa [visitBits, full] using h))
    · simp [visit, full]
  | succ fuel ih =>
    by_cases full : seen = 32767
    · exact (by simpa [visit, full] using terminalSound codes w (by simpa [visitBits, full] using h))
    simp only [visitBits, if_neg (show ¬(seen == 32767) = true by simpa using full)] at h
    simp only [visit, if_neg (show ¬(seen == 32767) = true by simpa using full)]
    apply List.all_eq_true.mpr
    intro l hl
    have next := List.all_eq_true.mp h l hl
    by_cases guard : (l == 0 || pairCount ((32767 ^^^ seen) ^^^ l) + (15 - fuel) < minimum ||
        !acceptable group l) = true
    · simp only [guard, if_true]
    simp only [if_neg guard] at next ⊢
    rw [advance_list]
    let nextCodes := codes ^^^ (codes &&& hitsOutside (selectColumns columns t) ((32767 ^^^ seen) &&& (32767 ^^^ l)))
    let nextW := nextWitness w (selectColumns columns t) seen
    change (!supported (toLetters nextCodes nextW) (seen ||| l) ||
      visit minimum fuel (seen ||| l) l (toLetters nextCodes nextW) (stabilizer group l)) = true
    by_cases sup : supported (toLetters nextCodes nextW) (seen ||| l) = true
    · have fastSup := support_implied nextCodes (seen ||| l) nextW sup
      change (!support nextCodes (seen ||| l) nextW ||
        visitBits columns terminal minimum fuel (seen ||| l) l nextCodes nextW (stabilizer group l)) = true at next
      simp only [fastSup, Bool.not_true, Bool.false_or] at next
      simp only [sup, Bool.not_true, Bool.false_or]
      exact ih _ _ _ _ _ next
    · simp [Bool.eq_false_iff.mpr sup]

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem initial_bits : toLetters (2^46656-1) (Array.replicate 15 0) = initialLetters := by
  unfold initialLetters toLetters
  rw [show (List.range 46656).map (fun c => Letter.mk c 0) =
    (List.range 46656).filterMap (fun c => some (Letter.mk c 0)) from (congrFun (@List.filterMap_eq_map Nat Letter (fun c => Letter.mk c 0)) (List.range 46656)).symm]
  apply List.filterMap_congr
  intro m hm
  have lt := List.mem_range.mp hm
  have z : bits 15 (fun p => ((Array.replicate 15 (0 : Nat))[p]!).testBit m) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [bits_spec]
    simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false, not_and]
    intro hi
    rw [getElem!_pos _ _ (by simpa using hi)]
    simp
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true lt, if_pos rfl, z]

set_option maxRecDepth 10000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_of_checked (h : checked = true) : sixChecked = true := by
  have check := check_of_visitBits finish (fun _ _ => id) 8 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings h
  rwa [initial_bits] at check

end SixProfile.Replay.BitParallel
namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def sparseIndices : Nat → Nat → List Nat
  | 0, c => if c.testBit 0 then [0] else []
  | k+1, c => if c == 0 then [] else
     let w := 2^k
     sparseIndices k (c % 2^w) ++ (sparseIndices k (c >>> w)).map (w + ·)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sparseIndices_spec (k c : Nat) :
    sparseIndices k c = (List.range (2^k)).filter c.testBit := by
  induction k generalizing c with
  | zero => by_cases h : c.testBit 0 = true <;> simp [sparseIndices, h]
  | succ k ih =>
    by_cases hz : c = 0
    · subst c; simp [sparseIndices]
    · let w := 2^k
      have hp : 2^(k+1) = w+w := by simp [w, Nat.pow_succ, Nat.mul_two]
      rw [hp, List.range_add, List.filter_append, List.filter_map]
      simp only [sparseIndices, beq_iff_eq, hz, if_false, ih]
      congr 1
      · apply List.filter_congr
        intro i hi
        simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]
      · congr 1
        apply List.filter_congr
        intro i _
        exact Nat.testBit_shiftRight c (i := w) (j := i)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rangeFilterBound (r t : Nat) :
    (List.range (r+t)).filter (fun i => decide (i < r)) = List.range r := by
  rw [List.range_add, List.filter_append, List.filter_map]
  have h : (List.range r).filter (fun i => decide (i < r)) = List.range r := by
    apply List.filter_eq_self.mpr
    intro x hx; exact decide_eq_true (List.mem_range.mp hx)
  rw [h]
  have h' : (List.range t).filter ((fun i => decide (i < r)) ∘ (r+·)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _; simp
  rw [h']; simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def sparseCodes (c : Nat) : List Nat := (sparseIndices 16 c).filter (fun i => i < 46656)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sparseCodes_spec (c : Nat) :
    sparseCodes c = (List.range 46656).filter c.testBit := by
  rw [sparseCodes, sparseIndices_spec]
  have swap (xs : List Nat) (p q : Nat → Bool) :
      (xs.filter p).filter q = (xs.filter q).filter p := by
    rw [List.filter_filter, List.filter_filter]
    congr 1
    funext i
    exact Bool.and_comm _ _
  rw [swap]
  have e : 2^16 = 46656+18880 := by decide
  rw [e,rangeFilterBound]
end SixProfile.Replay.BitParallel

namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def sparseLetters (codes : Nat) (w : Array Nat) : List Letter :=
  (sparseCodes codes).map fun m => ⟨m, letterFlags w m⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem sparseLetters_eq (c : Nat) (w : Array Nat) : sparseLetters c w = toLetters c w := by
  rw [sparseLetters, sparseCodes_spec]
  unfold toLetters letterFlags
  generalize List.range 46656 = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : c.testBit a = true <;>
      simp [h, ih]

end SixProfile.Replay.BitParallel

namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def pathStep (key layer dist : Nat) : Nat :=
  firstFifteen.foldl (fun a p => if layer.testBit p then a ||| (dist <<< (4*p)) else a) key

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def certStep (lookup : Nat → Nat) (key codes : Nat) (witnesses : Array Nat) : Bool :=
  SixProfile.Replay.Strategy.verifies (sparseLetters codes witnesses) (lookup key)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def visitCertified (tab : Array (Array Nat)) (lookup : Nat → Nat)
    (minimum : Nat) : Nat → Nat → Nat → Nat → Array Nat → List Nat → Nat → Bool
  | 0, seen, _, allowed, witnesses, _, key => seen != 32767 || certStep lookup key allowed witnesses
  | fuel+1, seen, frontier, allowed, witnesses, group, key =>
    if seen == 32767 then certStep lookup key allowed witnesses else
    let hit := selectColumns tab frontier
    let remaining := 32767 ^^^ seen
    (submasks remaining).all fun layer =>
      if layer == 0 || pairCount (remaining ^^^ layer) + (15 - fuel) < minimum ||
          !acceptable group layer then true
      else
        let denied := hitsOutside hit (remaining &&& (32767 ^^^ layer))
        let codes := allowed ^^^ (allowed &&& denied)
        let witnesses' := nextWitness witnesses hit seen
        let assigned := seen ||| layer
        !support codes assigned witnesses' ||
          visitCertified tab lookup minimum fuel assigned layer codes witnesses'
            (stabilizer group layer) (pathStep key layer (15 - fuel))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem certified_implies_check (tab : Array (Array Nat)) (lookup : Nat → Nat) (minimum fuel : Nat)
    (seen frontier allowed : Nat) (w : Array Nat) (group : List Nat) (key : Nat)
    (h : visitCertified tab lookup minimum fuel seen frontier allowed w group key = true) :
    visitBits tab finish minimum fuel seen frontier allowed w group = true := by
  have pass (key c : Nat) (w : Array Nat) (ok : certStep lookup key c w = true) : finish c w = true := by
    rw [certStep, sparseLetters_eq] at ok
    exact SixProfile.Replay.Strategy.verifies_wins ok
  induction fuel generalizing seen frontier allowed w group key with
  | zero =>
    by_cases full : seen = 32767
    · simpa [visitBits, full] using pass key allowed w (by simpa [visitCertified, full] using h)
    · simp [visitBits,full]
  | succ fuel ih =>
    by_cases full : seen = 32767
    · simpa [visitBits,full] using pass key allowed w (by simpa [visitCertified,full] using h)
    simp only [visitCertified, if_neg (show ¬(seen == 32767) = true by simpa using full)] at h
    simp only [visitBits, if_neg (show ¬(seen == 32767) = true by simpa using full)]
    apply List.all_eq_true.mpr
    intro l hl
    have next := List.all_eq_true.mp h l hl
    by_cases guard : (l == 0 || pairCount ((32767 ^^^ seen) ^^^ l) + (15 - fuel) < minimum ||
        !acceptable group l) = true
    · simp only [guard, if_true]
    simp only [if_neg guard] at next ⊢
    set hit := selectColumns tab frontier
    set newCodes := allowed ^^^ (allowed &&& hitsOutside hit ((32767 ^^^ seen) &&& (32767 ^^^ l)))
    set newW := nextWitness w hit seen
    change (!support newCodes (seen ||| l) newW ||
      visitBits tab finish minimum fuel (seen ||| l) l newCodes newW (stabilizer group l)) = true
    change (!support newCodes (seen ||| l) newW ||
      visitCertified tab lookup minimum fuel (seen ||| l) l newCodes newW (stabilizer group l)
        (pathStep key l (15-fuel))) = true at next
    cases v : support newCodes (seen ||| l) newW with
    | false => simp
    | true =>
      simp only [v, Bool.not_true, Bool.false_or] at next ⊢
      exact ih _ _ _ _ _ _ next

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def checkedBy (table : Array (Array Nat)) (lookup : Nat → Nat) : Bool :=
  visitCertified table lookup 8 15 0 32768 (2^46656-1) (Array.replicate 15 0) renamings 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_of_certified (tab : Array (Array Nat)) (lookup : Nat → Nat) (ht : tab = columns)
    (cert : checkedBy tab lookup = true) : sixChecked = true := by
  subst tab
  apply original_of_checked
  exact certified_implies_check columns lookup 8 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings 0 cert
end SixProfile.Replay.BitParallel

namespace SixProfile.Replay.BitParallel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def checkedByAt (cut : Nat) (table : Array (Array Nat)) (lookup : Nat → Nat) : Bool :=
  visitCertified table lookup cut 15 0 32768 (2^46656-1) (Array.replicate 15 0) renamings 0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem original_of_certified_at (cut : Nat) (tab : Array (Array Nat)) (lookup : Nat → Nat)
    (ht : tab = columns) (cert : checkedByAt cut tab lookup = true) :
    visit cut 15 0 32768 initialLetters renamings = true := by
  subst tab
  have check := certified_implies_check columns lookup cut 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings 0 cert
  have use := check_of_visitBits finish (fun _ _ => id) cut 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings check
  rwa [initial_bits] at use
end SixProfile.Replay.BitParallel
end

section
namespace SixProfile.FastColumn
def tile (w x : Nat) : Nat :=
  (List.range 6).foldr (fun i acc => ((x % (2^w)) <<< (i*w)) ||| acc) 0
theorem tile_bit (w x m : Nat) (hw : 0 < w) : (tile w x).testBit m = true ↔
    m < 6*w ∧ x.testBit (m%w) = true := by
  have fold (xs : List Nat) :
      (xs.foldr (fun i acc => ((x % (2^w)) <<< (i*w)) ||| acc) 0).testBit m = true ↔
      ∃ i ∈ xs, i*w ≤ m ∧ m-i*w < w ∧ x.testBit (m-i*w) = true := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, ih]
  rw [tile,fold]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,lo,up,on⟩
    have ceil : m < (i+1)*w := by rw [Nat.succ_mul]; omega
    have div := Nat.div_eq_of_lt_le lo ceil
    have mod : m % w = m-i*w := by rw [Nat.mod_eq_sub_mul_div, div, Nat.mul_comm w i]
    exact ⟨Nat.lt_of_lt_of_le ceil (Nat.mul_le_mul_right w hi), mod ▸ on⟩
  · rintro ⟨bound,on⟩
    have div : m / w < 6 := (Nat.div_lt_iff_lt_mul hw).mpr bound
    have eq := Nat.mod_add_div m w
    have less := Nat.mod_lt m hw
    rw [Nat.mul_comm] at eq
    refine ⟨m/w, div, by omega, by omega, ?_⟩
    rwa [show m-m/w*w=m%w by omega]
def lowWindow (w v : Nat) : Nat := (2^w-1) <<< (v*w)
theorem window_bit (w v m : Nat) (hw : 0<w) : (lowWindow w v).testBit m = true ↔ m / w = v := by
  rw [lowWindow, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, Nat.div_eq_iff hw]
  omega

def digitPlane : Nat → Nat → Nat
  | 0, y => tile 7776 (tile 1296 (tile 216 (tile 36 (tile 6 (lowWindow 1 y)))))
  | 1, y => tile 7776 (tile 1296 (tile 216 (tile 36 (lowWindow 6 y))))
  | 2, y => tile 7776 (tile 1296 (tile 216 (lowWindow 36 y)))
  | 3, y => tile 7776 (tile 1296 (lowWindow 216 y))
  | 4, y => tile 7776 (lowWindow 1296 y)
  | 5, y => lowWindow 7776 y
  | _, _ => 0
theorem plane_bit (q v : Fin 6) (m : Nat) :
  (digitPlane q v).testBit m = true ↔ m < 46656 ∧ (m/(6^q.val))%6=v.val := by
  have hv := v.isLt
  have qs : ∀ u : Fin 6, u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 := by decide
  rcases qs q with rfl|rfl|rfl|rfl|rfl|rfl
  · change (tile 7776 (tile 1296 (tile 216 (tile 36 (tile 6 (lowWindow 1 v)))))).testBit m = true ↔ m < 46656 ∧ (m/1)%6=v.val
    simp only [tile_bit 7776 _ _ (by decide), tile_bit 1296 _ _ (by decide), tile_bit 216 _ _ (by decide), tile_bit 36 _ _ (by decide), tile_bit 6 _ _ (by decide), window_bit 1 _ _ (by decide)]
    simp only [Nat.mod_mod_of_dvd m (show 1296 ∣ 7776 by decide), Nat.mod_mod_of_dvd m (show 216 ∣ 1296 by decide), Nat.mod_mod_of_dvd m (show 36 ∣ 216 by decide), Nat.mod_mod_of_dvd m (show 6 ∣ 36 by decide)]
    have ma : (m % 6) / 1 = (m / 1) % 6 := Nat.mod_mul_right_div_self m 1 6
    have h7776 := Nat.mod_lt m (by decide : 0 < 7776)
    have h1296 := Nat.mod_lt m (by decide : 0 < 1296)
    have h216 := Nat.mod_lt m (by decide : 0 < 216)
    have h36 := Nat.mod_lt m (by decide : 0 < 36)
    have h6 := Nat.mod_lt m (by decide : 0 < 6)
    omega
  · change (tile 7776 (tile 1296 (tile 216 (tile 36 (lowWindow 6 v))))).testBit m = true ↔ m < 46656 ∧ (m/6)%6=v.val
    simp only [tile_bit 7776 _ _ (by decide), tile_bit 1296 _ _ (by decide), tile_bit 216 _ _ (by decide), tile_bit 36 _ _ (by decide), window_bit 6 _ _ (by decide)]
    simp only [Nat.mod_mod_of_dvd m (show 1296 ∣ 7776 by decide), Nat.mod_mod_of_dvd m (show 216 ∣ 1296 by decide), Nat.mod_mod_of_dvd m (show 36 ∣ 216 by decide)]
    have ma : (m % 36) / 6 = (m / 6) % 6 := Nat.mod_mul_right_div_self m 6 6
    have h7776 := Nat.mod_lt m (by decide : 0 < 7776)
    have h1296 := Nat.mod_lt m (by decide : 0 < 1296)
    have h216 := Nat.mod_lt m (by decide : 0 < 216)
    have h36 := Nat.mod_lt m (by decide : 0 < 36)
    omega
  · change (tile 7776 (tile 1296 (tile 216 (lowWindow 36 v)))).testBit m = true ↔ m < 46656 ∧ (m/36)%6=v.val
    simp only [tile_bit 7776 _ _ (by decide), tile_bit 1296 _ _ (by decide), tile_bit 216 _ _ (by decide), window_bit 36 _ _ (by decide)]
    simp only [Nat.mod_mod_of_dvd m (show 1296 ∣ 7776 by decide), Nat.mod_mod_of_dvd m (show 216 ∣ 1296 by decide)]
    have ma : (m % 216) / 36 = (m / 36) % 6 := Nat.mod_mul_right_div_self m 36 6
    have h7776 := Nat.mod_lt m (by decide : 0 < 7776)
    have h1296 := Nat.mod_lt m (by decide : 0 < 1296)
    have h216 := Nat.mod_lt m (by decide : 0 < 216)
    omega
  · change (tile 7776 (tile 1296 (lowWindow 216 v))).testBit m = true ↔ m < 46656 ∧ (m/216)%6=v.val
    simp only [tile_bit 7776 _ _ (by decide), tile_bit 1296 _ _ (by decide), window_bit 216 _ _ (by decide)]
    simp only [Nat.mod_mod_of_dvd m (show 1296 ∣ 7776 by decide)]
    have ma : (m % 1296) / 216 = (m / 216) % 6 := Nat.mod_mul_right_div_self m 216 6
    have h7776 := Nat.mod_lt m (by decide : 0 < 7776)
    have h1296 := Nat.mod_lt m (by decide : 0 < 1296)
    omega
  · change (tile 7776 (lowWindow 1296 v)).testBit m = true ↔ m < 46656 ∧ (m/1296)%6=v.val
    simp only [tile_bit 7776 _ _ (by decide), window_bit 1296 _ _ (by decide)]
    have ma : (m % 7776) / 1296 = (m / 1296) % 6 := Nat.mod_mul_right_div_self m 1296 6
    have h7776 := Nat.mod_lt m (by decide : 0 < 7776)
    omega
  · change (lowWindow 7776 v).testBit m = true ↔ m < 46656 ∧ (m/7776)%6=v.val
    rw [window_bit _ _ _ (by decide)]
    omega
end SixProfile.FastColumn
namespace SixProfile.Replay.BitParallel
open SixProfile.FastColumn

def planeUnion (f : Nat → Nat) : Nat := (List.range 6).foldr (fun n acc => f n ||| acc) 0
private theorem planeUnion_spec (f : Nat → Nat) (m : Nat) :
    (planeUnion f).testBit m = true ↔ ∃ x < 6, (f x).testBit m = true := by
  have fold (xs : List Nat) :
      (xs.foldr (fun n acc => f n ||| acc) 0).testBit m = true ↔
        ∃ x ∈ xs, (f x).testBit m = true := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Nat.testBit_or, ih]
  simpa [planeUnion] using fold (List.range 6)

def analyticCol (p j : Nat) : Nat :=
  planeUnion (fun x => planeUnion (fun y =>
    if pairIndex x y == j then
      digitPlane (endpoints[p]!).1 x &&& digitPlane (endpoints[p]!).2 y else 0))
private theorem planeBitNat (q v m : Nat) (hq : q < 6) (hv : v < 6) :
    (digitPlane q v).testBit m = true ↔ m < 46656 ∧ coordinate m q = v :=
  plane_bit ⟨q,hq⟩ ⟨v,hv⟩ m

theorem analyticCol_spec (p j m : Nat) (hp : p < 15) :
    (analyticCol p j).testBit m = true ↔ m < 46656 ∧ pairImage m p = j := by
  have ep : (endpoints[p]!).1 < 6 ∧ (endpoints[p]!).2 < 6 :=
    (by decide : ∀ k : Fin 15, (endpoints[k.val]!).1 < 6 ∧ (endpoints[k.val]!).2 < 6) ⟨p,hp⟩
  simp only [analyticCol,planeUnion_spec]
  constructor
  · rintro ⟨x,hx,y,hy,on⟩
    by_cases eq : pairIndex x y = j
    · simp only [eq, beq_self_eq_true, if_true, Nat.testBit_and, Bool.and_eq_true] at on
      have h₁ := (planeBitNat _ x m ep.1 hx).1 on.1
      have h₂ := (planeBitNat _ y m ep.2 hy).1 on.2
      exact ⟨h₁.1, by simp only [pairImage,h₁.2,h₂.2,eq]⟩
    · simp [eq] at on
  · rintro ⟨hm,he⟩
    let lo := coordinate m (endpoints[p]!).1
    let hi := coordinate m (endpoints[p]!).2
    have hlo : lo < 6 := Nat.mod_lt _ (by decide)
    have hhi : hi < 6 := Nat.mod_lt _ (by decide)
    refine ⟨lo,hlo,hi,hhi,?_⟩
    change pairIndex lo hi = j at he
    simp only [he, beq_self_eq_true, if_true, Nat.testBit_and, Bool.and_eq_true]
    exact ⟨(planeBitNat _ _ m ep.1 hlo).2 ⟨hm,rfl⟩,(planeBitNat _ _ m ep.2 hhi).2 ⟨hm,rfl⟩⟩

def analyticColumns : Array (Array Nat) :=
  (firstFifteen.map fun p => ((List.range 16).map (analyticCol p)).toArray).toArray

theorem analyticColumns_eq : analyticColumns = columns := by
  unfold analyticColumns columns
  apply congrArg List.toArray
  apply List.map_congr_left
  intro p hp
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j _
  apply Nat.eq_of_testBit_eq
  intro m
  apply Bool.eq_iff_iff.mpr
  rw [analyticCol_spec _ _ _ (List.mem_range.mp hp), bits_spec]
  simp

end SixProfile.Replay.BitParallel
end

section
namespace Cerny6.MaskCap

def range15 := List.range 15
def pop (s : Nat) := range15.countP s.testBit
def old (s : Nat) : List Nat := range15.foldl (fun z p =>
  if s.testBit p then z ++ z.map (fun x => x ||| (1 <<< p)) else z) [0]

def upTo : List Nat → Nat → List Nat
  | [], _ => [0]
  | _::ps, 0 => upTo ps 0
  | p::ps, n+1 => upTo ps (n+1) ++ (upTo ps n).map (fun v => v ||| (1 <<< p))

def choices (remaining cap : Nat) := upTo (range15.filter remaining.testBit) cap

private def selected : List Nat → Nat → Nat
  | [], _ => 0
  | p::ps, s => if s.testBit p then selected ps s ||| (1 <<< p) else selected ps s

private theorem selected_bit (xs : List Nat) (s j : Nat) :
    (selected xs s).testBit j = true ↔ j ∈ xs ∧ s.testBit j = true := by
  induction xs with
  | nil => simp [selected]
  | cons i xs ih =>
    cases b : s.testBit i with
    | false => by_cases h : j = i <;> simp_all [selected]
    | true =>
      by_cases h : j = i
      · subst j; simp [selected,b,Nat.testBit_or, Nat.shiftLeft_eq]
      · have hn : i ≠ j := Ne.symm h
        simp [selected,b,ih,Nat.testBit_or,Nat.shiftLeft_eq,h,hn]

private theorem selected_mem (xs : List Nat) (s n : Nat) (hn : xs.countP s.testBit ≤ n) :
    selected xs s ∈ upTo xs n := by
  induction xs generalizing n with
  | nil => simp [selected,upTo]
  | cons p xs ih =>
    cases n with
    | zero =>
      cases b : s.testBit p with
      | true => simp [b] at hn
      | false => simpa [selected,upTo,b] using ih 0 (by simpa [List.countP_cons,b] using hn)
    | succ n =>
      cases b : s.testBit p with
      | false => apply List.mem_append.mpr; exact Or.inl (by simpa [selected,b] using ih (n+1) (by simpa [List.countP_cons,b] using hn))
      | true => apply List.mem_append.mpr; right
                apply List.mem_map.mpr
                exact ⟨_,ih n (by simpa [List.countP_cons,b] using hn),by simp [selected,b]⟩

private theorem old_properties {s l : Nat} (h : l ∈ old s) :
    l < 32768 ∧ ∀ j, l.testBit j = true → s.testBit j = true := by
  let ok (v : Nat) := v < 32768 ∧ ∀ j, v.testBit j = true → s.testBit j = true
  have aux (xs : List Nat) (bound : ∀ i ∈ xs, i < 15) (acc : List Nat) (hin : ∀ v ∈ acc, ok v) :
      ∀ v ∈ xs.foldl (fun z p => if s.testBit p then z ++ z.map (fun x => x ||| (1 <<< p)) else z) acc, ok v := by
    induction xs generalizing acc with
    | nil => exact hin
    | cons p ps ih =>
      apply ih (fun i hi => bound i (List.mem_cons_of_mem p hi)) _
      intro v hv
      cases bit : s.testBit p with
      | false => exact hin v (by simpa [bit] using hv)
      | true =>
        simp only [bit, if_true,List.mem_append] at hv
        rcases hv with v0|v1
        · exact hin v v0
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp v1
          obtain ⟨hxlt,hxb⟩ := hin x hx
          have hp := bound p List.mem_cons_self
          have sh : 1 <<< p < 2^15 := by
            simpa [Nat.shiftLeft_eq] using (Nat.pow_lt_pow_right (by decide : 1 < 2) hp)
          refine ⟨Nat.or_lt_two_pow (n:=15) hxlt sh, fun j hj => ?_⟩
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with he|he
          · exact hxb j he
          · have eq : p = j := by simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using he
            simpa [← eq] using bit
  exact aux range15 (by simp [range15]) [0] (by simp [ok]) l h

private theorem partition (xs : List Nat) (r l : Nat) (inc : ∀ j, l.testBit j = true → r.testBit j = true) :
    xs.countP ((r ^^^ l).testBit) + xs.countP l.testBit = xs.countP r.testBit := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hl : l.testBit a <;> cases hr : r.testBit a <;>
      simp_all [Nat.testBit_xor] <;> omega

private theorem count_filter_le (xs : List Nat) (p q : Nat → Bool) :
    (xs.filter p).countP q ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases hp : p a <;> cases hq : q a <;> simp [hp,hq] <;> omega

theorem covers {r l minimum used : Nat} (hin : l ∈ old r)
    (guard : minimum ≤ pop (r ^^^ l) + used) :
    l ∈ choices r (pop r + used - minimum) := by
  obtain ⟨small,sub⟩ := old_properties hin
  have eq : selected (range15.filter r.testBit) l = l := by
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [selected_bit]
    constructor
    · exact And.right
    · intro on
      have lt : j < 15 := by
        apply Nat.lt_of_not_ge
        intro lg
        have off : l.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 1 ≤ 2) lg))
        simp [off] at on
      exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr lt, sub j on⟩,on⟩
  have part := partition range15 r l sub
  unfold pop at guard ⊢
  have cnt := count_filter_le range15 r.testBit l.testBit
  exact eq ▸ selected_mem _ l _ (by omega)
end Cerny6.MaskCap
end

namespace SixProfile.Replay.BitParallel

/-- Same terminal game, enumerating only occupied bits of the transformation mask. -/
def compactFinish (codes : Nat) (w : Array Nat) : Bool :=
  (game (sparseLetters codes w) 25).testBit 63

theorem compactFinish_sound (c : Nat) (w : Array Nat)
    (h : compactFinish c w = true) : (game (toLetters c w) 25).testBit 63 = true := by
  simpa only [compactFinish, sparseLetters_eq] using h

/-- This keeps all relevant children of the exact original checker.
Rather than storing finitely many proof traces or a typed literal table it
computes the mask transitions, group tests, and terminal game directly. -/
def compactVisit (tab : Array (Array Nat)) (minimum : Nat) :
    Nat → Nat → Nat → Nat → Array Nat → List Nat → Bool
  | 0, seen, _, allowed, w, _ => seen != 32767 || compactFinish allowed w
  | fuel+1, seen, frontier, allowed, w, group =>
    if seen == 32767 then compactFinish allowed w else
    let hit := selectColumns tab frontier
    let remaining := 32767 ^^^ seen
    (Cerny6.MaskCap.choices remaining (pairCount remaining + (15-fuel) - minimum)).all fun l =>
      if l == 0 || pairCount (remaining ^^^ l) + (15-fuel) < minimum ||
          !acceptable group l then true
      else
        let denied := hitsOutside hit (remaining &&& (32767 ^^^ l))
        let next := allowed ^^^ (allowed &&& denied)
        let nw := nextWitness w hit seen
        let assigned := seen ||| l
        !support next assigned nw ||
          compactVisit tab minimum fuel assigned l next nw (stabilizer group l)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem compactVisit_sound (tab : Array (Array Nat)) (minimum fuel seen frontier allowed : Nat)
    (w : Array Nat) (group : List Nat)
    (h : compactVisit tab minimum fuel seen frontier allowed w group = true) :
    visitBits tab compactFinish minimum fuel seen frontier allowed w group = true := by
  induction fuel generalizing seen frontier allowed w group with
  | zero => exact h
  | succ fuel ih =>
    by_cases full : seen = 32767
    · simpa only [compactVisit,visitBits,full,beq_self_eq_true,if_true] using h
    have noFull : ¬(seen == 32767) = true := by simpa using full
    simp only [compactVisit, if_neg noFull] at h
    simp only [visitBits, if_neg noFull]
    apply List.all_eq_true.mpr
    intro l hl
    let guard := l == 0 || pairCount ((32767 ^^^ seen) ^^^ l) + (15-fuel) < minimum ||
        !acceptable group l
    change (if guard then _ else _) = true
    by_cases skip : guard = true
    · simp only [skip,if_true]
    simp only [if_neg skip]
    have bounds : minimum ≤ pairCount ((32767 ^^^ seen) ^^^ l) + (15-fuel) := by
      apply Nat.le_of_not_gt
      intro ig
      exact skip (by simp [guard,ig])
    have mem := Cerny6.MaskCap.covers (r:=32767 ^^^ seen) (l:=l)
      (minimum:=minimum) (used:=15-fuel) hl bounds
    have next := List.all_eq_true.mp h l mem
    change (if guard then _ else _) = true at next
    simp only [if_neg skip, Bool.or_eq_true] at next ⊢
    rcases next with ng | descend
    · exact Or.inl ng
    · exact Or.inr (ih _ _ _ _ _ descend)

def compactCheck : Bool :=
  compactVisit analyticColumns 8 15 0 32768 (2^46656-1) (Array.replicate 15 0) renamings

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem compactCheck_sound (h : compactCheck = true) : sixChecked = true := by
  have f := compactVisit_sound analyticColumns 8 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings h
  rw [analyticColumns_eq] at f
  have g := check_of_visitBits compactFinish compactFinish_sound 8 15 0 32768 (2^46656-1)
    (Array.replicate 15 0) renamings f
  rwa [initial_bits] at g

end SixProfile.Replay.BitParallel


namespace SixProfile.Replay

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixChecked_kernel : SixProfile.Replay.sixChecked = true :=
  BitParallel.compactCheck_sound (by decide +kernel)

end SixProfile.Replay

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H1_R1.H2 :=
  Cerny6Residual.h2_of_sixChecked SixProfile.Replay.sixChecked_kernel

