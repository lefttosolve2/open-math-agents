import OMAStatements.S_arxiv_1904_11237
import Mathlib

namespace OMA.S_arxiv_1904_11237

open FreeGroup

private def pairWeight : (Bool × Bool) → (Bool × Bool) → ℤ
  | (false, true), (true, true) => 1
  | (false, false), (true, false) => 1
  | (true, true), (false, true) => -1
  | (true, false), (false, false) => -1
  | _, _ => 0

private def wordCount : List (Bool × Bool) → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => pairWeight a b + wordCount (b :: rest)

private def invWord (L : List (Bool × Bool)) : List (Bool × Bool) :=
  L.reverse.map fun p => (p.1, !p.2)

private lemma pairWeight_abs_le (a b : Bool × Bool) : |pairWeight a b| ≤ 1 := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

private lemma pairWeight_swap (a b : Bool × Bool) : pairWeight b a = -pairWeight a b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

private lemma pairWeight_inv (a b : Bool × Bool) :
    pairWeight (b.1, !b.2) (a.1, !a.2) = -pairWeight a b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

private lemma wordCount_append (L₁ L₂ : List (Bool × Bool)) :
    |wordCount (L₁ ++ L₂) - wordCount L₁ - wordCount L₂| ≤ 1 := by
  induction L₁ with
  | nil => simp [wordCount]
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => simp [wordCount]
      | cons b L₂' =>
        simp only [List.singleton_append, wordCount, sub_zero, add_sub_cancel_right]
        exact pairWeight_abs_le a b
    | cons b rest' =>
      simp only [List.cons_append, wordCount] at ih ⊢
      have heq : pairWeight a b + wordCount (b :: (rest' ++ L₂)) -
          (pairWeight a b + wordCount (b :: rest')) - wordCount L₂ =
          wordCount ((b :: rest') ++ L₂) - wordCount (b :: rest') - wordCount L₂ := by
        simp only [List.cons_append]; ring
      rw [heq]
      exact ih

private lemma wordCount_append_singleton (L : List (Bool × Bool)) (a : Bool × Bool) :
    wordCount (L ++ [a]) = wordCount L +
      match L.getLast? with | none => 0 | some b => pairWeight b a := by
  induction L with
  | nil => simp [wordCount]
  | cons x rest ih =>
    cases rest with
    | nil => simp [wordCount]
    | cons y rest' =>
      simp only [List.cons_append, wordCount, List.getLast?_cons_cons] at ih ⊢
      rw [ih]
      ring

private lemma wordCount_reverse (L : List (Bool × Bool)) :
    wordCount L.reverse = -wordCount L := by
  induction L with
  | nil => simp [wordCount]
  | cons a rest ih =>
    rw [List.reverse_cons, wordCount_append_singleton, ih]
    cases rest with
    | nil => simp [wordCount]
    | cons b rest' =>
      simp only [wordCount, List.reverse_cons,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rw [pairWeight_swap]
      ring

private lemma wordCount_invWord (L : List (Bool × Bool)) :
    wordCount (invWord L) = -wordCount L := by
  unfold invWord
  induction L with
  | nil => simp [wordCount]
  | cons a rest ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, wordCount_append_singleton, ih]
    cases rest with
    | nil => simp [wordCount]
    | cons b rest' =>
      simp only [wordCount, List.reverse_cons, List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
      rw [pairWeight_inv]
      ring

private def IsAdjReduced : List (Bool × Bool) → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => ¬ (a.1 = b.1 ∧ a.2 = !b.2) ∧ IsAdjReduced (b :: rest)

private lemma isAdjReduced_tail {a : Bool × Bool} {L : List (Bool × Bool)}
    (h : IsAdjReduced (a :: L)) : IsAdjReduced L := by
  cases L with
  | nil => trivial
  | cons b rest => exact h.2

private lemma isAdjReduced_init {L : List (Bool × Bool)} {a : Bool × Bool}
    (h : IsAdjReduced (L ++ [a])) : IsAdjReduced L := by
  induction L with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => trivial
    | cons y rest' =>
      exact ⟨h.1, ih h.2⟩

private lemma reduce_cons_step (a : Bool × Bool) (L : List (Bool × Bool)) :
    FreeGroup.reduce (a :: L) =
      match FreeGroup.reduce L with
      | [] => [a]
      | b :: tail => if a.1 = b.1 ∧ a.2 = !b.2 then tail else a :: b :: tail := by
  rw [FreeGroup.reduce.cons]
  cases FreeGroup.reduce L <;> rfl

private lemma isAdjReduced_reduce (L : List (Bool × Bool)) :
    IsAdjReduced (FreeGroup.reduce L) := by
  induction L with
  | nil => trivial
  | cons a rest ih =>
    rw [reduce_cons_step]
    cases h : FreeGroup.reduce rest with
    | nil => trivial
    | cons b tail =>
      rw [h] at ih
      dsimp only
      split_ifs with hc
      · exact isAdjReduced_tail ih
      · exact ⟨hc, ih⟩

private lemma reduce_eq_of_isAdjReduced {L : List (Bool × Bool)} (h : IsAdjReduced L) :
    FreeGroup.reduce L = L := by
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      obtain ⟨hneq, hrest⟩ := h
      rw [reduce_cons_step, ih hrest]
      dsimp only
      rw [if_neg hneq]

private lemma isAdjReduced_append_of_ne {L₁ L₂ : List (Bool × Bool)}
    (h₁ : IsAdjReduced L₁) (h₂ : IsAdjReduced L₂)
    (hb : ∀ a b, L₁.getLast? = some a → L₂.head? = some b → ¬ (a.1 = b.1 ∧ a.2 = !b.2)) :
    IsAdjReduced (L₁ ++ L₂) := by
  induction L₁ with
  | nil => exact h₂
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases L₂ with
      | nil => trivial
      | cons y L₂' =>
        exact ⟨hb x y rfl rfl, h₂⟩
    | cons y rest' =>
      obtain ⟨hxy, hrest⟩ := h₁
      refine ⟨hxy, ih hrest fun a b ha hb' => hb a b ?_ hb'⟩
      simpa [List.getLast?_cons_cons] using ha

private def mergeRev : List (Bool × Bool) → List (Bool × Bool) → List (Bool × Bool)
  | (x, b) :: r, (y, c) :: w =>
      if x = y ∧ b = !c then mergeRev r w else ((x, b) :: r).reverse ++ ((y, c) :: w)
  | r, w => r.reverse ++ w

private lemma mk_cancel_pair (x c : Bool) :
    FreeGroup.mk [(x, !c), (x, c)] = 1 := by
  have h : FreeGroup.mk [(x, !c), (x, c)] = FreeGroup.mk [(x, !c)] * FreeGroup.mk [(x, c)] := rfl
  rw [h]
  cases c
  · exact mul_inv_cancel (FreeGroup.of x)
  · exact inv_mul_cancel (FreeGroup.of x)

private lemma mergeRev_mk (r w : List (Bool × Bool)) :
    FreeGroup.mk (mergeRev r w) = FreeGroup.mk (r.reverse ++ w) := by
  induction r generalizing w with
  | nil => simp [mergeRev]
  | cons a r ih =>
    rcases a with ⟨x, b⟩
    cases w with
    | nil => simp [mergeRev]
    | cons d w' =>
      rcases d with ⟨y, c⟩
      simp only [mergeRev]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        rw [ih w', List.reverse_cons, List.append_assoc]
        have h1 : FreeGroup.mk (r.reverse ++ w') = FreeGroup.mk r.reverse * FreeGroup.mk w' := rfl
        have h2 : FreeGroup.mk (r.reverse ++ ([(x, !c)] ++ (x, c) :: w')) =
            FreeGroup.mk r.reverse * FreeGroup.mk [(x, !c), (x, c)] * FreeGroup.mk w' := by
          have : r.reverse ++ ([(x, !c)] ++ (x, c) :: w') =
              (r.reverse ++ [(x, !c), (x, c)]) ++ w' := by simp
          rw [this]
          rfl
        rw [h1, h2, mk_cancel_pair, mul_one]
      · rfl

private lemma mergeRev_isAdjReduced (r w : List (Bool × Bool))
    (hr : IsAdjReduced r.reverse) (hw : IsAdjReduced w) :
    IsAdjReduced (mergeRev r w) := by
  induction r generalizing w with
  | nil => simpa [mergeRev] using hw
  | cons a r ih =>
    rcases a with ⟨x, b⟩
    cases w with
    | nil => simpa [mergeRev] using hr
    | cons d w' =>
      rcases d with ⟨y, c⟩
      simp only [mergeRev]
      split_ifs with h
      · exact ih w' (isAdjReduced_init (by simpa [List.reverse_cons] using hr))
          (isAdjReduced_tail hw)
      · refine isAdjReduced_append_of_ne hr hw fun p q hp hq => ?_
        rw [List.reverse_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast?_singleton] at hp
        simp only [Option.some.injEq, List.head?_cons] at hp hq
        subst hp; subst hq
        exact h

private lemma mergeRev_decomp (r w : List (Bool × Bool)) :
    ∃ u v w', r.reverse = u ++ v ∧ w = invWord v ++ w' ∧ mergeRev r w = u ++ w' := by
  induction r generalizing w with
  | nil => exact ⟨[], [], w, rfl, rfl, by simp [mergeRev]⟩
  | cons a r ih =>
    rcases a with ⟨x, b⟩
    cases w with
    | nil => exact ⟨((x, b) :: r).reverse, [], [], by simp, rfl, by simp [mergeRev]⟩
    | cons d w' =>
      rcases d with ⟨y, c⟩
      simp only [mergeRev]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        obtain ⟨u, v, w'', hr', hw', hm'⟩ := ih w'
        refine ⟨u, v ++ [(x, !c)], w'', ?_, ?_, hm'⟩
        · rw [List.reverse_cons, hr', List.append_assoc]
        · unfold invWord at hw' ⊢
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
            List.map_cons, Bool.not_not, List.cons_append, ← hw']
      · exact ⟨((x, b) :: r).reverse, [], (y, c) :: w', by simp, rfl, rfl⟩

private lemma quasimorphism_defect (g h : FreeGroup Bool) :
    |wordCount (g * h).toWord - wordCount g.toWord - wordCount h.toWord| ≤ 3 := by
  have hg_red : IsAdjReduced g.toWord := by
    rw [← FreeGroup.reduce_toWord g]; exact isAdjReduced_reduce _
  have hh_red : IsAdjReduced h.toWord := by
    rw [← FreeGroup.reduce_toWord h]; exact isAdjReduced_reduce _
  have hmr_red : IsAdjReduced (mergeRev g.toWord.reverse h.toWord) :=
    mergeRev_isAdjReduced g.toWord.reverse h.toWord (by simpa using hg_red) hh_red
  have hmk : FreeGroup.mk (mergeRev g.toWord.reverse h.toWord) = g * h := by
    rw [mergeRev_mk, List.reverse_reverse]
    calc
      FreeGroup.mk (g.toWord ++ h.toWord) = FreeGroup.mk g.toWord * FreeGroup.mk h.toWord := rfl
      _ = g * h := by rw [FreeGroup.mk_toWord, FreeGroup.mk_toWord]
  have htoW : (g * h).toWord = mergeRev g.toWord.reverse h.toWord := by
    rw [← hmk, FreeGroup.toWord_mk, reduce_eq_of_isAdjReduced hmr_red]
  rw [htoW]
  obtain ⟨u, v, w', hgu, hhw, hm⟩ := mergeRev_decomp g.toWord.reverse h.toWord
  rw [List.reverse_reverse] at hgu
  rw [hm, hgu, hhw]
  have h1 := wordCount_append u v
  have h2 := wordCount_append (invWord v) w'
  have h3 := wordCount_append u w'
  have hinv := wordCount_invWord v
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

private lemma wordCount_palindrome {g : FreeGroup Bool} (hg : IsPalindrome g) :
    wordCount g.toWord = 0 := by
  have h1 := wordCount_reverse g.toWord
  rw [hg] at h1
  omega

private lemma wordCount_prod_le (xs : List Lattice) (hxs : ∀ h ∈ xs, IsBasedGeodesic h) :
    |wordCount xs.prod.1.toWord| ≤ 3 * xs.length := by
  induction xs with
  | nil =>
    simp [wordCount]
  | cons a rest ih =>
    have ha : wordCount a.1.toWord = 0 := wordCount_palindrome (hxs a (List.mem_cons_self ..)).1
    have hrest := ih fun h hh => hxs h (List.mem_cons_of_mem a hh)
    have hdef := quasimorphism_defect a.1 rest.prod.1
    rw [ha, sub_zero] at hdef
    simp only [List.prod_cons, Prod.fst_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le] at hdef hrest ⊢
    constructor <;> linarith

private def commWord : ℕ → List (Bool × Bool)
  | 0 => []
  | n + 1 => (false, true) :: (true, true) :: (false, false) :: (true, false) :: commWord n

private lemma commWord_isAdjReduced (n : ℕ) : IsAdjReduced (commWord n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero =>
      simp only [commWord, IsAdjReduced]
      decide
    | succ m =>
      simp only [commWord, IsAdjReduced] at ih ⊢
      refine ⟨by decide, by decide, by decide, by decide, ih⟩

private lemma commWord_count (n : ℕ) : wordCount (commWord n) = 2 * n := by
  induction n with
  | zero => simp [commWord, wordCount]
  | succ n ih =>
    cases n with
    | zero => simp [commWord, wordCount, pairWeight]
    | succ m =>
      simp only [commWord, wordCount, pairWeight] at ih ⊢
      omega

end OMA.S_arxiv_1904_11237

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1904_11237.main) := by
  intro ⟨R, hR⟩
  let g : OMA.S_arxiv_1904_11237.Lattice :=
    (FreeGroup.mk (OMA.S_arxiv_1904_11237.commWord (2 * R + 1)), 1)
  obtain ⟨xs, hprod, hgeo, hlen⟩ := hR g
  have hle := OMA.S_arxiv_1904_11237.wordCount_prod_le xs hgeo
  rw [hprod] at hle
  have htoW : g.1.toWord = OMA.S_arxiv_1904_11237.commWord (2 * R + 1) := by
    simp only [g, FreeGroup.toWord_mk]
    exact OMA.S_arxiv_1904_11237.reduce_eq_of_isAdjReduced
      (OMA.S_arxiv_1904_11237.commWord_isAdjReduced _)
  rw [htoW, OMA.S_arxiv_1904_11237.commWord_count] at hle
  rw [abs_le] at hle
  omega
