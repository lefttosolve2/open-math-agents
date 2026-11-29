import OMAStatements.S_oeis_a054688
import Mathlib.Combinatorics.Young.SemistandardTableau
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# Proof of OEIS A054688 via the Robinson-Schensted-Knuth Correspondence

This file proves `OMA.S_oeis_a054688.main`: for every `n : ℕ`, the number of `n x n`
nonnegative integer matrices whose entries sum to `n` equals the sum over all partitions `p`
of `n` of the square of the number of semistandard Young tableaux of shape `toDiagram p`
with entries in `{0, ..., n - 1}`.

The proof constructs explicit bijections:
1. Nonnegative integer `n x n` matrices with total sum `n` <-> lexicographically sorted
   biwords of length `n` with entries `< n`.
2. Sorted biwords of length `n` <-> pairs `(P, Q)` of same-shape row-list semistandard
   Young tableaux of total size `n` with entries `< n`, via row-insertion (`bump`) and
   reverse row-insertion (`unbump`).
3. Row-list SSYTs of shape `p.parts.sort (· ≥ ·)` <-> Mathlib `SemistandardYoungTableau`
   of shape `toDiagram p` with entries `< n`.
-/

namespace OMA.A054688Proof

/-! ### Section 1: Lexicographic order and Biwords -/

def lexLe (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

theorem lexLe_refl (a : ℕ × ℕ) : lexLe a a :=
  Or.inr ⟨rfl, le_rfl⟩

theorem lexLe_trans {a b c : ℕ × ℕ} (h1 : lexLe a b) (h2 : lexLe b c) : lexLe a c := by
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (h2a ▸ h1)
  · exact Or.inl (h1a.symm ▸ h2)
  · exact Or.inr ⟨h1a.trans h2a, le_trans h1b h2b⟩

theorem lexLe_antisymm {a b : ℕ × ℕ} (h1 : lexLe a b) (h2 : lexLe b a) : a = b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · omega
  · omega
  · omega
  · exact Prod.ext h1a (le_antisymm h1b h2b)

theorem lexLe_total (a b : ℕ × ℕ) : lexLe a b ∨ lexLe b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a.2 b.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

theorem eq_of_pairwise_lexLe_of_count {l₁ l₂ : List (ℕ × ℕ)}
    (h1 : l₁.Pairwise lexLe) (h2 : l₂.Pairwise lexLe)
    (hc : ∀ x, l₁.count x = l₂.count x) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b t =>
      have := hc b
      simp at this
  | cons a s ih =>
    cases l₂ with
    | nil =>
      have := hc a
      simp at this
    | cons b t =>
      have ha_mem : a ∈ b :: t := by
        rw [← List.count_pos_iff, ← hc a]
        simp
      have hb_mem : b ∈ a :: s := by
        rw [← List.count_pos_iff, hc b]
        simp
      have hab : lexLe a b := by
        rcases List.mem_cons.mp hb_mem with rfl | hb
        · exact lexLe_refl _
        · exact (List.pairwise_cons.mp h1).1 b hb
      have hba : lexLe b a := by
        rcases List.mem_cons.mp ha_mem with rfl | ha
        · exact lexLe_refl _
        · exact (List.pairwise_cons.mp h2).1 a ha
      have heq : a = b := lexLe_antisymm hab hba
      subst heq
      congr 1
      apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro x
      have := hc x
      simp only [List.count_cons] at this
      omega

def Biword (n : ℕ) : Type :=
  {w : List (ℕ × ℕ) // w.length = n ∧ w.Pairwise lexLe ∧ ∀ p ∈ w, p.1 < n ∧ p.2 < n}

def matrixToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : List (ℕ × ℕ) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun j =>
      List.replicate (M i j) (i.val, j.val)

theorem length_matrixToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (matrixToList M).length = ∑ i : Fin n, ∑ j : Fin n, M i j := by
  unfold matrixToList
  simp only [List.length_flatMap, List.length_replicate, ← Fin.sum_univ_def]

theorem mem_matrixToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) {p : ℕ × ℕ}
    (hp : p ∈ matrixToList M) : p.1 < n ∧ p.2 < n := by
  unfold matrixToList at hp
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hp
  obtain ⟨i, j, _, rfl⟩ := hp
  exact ⟨i.isLt, j.isLt⟩

theorem pairwise_flatMap_aux {α β : Type*} {R : β → β → Prop} {l : List α} {f : α → List β}
    (h1 : ∀ a ∈ l, (f a).Pairwise R)
    (h2 : l.Pairwise fun a₁ a₂ => ∀ x ∈ f a₁, ∀ y ∈ f a₂, R x y) :
    (l.flatMap f).Pairwise R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [List.pairwise_append]
    refine ⟨h1 a (by simp), ih (fun b hb => h1 b (by simp [hb])) (List.pairwise_cons.mp h2).2, ?_⟩
    intro x hx y hy
    rw [List.mem_flatMap] at hy
    obtain ⟨b, hb, hyb⟩ := hy
    exact (List.pairwise_cons.mp h2).1 b hb x hx y hyb

theorem pairwise_finRange_lt (n : ℕ) :
    (List.finRange n).Pairwise (fun i j : Fin n => i.val < j.val) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp [List.getElem_finRange, hab]

theorem pairwise_matrixToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (matrixToList M).Pairwise lexLe := by
  unfold matrixToList
  apply pairwise_flatMap_aux
  · intro i _
    apply pairwise_flatMap_aux
    · intro j _
      rw [List.pairwise_replicate]
      exact Or.inr (lexLe_refl _)
    · apply (pairwise_finRange_lt n).imp
      intro j₁ j₂ hj x hx y hy
      rw [List.mem_replicate] at hx hy
      rw [hx.2, hy.2]
      exact Or.inr ⟨rfl, le_of_lt hj⟩
  · apply (pairwise_finRange_lt n).imp
    intro i₁ i₂ hi x hx y hy
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_replicate] at hx hy
    obtain ⟨j₁, _, rfl⟩ := hx
    obtain ⟨j₂, _, rfl⟩ := hy
    exact Or.inl hi

theorem count_matrixToList {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (i j : Fin n) :
    (matrixToList M).count (i.val, j.val) = M i j := by
  unfold matrixToList
  simp only [List.count_flatMap]
  rw [← Fin.sum_univ_def]
  rw [Finset.sum_eq_single i]
  · dsimp only [Function.comp_apply]
    simp only [List.count_flatMap]
    rw [← Fin.sum_univ_def]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      dsimp only [Function.comp_apply]
      have : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
      rw [List.count_replicate, if_neg]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    dsimp only [Function.comp_apply]
    simp only [List.count_flatMap]
    rw [← Fin.sum_univ_def]
    apply Finset.sum_eq_zero
    intro j' _
    dsimp only [Function.comp_apply]
    have : i'.val ≠ i.val := fun h => hi' (Fin.ext h)
    rw [List.count_replicate, if_neg]
    simp [this]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem sum_count_biword {n : ℕ} (w : List (ℕ × ℕ)) (hw : ∀ p ∈ w, p.1 < n ∧ p.2 < n) :
    ∑ i : Fin n, ∑ j : Fin n, w.count (i.val, j.val) = w.length := by
  induction w with
  | nil => simp
  | cons p t ih =>
    have hp := hw p (by simp)
    have ht : ∀ q ∈ t, q.1 < n ∧ q.2 < n := fun q hq => hw q (by simp [hq])
    simp only [List.count_cons, List.length_cons]
    simp_rw [Finset.sum_add_distrib]
    rw [ih ht]
    congr 1
    let ip : Fin n := ⟨p.1, hp.1⟩
    let jp : Fin n := ⟨p.2, hp.2⟩
    rw [Finset.sum_eq_single ip]
    · rw [Finset.sum_eq_single jp]
      · simp [ip, jp]
      · intro j _ hj
        have hne : p ≠ (ip.val, j.val) := fun h => hj (Fin.ext (congrArg Prod.snd h).symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ jp) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      have hne : p ≠ (i.val, j.val) := fun h => hi (Fin.ext (congrArg Prod.fst h).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ ip) h

def matrixEquivBiword (n : ℕ) :
    {M : Matrix (Fin n) (Fin n) ℕ // ∑ i : Fin n, ∑ j : Fin n, M i j = n} ≃ Biword n where
  toFun M :=
    ⟨matrixToList M.1,
      (length_matrixToList M.1).trans M.2,
      pairwise_matrixToList M.1,
      fun _ hp => mem_matrixToList M.1 hp⟩
  invFun w :=
    ⟨fun i j => w.1.count (i.val, j.val),
      (sum_count_biword w.1 w.2.2.2).trans w.2.1⟩
  left_inv M := by
    ext i j
    exact count_matrixToList M.1 i j
  right_inv w := by
    apply Subtype.ext
    apply eq_of_pairwise_lexLe_of_count (pairwise_matrixToList _) w.2.2.1
    intro ⟨a, b⟩
    by_cases ha : a < n
    · by_cases hb : b < n
      · exact count_matrixToList (fun i j => w.1.count (i.val, j.val)) ⟨a, ha⟩ ⟨b, hb⟩
      · have h1 : (matrixToList (fun i j : Fin n => w.1.count (i.val, j.val))).count (a, b) = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          exact hb (mem_matrixToList _ hmem).2
        have h2 : w.1.count (a, b) = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          exact hb (w.2.2.2 _ hmem).2
        rw [h1, h2]
    · have h1 : (matrixToList (fun i j : Fin n => w.1.count (i.val, j.val))).count (a, b) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact ha (mem_matrixToList _ hmem).1
      have h2 : w.1.count (a, b) = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        exact ha (w.2.2.2 _ hmem).1
      rw [h1, h2]

/-! ### Section 2: Row-list SSYTs, Bumping, and Unbumping -/

def RowBelow (r₁ r₂ : List ℕ) : Prop :=
  ∃ _ : r₂.length ≤ r₁.length, ∀ j (hj : j < r₂.length), r₁[j]'(by omega) < r₂[j]

def IsSSYT : List (List ℕ) → Prop
  | [] => True
  | [r] => r ≠ [] ∧ r.Pairwise (· ≤ ·)
  | r₁ :: r₂ :: rest =>
      r₁ ≠ [] ∧ r₁.Pairwise (· ≤ ·) ∧ RowBelow r₁ r₂ ∧ IsSSYT (r₂ :: rest)

theorem isSSYT_tail {r : List ℕ} {rest : List (List ℕ)} (h : IsSSYT (r :: rest)) :
    IsSSYT rest := by
  cases rest with
  | nil => trivial
  | cons r₂ t => exact h.2.2.2

theorem isSSYT_head {r : List ℕ} {rest : List (List ℕ)} (h : IsSSYT (r :: rest)) :
    r ≠ [] ∧ r.Pairwise (· ≤ ·) := by
  cases rest with
  | nil => exact h
  | cons r₂ t => exact ⟨h.1, h.2.1⟩

theorem isSSYT_mem {T : List (List ℕ)} (h : IsSSYT T) :
    ∀ r ∈ T, r ≠ [] ∧ r.Pairwise (· ≤ ·) := by
  induction T with
  | nil => simp
  | cons r rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isSSYT_head h
    · exact ih (isSSYT_tail h) x hx

theorem isSSYT_lengths_pairwise {T : List (List ℕ)} (h : IsSSYT T) :
    (T.map List.length).Pairwise (· ≥ ·) := by
  induction T with
  | nil => simp
  | cons r rest ih =>
    cases rest with
    | nil => simp
    | cons r₂ t =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih h.2.2.2⟩
      intro l hl
      have hrest := ih h.2.2.2
      rw [List.map_cons, List.pairwise_cons] at hrest
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact h.2.2.1.1
      · exact le_trans (hrest.1 l hl') h.2.2.1.1

def insertRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: rest =>
      if x < a then
        (x :: rest, some a)
      else
        let res := insertRow x rest
        (a :: res.1, res.2)

def unbumpRow (y : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], y)
  | [a] => ([y], a)
  | a :: b :: rest =>
      if b < y then
        let res := unbumpRow y (b :: rest)
        (a :: res.1, res.2)
      else
        (y :: b :: rest, a)

def dropLastPair : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | [a] => ([], a)
  | a :: b :: rest =>
      let res := dropLastPair (b :: rest)
      (a :: res.1, res.2)

def bump (x : ℕ) : List (List ℕ) → List (List ℕ) × ℕ
  | [] => ([[x]], 0)
  | r :: rest =>
      match insertRow x r with
      | (r', none) => (r' :: rest, 0)
      | (r', some y) =>
          let res := bump y rest
          (r' :: res.1, res.2 + 1)

def unbump : ℕ → List (List ℕ) → List (List ℕ) × ℕ
  | _, [] => ([], 0)
  | 0, r :: rest =>
      let res := dropLastPair r
      (if res.1 = [] then rest else res.1 :: rest, res.2)
  | k + 1, r :: rest =>
      let res := unbump k rest
      let res2 := unbumpRow res.2 r
      (res2.1 :: res.1, res2.2)

def IsCorner : List (List ℕ) → ℕ → Prop
  | [], _ => False
  | _ :: rest, k + 1 => IsCorner rest k
  | [_], 0 => True
  | r₁ :: r₂ :: _, 0 => r₂.length < r₁.length

/-! ### Section 3: Properties of `insertRow`, `unbumpRow`, and `dropLastPair` -/

theorem insertRow_none_eq {x : ℕ} {r : List ℕ} (h : (insertRow x r).2 = none) :
    (insertRow x r).1 = r ++ [x] ∧ ∀ a ∈ r, a ≤ x := by
  induction r with
  | nil => simp [insertRow]
  | cons a rest ih =>
    by_cases hxa : x < a
    · simp [insertRow, hxa] at h
    · simp only [insertRow, if_neg hxa] at h ⊢
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨by simp [h1], fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      · exact h2 b hb

theorem insertRow_some_spec {x y : ℕ} {r : List ℕ} (h : (insertRow x r).2 = some y) :
    ∃ hlen : (insertRow x r).1.length = r.length,
    x < y ∧
    y ∈ r ∧
    ∃ k, ∃ hk : k < r.length,
      r[k] = y ∧
      (∀ j (hj : j < k), r[j]'(by omega) ≤ x) ∧
      (∀ j (hj : j < r.length),
        (insertRow x r).1[j]'(by omega) = if j = k then x else r[j]) := by
  induction r with
  | nil => simp [insertRow] at h
  | cons a rest ih =>
    simp only [insertRow] at h ⊢
    split_ifs at h ⊢ with hxa
    · dsimp only at h ⊢
      injection h with hya
      subst hya
      refine ⟨rfl, hxa, by simp, 0, by simp, rfl, fun j hj => by omega, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j => simp
    · dsimp only at h ⊢
      obtain ⟨hlen, hxy, hyr, k, hk, hrk, hlt, hget⟩ := ih h
      refine ⟨by simp [hlen], hxy, by simp [hyr], k + 1, by simp; omega, hrk, ?_, ?_⟩
      · intro j hj
        cases j with
        | zero => simp; omega
        | succ j => exact hlt j (by omega)
      · intro j hj
        cases j with
        | zero => simp
        | succ j =>
          simp only [List.getElem_cons_succ, Nat.succ.injEq]
          exact hget j (by simp at hj; omega)

theorem insertRow_length_none {x : ℕ} {r : List ℕ} (h : (insertRow x r).2 = none) :
    (insertRow x r).1.length = r.length + 1 := by
  rw [(insertRow_none_eq h).1]; simp

theorem insertRow_length_some {x y : ℕ} {r : List ℕ} (h : (insertRow x r).2 = some y) :
    (insertRow x r).1.length = r.length :=
  (insertRow_some_spec h).1

theorem insertRow_ne_nil (x : ℕ) (r : List ℕ) : (insertRow x r).1 ≠ [] := by
  cases r with
  | nil => simp [insertRow]
  | cons a rest =>
    simp only [insertRow]
    split_ifs <;> simp

theorem insertRow_mem {x : ℕ} {r : List ℕ} :
    (∀ a ∈ (insertRow x r).1, a = x ∨ a ∈ r) ∧
    (∀ y, (insertRow x r).2 = some y → y ∈ r) := by
  induction r with
  | nil => simp [insertRow]
  | cons a rest ih =>
    simp only [insertRow]
    split_ifs with hxa
    · refine ⟨fun b hb => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inl rfl
        · exact Or.inr (by simp [hb])
      · injection hy with hy; subst hy; simp
    · refine ⟨fun b hb => ?_, fun y hy => ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact Or.inr (by simp)
        · rcases ih.1 b hb with rfl | hb'
          · exact Or.inl rfl
          · exact Or.inr (by simp [hb'])
      · exact List.mem_cons_of_mem a (ih.2 y hy)

theorem insertRow_pairwise {x : ℕ} {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) :
    (insertRow x r).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [insertRow]
  | cons a rest ih =>
    simp only [insertRow]
    split_ifs with hxa
    · rw [List.pairwise_cons] at hr ⊢
      exact ⟨fun b hb => le_trans (le_of_lt hxa) (hr.1 b hb), hr.2⟩
    · rw [List.pairwise_cons] at hr ⊢
      refine ⟨fun b hb => ?_, ih hr.2⟩
      rcases insertRow_mem.1 b hb with rfl | hb'
      · omega
      · exact hr.1 b hb'

theorem insertRow_rowBelow {r₁ r₂ : List ℕ} {x y : ℕ}
    (hrb : RowBelow r₁ r₂) (hb1 : (insertRow x r₁).2 = some y) :
    RowBelow (insertRow x r₁).1 (insertRow y r₂).1 := by
  obtain ⟨hlen1, hxy, _, k, hk, hrk, hlt1, hget1⟩ := insertRow_some_spec hb1
  cases hb2 : (insertRow y r₂).2 with
  | none =>
    obtain ⟨heq2, hle2⟩ := insertRow_none_eq hb2
    have hlt_len : r₂.length < r₁.length := by
      by_contra hge
      have hkr2 : k < r₂.length := by omega
      have h1k := hrb.2 k hkr2
      have h2k := hle2 r₂[k] (List.getElem_mem hkr2)
      omega
    refine ⟨by rw [heq2, hlen1]; simp; omega, fun j hj => ?_⟩
    simp only [heq2] at hj ⊢
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjl : j < r₂.length
    · rw [List.getElem_append_left hjl]
      have hget1j := hget1 j (by omega)
      simp only [hget1j]
      split_ifs with hjk
      · subst hjk; exact lt_trans hxy (hrk ▸ hrb.2 j hjl)
      · exact hrb.2 j hjl
    · have hjeq : j = r₂.length := by omega
      subst hjeq
      rw [List.getElem_append_right le_rfl]
      simp only [Nat.sub_self, List.getElem_singleton]
      have hget1j := hget1 r₂.length (by omega)
      simp only [hget1j]
      split_ifs with hjk
      · exact hxy
      · have hkr2 : ¬ k < r₂.length := by
          intro hkr2
          have := hrb.2 k hkr2
          have := hle2 r₂[k] (List.getElem_mem hkr2)
          omega
        have : r₂.length < k := by omega
        have := hlt1 r₂.length this
        omega
  | some z =>
    obtain ⟨hlen2, hyz, _, k₂, hk₂, hrk₂, hlt2, hget2⟩ := insertRow_some_spec hb2
    have hrb1 := hrb.1
    refine ⟨by rw [hlen1, hlen2]; exact hrb1, fun j hj => ?_⟩
    have hjr2 : j < r₂.length := by omega
    have hget1j := hget1 j (by omega)
    have hget2j := hget2 j hjr2
    simp only [hget1j, hget2j]
    split_ifs with hjk1 hjk2 hjk2
    · exact hxy
    · subst hjk1; exact lt_trans hxy (hrk ▸ hrb.2 j hjr2)
    · have hlt_k : k₂ < k := by
        by_contra hge
        have hkr2 : k < r₂.length := by omega
        have hrbk := hrb.2 k hkr2
        by_cases hkeq : k = k₂
        · omega
        · have := hlt2 k (by omega)
          omega
      simp only [hjk2]
      exact lt_of_le_of_lt (hlt1 k₂ hlt_k) hxy
    · exact hrb.2 j hjr2

theorem insertRow_rowBelow_none {r₁ r₂ : List ℕ} {x : ℕ}
    (hrb : RowBelow r₁ r₂) (hb1 : (insertRow x r₁).2 = none) :
    RowBelow (insertRow x r₁).1 r₂ := by
  obtain ⟨heq1, _⟩ := insertRow_none_eq hb1
  have hrb1 := hrb.1
  refine ⟨by rw [heq1]; simp; omega, fun j hj => ?_⟩
  simp only [heq1, List.getElem_append_left (by omega : j < r₁.length)]
  exact hrb.2 j hj

theorem bump_isSSYT {T : List (List ℕ)} (hT : IsSSYT T) (x : ℕ) :
    IsSSYT (bump x T).1 := by
  induction T generalizing x with
  | nil => simp [bump, IsSSYT]
  | cons r rest ih =>
    simp only [bump]
    cases hb : insertRow x r with
    | mk r' opt =>
      have hr' : r' = (insertRow x r).1 := by rw [hb]
      have hopt : opt = (insertRow x r).2 := by rw [hb]
      cases opt with
      | none =>
        have hne : r' ≠ [] := hr' ▸ insertRow_ne_nil x r
        have hpw : r'.Pairwise (· ≤ ·) := hr' ▸ insertRow_pairwise (isSSYT_head hT).2
        cases rest with
        | nil => exact ⟨hne, hpw⟩
        | cons r₂ t =>
          exact ⟨hne, hpw, hr' ▸ insertRow_rowBelow_none hT.2.2.1 hopt.symm, hT.2.2.2⟩
      | some y =>
        have hne : r' ≠ [] := hr' ▸ insertRow_ne_nil x r
        have hpw : r'.Pairwise (· ≤ ·) := hr' ▸ insertRow_pairwise (isSSYT_head hT).2
        have hih := ih (isSSYT_tail hT) y
        cases rest with
        | nil =>
          simp only [bump]
          refine ⟨hne, hpw, ?_, by simp [IsSSYT]⟩
          have hrpos : 0 < r.length := List.length_pos_iff.mpr (isSSYT_head hT).1
          refine ⟨by rw [hr', insertRow_length_some hopt.symm]; simp; omega, ?_⟩
          intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp only [List.getElem_singleton]
          obtain ⟨_, hxy, _, k, hk, hrk, hlt, hget⟩ := insertRow_some_spec hopt.symm
          have := hget 0 (by omega)
          simp only [hr', this]
          split_ifs with hk0
          · exact hxy
          · exact lt_of_le_of_lt (hlt 0 (by omega)) hxy
        | cons r₂ t =>
          simp only [bump] at hih ⊢
          cases hb2 : insertRow y r₂ with
          | mk r₂' opt2 =>
            have hr2' : r₂' = (insertRow y r₂).1 := by rw [hb2]
            have hrb : RowBelow r' r₂' := by
              rw [hr', hr2']
              exact insertRow_rowBelow hT.2.2.1 hopt.symm
            rw [hb2] at hih
            cases opt2 with
            | none => exact ⟨hne, hpw, hrb, hih⟩
            | some z => exact ⟨hne, hpw, hrb, hih⟩

theorem bump_mem {T : List (List ℕ)} {x : ℕ} :
    ∀ r ∈ (bump x T).1, ∀ a ∈ r, a = x ∨ ∃ r₀ ∈ T, a ∈ r₀ := by
  induction T generalizing x with
  | nil =>
    simp [bump]
  | cons r rest ih =>
    simp only [bump]
    cases hb : insertRow x r with
    | mk r' opt =>
      have hr' : r' = (insertRow x r).1 := by rw [hb]
      have hopt : opt = (insertRow x r).2 := by rw [hb]
      cases opt with
      | none =>
        intro s hs a ha
        rcases List.mem_cons.mp hs with rfl | hs
        · rcases insertRow_mem.1 a (hr' ▸ ha) with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr ⟨r, by simp, ha'⟩
        · exact Or.inr ⟨s, by simp [hs], ha⟩
      | some y =>
        intro s hs a ha
        rcases List.mem_cons.mp hs with rfl | hs
        · rcases insertRow_mem.1 a (hr' ▸ ha) with rfl | ha'
          · exact Or.inl rfl
          · exact Or.inr ⟨r, by simp, ha'⟩
        · rcases ih s hs a ha with rfl | ⟨r₀, hr₀, ha₀⟩
          · exact Or.inr ⟨r, by simp, insertRow_mem.2 _ hopt.symm⟩
          · exact Or.inr ⟨r₀, by simp [hr₀], ha₀⟩

/-! ### Section 4: Row-Bumping Monotonicity (Both Directions) -/

theorem insertRow_le_mono {r : List ℕ} {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) (hr : r.Pairwise (· ≤ ·)) :
    ∀ y₂, (insertRow x₂ (insertRow x₁ r).1).2 = some y₂ →
      ∃ y₁, (insertRow x₁ r).2 = some y₁ ∧ y₁ ≤ y₂ := by
  induction r with
  | nil =>
    intro y₂ hy₂
    simp only [insertRow] at hy₂
    split_ifs at hy₂ with h
    · omega
  | cons a rest ih =>
    intro y₂ hy₂
    simp only [insertRow] at hy₂ ⊢
    split_ifs at hy₂ ⊢ with h1
    · simp only [insertRow] at hy₂
      split_ifs at hy₂ with h2
      · omega
      · refine ⟨a, rfl, ?_⟩
        have hy2mem := insertRow_mem.2 y₂ hy₂
        exact (List.pairwise_cons.mp hr).1 y₂ hy2mem
    · simp only [insertRow] at hy₂
      split_ifs at hy₂ with h2
      · omega
      · exact ih (List.pairwise_cons.mp hr).2 y₂ hy₂

theorem insertRow_lt_mono {r : List ℕ} {x₁ x₂ : ℕ} (hlt : x₂ < x₁) :
    ∃ y₂, (insertRow x₂ (insertRow x₁ r).1).2 = some y₂ ∧
      ∀ y₁, (insertRow x₁ r).2 = some y₁ → y₂ < y₁ := by
  induction r with
  | nil =>
    simp only [insertRow, if_pos hlt]
    exact ⟨x₁, rfl, fun _ h => by simp at h⟩
  | cons a rest ih =>
    simp only [insertRow]
    split_ifs with h1
    · simp only [insertRow, if_pos hlt]
      exact ⟨x₁, rfl, fun y₁ hy₁ => by injection hy₁ with hy₁; subst hy₁; exact h1⟩
    · simp only [insertRow]
      split_ifs with h2
      · refine ⟨a, rfl, fun y₁ hy₁ => ?_⟩
        have := (insertRow_some_spec hy₁).2.1
        omega
      · exact ih

theorem bump_le_mono {T : List (List ℕ)} (hT : IsSSYT T) {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) :
    (bump x₂ (bump x₁ T).1).2 ≤ (bump x₁ T).2 := by
  induction T generalizing x₁ x₂ with
  | nil =>
    simp only [bump, insertRow]
    split_ifs with h
    · omega
    · simp
  | cons r rest ih =>
    simp only [bump]
    cases hb1 : insertRow x₁ r with
    | mk r₁ opt₁ =>
      have hr1 : r₁ = (insertRow x₁ r).1 := by rw [hb1]
      have hopt1 : opt₁ = (insertRow x₁ r).2 := by rw [hb1]
      cases opt₁ with
      | none =>
        simp only [bump]
        cases hb2 : insertRow x₂ r₁ with
        | mk r₂ opt₂ =>
          cases opt₂ with
          | none => simp
          | some y₂ =>
            have h2 : (insertRow x₂ (insertRow x₁ r).1).2 = some y₂ := by rw [← hr1, hb2]
            obtain ⟨y₁, hy₁, _⟩ := insertRow_le_mono hle (isSSYT_head hT).2 y₂ h2
            rw [← hopt1] at hy₁; simp at hy₁
      | some y₁ =>
        simp only [bump]
        cases hb2 : insertRow x₂ r₁ with
        | mk r₂ opt₂ =>
          cases opt₂ with
          | none => simp
          | some y₂ =>
            have h2 : (insertRow x₂ (insertRow x₁ r).1).2 = some y₂ := by rw [← hr1, hb2]
            obtain ⟨y₁', hy₁', hle'⟩ := insertRow_le_mono hle (isSSYT_head hT).2 y₂ h2
            rw [← hopt1] at hy₁'
            injection hy₁' with hy₁'
            subst hy₁'
            have := ih (isSSYT_tail hT) hle'
            dsimp only
            omega

theorem bump_lt_mono {T : List (List ℕ)} {x₁ x₂ : ℕ} (hlt : x₂ < x₁) :
    (bump x₁ T).2 < (bump x₂ (bump x₁ T).1).2 := by
  induction T generalizing x₁ x₂ with
  | nil =>
    simp only [bump, insertRow, if_pos hlt]
    simp
  | cons r rest ih =>
    simp only [bump]
    cases hb1 : insertRow x₁ r with
    | mk r₁ opt₁ =>
      have hr1 : r₁ = (insertRow x₁ r).1 := by rw [hb1]
      have hopt1 : opt₁ = (insertRow x₁ r).2 := by rw [hb1]
      obtain ⟨y₂, hy₂, hlt₂⟩ := insertRow_lt_mono (r := r) hlt
      rw [← hr1] at hy₂
      cases opt₁ with
      | none =>
        simp only [bump]
        cases hb2 : insertRow x₂ r₁ with
        | mk r₂ opt₂ =>
          rw [hb2] at hy₂
          cases opt₂ with
          | none => simp at hy₂
          | some z => simp
      | some y₁ =>
        simp only [bump]
        cases hb2 : insertRow x₂ r₁ with
        | mk r₂ opt₂ =>
          rw [hb2] at hy₂
          cases opt₂ with
          | none => simp at hy₂
          | some z =>
            injection hy₂ with hz; subst hz
            have hlt' := hlt₂ y₁ hopt1.symm
            have := ih hlt'
            dsimp only
            omega

/-! ### Section 5: Round-trip Identities for `insertRow`/`unbumpRow` and `bump`/`unbump` -/

theorem unbumpRow_insertRow {x y : ℕ} {r : List ℕ} (hr : r.Pairwise (· ≤ ·))
    (hb : (insertRow x r).2 = some y) :
    unbumpRow y (insertRow x r).1 = (r, x) := by
  induction r with
  | nil => simp [insertRow] at hb
  | cons a rest ih =>
    simp only [insertRow] at hb ⊢
    split_ifs at hb ⊢ with hxa
    · injection hb with hy; subst hy
      cases rest with
      | nil => simp [unbumpRow]
      | cons b t =>
        have hab : a ≤ b := (List.pairwise_cons.mp hr).1 b (by simp)
        simp only [unbumpRow]
        rw [if_neg (by omega)]
    · have hih := ih (List.pairwise_cons.mp hr).2 hb
      have hne := insertRow_ne_nil x rest
      cases hres : (insertRow x rest).1 with
      | nil => exact absurd hres hne
      | cons b t =>
        have hby : b < y := by
          obtain ⟨_, hxy, _, k, hk, _, hlt, hget⟩ := insertRow_some_spec hb
          have h0 := hget 0 (by omega)
          simp only [hres, List.getElem_cons_zero] at h0
          rw [h0]
          split_ifs with hk0
          · exact hxy
          · exact lt_of_le_of_lt (hlt 0 (by omega)) hxy
        simp only [unbumpRow, if_pos hby]
        rw [← hres, hih]

theorem unbumpRow_spec {y : ℕ} {r : List ℕ} (hr : r.Pairwise (· ≤ ·))
    (hne : r ≠ []) (h0 : r[0]'(List.length_pos_iff.mpr hne) < y) :
    ∃ hlen : (unbumpRow y r).1.length = r.length,
    (unbumpRow y r).1.Pairwise (· ≤ ·) ∧
    (unbumpRow y r).2 < y ∧
    (unbumpRow y r).2 ∈ r ∧
    (∀ a ∈ (unbumpRow y r).1, a = y ∨ a ∈ r) ∧
    insertRow (unbumpRow y r).2 (unbumpRow y r).1 = (r, some y) ∧
    ∃ k, ∃ hk : k < r.length,
      r[k] = (unbumpRow y r).2 ∧
      (∀ j (hj : j < r.length), k < j → y ≤ r[j]) ∧
      (∀ j (hj : j < r.length),
        (unbumpRow y r).1[j]'(by omega) = if j = k then y else r[j]) := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getElem_cons_zero] at h0
      refine ⟨by simp [unbumpRow], by simp [unbumpRow], h0, by simp [unbumpRow],
        by simp [unbumpRow], by simp [unbumpRow, insertRow, h0], 0, by simp, rfl,
        fun j hj hlt => by simp at hj; omega, fun j hj => by
          have : j = 0 := by simp at hj; omega
          subst this; simp [unbumpRow]⟩
    | cons b t =>
      simp only [List.getElem_cons_zero] at h0
      simp only [unbumpRow]
      split_ifs with hby
      · obtain ⟨hlen, hpw, hxy, hxmem, hmem, hins, k, hk, hrk, hge, hget⟩ :=
          ih (List.pairwise_cons.mp hr).2 (by simp) hby
        have hax : a ≤ (unbumpRow y (b :: t)).2 := (List.pairwise_cons.mp hr).1 _ hxmem
        refine ⟨by simp [hlen], ?_, hxy, List.mem_cons_of_mem a hxmem, ?_, ?_,
          k + 1, by simp at hk ⊢; omega, hrk, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, hpw⟩
          rcases hmem c hc with rfl | hc'
          · omega
          · exact (List.pairwise_cons.mp hr).1 c hc'
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inr (by simp)
          · rcases hmem c hc' with rfl | hc''
            · exact Or.inl rfl
            · exact Or.inr (by simp [hc''])
        · simp only [insertRow, if_neg (by omega : ¬ (unbumpRow y (b :: t)).2 < a)]
          rw [hins]
        · intro j hj hlt
          cases j with
          | zero => omega
          | succ j => exact hge j (by simp at hj ⊢; omega) (by omega)
        · intro j hj
          cases j with
          | zero => simp
          | succ j =>
            simp only [List.getElem_cons_succ, Nat.succ.injEq]
            exact hget j (by simp at hj ⊢; omega)
      · have hpw_bt := (List.pairwise_cons.mp hr).2
        refine ⟨rfl, ?_, h0, by simp, ?_, by simp [insertRow, h0],
          0, by simp, rfl, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun c hc => ?_, hpw_bt⟩
          rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · exact le_trans (by omega : y ≤ b) ((List.pairwise_cons.mp hpw_bt).1 c hc')
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem a hc')
        · intro j hj hlt
          cases j with
          | zero => omega
          | succ j =>
            cases j with
            | zero => simp; omega
            | succ j =>
              have hj' : j < t.length := by simp at hj; omega
              have hmem : t[j] ∈ t := List.getElem_mem hj'
              exact le_trans (by omega : y ≤ b) ((List.pairwise_cons.mp hpw_bt).1 _ hmem)
        · intro j hj
          cases j with
          | zero => simp
          | succ j => simp

theorem dropLastPair_append_singleton (r : List ℕ) (x : ℕ) :
    dropLastPair (r ++ [x]) = (r, x) := by
  induction r with
  | nil => simp [dropLastPair]
  | cons a rest ih =>
    cases rest with
    | nil => simp [dropLastPair]
    | cons b t =>
      simp only [List.cons_append, dropLastPair]
      rw [show b :: (t ++ [x]) = (b :: t) ++ [x] from rfl, ih]

theorem dropLastPair_spec {r : List ℕ} (hne : r ≠ []) :
    (dropLastPair r).1 ++ [(dropLastPair r).2] = r := by
  induction r with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [dropLastPair]
    | cons b t =>
      simp only [dropLastPair, List.cons_append]
      congr 1
      exact ih (by simp)

theorem dropLastPair_length {r : List ℕ} (hne : r ≠ []) :
    (dropLastPair r).1.length + 1 = r.length := by
  have h := congrArg List.length (dropLastPair_spec hne)
  simpa using h

theorem dropLastPair_snd_mem {r : List ℕ} (hne : r ≠ []) :
    (dropLastPair r).2 ∈ r := by
  have h := dropLastPair_spec hne
  have : (dropLastPair r).2 ∈ (dropLastPair r).1 ++ [(dropLastPair r).2] := by simp
  rwa [h] at this

theorem dropLastPair_fst_mem {r : List ℕ} (hne : r ≠ []) {a : ℕ} (ha : a ∈ (dropLastPair r).1) :
    a ∈ r := by
  have h := dropLastPair_spec hne
  have : a ∈ (dropLastPair r).1 ++ [(dropLastPair r).2] := by simp [ha]
  rwa [h] at this

theorem dropLastPair_getElem {r : List ℕ} (hne : r ≠ []) {j : ℕ}
    (hj : j < (dropLastPair r).1.length) :
    (dropLastPair r).1[j] = r[j]'(by have := dropLastPair_length hne; omega) := by
  have h := dropLastPair_spec hne
  have h1 : ((dropLastPair r).1 ++ [(dropLastPair r).2])[j]'(by simp; omega) =
      (dropLastPair r).1[j] := List.getElem_append_left hj
  simp only [h] at h1
  exact h1.symm

theorem dropLastPair_last {r : List ℕ} (hne : r ≠ []) :
    r[r.length - 1]'(by have := List.length_pos_iff.mpr hne; omega) = (dropLastPair r).2 := by
  have h := dropLastPair_spec hne
  have hlen := dropLastPair_length hne
  have h1 : ((dropLastPair r).1 ++ [(dropLastPair r).2])[(dropLastPair r).1.length]'(by simp) =
      (dropLastPair r).2 := by
    rw [List.getElem_append_right le_rfl]; simp
  have heq : r.length - 1 = (dropLastPair r).1.length := by omega
  simp only [heq]
  simp only [h] at h1
  exact h1

theorem unbump_bump {T : List (List ℕ)} (hT : IsSSYT T) (x : ℕ) :
    unbump (bump x T).2 (bump x T).1 = (T, x) := by
  induction T generalizing x with
  | nil => simp [bump, unbump, dropLastPair]
  | cons r rest ih =>
    simp only [bump]
    cases hb : insertRow x r with
    | mk r' opt =>
      have hr' : r' = (insertRow x r).1 := by rw [hb]
      have hopt : opt = (insertRow x r).2 := by rw [hb]
      cases opt with
      | none =>
        obtain ⟨heq, _⟩ := insertRow_none_eq hopt.symm
        simp only [unbump]
        rw [hr', heq, dropLastPair_append_singleton]
        simp [(isSSYT_head hT).1]
      | some y =>
        simp only [unbump]
        rw [ih (isSSYT_tail hT) y]
        rw [hr', unbumpRow_insertRow (isSSYT_head hT).2 hopt.symm]

theorem unbump_head_mem {T : List (List ℕ)} {k : ℕ} (hT : IsSSYT T) (hc : IsCorner T k) :
    match T with
    | [] => False
    | r :: _ => (unbump k T).2 ∈ r := by
  induction T generalizing k with
  | nil => exact hc
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [unbump]
      exact dropLastPair_snd_mem (isSSYT_head hT).1
    | succ k =>
      have hc' : IsCorner rest k := hc
      have hrest := isSSYT_tail hT
      have hih := ih hrest hc'
      cases rest with
      | nil => exact absurd hc' id
      | cons r₁ t =>
        simp only [unbump]
        have hlt0 : r[0]'(List.length_pos_iff.mpr hT.1) < (unbump k (r₁ :: t)).2 := by
          have hr1_0 : r₁[0]'(List.length_pos_iff.mpr (isSSYT_head hrest).1) ≤ (unbump k (r₁ :: t)).2 := by
            cases r₁ with
            | nil => exact absurd rfl (isSSYT_head hrest).1
            | cons a₁ t₁ =>
              simp only [List.getElem_cons_zero]
              rcases List.mem_cons.mp hih with heq | hmem
              · omega
              · exact (List.pairwise_cons.mp (isSSYT_head hrest).2).1 _ hmem
          exact lt_of_lt_of_le (hT.2.2.1.2 0 (List.length_pos_iff.mpr (isSSYT_head hrest).1)) hr1_0
        exact (unbumpRow_spec hT.2.1 hT.1 hlt0).2.2.2.1

theorem unbump_spec {T : List (List ℕ)} {k : ℕ} (hT : IsSSYT T) (hc : IsCorner T k) :
    IsSSYT (unbump k T).1 ∧
    bump (unbump k T).2 (unbump k T).1 = (T, k) ∧
    (∀ r ∈ (unbump k T).1, ∀ a ∈ r, ∃ r₀ ∈ T, a ∈ r₀) ∧
    (∃ r₀ ∈ T, (unbump k T).2 ∈ r₀) := by
  induction T generalizing k with
  | nil => exact absurd hc id
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [unbump]
      have hne := (isSSYT_head hT).1
      have hpw := (isSSYT_head hT).2
      have hdl := dropLastPair_spec hne
      set r' := (dropLastPair r).1
      set y := (dropLastPair r).2
      have hpw' : r'.Pairwise (· ≤ ·) := by
        rw [← hdl, List.pairwise_append] at hpw
        exact hpw.1
      have hle_y : ∀ a ∈ r', a ≤ y := by
        rw [← hdl, List.pairwise_append] at hpw
        intro a ha; exact hpw.2.2 a ha y (by simp)
      have hins : insertRow y r' = (r, none) := by
        have : ∀ l : List ℕ, (∀ a ∈ l, a ≤ y) → insertRow y l = (l ++ [y], none) := by
          intro l hl
          induction l with
          | nil => simp [insertRow]
          | cons a t ihl =>
            simp only [insertRow, if_neg (by have := hl a (by simp); omega : ¬ y < a)]
            rw [ihl (fun b hb => hl b (by simp [hb]))]
            rfl
        rw [this r' hle_y, hdl]
      split_ifs with hr'nil
      · have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r₁ t =>
            have hcl : r₁.length < r.length := hc
            have hlen : r.length = 1 := by rw [← hdl, hr'nil]; simp
            have hne1 := (isSSYT_head hT.2.2.2).1
            have : 0 < r₁.length := List.length_pos_iff.mpr hne1
            omega
        subst hrest_nil
        refine ⟨trivial, ?_, by simp, ⟨r, by simp, by rw [← hdl]; simp⟩⟩
        simp only [bump]
        have hr_eq : r = [y] := by rw [← hdl, hr'nil]; simp
        rw [hr_eq]
      · refine ⟨?_, ?_, ?_, ⟨r, by simp, dropLastPair_snd_mem hne⟩⟩
        · cases rest with
          | nil => exact ⟨hr'nil, hpw'⟩
          | cons r₁ t =>
            have hcl : r₁.length < r.length := hc
            have hlen : r'.length + 1 = r.length := dropLastPair_length hne
            refine ⟨hr'nil, hpw', ⟨by omega, fun j hj => ?_⟩, hT.2.2.2⟩
            have hrb := hT.2.2.1.2 j hj
            rw [dropLastPair_getElem hne (by change j < r'.length; omega)]
            exact hrb
        · simp only [bump, hins]
        · intro s hs a ha
          rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨r, by simp, dropLastPair_fst_mem hne ha⟩
          · exact ⟨s, by simp [hs], ha⟩
    | succ k =>
      cases rest with
      | nil => exact absurd hc id
      | cons r₁ t =>
        have hrest := isSSYT_tail hT
        have hc' : IsCorner (r₁ :: t) k := hc
        obtain ⟨hssyt_rest, hbump_rest, hmem_rest, hy_rest⟩ := ih hrest hc'
        have hy_mem : (unbump k (r₁ :: t)).2 ∈ r₁ := unbump_head_mem hrest hc'
        have hlt0 : r[0]'(List.length_pos_iff.mpr hT.1) < (unbump k (r₁ :: t)).2 := by
          have hr1_0 : r₁[0]'(List.length_pos_iff.mpr (isSSYT_head hrest).1) ≤ (unbump k (r₁ :: t)).2 := by
            cases r₁ with
            | nil => exact absurd rfl (isSSYT_head hrest).1
            | cons a₁ t₁ =>
              simp only [List.getElem_cons_zero]
              rcases List.mem_cons.mp hy_mem with heq | hmem
              · omega
              · exact (List.pairwise_cons.mp (isSSYT_head hrest).2).1 _ hmem
          exact lt_of_lt_of_le (hT.2.2.1.2 0 (List.length_pos_iff.mpr (isSSYT_head hrest).1)) hr1_0
        set y := (unbump k (r₁ :: t)).2
        set rest' := (unbump k (r₁ :: t)).1
        obtain ⟨hlen, hpw', hxy, hxmem, hmem', hins', p, hp, hrp, hge, hget⟩ :=
          unbumpRow_spec hT.2.1 hT.1 hlt0
        set r' := (unbumpRow y r).1
        set x := (unbumpRow y r).2
        have hr'ne : r' ≠ [] := by
          intro h; rw [h] at hlen; have := List.length_pos_iff.mpr hT.1; simp at hlen; omega
        refine ⟨?_, ?_, ?_, ⟨r, by simp, hxmem⟩⟩
        · simp only [unbump]
          change IsSSYT (r' :: rest')
          cases hrest' : rest' with
          | nil => exact ⟨hr'ne, hpw'⟩
          | cons r₁' t' =>
            rw [hrest'] at hssyt_rest hbump_rest
            refine ⟨hr'ne, hpw', ?_, hssyt_rest⟩
            have hr1_eq1 : (insertRow y r₁').1 = r₁ := by
              simp only [bump] at hbump_rest
              cases hb : insertRow y r₁' with
              | mk a b =>
                rw [hb] at hbump_rest
                cases b with
                | none => simp at hbump_rest; exact hbump_rest.1.1
                | some z => simp at hbump_rest; exact hbump_rest.1.1
            cases hb1 : (insertRow y r₁').2 with
            | none =>
              have hr1_app : r₁ = r₁' ++ [y] := by
                rw [← hr1_eq1, (insertRow_none_eq hb1).1]
              have hle_r1' : ∀ a ∈ r₁', a ≤ y := (insertRow_none_eq hb1).2
              have hlen_r1 : r₁.length = r₁'.length + 1 := by rw [hr1_app]; simp
              have hrb1 := hT.2.2.1.1
              refine ⟨by omega, fun j hj => ?_⟩
              have hjr : j < r.length := by omega
              rw [hget j hjr]
              split_ifs with hjp
              · exfalso
                have hp1 : p + 1 < r₁.length := by omega
                have hr_p1 : y ≤ r[p + 1]'(by omega) := hge (p + 1) (by omega) (by omega)
                have hrb_p1 := hT.2.2.1.2 (p + 1) hp1
                have hr1_le : r₁[p + 1] ≤ y := by
                  simp only [hr1_app]
                  by_cases hlt' : p + 1 < r₁'.length
                  · rw [List.getElem_append_left hlt']
                    exact hle_r1' _ (List.getElem_mem hlt')
                  · have hpeq : p + 1 = r₁'.length := by omega
                    simp only [hpeq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
                    exact le_rfl
                omega
              · have hrb := hT.2.2.1.2 j (by omega)
                have hget_r1 : r₁[j]'(by omega) = r₁'[j] := by
                  simp only [hr1_app, List.getElem_append_left hj]
                rw [← hget_r1]; exact hrb
            | some z =>
              obtain ⟨hlen1', hyz, _, p₁, hp₁, hr1'p1, hlt1', hget1'⟩ := insertRow_some_spec hb1
              have hlen_r1 : r₁'.length = r₁.length := by rw [← hr1_eq1, hlen1']
              have hrb1 := hT.2.2.1.1
              refine ⟨by omega, fun j hj => ?_⟩
              have hjr : j < r.length := by omega
              have hget1j : r₁[j]'(by omega) = if j = p₁ then y else r₁'[j] := by
                have := hget1' j hj
                simp only [hr1_eq1] at this
                exact this
              rw [hget j hjr]
              split_ifs with hjp
              · by_cases hpp1 : p = p₁
                · simp only [hjp, hpp1]; omega
                · by_cases hltp : p < p₁
                  · exfalso
                    have hp1_lt : p + 1 < r₁.length := by omega
                    have hr_p1 : y ≤ r[p + 1]'(by omega) :=
                      hge (p + 1) (by omega) (by omega)
                    have hrb_p1 := hT.2.2.1.2 (p + 1) hp1_lt
                    have hr1_p1 : r₁[p + 1] ≤ y := by
                      have hgetp1 : r₁[p + 1] = if p + 1 = p₁ then y else r₁'[p + 1]'(by omega) := by
                        have := hget1' (p + 1) (by omega)
                        simp only [hr1_eq1] at this
                        exact this
                      rw [hgetp1]
                      split_ifs with heq
                      · exact le_rfl
                      · exact hlt1' (p + 1) (by omega)
                    omega
                  · have hgtp : p₁ < p := by omega
                    have hle_z : z ≤ r₁'[p]'(by omega) := by
                      have hpw1' := (isSSYT_head hssyt_rest).2
                      rw [List.pairwise_iff_getElem] at hpw1'
                      exact hr1'p1 ▸ hpw1' p₁ p hp₁ (by omega) hgtp
                    simp only [hjp]
                    omega
              · have hrb := hT.2.2.1.2 j (by omega)
                rw [hget1j] at hrb
                split_ifs at hrb with hjp1
                · subst hjp1; omega
                · exact hrb
        · simp only [unbump, bump]
          change (match insertRow x r' with
            | (a, none) => (a :: rest', 0)
            | (a, some b) => (a :: (bump b rest').1, (bump b rest').2 + 1)) = (r :: r₁ :: t, k + 1)
          rw [hins']
          dsimp only
          rw [hbump_rest]
        · intro s hs a ha
          rcases List.mem_cons.mp hs with rfl | hs
          · rcases hmem' a ha with rfl | ha'
            · exact ⟨r₁, by simp, hy_mem⟩
            · exact ⟨r, by simp, ha'⟩
          · obtain ⟨r₀, hr₀, ha₀⟩ := hmem_rest s hs a ha
            exact ⟨r₀, by simp [hr₀], ha₀⟩

/-! ### Section 6: Recording Tableau Operations and RSK Bijection -/

def appendRow : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | 0, x, [] => [[x]]
  | 0, x, r :: rest => (r ++ [x]) :: rest
  | _ + 1, x, [] => [[x]]
  | k + 1, x, r :: rest => r :: appendRow k x rest

def removeLast : ℕ → List (List ℕ) → List (List ℕ)
  | _, [] => []
  | 0, r :: rest =>
      let r' := (dropLastPair r).1
      if r' = [] then rest else r' :: rest
  | k + 1, r :: rest => r :: removeLast k rest

def SameShape (P Q : List (List ℕ)) : Prop :=
  P.map List.length = Q.map List.length

theorem bump_shape_appendRow {P Q : List (List ℕ)} {j i : ℕ}
    (hs : SameShape P Q) :
    SameShape (bump j P).1 (appendRow (bump j P).2 i Q) := by
  induction P generalizing Q j with
  | nil =>
    have hQ : Q = [] := by
      cases Q with | nil => rfl | cons _ _ => simp [SameShape] at hs
    subst hQ; simp [bump, appendRow, SameShape]
  | cons r rest ih =>
    cases Q with
    | nil => simp [SameShape] at hs
    | cons q qrest =>
      simp only [SameShape, List.map_cons, List.cons.injEq] at hs
      simp only [bump]
      cases hb : insertRow j r with
      | mk r' opt =>
        have hr' : r' = (insertRow j r).1 := by rw [hb]
        have hopt : opt = (insertRow j r).2 := by rw [hb]
        cases opt with
        | none =>
          simp only [appendRow, SameShape, List.map_cons, List.cons.injEq, List.length_append,
            List.length_singleton]
          exact ⟨by rw [hr', insertRow_length_none hopt.symm, hs.1], hs.2⟩
        | some y =>
          simp only [appendRow, SameShape, List.map_cons, List.cons.injEq]
          exact ⟨by rw [hr', insertRow_length_some hopt.symm, hs.1], ih hs.2⟩

theorem unbump_shape_removeLast {P Q : List (List ℕ)} {k : ℕ}
    (hs : SameShape P Q) (hP : IsSSYT P) (hQ : IsSSYT Q) (hc : IsCorner Q k) :
    SameShape (unbump k P).1 (removeLast k Q) := by
  induction P generalizing Q k with
  | nil =>
    have hQnil : Q = [] := by
      cases Q with | nil => rfl | cons _ _ => simp [SameShape] at hs
    subst hQnil; exact absurd hc id
  | cons r rest ih =>
    cases Q with
    | nil => simp [SameShape] at hs
    | cons q qrest =>
      simp only [SameShape, List.map_cons, List.cons.injEq] at hs
      cases k with
      | zero =>
        simp only [unbump, removeLast]
        have hlen_eq : (dropLastPair r).1.length = (dropLastPair q).1.length := by
          have h1 := dropLastPair_length (isSSYT_head hP).1
          have h2 := dropLastPair_length (isSSYT_head hQ).1
          omega
        split_ifs with h1 h2 h2
        · exact hs.2
        · exfalso; rw [h1] at hlen_eq; exact h2 (List.eq_nil_of_length_eq_zero (by simp at hlen_eq; omega))
        · exfalso; rw [h2] at hlen_eq; simp at hlen_eq; exact h1 hlen_eq
        · simp only [SameShape, List.map_cons, List.cons.injEq]
          exact ⟨hlen_eq, hs.2⟩
      | succ k =>
        simp only [unbump, removeLast, SameShape, List.map_cons, List.cons.injEq]
        have hc_rest : IsCorner qrest k := hc
        have hrest_shape := ih hs.2 (isSSYT_tail hP) (isSSYT_tail hQ) hc_rest
        have hP' : IsCorner (r :: rest) (k + 1) := by
          have : ∀ A B : List (List ℕ), SameShape A B → ∀ m, IsCorner B m → IsCorner A m := by
            intro A B
            induction A generalizing B with
            | nil => intro hs' m hm; cases B with | nil => exact hm | cons _ _ => simp [SameShape] at hs'
            | cons a₁ a₂ ihA =>
              intro hs' m hm
              cases B with
              | nil => simp [SameShape] at hs'
              | cons b₁ b₂ =>
                simp only [SameShape, List.map_cons, List.cons.injEq] at hs'
                cases m with
                | zero =>
                  cases a₂ with
                  | nil =>
                    cases b₂ with | nil => trivial | cons _ _ => simp at hs'
                  | cons a₃ a₄ =>
                    cases b₂ with
                    | nil => simp at hs'
                    | cons b₃ b₄ =>
                      simp only [List.map_cons, List.cons.injEq] at hs'
                      show a₃.length < a₁.length
                      have : b₃.length < b₁.length := hm
                      omega
                | succ m => exact ihA b₂ hs'.2 m hm
          exact this (r :: rest) (q :: qrest) (by simp [SameShape, hs.1, hs.2]) (k + 1) hc
        cases rest with
        | nil => exact absurd hP' id
        | cons r₁ t =>
          have hy_mem := unbump_head_mem (isSSYT_tail hP) hP'
          have hlt0 : r[0]'(List.length_pos_iff.mpr hP.1) < (unbump k (r₁ :: t)).2 := by
            have hr1_0 : r₁[0]'(List.length_pos_iff.mpr (isSSYT_head (isSSYT_tail hP)).1) ≤ (unbump k (r₁ :: t)).2 := by
              cases r₁ with
              | nil => exact absurd rfl (isSSYT_head (isSSYT_tail hP)).1
              | cons a₁ t₁ =>
                simp only [List.getElem_cons_zero]
                rcases List.mem_cons.mp hy_mem with heq | hmem
                · omega
                · exact (List.pairwise_cons.mp (isSSYT_head (isSSYT_tail hP)).2).1 _ hmem
            exact lt_of_lt_of_le (hP.2.2.1.2 0 (List.length_pos_iff.mpr (isSSYT_head (isSSYT_tail hP)).1)) hr1_0
          have hlen := (unbumpRow_spec hP.2.1 hP.1 hlt0).1
          exact ⟨by rw [hlen, hs.1], hrest_shape⟩

theorem sameShape_isCorner {P Q : List (List ℕ)} (hs : SameShape P Q) (k : ℕ) :
    IsCorner P k ↔ IsCorner Q k := by
  induction P generalizing Q k with
  | nil =>
    cases Q with | nil => rfl | cons _ _ => simp [SameShape] at hs
  | cons a₁ a₂ ih =>
    cases Q with
    | nil => simp [SameShape] at hs
    | cons b₁ b₂ =>
      simp only [SameShape, List.map_cons, List.cons.injEq] at hs
      cases k with
      | zero =>
        cases a₂ with
        | nil =>
          cases b₂ with | nil => rfl | cons _ _ => simp at hs
        | cons a₃ a₄ =>
          cases b₂ with
          | nil => simp at hs
          | cons b₃ b₄ =>
            simp only [List.map_cons, List.cons.injEq] at hs
            simp only [IsCorner, hs.1, hs.2.1]
      | succ k => exact ih hs.2 k

def rowLast : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: rest => rowLast (b :: rest)

theorem rowLast_eq_dropLastPair (r : List ℕ) : rowLast r = (dropLastPair r).2 := by
  induction r with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b t => exact ih

theorem rowLast_append_singleton (r : List ℕ) (x : ℕ) : rowLast (r ++ [x]) = x := by
  rw [rowLast_eq_dropLastPair, dropLastPair_append_singleton]

theorem rowLast_ge_of_pairwise {r : List ℕ} (hr : r.Pairwise (· ≤ ·)) :
    ∀ a ∈ r, a ≤ rowLast r := by
  induction r with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp [rowLast]
    | cons b t =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans ((List.pairwise_cons.mp hr).1 b (by simp))
          (ih (List.pairwise_cons.mp hr).2 b (by simp))
      · exact ih (List.pairwise_cons.mp hr).2 x hx'

theorem rowLast_mem {r : List ℕ} (hne : r ≠ []) : rowLast r ∈ r := by
  rw [rowLast_eq_dropLastPair]
  exact dropLastPair_snd_mem hne

def maxEntry : List (List ℕ) → ℕ
  | [] => 0
  | r :: rest => max (rowLast r) (maxEntry rest)

theorem le_maxEntry {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ r ∈ T, ∀ a ∈ r, a ≤ maxEntry T := by
  induction T with
  | nil => simp
  | cons r rest ih =>
    intro s hs a ha
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact le_trans (rowLast_ge_of_pairwise (isSSYT_head hT).2 a ha) (le_max_left _ _)
    · exact le_trans (ih (isSSYT_tail hT) s hs' a ha) (le_max_right _ _)

theorem maxEntry_mem {T : List (List ℕ)} (hT : IsSSYT T) (hne : T ≠ []) :
    ∃ r ∈ T, rowLast r = maxEntry T := by
  induction T with
  | nil => exact absurd rfl hne
  | cons r rest ih =>
    cases rest with
    | nil =>
      refine ⟨r, by simp, ?_⟩
      simp [maxEntry]
    | cons r₁ t =>
      obtain ⟨r₀, hr₀, hmax⟩ := ih (isSSYT_tail hT) (by simp)
      rw [maxEntry]
      rcases le_total (rowLast r) (maxEntry (r₁ :: t)) with h | h
      · rw [max_eq_right h]
        exact ⟨r₀, List.mem_cons_of_mem r hr₀, hmax⟩
      · rw [max_eq_left h]
        exact ⟨r, by simp, rfl⟩

def findFirstRow (m : ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | r :: rest => if rowLast r = m then 0 else findFirstRow m rest + 1

def minMaxRow (Q : List (List ℕ)) : ℕ :=
  findFirstRow (maxEntry Q) Q

theorem findFirstRow_spec {Q : List (List ℕ)} {m : ℕ} (hQ : IsSSYT Q)
    (hle : ∀ r ∈ Q, ∀ a ∈ r, a ≤ m) (hex : ∃ r ∈ Q, rowLast r = m) :
    IsCorner Q (findFirstRow m Q) ∧
    ∃ hk : findFirstRow m Q < Q.length,
      rowLast Q[findFirstRow m Q] = m ∧
      (∀ i (hi : i < findFirstRow m Q), rowLast (Q[i]'(by omega)) < m) := by
  induction Q with
  | nil => simp at hex
  | cons r rest ih =>
    simp only [findFirstRow]
    split_ifs with hrm
    · refine ⟨?_, by simp, hrm, fun i hi => by omega⟩
      cases rest with
      | nil => trivial
      | cons r₁ t =>
        show r₁.length < r.length
        by_contra hge
        have heq : r₁.length = r.length := by have := hQ.2.2.1.1; omega
        have hpos : 0 < r.length := List.length_pos_iff.mpr hQ.1
        have hlt := hQ.2.2.1.2 (r.length - 1) (by omega)
        have hrl : r[r.length - 1]'(by omega) = rowLast r := by
          rw [rowLast_eq_dropLastPair]
          exact dropLastPair_last hQ.1
        have hle1 := hle r₁ (by simp) _ (List.getElem_mem (by omega : r.length - 1 < r₁.length))
        omega
    · have hex' : ∃ s ∈ rest, rowLast s = m := by
        obtain ⟨s, hs, hsm⟩ := hex
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact absurd hsm hrm
        · exact ⟨s, hs', hsm⟩
      obtain ⟨hc, hk, hrl, hlt⟩ :=
        ih (isSSYT_tail hQ) (fun s hs => hle s (List.mem_cons_of_mem r hs)) hex'
      refine ⟨hc, by simp; omega, hrl, ?_⟩
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have := hle r (by simp) (rowLast r) (rowLast_mem (isSSYT_head hQ).1)
        omega
      | succ i =>
        exact hlt i (by omega)

theorem removeLast_isSSYT {Q : List (List ℕ)} {k : ℕ} (hQ : IsSSYT Q) (hc : IsCorner Q k) :
    IsSSYT (removeLast k Q) ∧
    (∀ r ∈ removeLast k Q, ∀ a ∈ r, ∃ r₀ ∈ Q, a ∈ r₀) := by
  induction Q generalizing k with
  | nil => exact absurd hc id
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [removeLast]
      have hne := (isSSYT_head hQ).1
      have hpw := (isSSYT_head hQ).2
      have hdl := dropLastPair_spec hne
      set r' := (dropLastPair r).1
      have hpw' : r'.Pairwise (· ≤ ·) := by
        rw [← hdl, List.pairwise_append] at hpw; exact hpw.1
      split_ifs with hr'nil
      · have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r₁ t =>
            have hcl : r₁.length < r.length := hc
            have hlen : r.length = 1 := by rw [← hdl, hr'nil]; simp
            have : 0 < r₁.length := List.length_pos_iff.mpr (isSSYT_head hQ.2.2.2).1
            omega
        subst hrest_nil
        exact ⟨trivial, by simp⟩
      · refine ⟨?_, fun s hs a ha => ?_⟩
        · cases rest with
          | nil => exact ⟨hr'nil, hpw'⟩
          | cons r₁ t =>
            have hcl : r₁.length < r.length := hc
            have hlen : r'.length + 1 = r.length := dropLastPair_length hne
            refine ⟨hr'nil, hpw', ⟨by omega, fun j hj => ?_⟩, hQ.2.2.2⟩
            have hrb := hQ.2.2.1.2 j hj
            rw [dropLastPair_getElem hne (by change j < r'.length; omega)]
            exact hrb
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨r, by simp, dropLastPair_fst_mem hne ha⟩
          · exact ⟨s, by simp [hs], ha⟩
    | succ k =>
      cases rest with
      | nil => exact absurd hc id
      | cons r₁ t =>
        obtain ⟨hssyt', hmem'⟩ := ih (isSSYT_tail hQ) hc
        simp only [removeLast]
        refine ⟨?_, fun s hs a ha => ?_⟩
        · cases hrem : removeLast k (r₁ :: t) with
          | nil => exact ⟨hQ.1, hQ.2.1⟩
          | cons r₁' t' =>
            rw [hrem] at hssyt'
            refine ⟨hQ.1, hQ.2.1, ?_, hssyt'⟩
            cases k with
            | zero =>
              simp only [removeLast] at hrem
              have hne1 := (isSSYT_head hQ.2.2.2).1
              have hdl1 := dropLastPair_spec hne1
              split_ifs at hrem with hnil
              · cases t with
                | nil => simp at hrem
                | cons r₂ t₂ =>
                  have hcl : r₂.length < r₁.length := hc
                  have hlen : r₁.length = 1 := by rw [← hdl1, hnil]; simp
                  have : 0 < r₂.length := List.length_pos_iff.mpr (isSSYT_head hQ.2.2.2.2.2.2).1
                  omega
              · injection hrem with hr1' _
                subst hr1'
                have hlen : (dropLastPair r₁).1.length + 1 = r₁.length := dropLastPair_length hne1
                refine ⟨by have := hQ.2.2.1.1; omega, fun j hj => ?_⟩
                have hrb := hQ.2.2.1.2 j (by omega)
                rw [dropLastPair_getElem hne1 hj]
                exact hrb
            | succ k' =>
              simp only [removeLast] at hrem
              injection hrem with hr1' _
              subst hr1'
              exact hQ.2.2.1
        · rcases List.mem_cons.mp hs with rfl | hs
          · exact ⟨s, by simp, ha⟩
          · obtain ⟨r₀, hr₀, ha₀⟩ := hmem' s hs a ha
            exact ⟨r₀, by simp [hr₀], ha₀⟩

theorem appendRow_removeLast {Q : List (List ℕ)} {k m : ℕ}
    (hQ : IsSSYT Q) (hc : IsCorner Q k) (hk : k < Q.length) (hm : rowLast Q[k] = m) :
    appendRow k m (removeLast k Q) = Q := by
  induction Q generalizing k with
  | nil => simp at hk
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hm
      simp only [removeLast]
      have hdl := dropLastPair_spec (isSSYT_head hQ).1
      rw [rowLast_eq_dropLastPair] at hm
      split_ifs with hnil
      · have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons r₁ t =>
            have hcl : r₁.length < r.length := hc
            have hlen : r.length = 1 := by rw [← hdl, hnil]; simp
            have : 0 < r₁.length := List.length_pos_iff.mpr (isSSYT_head hQ.2.2.2).1
            omega
        subst hrest_nil
        simp only [appendRow]
        rw [← hdl, hnil, hm]; simp
      · simp only [appendRow]
        rw [← hm, hdl]
    | succ k =>
      simp only [List.getElem_cons_succ] at hm
      simp only [removeLast, appendRow]
      congr 1
      exact ih (isSSYT_tail hQ) hc (by simp at hk; omega) hm

theorem removeLast_appendRow {Q : List (List ℕ)} {k m : ℕ}
    (hQ : IsSSYT Q) (hk : k ≤ Q.length) :
    removeLast k (appendRow k m Q) = Q := by
  induction Q generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst this
    simp [appendRow, removeLast, dropLastPair]
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [appendRow, removeLast, dropLastPair_append_singleton]
      simp [(isSSYT_head hQ).1]
    | succ k =>
      simp only [appendRow, removeLast]
      congr 1
      exact ih (isSSYT_tail hQ) (by simp at hk; omega)

theorem bump_row_le_length (x : ℕ) (P : List (List ℕ)) :
    (bump x P).2 ≤ P.length := by
  induction P generalizing x with
  | nil => simp [bump]
  | cons r rest ih =>
    simp only [bump]
    cases insertRow x r with
    | mk r' opt =>
      cases opt with
      | none => simp
      | some y => simp only [List.length_cons]; have := ih y; omega

theorem appendRow_ne_nil (k x : ℕ) (L : List (List ℕ)) : appendRow k x L ≠ [] := by
  cases k <;> cases L <;> simp [appendRow]

theorem appendRow_mem_x (k x : ℕ) (L : List (List ℕ)) (hk : k ≤ L.length) :
    ∃ s ∈ appendRow k x L, x ∈ s := by
  induction L generalizing k with
  | nil => cases k <;> simp [appendRow]
  | cons a b ih =>
    cases k with
    | zero => exact ⟨a ++ [x], by simp [appendRow], by simp⟩
    | succ k =>
      obtain ⟨s, hs, hxs⟩ := ih k (by simp at hk; omega)
      exact ⟨s, by simp [appendRow, hs], hxs⟩

theorem findFirstRow_appendRow (k x : ℕ) (L : List (List ℕ)) (hL : IsSSYT L)
    (hk : k ≤ L.length)
    (hlt : ∀ j (hj : j < k), ∀ a ∈ L[j]'(by omega), a < x) :
    findFirstRow x (appendRow k x L) = k := by
  induction L generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst this
    simp [appendRow, findFirstRow, rowLast]
  | cons a b ih =>
    cases k with
    | zero =>
      simp [appendRow, findFirstRow, rowLast_append_singleton]
    | succ k =>
      simp only [appendRow, findFirstRow]
      have hla : rowLast a < x :=
        hlt 0 (by omega) (rowLast a) (rowLast_mem (isSSYT_head hL).1)
      rw [if_neg (by omega)]
      rw [ih k (isSSYT_tail hL) (by simp at hk; omega) (fun j hj => hlt (j + 1) (by omega))]

theorem appendRow_getElem_lt {L : List (List ℕ)} {k x : ℕ} (hk : k < L.length) :
    ∃ hlen : (appendRow k x L).length = L.length,
    (appendRow k x L)[k]'(by omega) = L[k] ++ [x] ∧
    ∀ t (ht : t < L.length), t ≠ k → (appendRow k x L)[t]'(by omega) = L[t] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a b ih =>
    cases k with
    | zero =>
      refine ⟨by simp [appendRow], by simp [appendRow], fun t ht hne => ?_⟩
      cases t with
      | zero => exact absurd rfl hne
      | succ t => simp [appendRow]
    | succ k =>
      obtain ⟨h1, h2, h3⟩ := ih (by simp at hk; omega)
      refine ⟨by simp [appendRow, h1], by simp [appendRow, h2], fun t ht hne => ?_⟩
      cases t with
      | zero => simp [appendRow]
      | succ t =>
        simp only [appendRow, List.getElem_cons_succ]
        exact h3 t (by simp at ht; omega) (by omega)

theorem appendRow_isSSYT {Q : List (List ℕ)} {k i : ℕ}
    (hQ : IsSSYT Q) (hk : k ≤ Q.length)
    (hshape : ∀ hk' : k < Q.length, k = 0 ∨ Q[k].length < (Q[k - 1]'(by omega)).length)
    (hle : ∀ r ∈ Q, ∀ a ∈ r, a ≤ i)
    (hlt_above : ∀ j (hj : j < k), ∀ a ∈ Q[j]'(by omega), a < i) :
    IsSSYT (appendRow k i Q) ∧
    (∀ r ∈ appendRow k i Q, ∀ a ∈ r, a = i ∨ ∃ r₀ ∈ Q, a ∈ r₀) := by
  induction Q generalizing k with
  | nil =>
    have : k = 0 := by simp at hk; omega
    subst this
    simp [appendRow, IsSSYT]
  | cons r rest ih =>
    cases k with
    | zero =>
      simp only [appendRow]
      have hpw' : (r ++ [i]).Pairwise (· ≤ ·) := by
        rw [List.pairwise_append]
        exact ⟨(isSSYT_head hQ).2, by simp, fun a ha _ hb => by
          simp at hb; subst hb; exact hle r (by simp) a ha⟩
      refine ⟨?_, fun s hs a ha => ?_⟩
      · cases rest with
        | nil => exact ⟨by simp, hpw'⟩
        | cons r₁ t =>
          refine ⟨by simp, hpw', ⟨by have := hQ.2.2.1.1; simp; omega, fun j hj => ?_⟩, hQ.2.2.2⟩
          rw [List.getElem_append_left (by have := hQ.2.2.1.1; omega)]
          exact hQ.2.2.1.2 j hj
      · rcases List.mem_cons.mp hs with rfl | hs
        · rcases List.mem_append.mp ha with ha | ha
          · exact Or.inr ⟨r, by simp, ha⟩
          · simp at ha; exact Or.inl ha
        · exact Or.inr ⟨s, by simp [hs], ha⟩
    | succ k =>
      simp only [appendRow]
      have hshape' : ∀ hk' : k < rest.length, k = 0 ∨ rest[k].length < (rest[k - 1]'(by omega)).length := by
        intro hk'
        cases k with
        | zero => exact Or.inl rfl
        | succ k' =>
          have := hshape (by simp; omega)
          rcases this with h0 | hlt
          · omega
          · exact Or.inr hlt
      obtain ⟨hssyt', hmem'⟩ := ih (isSSYT_tail hQ) (by simp at hk; omega) hshape'
        (fun s hs => hle s (List.mem_cons_of_mem r hs))
        (fun j hj => hlt_above (j + 1) (by omega))
      refine ⟨?_, fun s hs a ha => ?_⟩
      · cases k with
        | zero =>
          cases rest with
          | nil =>
            simp only [appendRow]
            refine ⟨hQ.1, hQ.2, ⟨by have := List.length_pos_iff.mpr hQ.1; simp; omega, fun j hj => ?_⟩,
              by simp [IsSSYT]⟩
            have : j = 0 := by simp at hj; omega
            subst this
            simp only [List.getElem_singleton]
            exact hlt_above 0 (by omega) _ (List.getElem_mem (List.length_pos_iff.mpr hQ.1))
          | cons r₁ t =>
            simp only [appendRow]
            have hlt_len : r₁.length < r.length := by
              have := hshape (by simp)
              rcases this with h0 | hlt
              · omega
              · exact hlt
            refine ⟨hQ.1, hQ.2.1, ⟨by simp; omega, fun j hj => ?_⟩, hssyt'⟩
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hjl : j < r₁.length
            · rw [List.getElem_append_left hjl]
              exact hQ.2.2.1.2 j hjl
            · have : j = r₁.length := by omega
              subst this
              rw [List.getElem_append_right le_rfl]
              simp only [Nat.sub_self, List.getElem_singleton]
              have hmem0 : r[r₁.length]'(by omega) ∈ (r :: r₁ :: t)[0]'(by simp) := by
                simp only [List.getElem_cons_zero]
                exact List.getElem_mem (by omega)
              exact hlt_above 0 (by omega) _ hmem0
        | succ k' =>
          cases rest with
          | nil => simp at hk
          | cons r₁ t =>
            simp only [appendRow]
            exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hssyt'⟩
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact Or.inr ⟨s, by simp, ha⟩
        · rcases hmem' s hs a ha with rfl | ⟨r₀, hr₀, ha₀⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨r₀, by simp [hr₀], ha₀⟩

theorem totalSize_bump (x : ℕ) (P : List (List ℕ)) :
    ((bump x P).1.map List.length).sum = (P.map List.length).sum + 1 := by
  induction P generalizing x with
  | nil => simp [bump]
  | cons r rest ih =>
    simp only [bump]
    cases hb : insertRow x r with
    | mk r' opt =>
      have hr' : r' = (insertRow x r).1 := by rw [hb]
      have hopt : opt = (insertRow x r).2 := by rw [hb]
      cases opt with
      | none =>
        simp only [List.map_cons, List.sum_cons]
        rw [hr', insertRow_length_none hopt.symm]; omega
      | some y =>
        simp only [List.map_cons, List.sum_cons]
        rw [hr', insertRow_length_some hopt.symm, ih y]; omega

theorem totalSize_unbump {P : List (List ℕ)} {k : ℕ} (hP : IsSSYT P) (hc : IsCorner P k) :
    ((unbump k P).1.map List.length).sum + 1 = (P.map List.length).sum := by
  have h1 : (bump (unbump k P).2 (unbump k P).1).1 = P := congrArg Prod.fst (unbump_spec hP hc).2.1
  have hsz := totalSize_bump (unbump k P).2 (unbump k P).1
  rw [h1] at hsz
  omega

def rskInsert (PQ : List (List ℕ) × List (List ℕ)) (p : ℕ × ℕ) :
    List (List ℕ) × List (List ℕ) :=
  let res := bump p.2 PQ.1
  (res.1, appendRow res.2 p.1 PQ.2)

def rskList : List (ℕ × ℕ) → List (List ℕ) × List (List ℕ)
  | [] => ([], [])
  | w => w.foldl rskInsert ([], [])

theorem rskList_nil : rskList [] = ([], []) := rfl

theorem rskList_append_singleton (w : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    rskList (w ++ [p]) = rskInsert (rskList w) p := by
  cases w with
  | nil => simp [rskList]
  | cons a t => simp [rskList]

def rskStepInv (P Q : List (List ℕ)) : List (List ℕ) × List (List ℕ) × ℕ × ℕ :=
  let i := maxEntry Q
  let r := minMaxRow Q
  let res := unbump r P
  (res.1, removeLast r Q, i, res.2)

def rskInv : ℕ → List (List ℕ) → List (List ℕ) → List (ℕ × ℕ)
  | 0, _, _ => []
  | m + 1, P, Q =>
      let step := rskStepInv P Q
      rskInv m step.1 step.2.1 ++ [(step.2.2.1, step.2.2.2)]

theorem rskList_invariants (w : List (ℕ × ℕ)) (hw : w.Pairwise lexLe) :
    let PQ := rskList w
    IsSSYT PQ.1 ∧
    IsSSYT PQ.2 ∧
    SameShape PQ.1 PQ.2 ∧
    (PQ.1.map List.length).sum = w.length ∧
    (∀ r ∈ PQ.1, ∀ a ∈ r, ∃ p ∈ w, p.2 = a) ∧
    (∀ r ∈ PQ.2, ∀ a ∈ r, ∃ p ∈ w, p.1 = a) ∧
    (∀ p ∈ w, ∀ j, lexLe p (p.1, j) → True) ∧
    (∀ i, ∀ (r_idx : ℕ) (hr : r_idx < PQ.2.length),
      i ∈ PQ.2[r_idx] →
      ∀ j, (∀ p ∈ w, lexLe p (i, j)) →
        (bump j PQ.1).2 ≤ r_idx) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [rskList, IsSSYT, SameShape]
  | append_singleton w p ih =>
    have hw_pair := List.pairwise_append.mp hw
    have hw_w := hw_pair.1
    have hw_last : ∀ q ∈ w, lexLe q p := fun q hq => hw_pair.2.2 q hq p (by simp)
    obtain ⟨hP, hQ, hs, hsz, hmemP, hmemQ, _, hrow_bound⟩ := ih hw_w
    rw [rskList_append_singleton]
    dsimp only [rskInsert]
    set P := (rskList w).1
    set Q := (rskList w).2
    set r := (bump p.2 P).2
    set P' := (bump p.2 P).1
    set Q' := appendRow r p.1 Q
    have hP' : IsSSYT P' := bump_isSSYT hP p.2
    have hs' : SameShape P' Q' := bump_shape_appendRow hs
    have hsz' : (P'.map List.length).sum = w.length + 1 := by
      rw [totalSize_bump, hsz]
    have hQlen : P.length = Q.length := by
      have := congrArg List.length hs; simp at this; exact this
    have hr_le : r ≤ Q.length := by rw [← hQlen]; exact bump_row_le_length p.2 P
    have hshape_lt : ∀ hr' : r < Q.length, r = 0 ∨ Q[r].length < (Q[r - 1]'(by omega)).length := by
      intro hr'
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · exact Or.inl hr0
      · right
        have hlenP' := isSSYT_lengths_pairwise hP'
        rw [hs'] at hlenP'
        obtain ⟨hlQ', hget_r, hget_ne⟩ := appendRow_getElem_lt (x := p.1) hr'
        rw [List.pairwise_iff_getElem] at hlenP'
        have hge := hlenP' (r - 1) r (by simp [Q', hlQ']; omega) (by simp [Q', hlQ']; omega) (by omega)
        simp only [List.getElem_map] at hge
        have h1 := hget_ne (r - 1) (by omega) (by omega)
        simp only [Q', h1, hget_r, List.length_append, List.length_singleton] at hge
        omega
    have hleQ : ∀ s ∈ Q, ∀ a ∈ s, a ≤ p.1 := by
      intro s hs a ha
      obtain ⟨q, hq, rfl⟩ := hmemQ s hs a ha
      rcases hw_last q hq with h | ⟨h, _⟩ <;> omega
    have hlt_above : ∀ j (hj : j < r), ∀ a ∈ Q[j]'(by omega), a < p.1 := by
      intro j hj a ha
      have hle_a := hleQ Q[j] (List.getElem_mem (by omega)) a ha
      by_contra hge_a
      have ha_eq : a = p.1 := by omega
      subst ha_eq
      have hrb := hrow_bound p.1 j (by omega) ha p.2 hw_last
      omega
    obtain ⟨hQ', hmemQ'⟩ := appendRow_isSSYT hQ hr_le hshape_lt hleQ hlt_above
    refine ⟨hP', hQ', hs', by simpa using hsz', ?_, ?_, fun _ _ _ _ => trivial, ?_⟩
    · intro s hs a ha
      rcases bump_mem s hs a ha with rfl | ⟨r₀, hr₀, ha₀⟩
      · exact ⟨p, by simp, rfl⟩
      · obtain ⟨q, hq, hqa⟩ := hmemP r₀ hr₀ a ha₀
        exact ⟨q, by simp [hq], hqa⟩
    · intro s hs a ha
      rcases hmemQ' s hs a ha with rfl | ⟨r₀, hr₀, ha₀⟩
      · exact ⟨p, by simp, rfl⟩
      · obtain ⟨q, hq, hqa⟩ := hmemQ r₀ hr₀ a ha₀
        exact ⟨q, by simp [hq], hqa⟩
    · intro i r_idx hr_idx hi_mem j hlex_j
      have hlex_p : lexLe p (i, j) := hlex_j p (by simp)
      have hpi : p.1 ≤ i := by rcases hlex_p with h | ⟨h, _⟩ <;> omega
      by_cases hpi_eq : p.1 = i
      · subst hpi_eq
        have hpj : p.2 ≤ j := by rcases hlex_p with h | ⟨_, h⟩ <;> omega
        have hmono : (bump j P').2 ≤ r := bump_le_mono hP hpj
        by_cases hlt_r : r_idx < r
        · exfalso
          have hQ'_eq : Q'[r_idx] = Q[r_idx]'(by omega) := by
            have : ∀ (L : List (List ℕ)) (k x t : ℕ) (ht : t < k) (hk : k ≤ L.length),
                (appendRow k x L)[t]'(by
                  have : L.length ≤ (appendRow k x L).length := by
                    clear ht hk
                    induction L generalizing k with
                    | nil => cases k <;> simp [appendRow]
                    | cons a b ihL => cases k with | zero => simp [appendRow] | succ k => simp [appendRow]; exact ihL k
                  omega) = L[t]'(by omega) := by
              intro L k x t ht hk
              induction L generalizing k t with
              | nil => simp at hk; omega
              | cons a b ihL =>
                cases k with
                | zero => omega
                | succ k =>
                  cases t with
                  | zero => simp [appendRow]
                  | succ t => simp [appendRow]; exact ihL k t (by omega) (by simp at hk; omega)
            exact this Q r p.1 r_idx hlt_r hr_le
          rw [hQ'_eq] at hi_mem
          have := hlt_above r_idx hlt_r p.1 hi_mem
          omega
        · omega
      · exfalso
        have hlt_i : p.1 < i := by omega
        rcases hmemQ' Q'[r_idx] (List.getElem_mem hr_idx) i hi_mem with h | ⟨r₀, hr₀, hi₀⟩
        · omega
        · have := hleQ r₀ hr₀ i hi₀
          omega

theorem rskStepInv_rskInsert (w : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (hw : (w ++ [p]).Pairwise lexLe) :
    let PQ := rskList w
    rskStepInv (rskInsert PQ p).1 (rskInsert PQ p).2 = (PQ.1, PQ.2, p.1, p.2) := by
  have hw_pair := List.pairwise_append.mp hw
  have hw_w := hw_pair.1
  have hw_last : ∀ q ∈ w, lexLe q p := fun q hq => hw_pair.2.2 q hq p (by simp)
  obtain ⟨hP, hQ, hs, _, _, hmemQ, _, hrow_bound⟩ := rskList_invariants w hw_w
  dsimp only [rskInsert, rskStepInv]
  set P := (rskList w).1
  set Q := (rskList w).2
  set r := (bump p.2 P).2
  set P' := (bump p.2 P).1
  set Q' := appendRow r p.1 Q
  have hQlen : P.length = Q.length := by
    have := congrArg List.length hs; simp at this; exact this
  have hr_le : r ≤ Q.length := by rw [← hQlen]; exact bump_row_le_length p.2 P
  have hleQ : ∀ s ∈ Q, ∀ a ∈ s, a ≤ p.1 := by
    intro s hs a ha
    obtain ⟨q, hq, rfl⟩ := hmemQ s hs a ha
    rcases hw_last q hq with h | ⟨h, _⟩ <;> omega
  have hlt_above : ∀ j (hj : j < r), ∀ a ∈ Q[j]'(by omega), a < p.1 := by
    intro j hj a ha
    have hle_a := hleQ Q[j] (List.getElem_mem (by omega)) a ha
    by_contra hge_a
    have ha_eq : a = p.1 := by omega
    subst ha_eq
    have hrb := hrow_bound p.1 j (by omega) ha p.2 hw_last
    omega
  have hmax : maxEntry Q' = p.1 := by
    have hinv := rskList_invariants (w ++ [p]) hw
    rw [rskList_append_singleton] at hinv
    apply le_antisymm
    · obtain ⟨s, hs', hms⟩ := maxEntry_mem hinv.2.1 (appendRow_ne_nil r p.1 Q)
      have hmem_m : maxEntry Q' ∈ s := hms ▸ rowLast_mem (isSSYT_mem hinv.2.1 s hs').1
      obtain ⟨q, hq, hq1⟩ := hinv.2.2.2.2.2.1 s hs' (maxEntry Q') hmem_m
      rcases List.mem_append.mp hq with hq | hq
      · rcases hw_last q hq with h | ⟨h, _⟩ <;> omega
      · simp at hq; rw [hq] at hq1; omega
    · obtain ⟨s, hs', hps⟩ := appendRow_mem_x r p.1 Q hr_le
      exact le_maxEntry hinv.2.1 s hs' p.1 hps
  have hmin : minMaxRow Q' = r := by
    unfold minMaxRow
    rw [hmax]
    exact findFirstRow_appendRow r p.1 Q hQ hr_le hlt_above
  rw [hmax, hmin]
  rw [unbump_bump hP p.2, removeLast_appendRow hQ hr_le]

theorem rskInv_rskList (w : List (ℕ × ℕ)) (hw : w.Pairwise lexLe) :
    rskInv w.length (rskList w).1 (rskList w).2 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w p ih =>
    have hw_w := (List.pairwise_append.mp hw).1
    rw [List.length_append, List.length_singleton, rskList_append_singleton]
    simp only [rskInv]
    rw [rskStepInv_rskInsert w p hw]
    dsimp only
    rw [ih hw_w]

theorem rskStepInv_props {P Q : List (List ℕ)} {m : ℕ}
    (hP : IsSSYT P) (hQ : IsSSYT Q) (hs : SameShape P Q)
    (hsz : (P.map List.length).sum = m + 1) :
    let step := rskStepInv P Q
    IsSSYT step.1 ∧
    IsSSYT step.2.1 ∧
    SameShape step.1 step.2.1 ∧
    (step.1.map List.length).sum = m ∧
    bump step.2.2.2 step.1 = (P, minMaxRow Q) ∧
    appendRow (minMaxRow Q) step.2.2.1 step.2.1 = Q ∧
    (∀ r ∈ step.1, ∀ a ∈ r, ∃ r₀ ∈ P, a ∈ r₀) ∧
    (∃ r₀ ∈ P, step.2.2.2 ∈ r₀) ∧
    (∀ r ∈ step.2.1, ∀ a ∈ r, ∃ r₀ ∈ Q, a ∈ r₀) ∧
    (∃ r₀ ∈ Q, step.2.2.1 ∈ r₀) := by
  have hPne : P ≠ [] := by
    intro h; rw [h] at hsz; simp at hsz
  have hQne : Q ≠ [] := by
    intro h; rw [h] at hs; cases P with | nil => exact hPne rfl | cons _ _ => simp [SameShape] at hs
  obtain ⟨hcQ, hkQ, hrlQ, _⟩ :=
    findFirstRow_spec hQ (le_maxEntry hQ) (maxEntry_mem hQ hQne)
  have hcP : IsCorner P (minMaxRow Q) := (sameShape_isCorner hs (minMaxRow Q)).mpr hcQ
  obtain ⟨hP1, hbump1, hmemP1, hj_mem⟩ := unbump_spec hP hcP
  obtain ⟨hQ1, hmemQ1⟩ := removeLast_isSSYT hQ hcQ
  have hs1 : SameShape (unbump (minMaxRow Q) P).1 (removeLast (minMaxRow Q) Q) :=
    unbump_shape_removeLast hs hP hQ hcQ
  have hsz1 : ((unbump (minMaxRow Q) P).1.map List.length).sum = m := by
    have := totalSize_unbump hP hcP; omega
  have happ : appendRow (minMaxRow Q) (maxEntry Q) (removeLast (minMaxRow Q) Q) = Q :=
    appendRow_removeLast hQ hcQ hkQ hrlQ
  have hi_mem : ∃ r₀ ∈ Q, maxEntry Q ∈ r₀ := by
    obtain ⟨r₀, hr₀, hmax⟩ := maxEntry_mem hQ hQne
    exact ⟨r₀, hr₀, hmax ▸ rowLast_mem (isSSYT_mem hQ r₀ hr₀).1⟩
  exact ⟨hP1, hQ1, hs1, hsz1, hbump1, happ, hmemP1, hj_mem, hmemQ1, hi_mem⟩

theorem minMaxRow_removeLast_ge {Q : List (List ℕ)} (hQ : IsSSYT Q) (hQne : Q ≠ [])
    (heq : maxEntry (removeLast (minMaxRow Q) Q) = maxEntry Q) :
    minMaxRow Q ≤ minMaxRow (removeLast (minMaxRow Q) Q) := by
  obtain ⟨_, hkQ, _, hltQ⟩ :=
    findFirstRow_spec hQ (le_maxEntry hQ) (maxEntry_mem hQ hQne)
  unfold minMaxRow at *
  rw [heq]
  have hgen : ∀ (L : List (List ℕ)) (r : ℕ) (hr : r < L.length),
      (∀ i (hi : i < r), rowLast (L[i]'(by omega)) < maxEntry Q) →
      r ≤ findFirstRow (maxEntry Q) (removeLast r L) := by
    intro L r
    induction L generalizing r with
    | nil => intro hr; simp at hr
    | cons a b ihL =>
      intro hr hlt
      cases r with
      | zero => omega
      | succ r =>
        simp only [removeLast, findFirstRow]
        have hla : rowLast a < maxEntry Q := hlt 0 (by omega)
        rw [if_neg (by omega)]
        have := ihL r (by simp at hr; omega) (fun i hi => hlt (i + 1) (by omega))
        omega
  exact hgen Q (findFirstRow (maxEntry Q) Q) hkQ hltQ

theorem rskInv_props : ∀ (m : ℕ) (P Q : List (List ℕ)),
    IsSSYT P → IsSSYT Q → SameShape P Q → (P.map List.length).sum = m →
    (rskInv m P Q).length = m ∧
    (rskInv m P Q).Pairwise lexLe ∧
    rskList (rskInv m P Q) = (P, Q) ∧
    (∀ p ∈ rskInv m P Q, (∃ r₀ ∈ Q, p.1 ∈ r₀) ∧ (∃ r₀ ∈ P, p.2 ∈ r₀)) := by
  intro m
  induction m with
  | zero =>
    intro P Q hP hQ hs hsz
    have hPnil : P = [] := by
      cases P with
      | nil => rfl
      | cons r rest =>
        simp only [List.map_cons, List.sum_cons] at hsz
        have : 0 < r.length := List.length_pos_iff.mpr (isSSYT_head hP).1
        omega
    have hQnil : Q = [] := by
      rw [hPnil] at hs
      cases Q with | nil => rfl | cons _ _ => simp [SameShape] at hs
    subst hPnil; subst hQnil
    simp [rskInv, rskList]
  | succ m ih =>
    intro P Q hP hQ hs hsz
    obtain ⟨hP1, hQ1, hs1, hsz1, hbump1, happ1, hmemP1, hj_mem, hmemQ1, hi_mem⟩ :=
      rskStepInv_props hP hQ hs hsz
    set step := rskStepInv P Q
    set P1 := step.1
    set Q1 := step.2.1
    set i2 := step.2.2.1
    set j2 := step.2.2.2
    obtain ⟨hlen1, hpw1, hrsk1, hmem1⟩ := ih P1 Q1 hP1 hQ1 hs1 hsz1
    simp only [rskInv]
    refine ⟨by simp only [List.length_append, List.length_singleton]; exact congrArg (· + 1) hlen1, ?_, ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hpw1, by simp, fun q hq x hx => ?_⟩
      simp at hx; subst hx
      cases m with
      | zero =>
        simp [rskInv] at hq
      | succ m' =>
        obtain ⟨hP0, hQ0, hs0, hsz0, hbump0, happ0, _, _, _, _⟩ :=
          rskStepInv_props hP1 hQ1 hs1 hsz1
        set step0 := rskStepInv P1 Q1
        set i1 := step0.2.2.1
        set j1 := step0.2.2.2
        have hq_le_last : lexLe q (i1, j1) := by
          simp only [rskInv] at hq hpw1
          rcases List.mem_append.mp hq with hq' | hq'
          · exact (List.pairwise_append.mp hpw1).2.2 q hq' (i1, j1) (by simp [i1, j1, step0])
          · simp at hq'; rw [hq']; exact lexLe_refl _
        have hlast_le : lexLe (i1, j1) (i2, j2) := by
          have hQ1ne : Q1 ≠ [] := by
            intro h
            have hP1len : P1.length = 0 := by
              have := congrArg List.length hs1; rw [h] at this; simpa using this
            have hP1nil : P1 = [] := List.eq_nil_of_length_eq_zero hP1len
            rw [hP1nil] at hsz1; simp at hsz1
          have hi1_le_i2 : i1 ≤ i2 := by
            obtain ⟨r₀, hr₀, hmax1⟩ := maxEntry_mem hQ1 hQ1ne
            have hmem_i1 : maxEntry Q1 ∈ r₀ := hmax1 ▸ rowLast_mem (isSSYT_mem hQ1 r₀ hr₀).1
            obtain ⟨r₁, hr₁, hi1_in_Q⟩ := hmemQ1 r₀ hr₀ (maxEntry Q1) hmem_i1
            exact le_maxEntry hQ r₁ hr₁ (maxEntry Q1) hi1_in_Q
          rcases lt_or_eq_of_le hi1_le_i2 with hlt | heq
          · exact Or.inl hlt
          · refine Or.inr ⟨heq, ?_⟩
            have hQne : Q ≠ [] := by
              intro h
              have hPlen : P.length = 0 := by
                have := congrArg List.length hs; rw [h] at this; simpa using this
              have hPnil : P = [] := List.eq_nil_of_length_eq_zero hPlen
              rw [hPnil] at hsz; simp at hsz
            have hr_le : minMaxRow Q ≤ minMaxRow Q1 :=
              minMaxRow_removeLast_ge hQ hQne heq
            by_contra hgt
            have hlt_j : j2 < j1 := by omega
            have hmono := bump_lt_mono (T := step0.1) hlt_j
            rw [hbump0] at hmono
            simp only at hmono
            rw [hbump1] at hmono
            simp only at hmono
            omega
        exact lexLe_trans hq_le_last hlast_le
    · rw [rskList_append_singleton, hrsk1]
      dsimp only [rskInsert]
      rw [hbump1]
      exact Prod.ext rfl happ1
    · intro q hq
      rcases List.mem_append.mp hq with hq' | hq'
      · obtain ⟨⟨r1, hr1, hq1⟩, ⟨r2, hr2, hq2⟩⟩ := hmem1 q hq'
        exact ⟨hmemQ1 r1 hr1 q.1 hq1, hmemP1 r2 hr2 q.2 hq2⟩
      · simp at hq'; subst hq'
        exact ⟨hi_mem, hj_mem⟩

/-! ### Section 7: Same-Shape Pairs and Equivalence with Mathlib SSYTs -/

def SameShapePair (n : ℕ) : Type :=
  {PQ : List (List ℕ) × List (List ℕ) //
    IsSSYT PQ.1 ∧ IsSSYT PQ.2 ∧
    SameShape PQ.1 PQ.2 ∧
    (PQ.1.map List.length).sum = n ∧
    (∀ r ∈ PQ.1, ∀ a ∈ r, a < n) ∧
    (∀ r ∈ PQ.2, ∀ a ∈ r, a < n)}

def biwordEquivSameShapePair (n : ℕ) : Biword n ≃ SameShapePair n where
  toFun w := by
    have h := rskList_invariants w.1 w.2.2.1
    refine ⟨rskList w.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans w.2.1, ?_, ?_⟩
    · intro r hr a ha
      obtain ⟨p, hp, rfl⟩ := h.2.2.2.2.1 r hr a ha
      exact (w.2.2.2 p hp).2
    · intro r hr a ha
      obtain ⟨p, hp, rfl⟩ := h.2.2.2.2.2.1 r hr a ha
      exact (w.2.2.2 p hp).1
  invFun PQ := by
    have h := rskInv_props n PQ.1.1 PQ.1.2 PQ.2.1 PQ.2.2.1 PQ.2.2.2.1 PQ.2.2.2.2.1
    refine ⟨rskInv n PQ.1.1 PQ.1.2, h.1, h.2.1, ?_⟩
    intro p hp
    obtain ⟨⟨r1, hr1, hp1⟩, ⟨r2, hr2, hp2⟩⟩ := h.2.2.2 p hp
    exact ⟨PQ.2.2.2.2.2.2 r1 hr1 p.1 hp1, PQ.2.2.2.2.2.1 r2 hr2 p.2 hp2⟩
  left_inv w := by
    apply Subtype.ext
    simpa [w.2.1] using rskInv_rskList w.1 w.2.2.1
  right_inv PQ := by
    apply Subtype.ext
    exact (rskInv_props n PQ.1.1 PQ.1.2 PQ.2.1 PQ.2.2.1 PQ.2.2.2.1 PQ.2.2.2.2.1).2.2.1

def RowTab (n : ℕ) (w : List ℕ) : Type :=
  {T : List (List ℕ) // IsSSYT T ∧ T.map List.length = w ∧ ∀ r ∈ T, ∀ a ∈ r, a < n}

theorem eq_of_perm_pairwise_ge {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·)) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a s ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq (by simp)
    | cons b t =>
      have ha : a ∈ b :: t := hp.subset (by simp)
      have hb : b ∈ a :: s := hp.symm.subset (by simp)
      have hab : a ≥ b := by
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact le_rfl
        · exact (List.pairwise_cons.mp h1).1 b hb'
      have hba : b ≥ a := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact le_rfl
        · exact (List.pairwise_cons.mp h2).1 a ha'
      have heq : a = b := le_antisymm hba hab
      subst heq
      congr 1
      exact ih (hp.cons_inv) (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2

theorem sort_of_pairwise_ge {w : List ℕ} (hw : w.Pairwise (· ≥ ·)) :
    (Multiset.ofList w).sort (· ≥ ·) = w := by
  apply eq_of_perm_pairwise_ge
  · exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (Multiset.ofList w) (· ≥ ·))
  · exact Multiset.pairwise_sort (Multiset.ofList w) (· ≥ ·)
  · exact hw

def sameShapePairEquivSigma (n : ℕ) :
    SameShapePair n ≃ Σ p : Nat.Partition n, RowTab n (p.parts.sort (· ≥ ·)) × RowTab n (p.parts.sort (· ≥ ·)) where
  toFun PQ :=
    let w := PQ.1.1.map List.length
    let hw : w.Pairwise (· ≥ ·) := isSSYT_lengths_pairwise PQ.2.1
    let p : Nat.Partition n :=
      { parts := Multiset.ofList w
        parts_pos := fun {x} hx => by
          rw [Multiset.mem_coe, List.mem_map] at hx
          obtain ⟨r, hr, rfl⟩ := hx
          exact List.length_pos_iff.mpr (isSSYT_mem PQ.2.1 r hr).1
        parts_sum := by simpa [w] using PQ.2.2.2.2.1 }
    have hsort : p.parts.sort (· ≥ ·) = w := sort_of_pairwise_ge hw
    ⟨p,
      ⟨PQ.1.1, PQ.2.1, hsort.symm, PQ.2.2.2.2.2.1⟩,
      ⟨PQ.1.2, PQ.2.2.1, PQ.2.2.2.1.symm.trans hsort.symm, PQ.2.2.2.2.2.2⟩⟩
  invFun x :=
    ⟨(x.2.1.1, x.2.2.1),
      x.2.1.2.1,
      x.2.2.2.1,
      x.2.1.2.2.1.trans x.2.2.2.2.1.symm,
      by
        rw [x.2.1.2.2.1]
        have hperm : (x.1.parts.sort (· ≥ ·)).sum = x.1.parts.sum := by
          rw [← Multiset.sum_coe, Multiset.sort_eq]
        exact hperm.trans x.1.parts_sum,
      x.2.1.2.2.2,
      x.2.2.2.2.2⟩
  left_inv PQ := by
    apply Subtype.ext; rfl
  right_inv x := by
    rcases x with ⟨p, ⟨P, hP⟩, ⟨Q, hQ⟩⟩
    dsimp only
    have hp : ({ parts := Multiset.ofList (P.map List.length)
                 parts_pos := fun {a} ha => by
                   rw [Multiset.mem_coe, List.mem_map] at ha
                   obtain ⟨r, hr, rfl⟩ := ha
                   exact List.length_pos_iff.mpr (isSSYT_mem hP.1 r hr).1
                 parts_sum := by
                   rw [Multiset.sum_coe, hP.2.1]
                   have hperm : (p.parts.sort (· ≥ ·)).sum = p.parts.sum := by
                     rw [← Multiset.sum_coe, Multiset.sort_eq]
                   exact hperm.trans p.parts_sum } : Nat.Partition n) = p := by
      ext
      simp only [hP.2.1, Multiset.sort_eq]
    have hpair : ∀ (p' : Nat.Partition n) (hp' : p' = p)
        (a1 : RowTab n (p'.parts.sort (· ≥ ·))) (a2 : RowTab n (p'.parts.sort (· ≥ ·))),
        a1.1 = P → a2.1 = Q →
        (⟨p', (a1, a2)⟩ : Σ q : Nat.Partition n,
          RowTab n (q.parts.sort (· ≥ ·)) × RowTab n (q.parts.sort (· ≥ ·))) =
        ⟨p, (⟨P, hP⟩, ⟨Q, hQ⟩)⟩ := by
      rintro _ rfl ⟨_, _⟩ ⟨_, _⟩ rfl rfl
      rfl
    exact hpair _ hp _ _ rfl rfl

theorem rowTab_col_strict {T : List (List ℕ)} (hT : IsSSYT T) :
    ∀ {i1 i2 j : ℕ} (hi : i1 < i2) (hi2 : i2 < T.length) (hj : j < T[i2].length),
      (T[i1]'(by omega))[j]'(by
        have hlen := isSSYT_lengths_pairwise hT
        rw [List.pairwise_iff_getElem] at hlen
        have := hlen i1 i2 (by simp; omega) (by simp; omega) hi
        simp only [List.getElem_map] at this
        omega) < T[i2][j] := by
  induction T with
  | nil => intro i1 i2 j _ hi2; simp at hi2
  | cons r rest ih =>
    intro i1 i2 j hi hi2 hj
    cases rest with
    | nil => simp at hi2; omega
    | cons r₁ t =>
      cases i1 with
      | zero =>
        cases i2 with
        | zero => omega
        | succ i2' =>
          cases i2' with
          | zero => exact hT.2.2.1.2 j hj
          | succ i2'' =>
            have h1 := ih hT.2.2.2 (i1 := 0) (i2 := i2'' + 1) (j := j) (by omega)
              (by simp at hi2 ⊢; omega) hj
            have h0 := hT.2.2.1.2 j (by
              have hlen := isSSYT_lengths_pairwise hT.2.2.2
              rw [List.pairwise_iff_getElem] at hlen
              have := hlen 0 (i2'' + 1) (by simp) (by simp at hi2 ⊢; omega) (by omega)
              simp only [List.getElem_map, List.getElem_cons_zero] at this
              have hj' : j < ((r₁ :: t)[i2'' + 1]'(by simp at hi2 ⊢; omega)).length := hj
              omega)
            exact lt_trans h0 h1
      | succ i1' =>
        cases i2 with
        | zero => omega
        | succ i2' =>
          exact ih hT.2.2.2 (by omega) (by simp at hi2 ⊢; omega) hj

theorem isSSYT_of_getElem : ∀ (T : List (List ℕ)),
    (∀ i (hi : i < T.length), T[i] ≠ []) →
    (∀ i (hi : i < T.length), T[i].Pairwise (· ≤ ·)) →
    (hlen : ∀ i (hi : i + 1 < T.length), T[i + 1].length ≤ T[i].length) →
    (∀ i (hi : i + 1 < T.length) j (hj : j < T[i + 1].length),
      (T[i]'(by omega))[j]'(by have := hlen i hi; omega) < T[i + 1][j]) →
    IsSSYT T
  | [], _, _, _, _ => trivial
  | [r], hne, hpw, _, _ => ⟨hne 0 (by simp), hpw 0 (by simp)⟩
  | r₁ :: r₂ :: rest, hne, hpw, hlen, hcol =>
      ⟨hne 0 (by simp), hpw 0 (by simp),
        ⟨hlen 0 (by simp), fun j hj => hcol 0 (by simp) j hj⟩,
        isSSYT_of_getElem (r₂ :: rest)
          (fun i hi => hne (i + 1) (by simp at hi ⊢; omega))
          (fun i hi => hpw (i + 1) (by simp at hi ⊢; omega))
          (fun i hi => hlen (i + 1) (by simp at hi ⊢; omega))
          (fun i hi j hj => hcol (i + 1) (by simp at hi ⊢; omega) j hj)⟩

open OMA.S_oeis_a054688 (toDiagram) in
def rowTabEquivSSYT {n : ℕ} (p : Nat.Partition n) :
    RowTab n (p.parts.sort (· ≥ ·)) ≃
      {T : SemistandardYoungTableau (toDiagram p) //
        ∀ c ∈ toDiagram p, T c.1 c.2 < n} where
  toFun R :=
    have hlen : R.1.length = (p.parts.sort (· ≥ ·)).length := by
      have := congrArg List.length R.2.2.1; simpa using this
    have hgetlen : ∀ (i : ℕ) (hi : i < R.1.length), R.1[i].length = (p.parts.sort (· ≥ ·))[i]'(by omega) := by
      intro i hi
      have h1 : (R.1.map List.length)[i]'(by simp; omega) = (p.parts.sort (· ≥ ·))[i]'(by omega) := by
        simp only [R.2.2.1]
      simpa using h1
    ⟨{ entry := fun i j =>
        if hi : i < R.1.length then
          if hj : j < R.1[i].length then R.1[i][j] else 0
        else 0
       row_weak' := fun {i j1 j2} hj hcell => by
        rw [toDiagram, YoungDiagram.mem_ofRowLens] at hcell
        obtain ⟨hiw, hjw⟩ := hcell
        have hi : i < R.1.length := by omega
        have hj2 : j2 < R.1[i].length := by rw [hgetlen i hi]; exact hjw
        have hj1 : j1 < R.1[i].length := by omega
        simp only [dif_pos hi, dif_pos hj1, dif_pos hj2]
        have hpw := (isSSYT_mem R.2.1 R.1[i] (List.getElem_mem hi)).2
        rw [List.pairwise_iff_getElem] at hpw
        exact hpw j1 j2 hj1 hj2 hj
       col_strict' := fun {i1 i2 j} hi hcell => by
        rw [toDiagram, YoungDiagram.mem_ofRowLens] at hcell
        obtain ⟨hi2w, hjw⟩ := hcell
        have hi2 : i2 < R.1.length := by omega
        have hi1 : i1 < R.1.length := by omega
        have hj2 : j < R.1[i2].length := by rw [hgetlen i2 hi2]; exact hjw
        have hj1 : j < R.1[i1].length := by
          have hpw := isSSYT_lengths_pairwise R.2.1
          rw [List.pairwise_iff_getElem] at hpw
          have := hpw i1 i2 (by simp; omega) (by simp; omega) hi
          simp only [List.getElem_map] at this
          omega
        simp only [dif_pos hi1, dif_pos hi2, dif_pos hj1, dif_pos hj2]
        exact rowTab_col_strict R.2.1 hi hi2 hj2
       zeros' := fun {i j} hnot => by
        rw [toDiagram, YoungDiagram.mem_ofRowLens] at hnot
        by_cases hi : i < R.1.length
        · have hj : ¬ j < R.1[i].length := fun h => hnot ⟨by omega, by rw [← hgetlen i hi]; exact h⟩
          simp [dif_pos hi, dif_neg hj]
        · simp [dif_neg hi] },
      fun ⟨i, j⟩ hcell => by
        rw [toDiagram, YoungDiagram.mem_ofRowLens] at hcell
        obtain ⟨hiw, hjw⟩ := hcell
        have hi : i < R.1.length := by omega
        have hj : j < R.1[i].length := by rw [hgetlen i hi]; exact hjw
        change (if hi' : i < R.1.length then if hj' : j < R.1[i].length then R.1[i][j] else 0 else 0) < n
        rw [dif_pos hi, dif_pos hj]
        exact R.2.2.2 R.1[i] (List.getElem_mem hi) R.1[i][j] (List.getElem_mem hj)⟩
  invFun T :=
    let w := p.parts.sort (· ≥ ·)
    let L : List (List ℕ) :=
      List.ofFn fun i : Fin w.length =>
        List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val
    have hL_map : L.map List.length = w := by
      apply List.ext_getElem (by simp [L])
      intro i h1 h2
      simp [L]
    have hL_ssyt : IsSSYT L := by
      refine isSSYT_of_getElem L ?_ ?_ ?_ ?_
      · intro i hi
        simp only [L, List.length_ofFn] at hi
        simp only [L, List.getElem_ofFn]
        intro h
        have hlen0 := congrArg List.length h
        simp only [List.length_ofFn, List.length_nil] at hlen0
        have hmem : w[i] ∈ p.parts := by
          rw [← Multiset.mem_sort (· ≥ ·)]; exact List.getElem_mem hi
        have hpos := p.parts_pos hmem
        omega
      · intro i hi
        simp only [L, List.length_ofFn] at hi
        simp only [L, List.getElem_ofFn]
        rw [List.pairwise_iff_getElem]
        intro j1 j2 hj1 hj2 hj
        simp only [List.length_ofFn] at hj1 hj2
        simp only [List.getElem_ofFn]
        exact T.1.row_weak hj (by
          rw [toDiagram, YoungDiagram.mem_ofRowLens]
          exact ⟨hi, hj2⟩)
      · intro i hi
        simp only [L, List.length_ofFn] at hi
        dsimp only [w] at hi
        simp only [L, List.getElem_ofFn, List.length_ofFn]
        have hsort := p.parts.pairwise_sort (· ≥ ·)
        rw [List.pairwise_iff_getElem] at hsort
        exact hsort i (i + 1) (by omega) hi (by omega)
      · intro i hi j hj
        simp only [L, List.length_ofFn] at hi
        simp only [L, List.getElem_ofFn, List.length_ofFn] at hj ⊢
        exact T.1.col_strict (by omega : i < i + 1) (by
          rw [toDiagram, YoungDiagram.mem_ofRowLens]
          exact ⟨hi, hj⟩)
    ⟨L, hL_ssyt, hL_map, fun r hr a ha => by
      simp only [L, List.mem_ofFn] at hr
      obtain ⟨i, rfl⟩ := hr
      simp only [List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      exact T.2 (i.val, j.val) (by
        rw [toDiagram, YoungDiagram.mem_ofRowLens]
        exact ⟨i.isLt, j.isLt⟩)⟩
  left_inv R := by
    apply Subtype.ext
    have hlen : R.1.length = (p.parts.sort (· ≥ ·)).length := by
      have := congrArg List.length R.2.2.1; simpa using this
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    have hgetlen : R.1[i].length = (p.parts.sort (· ≥ ·))[i]'(by omega) := by
      have h1' : (R.1.map List.length)[i]'(by simp; omega) = (p.parts.sort (· ≥ ·))[i]'(by omega) := by
        simp only [R.2.2.1]
      simpa using h1'
    apply List.ext_getElem (by simp [hgetlen])
    intro j hj1 hj2
    simp only [List.getElem_ofFn]
    change (if hi : i < R.1.length then if hj : j < R.1[i].length then R.1[i][j] else 0 else 0) = R.1[i][j]
    rw [dif_pos h2, dif_pos hj2]
  right_inv T := by
    apply Subtype.ext
    ext i j
    set w := p.parts.sort (· ≥ ·)
    change (if hi : i < (List.ofFn fun i : Fin w.length =>
          List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val).length then
        if hj : j < (List.ofFn fun i : Fin w.length =>
          List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val)[i].length then
          (List.ofFn fun i : Fin w.length =>
            List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val)[i][j]
        else 0
      else 0) = T.1 i j
    by_cases hcell : (i, j) ∈ toDiagram p
    · rw [toDiagram, YoungDiagram.mem_ofRowLens] at hcell
      obtain ⟨hi, hj⟩ := hcell
      have hi' : i < (List.ofFn fun i : Fin w.length =>
          List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val).length := by simpa [w] using hi
      rw [dif_pos hi']
      have hj' : j < (List.ofFn fun i : Fin w.length =>
          List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val)[i].length := by simpa [w] using hj
      rw [dif_pos hj']
      simp
    · rw [T.1.zeros hcell]
      rw [toDiagram, YoungDiagram.mem_ofRowLens] at hcell
      by_cases hi : i < (List.ofFn fun i : Fin w.length =>
          List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val).length
      · rw [dif_pos hi]
        have hj : ¬ j < (List.ofFn fun i : Fin w.length =>
            List.ofFn fun j : Fin w[i.val] => T.1 i.val j.val)[i].length := by
          intro h
          simp only [List.length_ofFn, List.getElem_ofFn] at hi h
          exact hcell ⟨hi, h⟩
        rw [dif_neg hj]
      · rw [dif_neg hi]

theorem finite_ssyt_bounded (n : ℕ) (μ : YoungDiagram) :
    Finite {T : SemistandardYoungTableau μ // ∀ c ∈ μ, T c.1 c.2 < n} := by
  let f : {T : SemistandardYoungTableau μ // ∀ c ∈ μ, T c.1 c.2 < n} → (μ.cells → Fin n) :=
    fun T c => ⟨T.1 c.1.1 c.1.2, T.2 c.1 c.2⟩
  refine Finite.of_injective f ?_
  intro T₁ T₂ h
  apply Subtype.ext
  ext i j
  by_cases hc : (i, j) ∈ μ
  · have := congrFun h ⟨(i, j), hc⟩
    exact congrArg Fin.val this
  · rw [T₁.1.zeros hc, T₂.1.zeros hc]

open OMA.S_oeis_a054688 in
theorem main_proof : ∀ n : ℕ, a n = ∑ p : Nat.Partition n, (ssytCount n (toDiagram p)) ^ 2 := by
  intro n
  have e1 : {M : Matrix (Fin n) (Fin n) ℕ // ∑ i : Fin n, ∑ j : Fin n, M i j = n} ≃
      Σ p : Nat.Partition n,
        {T : SemistandardYoungTableau (toDiagram p) // ∀ c ∈ toDiagram p, T c.1 c.2 < n} ×
        {T : SemistandardYoungTableau (toDiagram p) // ∀ c ∈ toDiagram p, T c.1 c.2 < n} :=
    ((matrixEquivBiword n).trans (biwordEquivSameShapePair n)).trans
      ((sameShapePairEquivSigma n).trans
        (Equiv.sigmaCongrRight fun p => Equiv.prodCongr (rowTabEquivSSYT p) (rowTabEquivSSYT p)))
  unfold a ssytCount
  rw [Nat.card_congr e1]
  have : ∀ p : Nat.Partition n,
      Finite {T : SemistandardYoungTableau (toDiagram p) // ∀ c ∈ toDiagram p, T c.1 c.2 < n} :=
    fun p => finite_ssyt_bounded n (toDiagram p)
  have : ∀ p : Nat.Partition n,
      Fintype ({T : SemistandardYoungTableau (toDiagram p) // ∀ c ∈ toDiagram p, T c.1 c.2 < n} ×
        {T : SemistandardYoungTableau (toDiagram p) // ∀ c ∈ toDiagram p, T c.1 c.2 < n}) :=
    fun p => Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_prod, sq]

end OMA.A054688Proof

open OMA.A054688Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a054688.main :=
  main_proof
