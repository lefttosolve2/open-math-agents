import OMAStatements.S_oeis_a007052
import Mathlib.Logic.Equiv.Fin.Basic

namespace A007052Proof
open Finset OMA.S_oeis_a007052
open scoped Classical
noncomputable section

abbrev isRestr (n : ℕ) (f : Fin (n+1) → ℕ) : Prop :=
  (∃ b : ℕ, ∀ j : ℕ, (∃ i, f i = j) ↔ j < b) ∧ ∀ i j, f i + 1 < f j → i < j

abbrev isGap (n : ℕ) (f : Fin (n+1) → ℕ) : Prop :=
  (∃ b : ℕ, 3 ≤ b ∧ ∀ j : ℕ, (∃ i, f i = j) ↔ (j = 0 ∨ (2 ≤ j ∧ j < b))) ∧
  ∀ i j, f i + 1 < f j → i < j

abbrev gap (n : ℕ) := {f : Fin (n+1) → ℕ // isGap n f}

def fcons {n : ℕ} (a : ℕ) (g : Fin (n + 1) → ℕ) : Fin (n + 2) → ℕ :=
  Fin.cons a g

def ftail {n : ℕ} (f : Fin (n + 2) → ℕ) : Fin (n + 1) → ℕ :=
  fun i => f i.succ

@[simp] lemma fcons_zero {n : ℕ} (a : ℕ) (g : Fin (n + 1) → ℕ) : fcons a g 0 = a := rfl
@[simp] lemma fcons_succ {n : ℕ} (a : ℕ) (g : Fin (n + 1) → ℕ) (i : Fin (n + 1)) :
    fcons a g i.succ = g i := rfl
@[simp] lemma ftail_fcons {n : ℕ} (a : ℕ) (g : Fin (n + 1) → ℕ) : ftail (fcons a g) = g := rfl

lemma fcons_ftail {n : ℕ} (f : Fin (n + 2) → ℕ) : fcons (f 0) (ftail f) = f := by
  funext x
  exact Fin.cases rfl (fun _ => rfl) x

def equivRestrZero : restricted 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨fun _ => 0, ⟨1, fun j => by simp; omega⟩, fun i j h => by simp at h⟩
  left_inv := by
    rintro ⟨f, ⟨b, hb⟩, _⟩
    apply Subtype.ext; funext i
    have hi : i = 0 := Fin.eq_zero i; subst hi
    have hfb : f 0 < b := (hb (f 0)).mp ⟨0, rfl⟩
    rcases (hb 0).mpr (by omega) with ⟨k, hk⟩
    have hk0 : k = 0 := Fin.eq_zero k; subst hk0
    exact hk.symm
  right_inv x := (Fin.eq_zero x).symm

def equivGapZero : gap 0 ≃ Fin 0 where
  toFun x := by
    exfalso
    rcases x with ⟨f, ⟨b, hb3, hb⟩, _⟩
    rcases (hb 0).mpr (Or.inl rfl) with ⟨i, hi⟩
    rcases (hb 2).mpr (Or.inr ⟨le_rfl, by omega⟩) with ⟨j, hj⟩
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst hi0; subst hj0; omega
  invFun x := Fin.elim0 x
  left_inv x := by
    exfalso
    rcases x with ⟨f, ⟨b, hb3, hb⟩, _⟩
    rcases (hb 0).mpr (Or.inl rfl) with ⟨i, hi⟩
    rcases (hb 2).mpr (Or.inr ⟨le_rfl, by omega⟩) with ⟨j, hj⟩
    have hi0 : i = 0 := Fin.eq_zero i
    have hj0 : j = 0 := Fin.eq_zero j
    subst hi0; subst hj0; omega
  right_inv x := Fin.elim0 x

lemma fcons_ord {n : ℕ} {a : ℕ} (ha : a ≤ 1) {g : Fin (n + 1) → ℕ}
    (hg : ∀ i j, g i + 1 < g j → i < j) :
    ∀ x y : Fin (n + 2), fcons a g x + 1 < fcons a g y → x < y := by
  intro x y
  refine Fin.cases ?_ (fun i => ?_) x
  · refine Fin.cases ?_ (fun j _ => Fin.succ_pos j) y
    simp only [fcons_zero]; omega
  · refine Fin.cases ?_ (fun j hij => Fin.succ_lt_succ_iff.mpr (hg i j hij)) y
    simp only [fcons_succ, fcons_zero]; omega

lemma ftail_ord {n : ℕ} {f : Fin (n + 2) → ℕ} (hf : ∀ x y, f x + 1 < f y → x < y) :
    ∀ i j : Fin (n + 1), ftail f i + 1 < ftail f j → i < j :=
  fun i j h => Fin.succ_lt_succ_iff.mp (hf i.succ j.succ h)

lemma restr_head_le_one {n : ℕ} {f : Fin (n + 2) → ℕ} (hf : isRestr (n + 1) f) : f 0 ≤ 1 := by
  rcases hf with ⟨⟨b, hb⟩, hord⟩
  have hfb : f 0 < b := (hb (f 0)).mp ⟨0, rfl⟩
  rcases (hb 0).mpr (by omega) with ⟨y, hy⟩
  by_contra h
  exact Nat.not_lt_zero y.val (hord y 0 (by omega))

lemma gap_head_eq_zero {n : ℕ} {f : Fin (n + 2) → ℕ} (hf : isGap (n + 1) f) : f 0 = 0 := by
  rcases hf with ⟨⟨b, _, hb⟩, hord⟩
  rcases (hb 0).mpr (Or.inl rfl) with ⟨y, hy⟩
  rcases (hb (f 0)).mp ⟨0, rfl⟩ with h0 | ⟨h2, _⟩
  · exact h0
  · exact False.elim (Nat.not_lt_zero y.val (hord y 0 (by omega)))

lemma not_restr_and_gap {n : ℕ} {g : Fin (n + 1) → ℕ} : ¬ (isRestr n g ∧ isGap n g) := by
  rintro ⟨⟨⟨b1, hb1⟩, _⟩, ⟨⟨b2, hb2_3, hb2⟩, _⟩⟩
  have h2 : 2 < b1 := (hb1 2).mp ((hb2 2).mpr (Or.inr ⟨le_rfl, by omega⟩))
  have h1 := (hb2 1).mp ((hb1 1).mpr (by omega))
  omega

lemma isGap_fcons_add_two {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : isRestr n h) :
    isGap (n + 1) (fcons 0 (fun i => h i + 2)) := by
  rcases hh with ⟨⟨b, hb⟩, hord⟩
  have hb1 : 1 ≤ b := by have := (hb (h 0)).mp ⟨0, rfl⟩; omega
  refine ⟨⟨b + 2, by omega, fun j => ?_⟩, fcons_ord (by omega) fun i k hik => hord i k (by omega)⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ]
  by_cases hj0 : j = 0
  · subst hj0; simp
  · by_cases hj2 : 2 ≤ j
    · constructor
      · rintro (h0 | ⟨i, hi⟩)
        · omega
        · have : j - 2 < b := (hb (j - 2)).mp ⟨i, by omega⟩
          omega
      · rintro (h0 | ⟨_, hjb⟩)
        · omega
        · rcases (hb (j - 2)).mpr (by omega) with ⟨i, hi⟩
          exact Or.inr ⟨i, by omega⟩
    · constructor
      · rintro (h0 | ⟨i, hi⟩) <;> omega
      · rintro (h0 | ⟨h2, _⟩) <;> omega

lemma isGap_fcons_zero {n : ℕ} {g : Fin (n + 1) → ℕ} (hg : isGap n g) :
    isGap (n + 1) (fcons 0 g) := by
  rcases hg with ⟨⟨b, hb3, hb⟩, hord⟩
  refine ⟨⟨b, hb3, fun j => ?_⟩, fcons_ord (by omega) hord⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ, hb j]
  tauto

lemma gap_tail_has_zero {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isGap (n + 1) f) (h0 : ∃ i, ftail f i = 0) : isGap n (ftail f) := by
  have hf0 : f 0 = 0 := gap_head_eq_zero hf
  rcases hf with ⟨⟨b, hb3, hb⟩, hord⟩
  refine ⟨⟨b, hb3, fun j => ?_⟩, ftail_ord hord⟩
  have hbj := hb j
  rw [Fin.exists_fin_succ, hf0] at hbj
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨fun _ => Or.inl rfl, fun _ => h0⟩
  · have h0j : ¬ (0 = j) := by omega
    simpa [ftail, h0j] using hbj

lemma gap_tail_no_zero_ge2 {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isGap (n + 1) f) (h0 : ¬ ∃ i, ftail f i = 0) : ∀ i, 2 ≤ ftail f i := by
  rcases hf with ⟨⟨b, _, hb⟩, _⟩
  intro i
  rcases (hb (ftail f i)).mp ⟨i.succ, rfl⟩ with hi0 | ⟨hi2, _⟩
  · exact False.elim (h0 ⟨i, hi0⟩)
  · exact hi2

lemma gap_tail_no_zero {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isGap (n + 1) f) (h0 : ¬ ∃ i, ftail f i = 0) :
    isRestr n (fun i => ftail f i - 2) := by
  have hf0 : f 0 = 0 := gap_head_eq_zero hf
  have hge2 := gap_tail_no_zero_ge2 hf h0
  rcases hf with ⟨⟨b, _, hb⟩, hord⟩
  have hgord := ftail_ord hord
  refine ⟨⟨b - 2, fun j => ?_⟩, fun i k hik => hgord i k ?_⟩
  · have hbj := hb (j + 2)
    rw [Fin.exists_fin_succ, hf0] at hbj
    constructor
    · rintro ⟨i, hi⟩
      have hi' : f i.succ = j + 2 := by have := hge2 i; dsimp [ftail] at *; omega
      have := hbj.mp (Or.inr ⟨i, hi'⟩)
      omega
    · intro hjb
      rcases hbj.mpr (Or.inr ⟨by omega, by omega⟩) with hbad | ⟨i, hi⟩
      · omega
      · exact ⟨i, by dsimp [ftail]; omega⟩
  · dsimp only at hik
    have := hge2 i; have := hge2 k; omega

def equivGap (n : ℕ) : gap (n + 1) ≃ restricted n ⊕ gap n where
  toFun x :=
    if h0 : ∃ i, ftail x.1 i = 0 then
      Sum.inr ⟨ftail x.1, gap_tail_has_zero x.2 h0⟩
    else
      Sum.inl ⟨fun i => ftail x.1 i - 2, gap_tail_no_zero x.2 h0⟩
  invFun s := match s with
    | Sum.inl h => ⟨fcons 0 (fun i => h.1 i + 2), isGap_fcons_add_two h.2⟩
    | Sum.inr g => ⟨fcons 0 g.1, isGap_fcons_zero g.2⟩
  left_inv x := by
    apply Subtype.ext
    have hf0 := gap_head_eq_zero x.2
    dsimp only
    split_ifs with h0
    · change fcons 0 (ftail x.1) = x.1
      rw [← hf0, fcons_ftail]
    · change fcons 0 (fun i => (ftail x.1 i - 2) + 2) = x.1
      have hge2 := gap_tail_no_zero_ge2 x.2 h0
      have heq : (fun i => (ftail x.1 i - 2) + 2) = ftail x.1 := by
        funext i; have := hge2 i; omega
      rw [heq, ← hf0, fcons_ftail]
  right_inv s := by
    rcases s with ⟨h, hh⟩ | ⟨g, hg⟩
    · have hno : ¬ ∃ i, ftail (fcons 0 (fun i => h i + 2)) i = 0 := by
        rintro ⟨i, hi⟩; simp only [ftail_fcons] at hi; omega
      dsimp only
      rw [dif_neg hno]
      congr 1
    · rcases hg with ⟨⟨b, hb3, hb⟩, hord⟩
      have hyes : ∃ i, ftail (fcons 0 g) i = 0 := by
        simpa only [ftail_fcons] using (hb 0).mpr (Or.inl rfl)
      dsimp only
      rw [dif_pos hyes]
      congr 1

lemma isRestr_fcons_zero_same {n : ℕ} {g : Fin (n + 1) → ℕ} (hg : isRestr n g) :
    isRestr (n + 1) (fcons 0 g) := by
  rcases hg with ⟨⟨b, hb⟩, hord⟩
  have hb1 : 1 ≤ b := by have := (hb (g 0)).mp ⟨0, rfl⟩; omega
  refine ⟨⟨b, fun j => ?_⟩, fcons_ord (by omega) hord⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ, hb j]
  omega

lemma isRestr_fcons_zero_shift {n : ℕ} {h : Fin (n + 1) → ℕ} (hh : isRestr n h) :
    isRestr (n + 1) (fcons 0 (fun i => h i + 1)) := by
  rcases hh with ⟨⟨b, hb⟩, hord⟩
  refine ⟨⟨b + 1, fun j => ?_⟩, fcons_ord (by omega) fun i k hik => hord i k (by omega)⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ]
  by_cases hj : j = 0
  · subst hj; simp
  · constructor
    · rintro (h0 | ⟨i, hi⟩)
      · omega
      · have : j - 1 < b := (hb (j - 1)).mp ⟨i, by omega⟩
        omega
    · intro hjb
      rcases (hb (j - 1)).mpr (by omega) with ⟨i, hi⟩
      exact Or.inr ⟨i, by omega⟩

lemma isRestr_fcons_one_restr {n : ℕ} {g : Fin (n + 1) → ℕ} (hg : isRestr n g) :
    isRestr (n + 1) (fcons 1 g) := by
  rcases hg with ⟨⟨b, hb⟩, hord⟩
  have hb1 : 1 ≤ b := by have := (hb (g 0)).mp ⟨0, rfl⟩; omega
  refine ⟨⟨max 2 b, fun j => ?_⟩, fcons_ord (by omega) hord⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ, hb j]
  omega

lemma isRestr_fcons_one_gap {n : ℕ} {g : Fin (n + 1) → ℕ} (hg : isGap n g) :
    isRestr (n + 1) (fcons 1 g) := by
  rcases hg with ⟨⟨b, hb3, hb⟩, hord⟩
  refine ⟨⟨b, fun j => ?_⟩, fcons_ord (by omega) hord⟩
  rw [Fin.exists_fin_succ, fcons_zero]
  simp only [fcons_succ, hb j]
  omega

lemma restr_zero_tail_has_zero {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isRestr (n + 1) f) (hf0 : f 0 = 0) (h0 : ∃ i, ftail f i = 0) :
    isRestr n (ftail f) := by
  rcases hf with ⟨⟨b, hb⟩, hord⟩
  have hb1 : 1 ≤ b := by have := (hb (f 0)).mp ⟨0, rfl⟩; omega
  refine ⟨⟨b, fun j => ?_⟩, ftail_ord hord⟩
  have hbj := hb j
  rw [Fin.exists_fin_succ, hf0] at hbj
  by_cases hj0 : j = 0
  · subst hj0; exact ⟨fun _ => by omega, fun _ => h0⟩
  · have h0j : ¬ (0 = j) := by omega
    simpa [ftail, h0j] using hbj

lemma restr_zero_tail_no_zero_ge1 {n : ℕ} {f : Fin (n + 2) → ℕ}
    (h0 : ¬ ∃ i, ftail f i = 0) : ∀ i, 1 ≤ ftail f i := by
  intro i
  have : ftail f i ≠ 0 := fun h => h0 ⟨i, h⟩
  omega

lemma restr_zero_tail_no_zero {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isRestr (n + 1) f) (hf0 : f 0 = 0) (h0 : ¬ ∃ i, ftail f i = 0) :
    isRestr n (fun i => ftail f i - 1) := by
  have hge1 := restr_zero_tail_no_zero_ge1 h0
  rcases hf with ⟨⟨b, hb⟩, hord⟩
  have hgord := ftail_ord hord
  refine ⟨⟨b - 1, fun j => ?_⟩, fun i k hik => hgord i k ?_⟩
  · have hbj := hb (j + 1)
    rw [Fin.exists_fin_succ, hf0] at hbj
    constructor
    · rintro ⟨i, hi⟩
      have hi' : f i.succ = j + 1 := by have := hge1 i; dsimp [ftail] at *; omega
      have := hbj.mp (Or.inr ⟨i, hi'⟩)
      omega
    · intro hjb
      rcases hbj.mpr (by omega) with hbad | ⟨i, hi⟩
      · omega
      · exact ⟨i, by dsimp [ftail]; omega⟩
  · dsimp only at hik
    have := hge1 i; have := hge1 k; omega

lemma restr_one_tail_gap {n : ℕ} {f : Fin (n + 2) → ℕ}
    (hf : isRestr (n + 1) f) (hf1 : f 0 = 1) (hnr : ¬ isRestr n (ftail f)) :
    isGap n (ftail f) := by
  rcases hf with ⟨⟨b, hb⟩, hord⟩
  have hgord := ftail_ord hord
  have hb2 : 2 ≤ b := by have := (hb 1).mp ⟨0, hf1⟩; omega
  have hno1 : ¬ ∃ i, ftail f i = 1 := by
    intro h1
    apply hnr
    refine ⟨⟨b, fun j => ?_⟩, hgord⟩
    have hbj := hb j
    rw [Fin.exists_fin_succ, hf1] at hbj
    by_cases hj1 : j = 1
    · subst hj1; exact ⟨fun _ => by omega, fun _ => h1⟩
    · have h1j : ¬ (1 = j) := by omega
      simpa [ftail, h1j] using hbj
  have hb3 : 3 ≤ b := by
    by_contra hlt3
    have hb_eq : b = 2 := by omega
    apply hnr
    refine ⟨⟨1, fun j => ?_⟩, hgord⟩
    have hg0 : ∀ i, ftail f i = 0 := by
      intro i
      have hi2 : ftail f i < 2 := hb_eq ▸ (hb (ftail f i)).mp ⟨i.succ, rfl⟩
      have hi1 : ftail f i ≠ 1 := fun h => hno1 ⟨i, h⟩
      omega
    constructor
    · rintro ⟨i, hi⟩; have := hg0 i; omega
    · intro hj; exact ⟨0, by have := hg0 0; omega⟩
  refine ⟨⟨b, hb3, fun j => ?_⟩, hgord⟩
  have hbj := hb j
  rw [Fin.exists_fin_succ, hf1] at hbj
  by_cases hj1 : j = 1
  · subst hj1; simp [hno1]
  · constructor
    · intro hg
      have : j < b := hbj.mp (Or.inr hg)
      omega
    · intro hj
      rcases hbj.mpr (by omega) with hbad | hg
      · omega
      · exact hg

def equivRestr (n : ℕ) :
    restricted (n + 1) ≃ (restricted n ⊕ restricted n) ⊕ (restricted n ⊕ gap n) where
  toFun x :=
    if hf0 : x.1 0 = 0 then
      if h0 : ∃ i, ftail x.1 i = 0 then
        Sum.inl (Sum.inl ⟨ftail x.1, restr_zero_tail_has_zero x.2 hf0 h0⟩)
      else
        Sum.inl (Sum.inr ⟨fun i => ftail x.1 i - 1, restr_zero_tail_no_zero x.2 hf0 h0⟩)
    else
      have hf1 : x.1 0 = 1 := by have := restr_head_le_one x.2; omega
      if hr : isRestr n (ftail x.1) then
        Sum.inr (Sum.inl ⟨ftail x.1, hr⟩)
      else
        Sum.inr (Sum.inr ⟨ftail x.1, restr_one_tail_gap x.2 hf1 hr⟩)
  invFun s := match s with
    | Sum.inl (Sum.inl g) => ⟨fcons 0 g.1, isRestr_fcons_zero_same g.2⟩
    | Sum.inl (Sum.inr h) => ⟨fcons 0 (fun i => h.1 i + 1), isRestr_fcons_zero_shift h.2⟩
    | Sum.inr (Sum.inl g) => ⟨fcons 1 g.1, isRestr_fcons_one_restr g.2⟩
    | Sum.inr (Sum.inr g) => ⟨fcons 1 g.1, isRestr_fcons_one_gap g.2⟩
  left_inv := by
    rintro ⟨f, hf⟩
    apply Subtype.ext
    dsimp only
    split_ifs with hf0 h0 hr
    · change fcons 0 (ftail f) = f
      rw [← hf0, fcons_ftail]
    · change fcons 0 (fun i => (ftail f i - 1) + 1) = f
      have hge1 := restr_zero_tail_no_zero_ge1 h0
      have heq : (fun i => (ftail f i - 1) + 1) = ftail f := by
        funext i; have := hge1 i; omega
      rw [heq, ← hf0, fcons_ftail]
    · change fcons 1 (ftail f) = f
      have hf1 : f 0 = 1 := by have := restr_head_le_one hf; omega
      rw [← hf1, fcons_ftail]
    · change fcons 1 (ftail f) = f
      have hf1 : f 0 = 1 := by have := restr_head_le_one hf; omega
      rw [← hf1, fcons_ftail]
  right_inv s := by
    rcases s with (⟨g, hg⟩ | ⟨h, hh⟩) | (⟨g, hg⟩ | ⟨g, hg⟩)
    · rcases hg with ⟨⟨b, hb⟩, hord⟩
      have hb1 : 1 ≤ b := by have := (hb (g 0)).mp ⟨0, rfl⟩; omega
      have hyes : ∃ i, ftail (fcons 0 g) i = 0 := by
        simpa only [ftail_fcons] using (hb 0).mpr (by omega)
      have hz : fcons 0 g 0 = 0 := rfl
      dsimp only
      rw [dif_pos hz, dif_pos hyes]
      congr 2
    · have hno : ¬ ∃ i, ftail (fcons 0 (fun i => h i + 1)) i = 0 := by
        rintro ⟨i, hi⟩; simp only [ftail_fcons] at hi; omega
      have hz : fcons 0 (fun i => h i + 1) 0 = 0 := rfl
      dsimp only
      rw [dif_pos hz, dif_neg hno]
      congr 2
    · have hnz : fcons 1 g 0 ≠ 0 := one_ne_zero
      have hr : isRestr n (ftail (fcons 1 g)) := hg
      dsimp only
      rw [dif_neg hnz, dif_pos hr]
      congr 2
    · have hnz : fcons 1 g 0 ≠ 0 := one_ne_zero
      have hnr : ¬ isRestr n (ftail (fcons 1 g)) := fun hr => not_restr_and_gap ⟨hr, hg⟩
      dsimp only
      rw [dif_neg hnz, dif_neg hnr]
      congr 2

def headBlock : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | b :: _ => b

def tailBlocks : List (Finset ℕ) → List (Finset ℕ)
  | [] => []
  | _ :: w => w

def eraseHead (x : ℕ) : List (Finset ℕ) → List (Finset ℕ)
  | [] => []
  | b :: w => b.erase x :: w

def insHead (x : ℕ) : List (Finset ℕ) → List (Finset ℕ)
  | [] => [{x}]
  | b :: w => insert x b :: w

abbrev isConsec (n : ℕ) (w : List (Finset ℕ)) : Prop :=
  proper w ∧ covered w = Finset.Icc 0 n

abbrev leftHead (n : ℕ) := {u : consecutive n // n ∈ headBlock u.1}
abbrev rightTail (n : ℕ) := {u : consecutive n // n ∉ headBlock u.1}

lemma consec_ne_nil {n : ℕ} {w : List (Finset ℕ)} (hw : isConsec n w) : w ≠ [] := by
  intro h
  have h0 : (0 : ℕ) ∈ Finset.Icc 0 n := mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩
  rw [← hw.2, h] at h0
  simp [covered] at h0

def equivConsecZero : consecutive 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[{0}], ⟨⟨singleton_nonempty 0, disjoint_empty_right _, ⟨0, 0, by simp [covered]⟩, trivial⟩,
    by simp [covered]⟩⟩
  left_inv := by
    rintro ⟨w, hw, hcov⟩
    apply Subtype.ext
    rcases w with _ | ⟨b, w'⟩
    · exact False.elim (consec_ne_nil ⟨hw, hcov⟩ rfl)
    · rcases hw with ⟨⟨x, hx⟩, hdisj, _, hw'⟩
      have hb0 : b = {0} := by
        have hx0 : x = 0 := by
          have : x ∈ Finset.Icc 0 0 := hcov ▸ mem_union_left _ hx
          simpa using this
        subst hx0
        ext y
        constructor
        · intro hy
          have : y ∈ Finset.Icc 0 0 := hcov ▸ mem_union_left _ hy
          simpa using this
        · intro hy; simp at hy; subst hy; exact hx
      subst hb0
      rcases w' with _ | ⟨b1, w''⟩
      · rfl
      · exfalso
        rcases hw' with ⟨⟨z, hz⟩, _, _, _⟩
        have hzc : z ∈ covered (b1 :: w'') := mem_union_left _ hz
        have hz0 : z = 0 := by
          have : z ∈ Finset.Icc 0 0 := hcov ▸ mem_union_right _ hzc
          simpa using this
        subst hz0
        exact Finset.disjoint_left.mp hdisj (mem_singleton_self 0) hzc
  right_inv x := (Fin.eq_zero x).symm

lemma consec_zero_val (u : consecutive 0) : u.1 = [{0}] :=
  (congrArg Subtype.val (equivConsecZero.left_inv u)).symm

def equivRightTailZero : rightTail 0 ≃ Fin 0 where
  toFun := by
    rintro ⟨u, h0⟩
    exfalso
    rw [consec_zero_val u] at h0
    simp [headBlock] at h0
  invFun x := Fin.elim0 x
  left_inv := by
    rintro ⟨u, h0⟩
    exfalso
    rw [consec_zero_val u] at h0
    simp [headBlock] at h0
  right_inv x := Fin.elim0 x

lemma leftHead_single_tail {n : ℕ} (u : leftHead (n + 1)) (hb : headBlock u.1.1 = {n + 1}) :
    isConsec n (tailBlocks u.1.1) := by
  rcases u with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · simp [headBlock] at hn
  · dsimp [headBlock] at hb; subst hb
    rcases hw with ⟨_, hdisj, _, hw'⟩
    refine ⟨hw', ?_⟩
    dsimp [tailBlocks]
    ext x
    have hx := Finset.ext_iff.mp hcov x
    simp only [covered, mem_union, mem_singleton, mem_Icc] at hx ⊢
    have hnot : n + 1 ∉ covered w' := Finset.disjoint_left.mp hdisj (mem_singleton_self (n + 1))
    constructor
    · intro hxc
      have hne : x ≠ n + 1 := fun h => hnot (h ▸ hxc)
      have := hx.mp (Or.inr hxc)
      omega
    · intro hxn
      rcases hx.mpr ⟨hxn.1, by omega⟩ with rfl | hxc
      · omega
      · exact hxc

lemma leftHead_erase_tail {n : ℕ} (u : leftHead (n + 1)) (hb : headBlock u.1.1 ≠ {n + 1}) :
    isConsec n (eraseHead (n + 1) u.1.1) := by
  rcases u with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · simp [headBlock] at hn
  · dsimp [headBlock] at hn hb
    rcases hw with ⟨_, hdisj, _, hw'⟩
    have hne : (b.erase (n + 1)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hb
      ext x
      constructor
      · intro hxb
        rw [mem_singleton]
        by_contra hxn
        have : x ∈ b.erase (n + 1) := mem_erase.mpr ⟨hxn, hxb⟩
        rw [hempty] at this; exact notMem_empty x this
      · intro hx; simp at hx; subst hx; exact hn
    have hnot : n + 1 ∉ covered w' := Finset.disjoint_left.mp hdisj hn
    have hcov' : covered (b.erase (n + 1) :: w') = Finset.Icc 0 n := by
      ext x
      have hx := Finset.ext_iff.mp hcov x
      simp only [covered, mem_union, mem_erase, mem_Icc] at hx ⊢
      constructor
      · rintro (⟨hne', hxb⟩ | hxc)
        · have := hx.mp (Or.inl hxb); omega
        · have hne' : x ≠ n + 1 := fun h => hnot (h ▸ hxc)
          have := hx.mp (Or.inr hxc); omega
      · intro hxn
        rcases hx.mpr ⟨hxn.1, by omega⟩ with hxb | hxc
        · exact Or.inl ⟨by omega, hxb⟩
        · exact Or.inr hxc
    exact ⟨⟨hne, Disjoint.mono_left (erase_subset _ _) hdisj, ⟨0, n, by simpa using hcov'⟩, hw'⟩, hcov'⟩

lemma isConsec_cons_singleton {n : ℕ} {w : List (Finset ℕ)} (hw : isConsec n w) :
    isConsec (n + 1) ({n + 1} :: w) := by
  rcases hw with ⟨hp, hcov⟩
  have hcov' : covered ({n + 1} :: w) = Finset.Icc 0 (n + 1) := by
    ext x
    simp only [covered, hcov, mem_union, mem_singleton, mem_Icc]
    omega
  have hdisj : Disjoint ({n + 1} : Finset ℕ) (covered w) := by
    rw [hcov, Finset.disjoint_singleton_left, mem_Icc]; omega
  exact ⟨⟨singleton_nonempty _, hdisj, ⟨0, n + 1, by simpa using hcov'⟩, hp⟩, hcov'⟩

lemma isConsec_insHead {n : ℕ} {w : List (Finset ℕ)} (hw : isConsec n w) :
    isConsec (n + 1) (insHead (n + 1) w) ∧ n + 1 ∈ headBlock (insHead (n + 1) w) ∧
    headBlock (insHead (n + 1) w) ≠ {n + 1} := by
  rcases w with _ | ⟨b, w'⟩
  · exact False.elim (consec_ne_nil hw rfl)
  · rcases hw with ⟨⟨⟨y, hy⟩, hdisj, _, hp'⟩, hcov⟩
    dsimp [insHead, headBlock]
    have hnot_w : n + 1 ∉ covered w' := by
      intro hc
      have : n + 1 ∈ Finset.Icc 0 n := hcov ▸ mem_union_right _ hc
      rw [mem_Icc] at this; omega
    have hcov' : covered (insert (n + 1) b :: w') = Finset.Icc 0 (n + 1) := by
      ext x
      have hx := Finset.ext_iff.mp hcov x
      simp only [covered, mem_union, mem_insert, mem_Icc] at hx ⊢
      constructor
      · rintro ((rfl | hxb) | hxc)
        · omega
        · have := hx.mp (Or.inl hxb); omega
        · have := hx.mp (Or.inr hxc); omega
      · intro hxn
        by_cases hxeq : x = n + 1
        · exact Or.inl (Or.inl hxeq)
        · rcases hx.mpr ⟨hxn.1, by omega⟩ with hxb | hxc
          · exact Or.inl (Or.inr hxb)
          · exact Or.inr hxc
    have hdisj' : Disjoint (insert (n + 1) b) (covered w') :=
      Finset.disjoint_insert_left.mpr ⟨hnot_w, hdisj⟩
    have hy_lt : y ∈ Finset.Icc 0 n := hcov ▸ mem_union_left _ hy
    have hne_sing : insert (n + 1) b ≠ {n + 1} := by
      intro heq
      have hy_mem : y ∈ ({n + 1} : Finset ℕ) := heq ▸ mem_insert_of_mem hy
      rw [mem_singleton] at hy_mem
      rw [mem_Icc] at hy_lt; omega
    exact ⟨⟨⟨insert_nonempty _ _, hdisj', ⟨0, n + 1, by simpa using hcov'⟩, hp'⟩, hcov'⟩,
      mem_insert_self _ _, hne_sing⟩

def equivLeftHead (n : ℕ) : leftHead (n + 1) ≃ consecutive n ⊕ consecutive n where
  toFun u :=
    if hb : headBlock u.1.1 = {n + 1} then
      Sum.inl ⟨tailBlocks u.1.1, leftHead_single_tail u hb⟩
    else
      Sum.inr ⟨eraseHead (n + 1) u.1.1, leftHead_erase_tail u hb⟩
  invFun s := match s with
    | Sum.inl v => ⟨⟨{n + 1} :: v.1, isConsec_cons_singleton v.2⟩, mem_singleton_self _⟩
    | Sum.inr v => ⟨⟨insHead (n + 1) v.1, (isConsec_insHead v.2).1⟩, (isConsec_insHead v.2).2.1⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    dsimp only
    split_ifs with hb
    · change {n + 1} :: tailBlocks u.1.1 = u.1.1
      rcases h : u.1.1 with _ | ⟨b, w'⟩
      · have hn := u.2; rw [h] at hn; simp [headBlock] at hn
      · rw [h] at hb; dsimp [headBlock, tailBlocks] at hb ⊢; rw [hb]
    · change insHead (n + 1) (eraseHead (n + 1) u.1.1) = u.1.1
      rcases h : u.1.1 with _ | ⟨b, w'⟩
      · have hn := u.2; rw [h] at hn; simp [headBlock] at hn
      · have hn := u.2; rw [h] at hn; dsimp [headBlock, eraseHead, insHead] at hn ⊢
        rw [Finset.insert_erase hn]
  right_inv s := by
    rcases s with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hb : headBlock ({n + 1} :: v) = {n + 1} := rfl
      dsimp only
      rw [dif_pos hb]
      rfl
    · have hne : headBlock (insHead (n + 1) v) ≠ {n + 1} := (isConsec_insHead hv).2.2
      dsimp only
      rw [dif_neg hne]
      congr 1; apply Subtype.ext
      rcases v with _ | ⟨b, w'⟩
      · exact False.elim (consec_ne_nil hv rfl)
      · dsimp [insHead, eraseHead]
        have hnot : n + 1 ∉ b := by
          intro hmem
          have : n + 1 ∈ Finset.Icc 0 n := hv.2 ▸ mem_union_left _ hmem
          rw [mem_Icc] at this; omega
        rw [Finset.erase_insert hnot]

def shiftUp (s : Finset ℕ) : Finset ℕ := s.map ⟨(· + 1), add_left_injective 1⟩
def shiftDown (s : Finset ℕ) : Finset ℕ := s.image (· - 1)

lemma shiftUp_Icc (a m : ℕ) : shiftUp (Finset.Icc a (a + m)) = Finset.Icc (a + 1) ((a + 1) + m) := by
  ext x
  simp only [shiftUp, mem_map, Function.Embedding.coeFn_mk, mem_Icc]
  constructor
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩; omega
  · intro ⟨hx1, hx2⟩; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩

lemma shiftDown_shiftUp (s : Finset ℕ) : shiftDown (shiftUp s) = s := by
  ext x
  simp [shiftUp, shiftDown]

lemma shiftUp_shiftDown {s : Finset ℕ} (hs : ∀ x ∈ s, 1 ≤ x) : shiftUp (shiftDown s) = s := by
  ext x
  simp only [shiftUp, shiftDown, mem_map, Function.Embedding.coeFn_mk, mem_image]
  constructor
  · rintro ⟨y, ⟨z, hzs, rfl⟩, rfl⟩
    have := hs z hzs
    have hzeq : z - 1 + 1 = z := by omega
    rwa [hzeq]
  · intro hxs
    have := hs x hxs
    exact ⟨x - 1, ⟨x, hxs, rfl⟩, by omega⟩

lemma covered_map_shiftUp (w : List (Finset ℕ)) : covered (w.map shiftUp) = shiftUp (covered w) := by
  induction w with
  | nil => simp [covered, shiftUp]
  | cons b w ih => simp [covered, ih, shiftUp, Finset.map_union]

lemma proper_map_shiftUp (w : List (Finset ℕ)) : proper (w.map shiftUp) ↔ proper w := by
  induction w with
  | nil => simp [proper]
  | cons b w ih =>
    simp only [List.map_cons, proper, covered, ih, covered_map_shiftUp]
    have hu : shiftUp b ∪ shiftUp (covered w) = shiftUp (b ∪ covered w) := by
      simp [shiftUp, Finset.map_union]
    rw [hu]
    have hne : (shiftUp b).Nonempty ↔ b.Nonempty := Finset.map_nonempty
    have hdisj : Disjoint (shiftUp b) (shiftUp (covered w)) ↔ Disjoint b (covered w) :=
      Finset.disjoint_map _
    have hicc : (∃ a m, shiftUp (b ∪ covered w) = Finset.Icc a (a + m)) ↔
        (∃ a m, b ∪ covered w = Finset.Icc a (a + m)) := by
      constructor
      · rintro ⟨a, m, ham⟩
        have hbn : (b ∪ covered w).Nonempty := by
          rw [← Finset.map_nonempty (f := ⟨(· + 1), add_left_injective 1⟩)]
          change (shiftUp (b ∪ covered w)).Nonempty
          rw [ham]; exact ⟨a, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        rcases hbn with ⟨z, hz⟩
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have ha_eq : a = 0 := by omega
          have h0_mem : 0 ∈ shiftUp (b ∪ covered w) := by
            rw [ham, ha_eq]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩
          simp [shiftUp] at h0_mem
        refine ⟨a - 1, m, ?_⟩
        apply Finset.map_inj.mp
        change shiftUp (b ∪ covered w) = shiftUp (Finset.Icc (a - 1) ((a - 1) + m))
        rw [shiftUp_Icc, ham]
        have : a - 1 + 1 = a := by omega
        rw [this]
      · rintro ⟨a, m, ham⟩
        exact ⟨a + 1, m, by rw [ham, shiftUp_Icc]⟩
    rw [hne, hdisj, hicc]

lemma mem_covered_of_mem_list {s : Finset ℕ} {w : List (Finset ℕ)} (hs : s ∈ w) :
    s ⊆ covered w := by
  induction w with
  | nil => simp at hs
  | cons b w ih =>
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hsw
    · exact subset_union_left
    · exact (ih hsw).trans subset_union_right

lemma map_shiftUp_shiftDown_of_cov {n : ℕ} {w : List (Finset ℕ)}
    (hcov : covered w = Finset.Icc 1 (n + 1)) : (w.map shiftDown).map shiftUp = w := by
  rw [List.map_map]
  have h1 : ∀ s ∈ w, shiftUp (shiftDown s) = s := by
    intro s hs
    apply shiftUp_shiftDown
    intro x hxs
    have : x ∈ Finset.Icc 1 (n + 1) := hcov ▸ mem_covered_of_mem_list hs hxs
    exact (mem_Icc.mp this).1
  clear hcov
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons, Function.comp_apply]
    rw [h1 b List.mem_cons_self, ih (fun s hs => h1 s (List.mem_cons_of_mem b hs))]

lemma shiftUp_Icc_zero (n : ℕ) : shiftUp (Finset.Icc 0 n) = Finset.Icc 1 (n + 1) := by
  have h := shiftUp_Icc 0 n
  simpa only [Nat.zero_add, Nat.add_comm 1 n] using h

lemma isConsec_of_proper_cov_shift {n : ℕ} {w : List (Finset ℕ)}
    (hp : proper w) (hcov : covered w = Finset.Icc 1 (n + 1)) :
    isConsec n (w.map shiftDown) := by
  have hmap := map_shiftUp_shiftDown_of_cov hcov
  have hp' : proper (w.map shiftDown) := (proper_map_shiftUp _).mp (hmap.symm ▸ hp)
  have hcov' : covered (w.map shiftDown) = Finset.Icc 0 n := by
    apply Finset.map_inj.mp
    change shiftUp (covered (w.map shiftDown)) = shiftUp (Finset.Icc 0 n)
    rw [← covered_map_shiftUp, hmap, hcov, shiftUp_Icc_zero]
  exact ⟨hp', hcov'⟩

lemma rightTail_zero_mem_head {n : ℕ} (u : rightTail (n + 1)) : 0 ∈ headBlock u.1.1 := by
  rcases u with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · exact False.elim (consec_ne_nil ⟨hw, hcov⟩ rfl)
  · dsimp [headBlock] at hn ⊢
    rcases hw with ⟨⟨y, hy⟩, hdisj, _, hw'⟩
    have hn_w : n + 1 ∈ covered w' := by
      have : n + 1 ∈ covered (b :: w') := hcov.symm ▸ mem_Icc.mpr ⟨by omega, le_rfl⟩
      rcases mem_union.mp this with hnb | hnw
      · exact False.elim (hn hnb)
      · exact hnw
    rcases w' with _ | ⟨b1, w''⟩
    · simp [covered] at hn_w
    · rcases hw' with ⟨_, _, ⟨a, m, hcov'⟩, _⟩
      have hna : n + 1 ≤ a + m := (mem_Icc.mp (hcov' ▸ hn_w)).2
      by_contra h0b
      have h0w : 0 ∈ covered (b1 :: w'') := by
        have : 0 ∈ covered (b :: b1 :: w'') := hcov.symm ▸ mem_Icc.mpr ⟨le_rfl, by omega⟩
        rcases mem_union.mp this with h0 | h0
        · exact False.elim (h0b h0)
        · exact h0
      have ha0 : a ≤ 0 := (mem_Icc.mp (hcov' ▸ h0w)).1
      have hy_all : y ∈ Finset.Icc 0 (n + 1) := hcov ▸ mem_union_left _ hy
      have hy_sub : y ∈ covered (b1 :: w'') := by
        rw [hcov', mem_Icc]
        have := mem_Icc.mp hy_all
        omega
      exact Finset.disjoint_left.mp hdisj hy hy_sub

lemma rightTail_single_tail {n : ℕ} (u : rightTail (n + 1)) (hb : headBlock u.1.1 = {0}) :
    isConsec n ((tailBlocks u.1.1).map shiftDown) := by
  rcases u with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · exact False.elim (consec_ne_nil ⟨hw, hcov⟩ rfl)
  · dsimp [headBlock, tailBlocks] at hb ⊢
    subst hb
    rcases hw with ⟨_, hdisj, _, hw'⟩
    have h0not : 0 ∉ covered w' := Finset.disjoint_left.mp hdisj (mem_singleton_self 0)
    have hcov' : covered w' = Finset.Icc 1 (n + 1) := by
      ext x
      have hx := Finset.ext_iff.mp hcov x
      simp only [covered, mem_union, mem_singleton, mem_Icc] at hx ⊢
      constructor
      · intro hxc
        have hx0 : x ≠ 0 := fun h => h0not (h ▸ hxc)
        have := hx.mp (Or.inr hxc); omega
      · intro hxn
        rcases hx.mpr ⟨by omega, hxn.2⟩ with rfl | hxc
        · omega
        · exact hxc
    exact isConsec_of_proper_cov_shift hw' hcov'

lemma rightTail_erase_tail {n : ℕ} (u : rightTail (n + 1)) (hb : headBlock u.1.1 ≠ {0}) :
    isConsec n ((eraseHead 0 u.1.1).map shiftDown) ∧
    n ∉ headBlock ((eraseHead 0 u.1.1).map shiftDown) := by
  have h0b := rightTail_zero_mem_head u
  rcases u with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · exact False.elim (consec_ne_nil ⟨hw, hcov⟩ rfl)
  · dsimp [headBlock, eraseHead] at h0b hb hn ⊢
    rcases hw with ⟨_, hdisj, _, hw'⟩
    have hne : (b.erase 0).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hb
      ext x
      constructor
      · intro hxb
        rw [mem_singleton]
        by_contra hx0
        have : x ∈ b.erase 0 := mem_erase.mpr ⟨hx0, hxb⟩
        rw [hempty] at this; exact notMem_empty x this
      · intro hx; simp at hx; subst hx; exact h0b
    have h0not : 0 ∉ covered w' := Finset.disjoint_left.mp hdisj h0b
    have hcov' : covered (b.erase 0 :: w') = Finset.Icc 1 (n + 1) := by
      ext x
      have hx := Finset.ext_iff.mp hcov x
      simp only [covered, mem_union, mem_erase, mem_Icc] at hx ⊢
      constructor
      · rintro (⟨hx0, hxb⟩ | hxc)
        · have := hx.mp (Or.inl hxb); omega
        · have hx0 : x ≠ 0 := fun h => h0not (h ▸ hxc)
          have := hx.mp (Or.inr hxc); omega
      · intro hxn
        rcases hx.mpr ⟨by omega, hxn.2⟩ with hxb | hxc
        · exact Or.inl ⟨by omega, hxb⟩
        · exact Or.inr hxc
    have hp_er : proper (b.erase 0 :: w') :=
      ⟨hne, Disjoint.mono_left (erase_subset _ _) hdisj, ⟨1, n, by simpa [Nat.add_comm] using hcov'⟩, hw'⟩
    refine ⟨isConsec_of_proper_cov_shift hp_er hcov', ?_⟩
    change n ∉ (b.erase 0).image (· - 1)
    rw [mem_image]
    rintro ⟨z, hz, hzn⟩
    rw [mem_erase] at hz
    have hz_ge1 : 1 ≤ z := by have := hz.1; omega
    have hzeq : z = n + 1 := by omega
    exact hn (hzeq ▸ hz.2)

lemma isConsec_zero_cons_shiftUp {n : ℕ} {w : List (Finset ℕ)} (hw : isConsec n w) :
    isConsec (n + 1) ({0} :: w.map shiftUp) ∧ n + 1 ∉ headBlock ({0} :: w.map shiftUp) := by
  rcases hw with ⟨hp, hcov⟩
  have hcov_up : covered (w.map shiftUp) = Finset.Icc 1 (n + 1) := by
    rw [covered_map_shiftUp, hcov, shiftUp_Icc_zero]
  have hcov' : covered ({0} :: w.map shiftUp) = Finset.Icc 0 (n + 1) := by
    ext x
    simp only [covered, hcov_up, mem_union, mem_singleton, mem_Icc]
    omega
  have hdisj : Disjoint ({0} : Finset ℕ) (covered (w.map shiftUp)) := by
    rw [hcov_up, Finset.disjoint_singleton_left, mem_Icc]; omega
  refine ⟨⟨⟨singleton_nonempty 0, hdisj, ⟨0, n + 1, by simpa using hcov'⟩,
    (proper_map_shiftUp w).mpr hp⟩, hcov'⟩, ?_⟩
  simp [headBlock]

lemma isConsec_insZero_shiftUp {n : ℕ} (t : rightTail n) :
    isConsec (n + 1) (insHead 0 (t.1.1.map shiftUp)) ∧
    n + 1 ∉ headBlock (insHead 0 (t.1.1.map shiftUp)) ∧
    headBlock (insHead 0 (t.1.1.map shiftUp)) ≠ {0} := by
  rcases t with ⟨⟨w, hw, hcov⟩, hn⟩
  rcases w with _ | ⟨b, w'⟩
  · exact False.elim (consec_ne_nil ⟨hw, hcov⟩ rfl)
  · dsimp [headBlock, List.map_cons, insHead] at hn ⊢
    have hcov_up : covered ((b :: w').map shiftUp) = Finset.Icc 1 (n + 1) := by
      rw [covered_map_shiftUp, hcov, shiftUp_Icc_zero]
    have hp_up : proper (shiftUp b :: w'.map shiftUp) :=
      (proper_map_shiftUp (b :: w')).mpr hw
    rcases hp_up with ⟨⟨z, hz⟩, hdisj_up, _, hp'_up⟩
    have h0_not_w : 0 ∉ covered (w'.map shiftUp) := by
      intro h0c
      have : 0 ∈ Finset.Icc 1 (n + 1) := hcov_up ▸ mem_union_right _ h0c
      rw [mem_Icc] at this; omega
    have hcov' : covered (insert 0 (shiftUp b) :: w'.map shiftUp) = Finset.Icc 0 (n + 1) := by
      ext x
      have hx := Finset.ext_iff.mp hcov_up x
      simp only [covered, List.map_cons, mem_union, mem_insert, mem_Icc] at hx ⊢
      constructor
      · rintro ((rfl | hxb) | hxc)
        · omega
        · have := hx.mp (Or.inl hxb); omega
        · have := hx.mp (Or.inr hxc); omega
      · intro hxn
        by_cases hx0 : x = 0
        · exact Or.inl (Or.inl hx0)
        · rcases hx.mpr ⟨by omega, hxn.2⟩ with hxb | hxc
          · exact Or.inl (Or.inr hxb)
          · exact Or.inr hxc
    have hdisj' : Disjoint (insert 0 (shiftUp b)) (covered (w'.map shiftUp)) :=
      Finset.disjoint_insert_left.mpr ⟨h0_not_w, hdisj_up⟩
    have hnot_n1 : n + 1 ∉ insert 0 (shiftUp b) := by
      simp only [mem_insert, shiftUp, mem_map, Function.Embedding.coeFn_mk]
      rintro (hbad | ⟨q, hqb, hqn⟩)
      · omega
      · have hqeq : q = n := by omega
        exact hn (hqeq ▸ hqb)
    have hne_zero : insert 0 (shiftUp b) ≠ {0} := by
      intro heq
      have hz0 : z ∈ ({0} : Finset ℕ) := heq ▸ mem_insert_of_mem hz
      rw [mem_singleton] at hz0
      subst hz0
      simp [shiftUp] at hz
    exact ⟨⟨⟨insert_nonempty _ _, hdisj', ⟨0, n + 1, by simpa using hcov'⟩, hp'_up⟩, hcov'⟩,
      hnot_n1, hne_zero⟩

def equivRightTail (n : ℕ) : rightTail (n + 1) ≃ consecutive n ⊕ rightTail n where
  toFun u :=
    if hb : headBlock u.1.1 = {0} then
      Sum.inl ⟨(tailBlocks u.1.1).map shiftDown, rightTail_single_tail u hb⟩
    else
      Sum.inr ⟨⟨(eraseHead 0 u.1.1).map shiftDown, (rightTail_erase_tail u hb).1⟩,
        (rightTail_erase_tail u hb).2⟩
  invFun s := match s with
    | Sum.inl v =>
      ⟨⟨{0} :: v.1.map shiftUp, (isConsec_zero_cons_shiftUp v.2).1⟩,
        (isConsec_zero_cons_shiftUp v.2).2⟩
    | Sum.inr t =>
      ⟨⟨insHead 0 (t.1.1.map shiftUp), (isConsec_insZero_shiftUp t).1⟩,
        (isConsec_insZero_shiftUp t).2.1⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    have h0b := rightTail_zero_mem_head u
    dsimp only
    split_ifs with hb
    · change {0} :: ((tailBlocks u.1.1).map shiftDown).map shiftUp = u.1.1
      rcases h : u.1.1 with _ | ⟨b, w'⟩
      · exact False.elim (consec_ne_nil u.1.2 h)
      · have hcov := u.1.2.2
        have hw := u.1.2.1
        rw [h] at hb hcov hw
        dsimp [headBlock, tailBlocks] at hb ⊢
        subst hb
        rcases hw with ⟨_, hdisj, _, _⟩
        have h0not : 0 ∉ covered w' := Finset.disjoint_left.mp hdisj (mem_singleton_self 0)
        have hcov' : covered w' = Finset.Icc 1 (n + 1) := by
          ext x
          have hx := Finset.ext_iff.mp hcov x
          simp only [covered, mem_union, mem_singleton, mem_Icc] at hx ⊢
          constructor
          · intro hxc; have : x ≠ 0 := fun h0 => h0not (h0 ▸ hxc); have := hx.mp (Or.inr hxc); omega
          · intro hxn; rcases hx.mpr ⟨by omega, hxn.2⟩ with rfl | hxc <;> [omega; exact hxc]
        rw [map_shiftUp_shiftDown_of_cov hcov']
    · change insHead 0 (((eraseHead 0 u.1.1).map shiftDown).map shiftUp) = u.1.1
      rcases h : u.1.1 with _ | ⟨b, w'⟩
      · exact False.elim (consec_ne_nil u.1.2 h)
      · have hcov := u.1.2.2
        have hw := u.1.2.1
        rw [h] at h0b hcov hw
        dsimp [headBlock, eraseHead] at h0b ⊢
        rcases hw with ⟨_, hdisj, _, _⟩
        have h0not : 0 ∉ covered w' := Finset.disjoint_left.mp hdisj h0b
        have hcov' : covered (b.erase 0 :: w') = Finset.Icc 1 (n + 1) := by
          ext x
          have hx := Finset.ext_iff.mp hcov x
          simp only [covered, mem_union, mem_erase, mem_Icc] at hx ⊢
          constructor
          · rintro (⟨hx0, hxb⟩ | hxc)
            · have := hx.mp (Or.inl hxb); omega
            · have : x ≠ 0 := fun h0 => h0not (h0 ▸ hxc); have := hx.mp (Or.inr hxc); omega
          · intro hxn
            rcases hx.mpr ⟨by omega, hxn.2⟩ with hxb | hxc
            · exact Or.inl ⟨by omega, hxb⟩
            · exact Or.inr hxc
        rw [map_shiftUp_shiftDown_of_cov hcov']
        dsimp [insHead]
        rw [Finset.insert_erase h0b]
  right_inv s := by
    rcases s with ⟨v, hv⟩ | t
    · have hb : headBlock ({0} :: v.map shiftUp) = {0} := rfl
      dsimp only
      rw [dif_pos hb]
      congr 1; apply Subtype.ext
      dsimp [tailBlocks]
      rw [List.map_map]
      have : shiftDown ∘ shiftUp = id := funext shiftDown_shiftUp
      rw [this, List.map_id]
    · rcases t with ⟨⟨w, hw⟩, hn⟩
      have hne : headBlock (insHead 0 (w.map shiftUp)) ≠ {0} :=
        (isConsec_insZero_shiftUp ⟨⟨w, hw⟩, hn⟩).2.2
      dsimp only
      rw [dif_neg hne]
      congr 1; apply Subtype.ext; apply Subtype.ext
      rcases w with _ | ⟨b, w'⟩
      · exact False.elim (consec_ne_nil hw rfl)
      · simp only [List.map_cons, insHead, eraseHead]
        have h0not : 0 ∉ shiftUp b := by simp [shiftUp]
        rw [Finset.erase_insert h0not]
        change ((b :: w').map shiftUp).map shiftDown = b :: w'
        rw [List.map_map]
        have : shiftDown ∘ shiftUp = id := funext shiftDown_shiftUp
        rw [this, List.map_id]

def equivConsec (n : ℕ) :
    consecutive (n + 1) ≃ (consecutive n ⊕ consecutive n) ⊕ (consecutive n ⊕ rightTail n) :=
  (Equiv.sumCompl (fun u : consecutive (n + 1) => n + 1 ∈ headBlock u.1)).symm.trans
    (Equiv.sumCongr (equivLeftHead n) (equivRightTail n))

def rgSeq : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => (3 * (rgSeq n).1 + (rgSeq n).2, (rgSeq n).1 + (rgSeq n).2)

lemma rgSeq_eq_sequence : ∀ n,
    (rgSeq n).1 = sequence n ∧ 3 * (rgSeq n).1 + (rgSeq n).2 = sequence (n + 1)
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := rgSeq_eq_sequence n
    refine ⟨ih2, ?_⟩
    change 3 * (rgSeq (n + 1)).1 + (rgSeq (n + 1)).2 = 4 * sequence (n + 1) - 2 * sequence n
    simp only [rgSeq]
    omega

def equivRG : ∀ n, (restricted n ≃ Fin (rgSeq n).1) × (gap n ≃ Fin (rgSeq n).2)
  | 0 => (equivRestrZero, equivGapZero)
  | n + 1 =>
    let ⟨eR, eG⟩ := equivRG n
    let eR' := ((equivRestr n).trans
      (Equiv.sumCongr (Equiv.sumCongr eR eR) (Equiv.sumCongr eR eG))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by dsimp [rgSeq]; omega))))
    let eG' := ((equivGap n).trans (Equiv.sumCongr eR eG)).trans finSumFinEquiv
    (eR', eG')

def equivCT : ∀ n, (consecutive n ≃ Fin (rgSeq n).1) × (rightTail n ≃ Fin (rgSeq n).2)
  | 0 => (equivConsecZero, equivRightTailZero)
  | n + 1 =>
    let ⟨eC, eT⟩ := equivCT n
    let eC' := ((equivConsec n).trans
      (Equiv.sumCongr (Equiv.sumCongr eC eC) (Equiv.sumCongr eC eT))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCongr (by dsimp [rgSeq]; omega))))
    let eT' := ((equivRightTail n).trans (Equiv.sumCongr eC eT)).trans finSumFinEquiv
    (eC', eT')

theorem main : ∀ n : ℕ, Nat.card (restricted n) = Nat.card (consecutive n) ∧
    Nat.card (restricted n) = sequence n := by
  intro n
  have hr : Nat.card (restricted n) = sequence n := by
    rw [Nat.card_congr (equivRG n).1, Nat.card_fin, (rgSeq_eq_sequence n).1]
  have hc : Nat.card (consecutive n) = sequence n := by
    rw [Nat.card_congr (equivCT n).1, Nat.card_fin, (rgSeq_eq_sequence n).1]
  exact ⟨hr.trans hc.symm, hr⟩

end
end A007052Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007052.main :=
  A007052Proof.main
