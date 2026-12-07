import OMAStatements.S_oeis_a180987

/-! Each column is an initial segment of ones. Subtracting the column index
from its height changes strictly increasing heights into weakly increasing
heights. Complementing the entries then reverses both lexicographic orders. -/

namespace Ferrers

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Mat (n k : ℕ) := Fin n → Bits k
variable {n k d : ℕ} {s : Bool} {M : Mat n k}

def LexLE (a b : Bits d) :=
  ∀ j, a j = true → b j = false → ∃ i < j, a i = false ∧ b i = true

def Shape (s : Bool) (M : Mat n k) :=
  (∀ i p, i < p → LexLE (M p) (M i)) ∧
  (∀ j l, j < l → LexLE (fun i => M i j) (fun i => M i l) ∧
    (s = true → (fun i => M i j) ≠ (fun i => M i l)))

lemma row (h : Shape s M) (i : Fin n) :
    ∀ j l, j < l → M i j = true → M i l = false → False := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction with
  | h i ih =>
    intro j l hjl hj hl
    obtain ⟨p, hp, hpj, hpl⟩ := (h.2 j l hjl).1 i hj hl
    obtain ⟨q, hq, _, hpq⟩ := h.1 p i hp j hj hpj
    exact ih p hp q j hq hpq hpj

def height (c : Bits n) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => c i = true)).card, by simpa using Finset.card_filter_le Finset.univ (fun i => c i = true)⟩

def heights (M : Mat n k) (j : Fin k) := height fun i => M i j

def fill (f : Fin k → Fin (n+1)) (i : Fin n) (j : Fin k) := decide (i.val < (f j).val)

lemma restore (h : Shape s M) : fill (heights M) = M := by
  funext i j
  have down (p q : Fin n) (hpq : q ≤ p) (hp : M p j = true) : M q j = true := by
    rcases hpq.lt_or_eq with hqp | rfl
    · by_contra! hq
      have hf := Bool.eq_false_of_not_eq_true hq
      obtain ⟨l, hl, _, he⟩ := h.1 q p hqp j hp hf
      exact row h q l j hl he hf
    · exact hp
  have hh := Fin.lt_card_filter_univ_iff_apply_of_imp (j := i) (fun r => M r j = true) down
  cases e : M i j <;> simp_all [fill, heights, height]

lemma recover (f : Fin k → Fin (n+1)) : heights (fill f) = f := by
  funext j
  apply Fin.ext
  simp [heights, height, fill, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ (f j).isLt)]

lemma mono (h : Shape s M) : Monotone (heights M) := by
  intro j l hjl
  rcases hjl.lt_or_eq with hjl | rfl
  · unfold heights height
    apply Fin.mk_le_mk.2
    apply Finset.card_le_card (Finset.monotone_filter_right _ ?_)
    intro i _ hi
    by_contra! hl
    exact row h i j l hjl hi (Bool.eq_false_of_not_eq_true hl)
  · rfl

lemma strict (h : Shape true M) : StrictMono (heights M) := by
  intro j l hjl
  refine lt_of_le_of_ne (mono h hjl.le) fun he => (h.2 j l hjl).2 rfl ?_
  rw [← restore h]
  exact congrArg (fun (t : Fin (n+1)) (i : Fin n) => decide (i.val < t.val)) he

lemma shape (f : Fin k → Fin (n+1)) (hm : Monotone f)
    (hs : s = true → StrictMono f) : Shape s (fill f) := by
  constructor
  · intro i p hip j hp hj
    simp [fill] at hp hj
    omega
  · intro j l hjl
    constructor
    · intro i hj hl
      have := hm hjl.le
      simp [fill] at hj hl
      omega
    · intro hb he
      apply (hs hb hjl).ne
      rw [← recover f]
      exact congrArg height he

def strictHeights (n k : ℕ) :
    {M : Mat n k // Shape true M} ≃ {f : Fin k → Fin (n+1) // StrictMono f} where
  toFun M := ⟨_, strict M.2⟩
  invFun f := ⟨_, shape f.1 f.2.monotone (fun _ => f.2)⟩
  left_inv M := Subtype.ext (restore M.2)
  right_inv f := Subtype.ext (recover f.1)

def weakHeights (n k : ℕ) :
    {M : Mat n k // Shape false M} ≃ {f : Fin k → Fin (n+1) // Monotone f} where
  toFun M := ⟨_, mono M.2⟩
  invFun f := ⟨_, shape f.1 f.2 (by simp)⟩
  left_inv M := Subtype.ext (restore M.2)
  right_inv f := Subtype.ext (recover f.1)

lemma heightGap (f : Fin k → Fin (n+1)) (hf : StrictMono f)
    (i j : Fin k) (hij : i ≤ j) : (f i).val + (j.val - i.val) ≤ (f j).val := by
  have maps : Set.MapsTo f (Finset.Ico i j) (Finset.Ico (f i) (f j)) := by
    simpa [Set.MapsTo, Finset.mem_Ico] using fun x (h₁ : i ≤ x) (h₂ : x < j) =>
      And.intro (hf.monotone h₁) (hf h₂)
  have h := Finset.card_le_card_of_injOn f maps hf.injective.injOn
  simp only [Fin.card_Ico] at h
  have bound : (f i).val ≤ (f j).val := hf.monotone hij
  omega

def heightShift (hk : k ≤ n) :
    {h : Fin k → Fin (n+1) // StrictMono h} ≃
      {h : Fin k → Fin ((n-k+1)+1) // Monotone h} where
  toFun h := ⟨fun i => ⟨h.1 i - i, by
    have := heightGap h.1 h.2 i ⟨k-1, Nat.sub_one_lt_of_lt i.2⟩ (Nat.le_sub_one_of_lt i.2)
    have := (h.1 ⟨k-1, Nat.sub_one_lt_of_lt i.2⟩).2
    simp only at *
    omega⟩, fun i j hij => Fin.mk_le_mk.2 <| by
    have := heightGap h.1 h.2 i j hij
    have : i.val ≤ j := hij
    omega⟩
  invFun h := ⟨fun i => ⟨h.1 i + i, by omega⟩, fun i j hij => Fin.mk_lt_mk.2 <| by
    have : h.1 i ≤ h.1 j := h.2 hij.le
    have : i.val < j := hij
    omega⟩
  left_inv h := Subtype.ext <| funext fun i => Fin.ext <| Nat.sub_add_cancel <| by
    have := heightGap h.1 h.2 ⟨0, i.pos⟩ i (Nat.zero_le _)
    simp at this
    omega
  right_inv h := Subtype.ext <| funext fun i => Fin.ext <| Nat.add_sub_cancel ..

theorem lexBridge (a b : Fin d → Bool) :
    toLex a ≤ toLex b ↔ LexLE a b := by
  constructor
  · intro hab j ha hb
    rcases lt_or_eq_of_le hab with h | h
    · obtain ⟨i, hp, hi⟩ := h
      change a i < b i at hi
      obtain ⟨hai, hbi⟩ := Bool.lt_iff.mp hi
      refine ⟨i, ?_, hai, hbi⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · simp_all
      · have he : a j = b j := hp j h
        simp_all
    · have h' : a = b := toLex_inj.mp h
      simp_all
  · intro h
    by_contra! hba
    obtain ⟨j, hp, hj⟩ := hba
    change b j < a j at hj
    obtain ⟨hbj, haj⟩ := Bool.lt_iff.mp hj
    obtain ⟨i, hij, ha, hb⟩ := h j haj hbj
    have he : b i = a i := hp i hij
    simp_all

theorem flipLex (a b : Fin d → Bool) :
    LexLE (fun i => !(a i)) (fun i => !(b i)) ↔ LexLE b a := by
  simp only [LexLE, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true]
  constructor <;> intro h j ha hb <;>
    obtain ⟨i, hi, hbits⟩ := h j hb ha <;> exact ⟨i, hi, hbits.symm⟩

end Ferrers

open Ferrers

theorem OMA.solution : type_of% @OMA.S_oeis_a180987.main := by
  intro n k _ hk
  apply Set.ncard_congr'
  exact (Equiv.subtypeEquivRight fun M => by
    simp only [Set.mem_ofPred_eq, Shape, lexBridge, fun a b : Fin n → Bool =>
      show toLex a < toLex b ↔ toLex a ≤ toLex b ∧ toLex a ≠ toLex b from lt_iff_le_and_ne, ne_eq, toLex_inj, true_implies]).trans <| (strictHeights n k).trans <| (heightShift hk).trans <|
    (weakHeights (n - k + 1) k).symm.trans (Equiv.subtypeEquiv
      (Function.Involutive.toPerm (fun (M : Mat _ k) i j => !M i j) fun M => by simp)
      fun M => by
        simp only [Shape, Function.Involutive.toPerm, Equiv.coe_fn_mk, Bool.false_eq_true,
          false_implies, and_true, Set.mem_ofPred_eq, lexBridge, flipLex]).symm
