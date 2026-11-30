import OMAStatements.S_mo_475156

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Mo475156Proof

open Finset OMA.S_mo_475156

def isProper (i : Fin 8) : Prop := 1 ≤ i.val ∧ i.val ≤ 6
def has1 (i : Fin 8) : Prop := 1 ≤ i.val ∧ i.val ≤ 4
def has2 (i : Fin 8) : Prop := 3 ≤ i.val ∧ i.val ≤ 6

instance (i : Fin 8) : Decidable (isProper i) := inferInstanceAs (Decidable (_ ∧ _))
instance (i : Fin 8) : Decidable (has1 i) := inferInstanceAs (Decidable (_ ∧ _))
instance (i : Fin 8) : Decidable (has2 i) := inferInstanceAs (Decidable (_ ∧ _))

def nBit (i : Fin 8) : ℕ := if isProper i then 2 else 1
def n1 (i : Fin 8) : ℕ := if has1 i then 6 else 1
def n2 (i : Fin 8) : ℕ := if has2 i then 6 else 1

private lemma nBit_pos (i : Fin 8) : 0 < nBit i := by unfold nBit; split_ifs <;> omega
private lemma n1_pos (i : Fin 8) : 0 < n1 i := by unfold n1; split_ifs <;> omega
private lemma n2_pos (i : Fin 8) : 0 < n2 i := by unfold n2; split_ifs <;> omega

abbrev Layer (i : Fin 8) : Type := Fin (nBit i) × Fin (n1 i) × Fin (n2 i)

def myRel {i j : Fin 8} (x : Layer i) (y : Layer j) : Prop :=
  (i = j ∧ x.1.val = y.1.val ∧ x.2.1.val = y.2.1.val ∧ x.2.2.val = y.2.2.val) ∨
  (i < j ∧
    (has1 i ∧ has1 j → x.2.1.val = y.2.1.val) ∧
    (has2 i ∧ has2 j → x.2.2.val = y.2.2.val))

private lemma myRel_mono {i j : Fin 8} {x : Layer i} {y : Layer j} (h : myRel x y) : i ≤ j := by
  rcases h with ⟨rfl, _⟩ | ⟨hlt, _⟩
  · exact le_rfl
  · exact le_of_lt hlt

private lemma myRel_same {i : Fin 8} (x y : Layer i) : myRel x y ↔ x = y := by
  constructor
  · rintro (⟨_, h0, h1, h2⟩ | ⟨hlt, _⟩)
    · exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact absurd hlt (lt_irrefl _)
  · rintro rfl
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩

private lemma myRel_trans {i j k : Fin 8} {x : Layer i} {y : Layer j} {z : Layer k}
    (hxy : myRel x y) (hyz : myRel y z) : myRel x z := by
  rcases hxy with ⟨rfl, h0, h1, h2⟩ | ⟨hij, hxy1, hxy2⟩
  · have hxeq : x = y := Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
    rwa [hxeq]
  · rcases hyz with ⟨rfl, h0, h1, h2⟩ | ⟨hjk, hyz1, hyz2⟩
    · have hyeq : y = z := Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1) (Fin.ext h2))
      rw [← hyeq]
      exact Or.inr ⟨hij, hxy1, hxy2⟩
    · right
      refine ⟨lt_trans hij hjk, ?_, ?_⟩
      · rintro ⟨hi1, hk1⟩
        have hj1 : has1 j := by
          simp only [has1] at hi1 hk1 ⊢
          have : i.val < j.val := hij
          have : j.val < k.val := hjk
          omega
        exact (hxy1 ⟨hi1, hj1⟩).trans (hyz1 ⟨hj1, hk1⟩)
      · rintro ⟨hi2, hk2⟩
        have hj2 : has2 j := by
          simp only [has2] at hi2 hk2 ⊢
          have : i.val < j.val := hij
          have : j.val < k.val := hjk
          omega
        exact (hxy2 ⟨hi2, hj2⟩).trans (hyz2 ⟨hj2, hk2⟩)

private lemma myRel_bot_le {i : Fin 8} (x : Layer i) :
    myRel (i := (0 : Fin 8)) (⟨0, nBit_pos 0⟩, ⟨0, n1_pos 0⟩, ⟨0, n2_pos 0⟩) x := by
  by_cases hi : i = 0
  · subst hi
    left
    have h0 : x.1.val = 0 := by have := x.1.isLt; have : nBit 0 = 1 := rfl; omega
    have h1 : x.2.1.val = 0 := by have := x.2.1.isLt; have : n1 0 = 1 := rfl; omega
    have h2 : x.2.2.val = 0 := by have := x.2.2.isLt; have : n2 0 = 1 := rfl; omega
    exact ⟨rfl, h0.symm, h1.symm, h2.symm⟩
  · right
    have hlt : (0 : Fin 8) < i := Fin.pos_iff_ne_zero.mpr hi
    refine ⟨hlt, ?_, ?_⟩
    · rintro ⟨h, _⟩; simp [has1] at h
    · rintro ⟨h, _⟩; simp [has2] at h

private lemma myRel_le_top {i : Fin 8} (x : Layer i) :
    myRel (j := Fin.last 7) x (⟨0, nBit_pos (Fin.last 7)⟩, ⟨0, n1_pos (Fin.last 7)⟩, ⟨0, n2_pos (Fin.last 7)⟩) := by
  by_cases hi : i = Fin.last 7
  · subst hi
    left
    have h0 : x.1.val = 0 := by have := x.1.isLt; have : nBit (Fin.last 7) = 1 := rfl; omega
    have h1 : x.2.1.val = 0 := by have := x.2.1.isLt; have : n1 (Fin.last 7) = 1 := rfl; omega
    have h2 : x.2.2.val = 0 := by have := x.2.2.isLt; have : n2 (Fin.last 7) = 1 := rfl; omega
    exact ⟨rfl, h0, h1, h2⟩
  · right
    have hlt : i < Fin.last 7 := lt_of_le_of_ne (Fin.le_last i) hi
    refine ⟨hlt, ?_, ?_⟩
    · rintro ⟨_, h⟩; simp [has1] at h
    · rintro ⟨_, h⟩; simp [has2] at h

private lemma myRel_interpolate {i j : Fin 8} (k : Fin 8) {x : Layer i} {y : Layer j}
    (hxy : myRel x y) (hik : i ≤ k) (hkj : k ≤ j) :
    ∃ z : Layer k, myRel x z ∧ myRel z y := by
  by_cases hik_eq : i = k
  · subst hik_eq
    exact ⟨x, (myRel_same x x).mpr rfl, hxy⟩
  by_cases hkj_eq : k = j
  · subst hkj_eq
    exact ⟨y, hxy, (myRel_same y y).mpr rfl⟩
  have hik_lt : i < k := lt_of_le_of_ne hik hik_eq
  have hkj_lt : k < j := lt_of_le_of_ne hkj hkj_eq
  have hij_lt : i < j := lt_trans hik_lt hkj_lt
  have hxy' : (has1 i ∧ has1 j → x.2.1.val = y.2.1.val) ∧
      (has2 i ∧ has2 j → x.2.2.val = y.2.2.val) := by
    rcases hxy with ⟨rfl, _⟩ | ⟨_, h1, h2⟩
    · exact absurd hij_lt (lt_irrefl _)
    · exact ⟨h1, h2⟩
  let z1 : Fin (n1 k) :=
    if hk1 : has1 k then
      if hi1 : has1 i then ⟨x.2.1.val, by have := x.2.1.isLt; simp [n1, hk1, hi1] at this ⊢; exact this⟩
      else if hj1 : has1 j then ⟨y.2.1.val, by have := y.2.1.isLt; simp [n1, hk1, hj1] at this ⊢; exact this⟩
      else ⟨0, n1_pos k⟩
    else ⟨0, n1_pos k⟩
  let z2 : Fin (n2 k) :=
    if hk2 : has2 k then
      if hi2 : has2 i then ⟨x.2.2.val, by have := x.2.2.isLt; simp [n2, hk2, hi2] at this ⊢; exact this⟩
      else if hj2 : has2 j then ⟨y.2.2.val, by have := y.2.2.isLt; simp [n2, hk2, hj2] at this ⊢; exact this⟩
      else ⟨0, n2_pos k⟩
    else ⟨0, n2_pos k⟩
  refine ⟨(⟨0, nBit_pos k⟩, z1, z2), ?_, ?_⟩
  · right
    refine ⟨hik_lt, ?_, ?_⟩
    · rintro ⟨hi1, hk1⟩; simp [z1, hk1, hi1]
    · rintro ⟨hi2, hk2⟩; simp [z2, hk2, hi2]
  · right
    refine ⟨hkj_lt, ?_, ?_⟩
    · rintro ⟨hk1, hj1⟩
      by_cases hi1 : has1 i
      · simp [z1, hk1, hi1, hxy'.1 ⟨hi1, hj1⟩]
      · simp [z1, hk1, hi1, hj1]
    · rintro ⟨hk2, hj2⟩
      by_cases hi2 : has2 i
      · simp [z2, hk2, hi2, hxy'.2 ⟨hi2, hj2⟩]
      · simp [z2, hk2, hi2, hj2]

def P6 : Ranked 6 where
  V := Layer
  fin := fun _ => inferInstance
  rel := myRel
  mono := myRel_mono
  same := myRel_same
  trans := myRel_trans
  bot := (⟨0, nBit_pos 0⟩, ⟨0, n1_pos 0⟩, ⟨0, n2_pos 0⟩)
  top := (⟨0, nBit_pos (Fin.last 7)⟩, ⟨0, n1_pos (Fin.last 7)⟩, ⟨0, n2_pos (Fin.last 7)⟩)
  bot_le := myRel_bot_le
  le_top := myRel_le_top
  interpolate := myRel_interpolate

def ivFormula (i j k : Fin 8) : ℕ :=
  if k < i ∨ j < k then 0
  else if k = i ∨ k = j then 1
  else 2 * (if has1 k ∧ ¬ has1 i ∧ ¬ has1 j then 6 else 1) *
           (if has2 k ∧ ¬ has2 i ∧ ¬ has2 j then 6 else 1)

private lemma card_fin_eq (m : ℕ) (v : Fin m) :
    Fintype.card {a : Fin m // a.val = v.val} = 1 := by
  have heq : {a : Fin m // a.val = v.val} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨v, rfl⟩
      left_inv := fun ⟨a, ha⟩ => Subtype.ext (Fin.ext ha.symm)
      right_inv := fun () => rfl }
  rw [Fintype.card_congr heq, Fintype.card_unit]

private lemma card_fin_true (m : ℕ) : Fintype.card { _a : Fin m // True } = m := by
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Fintype.card_fin]

private lemma intervalSize_P6 {i j : Fin 8} (x : Layer i) (y : Layer j)
    (hij : i < j) (hxy : myRel x y) (k : Fin 8) :
    intervalSize P6 x y k = ivFormula i j k := by
  classical
  unfold intervalSize
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {z : Layer k // myRel x z ∧ myRel z y} = ivFormula i j k
  unfold ivFormula
  by_cases hout : k < i ∨ j < k
  · rw [if_pos hout]
    have : IsEmpty {z : Layer k // myRel x z ∧ myRel z y} := by
      refine ⟨fun ⟨z, hxz, hzy⟩ => ?_⟩
      have h1 := myRel_mono hxz
      have h2 := myRel_mono hzy
      rcases hout with h | h
      · exact absurd (lt_of_lt_of_le h h1) (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le h h2) (lt_irrefl _)
    exact Fintype.card_eq_zero
  · rw [if_neg hout]
    push Not at hout
    by_cases hend : k = i ∨ k = j
    · rw [if_pos hend]
      rcases hend with rfl | rfl
      · have heq : {z : Layer k // myRel x z ∧ myRel z y} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨x, (myRel_same x x).mpr rfl, hxy⟩
            left_inv := fun ⟨z, hxz, _⟩ => Subtype.ext ((myRel_same x z).mp hxz)
            right_inv := fun () => rfl }
        rw [Fintype.card_congr heq, Fintype.card_unit]
      · have heq : {z : Layer k // myRel x z ∧ myRel z y} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ => ⟨y, hxy, (myRel_same y y).mpr rfl⟩
            left_inv := fun ⟨z, _, hzy⟩ => Subtype.ext ((myRel_same z y).mp hzy).symm
            right_inv := fun () => rfl }
        rw [Fintype.card_congr heq, Fintype.card_unit]
    · rw [if_neg hend]
      push Not at hend
      have hik : i < k := lt_of_le_of_ne hout.1 hend.1.symm
      have hkj : k < j := lt_of_le_of_ne hout.2 hend.2
      have hk_prop : isProper k := by
        simp only [isProper]
        have : i.val < k.val := hik
        have : k.val < j.val := hkj
        have : j.val < 8 := j.isLt
        omega
      have hxy12 : (has1 i ∧ has1 j → x.2.1.val = y.2.1.val) ∧
          (has2 i ∧ has2 j → x.2.2.val = y.2.2.val) := by
        rcases hxy with ⟨rfl, _⟩ | ⟨_, h1, h2⟩
        · exact absurd hij (lt_irrefl _)
        · exact ⟨h1, h2⟩
      -- Decompose the subtype into 3 independent coordinates!
      let P1 (a : Fin (n1 k)) : Prop :=
        (has1 i ∧ has1 k → x.2.1.val = a.val) ∧ (has1 k ∧ has1 j → a.val = y.2.1.val)
      let P2 (b : Fin (n2 k)) : Prop :=
        (has2 i ∧ has2 k → x.2.2.val = b.val) ∧ (has2 k ∧ has2 j → b.val = y.2.2.val)
      have heq : {z : Layer k // myRel x z ∧ myRel z y} ≃
          Fin (nBit k) × {a : Fin (n1 k) // P1 a} × {b : Fin (n2 k) // P2 b} :=
        { toFun := fun ⟨z, hxz, hzy⟩ =>
            (z.1,
             ⟨z.2.1,
              (by rcases hxz with ⟨h, _⟩ | ⟨_, h1, _⟩
                  · exact absurd h (ne_of_lt hik)
                  · exact h1),
              (by rcases hzy with ⟨h, _⟩ | ⟨_, h1, _⟩
                  · exact absurd h (ne_of_lt hkj)
                  · exact h1)⟩,
             ⟨z.2.2,
              (by rcases hxz with ⟨h, _⟩ | ⟨_, _, h2⟩
                  · exact absurd h (ne_of_lt hik)
                  · exact h2),
              (by rcases hzy with ⟨h, _⟩ | ⟨_, _, h2⟩
                  · exact absurd h (ne_of_lt hkj)
                  · exact h2)⟩)
          invFun := fun ⟨b0, ⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩ =>
            ⟨(b0, a, b), Or.inr ⟨hik, ha1, hb1⟩, Or.inr ⟨hkj, ha2, hb2⟩⟩
          left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl }
      rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      have hc0 : nBit k = 2 := by simp [nBit, hk_prop]
      have hc1 : Fintype.card {a : Fin (n1 k) // P1 a} =
          if has1 k ∧ ¬ has1 i ∧ ¬ has1 j then 6 else 1 := by
        by_cases hk1 : has1 k
        · by_cases hi1 : has1 i
          · simp only [hk1, hi1, not_true_eq_false, false_and, and_false, ↓reduceIte]
            have hiff : ∀ a : Fin (n1 k), P1 a ↔ a.val = x.2.1.val := by
              intro a
              simp only [P1, hk1, hi1, true_and, true_implies]
              constructor
              · intro h; exact h.1.symm
              · intro h; refine ⟨h.symm, fun hj1 => h.trans (hxy12.1 ⟨hi1, hj1⟩)⟩
            have hxlt : x.2.1.val < n1 k := by
              have := x.2.1.isLt; simp [n1, hi1, hk1] at this ⊢; exact this
            rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
            exact card_fin_eq (n1 k) ⟨x.2.1.val, hxlt⟩
          · by_cases hj1 : has1 j
            · simp only [hk1, hi1, hj1, not_true_eq_false, and_false, ↓reduceIte]
              have hiff : ∀ a : Fin (n1 k), P1 a ↔ a.val = y.2.1.val := by
                intro a
                simp only [P1, hk1, hi1, hj1, false_and, true_and, IsEmpty.forall_iff, true_implies]
              have hylt : y.2.1.val < n1 k := by
                have := y.2.1.isLt; simp [n1, hj1, hk1] at this ⊢; exact this
              rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
              exact card_fin_eq (n1 k) ⟨y.2.1.val, hylt⟩
            · simp only [hk1, hi1, hj1, not_false_eq_true, and_self, ↓reduceIte]
              have htriv : ∀ a : Fin (n1 k), P1 a ↔ True := by
                intro a; simp [P1, hi1, hj1]
              rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
              simp [n1, hk1]
        · simp only [hk1, false_and, ↓reduceIte]
          have htriv : ∀ a : Fin (n1 k), P1 a ↔ True := by
            intro a; simp [P1, hk1]
          rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
          simp [n1, hk1]
      have hc2 : Fintype.card {b : Fin (n2 k) // P2 b} =
          if has2 k ∧ ¬ has2 i ∧ ¬ has2 j then 6 else 1 := by
        by_cases hk2 : has2 k
        · by_cases hi2 : has2 i
          · simp only [hk2, hi2, not_true_eq_false, false_and, and_false, ↓reduceIte]
            have hiff : ∀ b : Fin (n2 k), P2 b ↔ b.val = x.2.2.val := by
              intro b
              simp only [P2, hk2, hi2, true_and, true_implies]
              constructor
              · intro h; exact h.1.symm
              · intro h; refine ⟨h.symm, fun hj2 => h.trans (hxy12.2 ⟨hi2, hj2⟩)⟩
            have hxlt : x.2.2.val < n2 k := by
              have := x.2.2.isLt; simp [n2, hi2, hk2] at this ⊢; exact this
            rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
            exact card_fin_eq (n2 k) ⟨x.2.2.val, hxlt⟩
          · by_cases hj2 : has2 j
            · simp only [hk2, hi2, hj2, not_true_eq_false, and_false, ↓reduceIte]
              have hiff : ∀ b : Fin (n2 k), P2 b ↔ b.val = y.2.2.val := by
                intro b
                simp only [P2, hk2, hi2, hj2, false_and, true_and, IsEmpty.forall_iff, true_implies]
              have hylt : y.2.2.val < n2 k := by
                have := y.2.2.isLt; simp [n2, hj2, hk2] at this ⊢; exact this
              rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
              exact card_fin_eq (n2 k) ⟨y.2.2.val, hylt⟩
            · simp only [hk2, hi2, hj2, not_false_eq_true, and_self, ↓reduceIte]
              have htriv : ∀ b : Fin (n2 k), P2 b ↔ True := by
                intro b; simp [P2, hi2, hj2]
              rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
              simp [n2, hk2]
        · simp only [hk2, false_and, ↓reduceIte]
          have htriv : ∀ b : Fin (n2 k), P2 b ↔ True := by
            intro b; simp [P2, hk2]
          rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
          simp [n2, hk2]
      rw [hc0, hc1, hc2, mul_assoc]

private lemma ivFormula_eulerian :
    ∀ i j : Fin 8, i < j → ∑ k : Fin 8, (-1 : ℤ) ^ k.val * (ivFormula i j k : ℤ) = 0 := by
  decide

private lemma P6_eulerian : Eulerian P6 := by
  intro i j x y hij hxy
  have hcongr : ∀ k : Fin 8,
      (-1 : ℤ) ^ k.val * (intervalSize P6 x y k : ℤ) =
      (-1 : ℤ) ^ k.val * (ivFormula i j k : ℤ) := by
    intro k
    rw [intervalSize_P6 x y hij hxy k]
  rw [Finset.sum_congr rfl (fun k _ => hcongr k)]
  exact ivFormula_eulerian i j hij

def predCount (i j : Fin 8) : ℕ :=
  2 * (if has1 i ∧ ¬ has1 j then 6 else 1) * (if has2 i ∧ ¬ has2 j then 6 else 1)

private lemma pred_card {i j : Fin 8} (hi0 : 0 < i) (hij : i < j) (y : Layer j) :
    Nat.card {x : Layer i // myRel x y} = predCount i j := by
  classical
  rw [Nat.card_eq_fintype_card]
  have hi_prop : isProper i := by
    simp only [isProper]
    have : 0 < i.val := hi0
    have : i.val < j.val := hij
    have : j.val < 8 := j.isLt
    omega
  let Q1 (a : Fin (n1 i)) : Prop := has1 i ∧ has1 j → a.val = y.2.1.val
  let Q2 (b : Fin (n2 i)) : Prop := has2 i ∧ has2 j → b.val = y.2.2.val
  have heq : {x : Layer i // myRel x y} ≃
      Fin (nBit i) × {a : Fin (n1 i) // Q1 a} × {b : Fin (n2 i) // Q2 b} :=
    { toFun := fun ⟨x, hxy⟩ =>
        (x.1,
         ⟨x.2.1, by rcases hxy with ⟨h, _⟩ | ⟨_, h1, _⟩; exact absurd h (ne_of_lt hij); exact h1⟩,
         ⟨x.2.2, by rcases hxy with ⟨h, _⟩ | ⟨_, _, h2⟩; exact absurd h (ne_of_lt hij); exact h2⟩)
      invFun := fun ⟨b0, ⟨a, ha⟩, ⟨b, hb⟩⟩ => ⟨(b0, a, b), Or.inr ⟨hij, ha, hb⟩⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
  have hc0 : nBit i = 2 := by simp [nBit, hi_prop]
  have hc1 : Fintype.card {a : Fin (n1 i) // Q1 a} = if has1 i ∧ ¬ has1 j then 6 else 1 := by
    by_cases hi1 : has1 i
    · by_cases hj1 : has1 j
      · simp only [hi1, hj1, not_true_eq_false, and_false, ↓reduceIte]
        have hiff : ∀ a : Fin (n1 i), Q1 a ↔ a.val = y.2.1.val := by
          intro a; simp [Q1, hi1, hj1]
        have hylt : y.2.1.val < n1 i := by
          have := y.2.1.isLt; simp [n1, hi1, hj1] at this ⊢; exact this
        rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
        exact card_fin_eq (n1 i) ⟨y.2.1.val, hylt⟩
      · simp only [hi1, hj1, not_false_eq_true, and_self, ↓reduceIte]
        have htriv : ∀ a : Fin (n1 i), Q1 a ↔ True := by intro a; simp [Q1, hj1]
        rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
        simp [n1, hi1]
    · simp only [hi1, false_and, ↓reduceIte]
      have htriv : ∀ a : Fin (n1 i), Q1 a ↔ True := by intro a; simp [Q1, hi1]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
      simp [n1, hi1]
  have hc2 : Fintype.card {b : Fin (n2 i) // Q2 b} = if has2 i ∧ ¬ has2 j then 6 else 1 := by
    by_cases hi2 : has2 i
    · by_cases hj2 : has2 j
      · simp only [hi2, hj2, not_true_eq_false, and_false, ↓reduceIte]
        have hiff : ∀ b : Fin (n2 i), Q2 b ↔ b.val = y.2.2.val := by
          intro b; simp [Q2, hi2, hj2]
        have hylt : y.2.2.val < n2 i := by
          have := y.2.2.isLt; simp [n2, hi2, hj2] at this ⊢; exact this
        rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff)]
        exact card_fin_eq (n2 i) ⟨y.2.2.val, hylt⟩
      · simp only [hi2, hj2, not_false_eq_true, and_self, ↓reduceIte]
        have htriv : ∀ b : Fin (n2 i), Q2 b ↔ True := by intro b; simp [Q2, hj2]
        rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
        simp [n2, hi2]
    · simp only [hi2, false_and, ↓reduceIte]
      have htriv : ∀ b : Fin (n2 i), Q2 b ↔ True := by intro b; simp [Q2, hi2]
      rw [Fintype.card_congr (Equiv.subtypeEquivRight htriv), card_fin_true]
      simp [n2, hi2]
  rw [hc0, hc1, hc2, predCount, mul_assoc]

def chainsNum : ℕ → Fin 8 → ℕ
  | 0, _ => 1
  | n + 1, j => ∑ i : Fin 8, if 0 < i ∧ i < j then predCount i j * chainsNum n i else 0

private lemma chains_P6 (n : ℕ) : ∀ {j : Fin 8} (y : Layer j), chains P6 n y = chainsNum n j := by
  classical
  induction n with
  | zero =>
    intro j y
    simp [chains, chainsNum]
  | succ n ih =>
    intro j y
    simp only [chains, chainsNum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · have h1 : ∀ x : {x : Layer i // P6.rel x y}, chains P6 n x.val = chainsNum n i :=
        fun x => ih x.val
      trans ∑ _x : {x : Layer i // P6.rel x y}, chainsNum n i
      · exact Finset.sum_congr rfl (fun x _ => h1 x)
      · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
        exact congrArg (· * chainsNum n i) (pred_card h.1 h.2 y)
    · rfl

private lemma hEntry_P6_three_lt_zero : hEntry P6 3 < 0 := by
  unfold hEntry
  have hrew : ∀ m ∈ Finset.range 4,
      (chains P6 m P6.top : ℤ) * (-1 : ℤ) ^ (3 - m) * (Nat.choose (6 - m) (3 - m) : ℤ) =
      (chainsNum m (Fin.last 7) : ℤ) * (-1 : ℤ) ^ (3 - m) * (Nat.choose (6 - m) (3 - m) : ℤ) := by
    intro m _
    rw [chains_P6 m P6.top]
  rw [Finset.sum_congr rfl hrew]
  decide

end OMA.Mo475156Proof

theorem OMA.solution : type_of% @OMA.S_mo_475156.main :=
  ⟨6, OMA.Mo475156Proof.P6, ⟨3, by decide⟩,
   OMA.Mo475156Proof.P6_eulerian, OMA.Mo475156Proof.hEntry_P6_three_lt_zero⟩
