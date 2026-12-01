import OMAStatements.S_mo_235610
import Mathlib

namespace OMA.MO235610P

open OMA.S_mo_235610 Finset

/-- Coordinates where the signed product is `+1`. -/
def Acnt {d : ℕ} (v w : Fin d → Fin 3) : ℕ :=
  (univ.filter fun i => signed (v i) * signed (w i) = 1).card

/-- Coordinates where the signed product is `-1`. -/
def Bcnt {d : ℕ} (v w : Fin d → Fin 3) : ℕ :=
  (univ.filter fun i => signed (v i) * signed (w i) = -1).card

/-- Nonzero coordinates of `w` outside the support of `v`. -/
def Ccnt {d : ℕ} (v w : Fin d → Fin 3) : ℕ :=
  (univ.filter fun i => v i = 1 ∧ w i ≠ 1).card

/-- Number of `w` of a given type relative to `v`. -/
def Ncnt {d : ℕ} (v : Fin d → Fin 3) (a b c : ℕ) : ℕ :=
  (univ.filter fun w : Fin d → Fin 3 => Acnt v w = a ∧ Bcnt v w = b ∧ Ccnt v w = c).card

theorem card_filter_succ {d : ℕ} (p : Fin (d + 1) → Prop) [DecidablePred p] :
    (univ.filter p).card = (if p 0 then 1 else 0) + (univ.filter fun i : Fin d => p i.succ).card := by
  rw [card_filter, card_filter, Fin.sum_univ_succ]

theorem card_split {d : ℕ} (P : (Fin (d + 1) → Fin 3) → Prop) [DecidablePred P] :
    (univ.filter P).card =
      ∑ x : Fin 3, (univ.filter fun w : Fin d → Fin 3 => P (Fin.cons x w)).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type (f := fun p : Fin 3 × (Fin d → Fin 3) =>
    if P (Fin.cons p.1 p.2) then 1 else 0)]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 3)) _ _ (fun p => rfl)).symm

theorem A_cons {d : ℕ} (y x : Fin 3) (v w : Fin d → Fin 3) :
    Acnt (Fin.cons y v : Fin (d + 1) → Fin 3) (Fin.cons x w) =
      (if signed y * signed x = 1 then 1 else 0) + Acnt v w := by
  unfold Acnt
  rw [card_filter_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem B_cons {d : ℕ} (y x : Fin 3) (v w : Fin d → Fin 3) :
    Bcnt (Fin.cons y v : Fin (d + 1) → Fin 3) (Fin.cons x w) =
      (if signed y * signed x = -1 then 1 else 0) + Bcnt v w := by
  unfold Bcnt
  rw [card_filter_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem C_cons {d : ℕ} (y x : Fin 3) (v w : Fin d → Fin 3) :
    Ccnt (Fin.cons y v : Fin (d + 1) → Fin 3) (Fin.cons x w) =
      (if y = 1 ∧ x ≠ 1 then 1 else 0) + Ccnt v w := by
  unfold Ccnt
  rw [card_filter_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem nz_cons {d : ℕ} (y : Fin 3) (v : Fin d → Fin 3) :
    (nz (Fin.cons y v : Fin (d + 1) → Fin 3)).card = (if y ≠ 1 then 1 else 0) + (nz v).card := by
  unfold nz
  rw [card_filter_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem shift {d : ℕ} (v : Fin d → Fin 3) (i j k a b c : ℕ) :
    (univ.filter fun w : Fin d → Fin 3 =>
        i + Acnt v w = a ∧ j + Bcnt v w = b ∧ k + Ccnt v w = c).card =
      if i ≤ a ∧ j ≤ b ∧ k ≤ c then Ncnt v (a - i) (b - j) (c - k) else 0 := by
  split_ifs with h
  · unfold Ncnt
    congr 1
    apply Finset.filter_congr
    intro w _
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    omega

theorem nz_le (d : ℕ) (v : Fin d → Fin 3) : (nz v).card ≤ d := by
  calc (nz v).card ≤ (univ : Finset (Fin d)).card := Finset.card_le_univ _
    _ = d := by simp

/-- The closed form. -/
def F (t D a b c : ℕ) : ℕ := t.choose a * (t - a).choose b * D.choose c * 2 ^ c

/-- `C(n, a) * C(n - a, b) = C(n, a + b) * C(a + b, a)`. -/
theorem tri_eq (n a b : ℕ) :
    n.choose a * (n - a).choose b = n.choose (a + b) * (a + b).choose a := by
  rw [Nat.choose_mul (Nat.le_add_right a b)]
  simp

theorem tri_rec (t a b : ℕ) :
    (t + 1).choose a * (t + 1 - a).choose b =
      t.choose a * (t - a).choose b +
      (if 1 ≤ a then t.choose (a - 1) * (t - (a - 1)).choose b else 0) +
      (if 1 ≤ b then t.choose a * (t - a).choose (b - 1) else 0) := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, le_refl, nonpos_iff_eq_zero,
      one_ne_zero, if_false, add_zero, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_one_sub_one]
    rw [Nat.choose_succ_succ]
    ring
  · simp only [Nat.choose_zero_right, mul_one, le_add_iff_nonneg_left, zero_le, if_true,
      Nat.add_one_sub_one, nonpos_iff_eq_zero, one_ne_zero, if_false, add_zero]
    rw [Nat.choose_succ_succ]
    ring
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_one_sub_one]
    rw [tri_eq, tri_eq, tri_eq, tri_eq]
    have e1 : a + 1 + (b + 1) = (a + b + 1) + 1 := by ring
    have e2 : a + (b + 1) = a + b + 1 := by ring
    have e3 : a + 1 + b = a + b + 1 := by ring
    rw [e1, e2, e3, Nat.choose_succ_succ t (a + b + 1), Nat.choose_succ_succ (a + b + 1) a]
    ring

theorem F_rec_zero (t D a b c : ℕ) :
    F t (D + 1) a b c = F t D a b c + 2 * (if 1 ≤ c then F t D a b (c - 1) else 0) := by
  unfold F
  rcases c with _ | c
  · simp
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, Nat.add_one_sub_one,
      Nat.choose_succ_succ]
    ring

theorem F_rec_one (t D a b c : ℕ) :
    F (t + 1) D a b c = F t D a b c + (if 1 ≤ a then F t D (a - 1) b c else 0) +
      (if 1 ≤ b then F t D a (b - 1) c else 0) := by
  have h : F (t + 1) D a b c = ((t + 1).choose a * (t + 1 - a).choose b) * (D.choose c * 2 ^ c) := by
    unfold F; ring
  rw [h, tri_rec]
  unfold F
  split_ifs <;> ring

theorem N_formula : ∀ (d : ℕ) (v : Fin d → Fin 3) (a b c : ℕ),
    Ncnt v a b c = F (nz v).card (d - (nz v).card) a b c := by
  intro d
  induction d with
  | zero =>
    intro v a b c
    have hw : ∀ w : Fin 0 → Fin 3, Acnt v w = 0 ∧ Bcnt v w = 0 ∧ Ccnt v w = 0 := by
      intro w; simp [Acnt, Bcnt, Ccnt]
    have hnz : (nz v).card = 0 := by simp [nz]
    rw [hnz]
    unfold Ncnt F
    rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;>
      simp [hw]
  | succ d ih =>
    intro v a b c
    obtain ⟨y, v', rfl⟩ : ∃ y v', v = (Fin.cons y v' : Fin (d + 1) → Fin 3) :=
      ⟨v 0, Fin.tail v, (Fin.cons_self_tail v).symm⟩
    have ht := nz_le d v'
    unfold Ncnt
    rw [card_split, nz_cons, Fin.sum_univ_three]
    simp only [A_cons, B_cons, C_cons, shift, ih]
    fin_cases y
    · simp [signed]
      rw [show d + 1 - (1 + (nz v').card) = d - (nz v').card by omega,
        show 1 + (nz v').card = (nz v').card + 1 by ring, F_rec_one]
      ring
    · simp [signed]
      rw [show d + 1 - (nz v').card = d - (nz v').card + 1 by omega, F_rec_zero]
      ring
    · simp [signed]
      rw [show d + 1 - (1 + (nz v').card) = d - (nz v').card by omega,
        show 1 + (nz v').card = (nz v').card + 1 by ring, F_rec_one]
      ring

theorem nz_eq {d : ℕ} (v w : Fin d → Fin 3) :
    (nz w).card = Acnt v w + Bcnt v w + Ccnt v w := by
  unfold nz Acnt Bcnt Ccnt
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  generalize v i = x
  generalize w i = y
  fin_cases x <;> fin_cases y <;> simp [signed]

theorem inner_eq {d : ℕ} (v w : Fin d → Fin 3) :
    ∑ i, signed (v i) * signed (w i) = (Acnt v w : ℤ) - Bcnt v w := by
  unfold Acnt Bcnt
  simp only [card_filter]
  push_cast
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  generalize v i = x
  generalize w i = y
  fin_cases x <;> fin_cases y <;> simp [signed]

theorem key {d : ℕ} (v w : Fin d → Fin 3) (s k : ℕ) :
    (if (nz w).card = s ∧ (∑ i, signed (v i) * signed (w i)).natAbs = k then 1 else 0) =
      ∑ a ∈ range (s + 1), ∑ b ∈ range (s - a + 1),
        if ((a : ℤ) - b).natAbs = k then
          (if Acnt v w = a ∧ Bcnt v w = b ∧ Ccnt v w = s - a - b then 1 else 0) else 0 := by
  rw [nz_eq v w, inner_eq v w]
  generalize Acnt v w = A
  generalize Bcnt v w = B
  generalize Ccnt v w = C
  by_cases hsum : A + B + C = s
  · rw [Finset.sum_eq_single_of_mem A (by simp; omega)]
    · rw [Finset.sum_eq_single_of_mem B (by simp; omega)]
      · by_cases hk : ((A : ℤ) - B).natAbs = k
        · have hC : C = s - A - B := by omega
          rw [if_pos ⟨hsum, hk⟩, if_pos hk, if_pos ⟨rfl, rfl, hC⟩]
        · simp [hk]
      · intro b _ hb
        split_ifs with h1 h2
        · exact absurd h2.2.1.symm hb
        · rfl
        · rfl
    · intro a _ ha
      apply Finset.sum_eq_zero
      intro b _
      split_ifs with h1 h2
      · exact absurd h2.1.symm ha
      · rfl
      · rfl
  · rw [if_neg (fun h => hsum h.1)]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    apply Finset.sum_eq_zero
    intro b hb
    split_ifs with h1 h2
    · exfalso
      simp only [Finset.mem_range] at ha hb
      omega
    · rfl
    · rfl

theorem solved : ∀ (d s k : ℕ) (v : Fin d → Fin 3), (nz v).card = s →
    M d s k v = ∑ a ∈ range (s+1), ∑ b ∈ range (s-a+1),
      if ((a : ℤ) - b).natAbs = k then
        s.choose a * (s-a).choose b * (d-s).choose (s-a-b) * 2^(s-a-b) else 0 := by
  intro d s k v hs
  have hN : ∀ a b, s.choose a * (s - a).choose b * (d - s).choose (s - a - b) * 2 ^ (s - a - b) =
      Ncnt v a b (s - a - b) := by
    intro a b
    rw [N_formula, hs]
    rfl
  simp_rw [hN]
  unfold M
  rw [card_filter, Finset.sum_congr rfl (fun w _ => key v w s k), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with h
  · unfold Ncnt
    rw [card_filter]
  · simp

end OMA.MO235610P

theorem OMA.solution : type_of% @OMA.S_mo_235610.main := OMA.MO235610P.solved
