import OMAStatements.S_oeis_a371835
import Mathlib

/-!
# Proof of OEIS A371835

We prove both closed forms for `T n k`, the number of lattice points `(x, y, z) ∈ ℤ³` with
`|x| + |y| + |z| ≤ n` and `max(|x|, |y|, |z|) ≤ k`, by inclusion-exclusion on the three
coordinate bounds `|x| ≤ k`, `|y| ≤ k`, `|z| ≤ k`. The cardinalities of the octahedron and its
half, quarter, and positive-octant slices are computed recursively by splitting one coordinate
at zero.
-/

namespace OMA.A371835Proof

open OMA.S_oeis_a371835

noncomputable section

private def box (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

private def P2set (m : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (0 : ℤ) m ×ˢ Finset.Icc (0 : ℤ) m).filter (fun p => p.1 + p.2 ≤ m)

private def P3set (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box m).filter (fun v => 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧ v.1 + v.2.1 + v.2.2 ≤ m)

private def Qset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box m).filter (fun v => 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.1 + v.2.1 + |v.2.2| ≤ m)

private def Hset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box m).filter (fun v => 0 ≤ v.1 ∧ v.1 + |v.2.1| + |v.2.2| ≤ m)

private def Oset (m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box m).filter (fun v => |v.1| + |v.2.1| + |v.2.2| ≤ m)

private lemma mem_P2set {m : ℕ} {p : ℤ × ℤ} :
    p ∈ P2set m ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m := by
  simp only [P2set, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma mem_P3set {m : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ P3set m ↔ 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2 ∧ v.1 + v.2.1 + v.2.2 ≤ m := by
  simp only [P3set, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private lemma mem_Qset {m : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ Qset m ↔ 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ v.1 + v.2.1 + |v.2.2| ≤ m := by
  simp only [Qset, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩
    have ha := abs_nonneg v.2.2
    have hab := abs_le.mp (show |v.2.2| ≤ m by linarith)
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, hab⟩, h1, h2, h3⟩

private lemma mem_Hset {m : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ Hset m ↔ 0 ≤ v.1 ∧ v.1 + |v.2.1| + |v.2.2| ≤ m := by
  simp only [Hset, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2⟩
    have ha1 := abs_nonneg v.2.1
    have ha2 := abs_nonneg v.2.2
    have hb1 := abs_le.mp (show |v.2.1| ≤ m by linarith)
    have hb2 := abs_le.mp (show |v.2.2| ≤ m by linarith)
    exact ⟨⟨⟨by linarith, by linarith⟩, hb1, hb2⟩, h1, h2⟩

private lemma mem_Oset {m : ℕ} {v : ℤ × ℤ × ℤ} :
    v ∈ Oset m ↔ |v.1| + |v.2.1| + |v.2.2| ≤ m := by
  simp only [Oset, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    have ha0 := abs_nonneg v.1
    have ha1 := abs_nonneg v.2.1
    have ha2 := abs_nonneg v.2.2
    have hb0 := abs_le.mp (show |v.1| ≤ m by linarith)
    have hb1 := abs_le.mp (show |v.2.1| ≤ m by linarith)
    have hb2 := abs_le.mp (show |v.2.2| ≤ m by linarith)
    exact ⟨⟨hb0, hb1, hb2⟩, h⟩

private lemma card_P2set (m : ℕ) :
    2 * ((P2set m).card : ℤ) = (m + 1) * (m + 2) := by
  induction m with
  | zero =>
    have h0 : P2set 0 = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [mem_P2set, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
      omega
    rw [h0]; norm_num
  | succ m ih =>
    have hsplit := (Finset.card_filter_add_card_filter_not (s := P2set (m + 1)) (fun p => p.1 = 0)).symm
    have hc1 : ((P2set (m + 1)).filter (fun p => p.1 = 0)).card = m + 2 := by
      have hb : ((P2set (m + 1)).filter (fun p => p.1 = 0)).card =
          (Finset.Icc (0 : ℤ) (m + 1 : ℕ)).card := by
        apply Finset.card_bij (fun p _ => p.2)
        · intro p hp
          simp only [Finset.mem_filter, mem_P2set] at hp
          simp only [Finset.mem_Icc]; push_cast; omega
        · intro p1 hp1 p2 hp2 heq
          simp only [Finset.mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) heq
        · intro y hy
          simp only [Finset.mem_Icc] at hy
          refine ⟨(0, y), ?_, rfl⟩
          simp only [Finset.mem_filter, mem_P2set]
          exact ⟨⟨le_refl _, hy.1, by push_cast at hy ⊢; omega⟩, trivial⟩
      rw [hb, Int.card_Icc]; omega
    have hc2 : ((P2set (m + 1)).filter (fun p => ¬p.1 = 0)).card = (P2set m).card := by
      apply Finset.card_bij (fun p _ => (p.1 - 1, p.2))
      · intro p hp
        simp only [Finset.mem_filter, mem_P2set] at hp ⊢; push_cast at hp ⊢; omega
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.2
      · intro p hp
        simp only [mem_P2set] at hp
        refine ⟨(p.1 + 1, p.2), ?_, by simp⟩
        simp only [Finset.mem_filter, mem_P2set]; push_cast; omega
    have hcard : ((P2set (m + 1)).card : ℤ) = (m : ℤ) + 2 + ((P2set m).card : ℤ) := by
      omega
    push_cast at ih ⊢
    linarith

private lemma card_P3set (m : ℕ) :
    6 * ((P3set m).card : ℤ) = (m + 1) * (m + 2) * (m + 3) := by
  induction m with
  | zero =>
    have h0 : P3set 0 = {(0, 0, 0)} := by
      ext ⟨x, y, z⟩
      simp only [mem_P3set, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
      omega
    rw [h0]; norm_num
  | succ m ih =>
    have hsplit := (Finset.card_filter_add_card_filter_not (s := P3set (m + 1)) (fun v => v.1 = 0)).symm
    have hc1 : ((P3set (m + 1)).filter (fun v => v.1 = 0)).card = (P2set (m + 1)).card := by
      apply Finset.card_bij (fun v _ => (v.2.1, v.2.2))
      · intro v hv
        simp only [Finset.mem_filter, mem_P3set] at hv
        simp only [mem_P2set]; push_cast at hv ⊢; omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter] at hv1 hv2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (hv1.2.trans hv2.2.symm) (Prod.ext heq.1 heq.2)
      · intro p hp
        simp only [mem_P2set] at hp
        refine ⟨(0, p.1, p.2), ?_, rfl⟩
        simp only [Finset.mem_filter, mem_P3set]
        exact ⟨⟨le_refl _, hp.1, hp.2.1, by push_cast at hp ⊢; omega⟩, trivial⟩
    have hc2 : ((P3set (m + 1)).filter (fun v => ¬v.1 = 0)).card = (P3set m).card := by
      apply Finset.card_bij (fun v _ => (v.1 - 1, v.2.1, v.2.2))
      · intro v hv
        simp only [Finset.mem_filter, mem_P3set] at hv ⊢; push_cast at hv ⊢; omega
      · intro v1 _ v2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
      · intro v hv
        simp only [mem_P3set] at hv
        refine ⟨(v.1 + 1, v.2.1, v.2.2), ?_, by simp⟩
        simp only [Finset.mem_filter, mem_P3set]; push_cast; omega
    have hp2 := card_P2set (m + 1)
    have hcard : ((P3set (m + 1)).card : ℤ) =
        ((P2set (m + 1)).card : ℤ) + ((P3set m).card : ℤ) := by omega
    push_cast at ih hp2 ⊢
    linarith

private lemma card_Qset (m : ℕ) :
    6 * ((Qset m).card : ℤ) = (m + 1) * (m + 2) * (2 * m + 3) := by
  cases m with
  | zero =>
    have h0 : Qset 0 = {(0, 0, 0)} := by
      ext ⟨x, y, z⟩
      simp only [mem_Qset, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
      constructor
      · intro ⟨h1, h2, h3⟩
        have := abs_nonneg z
        have hz : |z| = 0 := by linarith
        rw [abs_eq_zero] at hz
        omega
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    rw [h0]; norm_num
  | succ m =>
    have hsplit := (Finset.card_filter_add_card_filter_not (s := Qset (m + 1)) (fun v => 0 ≤ v.2.2)).symm
    have hc1 : ((Qset (m + 1)).filter (fun v => 0 ≤ v.2.2)).card = (P3set (m + 1)).card := by
      congr 1; ext v
      simp only [Finset.mem_filter, mem_Qset, mem_P3set]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, hz⟩
        rw [abs_of_nonneg hz] at h3; exact ⟨h1, h2, hz, h3⟩
      · rintro ⟨h1, h2, hz, h3⟩
        rw [← abs_of_nonneg hz] at h3; exact ⟨⟨h1, h2, h3⟩, hz⟩
    have hc2 : ((Qset (m + 1)).filter (fun v => ¬0 ≤ v.2.2)).card = (P3set m).card := by
      apply Finset.card_bij (fun v _ => (v.1, v.2.1, -v.2.2 - 1))
      · intro v hv
        simp only [Finset.mem_filter, mem_Qset, not_le] at hv
        rw [abs_of_neg hv.2] at hv
        simp only [mem_P3set]; push_cast at hv ⊢; omega
      · intro v1 _ v2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (Prod.ext heq.2.1 (by omega))
      · intro v hv
        simp only [mem_P3set] at hv
        refine ⟨(v.1, v.2.1, -v.2.2 - 1), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_Qset, not_le]
          have hneg : -v.2.2 - 1 < 0 := by omega
          rw [abs_of_neg hneg]; push_cast; omega
        · exact Prod.ext rfl (Prod.ext rfl (by dsimp; omega))
    have hp1 := card_P3set (m + 1)
    have hp0 := card_P3set m
    have hcard : ((Qset (m + 1)).card : ℤ) =
        ((P3set (m + 1)).card : ℤ) + ((P3set m).card : ℤ) := by omega
    push_cast at hp1 hp0 ⊢
    linarith

private lemma card_Hset (m : ℕ) :
    3 * ((Hset m).card : ℤ) = 2 * m ^ 3 + 6 * m ^ 2 + 7 * m + 3 := by
  cases m with
  | zero =>
    have h0 : Hset 0 = {(0, 0, 0)} := by
      ext ⟨x, y, z⟩
      simp only [mem_Hset, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
      constructor
      · intro ⟨h1, h2⟩
        have hy := abs_nonneg y
        have hz := abs_nonneg z
        have hy0 : |y| = 0 := by linarith
        have hz0 : |z| = 0 := by linarith
        rw [abs_eq_zero] at hy0 hz0
        omega
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    rw [h0]; norm_num
  | succ m =>
    have hsplit := (Finset.card_filter_add_card_filter_not (s := Hset (m + 1)) (fun v => 0 ≤ v.2.1)).symm
    have hc1 : ((Hset (m + 1)).filter (fun v => 0 ≤ v.2.1)).card = (Qset (m + 1)).card := by
      congr 1; ext v
      simp only [Finset.mem_filter, mem_Hset, mem_Qset]
      constructor
      · rintro ⟨⟨h1, h2⟩, hy⟩
        rw [abs_of_nonneg hy] at h2; exact ⟨h1, hy, h2⟩
      · rintro ⟨h1, hy, h2⟩
        rw [← abs_of_nonneg hy] at h2; exact ⟨⟨h1, h2⟩, hy⟩
    have hc2 : ((Hset (m + 1)).filter (fun v => ¬0 ≤ v.2.1)).card = (Qset m).card := by
      apply Finset.card_bij (fun v _ => (v.1, -v.2.1 - 1, v.2.2))
      · intro v hv
        simp only [Finset.mem_filter, mem_Hset, not_le] at hv
        rw [abs_of_neg hv.2] at hv
        simp only [mem_Qset]; push_cast at hv ⊢; omega
      · intro v1 _ v2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (Prod.ext (by omega) heq.2.2)
      · intro v hv
        simp only [mem_Qset] at hv
        refine ⟨(v.1, -v.2.1 - 1, v.2.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_Hset, not_le]
          have hneg : -v.2.1 - 1 < 0 := by omega
          rw [abs_of_neg hneg]; push_cast; omega
        · exact Prod.ext rfl (Prod.ext (by dsimp; omega) rfl)
    have hq1 := card_Qset (m + 1)
    have hq0 := card_Qset m
    have hcard : ((Hset (m + 1)).card : ℤ) =
        ((Qset (m + 1)).card : ℤ) + ((Qset m).card : ℤ) := by omega
    push_cast at hq1 hq0 ⊢
    linarith

private lemma card_Oset (m : ℕ) :
    3 * ((Oset m).card : ℤ) = 4 * m ^ 3 + 6 * m ^ 2 + 8 * m + 3 := by
  cases m with
  | zero =>
    have h0 : Oset 0 = {(0, 0, 0)} := by
      ext ⟨x, y, z⟩
      simp only [mem_Oset, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero]
      constructor
      · intro h
        have hx := abs_nonneg x
        have hy := abs_nonneg y
        have hz := abs_nonneg z
        have hx0 : |x| = 0 := by linarith
        have hy0 : |y| = 0 := by linarith
        have hz0 : |z| = 0 := by linarith
        rw [abs_eq_zero] at hx0 hy0 hz0
        exact ⟨hx0, hy0, hz0⟩
      · rintro ⟨rfl, rfl, rfl⟩; norm_num
    rw [h0]; norm_num
  | succ m =>
    have hsplit := (Finset.card_filter_add_card_filter_not (s := Oset (m + 1)) (fun v => 0 ≤ v.1)).symm
    have hc1 : ((Oset (m + 1)).filter (fun v => 0 ≤ v.1)).card = (Hset (m + 1)).card := by
      congr 1; ext v
      simp only [Finset.mem_filter, mem_Oset, mem_Hset]
      constructor
      · rintro ⟨h1, hx⟩
        rw [abs_of_nonneg hx] at h1; exact ⟨hx, h1⟩
      · rintro ⟨hx, h1⟩
        rw [← abs_of_nonneg hx] at h1; exact ⟨h1, hx⟩
    have hc2 : ((Oset (m + 1)).filter (fun v => ¬0 ≤ v.1)).card = (Hset m).card := by
      apply Finset.card_bij (fun v _ => (-v.1 - 1, v.2.1, v.2.2))
      · intro v hv
        simp only [Finset.mem_filter, mem_Oset, not_le] at hv
        rw [abs_of_neg hv.2] at hv
        simp only [mem_Hset]; push_cast at hv ⊢; omega
      · intro v1 _ v2 _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
      · intro v hv
        simp only [mem_Hset] at hv
        refine ⟨(-v.1 - 1, v.2.1, v.2.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_Oset, not_le]
          have hneg : -v.1 - 1 < 0 := by omega
          rw [abs_of_neg hneg]; push_cast; omega
        · exact Prod.ext (by omega) (Prod.ext rfl rfl)
    have hh1 := card_Hset (m + 1)
    have hh0 := card_Hset m
    have hcard : ((Oset (m + 1)).card : ℤ) =
        ((Hset (m + 1)).card : ℤ) + ((Hset m).card : ℤ) := by omega
    push_cast at hh1 hh0 ⊢
    linarith

private def A1 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Oset n).filter (fun v => (k : ℤ) < |v.1|)

private def A2 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Oset n).filter (fun v => (k : ℤ) < |v.2.1|)

private def A3 (n k : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Oset n).filter (fun v => (k : ℤ) < |v.2.2|)

private lemma card_union_three {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (A ∩ C).card + (B ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 := Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have h4 : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := Finset.union_inter_distrib_right A B C
  have h5 : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext x; simp only [Finset.mem_inter]; tauto
  rw [h4] at h1
  rw [h5] at h3
  omega

private lemma card_A2_eq_A1 (n k : ℕ) : (A2 n k).card = (A1 n k).card := by
  apply Finset.card_bij (fun v _ => (v.2.1, v.1, v.2.2))
  · intro v hv
    simp only [A2, A1, Finset.mem_filter, mem_Oset] at hv ⊢
    exact ⟨by linarith [hv.1], hv.2⟩
  · intro v1 _ v2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.1 (Prod.ext heq.1 heq.2.2)
  · intro v hv
    simp only [A1, Finset.mem_filter, mem_Oset] at hv
    exact ⟨(v.2.1, v.1, v.2.2),
      by simp only [A2, Finset.mem_filter, mem_Oset]; exact ⟨by linarith [hv.1], hv.2⟩, rfl⟩

private lemma card_A3_eq_A1 (n k : ℕ) : (A3 n k).card = (A1 n k).card := by
  apply Finset.card_bij (fun v _ => (v.2.2, v.2.1, v.1))
  · intro v hv
    simp only [A3, A1, Finset.mem_filter, mem_Oset] at hv ⊢
    exact ⟨by linarith [hv.1], hv.2⟩
  · intro v1 _ v2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2 (Prod.ext heq.2.1 heq.1)
  · intro v hv
    simp only [A1, Finset.mem_filter, mem_Oset] at hv
    exact ⟨(v.2.2, v.2.1, v.1),
      by simp only [A3, Finset.mem_filter, mem_Oset]; exact ⟨by linarith [hv.1], hv.2⟩, rfl⟩

private lemma card_A13_eq_A12 (n k : ℕ) :
    (A1 n k ∩ A3 n k).card = (A1 n k ∩ A2 n k).card := by
  apply Finset.card_bij (fun v _ => (v.1, v.2.2, v.2.1))
  · intro v hv
    simp only [A1, A2, A3, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv ⊢
    exact ⟨⟨by linarith [hv.1.1], hv.1.2⟩, ⟨by linarith [hv.2.1], hv.2.2⟩⟩
  · intro v1 _ v2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1 (Prod.ext heq.2.2 heq.2.1)
  · intro v hv
    simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv
    refine ⟨(v.1, v.2.2, v.2.1), ?_, rfl⟩
    simp only [A1, A3, Finset.mem_inter, Finset.mem_filter, mem_Oset]
    exact ⟨⟨by linarith [hv.1.1], hv.1.2⟩, ⟨by linarith [hv.2.1], hv.2.2⟩⟩

private lemma card_A23_eq_A12 (n k : ℕ) :
    (A2 n k ∩ A3 n k).card = (A1 n k ∩ A2 n k).card := by
  apply Finset.card_bij (fun v _ => (v.2.1, v.2.2, v.1))
  · intro v hv
    simp only [A1, A2, A3, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv ⊢
    exact ⟨⟨by linarith [hv.1.1], hv.1.2⟩, ⟨by linarith [hv.2.1], hv.2.2⟩⟩
  · intro v1 _ v2 _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2.2 (Prod.ext heq.1 heq.2.1)
  · intro v hv
    simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv
    refine ⟨(v.2.2, v.1, v.2.1), ?_, rfl⟩
    simp only [A2, A3, Finset.mem_inter, Finset.mem_filter, mem_Oset]
    exact ⟨⟨by linarith [hv.1.1], hv.1.2⟩, ⟨by linarith [hv.2.1], hv.2.2⟩⟩

private lemma card_A1_of_le {n k : ℕ} (h : n ≤ k) : (A1 n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [A1, Finset.mem_filter, mem_Oset] at hv
  have := abs_nonneg v.2.1
  have := abs_nonneg v.2.2
  have : (n : ℤ) ≤ k := by exact_mod_cast h
  linarith

private lemma card_A1_of_lt {n k : ℕ} (h : k < n) :
    (A1 n k).card = 2 * (Hset (n - k - 1)).card := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := A1 n k) (fun v => 0 < v.1)).symm
  have hsub : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
  have hc1 : ((A1 n k).filter (fun v => 0 < v.1)).card = (Hset (n - k - 1)).card := by
    apply Finset.card_bij (fun v _ => (v.1 - ((k : ℤ) + 1), v.2.1, v.2.2))
    · intro v hv
      simp only [Finset.mem_filter, A1, mem_Oset] at hv
      rw [abs_of_pos hv.2] at hv
      simp only [mem_Hset]; omega
    · intro v1 _ v2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
    · intro v hv
      simp only [mem_Hset] at hv
      refine ⟨(v.1 + ((k : ℤ) + 1), v.2.1, v.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, A1, mem_Oset]
        have hpos : 0 < v.1 + ((k : ℤ) + 1) := by omega
        rw [abs_of_pos hpos]; omega
      · exact Prod.ext (by omega) (Prod.ext rfl rfl)
  have hc2 : ((A1 n k).filter (fun v => ¬0 < v.1)).card = (Hset (n - k - 1)).card := by
    apply Finset.card_bij (fun v _ => (-v.1 - ((k : ℤ) + 1), v.2.1, v.2.2))
    · intro v hv
      simp only [Finset.mem_filter, A1, mem_Oset, not_lt] at hv
      rw [abs_of_nonpos hv.2] at hv
      simp only [mem_Hset]; omega
    · intro v1 _ v2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (Prod.ext heq.2.1 heq.2.2)
    · intro v hv
      simp only [mem_Hset] at hv
      refine ⟨(-(v.1 + ((k : ℤ) + 1)), v.2.1, v.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, A1, mem_Oset, not_lt]
        have hneg : -(v.1 + ((k : ℤ) + 1)) ≤ 0 := by omega
        rw [abs_of_nonpos hneg]; omega
      · exact Prod.ext (by omega) (Prod.ext rfl rfl)
  omega

private lemma card_A12_of_le {n k : ℕ} (h : n ≤ 2 * k + 1) :
    (A1 n k ∩ A2 n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv
  have := abs_nonneg v.2.2
  have : (n : ℤ) ≤ 2 * k + 1 := by exact_mod_cast h
  linarith

private lemma card_A12_of_ge {n k : ℕ} (h : 2 * k + 2 ≤ n) :
    (A1 n k ∩ A2 n k).card = 4 * (Qset (n - 2 * k - 2)).card := by
  have hsub : ((n - 2 * k - 2 : ℕ) : ℤ) = (n : ℤ) - 2 * k - 2 := by omega
  have hbij : (A1 n k ∩ A2 n k).card =
      ((Finset.univ : Finset (Bool × Bool)) ×ˢ Qset (n - 2 * k - 2)).card := by
    symm
    apply Finset.card_bij
      (fun p _ => (if p.1.1 then p.2.1 + ((k : ℤ) + 1) else -(p.2.1 + ((k : ℤ) + 1)),
                   if p.1.2 then p.2.2.1 + ((k : ℤ) + 1) else -(p.2.2.1 + ((k : ℤ) + 1)),
                   p.2.2.2))
    · intro ⟨⟨sx, sy⟩, ⟨x, y, z⟩⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_Qset] at hp
      simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, mem_Oset]
      have hx : |if sx then x + ((k : ℤ) + 1) else -(x + ((k : ℤ) + 1))| = x + ((k : ℤ) + 1) := by
        cases sx
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
          exact abs_of_nonneg (by omega)
        · simp only [↓reduceIte]
          exact abs_of_nonneg (by omega)
      have hy : |if sy then y + ((k : ℤ) + 1) else -(y + ((k : ℤ) + 1))| = y + ((k : ℤ) + 1) := by
        cases sy
        · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg]
          exact abs_of_nonneg (by omega)
        · simp only [↓reduceIte]
          exact abs_of_nonneg (by omega)
      rw [hx, hy]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · intro ⟨⟨sx1, sy1⟩, ⟨x1, y1, z1⟩⟩ hp1 ⟨⟨sx2, sy2⟩, ⟨x2, y2, z2⟩⟩ hp2 heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_Qset] at hp1 hp2
      simp only [Prod.mk.injEq] at heq
      have hsx : sx1 = sx2 ∧ x1 = x2 := by
        cases sx1 <;> cases sx2 <;> simp at heq ⊢ <;> omega
      have hsy : sy1 = sy2 ∧ y1 = y2 := by
        cases sy1 <;> cases sy2 <;> simp at heq ⊢ <;> omega
      exact Prod.ext (Prod.ext hsx.1 hsy.1) (Prod.ext hsx.2 (Prod.ext hsy.2 heq.2.2))
    · intro ⟨x, y, z⟩ hv
      simp only [A1, A2, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv
      refine ⟨((decide (0 < x), decide (0 < y)), (|x| - ((k : ℤ) + 1), |y| - ((k : ℤ) + 1), z)),
        ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, true_and, mem_Qset]
        omega
      · simp only [Prod.mk.injEq, decide_eq_true_eq, and_true]
        constructor
        · by_cases hx : 0 < x
          · simp [hx, abs_of_pos hx]
          · simp [hx, abs_of_nonpos (not_lt.mp hx)]
        · by_cases hy : 0 < y
          · simp [hy, abs_of_pos hy]
          · simp [hy, abs_of_nonpos (not_lt.mp hy)]
  rw [hbij, Finset.card_product, Finset.card_univ]
  simp

private lemma card_A123_of_le {n k : ℕ} (h : n ≤ 3 * k + 2) :
    (A1 n k ∩ A2 n k ∩ A3 n k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  simp only [A1, A2, A3, Finset.mem_inter, Finset.mem_filter, mem_Oset] at hv
  have : (n : ℤ) ≤ 3 * k + 2 := by exact_mod_cast h
  linarith

private lemma T_add_union (n k : ℕ) :
    T n k + (A1 n k ∪ A2 n k ∪ A3 n k).card = (Oset n).card := by
  have hsub : A1 n k ∪ A2 n k ∪ A3 n k ⊆ Oset n := by
    intro v hv
    simp only [A1, A2, A3, Finset.mem_union, Finset.mem_filter] at hv
    rcases hv with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
  have hT : T n k = (Oset n \ (A1 n k ∪ A2 n k ∪ A3 n k)).card := by
    unfold T
    congr 1
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, A1, A2, A3, Oset, box,
      Finset.mem_filter, not_or, not_and, not_lt, max_le_iff]
    constructor
    · rintro ⟨hbox, hsum, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨hbox, hsum⟩, ⟨fun _ => h1, fun _ => h2⟩, fun _ => h3⟩
    · rintro ⟨⟨hbox, hsum⟩, ⟨h1, h2⟩, h3⟩
      exact ⟨hbox, hsum, ⟨h1 ⟨hbox, hsum⟩, h2 ⟨hbox, hsum⟩⟩, h3 ⟨hbox, hsum⟩⟩
  rw [hT, Finset.card_sdiff_add_card_eq_card hsub]

private lemma ie_formula {n k : ℕ} (h3 : n ≤ 3 * k + 2) :
    (T n k : ℤ) = (Oset n).card - 3 * (A1 n k).card + 3 * (A1 n k ∩ A2 n k).card := by
  have hT := T_add_union n k
  have hU := card_union_three (A1 n k) (A2 n k) (A3 n k)
  rw [card_A2_eq_A1, card_A3_eq_A1, card_A13_eq_A12, card_A23_eq_A12, card_A123_of_le h3] at hU
  omega

theorem main_proof :
    (∀ n k : ℕ, ((n : ℚ) - 2) / 3 ≤ k → (k : ℚ) ≤ n / 2 →
      3 * (T n k : ℤ) = -84 * k ^ 3 + 108 * k ^ 2 * n - 72 * k ^ 2 - 36 * k * n ^ 2 + 72 * k * n
        - 6 * k + 4 * n ^ 3 - 12 * n ^ 2 + 8 * n + 3) ∧
    (∀ n k : ℕ, ((n : ℚ) - 1) / 2 ≤ k → k ≤ n →
      3 * (T n k : ℤ) = 12 * k ^ 3 - 36 * k ^ 2 * n + 36 * k * n ^ 2 + 6 * k - 8 * n ^ 3
        + 6 * n ^ 2 + 2 * n + 3) := by
  constructor
  · intro n k hlo hhi
    have h3 : n ≤ 3 * k + 2 := by
      have : (n : ℚ) ≤ 3 * k + 2 := by linarith
      exact_mod_cast this
    have h2 : 2 * k ≤ n := by
      have : (2 * k : ℚ) ≤ n := by linarith
      exact_mod_cast this
    have hie := ie_formula h3
    have hO := card_Oset n
    by_cases hge : 2 * k + 2 ≤ n
    · have hklt : k < n := by omega
      have hA1 := card_A1_of_lt hklt
      have hA12 := card_A12_of_ge hge
      have hH := card_Hset (n - k - 1)
      have hQ := card_Qset (n - 2 * k - 2)
      have hm1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
      have hm2 : ((n - 2 * k - 2 : ℕ) : ℤ) = (n : ℤ) - 2 * k - 2 := by omega
      rw [hm1] at hH
      rw [hm2] at hQ
      rw [hA1, hA12] at hie
      push_cast at hie hH hQ hO
      linarith
    · have hle : n ≤ 2 * k + 1 := by omega
      have hA12 := card_A12_of_le hle
      by_cases hkn : k < n
      · have hA1 := card_A1_of_lt hkn
        have hH := card_Hset (n - k - 1)
        have hm1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
        rw [hm1] at hH
        rw [hA1, hA12] at hie
        push_cast at hie hH hO
        have hdiff : ((n : ℤ) - 2 * k) * ((n : ℤ) - 2 * k - 1) = 0 := by
          have : n = 2 * k ∨ n = 2 * k + 1 := by omega
          rcases this with rfl | rfl <;> push_cast <;> ring
        have hpoly : (12 * (k : ℤ) ^ 3 - 36 * k ^ 2 * n + 36 * k * n ^ 2 + 6 * k - 8 * n ^ 3
            + 6 * n ^ 2 + 2 * n + 3) -
            (-84 * k ^ 3 + 108 * k ^ 2 * n - 72 * k ^ 2 - 36 * k * n ^ 2 + 72 * k * n
            - 6 * k + 4 * n ^ 3 - 12 * n ^ 2 + 8 * n + 3) =
            -6 * (2 * n - 4 * k - 1) * ((n - 2 * k) * (n - 2 * k - 1)) := by ring
        rw [hdiff] at hpoly
        linarith
      · have hn0 : n = 0 := by omega
        have hk0 : k = 0 := by omega
        subst hn0; subst hk0
        have hA1 := card_A1_of_le (le_refl 0)
        rw [hA1, hA12] at hie
        norm_num at hie hO ⊢
        linarith
  · intro n k hlo hhi
    have hle : n ≤ 2 * k + 1 := by
      have : (n : ℚ) ≤ 2 * k + 1 := by linarith
      exact_mod_cast this
    have h3 : n ≤ 3 * k + 2 := by omega
    have hie := ie_formula h3
    have hO := card_Oset n
    have hA12 := card_A12_of_le hle
    by_cases hkn : k < n
    · have hA1 := card_A1_of_lt hkn
      have hH := card_Hset (n - k - 1)
      have hm1 : ((n - k - 1 : ℕ) : ℤ) = (n : ℤ) - k - 1 := by omega
      rw [hm1] at hH
      rw [hA1, hA12] at hie
      push_cast at hie hH hO
      linarith
    · have hkeq : k = n := by omega
      subst hkeq
      have hA1 := card_A1_of_le (le_refl k)
      rw [hA1, hA12] at hie
      push_cast at hie hO
      linarith

end

end OMA.A371835Proof

open OMA.A371835Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a371835.main :=
  main_proof
