import OMAStatements.S_mo_106542
import Mathlib

/-!
# Counterexample to `mo-106542`

Disproves `OMA.S_mo_106542.main`, matching the negative answer on MathOverflow when the optional
blocking-set assumption is omitted. For any threshold `T`, set `s = max T 4` and `t = s + 1`.
On `X = (Fin s × Fin s) ⊕ (Fin s × Fin (2 ^ t))`, each row family member `(i, m)` consists of row `i`
of the `s × s` grid together with the unique marker `Sum.inr (i, m)`, and each column family member
`(j, m)` consists of column `j` together with `Sum.inr (j, m)`. Both families are Sperner
antichains of width `t` covering `X`, every row meets every column, `2 ^ t ≤ |X|`, and
`|I| + |J| ≤ |X| ^ 2`, yet no element occurs in more than `2 ^ t` of the `s * 2 ^ t` sets of either
family, refuting `C * |I| < t * count` for `C = 2`.
-/

open Finset

namespace OMA.P_mo_106542

private lemma count_filter_fst_le {s m : ℕ} (P : Fin s × Fin m → Prop) [DecidablePred P]
    (i : Fin s) (hP : ∀ p, P p → p.1 = i) :
    (Finset.univ.filter P).card ≤ m := by
  let emb : Fin m ↪ Fin s × Fin m :=
    ⟨fun k => (i, k), fun a b hab => by simpa using hab⟩
  have hsub : Finset.univ.filter P ⊆ Finset.univ.map emb := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨p.2, Prod.ext (hP p hp).symm rfl⟩
  calc
    (Finset.univ.filter P).card ≤ (Finset.univ.map emb).card := Finset.card_le_card hsub
    _ = m := by simp

private lemma count_filter_eq_le {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (a : α) (hP : ∀ x, P x → x = a) :
    (Finset.univ.filter P).card ≤ 1 := by
  have hsub : Finset.univ.filter P ⊆ {a} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [hP x hx]
  simpa using Finset.card_le_card hsub

end OMA.P_mo_106542

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  intro hmain
  obtain ⟨T, hT⟩ := hmain 1 2 2
  let s : ℕ := max T 4
  let t : ℕ := s + 1
  have htT : T ≤ t := by
    have : T ≤ s := le_max_left T 4
    omega
  have hs4 : 4 ≤ s := le_max_right T 4
  have hpow : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have _ : NeZero s := ⟨by omega⟩
  have _ : NeZero (2 ^ t) := ⟨by omega⟩
  let X := (Fin s × Fin s) ⊕ (Fin s × Fin (2 ^ t))
  let I := Fin s × Fin (2 ^ t)
  let J := Fin s × Fin (2 ^ t)
  let rowsFun : I → Finset X :=
    fun p => insert (Sum.inr p) (Finset.univ.image fun j : Fin s => Sum.inl (p.1, j))
  let colsFun : J → Finset X :=
    fun q => insert (Sum.inr q) (Finset.univ.image fun i : Fin s => Sum.inl (i, q.1))
  let A : OMA.S_mo_106542.CrossInstance X I J t :=
    { rows := rowsFun
      cols := colsFun
      rowAntichain := by
        intro p p' hsub
        have hmem : Sum.inr p ∈ rowsFun p' := hsub (Finset.mem_insert_self _ _)
        simp only [rowsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with h_eq | ⟨j, hj⟩
        · exact Sum.inr.inj h_eq
        · cases hj
      colAntichain := by
        intro q q' hsub
        have hmem : Sum.inr q ∈ colsFun q' := hsub (Finset.mem_insert_self _ _)
        simp only [colsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
          true_and] at hmem
        rcases hmem with h_eq | ⟨i, hi⟩
        · exact Sum.inr.inj h_eq
        · cases hi
      rowWidth := by
        intro p
        calc
          (rowsFun p).card
              ≤ (Finset.univ.image fun j : Fin s => (Sum.inl (p.1, j) : X)).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ (Finset.univ : Finset (Fin s)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
          _ = t := by simp [t]
      colWidth := by
        intro q
        calc
          (colsFun q).card
              ≤ (Finset.univ.image fun i : Fin s => (Sum.inl (i, q.1) : X)).card + 1 :=
                Finset.card_insert_le _ _
          _ ≤ (Finset.univ : Finset (Fin s)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
          _ = t := by simp [t]
      rowCover := by
        intro x
        rcases x with ⟨i, j⟩ | p
        · exact ⟨(i, 0),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)⟩
        · exact ⟨p, Finset.mem_insert_self _ _⟩
      colCover := by
        intro x
        rcases x with ⟨i, j⟩ | q
        · exact ⟨(j, 0),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
        · exact ⟨q, Finset.mem_insert_self _ _⟩
      cross := by
        intro p q
        exact ⟨Sum.inl (p.1, q.1),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ q.1, rfl⟩),
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ p.1, rfl⟩)⟩ }
  have hcardX : Fintype.card X = s * s + s * 2 ^ t := by
    simp [X, Fintype.card_sum, Fintype.card_prod]
  have hcardI : Fintype.card I = s * 2 ^ t := by
    simp [I, Fintype.card_prod]
  have hcardJ : Fintype.card J = s * 2 ^ t := by
    simp [J, Fintype.card_prod]
  have h_exp : 2 ^ t ≤ Fintype.card X ^ 1 := by
    rw [pow_one, hcardX]
    nlinarith
  have hst : 4 ≤ s * 2 ^ t := by nlinarith
  have h_poly : Fintype.card I + Fintype.card J ≤ Fintype.card X ^ 2 := by
    rw [hcardI, hcardX]
    nlinarith
  obtain ⟨x, hx⟩ := hT t htT X I J h_exp h_poly A
  rcases x with ⟨i, j⟩ | r
  · have hcount_r : OMA.S_mo_106542.count A.rows (Sum.inl (i, j)) ≤ 2 ^ t := by
      apply OMA.P_mo_106542.count_filter_fst_le _ i
      intro p hp
      simp only [A, rowsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hp
      rcases hp with h_eq | ⟨j', hj'⟩
      · cases h_eq
      · exact (Prod.mk.inj (Sum.inl.inj hj')).1
    have hcount_c : OMA.S_mo_106542.count A.cols (Sum.inl (i, j)) ≤ 2 ^ t := by
      apply OMA.P_mo_106542.count_filter_fst_le _ j
      intro q hq
      simp only [A, colsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hq
      rcases hq with h_eq | ⟨i', hi'⟩
      · cases h_eq
      · exact (Prod.mk.inj (Sum.inl.inj hi')).2
    rcases hx with h1 | h2
    · rw [hcardI] at h1
      have hmul : t * OMA.S_mo_106542.count A.rows (Sum.inl (i, j)) ≤ (s + 1) * 2 ^ t :=
        Nat.mul_le_mul_left t hcount_r
      nlinarith
    · rw [hcardJ] at h2
      have hmul : t * OMA.S_mo_106542.count A.cols (Sum.inl (i, j)) ≤ (s + 1) * 2 ^ t :=
        Nat.mul_le_mul_left t hcount_c
      nlinarith
  · have hcount_r : OMA.S_mo_106542.count A.rows (Sum.inr r) ≤ 1 := by
      apply OMA.P_mo_106542.count_filter_eq_le _ r
      intro p hp
      simp only [A, rowsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hp
      rcases hp with h_eq | ⟨j', hj'⟩
      · exact (Sum.inr.inj h_eq).symm
      · cases hj'
    have hcount_c : OMA.S_mo_106542.count A.cols (Sum.inr r) ≤ 1 := by
      apply OMA.P_mo_106542.count_filter_eq_le _ r
      intro q hq
      simp only [A, colsFun, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
        true_and] at hq
      rcases hq with h_eq | ⟨i', hi'⟩
      · exact (Sum.inr.inj h_eq).symm
      · cases hi'
    rcases hx with h1 | h2
    · rw [hcardI] at h1
      have hmul : t * OMA.S_mo_106542.count A.rows (Sum.inr r) ≤ s + 1 := by
        simpa [t] using Nat.mul_le_mul_left t hcount_r
      nlinarith
    · rw [hcardJ] at h2
      have hmul : t * OMA.S_mo_106542.count A.cols (Sum.inr r) ≤ s + 1 := by
        simpa [t] using Nat.mul_le_mul_left t hcount_c
      nlinarith
