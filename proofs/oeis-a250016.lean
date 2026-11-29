import OMAStatements.S_oeis_a250016
import Mathlib

/-!
# Proof of A250016

We prove the generating function and eighth-order linear recurrence for OEIS A250016,
the number of length-7 arrays over `0..n` in which no six consecutive entries can be
partitioned into two triples with the maximum of one equal to the minimum of the other.

The proof characterizes the bad 6-window condition in terms of value counts, uses the
unique median of the five middle entries to decouple the two endpoints `x 0` and `x 6`,
sums the resulting closed form via Faulhaber formulas to obtain an exact degree-7
polynomial in `n`, and deduces both the recurrence and the generating function.
-/

namespace OMA.A250016Proof

open OMA.S_oeis_a250016

private def badWindow {n : ℕ} (w : Fin 6 → Fin (n + 1)) : Prop :=
  ∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
    ∃ v : Fin (n + 1),
      (∀ t ∈ S, w t ≤ v) ∧ (∃ t ∈ S, w t = v) ∧
      (∀ t ∉ S, v ≤ w t) ∧ (∃ t ∉ S, w t = v)

private lemma card_trichotomy {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (f : α → Fin (n + 1)) (v : Fin (n + 1)) :
    (Finset.univ.filter (fun t => f t < v)).card +
    (Finset.univ.filter (fun t => f t = v)).card +
    (Finset.univ.filter (fun t => v < f t)).card = Fintype.card α := by
  have h1 : Disjoint (Finset.univ.filter (fun t => f t < v))
      (Finset.univ.filter (fun t => f t = v)) := by
    rw [Finset.disjoint_filter]
    intro t _ hlt heq
    exact ne_of_lt hlt heq
  have h2 : Disjoint
      (Finset.univ.filter (fun t => f t < v) ∪ Finset.univ.filter (fun t => f t = v))
      (Finset.univ.filter (fun t => v < f t)) := by
    rw [Finset.disjoint_left]
    intro t ht hgt
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht hgt
    rcases ht with hlt | heq
    · exact not_lt_of_gt hlt hgt
    · exact ne_of_gt hgt heq
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
  have huniv : Finset.univ.filter (fun t => f t < v) ∪ Finset.univ.filter (fun t => f t = v) ∪
      Finset.univ.filter (fun t => v < f t) = Finset.univ := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (f t) v with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  rw [huniv, Finset.card_univ]

private lemma badWindow_iff {n : ℕ} (w : Fin 6 → Fin (n + 1)) :
    badWindow w ↔
      ∃ v : Fin (n + 1),
        (Finset.univ.filter (fun t => w t < v)).card ≤ 2 ∧
        (Finset.univ.filter (fun t => v < w t)).card ≤ 2 ∧
        2 ≤ (Finset.univ.filter (fun t => w t = v)).card := by
  constructor
  · rintro ⟨S, hS, v, hle, ⟨t1, ht1S, ht1v⟩, hge, ⟨t2, ht2S, ht2v⟩⟩
    rw [Finset.mem_powersetCard] at hS
    refine ⟨v, ?_, ?_, ?_⟩
    · have hsub : Finset.univ.filter (fun t => w t < v) ⊆ S.erase t1 := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_erase]
        refine ⟨fun h => ne_of_lt ht (h ▸ ht1v), ?_⟩
        by_contra hnot
        exact not_lt_of_ge (hge t hnot) ht
      calc (Finset.univ.filter (fun t => w t < v)).card
          ≤ (S.erase t1).card := Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem ht1S, hS.2]
    · have hsub : Finset.univ.filter (fun t => v < w t) ⊆ Sᶜ.erase t2 := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        rw [Finset.mem_erase, Finset.mem_compl]
        refine ⟨fun h => ne_of_gt ht (h ▸ ht2v), ?_⟩
        intro hmem
        exact not_lt_of_ge (hle t hmem) ht
      have hSc : Sᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin, hS.2]
      calc (Finset.univ.filter (fun t => v < w t)).card
          ≤ (Sᶜ.erase t2).card := Finset.card_le_card hsub
        _ = 2 := by rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr ht2S), hSc]
    · have hne : t1 ≠ t2 := fun h => ht2S (h ▸ ht1S)
      have hsub : ({t1, t2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun t => w t = v) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases ht with rfl | rfl <;> assumption
      calc 2 = ({t1, t2} : Finset (Fin 6)).card := (Finset.card_pair hne).symm
        _ ≤ (Finset.univ.filter (fun t => w t = v)).card := Finset.card_le_card hsub
  · rintro ⟨v, hL, hR, hE⟩
    set L := Finset.univ.filter (fun t => w t < v)
    set E := Finset.univ.filter (fun t => w t = v)
    set R := Finset.univ.filter (fun t => v < w t)
    have hsum : L.card + E.card + R.card = 6 := by
      simpa [L, E, R] using card_trichotomy w v
    obtain ⟨t1, ht1E, t2, ht2E, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
    set E' := (E.erase t1).erase t2
    have ht2E1 : t2 ∈ E.erase t1 := Finset.mem_erase.mpr ⟨hne.symm, ht2E⟩
    have hE'card : E'.card = E.card - 2 := by
      rw [Finset.card_erase_of_mem ht2E1, Finset.card_erase_of_mem ht1E]
      omega
    obtain ⟨A, hAE', hAcard⟩ := Finset.exists_subset_card_eq (s := E') (n := 2 - L.card) (by omega)
    set S := insert t1 (L ∪ A)
    have hdisjLA : Disjoint L A := by
      rw [Finset.disjoint_left]
      intro t htL htA
      have htE : t ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAE' htA))
      simp only [L, E, Finset.mem_filter, Finset.mem_univ, true_and] at htL htE
      exact ne_of_lt htL htE
    have ht1notL : t1 ∉ L := by
      simp only [L, E, Finset.mem_filter, Finset.mem_univ, true_and] at ht1E ⊢
      exact not_lt_of_ge (le_of_eq ht1E.symm)
    have ht1notA : t1 ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hAE' h))).1 rfl
    have ht1notLA : t1 ∉ L ∪ A := by simp [ht1notL, ht1notA]
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem ht1notLA, Finset.card_union_of_disjoint hdisjLA, hAcard]
      omega
    have ht2notS : t2 ∉ S := by
      simp only [S, Finset.mem_insert, Finset.mem_union, not_or]
      refine ⟨hne.symm, ?_, ?_⟩
      · simp only [L, E, Finset.mem_filter, Finset.mem_univ, true_and] at ht2E ⊢
        exact not_lt_of_ge (le_of_eq ht2E.symm)
      · intro h
        exact (Finset.mem_erase.mp (hAE' h)).1 rfl
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, v, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [S, Finset.mem_insert, Finset.mem_union] at ht
      rcases ht with rfl | htL | htA
      · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht1E
        exact le_of_eq ht1E
      · simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at htL
        exact le_of_lt htL
      · have htE : t ∈ E := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAE' htA))
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at htE
        exact le_of_eq htE
    · refine ⟨t1, Finset.mem_insert_self _ _, ?_⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht1E
      exact ht1E
    · intro t ht
      by_contra hlt
      exact ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ (by simp [L, not_le.mp hlt])))
    · refine ⟨t2, ht2notS, ?_⟩
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at ht2E
      exact ht2E

private def cntLt {n : ℕ} (y : Fin 5 → Fin (n + 1)) (m : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun t => y t < m)).card

private def cntGt {n : ℕ} (y : Fin 5 → Fin (n + 1)) (m : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun t => m < y t)).card

private def cntEq {n : ℕ} (y : Fin 5 → Fin (n + 1)) (m : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter (fun t => y t = m)).card

private def isMedian {n : ℕ} (y : Fin 5 → Fin (n + 1)) (m : Fin (n + 1)) : Prop :=
  cntLt y m ≤ 2 ∧ cntGt y m ≤ 2

private lemma cnt_sum {n : ℕ} (y : Fin 5 → Fin (n + 1)) (m : Fin (n + 1)) :
    cntLt y m + cntEq y m + cntGt y m = 5 := by
  simpa [cntLt, cntEq, cntGt] using card_trichotomy y m

private lemma exists_unique_median {n : ℕ} (y : Fin 5 → Fin (n + 1)) :
    ∃! m : Fin (n + 1), isMedian y m := by
  set S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun m => 3 ≤ (Finset.univ.filter (fun t : Fin 5 => y t ≤ m)).card)
  have hS : S.Nonempty := by
    refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hall : Finset.univ.filter (fun t : Fin 5 => y t ≤ ⟨n, Nat.lt_succ_self n⟩) = Finset.univ := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def]
      exact Nat.le_of_lt_succ (y t).2
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  set m := S.min' hS
  have hmS : m ∈ S := Finset.min'_mem S hS
  have hle3 : 3 ≤ (Finset.univ.filter (fun t : Fin 5 => y t ≤ m)).card := by
    simpa [S] using hmS
  have hGt : cntGt y m ≤ 2 := by
    have hcomp : (Finset.univ.filter (fun t : Fin 5 => y t ≤ m)).card + cntGt y m = 5 := by
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t ≤ m))
          (Finset.univ.filter (fun t : Fin 5 => m < y t)) := by
        rw [Finset.disjoint_filter]
        intro t _ h1 h2
        exact not_lt_of_ge h1 h2
      rw [cntGt, ← Finset.card_union_of_disjoint hdisj]
      have huniv : Finset.univ.filter (fun t : Fin 5 => y t ≤ m) ∪
          Finset.univ.filter (fun t : Fin 5 => m < y t) = Finset.univ := by
        ext t
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt (y t) m
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  have hLt : cntLt y m ≤ 2 := by
    by_cases hm0 : m.1 = 0
    · have hempty : Finset.univ.filter (fun t : Fin 5 => y t < m) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          Fin.lt_def, hm0]
        omega
      rw [cntLt, hempty, Finset.card_empty]
      omega
    · set m' : Fin (n + 1) := ⟨m.1 - 1, by omega⟩
      have hm'lt : m' < m := by
        rw [Fin.lt_def]
        show m.1 - 1 < m.1
        omega
      have hm'notS : m' ∉ S := fun h => not_lt_of_ge (Finset.min'_le S m' h) hm'lt
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hm'notS
      have heq : Finset.univ.filter (fun t : Fin 5 => y t < m) =
          Finset.univ.filter (fun t : Fin 5 => y t ≤ m') := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
        show (y t).1 < m.1 ↔ (y t).1 ≤ m.1 - 1
        omega
      rw [cntLt, heq]
      omega
  refine ⟨m, ⟨hLt, hGt⟩, ?_⟩
  intro m2 hm2
  by_contra hne
  have hlt_contra : ∀ u v : Fin (n + 1), isMedian y u → isMedian y v → u < v → False := by
    intro u v hu hv huv
    have hsub : Finset.univ.filter (fun t : Fin 5 => y t ≤ u) ⊆
        Finset.univ.filter (fun t : Fin 5 => y t < v) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact lt_of_le_of_lt ht huv
    have hle_card : (Finset.univ.filter (fun t : Fin 5 => y t ≤ u)).card = cntLt y u + cntEq y u := by
      have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t < u))
          (Finset.univ.filter (fun t : Fin 5 => y t = u)) := by
        rw [Finset.disjoint_filter]
        intro t _ h1 h2
        exact ne_of_lt h1 h2
      rw [cntLt, cntEq, ← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_iff_lt_or_eq
    have h1 := Finset.card_le_card hsub
    have h2 := cnt_sum y u
    have hu2 := hu.2
    have hv1 := hv.1
    change _ ≤ cntLt y v at h1
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt_contra m2 m hm2 ⟨hLt, hGt⟩ h
  · exact hlt_contra m m2 ⟨hLt, hGt⟩ hm2 h

private def isBadWith {n : ℕ} (a : Fin (n + 1)) (y : Fin 5 → Fin (n + 1)) : Prop :=
  ∃ v : Fin (n + 1),
    (if a < v then 1 else 0) + cntLt y v ≤ 2 ∧
    (if v < a then 1 else 0) + cntGt y v ≤ 2 ∧
    2 ≤ (if a = v then 1 else 0) + cntEq y v

private lemma not_isBadWith_iff {n : ℕ} (a : Fin (n + 1)) (y : Fin 5 → Fin (n + 1))
    (m : Fin (n + 1)) (hm : isMedian y m) :
    ¬ isBadWith a y ↔ (a < m ∧ cntLt y m = 2) ∨ (m < a ∧ cntGt y m = 2) := by
  have hsum := cnt_sum y m
  have hmL := hm.1
  have hmR := hm.2
  constructor
  · intro hnb
    rcases lt_trichotomy a m with hlt | heq | hgt
    · left
      refine ⟨hlt, ?_⟩
      by_contra hne
      apply hnb
      refine ⟨m, ?_, ?_, ?_⟩
      · simp [hlt]; omega
      · simp [not_lt_of_gt hlt]; omega
      · simp [ne_of_lt hlt]; omega
    · exfalso
      apply hnb
      refine ⟨m, ?_, ?_, ?_⟩
      · simp [heq]; omega
      · simp [heq]; omega
      · simp [heq]; omega
    · right
      refine ⟨hgt, ?_⟩
      by_contra hne
      apply hnb
      refine ⟨m, ?_, ?_, ?_⟩
      · simp [not_lt_of_gt hgt]; omega
      · simp [hgt]; omega
      · simp [ne_of_gt hgt]; omega
  · rintro (⟨hlt, hL2⟩ | ⟨hgt, hR2⟩) ⟨v, hvL, hvR, hvE⟩
    · rcases lt_trichotomy v m with hvm | rfl | hmv
      · have hsub : Finset.univ.filter (fun t : Fin 5 => y t = m) ∪
            Finset.univ.filter (fun t : Fin 5 => m < y t) ⊆
            Finset.univ.filter (fun t : Fin 5 => v < y t) := by
          intro t ht
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with h | h
          · exact h.symm ▸ hvm
          · exact lt_trans hvm h
        have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t = m))
            (Finset.univ.filter (fun t : Fin 5 => m < y t)) := by
          rw [Finset.disjoint_filter]
          intro t _ h1 h2
          exact ne_of_gt h2 h1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        change cntEq y m + cntGt y m ≤ cntGt y v at hle
        omega
      · simp [hlt, hL2] at hvL
      · have hsub : Finset.univ.filter (fun t : Fin 5 => y t < m) ∪
            Finset.univ.filter (fun t : Fin 5 => y t = m) ⊆
            Finset.univ.filter (fun t : Fin 5 => y t < v) := by
          intro t ht
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with h | h
          · exact lt_trans h hmv
          · exact h.symm ▸ hmv
        have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t < m))
            (Finset.univ.filter (fun t : Fin 5 => y t = m)) := by
          rw [Finset.disjoint_filter]
          intro t _ h1 h2
          exact ne_of_lt h1 h2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        change cntLt y m + cntEq y m ≤ cntLt y v at hle
        omega
    · rcases lt_trichotomy v m with hvm | rfl | hmv
      · have hsub : Finset.univ.filter (fun t : Fin 5 => y t = m) ∪
            Finset.univ.filter (fun t : Fin 5 => m < y t) ⊆
            Finset.univ.filter (fun t : Fin 5 => v < y t) := by
          intro t ht
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with h | h
          · exact h.symm ▸ hvm
          · exact lt_trans hvm h
        have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t = m))
            (Finset.univ.filter (fun t : Fin 5 => m < y t)) := by
          rw [Finset.disjoint_filter]
          intro t _ h1 h2
          exact ne_of_gt h2 h1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        change cntEq y m + cntGt y m ≤ cntGt y v at hle
        omega
      · simp [hgt, hR2] at hvR
      · have hsub : Finset.univ.filter (fun t : Fin 5 => y t < m) ∪
            Finset.univ.filter (fun t : Fin 5 => y t = m) ⊆
            Finset.univ.filter (fun t : Fin 5 => y t < v) := by
          intro t ht
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          rcases ht with h | h
          · exact lt_trans h hmv
          · exact h.symm ▸ hmv
        have hdisj : Disjoint (Finset.univ.filter (fun t : Fin 5 => y t < m))
            (Finset.univ.filter (fun t : Fin 5 => y t = m)) := by
          rw [Finset.disjoint_filter]
          intro t _ h1 h2
          exact ne_of_lt h1 h2
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj] at hle
        change cntLt y m + cntEq y m ≤ cntLt y v at hle
        omega

private def mid {n : ℕ} (x : Fin 7 → Fin (n + 1)) : Fin 5 → Fin (n + 1) :=
  fun t => x ⟨t.1 + 1, by omega⟩

private lemma good_iff_not_isBadWith {n : ℕ} (x : Fin 7 → Fin (n + 1)) :
    good x = true ↔ ¬ isBadWith (x 0) (mid x) ∧ ¬ isBadWith (x 6) (mid x) := by
  have hget : ∀ (i : ℕ) (hi : i < 2) (t : Fin 6), get x (i + t.1) = (x ⟨i + t.1, by omega⟩ : ℕ) := by
    intro i hi t
    unfold OMA.S_oeis_a250016.get
    rw [dif_pos (by omega)]
  have hwin : ∀ (i : ℕ) (hi : i < 2),
      (∃ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
        ∃ v < n + 1, (∀ t ∈ S, get x (i + t) ≤ v) ∧ (∃ t ∈ S, get x (i + t) = v) ∧
          (∀ t ∉ S, v ≤ get x (i + t)) ∧ (∃ t ∉ S, get x (i + t) = v)) ↔
      badWindow (fun t : Fin 6 => x ⟨i + t.1, by omega⟩) := by
    intro i hi
    constructor
    · rintro ⟨S, hS, v, hv, h1, h2, h3, h4⟩
      refine ⟨S, hS, ⟨v, hv⟩, ?_, ?_, ?_, ?_⟩
      · intro t ht
        have := h1 t ht
        rw [hget i hi t] at this
        exact this
      · rcases h2 with ⟨t, ht, heq⟩
        rw [hget i hi t] at heq
        exact ⟨t, ht, Fin.ext heq⟩
      · intro t ht
        have := h3 t ht
        rw [hget i hi t] at this
        exact this
      · rcases h4 with ⟨t, ht, heq⟩
        rw [hget i hi t] at heq
        exact ⟨t, ht, Fin.ext heq⟩
    · rintro ⟨S, hS, v, h1, h2, h3, h4⟩
      refine ⟨S, hS, v.1, v.2, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [hget i hi t]
        exact h1 t ht
      · rcases h2 with ⟨t, ht, heq⟩
        exact ⟨t, ht, by rw [hget i hi t]; exact congrArg Fin.val heq⟩
      · intro t ht
        rw [hget i hi t]
        exact h3 t ht
      · rcases h4 with ⟨t, ht, heq⟩
        exact ⟨t, ht, by rw [hget i hi t]; exact congrArg Fin.val heq⟩
  have hcnt0 : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun t : Fin 6 => P (x ⟨0 + t.1, by omega⟩))).card =
      (if P (x 0) then 1 else 0) + (Finset.univ.filter (fun t : Fin 5 => P (mid x t))).card := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    congr 1
  have hcnt1 : ∀ (P : Fin (n + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter (fun t : Fin 6 => P (x ⟨1 + t.1, by omega⟩))).card =
      (if P (x 6) then 1 else 0) + (Finset.univ.filter (fun t : Fin 5 => P (mid x t))).card := by
    intro P _
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc, add_comm]
    congr 1
  have hbad0 : badWindow (fun t : Fin 6 => x ⟨0 + t.1, by omega⟩) ↔ isBadWith (x 0) (mid x) := by
    rw [badWindow_iff, isBadWith]
    refine exists_congr fun v => ?_
    rw [hcnt0 (· < v), hcnt0 (v < ·), hcnt0 (· = v)]
    rfl
  have hbad1 : badWindow (fun t : Fin 6 => x ⟨1 + t.1, by omega⟩) ↔ isBadWith (x 6) (mid x) := by
    rw [badWindow_iff, isBadWith]
    refine exists_congr fun v => ?_
    rw [hcnt1 (· < v), hcnt1 (v < ·), hcnt1 (· = v)]
    rfl
  rw [good, decide_eq_true_iff]
  constructor
  · intro h
    exact ⟨fun hb => h 0 (by omega) ((hwin 0 (by omega)).mpr (hbad0.mpr hb)),
           fun hb => h 1 (by omega) ((hwin 1 (by omega)).mpr (hbad1.mpr hb))⟩
  · rintro ⟨h0, h1⟩ i hi
    interval_cases i
    · exact fun hb => h0 (hbad0.mp ((hwin 0 (by omega)).mp hb))
    · exact fun hb => h1 (hbad1.mp ((hwin 1 (by omega)).mp hb))

private def splitEquiv (n : ℕ) :
    (Fin 7 → Fin (n + 1)) ≃ Fin (n + 1) × (Fin 5 → Fin (n + 1)) × Fin (n + 1) where
  toFun x := (x 0, mid x, x 6)
  invFun p := fun i =>
    if h0 : i.1 = 0 then p.1
    else if h6 : i.1 = 6 then p.2.2
    else p.2.1 ⟨i.1 - 1, by omega⟩
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, y, b⟩
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext t
    fin_cases t <;> rfl

private def pairSet (l r : ℕ) : Finset (Finset (Fin 5) × Finset (Fin 5)) :=
  ((Finset.univ.powersetCard l) ×ˢ (Finset.univ.powersetCard r)).filter (fun p => Disjoint p.1 p.2)

private lemma card_pairSet_2_2 : (pairSet 2 2).card = 30 := by decide
private lemma card_pairSet_2_1 : (pairSet 2 1).card = 30 := by decide
private lemma card_pairSet_2_0 : (pairSet 2 0).card = 10 := by decide
private lemma card_pairSet_1_2 : (pairSet 1 2).card = 30 := by decide
private lemma card_pairSet_0_2 : (pairSet 0 2).card = 10 := by decide

private lemma card_lt_fin (n : ℕ) (m : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin (n + 1) => v < m)).card = m.1 := by
  have heq : Finset.univ.filter (fun v : Fin (n + 1) => v < m) =
      (Finset.range m.1).attach.image (fun k => ⟨k.1, lt_trans (Finset.mem_range.mp k.2) m.2⟩) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists, Finset.mem_range, Fin.lt_def]
    constructor
    · intro hv
      exact ⟨v.1, hv, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [heq, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_range]
  · intro a b hab
    exact Subtype.ext (congrArg Fin.val hab)

private lemma card_gt_fin (n : ℕ) (m : Fin (n + 1)) :
    (Finset.univ.filter (fun v : Fin (n + 1) => m < v)).card = n - m.1 := by
  have htri := card_trichotomy (fun v : Fin (n + 1) => v) m
  have heq1 : (Finset.univ.filter (fun v : Fin (n + 1) => v = m)).card = 1 := by
    rw [Finset.filter_eq', if_pos (Finset.mem_univ m), Finset.card_singleton]
  rw [card_lt_fin, heq1, Fintype.card_fin] at htri
  omega

private lemma card_y_eq (n : ℕ) (m : Fin (n + 1)) (l r : ℕ) :
    (Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => cntLt y m = l ∧ cntGt y m = r)).card =
      (pairSet l r).card * m.1 ^ l * (n - m.1) ^ r := by
  let f : (Fin 5 → Fin (n + 1)) → Finset (Fin 5) × Finset (Fin 5) :=
    fun y => (Finset.univ.filter (fun t => y t < m), Finset.univ.filter (fun t => m < y t))
  have hmaps : ∀ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => cntLt y m = l ∧ cntGt y m = r),
      f y ∈ pairSet l r := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard, f]
    refine ⟨⟨⟨Finset.subset_univ _, hy.1⟩, ⟨Finset.subset_univ _, hy.2⟩⟩, ?_⟩
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    exact not_lt_of_gt h1 h2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ p ∈ pairSet l r,
      ((Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => cntLt y m = l ∧ cntGt y m = r)).filter
        (fun y => f y = p)).card = m.1 ^ l * (n - m.1) ^ r := by
    rintro ⟨A, B⟩ hp
    simp only [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨⟨_, hAc⟩, ⟨_, hBc⟩⟩, hdisj⟩
    let P : Fin 5 → Fin (n + 1) → Prop :=
      fun t v => if t ∈ A then v < m else if t ∈ B then m < v else v = m
    have hfilt : (Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => cntLt y m = l ∧ cntGt y m = r)).filter
        (fun y => f y = (A, B)) =
        Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => ∀ t, P t (y t)) := by
      ext y
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Prod.mk.injEq, f, cntLt, cntGt]
      constructor
      · rintro ⟨_, hA, hB⟩ t
        simp only [P]
        split_ifs with htA htB
        · have : t ∈ Finset.univ.filter (fun t => y t < m) := hA ▸ htA
          simpa using this
        · have : t ∈ Finset.univ.filter (fun t => m < y t) := hB ▸ htB
          simpa using this
        · have h1 : ¬ (y t < m) := by
            intro h
            have : t ∈ A := hA ▸ (by simpa using h)
            exact htA this
          have h2 : ¬ (m < y t) := by
            intro h
            have : t ∈ B := hB ▸ (by simpa using h)
            exact htB this
          exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
      · intro hP
        have hA : Finset.univ.filter (fun t => y t < m) = A := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hPt := hP t
          simp only [P] at hPt
          split_ifs at hPt with htA htB
          · exact iff_of_true hPt htA
          · exact iff_of_false (not_lt_of_gt hPt) htA
          · exact iff_of_false (by rw [hPt]; exact lt_irrefl m) htA
        have hB : Finset.univ.filter (fun t => m < y t) = B := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hPt := hP t
          simp only [P] at hPt
          split_ifs at hPt with htA htB
          · have htnotB : t ∉ B := Finset.disjoint_left.mp hdisj htA
            exact iff_of_false (not_lt_of_gt hPt) htnotB
          · exact iff_of_true hPt htB
          · exact iff_of_false (by rw [hPt]; exact lt_irrefl m) htB
        exact ⟨⟨hA ▸ hAc, hB ▸ hBc⟩, hA, hB⟩
    rw [hfilt]
    let e : {y : Fin 5 → Fin (n + 1) // ∀ t, P t (y t)} ≃
        ∀ t : Fin 5, {v : Fin (n + 1) // P t v} :=
      Equiv.subtypePiEquivPi
    have hcard : (Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => ∀ t, P t (y t))).card =
        ∏ t : Fin 5, (Finset.univ.filter (fun v : Fin (n + 1) => P t v)).card := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Fintype.card_subtype]
    rw [hcard]
    have hterm : ∀ t : Fin 5, (Finset.univ.filter (fun v : Fin (n + 1) => P t v)).card =
        if t ∈ A then m.1 else if t ∈ B then n - m.1 else 1 := by
      intro t
      simp only [P]
      split_ifs with htA htB
      · exact card_lt_fin n m
      · exact card_gt_fin n m
      · rw [Finset.filter_eq', if_pos (Finset.mem_univ m), Finset.card_singleton]
    simp_rw [hterm]
    have hprod : ∏ t : Fin 5, (if t ∈ A then m.1 else if t ∈ B then n - m.1 else 1) =
        (∏ _t ∈ A, m.1) * (∏ _t ∈ B, (n - m.1)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => t ∈ A)]
      have h1 : Finset.univ.filter (fun t : Fin 5 => t ∈ A) = A := by ext t; simp
      rw [h1]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => if_pos ht
      · rw [← Finset.prod_filter_mul_prod_filter_not _ (fun t => t ∈ B)]
        have h2 : (Finset.univ.filter (fun t : Fin 5 => t ∉ A)).filter (fun t => t ∈ B) = B := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          exact fun htB => Finset.disjoint_right.mp hdisj htB
        rw [h2]
        have h3 : ∏ t ∈ (Finset.univ.filter (fun t : Fin 5 => t ∉ A)).filter (fun t => t ∉ B),
            (if t ∈ A then m.1 else if t ∈ B then n - m.1 else 1) = 1 := by
          refine Finset.prod_eq_one fun t ht => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          rw [if_neg ht.1, if_neg ht.2]
        rw [h3, mul_one]
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [if_neg (Finset.disjoint_right.mp hdisj ht), if_pos ht]
    rw [hprod, Finset.prod_const, Finset.prod_const, hAc, hBc]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_assoc]

private lemma a_nat_sum (n : ℕ) :
    ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter (fun x => good x)).card =
      ∑ m ∈ Finset.range (n + 1),
        (30 * m ^ 2 * (n - m) ^ 2 * n ^ 2 +
         (30 * m ^ 2 * (n - m) + 10 * m ^ 2) * m ^ 2 +
         (30 * m * (n - m) ^ 2 + 10 * (n - m) ^ 2) * (n - m) ^ 2) := by
  classical
  have h1 : ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter (fun x => good x)).card =
      ∑ y : Fin 5 → Fin (n + 1),
        ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2 := by
    have hcard_eq : ((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter (fun x => good x)).card =
        (Finset.univ.filter (fun p : Fin (n + 1) × (Fin 5 → Fin (n + 1)) × Fin (n + 1) =>
          ¬ isBadWith p.1 p.2.1 ∧ ¬ isBadWith p.2.2 p.2.1)).card := by
      refine Finset.card_bij (fun x _ => splitEquiv n x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact (good_iff_not_isBadWith x).mp hx
      · intro x1 _ x2 _ h
        exact (splitEquiv n).injective h
      · rintro ⟨a, y, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(splitEquiv n).symm (a, y, b), ?_, (splitEquiv n).apply_symm_apply (a, y, b)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [good_iff_not_isBadWith]
        have hsp : ((splitEquiv n).symm (a, y, b) 0, mid ((splitEquiv n).symm (a, y, b)),
            (splitEquiv n).symm (a, y, b) 6) = (a, y, b) :=
          (splitEquiv n).apply_symm_apply (a, y, b)
        simp only [Prod.mk.injEq] at hsp
        rw [hsp.1, hsp.2.1, hsp.2.2]
        exact hp
    rw [hcard_eq]
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : Fin (n + 1) × (Fin 5 → Fin (n + 1)) × Fin (n + 1) => p.2.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    set S := Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)
    have hfib : ((Finset.univ.filter (fun p : Fin (n + 1) × (Fin 5 → Fin (n + 1)) × Fin (n + 1) =>
        ¬ isBadWith p.1 p.2.1 ∧ ¬ isBadWith p.2.2 p.2.1)).filter (fun p => p.2.1 = y)).card =
        (S ×ˢ S).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hp.2]
        exact hp.1
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext (hp1.2.trans hp2.2.symm) h.2)
      · rintro ⟨a, b⟩ hab
        simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        exact ⟨(a, y, b), by simp [hab], rfl⟩
    rw [hfib, Finset.card_product, sq]
  rw [h1]
  have hpart : ∑ y : Fin 5 → Fin (n + 1),
      ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2 =
      ∑ m : Fin (n + 1), ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y m),
        ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2 := by
    let med : (Fin 5 → Fin (n + 1)) → Fin (n + 1) :=
      fun y => (exists_unique_median y).choose
    rw [← Finset.sum_fiberwise_of_maps_to (g := med) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rw [← h]
      exact (exists_unique_median y).choose_spec.1
    · intro h
      exact ((exists_unique_median y).choose_spec.2 m h).symm
  rw [hpart]
  let g : ℕ → ℕ := fun m =>
    if h : m < n + 1 then
      ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y ⟨m, h⟩),
        ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2
    else 0
  have hrew : ∑ m : Fin (n + 1),
      ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y m),
        ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2 =
      ∑ m : Fin (n + 1), g m.1 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [g, dif_pos m.2, Fin.eta]
  rw [hrew, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < n + 1 := Finset.mem_range.mp hm
  simp only [g, dif_pos hmlt]
  set mf : Fin (n + 1) := ⟨m, hmlt⟩
  have hval : ∀ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y mf),
      ((Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y)).card) ^ 2 =
      if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
      else if cntLt y mf = 2 then m ^ 2
      else if cntGt y mf = 2 then (n - m) ^ 2
      else 0 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hset : Finset.univ.filter (fun v : Fin (n + 1) => ¬ isBadWith v y) =
        Finset.univ.filter (fun v : Fin (n + 1) =>
          (v < mf ∧ cntLt y mf = 2) ∨ (mf < v ∧ cntGt y mf = 2)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact not_isBadWith_iff v y mf hy
    rw [hset]
    by_cases hL : cntLt y mf = 2 <;> by_cases hR : cntGt y mf = 2
    · simp only [hL, hR, and_self, ↓reduceIte, and_true]
      have hdisj : Disjoint (Finset.univ.filter (fun v : Fin (n + 1) => v < mf))
          (Finset.univ.filter (fun v : Fin (n + 1) => mf < v)) := by
        rw [Finset.disjoint_filter]
        intro v _ h1 h2
        exact not_lt_of_gt h1 h2
      have hunion : Finset.univ.filter (fun v : Fin (n + 1) => v < mf ∨ mf < v) =
          Finset.univ.filter (fun v : Fin (n + 1) => v < mf) ∪
          Finset.univ.filter (fun v : Fin (n + 1) => mf < v) := by
        ext v; simp
      rw [hunion, Finset.card_union_of_disjoint hdisj, card_lt_fin, card_gt_fin]
      have : mf.1 + (n - mf.1) = n := by show m + (n - m) = n; omega
      rw [this]
    · simp only [hL, hR, and_false, ↓reduceIte, and_true, or_false]
      rw [card_lt_fin]
    · simp only [hL, hR, and_false, ↓reduceIte, and_true, false_or]
      rw [card_gt_fin]
    · simp only [hL, hR, and_false, ↓reduceIte, or_self, Finset.filter_false, Finset.card_empty]
      norm_num
  rw [Finset.sum_congr rfl hval]
  let cls (l r : ℕ) : Finset (Fin 5 → Fin (n + 1)) :=
    Finset.univ.filter (fun y => cntLt y mf = l ∧ cntGt y mf = r)
  have hcls_disj : ∀ l1 r1 l2 r2, (l1 ≠ l2 ∨ r1 ≠ r2) → Disjoint (cls l1 r1) (cls l2 r2) := by
    intro l1 r1 l2 r2 hne
    simp only [cls]
    rw [Finset.disjoint_filter]
    intro y _ h1 h2
    omega
  have hsplit : ∑ y ∈ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y mf),
      (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
       else if cntLt y mf = 2 then m ^ 2
       else if cntGt y mf = 2 then (n - m) ^ 2
       else 0) =
      (cls 2 2).card * n ^ 2 +
      ((cls 2 1).card + (cls 2 0).card) * m ^ 2 +
      ((cls 1 2).card + (cls 0 2).card) * (n - m) ^ 2 := by
    let U := cls 2 2 ∪ cls 2 1 ∪ cls 2 0 ∪ cls 1 2 ∪ cls 0 2
    have hUsub : U ⊆ Finset.univ.filter (fun y : Fin 5 → Fin (n + 1) => isMedian y mf) := by
      intro y hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [U, cls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
        exact ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hUsub]
    · have hd1 : Disjoint (cls 2 2) (cls 2 1) := hcls_disj 2 2 2 1 (by omega)
      have hd2 : Disjoint (cls 2 2 ∪ cls 2 1) (cls 2 0) :=
        Finset.disjoint_union_left.mpr ⟨hcls_disj 2 2 2 0 (by omega), hcls_disj 2 1 2 0 (by omega)⟩
      have hd3 : Disjoint (cls 2 2 ∪ cls 2 1 ∪ cls 2 0) (cls 1 2) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨hcls_disj 2 2 1 2 (by omega), hcls_disj 2 1 1 2 (by omega)⟩,
          hcls_disj 2 0 1 2 (by omega)⟩
      have hd4 : Disjoint (cls 2 2 ∪ cls 2 1 ∪ cls 2 0 ∪ cls 1 2) (cls 0 2) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hcls_disj 2 2 0 2 (by omega), hcls_disj 2 1 0 2 (by omega)⟩,
            hcls_disj 2 0 0 2 (by omega)⟩,
          hcls_disj 1 2 0 2 (by omega)⟩
      simp only [U]
      rw [Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1]
      have s22 : ∑ y ∈ cls 2 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
          else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0) =
          (cls 2 2).card * n ^ 2 := by
        calc ∑ y ∈ cls 2 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
              else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0)
            = ∑ _y ∈ cls 2 2, n ^ 2 := Finset.sum_congr rfl fun y hy => by
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [hy.1, hy.2]
          _ = (cls 2 2).card * n ^ 2 := by simp
      have s21 : ∑ y ∈ cls 2 1, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
          else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0) =
          (cls 2 1).card * m ^ 2 := by
        calc ∑ y ∈ cls 2 1, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
              else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0)
            = ∑ _y ∈ cls 2 1, m ^ 2 := Finset.sum_congr rfl fun y hy => by
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [hy.1, hy.2]
          _ = (cls 2 1).card * m ^ 2 := by simp
      have s20 : ∑ y ∈ cls 2 0, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
          else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0) =
          (cls 2 0).card * m ^ 2 := by
        calc ∑ y ∈ cls 2 0, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
              else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0)
            = ∑ _y ∈ cls 2 0, m ^ 2 := Finset.sum_congr rfl fun y hy => by
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [hy.1, hy.2]
          _ = (cls 2 0).card * m ^ 2 := by simp
      have s12 : ∑ y ∈ cls 1 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
          else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0) =
          (cls 1 2).card * (n - m) ^ 2 := by
        calc ∑ y ∈ cls 1 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
              else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0)
            = ∑ _y ∈ cls 1 2, (n - m) ^ 2 := Finset.sum_congr rfl fun y hy => by
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [hy.1, hy.2]
          _ = (cls 1 2).card * (n - m) ^ 2 := by simp
      have s02 : ∑ y ∈ cls 0 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
          else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0) =
          (cls 0 2).card * (n - m) ^ 2 := by
        calc ∑ y ∈ cls 0 2, (if cntLt y mf = 2 ∧ cntGt y mf = 2 then n ^ 2
              else if cntLt y mf = 2 then m ^ 2 else if cntGt y mf = 2 then (n - m) ^ 2 else 0)
            = ∑ _y ∈ cls 0 2, (n - m) ^ 2 := Finset.sum_congr rfl fun y hy => by
              simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hy
              simp [hy.1, hy.2]
          _ = (cls 0 2).card * (n - m) ^ 2 := by simp
      rw [s22, s21, s20, s12, s02]
      ring
    · intro y hy hnotU
      have hy' : cntLt y mf ≤ 2 ∧ cntGt y mf ≤ 2 := (Finset.mem_filter.mp hy).2
      simp only [U, cls, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hnotU
      have hneL : cntLt y mf ≠ 2 := by
        intro hL
        have hR : cntGt y mf ≤ 2 := hy'.2
        interval_cases h : cntGt y mf
        · exact hnotU.1.1.2 ⟨hL, rfl⟩
        · exact hnotU.1.1.1.2 ⟨hL, rfl⟩
        · exact hnotU.1.1.1.1 ⟨hL, rfl⟩
      have hneR : cntGt y mf ≠ 2 := by
        intro hR
        have hL : cntLt y mf ≤ 2 := hy'.1
        interval_cases h : cntLt y mf
        · exact hnotU.2 ⟨rfl, hR⟩
        · exact hnotU.1.2 ⟨rfl, hR⟩
        · exact hnotU.1.1.1.1 ⟨rfl, hR⟩
      simp [hneL, hneR]
  rw [hsplit]
  have hc22 : (cls 2 2).card = 30 * m ^ 2 * (n - m) ^ 2 := by
    simpa [cls, mf, card_pairSet_2_2] using card_y_eq n mf 2 2
  have hc21 : (cls 2 1).card = 30 * m ^ 2 * (n - m) := by
    simpa [cls, mf, card_pairSet_2_1] using card_y_eq n mf 2 1
  have hc20 : (cls 2 0).card = 10 * m ^ 2 := by
    simpa [cls, mf, card_pairSet_2_0] using card_y_eq n mf 2 0
  have hc12 : (cls 1 2).card = 30 * m * (n - m) ^ 2 := by
    simpa [cls, mf, card_pairSet_1_2] using card_y_eq n mf 1 2
  have hc02 : (cls 0 2).card = 10 * (n - m) ^ 2 := by
    simpa [cls, mf, card_pairSet_0_2] using card_y_eq n mf 0 2
  rw [hc22, hc21, hc20, hc12, hc02]

private lemma sum_pow0 (n : ℕ) :
    ∑ _m ∈ Finset.range (n + 1), (1 : ℚ) = (n : ℚ) + 1 := by
  simp

private lemma sum_pow1 (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow2 (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℚ) ^ 2 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow3 (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℚ) ^ 3 =
      (n : ℚ) ^ 2 * ((n : ℚ) + 1) ^ 2 / 4 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow4 (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (m : ℚ) ^ 4 =
      (n : ℚ) * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (3 * (n : ℚ) ^ 2 + 3 * (n : ℚ) - 1) / 30 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma a_eq_poly (n : ℕ) :
    (a n : ℚ) = (n : ℚ) ^ 7 + 2 * (n : ℚ) ^ 6 + 4 * (n : ℚ) ^ 5 + 5 * (n : ℚ) ^ 4 +
      (17 / 3) * (n : ℚ) ^ 3 + 3 * (n : ℚ) ^ 2 - (2 / 3) * (n : ℚ) := by
  have hcast : (a n : ℚ) =
      (((Finset.univ : Finset (Fin 7 → Fin (n + 1))).filter (fun x => good x)).card : ℚ) := by
    simp [a]
  rw [hcast, a_nat_sum]
  push_cast
  have hsub : ∀ m ∈ Finset.range (n + 1),
      (30 * (m : ℚ) ^ 2 * ((n - m : ℕ) : ℚ) ^ 2 * (n : ℚ) ^ 2 +
       (30 * (m : ℚ) ^ 2 * ((n - m : ℕ) : ℚ) + 10 * (m : ℚ) ^ 2) * (m : ℚ) ^ 2 +
       (30 * (m : ℚ) * ((n - m : ℕ) : ℚ) ^ 2 + 10 * ((n - m : ℕ) : ℚ) ^ 2) * ((n - m : ℕ) : ℚ) ^ 2) =
      (10 * (n : ℚ) ^ 4) * (1 : ℚ) +
      (30 * (n : ℚ) ^ 4 - 40 * (n : ℚ) ^ 3) * (m : ℚ) +
      (30 * (n : ℚ) ^ 4 - 120 * (n : ℚ) ^ 3 + 60 * (n : ℚ) ^ 2) * (m : ℚ) ^ 2 +
      (-60 * (n : ℚ) ^ 3 + 180 * (n : ℚ) ^ 2 - 40 * (n : ℚ)) * (m : ℚ) ^ 3 +
      (30 * (n : ℚ) ^ 2 - 90 * (n : ℚ) + 20) * (m : ℚ) ^ 4 := by
    intro m hm
    have hle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Nat.cast_sub hle]
    ring
  rw [Finset.sum_congr rfl hsub]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_pow0, sum_pow1, sum_pow2, sum_pow3, sum_pow4]
  ring

private lemma a_recurrence (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) +
      56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  simp only [a_eq_poly]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
      Nat.cast_sub (by omega : 7 ≤ n), Nat.cast_sub (by omega : 8 ≤ n)]
  push_cast
  ring

open PowerSeries in
theorem main_proof :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = 20 * X * (1 + 4 * X + X ^ 2) * (1 + 14 * X + 23 * X ^ 2 + 4 * X ^ 3)) ∧
    (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) := by
  refine ⟨?_, a_recurrence⟩
  have hmk : PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) =
      PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext k
    simp only [coeff_mk]
    cases k with
    | zero => simp [a_eq_poly]
    | succ k => simp
  rw [hmk]
  set f : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hmul : f * ((1 - X) ^ 8 : PowerSeries ℚ) =
      f - C (8 : ℚ) * (f * X) + C (28 : ℚ) * (f * X ^ 2) - C (56 : ℚ) * (f * X ^ 3) +
      C (70 : ℚ) * (f * X ^ 4) - C (56 : ℚ) * (f * X ^ 5) + C (28 : ℚ) * (f * X ^ 6) -
      C (8 : ℚ) * (f * X ^ 7) + f * X ^ 8 := by
    simp only [map_ofNat]
    ring
  have hR : (20 * X * (1 + 4 * X + X ^ 2) * (1 + 14 * X + 23 * X ^ 2 + 4 * X ^ 3) : PowerSeries ℚ) =
      C (20 : ℚ) * X + C (360 : ℚ) * X ^ 2 + C (1600 : ℚ) * X ^ 3 +
      C (2200 : ℚ) * X ^ 4 + C (780 : ℚ) * X ^ 5 + C (80 : ℚ) * X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hmul, hR]
  ext k
  have hc1 : ∀ d, coeff k (f * X ^ d) = if d ≤ k then (a (k - d) : ℚ) else 0 := by
    intro d
    rw [coeff_mul_X_pow']
    simp [f]
  have hcX : coeff k (f * X) = if 1 ≤ k then (a (k - 1) : ℚ) else 0 := by
    simpa [pow_one] using hc1 1
  simp only [map_add, map_sub, coeff_C_mul, hc1, hcX, coeff_X, coeff_X_pow, f, coeff_mk]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [a_eq_poly]
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · simp [a_eq_poly]; norm_num
  · have hrec := a_recurrence (k + 9) (by omega)
    have h1 : 1 ≤ k + 9 := by omega
    have h2 : 2 ≤ k + 9 := by omega
    have h3 : 3 ≤ k + 9 := by omega
    have h4 : 4 ≤ k + 9 := by omega
    have h5 : 5 ≤ k + 9 := by omega
    have h6 : 6 ≤ k + 9 := by omega
    have h7 : 7 ≤ k + 9 := by omega
    have h8 : 8 ≤ k + 9 := by omega
    have hn1 : k + 9 ≠ 1 := by omega
    have hn2 : k + 9 ≠ 2 := by omega
    have hn3 : k + 9 ≠ 3 := by omega
    have hn4 : k + 9 ≠ 4 := by omega
    have hn5 : k + 9 ≠ 5 := by omega
    have hn6 : k + 9 ≠ 6 := by omega
    change (a (k + 9) : ℚ) -
      8 * (if 1 ≤ k + 9 then (a (k + 9 - 1) : ℚ) else 0) +
      28 * (if 2 ≤ k + 9 then (a (k + 9 - 2) : ℚ) else 0) -
      56 * (if 3 ≤ k + 9 then (a (k + 9 - 3) : ℚ) else 0) +
      70 * (if 4 ≤ k + 9 then (a (k + 9 - 4) : ℚ) else 0) -
      56 * (if 5 ≤ k + 9 then (a (k + 9 - 5) : ℚ) else 0) +
      28 * (if 6 ≤ k + 9 then (a (k + 9 - 6) : ℚ) else 0) -
      8 * (if 7 ≤ k + 9 then (a (k + 9 - 7) : ℚ) else 0) +
      (if 8 ≤ k + 9 then (a (k + 9 - 8) : ℚ) else 0) =
      20 * (if k + 9 = 1 then 1 else 0) +
      360 * (if k + 9 = 2 then 1 else 0) +
      1600 * (if k + 9 = 3 then 1 else 0) +
      2200 * (if k + 9 = 4 then 1 else 0) +
      780 * (if k + 9 = 5 then 1 else 0) +
      80 * (if k + 9 = 6 then 1 else 0)
    simp only [if_pos h1, if_pos h2, if_pos h3, if_pos h4, if_pos h5, if_pos h6, if_pos h7,
      if_pos h8, if_neg hn1, if_neg hn2, if_neg hn3, if_neg hn4, if_neg hn5, if_neg hn6,
      mul_zero, add_zero]
    linarith

end OMA.A250016Proof

open OMA.A250016Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a250016.main :=
  main_proof
