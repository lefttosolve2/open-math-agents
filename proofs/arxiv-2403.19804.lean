import OMAStatements.S_arxiv_2403_19804
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `arxiv-2403.19804`: Fibonacci trees of Kronecker quiver Grassmannians

Drop the length cap `l.length ≤ 2 * n` to obtain `G ν μ η`. By induction on `d = μ - ν`, we show
simultaneously that `G ν (ν + d) 1` and `G ν (ν + d) 2` are finite of cardinalities
`Nat.fib (2 * d + 3)` and `Nat.fib (2 * d + 2)`, with list lengths bounded by `2 * d + 2` and
`2 * d + 1` respectively:
* For `G ν (μ + 1) 2`, partitioning by whether the second entry equals `μ` gives a disjoint union
  of `(μ + 1) :: ·` applied to `G ν μ 1` and head-replacement `l ↦ (μ + 1) :: l.tail` on `G ν μ 2`.
* For `G ν (μ + 1) 1`, partitioning by whether the second entry equals `μ + 1` gives a disjoint
  union of `(μ + 1) :: ·` applied to `G ν (μ + 1) 2` and head-replacement on `G ν μ 1`.

When `1 ≤ ν ≤ μ ≤ n`, the automatic length bounds satisfy `2 * (μ - ν) + 2 ≤ 2 * n`, so
`F n ν μ η = G ν μ η` for `η ∈ {1, 2}`.
-/

namespace OMA.Sub6B56_Arxiv240319804

open OMA.S_arxiv_2403_19804

private def G (ν μ η : ℕ) : Set (List ℕ) :=
  {l | 1 ≤ l.length ∧ l.head? = some μ ∧ (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]}

private lemma step_le {ν μ η : ℕ} {l : List ℕ} (hl : l ∈ G ν μ η) :
    ∀ i (h : i + 1 < l.length), l[i + 1] ≤ l[i] := by
  intro i hi
  have h := hl.2.2.2 i hi
  split_ifs at h
  · exact le_of_lt h
  · exact h

private lemma mem_le_head {l : List ℕ} {a : ℕ} (hhead : l.head? = some a)
    (hdec : ∀ i (h : i + 1 < l.length), l[i + 1] ≤ l[i]) :
    ∀ m ∈ l, m ≤ a := by
  induction l generalizing a with
  | nil => cases hhead
  | cons x xs ih =>
    have hx : x = a := Option.some.inj hhead
    subst hx
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact le_rfl
    · cases xs with
      | nil => simp at hmem
      | cons y ys =>
        have hyx : y ≤ x := hdec 0 (by simp)
        have hmy : m ≤ y := ih rfl (fun i hi => hdec (i + 1) (Nat.succ_lt_succ hi)) m hmem
        exact le_trans hmy hyx

private lemma cons_inj (a : ℕ) : Function.Injective (fun t : List ℕ => a :: t) :=
  fun _ _ h => (List.cons.inj h).2

private lemma tail_cons_injOn {ν μ η : ℕ} :
    Set.InjOn (fun l : List ℕ => (μ + 1) :: l.tail) (G ν μ η) := by
  intro l₁ hl₁ l₂ hl₂ heq
  have htail : l₁.tail = l₂.tail := (List.cons.inj heq).2
  cases l₁ with
  | nil => cases hl₁.2.1
  | cons x₁ t₁ =>
    cases l₂ with
    | nil => cases hl₂.2.1
    | cons x₂ t₂ =>
      have hx₁ : x₁ = μ := Option.some.inj hl₁.2.1
      have hx₂ : x₂ = μ := Option.some.inj hl₂.2.1
      have ht : t₁ = t₂ := htail
      rw [hx₁, hx₂, ht]

private lemma G_two_base (ν : ℕ) : G ν ν 2 = {[ν]} := by
  ext l
  constructor
  · intro hl
    cases l with
    | nil => cases hl.2.1
    | cons x t =>
      have hx : x = ν := Option.some.inj hl.2.1
      subst x
      cases t with
      | nil => rfl
      | cons y rest =>
        have h0 := hl.2.2.2 0 (by simp)
        rw [if_pos ⟨1, rfl⟩] at h0
        change y < ν at h0
        have hy := (hl.2.2.1 y (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))).1
        omega
  · intro hl
    rw [Set.mem_singleton_iff] at hl
    subst hl
    refine ⟨by simp, rfl, ?_, ?_⟩
    · intro m hm
      rw [List.mem_singleton] at hm
      omega
    · intro i hi
      simp at hi

private lemma G_one_base (ν : ℕ) : G ν ν 1 = {[ν], [ν, ν]} := by
  ext l
  constructor
  · intro hl
    cases l with
    | nil => cases hl.2.1
    | cons x t =>
      have hx : x = ν := Option.some.inj hl.2.1
      subst x
      cases t with
      | nil => exact Or.inl rfl
      | cons y rest =>
        have hy := hl.2.2.1 y (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))
        have hyeq : y = ν := by omega
        subst y
        cases rest with
        | nil => exact Or.inr rfl
        | cons z rest' =>
          have h1 := hl.2.2.2 1 (by simp)
          rw [if_pos ⟨1, rfl⟩] at h1
          change z < ν at h1
          have hz := (hl.2.2.1 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons.mpr (Or.inl rfl))))).1
          omega
  · rintro (rfl | rfl)
    · refine ⟨by simp, rfl, ?_, ?_⟩
      · intro m hm
        rw [List.mem_singleton] at hm
        omega
      · intro i hi
        simp at hi
    · refine ⟨by simp, rfl, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨le_rfl, le_rfl⟩
        · rw [List.mem_singleton] at hm'
          omega
      · intro i hi
        cases i with
        | zero =>
          rw [if_neg (by rw [Nat.even_iff]; omega)]
          exact le_rfl
        | succ j =>
          simp at hi

private lemma G_two_succ_disjoint {ν μ : ℕ} :
    Disjoint ((fun t => (μ + 1) :: t) '' G ν μ 1) ((fun l => (μ + 1) :: l.tail) '' G ν μ 2) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨l', hl', heq⟩
  have htail : l'.tail = t := (List.cons.inj heq).2
  cases l' with
  | nil => cases hl'.2.1
  | cons x tl =>
    have hx : x = μ := Option.some.inj hl'.2.1
    subst x
    have htl : tl = t := htail
    subst tl
    cases t with
    | nil => cases ht.2.1
    | cons y rest =>
      have hy : y = μ := Option.some.inj ht.2.1
      subst y
      have h0 := hl'.2.2.2 0 (by simp)
      rw [if_pos ⟨1, rfl⟩] at h0
      change μ < μ at h0
      omega

private lemma G_two_succ {ν μ : ℕ} (hνμ : ν ≤ μ) :
    G ν (μ + 1) 2 =
      ((fun t => (μ + 1) :: t) '' G ν μ 1) ∪ ((fun l => (μ + 1) :: l.tail) '' G ν μ 2) := by
  ext l
  constructor
  · intro hl
    cases l with
    | nil => cases hl.2.1
    | cons x t =>
      have hx : x = μ + 1 := Option.some.inj hl.2.1
      subst x
      cases t with
      | nil =>
        refine Or.inr ⟨[μ], ?_, rfl⟩
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rw [List.mem_singleton] at hm
          omega
        · intro i hi
          simp at hi
      | cons y rest =>
        have h0 := hl.2.2.2 0 (by simp)
        rw [if_pos ⟨1, rfl⟩] at h0
        change y < μ + 1 at h0
        have hdec : ∀ i (h : i + 1 < (y :: rest).length), (y :: rest)[i + 1] ≤ (y :: rest)[i] :=
          fun i hi => step_le hl (i + 1) (Nat.succ_lt_succ hi)
        by_cases hy : y = μ
        · subst y
          refine Or.inl ⟨μ :: rest, ?_, rfl⟩
          refine ⟨by simp, rfl, ?_, ?_⟩
          · intro m hm
            exact ⟨(hl.2.2.1 m (List.mem_cons_of_mem _ hm)).1, mem_le_head rfl hdec m hm⟩
          · intro i hi
            have h := hl.2.2.2 (i + 1) (Nat.succ_lt_succ hi)
            have hev : Even (i + 1 + 2) ↔ Even (i + 1) := by simp only [Nat.even_iff]; omega
            simp only [hev] at h
            exact h
        · have hylt : y < μ := by omega
          refine Or.inr ⟨μ :: y :: rest, ?_, rfl⟩
          refine ⟨by simp, rfl, ?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨hνμ, le_rfl⟩
            · exact ⟨(hl.2.2.1 m (List.mem_cons_of_mem _ hm')).1,
                le_trans (mem_le_head rfl hdec m hm') (le_of_lt hylt)⟩
          · intro i hi
            cases i with
            | zero =>
              rw [if_pos ⟨1, rfl⟩]
              exact hylt
            | succ j =>
              exact hl.2.2.2 (j + 1) hi
  · rintro (⟨t, ht, rfl⟩ | ⟨l', hl', rfl⟩)
    · cases t with
      | nil => cases ht.2.1
      | cons y rest =>
        have hy : y = μ := Option.some.inj ht.2.1
        subst y
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have h := ht.2.2.1 m hm'
            omega
        · intro i hi
          cases i with
          | zero =>
            rw [if_pos ⟨1, rfl⟩]
            change μ < μ + 1
            omega
          | succ j =>
            have h := ht.2.2.2 j (Nat.lt_of_succ_lt_succ hi)
            have hev : Even (j + 1 + 2) ↔ Even (j + 1) := by simp only [Nat.even_iff]; omega
            simp only [hev]
            exact h
    · cases l' with
      | nil => cases hl'.2.1
      | cons x t =>
        have hx : x = μ := Option.some.inj hl'.2.1
        subst x
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have h := hl'.2.2.1 m (List.mem_cons_of_mem _ hm')
            omega
        · intro i hi
          cases i with
          | zero =>
            cases t with
            | nil => simp at hi
            | cons y rest =>
              have h0 := hl'.2.2.2 0 (by simp)
              rw [if_pos ⟨1, rfl⟩] at h0 ⊢
              change y < μ at h0
              change y < μ + 1
              omega
          | succ j =>
            exact hl'.2.2.2 (j + 1) hi

private lemma G_one_succ_disjoint {ν μ : ℕ} :
    Disjoint ((fun t => (μ + 1) :: t) '' G ν (μ + 1) 2)
      ((fun l => (μ + 1) :: l.tail) '' G ν μ 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨l', hl', heq⟩
  have htail : l'.tail = t := (List.cons.inj heq).2
  cases l' with
  | nil => cases hl'.2.1
  | cons x tl =>
    have htl : tl = t := htail
    subst htl
    cases tl with
    | nil => cases ht.2.1
    | cons y rest =>
      have hy : y = μ + 1 := Option.some.inj ht.2.1
      subst y
      have hle := (hl'.2.2.1 (μ + 1) (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))).2
      omega

private lemma G_one_succ {ν μ : ℕ} (hνμ : ν ≤ μ) :
    G ν (μ + 1) 1 =
      ((fun t => (μ + 1) :: t) '' G ν (μ + 1) 2) ∪ ((fun l => (μ + 1) :: l.tail) '' G ν μ 1) := by
  ext l
  constructor
  · intro hl
    cases l with
    | nil => cases hl.2.1
    | cons x t =>
      have hx : x = μ + 1 := Option.some.inj hl.2.1
      subst x
      cases t with
      | nil =>
        refine Or.inr ⟨[μ], ?_, rfl⟩
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rw [List.mem_singleton] at hm
          omega
        · intro i hi
          simp at hi
      | cons y rest =>
        have h0 := hl.2.2.2 0 (by simp)
        rw [if_neg (by rw [Nat.even_iff]; omega)] at h0
        change y ≤ μ + 1 at h0
        have hdec : ∀ i (h : i + 1 < (y :: rest).length), (y :: rest)[i + 1] ≤ (y :: rest)[i] :=
          fun i hi => step_le hl (i + 1) (Nat.succ_lt_succ hi)
        by_cases hy : y = μ + 1
        · subst y
          refine Or.inl ⟨(μ + 1) :: rest, ?_, rfl⟩
          refine ⟨by simp, rfl, ?_, ?_⟩
          · intro m hm
            exact hl.2.2.1 m (List.mem_cons_of_mem _ hm)
          · intro i hi
            have h := hl.2.2.2 (i + 1) (Nat.succ_lt_succ hi)
            have hev : Even (i + 1 + 1) ↔ Even (i + 2) := Iff.rfl
            simp only [hev] at h
            exact h
        · have hyle : y ≤ μ := by omega
          refine Or.inr ⟨μ :: y :: rest, ?_, rfl⟩
          refine ⟨by simp, rfl, ?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨hνμ, le_rfl⟩
            · exact ⟨(hl.2.2.1 m (List.mem_cons_of_mem _ hm')).1,
                le_trans (mem_le_head rfl hdec m hm') hyle⟩
          · intro i hi
            cases i with
            | zero =>
              rw [if_neg (by rw [Nat.even_iff]; omega)]
              exact hyle
            | succ j =>
              exact hl.2.2.2 (j + 1) hi
  · rintro (⟨t, ht, rfl⟩ | ⟨l', hl', rfl⟩)
    · cases t with
      | nil => cases ht.2.1
      | cons y rest =>
        have hy : y = μ + 1 := Option.some.inj ht.2.1
        subst y
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · exact ht.2.2.1 m hm'
        · intro i hi
          cases i with
          | zero =>
            rw [if_neg (by rw [Nat.even_iff]; omega)]
            exact le_rfl
          | succ j =>
            have h := ht.2.2.2 j (Nat.lt_of_succ_lt_succ hi)
            have hev : Even (j + 1 + 1) ↔ Even (j + 2) := Iff.rfl
            simp only [hev]
            exact h
    · cases l' with
      | nil => cases hl'.2.1
      | cons x t =>
        have hx : x = μ := Option.some.inj hl'.2.1
        subst x
        refine ⟨by simp, rfl, ?_, ?_⟩
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · omega
          · have h := hl'.2.2.1 m (List.mem_cons_of_mem _ hm')
            omega
        · intro i hi
          cases i with
          | zero =>
            cases t with
            | nil => simp at hi
            | cons y rest =>
              have h0 := hl'.2.2.2 0 (by simp)
              rw [if_neg (by rw [Nat.even_iff]; omega)] at h0 ⊢
              change y ≤ μ at h0
              change y ≤ μ + 1
              omega
          | succ j =>
            exact hl'.2.2.2 (j + 1) hi

private lemma G_props (ν d : ℕ) :
    (G ν (ν + d) 1).Finite ∧ (G ν (ν + d) 2).Finite ∧
    (G ν (ν + d) 1).ncard = Nat.fib (2 * d + 3) ∧
    (G ν (ν + d) 2).ncard = Nat.fib (2 * d + 2) ∧
    (∀ l ∈ G ν (ν + d) 1, l.length ≤ 2 * d + 2) ∧
    (∀ l ∈ G ν (ν + d) 2, l.length ≤ 2 * d + 1) := by
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero, Nat.zero_add]
    rw [G_one_base, G_two_base]
    refine ⟨(Set.finite_singleton _).insert _, Set.finite_singleton _, ?_, ?_, ?_, ?_⟩
    · rw [Set.ncard_pair (by simp)]
      rfl
    · rw [Set.ncard_singleton]
      rfl
    · intro l hl
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
      rcases hl with rfl | rfl <;> simp
    · intro l hl
      rw [Set.mem_singleton_iff] at hl
      subst hl
      simp
  | succ d ih =>
    obtain ⟨hfin1, hfin2, hcard1, hcard2, hlen1, hlen2⟩ := ih
    rw [← Nat.add_assoc ν d 1]
    have hG2 := G_two_succ (Nat.le_add_right ν d)
    have hfin2' : (G ν (ν + d + 1) 2).Finite := by
      rw [hG2]
      exact (hfin1.image _).union (hfin2.image _)
    have hcard2' : (G ν (ν + d + 1) 2).ncard = Nat.fib (2 * (d + 1) + 2) := by
      rw [hG2, Set.ncard_union_eq G_two_succ_disjoint (hfin1.image _) (hfin2.image _),
        Set.ncard_image_of_injective _ (cons_inj (ν + d + 1)),
        (tail_cons_injOn (ν := ν) (μ := ν + d) (η := 2)).ncard_image, hcard1, hcard2]
      have hfib : Nat.fib (2 * (d + 1) + 2) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
        simpa [show 2 * (d + 1) + 2 = (2 * d + 2) + 2 by omega] using Nat.fib_add_two (n := 2 * d + 2)
      omega
    have hlen2' : ∀ l ∈ G ν (ν + d + 1) 2, l.length ≤ 2 * (d + 1) + 1 := by
      rw [hG2]
      rintro l (⟨t, ht, rfl⟩ | ⟨l', hl', rfl⟩)
      · have := hlen1 t ht
        simp only [List.length_cons]
        omega
      · have := hlen2 l' hl'
        have hpos := hl'.1
        simp only [List.length_cons, List.length_tail]
        omega
    have hG1 := G_one_succ (Nat.le_add_right ν d)
    have hfin1' : (G ν (ν + d + 1) 1).Finite := by
      rw [hG1]
      exact (hfin2'.image _).union (hfin1.image _)
    have hcard1' : (G ν (ν + d + 1) 1).ncard = Nat.fib (2 * (d + 1) + 3) := by
      rw [hG1, Set.ncard_union_eq G_one_succ_disjoint (hfin2'.image _) (hfin1.image _),
        Set.ncard_image_of_injective _ (cons_inj (ν + d + 1)),
        (tail_cons_injOn (ν := ν) (μ := ν + d) (η := 1)).ncard_image, hcard2', hcard1]
      have hfib : Nat.fib (2 * (d + 1) + 3) = Nat.fib (2 * d + 3) + Nat.fib (2 * (d + 1) + 2) := by
        simpa [show 2 * (d + 1) + 3 = (2 * d + 3) + 2 by omega,
          show 2 * (d + 1) + 2 = (2 * d + 3) + 1 by omega] using Nat.fib_add_two (n := 2 * d + 3)
      omega
    have hlen1' : ∀ l ∈ G ν (ν + d + 1) 1, l.length ≤ 2 * (d + 1) + 2 := by
      rw [hG1]
      rintro l (⟨t, ht, rfl⟩ | ⟨l', hl', rfl⟩)
      · have := hlen2' t ht
        simp only [List.length_cons]
        omega
      · have := hlen1 l' hl'
        have hpos := hl'.1
        simp only [List.length_cons, List.length_tail]
        omega
    exact ⟨hfin1', hfin2', hcard1', hcard2', hlen1', hlen2'⟩

private lemma main_proof : ∀ n ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n →
    (F n ν μ 1).ncard = Nat.fib (2 * (μ - ν) + 3) ∧
      (F n ν μ 2).ncard = Nat.fib (2 * (μ - ν) + 2) := by
  intro n ν μ h1 hνμ hμn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hνμ
  obtain ⟨_, _, hcard1, hcard2, hlen1, hlen2⟩ := G_props ν d
  have hF1 : F n ν (ν + d) 1 = G ν (ν + d) 1 := by
    ext l
    constructor
    · rintro ⟨h1l, _, hhead, hmem, hstep⟩
      exact ⟨h1l, hhead, hmem, hstep⟩
    · intro hl
      exact ⟨hl.1, by have := hlen1 l hl; omega, hl.2.1, hl.2.2.1, hl.2.2.2⟩
  have hF2 : F n ν (ν + d) 2 = G ν (ν + d) 2 := by
    ext l
    constructor
    · rintro ⟨h1l, _, hhead, hmem, hstep⟩
      exact ⟨h1l, hhead, hmem, hstep⟩
    · intro hl
      exact ⟨hl.1, by have := hlen2 l hl; omega, hl.2.1, hl.2.2.1, hl.2.2.2⟩
  rw [hF1, hF2, hcard1, hcard2, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩

end OMA.Sub6B56_Arxiv240319804

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main :=
  OMA.Sub6B56_Arxiv240319804.main_proof
