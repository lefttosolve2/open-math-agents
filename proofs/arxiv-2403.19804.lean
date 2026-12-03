import OMAStatements.S_arxiv_2403_19804
import Mathlib

namespace OMA.P19804

open OMA.S_arxiv_2403_19804

def P (η : ℕ) (l : List ℕ) : Prop :=
  ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]

lemma P_single (η a : ℕ) : P η [a] := by
  intro i hi; simp at hi

lemma Pcons (η a b : ℕ) (t : List ℕ) :
    P η (a :: b :: t) ↔ (if Even η then b < a else b ≤ a) ∧ P (η + 1) (b :: t) := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp at hi ⊢; omega)
    simp only [List.getElem_cons_succ] at this ⊢
    rwa [show i + 1 + η = i + (η + 1) by omega] at this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simp at hi ⊢; omega)
      simp only [List.getElem_cons_succ]
      rwa [show i + 1 + η = i + (η + 1) by omega]

lemma P3 (l : List ℕ) : P 3 l ↔ P 1 l := by
  have e : ∀ i, Even (i + 3) ↔ Even (i + 1) := by
    intro i
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  unfold P
  simp only [e]

lemma P1cons (a b : ℕ) (t : List ℕ) : P 1 (a :: b :: t) ↔ b ≤ a ∧ P 2 (b :: t) := by
  rw [Pcons, if_neg Nat.not_even_one]

lemma P2cons (a b : ℕ) (t : List ℕ) : P 2 (a :: b :: t) ↔ b < a ∧ P 1 (b :: t) := by
  rw [Pcons, if_pos even_two, P3]

lemma P_le_head (t : List ℕ) : ∀ η a, P η (a :: t) → ∀ m ∈ t, m ≤ a := by
  induction t with
  | nil => intro η a _ m hm; simp at hm
  | cons b t ih =>
    intro η a h m hm
    rw [Pcons] at h
    have hba : b ≤ a := by split_ifs at h with he <;> omega
    rcases List.mem_cons.1 hm with hm | hm
    · omega
    · have := ih (η + 1) b h.2 m hm; omega

lemma lenP (ν : ℕ) (t : List ℕ) : ∀ a, (∀ m ∈ t, ν ≤ m) →
    (P 1 (a :: t) → t.length ≤ 2 * (a - ν) + 1) ∧ (P 2 (a :: t) → t.length ≤ 2 * (a - ν)) := by
  induction t with
  | nil => intro a _; simp
  | cons b t ih =>
    intro a hν
    have hb : ν ≤ b := hν b (by simp)
    have ih' := ih b (fun m hm => hν m (by simp [hm]))
    constructor
    · intro hP; rw [P1cons] at hP; have := ih'.2 hP.2; simp only [List.length_cons]; omega
    · intro hP; rw [P2cons] at hP; have := ih'.1 hP.2; simp only [List.length_cons]; omega

def Q (ν μ η : ℕ) : Set (List ℕ) := {l | l.head? = some μ ∧ (∀ m ∈ l, ν ≤ m) ∧ P η l}

def hr (c : ℕ) (l : List ℕ) : List ℕ := c :: l.tail

lemma hd {l : List ℕ} {μ : ℕ} (h : l.head? = some μ) : ∃ t, l = μ :: t := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; exact ⟨t, by rw [h]⟩

lemma ent {ν c d : ℕ} {t : List ℕ} (h : ∀ m ∈ d :: t, ν ≤ m) (hc : ν ≤ c) :
    ∀ m ∈ c :: t, ν ≤ m := by
  intro m hm
  rcases List.mem_cons.1 hm with hm | hm
  · omega
  · exact h m (by simp [hm])

lemma eq2 (ν μ : ℕ) (h : ν ≤ μ) :
    Q ν (μ + 1) 2 = hr (μ + 1) '' Q ν μ 2 ∪ List.cons (μ + 1) '' Q ν μ 1 := by
  ext l
  simp only [Set.mem_union, Set.mem_image, Q, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, hν, hP⟩
    obtain ⟨t, rfl⟩ := hd hh
    cases t with
    | nil => exact Or.inl ⟨[μ], ⟨rfl, by simp [h], P_single _ _⟩, rfl⟩
    | cons b t =>
      rw [P2cons] at hP
      rcases Nat.lt_succ_iff_lt_or_eq.1 hP.1 with hb | hb
      · refine Or.inl ⟨μ :: b :: t, ⟨rfl, ent hν h, (P2cons _ _ _).2 ⟨hb, hP.2⟩⟩, rfl⟩
      · subst hb
        exact Or.inr ⟨b :: t, ⟨rfl, fun m hm => hν m (by simp [hm]), hP.2⟩, rfl⟩
  · rintro (⟨l', ⟨hh, hν, hP⟩, rfl⟩ | ⟨l', ⟨hh, hν, hP⟩, rfl⟩)
    · obtain ⟨t, rfl⟩ := hd hh
      cases t with
      | nil => exact ⟨rfl, by simp [hr]; omega, P_single _ _⟩
      | cons b t =>
        rw [P2cons] at hP
        exact ⟨rfl, ent hν (by omega), (P2cons _ _ _).2 ⟨by omega, hP.2⟩⟩
    · obtain ⟨t, rfl⟩ := hd hh
      refine ⟨rfl, ?_, (P2cons _ _ _).2 ⟨by omega, hP⟩⟩
      intro m hm
      rcases List.mem_cons.1 hm with hm | hm
      · omega
      · exact hν m hm

lemma eq1 (ν μ : ℕ) (h : ν ≤ μ) :
    Q ν (μ + 1) 1 = hr (μ + 1) '' Q ν μ 1 ∪ List.cons (μ + 1) '' Q ν (μ + 1) 2 := by
  ext l
  simp only [Set.mem_union, Set.mem_image, Q, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hh, hν, hP⟩
    obtain ⟨t, rfl⟩ := hd hh
    cases t with
    | nil => exact Or.inl ⟨[μ], ⟨rfl, by simp [h], P_single _ _⟩, rfl⟩
    | cons b t =>
      rw [P1cons] at hP
      rcases Nat.le_succ_iff.1 hP.1 with hb | hb
      · refine Or.inl ⟨μ :: b :: t, ⟨rfl, ent hν h, (P1cons _ _ _).2 ⟨hb, hP.2⟩⟩, rfl⟩
      · subst hb
        exact Or.inr ⟨(μ + 1) :: t, ⟨rfl, fun m hm => hν m (by simp [hm]), hP.2⟩, rfl⟩
  · rintro (⟨l', ⟨hh, hν, hP⟩, rfl⟩ | ⟨l', ⟨hh, hν, hP⟩, rfl⟩)
    · obtain ⟨t, rfl⟩ := hd hh
      cases t with
      | nil => exact ⟨rfl, by simp [hr]; omega, P_single _ _⟩
      | cons b t =>
        rw [P1cons] at hP
        exact ⟨rfl, ent hν (by omega), (P1cons _ _ _).2 ⟨by omega, hP.2⟩⟩
    · obtain ⟨t, rfl⟩ := hd hh
      refine ⟨rfl, ?_, (P1cons _ _ _).2 ⟨le_refl _, hP⟩⟩
      intro m hm
      rcases List.mem_cons.1 hm with hm | hm
      · omega
      · exact hν m hm

lemma disj2 (ν μ : ℕ) : Disjoint (hr (μ + 1) '' Q ν μ 2) (List.cons (μ + 1) '' Q ν μ 1) := by
  rw [Set.disjoint_left]
  rintro l ⟨l', ⟨hh, _, hP⟩, rfl⟩ ⟨l'', ⟨hh', _, _⟩, he⟩
  obtain ⟨t, rfl⟩ := hd hh
  obtain ⟨s, rfl⟩ := hd hh'
  simp only [hr, List.tail_cons, List.cons.injEq, true_and] at he
  subst he
  rw [P2cons] at hP
  omega

lemma disj1 (ν μ : ℕ) : Disjoint (hr (μ + 1) '' Q ν μ 1) (List.cons (μ + 1) '' Q ν (μ + 1) 2) := by
  rw [Set.disjoint_left]
  rintro l ⟨l', ⟨hh, _, hP⟩, rfl⟩ ⟨l'', ⟨hh', _, _⟩, he⟩
  obtain ⟨t, rfl⟩ := hd hh
  obtain ⟨s, rfl⟩ := hd hh'
  simp only [hr, List.tail_cons, List.cons.injEq, true_and] at he
  subst he
  rw [P1cons] at hP
  omega

lemma hr_inj (ν μ η : ℕ) : Set.InjOn (hr (μ + 1)) (Q ν μ η) := by
  rintro l1 ⟨h1, _, _⟩ l2 ⟨h2, _, _⟩ he
  obtain ⟨t1, rfl⟩ := hd h1
  obtain ⟨t2, rfl⟩ := hd h2
  simp only [hr, List.tail_cons, List.cons.injEq, true_and] at he
  rw [he]

lemma base2 (ν : ℕ) : Q ν ν 2 = {[ν]} := by
  ext l
  simp only [Q, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hh, hν, hP⟩
    obtain ⟨t, rfl⟩ := hd hh
    cases t with
    | nil => rfl
    | cons b t =>
      rw [P2cons] at hP
      have := hν b (by simp); omega
  · rintro rfl; exact ⟨rfl, by simp, P_single _ _⟩

lemma base1 (ν : ℕ) : Q ν ν 1 = {[ν], [ν, ν]} := by
  ext l
  simp only [Q, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hh, hν, hP⟩
    obtain ⟨t, rfl⟩ := hd hh
    cases t with
    | nil => exact Or.inl rfl
    | cons b t =>
      rw [P1cons] at hP
      have hb := hν b (by simp)
      have e : b = ν := by omega
      subst e
      cases t with
      | nil => exact Or.inr rfl
      | cons c t =>
        rw [P2cons] at hP
        have := hν c (by simp); omega
  · rintro (rfl | rfl)
    · exact ⟨rfl, by simp, P_single _ _⟩
    · exact ⟨rfl, by simp, (P1cons _ _ _).2 ⟨le_refl _, P_single _ _⟩⟩

lemma cnt (ν d : ℕ) : (Q ν (ν + d) 2).encard = (Nat.fib (2 * d + 2) : ℕ∞) ∧
    (Q ν (ν + d) 1).encard = (Nat.fib (2 * d + 3) : ℕ∞) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, base2, base1, Set.encard_singleton, Set.encard_pair (by simp)]
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    have f1 : Nat.fib (2 * (d + 1) + 2) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
      rw [show 2 * (d + 1) + 2 = (2 * d + 2) + 2 by ring, Nat.fib_add_two (n := 2 * d + 2)]
    have f2 : Nat.fib (2 * (d + 1) + 3) = Nat.fib (2 * d + 3) + Nat.fib (2 * (d + 1) + 2) := by
      rw [show 2 * (d + 1) + 3 = (2 * d + 3) + 2 by ring, Nat.fib_add_two (n := 2 * d + 3),
        show 2 * d + 3 + 1 = 2 * (d + 1) + 2 by ring]
    have h2 : (Q ν (ν + (d + 1)) 2).encard = (Nat.fib (2 * (d + 1) + 2) : ℕ∞) := by
      rw [← Nat.add_assoc, eq2 ν (ν + d) (by omega), Set.encard_union_eq (disj2 _ _),
        (hr_inj _ _ _).encard_image, List.cons_injective.encard_image, ih.1, ih.2, f1,
        Nat.cast_add]
    refine ⟨h2, ?_⟩
    rw [← Nat.add_assoc] at h2 ⊢
    rw [eq1 ν (ν + d) (by omega), Set.encard_union_eq (disj1 _ _),
      (hr_inj _ _ _).encard_image, List.cons_injective.encard_image, ih.2, h2, f2, Nat.cast_add]

lemma FQ (n ν μ η : ℕ) (hη : η = 1 ∨ η = 2) (h1 : 1 ≤ ν) (h2 : ν ≤ μ) (h3 : μ ≤ n) :
    F n ν μ η = Q ν μ η := by
  ext l
  simp only [F, Q, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, _, hh, hm, hP⟩
    exact ⟨hh, fun m hm' => (hm m hm').1, hP⟩
  · rintro ⟨hh, hν, hP⟩
    obtain ⟨t, rfl⟩ := hd hh
    have hl := lenP ν t μ (fun m hm => hν m (by simp [hm]))
    refine ⟨by simp, ?_, rfl, fun m hm => ⟨hν m hm, ?_⟩, hP⟩
    · rcases hη with rfl | rfl
      · have := hl.1 hP; simp only [List.length_cons]; omega
      · have := hl.2 hP; simp only [List.length_cons]; omega
    · rcases List.mem_cons.1 hm with hm | hm
      · omega
      · exact P_le_head t η μ hP m hm

end OMA.P19804

open OMA.P19804 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ h1 h2 h3
  obtain ⟨d, rfl⟩ : ∃ d, μ = ν + d := ⟨μ - ν, by omega⟩
  rw [FQ n ν (ν + d) 1 (Or.inl rfl) h1 h2 h3, FQ n ν (ν + d) 2 (Or.inr rfl) h1 h2 h3,
    Set.ncard_def, Set.ncard_def, (cnt ν d).1, (cnt ν d).2, Nat.add_sub_cancel_left]
  exact ⟨rfl, rfl⟩
