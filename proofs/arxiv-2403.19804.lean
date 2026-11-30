import OMAStatements.S_arxiv_2403_19804
import Mathlib

-- The Fibonacci-tree lemma of arXiv:2403.19804. Let G η v be the lists with head v, entries ≥ ν and the
-- alternating step rule starting at parity η. Then G η v = {[v]} ∪ ⋃_w v :: G (η+1) w over w < v
-- (strict) or w ≤ v (weak), so by strong induction on v the counts are F(2(v-ν)+2) and F(2(v-ν)+3),
-- via 1 + Σ_{i<j} F(2i+3) = F(2j+2) and 1 + Σ_{i≤j} F(2i+2) = F(2j+3). The length bound never binds.

namespace OMA.Proof_arxiv_2403_19804

open OMA.S_arxiv_2403_19804

/-- The alternating step rule, recursively: the first step is strict when `η` is even. -/
def Alt : ℕ → List ℕ → Prop
  | _, [] => True
  | _, [_] => True
  | η, x :: y :: t => (if Even η then y < x else y ≤ x) ∧ Alt (η + 1) (y :: t)

lemma idx_iff : ∀ (l : List ℕ) (η : ℕ), (∀ i (h : i + 1 < l.length),
    if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) ↔ Alt η l
  | [], η => by simp [Alt]
  | [x], η => by simp [Alt]
  | x :: y :: t, η => by
    rw [Alt, ← idx_iff (y :: t) (η + 1)]
    constructor
    · intro H
      refine ⟨by simpa using H 0 (by simp), fun i h => ?_⟩
      have := H (i + 1) (by simp at h ⊢; omega)
      simpa [show i + 1 + η = i + (η + 1) by ring] using this
    · rintro ⟨h0, H⟩ i h
      cases i with
      | zero => simpa using h0
      | succ i =>
        have := H i (by simp at h ⊢; omega)
        simpa [show i + 1 + η = i + (η + 1) by ring] using this

lemma alt_le : ∀ (l : List ℕ) (η x : ℕ), Alt η (x :: l) → ∀ m ∈ x :: l, m ≤ x
  | [], η, x => by simp
  | y :: t, η, x => by
    intro h m hm
    rw [Alt] at h
    have hyx : y ≤ x := by split_ifs at h <;> omega
    rcases List.mem_cons.1 hm with rfl | hm
    · exact le_rfl
    · exact (alt_le t (η + 1) y h.2 m hm).trans hyx

lemma len_le (ν : ℕ) : ∀ (l : List ℕ) (η x : ℕ), Alt η (x :: l) → (∀ m ∈ x :: l, ν ≤ m) →
    (x :: l).length + (if Even η then 1 else 0) ≤ 2 * (x - ν) + 2
  | [], η, x => by intro _ _; simp; split_ifs <;> omega
  | y :: t, η, x => by
    intro h hm
    rw [Alt] at h
    have ih := len_le ν t (η + 1) y h.2 (fun m hm' => hm m (List.mem_cons_of_mem _ hm'))
    have hy : ν ≤ y := hm y (by simp)
    simp only [List.length_cons] at ih ⊢
    rcases Nat.even_or_odd η with he | ho
    · have : ¬ Even (η + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
      simp only [if_pos he, if_neg this] at h ih ⊢
      omega
    · have hne : ¬ Even η := Nat.not_even_iff_odd.2 ho
      have : Even (η + 1) := by rw [Nat.even_add_one]; exact hne
      simp only [if_neg hne, if_pos this] at h ih ⊢
      omega

/-- Lists with head `v`, entries `≥ ν`, and the step rule from parity `η`. -/
def G (ν η v : ℕ) : Set (List ℕ) := {l | l.head? = some v ∧ (∀ m ∈ l, ν ≤ m) ∧ Alt η l}

lemma F_eq (n ν μ η : ℕ) (hν : 1 ≤ ν) (hμ : μ ≤ n) :
    F n ν μ η = G ν η μ := by
  ext l
  constructor
  · rintro ⟨-, -, hh, hm, hi⟩
    exact ⟨hh, fun m h => (hm m h).1, (idx_iff l η).1 hi⟩
  · rintro ⟨hh, hm, ha⟩
    obtain ⟨t, rfl⟩ : ∃ t, l = μ :: t := by
      cases l with
      | nil => simp at hh
      | cons x t => simp at hh; exact ⟨t, by rw [hh]⟩
    have hlen := len_le ν t η μ ha hm
    refine ⟨by simp, ?_, hh, fun m h => ⟨hm m h, alt_le t η μ ha m h⟩, (idx_iff _ η).2 ha⟩
    have := hm μ (by simp)
    have hle : μ - ν + 1 ≤ n := by omega
    split_ifs at hlen <;> omega

lemma G_eq (ν η v : ℕ) (hv : ν ≤ v) :
    G ν η v = insert [v] (⋃ w ∈ (if Even η then Finset.Ico ν v else Finset.Icc ν v),
      List.cons v '' G ν (η + 1) w) := by
  ext l
  simp only [G, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨hh, hm, ha⟩
    obtain ⟨t, rfl⟩ : ∃ t, l = v :: t := by
      cases l with
      | nil => simp at hh
      | cons x t => simp at hh; exact ⟨t, by rw [hh]⟩
    cases t with
    | nil => exact Or.inl rfl
    | cons y t =>
      right
      rw [Alt] at ha
      have hy : ν ≤ y := hm y (by simp)
      refine ⟨y, ?_, y :: t, ⟨rfl, fun m h => hm m (List.mem_cons_of_mem _ h), ha.2⟩, rfl⟩
      split_ifs at ha ⊢ <;> simp <;> omega
  · rintro (rfl | ⟨w, hw, t, ⟨hh, hm, ha⟩, rfl⟩)
    · exact ⟨rfl, by simpa using hv, by simp [Alt]⟩
    · obtain ⟨t, rfl⟩ : ∃ t', t = w :: t' := by
        cases t with
        | nil => simp at hh
        | cons x t => simp at hh; exact ⟨t, by rw [hh]⟩
      refine ⟨rfl, ?_, ?_⟩
      · intro m h
        rcases List.mem_cons.1 h with rfl | h
        · exact hv
        · exact hm m h
      · rw [Alt]
        refine ⟨?_, ha⟩
        split_ifs at hw ⊢ <;> simp at hw <;> omega

lemma encard_biUnion {α ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set α)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i) (A j)) :
    (⋃ i ∈ s, A i).encard = ∑ i ∈ s, (A i).encard := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.encard_union_eq,
      ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij)]
    rw [Set.disjoint_iUnion₂_right]
    intro j hj
    exact hd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
      (fun h => ha (h ▸ hj))

lemma fib_sum3 : ∀ j, 1 + ∑ i ∈ Finset.range j, Nat.fib (2 * i + 3) = Nat.fib (2 * j + 2)
  | 0 => by simp
  | j + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, fib_sum3 j,
      show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by ring, Nat.fib_add_two (n := 2 * j + 2)]

lemma fib_sum2 : ∀ j, 1 + ∑ i ∈ Finset.range (j + 1), Nat.fib (2 * i + 2) = Nat.fib (2 * j + 3)
  | 0 => by norm_num [Nat.fib_add_two]
  | j + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, fib_sum2 j,
      show 2 * (j + 1) + 3 = (2 * j + 3) + 2 by ring, Nat.fib_add_two (n := 2 * j + 3)]
    ring_nf

lemma count (ν : ℕ) : ∀ v, ν ≤ v → ∀ η, (G ν η v).encard =
    ((if Even η then Nat.fib (2 * (v - ν) + 2) else Nat.fib (2 * (v - ν) + 3) : ℕ) : ℕ∞) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro hv
  -- the general step, given the counts of the children
  have step : ∀ η (s : Finset ℕ), (∀ w ∈ s, ν ≤ w) →
      G ν η v = insert [v] (⋃ w ∈ s, List.cons v '' G ν (η + 1) w) →
      (G ν η v).encard = ∑ w ∈ s, (G ν (η + 1) w).encard + 1 := by
    intro η s hs he
    rw [he, Set.encard_insert_of_notMem, encard_biUnion]
    · congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      exact List.cons_injective.encard_image _
    · intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ ⟨b, ⟨hb, -⟩, hab⟩
      have := List.cons_injective hab
      subst this
      rw [ha] at hb
      exact hij (Option.some_injective _ hb)
    · simp only [Set.mem_iUnion, Set.mem_image, not_exists, not_and]
      intro w _ t ht h
      have := (List.cons_injective h)
      subst this
      simp [G] at ht
  have hE : ∀ η, Even η → (G ν η v).encard = (Nat.fib (2 * (v - ν) + 2) : ℕ∞) := by
    intro η he
    have h1 := G_eq ν η v hv
    rw [if_pos he] at h1
    rw [step η _ (fun w hw => (Finset.mem_Ico.1 hw).1) h1]
    have : ∀ w ∈ Finset.Ico ν v, (G ν (η + 1) w).encard = (Nat.fib (2 * (w - ν) + 3) : ℕ∞) := by
      intro w hw
      have hw' := Finset.mem_Ico.1 hw
      have hne : ¬ Even (η + 1) := by rw [Nat.even_add_one]; exact not_not.2 he
      rw [ih w hw'.2 hw'.1, if_neg hne]
    rw [Finset.sum_congr rfl this, ← Nat.cast_sum, Finset.sum_Ico_eq_sum_range]
    rw [← fib_sum3 (v - ν)]
    push_cast
    simp only [Nat.add_sub_cancel_left]
    ring
  intro η
  split_ifs with he
  · exact hE η he
  · have h1 := G_eq ν η v hv
    rw [if_neg he] at h1
    rw [step η _ (fun w hw => (Finset.mem_Icc.1 hw).1) h1]
    have heo : Even (η + 1) := by rw [Nat.even_add_one]; exact he
    have : ∀ w ∈ Finset.Icc ν v, (G ν (η + 1) w).encard = (Nat.fib (2 * (w - ν) + 2) : ℕ∞) := by
      intro w hw
      have hw' := Finset.mem_Icc.1 hw
      rcases Nat.lt_or_ge w v with hlt | hge
      · rw [ih w hlt hw'.1, if_pos heo]
      · rw [show w = v by omega]; exact hE _ heo
    rw [Finset.sum_congr rfl this, ← Nat.cast_sum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range, show v + 1 - ν = (v - ν) + 1 by omega]
    rw [← fib_sum2 (v - ν)]
    push_cast
    simp only [Nat.add_sub_cancel_left]
    ring

theorem main_proof : ∀ n ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n →
    (F n ν μ 1).ncard = Nat.fib (2 * (μ - ν) + 3) ∧
      (F n ν μ 2).ncard = Nat.fib (2 * (μ - ν) + 2) := by
  intro n ν μ hν hνμ hμ
  rw [F_eq n ν μ 1 hν hμ, F_eq n ν μ 2 hν hμ, Set.ncard_def,
    Set.ncard_def, count ν μ hνμ, count ν μ hνμ]
  simp

end OMA.Proof_arxiv_2403_19804

open OMA.Proof_arxiv_2403_19804 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := main_proof
