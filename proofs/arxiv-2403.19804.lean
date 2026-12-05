import OMAStatements.S_arxiv_2403_19804
import Mathlib

namespace OMAaux

def T : ℕ → ℕ → ℕ → ℕ → Finset (List ℕ)
  | 0, _, _, _ => ∅
  | k + 1, η, ν, μ => insert [μ] ((Finset.Ico ν (if Even η then μ else μ + 1)).biUnion
      fun m => (T k (η + 1) ν m).image (List.cons μ))

theorem T_head {k η ν μ : ℕ} {l : List ℕ} (h : l ∈ T k η ν μ) : l.head? = some μ := by
  cases k with
  | zero => simp [T] at h
  | succ k =>
    simp only [T, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at h
    rcases h with rfl | ⟨m, -, t, -, rfl⟩ <;> rfl

theorem T_mem : ∀ (k η ν M μ : ℕ) (l : List ℕ), ν ≤ μ → μ ≤ M →
    (l ∈ T k η ν μ ↔ 1 ≤ l.length ∧ l.length ≤ k ∧ l.head? = some μ ∧
      (∀ m ∈ l, ν ≤ m ∧ m ≤ M) ∧
      ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) := by
  intro k
  induction k with
  | zero =>
    intro η ν M μ l _ _
    constructor
    · intro h
      simp [T] at h
    · rintro ⟨a, b, -⟩
      omega
  | succ k ih =>
    intro η ν M μ l h1 h2
    simp only [T, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico]
    match l with
    | [] => simp
    | [a] =>
      constructor
      · rintro (h | ⟨m, -, t, ht, h⟩)
        · obtain rfl : a = μ := by simpa using h
          refine ⟨by simp, by simp, rfl, ?_, ?_⟩
          · intro x hx
            obtain rfl : x = a := by simpa using hx
            exact ⟨h1, h2⟩
          · intro i hi
            simp at hi
        · obtain ⟨-, rfl⟩ : μ = a ∧ t = [] := by simpa using h
          have := T_head ht
          simp at this
      · rintro ⟨-, -, h, -⟩
        left
        simpa using h
    | a :: b :: t =>
      constructor
      · rintro (h | ⟨m, hm, t', ht', h⟩)
        · simp at h
        · obtain ⟨rfl, rfl⟩ : μ = a ∧ t' = b :: t := by simpa using h
          have hmM : m ≤ M := by split_ifs at hm <;> omega
          obtain ⟨-, hlen, hhead, hent, hch⟩ := (ih (η + 1) ν M m (b :: t) hm.1 hmM).mp ht'
          obtain rfl : b = m := by simpa using hhead
          refine ⟨by simp, by simp only [List.length_cons] at hlen ⊢; omega, rfl, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact ⟨h1, h2⟩
            · exact hent x hx
          · intro i hi
            cases i with
            | zero =>
              simp only [zero_add, List.getElem_cons_zero, List.getElem_cons_succ]
              split_ifs at hm ⊢ <;> omega
            | succ j =>
              have := hch j (by simpa using hi)
              have e : j + 1 + η = j + (η + 1) := by omega
              simpa only [List.getElem_cons_succ, e] using this
      · rintro ⟨-, hlen, hhead, hent, hch⟩
        obtain rfl : a = μ := by simpa using hhead
        right
        have hb := hent b (by simp)
        refine ⟨b, ⟨hb.1, ?_⟩, b :: t, ?_, rfl⟩
        · have := hch 0 (by simp)
          simp only [zero_add, List.getElem_cons_zero, List.getElem_cons_succ] at this
          split_ifs at this ⊢ <;> omega
        · rw [ih (η + 1) ν M b (b :: t) hb.1 hb.2]
          refine ⟨by simp, by simp only [List.length_cons] at hlen ⊢; omega, rfl,
            fun x hx => hent x (List.mem_cons_of_mem _ hx), ?_⟩
          intro i hi
          have := hch (i + 1) (by simpa using hi)
          have e : i + 1 + η = i + (η + 1) := by omega
          simpa only [List.getElem_cons_succ, e] using this

theorem sumA (ν : ℕ) : ∀ D, ∑ m ∈ Finset.Ico ν (ν + D), Nat.fib (2 * (m - ν) + 3) + 1
    = Nat.fib (2 * D + 2) := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : Nat.fib (2 * D + 2 + 2) = Nat.fib (2 * D + 2) + Nat.fib (2 * D + 2 + 1) :=
      Nat.fib_add_two
    have h3 := Finset.sum_Ico_succ_top (Nat.le_add_right ν D) (fun m => Nat.fib (2 * (m - ν) + 3))
    rw [Nat.add_sub_cancel_left] at h3
    have e1 : 2 * (D + 1) + 2 = 2 * D + 2 + 2 := by ring
    have e2 : 2 * D + 2 + 1 = 2 * D + 3 := by ring
    rw [e1, h2, e2, ← add_assoc, h3]
    omega

theorem sumB (ν : ℕ) : ∀ D, ∑ m ∈ Finset.Ico ν (ν + D), Nat.fib (2 * (m - ν) + 2) + 1
    = Nat.fib (2 * D + 1) := by
  intro D
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : Nat.fib (2 * D + 1 + 2) = Nat.fib (2 * D + 1) + Nat.fib (2 * D + 1 + 1) :=
      Nat.fib_add_two
    have h3 := Finset.sum_Ico_succ_top (Nat.le_add_right ν D) (fun m => Nat.fib (2 * (m - ν) + 2))
    rw [Nat.add_sub_cancel_left] at h3
    have e1 : 2 * (D + 1) + 1 = 2 * D + 1 + 2 := by ring
    have e2 : 2 * D + 1 + 1 = 2 * D + 2 := by ring
    rw [e1, h2, e2, ← add_assoc, h3]
    omega

theorem T_card : ∀ (k η ν μ : ℕ), ν ≤ μ → 2 * (μ - ν) + (if Even η then 1 else 2) ≤ k →
    (T k η ν μ).card = Nat.fib (2 * (μ - ν) + (if Even η then 2 else 3)) := by
  intro k
  induction k with
  | zero =>
    intro η ν μ _ h2
    split_ifs at h2 <;> omega
  | succ k ih =>
    intro η ν μ h1 h2
    obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [Nat.add_sub_cancel_left] at h2 ⊢
    have hnot : [ν + D] ∉ (Finset.Ico ν (if Even η then ν + D else ν + D + 1)).biUnion
        fun m => (T k (η + 1) ν m).image (List.cons (ν + D)) := by
      simp only [Finset.mem_biUnion, Finset.mem_image, not_exists, not_and]
      intro m _ t ht h
      obtain rfl : t = [] := by simpa using h
      have := T_head ht
      simp at this
    have hdisj : ((Finset.Ico ν (if Even η then ν + D else ν + D + 1) : Finset ℕ) :
        Set ℕ).PairwiseDisjoint
        fun m => (T k (η + 1) ν m).image (List.cons (ν + D)) := by
      intro m _ m' _ hne
      refine Finset.disjoint_left.mpr ?_
      intro l hl hl'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨t', ht', h⟩ := Finset.mem_image.mp hl'
      obtain rfl : t' = t := by simpa using h
      have a1 := T_head ht
      have a2 := T_head ht'
      rw [a1] at a2
      exact hne (Option.some.inj a2)
    rw [T, Finset.card_insert_of_notMem hnot, Finset.card_biUnion hdisj]
    by_cases he : Even η
    · have he' : ¬ Even (η + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr he
      simp only [he, if_true] at h2 ⊢
      rw [← sumA ν D]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.card_image_of_injective _ List.cons_injective,
        ih (η + 1) ν m hm.1 (by simp only [he', if_false]; omega)]
      simp only [he', if_false]
    · have he' : Even (η + 1) := by
        rw [Nat.even_add_one]
        exact he
      simp only [he, if_false] at h2 ⊢
      have hB := sumB ν (D + 1)
      rw [show 2 * (D + 1) + 1 = 2 * D + 3 by ring, ← add_assoc] at hB
      rw [← hB]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [Finset.card_image_of_injective _ List.cons_injective,
        ih (η + 1) ν m hm.1 (by simp only [he', if_true]; omega)]
      simp only [he', if_true]

end OMAaux

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ h1 h2 h3
  have key : ∀ η, OMA.S_arxiv_2403_19804.F n ν μ η = ↑(OMAaux.T (2 * n) η ν μ) := by
    intro η
    ext l
    rw [Finset.mem_coe, OMAaux.T_mem (2 * n) η ν μ μ l h2 le_rfl]
    rfl
  have o1 : ¬ Even 1 := by decide
  have o2 : Even 2 := by decide
  rw [key 1, key 2, Set.ncard_coe_finset, Set.ncard_coe_finset,
    OMAaux.T_card (2 * n) 1 ν μ h2 (by simp only [o1, if_false]; omega),
    OMAaux.T_card (2 * n) 2 ν μ h2 (by simp only [o2, if_true]; omega)]
  constructor <;> simp
