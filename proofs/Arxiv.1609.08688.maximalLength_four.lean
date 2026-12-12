import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

open Arxiv.«1609.08688» List

def c (a : Fin 3 → ℕ) : Fin 8 :=
  Fin.ofNat 8 (0xffffb6f8bf90f6d92494b950f539936cb490f48988248000 >>>
    (3 * (16 * (a 0 - 1) + 4 * (a 1 - 1) + (a 2 - 1))))

def d (a : Fin 3 → Fin 4) (i : Fin 3) : ℕ := (a i : ℕ) + 1

lemma sep : ∀ a b, lt₂ (d a) (d b) → c (d a) ≠ c (d b) := by
  unfold lt₂
  decide +kernel

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four := by
  refine IsGreatest.csSup_eq ⟨⟨(range 8).map fun i => ![i / 2 + 1, i % 2 + 1 + 2 * (i / 4), i % 4 + 1],
    by simp [Set.range_subset_iff, Fin.forall_fin_succ]; intro a ha; omega,
    by unfold IsIncreasing₂ lt₂; decide, rfl⟩, ?_⟩
  rintro _ ⟨s, r, h, rfl⟩
  have enc a (ha : a ∈ s) : ∃ x, d x = a :=
    ⟨fun i => ⟨a i - 1, by have := (r a ha ⟨i,rfl⟩).2; omega⟩,
     funext fun i => by have := (r a ha ⟨i,rfl⟩).1; simp [d]; omega⟩
  have d' : (s.map c).Nodup := pairwise_map.2 (h.imp_of_mem fun ha hb hab => by
    obtain ⟨a, rfl⟩ := enc _ ha
    obtain ⟨b, rfl⟩ := enc _ hb
    exact sep _ _ hab)
  simpa using d'.length_le_card
