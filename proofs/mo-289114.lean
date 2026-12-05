import OMAStatements.S_mo_289114
import Mathlib

lemma OMA.dc289114 {n : ℕ} (S : Finset (Finset (Fin n))) :
    ∑ t ∈ S, t.card = ∑ i : Fin n, (S.filter (fun t => i ∈ t)).card := by
  have h1 : ∀ t ∈ S, t.card = ∑ i : Fin n, if i ∈ t then 1 else 0 := by
    intro t _
    simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.card_filter]

theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  intro q T hT G
  have hG : G = T ∪ (Finset.univ.image (fun i : Fin (3*q) => ({i} : Finset _))) := rfl
  constructor
  · rintro ⟨C, hCT, hC⟩
    refine ⟨C, hCT.trans (hG ▸ Finset.subset_union_left), ?_, fun _ => 1, ?_⟩
    · have h := OMA.dc289114 C
      have h3 : ∑ t ∈ C, t.card = 3 * C.card := by
        rw [Finset.sum_congr rfl (fun t ht => hT t (hCT ht))]
        simp [mul_comm]
      have h4 : ∑ i : Fin (3*q), (C.filter (fun t => i ∈ t)).card = 3 * q := by
        rw [Finset.sum_congr rfl (fun i _ => hC i)]
        simp
      omega
    · intro i
      have := hC i
      rw [Finset.card_filter] at this
      show (∑ t ∈ C, if i ∈ t then (1 : ℤ) else 0) = 1
      exact_mod_cast this
  · rintro ⟨S, hSG, hSq, a, ha⟩
    have h1 : ∀ i : Fin (3*q), 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      by_contra hlt
      have h0 : S.filter (fun t => i ∈ t) = ∅ := by
        apply Finset.card_eq_zero.mp; omega
      have := ha i
      rw [Finset.sum_eq_zero] at this
      · exact zero_ne_one this
      · intro t ht
        have hn : t ∉ S.filter (fun t => i ∈ t) := by rw [h0]; simp
        simp only [Finset.mem_filter, not_and] at hn
        simp [hn ht]
    have h2 : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      have := hSG ht
      rw [hG, Finset.mem_union, Finset.mem_image] at this
      rcases this with h | ⟨i, _, rfl⟩
      · exact (hT t h).le
      · simp
    have hdc := OMA.dc289114 S
    have hA : ∑ i : Fin (3*q), 1 ≤ ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card :=
      Finset.sum_le_sum (fun i _ => h1 i)
    have hB : ∑ t ∈ S, t.card ≤ ∑ t ∈ S, 3 := Finset.sum_le_sum h2
    have hA' : ∑ i : Fin (3*q), 1 = 3 * q := by simp
    have hB' : ∑ t ∈ S, 3 = 3 * S.card := by simp [mul_comm]
    have e1 : ∑ i : Fin (3*q), 1 = ∑ i : Fin (3*q), (S.filter (fun t => i ∈ t)).card := by omega
    have e2 : ∑ t ∈ S, t.card = ∑ t ∈ S, 3 := by omega
    have c1 := (Finset.sum_eq_sum_iff_of_le (fun i _ => h1 i)).1 e1
    have c3 := (Finset.sum_eq_sum_iff_of_le h2).1 e2
    refine ⟨S, ?_, fun i => (c1 i (Finset.mem_univ i)).symm⟩
    intro t ht
    have := hSG ht
    rw [hG, Finset.mem_union, Finset.mem_image] at this
    rcases this with h | ⟨i, _, rfl⟩
    · exact h
    · have := c3 _ ht
      simp at this
