import OMAStatements.S_mo_491333
import Mathlib

-- Problem mo-491333: yes. Add a vertex joined to every vertex of U and one joined to every vertex
-- of L. The result is an n-regular bipartite multigraph on n + 1 + n + 1 vertices, which by Hall's
-- theorem and induction on the degree splits into n perfect matchings. Each of them uses exactly
-- one edge at each new vertex and never the (absent) edge between them, so deleting the two new
-- vertices leaves n matchings of size (n + 1) - 2 = n - 1 that partition the edges of G.

open Finset

namespace OMA.P_mo_491333

theorem hall_step {α : Type} [Fintype α] [DecidableEq α] (d : ℕ) (hd : 0 < d) (M : α → α → ℕ)
    (hr : ∀ i, ∑ j, M i j = d) (hc : ∀ j, ∑ i, M i j = d) :
    ∃ σ : Equiv.Perm α, ∀ i, 0 < M i (σ i) := by
  let f (i : α) : Finset α := {j | M i j ≠ 0}
  have hf (A : Finset α) : #A ≤ #(A.biUnion f) := by
    have h1 (i : α) : ∑ j ∈ f i, M i j = d := by
      rw [← hr i]
      exact sum_subset (filter_subset _ _) (by intro j _ hj; simpa [f] using hj)
    have h₁ : ∑ i ∈ A, ∑ j ∈ f i, M i j = #A * d := by simp [h1]
    have h₂ : ∑ i, ∑ j ∈ A.biUnion f, M i j = #(A.biUnion f) * d := by
      rw [sum_comm]; simp [hc]
    suffices #A * d ≤ #(A.biUnion f) * d from Nat.le_of_mul_le_mul_right this hd
    rw [← h₁, ← h₂]
    calc ∑ i ∈ A, ∑ j ∈ f i, M i j ≤ ∑ i ∈ A, ∑ j ∈ A.biUnion f, M i j :=
          sum_le_sum fun i hi => sum_le_sum_of_subset (subset_biUnion_of_mem f hi)
      _ ≤ ∑ i, ∑ j ∈ A.biUnion f, M i j := sum_le_sum_of_subset (subset_univ _)
  obtain ⟨g, hg, hg'⟩ := (all_card_le_biUnion_card_iff_exists_injective f).1 hf
  rw [Finite.injective_iff_bijective] at hg
  refine ⟨Equiv.ofBijective g hg, fun i => ?_⟩
  have := hg' i
  simp only [f, mem_filter, mem_univ, true_and] at this
  exact Nat.pos_of_ne_zero this

theorem row_one {α : Type} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) (i : α) :
    ∑ j, (if τ i = j then 1 else 0 : ℕ) = 1 := by
  simp

theorem col_one {α : Type} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α) (j : α) :
    ∑ i, (if τ i = j then 1 else 0 : ℕ) = 1 := by
  simp [← Equiv.eq_symm_apply]

theorem decomp {α : Type} [Fintype α] [DecidableEq α] :
    ∀ d : ℕ, ∀ M : α → α → ℕ, (∀ i, ∑ j, M i j = d) → (∀ j, ∑ i, M i j = d) →
      ∃ σ : Fin d → Equiv.Perm α, ∀ i j, M i j = #{k | σ k i = j} := by
  intro d
  induction d with
  | zero =>
    intro M hr _
    refine ⟨Fin.elim0, fun i j => ?_⟩
    have : M i j = 0 := (Finset.sum_eq_zero_iff.mp (hr i)) j (mem_univ _)
    simp [this]
  | succ d ih =>
    intro M hr hc
    obtain ⟨τ, hτ⟩ := hall_step (d + 1) (Nat.succ_pos d) M hr hc
    let M' : α → α → ℕ := fun i j => M i j - if τ i = j then 1 else 0
    have hM' : ∀ i j, M' i j + (if τ i = j then 1 else 0) = M i j := by
      intro i j
      simp only [M']
      split_ifs with h
      · subst h; have := hτ i; omega
      · simp
    have hr' : ∀ i, ∑ j, M' i j = d := by
      intro i
      have h := hr i
      have e : ∑ j, M i j = ∑ j, M' i j + ∑ j, (if τ i = j then 1 else 0) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => (hM' i j).symm
      rw [row_one] at e
      omega
    have hc' : ∀ j, ∑ i, M' i j = d := by
      intro j
      have h := hc j
      have e : ∑ i, M i j = ∑ i, M' i j + ∑ i, (if τ i = j then 1 else 0) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (hM' i j).symm
      rw [col_one] at e
      omega
    obtain ⟨σ, hσ⟩ := ih M' hr' hc'
    refine ⟨Fin.snoc (α := fun _ => Equiv.Perm α) σ τ, fun i j => ?_⟩
    rw [← hM' i j, hσ i j, card_filter, card_filter, Fin.sum_univ_castSucc]
    simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem main_proof :
    ∀ (n : ℕ) (M : Fin n → Fin n → ℕ), (∀ i, ∑ j, M i j = n - 1) → (∀ j, ∑ i, M i j = n - 1) →
      ∃ P : Fin n → Fin n → Fin n → ℕ,
        (∀ k i, ∑ j, P k i j ≤ 1) ∧ (∀ k j, ∑ i, P k i j ≤ 1) ∧
        (∀ k, ∑ i, ∑ j, P k i j = n - 1) ∧ (∀ i j, ∑ k, P k i j = M i j) := by
  intro n M hr hc
  let M' : Option (Fin n) → Option (Fin n) → ℕ := fun x y =>
    match x, y with
    | some i, some j => M i j
    | some _, none => 1
    | none, some _ => 1
    | none, none => 0
  have hr' : ∀ x, ∑ y, M' x y = n := by
    intro x
    rw [Fintype.sum_option]
    cases x with
    | none => simp [M']
    | some i =>
      have : 0 < n := Fin.pos i
      simp only [M']; rw [hr i]; omega
  have hc' : ∀ y, ∑ x, M' x y = n := by
    intro y
    rw [Fintype.sum_option]
    cases y with
    | none => simp [M']
    | some j =>
      have : 0 < n := Fin.pos j
      simp only [M']; rw [hc j]; omega
  obtain ⟨σ, hσ⟩ := decomp n M' hr' hc'
  have hnn : ∀ k, σ k none ≠ none := by
    intro k hk
    have h0 := hσ none none
    have h0' : #(univ.filter fun k => σ k none = none) = 0 := h0.symm.trans rfl
    rw [card_eq_zero, filter_eq_empty_iff] at h0'
    exact h0' (mem_univ k) hk
  refine ⟨fun k i j => if σ k (some i) = some j then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro k i
    dsimp only
    have h := row_one (σ k) (some i)
    rw [Fintype.sum_option] at h
    omega
  · intro k j
    dsimp only
    have h := col_one (σ k) (some j)
    rw [Fintype.sum_option] at h
    omega
  · intro k
    dsimp only
    have hcol := col_one (σ k) none
    rw [Fintype.sum_option] at hcol
    have h1 : (if σ k none = none then 1 else 0 : ℕ) = 0 := by simp [hnn k]
    rw [h1] at hcol
    have hi : ∀ i, (if σ k (some i) = none then 1 else 0 : ℕ) +
        ∑ j, (if σ k (some i) = some j then 1 else 0 : ℕ) = 1 := by
      intro i
      have := row_one (σ k) (some i)
      rwa [Fintype.sum_option] at this
    have e1 : ∑ i, ((if σ k (some i) = none then 1 else 0 : ℕ) +
        ∑ j, (if σ k (some i) = some j then 1 else 0 : ℕ)) = n := by
      simp only [hi, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    rw [sum_add_distrib] at e1
    omega
  · intro i j
    dsimp only
    have := hσ (some i) (some j)
    rw [card_filter] at this
    exact this.symm

end OMA.P_mo_491333

theorem OMA.solution : type_of% @OMA.S_mo_491333.main := OMA.P_mo_491333.main_proof
