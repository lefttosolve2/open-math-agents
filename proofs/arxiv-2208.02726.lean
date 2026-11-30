import OMAStatements.S_arxiv_2208_02726
import Mathlib

-- Let a ∈ V differ from every other point of V in at least two coordinates, and take T = the
-- indicator of a. A set S fits iff every other point of V differs from a somewhere in S. All
-- variables fit; pick a minimal fitting S₁ and some x ∈ S₁ (V has a second point). All
-- variables but x also fit (each other point differs from a in two coordinates), so a minimal
-- fitting S₂ inside them misses x and differs from S₁.

namespace OMA.Proof_arxiv_2208_02726

open OMA.S_arxiv_2208_02726

variable {p n : ℕ} [Fact p.Prime]

open Classical in
noncomputable def ind (a : Fin n → ZMod p) : (Fin n → ZMod p) → ZMod p :=
  fun v => if v = a then 1 else 0

theorem fits_iff (V : Finset (Fin n → ZMod p)) (a : Fin n → ZMod p) (ha : a ∈ V)
    (S : Finset (Fin n)) :
    Fits V (ind a) S ↔ ∀ b ∈ V, b ≠ a → ∃ i ∈ S, b i ≠ a i := by
  classical
  constructor
  · rintro ⟨f, hf, hfv⟩ b hb hba
    by_contra hcon
    push Not at hcon
    have e := hf b a hcon
    rw [hfv b hb, hfv a ha] at e
    simp [ind, hba] at e
  · intro h
    refine ⟨fun x => if ∀ i ∈ S, x i = a i then 1 else 0, ?_, ?_⟩
    · intro x y hxy
      have : (∀ i ∈ S, x i = a i) ↔ (∀ i ∈ S, y i = a i) := by
        constructor
        · intro hx i hi; rw [← hxy i hi]; exact hx i hi
        · intro hy i hi; rw [hxy i hi]; exact hy i hi
      simp only [this]
    · intro v hv
      by_cases hva : v = a
      · subst hva; simp [ind]
      · obtain ⟨i, hi, hne⟩ := h v hv hva
        have : ¬ ∀ i ∈ S, v i = a i := fun hall => hne (hall i hi)
        simp [ind, hva, this]

theorem exists_minset (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (S₀ : Finset (Fin n)) (h : Fits V T S₀) : ∃ S ⊆ S₀, IsMinset V T S := by
  classical
  have hne : (S₀.powerset.filter (Fits V T)).Nonempty :=
    ⟨S₀, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, h⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, fun S' hS' hfit => ?_⟩
  have := hmin S' (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (hS'.subset.trans hS.1), hfit⟩)
  have := Finset.card_lt_card hS'
  omega

theorem main_proof : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (V : Finset (Fin n → ZMod p)),
    2 ≤ V.card → ContainsDiagonal V →
      ∃ T : (Fin n → ZMod p) → ZMod p, ∃ S₁ S₂ : Finset (Fin n),
        S₁ ≠ S₂ ∧ IsMinset V T S₁ ∧ IsMinset V T S₂ := by
  classical
  intro p _ n V hV ⟨a, ha, hdiag⟩
  refine ⟨ind a, ?_⟩
  have hfu : Fits V (ind a) Finset.univ := by
    rw [fits_iff V a ha]
    intro b _ hba
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hba
    exact ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨S₁, -, hS₁⟩ := exists_minset V (ind a) _ hfu
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < V.card) a
  obtain ⟨x, hx, -⟩ := (fits_iff V a ha S₁).1 hS₁.1 b hb hba
  have hfe : Fits V (ind a) (Finset.univ.erase x) := by
    rw [fits_iff V a ha]
    intro c hc hca
    have h2 := hdiag c hc hca
    have h1 : 1 ≤ ((Finset.univ.filter (fun i => a i ≠ c i)).erase x).card := by
      have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun i => a i ≠ c i))
        (a := x)
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.1
      (by omega : 0 < ((Finset.univ.filter (fun i => a i ≠ c i)).erase x).card)
    rw [Finset.mem_erase, Finset.mem_filter] at hj
    exact ⟨j, Finset.mem_erase.2 ⟨hj.1, Finset.mem_univ _⟩, fun e => hj.2.2 e.symm⟩
  obtain ⟨S₂, hS₂sub, hS₂⟩ := exists_minset V (ind a) _ hfe
  refine ⟨S₁, S₂, ?_, hS₁, hS₂⟩
  intro e
  rw [e] at hx
  exact (Finset.notMem_erase x _) (hS₂sub hx)

end OMA.Proof_arxiv_2208_02726

open OMA.Proof_arxiv_2208_02726 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := main_proof
