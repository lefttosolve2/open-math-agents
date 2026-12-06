import OMAStatements.S_mo_200550

namespace OMA.S_mo_200550.Proof

open Finset

private lemma reduceOption_ofFn_get {α : Type*} :
    ∀ (L : List α) (b : ℕ), L.length ≤ b →
      (List.ofFn fun k : Fin b =>
          if hk : (k : ℕ) < L.length then some L[k] else none).reduceOption = L
  | [], b, _ => by
      induction b with
      | zero => simp
      | succ b ih =>
          rw [List.ofFn_succ]
          simp [List.reduceOption]
  | a :: L, 0, hlen => by simp at hlen
  | a :: L, b + 1, hlen => by
      have hlen' : L.length ≤ b := by simpa using hlen
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
        Fin.val_succ, Nat.succ_lt_succ_iff]
      change a :: (List.ofFn fun k : Fin b =>
          if hk : (k : ℕ) < L.length then some L[k] else none).reduceOption = a :: L
      rw [reduceOption_ofFn_get L b hlen']

private lemma main_proof :
    ∀ data : Finset Vec,
      (∃ c : Candidate, ∀ x ∈ data, ∃ w : List Bool, recover c w = x) →
      (∀ b c, c ∈ search data b → ∀ x ∈ data, ∃ w : List Bool, recover c w = x) ∧
      ∃ b, (search data b).Nonempty := by
  intro data ⟨c, hc⟩
  constructor
  · intro b c' hc' x hx
    rw [search, mem_filter] at hc'
    have hsub := hc'.2 hx
    rw [mem_image] at hsub
    rcases hsub with ⟨w, _, hw⟩
    exact ⟨(List.ofFn w).reduceOption, hw⟩
  · choose w hw using hc
    let B₁ : ℕ := univ.sup fun p : Fin 7 × Fin 3 => (c p.1 p.2).natAbs
    let B₂ : ℕ := data.attach.sup fun x => (w x.1 x.2).length
    let b : ℕ := max B₁ B₂
    refine ⟨b, c, ?_⟩
    rw [search, mem_filter]
    constructor
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Fintype.mem_piFinset]
      intro j
      rw [mem_image]
      have habs' : (c i j).natAbs ≤ B₁ :=
        Finset.le_sup (f := fun p : Fin 7 × Fin 3 => (c p.1 p.2).natAbs) (mem_univ (i, j))
      have habs : (c i j).natAbs ≤ b := habs'.trans (le_max_left _ _)
      exact ⟨(c i j + b).toNat, mem_range.mpr (by omega), by omega⟩
    · intro x hx
      rw [mem_image]
      have hlen' : (w x hx).length ≤ B₂ :=
        Finset.le_sup (f := fun y : {y // y ∈ data} => (w y.1 y.2).length)
          (mem_attach data ⟨x, hx⟩)
      have hlen : (w x hx).length ≤ b := hlen'.trans (le_max_right _ _)
      refine ⟨fun k => if hk : (k : ℕ) < (w x hx).length then some (w x hx)[k] else none,
        mem_univ _, ?_⟩
      rw [reduceOption_ofFn_get (w x hx) b hlen]
      exact hw x hx

end OMA.S_mo_200550.Proof

theorem OMA.solution : type_of% @OMA.S_mo_200550.main :=
  OMA.S_mo_200550.Proof.main_proof
