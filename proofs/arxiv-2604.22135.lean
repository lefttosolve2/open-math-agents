import OMAStatements.S_arxiv_2604_22135

/-!
Proof of the structural statement of arXiv 2604.22135 (Nadler), following Lemma 2.1 of the
source: if the maximum stands at index `i < n - 1`, every entry before it exceeds the entry
`a` right after it (else a `132` pattern), and is below the maximum, so the `i` entries before
it are distinct values strictly between `a` and `n - 1`; the adjacency bound gives
`n - 1 - a ≤ m`, hence `i ≤ m - 1`.
-/

namespace OMA.Avoid132Adjacency

open OMA.S_arxiv_2604_22135

theorem solution_aux (m n : ℕ) (π : Equiv.Perm (Fin n)) (hav : Avoids132 π)
    (hadj : AdjacencyBound m π) (i : Fin n) (hi : (π i : ℕ) + 1 = n) :
    (i : ℕ) < m ∨ (i : ℕ) + 1 = n := by
  by_contra hcon
  push Not at hcon
  obtain ⟨him, hin⟩ := hcon
  have hin' : (i : ℕ) + 1 < n := by have := i.isLt; omega
  set i' : Fin n := ⟨i + 1, hin'⟩
  set a : ℕ := (π i' : ℕ)
  have hbound := hadj i hin'
  have e : ((π ⟨(i : ℕ), Nat.lt_of_succ_lt hin'⟩ : ℕ) : ℤ) = ((π i : ℕ) : ℤ) := by
    rw [Fin.eta]
  have hb1 := (abs_le.1 hbound).1
  have hb2 : -(m : ℤ) ≤ (a : ℤ) - ((π i : ℕ) : ℤ) := by rw [← e]; exact hb1
  have ha : n - 1 ≤ a + m := by omega
  have hlt : ∀ x : Fin n, x ≠ i → (π x : ℕ) < n - 1 := by
    intro x hx
    have hne : π x ≠ π i := fun h => hx (π.injective h)
    have hne' : (π x : ℕ) ≠ (π i : ℕ) := fun h => hne (Fin.ext h)
    have := (π x).isLt
    omega
  have hi'i : i' ≠ i := by
    intro h; have := congrArg Fin.val h; simp [i'] at this
  have hval : ∀ j : Fin n, (j : ℕ) < i → a < (π j : ℕ) ∧ (π j : ℕ) < n - 1 := by
    intro j hj
    have hji : j ≠ i := by rintro rfl; omega
    refine ⟨?_, hlt j hji⟩
    by_contra hle
    push Not at hle
    have hne : (π j : ℕ) ≠ a := by
      intro h
      have : π j = π i' := Fin.ext h
      have := congrArg Fin.val (π.injective this)
      simp [i'] at this
      omega
    apply hav
    refine ⟨j, i, i', Fin.lt_def.2 hj, Fin.lt_def.2 (by simp [i']), ?_, ?_⟩
    · exact Fin.lt_def.2 (lt_of_le_of_ne hle hne)
    · exact Fin.lt_def.2 (by have := hlt i' hi'i; omega)
  let g : Fin (i : ℕ) → ℕ := fun j => (π ⟨j, lt_trans j.isLt i.isLt⟩ : ℕ)
  have hg : Function.Injective g := by
    intro x y h
    have h1 : π ⟨x, lt_trans x.isLt i.isLt⟩ = π ⟨y, lt_trans y.isLt i.isLt⟩ := Fin.ext h
    have h2 := congrArg Fin.val (π.injective h1)
    exact Fin.ext h2
  have hsub : Finset.univ.image g ⊆ Finset.Ioo a (n - 1) := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    have := hval ⟨j, lt_trans j.isLt i.isLt⟩ j.isLt
    exact Finset.mem_Ioo.2 this
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ioo] at hcard
  have hc2 : (i : ℕ) ≤ n - 1 - (π i' : ℕ) - 1 := hcard
  have ha2 : n - 1 ≤ (π i' : ℕ) + m := ha
  have ha3 := hlt i' hi'i
  omega

end OMA.Avoid132Adjacency

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22135.main :=
  fun m n π hav hadj i hi => OMA.Avoid132Adjacency.solution_aux m n π hav hadj i hi
