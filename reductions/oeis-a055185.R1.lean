import OMAStatements.S_oeis_a055185

-- Reduction oeis-a055185.R1 of A055185: n-th distinct number to appear in A055177; also the n-th to appear in A055194.
-- Credit: @tijs
/-!
A055185 asks that `a : ℕ → ℕ` (the n-th distinct number to appear, offset 1) is a bijection
from the positive integers to the positive integers.

This file reduces that to:

* `H1`: the A055183 conjecture, that every positive integer occurs in some `stage n`.
* `H2`: given that the number of distinct values in `stage n` is unbounded, `a` is injective
  on the positive integers.

`main` proves `H2`'s hypothesis from `H1`, proves that `a` maps positives to positives, and
derives surjectivity of `a` onto the positives from `H1` together with the unboundedness.
The remaining open input is `H1` (the same conjecture as A055183); `H2` is a self-contained
statement about first-occurrence lists that does not mention the open number theory.
-/

namespace OMA.R_oeis_a055185_R1

open OMA.S_oeis_a055185

def H1 : Prop := ∀ m : ℕ, 0 < m → ∃ k : ℕ, m ∈ stage k

def H2 : Prop := (∀ L : ℕ, ∃ k : ℕ, L < ((stage k).eraseDups).length) → Set.InjOn a (Set.Ici 1)

noncomputable section

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055185.main := by
  intro h1 h2
  let s : ℕ → List ℕ := fun k => (stage k).eraseDups
  let kfun : ℕ → ℕ := fun n => sInf {k : ℕ | n - 1 < (s k).length}
  have stage_prefix : ∀ {m n : ℕ}, m ≤ n → stage m <+: stage n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n h ih => exact ih.trans (List.prefix_append _ _)

  have s_prefix {m n : ℕ} (h : m ≤ n) : s m <+: s n := by
    obtain ⟨t, ht⟩ := stage_prefix h
    unfold s
    rw [← ht, List.eraseDups_append]
    exact List.prefix_append _ _

  have stage_pos : ∀ (k : ℕ) (x : ℕ), x ∈ stage k → 0 < x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp [stage] at hx
      omega
    | succ k ih =>
      intro x hx
      simp only [stage, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ih x hx
      · simp only [nextSegment, List.mem_flatMap, List.mem_cons, List.mem_singleton] at hx
        obtain ⟨y, hy, hxy⟩ := hx
        have hy' : y ∈ stage k := (List.mem_eraseDups).mp hy
        rcases hxy with hxy | hxy
        · rw [hxy]; exact ih y hy'
        · simp at hxy
          rw [hxy]
          exact Nat.pos_of_ne_zero (by rw [ne_eq, List.count_eq_zero]; exact fun h => h hy')


  have K_mem (h : ∀ L, ∃ k, L < (s k).length) (n : ℕ) : n - 1 < (s (kfun n)).length := by
    obtain ⟨k, hk⟩ := h (n - 1)
    exact Nat.sInf_mem (show {k : ℕ | n - 1 < (s k).length}.Nonempty from ⟨k, hk⟩)

  have K_le (n k : ℕ) (h : n - 1 < (s k).length) : kfun n ≤ k := by
    exact Nat.sInf_le h

  have a_eq (n : ℕ) : a n = (s (kfun n)).getD (n-1) 0 := rfl

  have a_pos (h : ∀ L, ∃ k, L < (s k).length) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
    rw [a_eq n, List.getD_eq_getElem _ _ (K_mem h n)]
    apply stage_pos
    exact (List.mem_eraseDups).mp (List.getElem_mem _)

  have unbounded_of (h1 : ∀ m, 0 < m → ∃ k, m ∈ stage k) :
      ∀ L, ∃ k, L < (s k).length := by
    intro L
    have hm : ∀ m ∈ Finset.range (L+1), ∃ k, m + 1 ∈ s k := by
      intro m _
      obtain ⟨k, hk⟩ := h1 (m+1) (by omega)
      exact ⟨k, (List.mem_eraseDups).mpr hk⟩
    choose f hf using hm
    let g : ℕ → ℕ := fun m => if hm : m ∈ Finset.range (L+1) then f m hm else 0
    let kfun' := (Finset.range (L+1)).sup g
    refine ⟨kfun', ?_⟩
    have hsub : (Finset.range (L+1)).image (fun m => m+1) ⊆ (s kfun').toFinset := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      have hm' : m ∈ Finset.range (L+1) := Finset.mem_range.mpr hm
      have hk : m + 1 ∈ s (f m hm') := hf m hm'
      have hgm : g m = f m hm' := dif_pos hm'
      have hle : f m hm' ≤ kfun' := by
        rw [← hgm]
        exact Finset.le_sup (f := g) hm' 
      exact List.mem_toFinset.mpr ((s_prefix hle).subset hk)
    have himg : ((Finset.range (L+1)).image (fun m => m+1)).card = L+1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro x y h
        exact Nat.succ.inj h
    have hcard : L + 1 ≤ (s kfun').toFinset.card := by
      rw [← himg]
      exact Finset.card_le_card hsub
    have hlen2 : (s kfun').toFinset.card ≤ (s kfun').length := List.toFinset_card_le _
    omega

  have surjOn (h : ∀ L, ∃ k, L < (s k).length)
      (h1 : ∀ m, 0 < m → ∃ k, m ∈ stage k) : Set.SurjOn a (Set.Ici 1) (Set.Ici 1) := by
    intro n hn
    have hn1 : 1 ≤ n := hn
    obtain ⟨k, hk⟩ := h1 n (by omega)
    have hks : n ∈ s k := (List.mem_eraseDups).mpr hk
    obtain ⟨p, hp, hpk⟩ := List.mem_iff_getElem.mp hks
    refine ⟨p + 1, Set.mem_Ici.mpr (Nat.le_add_left 1 p), ?_⟩
    have hKm : p < (s (kfun (p+1))).length := by
      have : (p+1) - 1 = p := by omega
      simpa [this] using K_mem h (p+1)
    have hle : kfun (p+1) ≤ k := by
      apply K_le
      simpa using hp
    have hpre : s (kfun (p+1)) <+: s k := s_prefix hle
    rw [a_eq (p+1), show (p+1) - 1 = p from by omega]
    rw [List.getD_eq_getElem _ _ hKm, hpre.getElem hKm]
    exact hpk
  have h := unbounded_of h1
  exact ⟨fun n hn => Set.mem_Ici.mpr (Nat.succ_le_of_lt (a_pos h hn)), h2 h, surjOn h h1⟩

end

end OMA.R_oeis_a055185_R1
