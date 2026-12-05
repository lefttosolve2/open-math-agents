import OMAReductions.R_oeis_a319476_R1_H2_R1

-- Step oeis-a319476.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a319476.R1.H2.R1
-- Credit: @markgoho
-- H1 := 5 ≤ a 9
-- Already the rooks in the first seven columns determine five distinct distances:
-- a pruned search over partial placements (7242 nodes) is run by the kernel.

namespace OMA.Proof_oeis_a319476_R1_H2_R1_H1

/-- Squared distances among the rooks in the first `m` columns. -/
def S (f : ℕ → ℕ) (m : ℕ) : Finset ℤ :=
  ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 < p.2)).image
    fun p => ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 + ((f p.1 : ℤ) - (f p.2 : ℤ)) ^ 2

theorem S_congr (f g : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, f i = g i) : S f m = S g m := by
  unfold S
  apply Finset.image_congr
  intro p hp
  have hp' := Finset.mem_coe.mp hp
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
  show _ = _
  simp only
  rw [h p.1 hp'.1.1, h p.2 hp'.1.2]

theorem S_mono (f : ℕ → ℕ) {m m' : ℕ} (h : m ≤ m') : S f m ⊆ S f m' := by
  unfold S
  apply Finset.image_subset_image
  intro p hp
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp ⊢
  exact ⟨⟨by omega, by omega⟩, hp.2⟩

def search : ℕ → List ℕ → Bool
  | 0, l => decide (5 ≤ (S (fun i => l.getD i 0) l.length).card)
  | k + 1, l => decide (5 ≤ (S (fun i => l.getD i 0) l.length).card) ||
      (List.range 9).all (fun v => l.contains v || search k (l ++ [v]))

theorem search_sound : ∀ (k : ℕ) (l : List ℕ), search k l = true → ∀ g : ℕ → ℕ,
    (∀ i < l.length, g i = l.getD i 0) →
    (∀ i < l.length + k, ∀ j < l.length + k, g i = g j → i = j) →
    (∀ i < l.length + k, g i < 9) → 5 ≤ (S g (l.length + k)).card := by
  intro k
  induction k with
  | zero =>
    intro l hs g hg _ _
    unfold search at hs
    have h := of_decide_eq_true hs
    rw [Nat.add_zero, S_congr g (fun i => l.getD i 0) l.length hg]
    exact h
  | succ k ih =>
    intro l hs g hg hinj hlt
    unfold search at hs
    rw [Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · have h := of_decide_eq_true hs
      rw [← S_congr g (fun i => l.getD i 0) l.length hg] at h
      exact le_trans h (Finset.card_le_card (S_mono g (by omega)))
    · rw [List.all_eq_true] at hs
      have hv := hs (g l.length) (List.mem_range.mpr (hlt l.length (by omega)))
      rw [Bool.or_eq_true] at hv
      rcases hv with hv | hv
      · exfalso
        have hmem : g l.length ∈ l := by simpa using hv
        obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hmem
        have h1 : g i = g l.length := by
          rw [hg i hi, List.getD_eq_getElem l 0 hi, hie]
        have := hinj i (by omega) l.length (by omega) h1
        omega
      · have hlen : (l ++ [g l.length]).length = l.length + 1 := by simp
        have := ih (l ++ [g l.length]) hv g
          (by
            intro i hi
            rw [hlen] at hi
            rcases Nat.lt_or_ge i l.length with h | h
            · rw [hg i h, List.getD_eq_getElem l 0 h,
                List.getD_eq_getElem (l ++ [g l.length]) 0 (by omega),
                List.getElem_append_left h]
            · have : i = l.length := by omega
              subst this
              rw [List.getD_eq_getElem _ 0 (by omega)]
              simp)
          (by
            intro i hi j hj
            rw [hlen] at hi hj
            exact hinj i (by omega) j (by omega))
          (by
            intro i hi
            rw [hlen] at hi
            exact hlt i (by omega))
        rw [hlen] at this
        have e : l.length + 1 + k = l.length + (k + 1) := by omega
        rw [e] at this
        exact this

theorem search_seven : search 7 [] = true := by decide +kernel

theorem perm_bound (σ : Equiv.Perm (Fin 9)) : 5 ≤ (OMA.S_oeis_a319476.dists 9 σ).card := by
  let g : ℕ → ℕ := fun i => if h : i < 9 then (σ ⟨i, h⟩).val else 0
  have hg : ∀ (i : ℕ) (h : i < 9), g i = (σ ⟨i, h⟩).val := by
    intro i h
    simp only [g, h, dite_true]
  have h := search_sound 7 [] search_seven g (by intro i hi; simp at hi)
    (by
      intro i hi j hj hij
      simp only [List.length_nil, Nat.zero_add] at hi hj
      rw [hg i (by omega), hg j (by omega)] at hij
      have := σ.injective (Fin.ext hij)
      exact Fin.mk.inj this)
    (by
      intro i hi
      simp only [List.length_nil, Nat.zero_add] at hi
      rw [hg i (by omega)]
      exact (σ ⟨i, by omega⟩).isLt)
  refine le_trans h (Finset.card_le_card ?_)
  intro x hx
  unfold S at hx
  rw [Finset.mem_image] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  simp only [List.length_nil, Nat.zero_add] at hp
  unfold OMA.S_oeis_a319476.dists
  rw [Finset.mem_image]
  refine ⟨(⟨p.1, by omega⟩, ⟨p.2, by omega⟩), ?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    intro he
    have := Fin.mk.inj he
    omega
  · simp only
    rw [hg p.1 (by omega), hg p.2 (by omega)]

theorem main : 5 ≤ OMA.S_oeis_a319476.a 9 := by
  unfold OMA.S_oeis_a319476.a
  apply Finset.le_min'
  intro y hy
  rw [Finset.mem_image] at hy
  obtain ⟨σ, _, rfl⟩ := hy
  exact perm_bound σ

end OMA.Proof_oeis_a319476_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a319476_R1_H2_R1.H1 :=
  OMA.Proof_oeis_a319476_R1_H2_R1_H1.main
