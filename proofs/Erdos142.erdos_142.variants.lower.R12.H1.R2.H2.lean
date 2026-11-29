import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2
open Erdos142 Real Filter

-- maxCard lemmas from fast-3 / fast-4 (PieLord757/claude-code), notes/reuse-library/fast4-e142-r-le-blocks-mul.lean

namespace OMAStepErdos142TernaryH1

theorem card_le_maxCard {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
  unfold Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem maxCard_monotone (k : ℕ) : Monotone (Set.IsAPOfLengthFree.maxCard k) := by
  intro M N hMN
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact card_le_maxCard (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem isAPOfLength_translate {t : Set ℕ} {k : ℕ} (ht : t.IsAPOfLength k) (M : ℕ) :
    ((fun x : ℕ ↦ M + x) '' t).IsAPOfLength k := by
  obtain ⟨a, d, hc, ht⟩ := ht
  refine ⟨M + a, d, ?_, ?_⟩
  · have hi : Function.Injective (fun x : ℕ ↦ M + x) := fun _ _ h ↦ Nat.add_left_cancel h
    simpa only [ENat.card_coe_set_eq, hi.encard_image] using hc
  · rw [ht]
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨i, hi, by simp [Nat.add_assoc]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨a + i • d, ⟨i, hi, rfl⟩, by simp [Nat.add_assoc]⟩

theorem maxCard_add_le (k M N : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (M + N) ≤
      Set.IsAPOfLengthFree.maxCard k M + Set.IsAPOfLengthFree.maxCard k N := by
  classical
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  let L := S.filter fun x ↦ x ≤ M
  let R := S.filter fun x ↦ ¬ x ≤ M
  let T := R.image fun x ↦ x - M
  have hL : L.card ≤ Set.IsAPOfLengthFree.maxCard k M := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · intro t ht h
      apply hfree t _ h
      exact ht.trans (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
  have hT : T.card ≤ Set.IsAPOfLengthFree.maxCard k N := by
    apply card_le_maxCard
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      have hyMN := (Finset.mem_Icc.mp (hS hyS)).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro t ht h
      apply hfree ((fun x : ℕ ↦ M + x) '' t) _ (isAPOfLength_translate h M)
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (ht hx)
      obtain ⟨hyS, hyM⟩ := Finset.mem_filter.mp hy
      change M + (y - M) ∈ S
      rwa [Nat.add_sub_of_le (by omega : M ≤ y)]
  have hRT : T.card = R.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxM := (Finset.mem_filter.mp hx).2
    have hyM := (Finset.mem_filter.mp hy).2
    change x - M = y - M at h
    omega
  have hLR : L.card + R.card = S.card := Finset.card_filter_add_card_filter_not _
  omega

theorem maxCard_zero (k : ℕ) : Set.IsAPOfLengthFree.maxCard k 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro _ ⟨S, hS, _, rfl⟩
  have : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
  simp [this]

theorem maxCard_mul_le (k N q : ℕ) :
    Set.IsAPOfLengthFree.maxCard k (q * N) ≤ q * Set.IsAPOfLengthFree.maxCard k N := by
  induction q with
  | zero => simp [maxCard_zero]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (maxCard_add_le k (q * N) N).trans (Nat.add_le_add_right ih _)

end OMAStepErdos142TernaryH1

namespace OMAStepFast4E142
open Erdos142
theorem r_le_blocks : ∀ k M N : ℕ, 3 ≤ k → 0 < M → M ≤ N → r k N ≤ (N / M + 1) * r k M := by
  intro k M N _ hM _
  show Set.IsAPOfLengthFree.maxCard k N ≤ (N / M + 1) * Set.IsAPOfLengthFree.maxCard k M
  have hle : N ≤ (N / M + 1) * M := by
    have := Nat.lt_div_mul_add (a := N) hM
    nlinarith
  exact (OMAStepErdos142TernaryH1.maxCard_monotone k hle).trans
    (OMAStepErdos142TernaryH1.maxCard_mul_le k M (N / M + 1))
end OMAStepFast4E142

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2.H2 := by
  intro k M N hk hM hMN
  -- a maximiser of r k M exists
  have hne : ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 M) (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ).Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, by
      intro t ht h
      have : t = ∅ := by simpa using ht
      subst this
      obtain ⟨a, d, hc, _⟩ := h
      simp at hc
      have : (k : ℕ∞) = 0 := hc.symm
      norm_cast at this
      omega, rfl⟩
  have hbdd : BddAbove ({Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 M) (_ : (S : Set ℕ).IsAPOfLengthFree k)} : Set ℕ) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 M)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  refine ⟨S, hS, hfree, ?_⟩
  have h1 := OMAStepFast4E142.r_le_blocks k M N hk hM hMN
  have h2 : r k M = S.card := by
    show Set.IsAPOfLengthFree.maxCard k M = S.card
    unfold Set.IsAPOfLengthFree.maxCard
    exact hcard.symm
  rw [h2] at h1
  exact h1
