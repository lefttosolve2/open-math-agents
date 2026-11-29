import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3

namespace OMA.S142blk

open Erdos142

/-- A progression-free subset of the first `N` positive integers has at most `r k N` elements. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  have hbdd : BddAbove {m : ℕ | ∃ U : Finset ℕ, ∃ _ : U ⊆ Finset.Icc 1 N,
      ∃ _ : (U : Set ℕ).IsAPOfLengthFree k, U.card = m} := by
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    have h := Finset.card_le_card hU
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact le_csSup hbdd ⟨S, hS, hf, rfl⟩

/-- A uniform bound on all progression-free subsets bounds `r k N`. -/
lemma r_le_of_forall {k N M : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ M) :
    r k N ≤ M := by
  have hne : {m : ℕ | ∃ U : Finset ℕ, ∃ _ : U ⊆ Finset.Icc 1 N,
      ∃ _ : (U : Set ℕ).IsAPOfLengthFree k, U.card = m}.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro t ht hAP
    obtain ⟨a, d, hcard, -⟩ := hAP
    have ht0 : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    subst ht0
    rw [← hcard]
    simp
  refine csSup_le hne ?_
  rintro _ ⟨S, hS, hf, rfl⟩
  exact h S hS hf

/-- Translating a set into a progression-free set shows that it is progression-free. -/
lemma apFree_shift {S T : Set ℕ} {k : ℕ} (c : ℕ) (hS : S.IsAPOfLengthFree k)
    (hT : ∀ x ∈ T, x + c ∈ S) : T.IsAPOfLengthFree k := by
  intro t ht hAP
  obtain ⟨a, d, hcard, hterms⟩ := hAP
  apply hS ((fun x => x + c) '' t)
  · rintro _ ⟨x, hx, rfl⟩
    exact hT x (ht hx)
  · refine ⟨a + c, d, ?_, ?_⟩
    · rw [← hcard]
      exact ENat.card_image_of_injective _ _ (fun x y hxy => Nat.add_right_cancel hxy)
    · rw [hterms]
      ext y
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp only [smul_eq_mul]; omega⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by simp only [smul_eq_mul]; omega⟩

/-- Each block of length `b` meets a progression-free set in at most `r k b` points. -/
lemma fibre_card_le {k b N : ℕ} (hb : 0 < b) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (j : ℕ) :
    (S.filter (fun x => (x - 1) / b = j)).card ≤ r k b := by
  have hbounds : ∀ x ∈ S.filter (fun x => (x - 1) / b = j), j * b < x ∧ x ≤ j * b + b := by
    intro x hx
    obtain ⟨hxS, hxj⟩ := Finset.mem_filter.mp hx
    have h1 := (Finset.mem_Icc.mp (hS hxS)).1
    have h2 : (x - 1) / b * b ≤ x - 1 := Nat.div_mul_le_self _ _
    have h3 : x - 1 < (x - 1) / b * b + b := Nat.lt_div_mul_add hb
    rw [hxj] at h2 h3
    omega
  have hcard : ((S.filter (fun x => (x - 1) / b = j)).image (fun x => x - j * b)).card
      = (S.filter (fun x => (x - 1) / b = j)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := hbounds x hx
    have hy' := hbounds y hy
    simp only at hxy
    omega
  rw [← hcard]
  apply card_le_r
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := hbounds x hx
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · apply apFree_shift (j * b) hf
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hx' := hbounds x hx
    have hxS := (Finset.mem_filter.mp hx).1
    rw [show x - j * b + j * b = x by omega]
    exact hxS

/-- Covering by blocks: a progression-free subset of the first `N` positive integers is
no larger than the number of blocks times `r k b`. -/
lemma card_le_blocks {k b N : ℕ} (hb : 0 < b) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ (N / b + 1) * r k b := by
  have hmaps : ∀ x ∈ S, (x - 1) / b ∈ Finset.range (N / b + 1) := by
    intro x hx
    have h2 := (Finset.mem_Icc.mp (hS hx)).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (x - 1) / b) hmaps]
  calc ∑ j ∈ Finset.range (N / b + 1), (S.filter (fun x => (x - 1) / b = j)).card
      ≤ ∑ _j ∈ Finset.range (N / b + 1), r k b :=
        Finset.sum_le_sum (fun j _ => fibre_card_le hb hS hf j)
    _ = (N / b + 1) * r k b := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- The block covering bound in the multiplicative form used downstream. -/
lemma cover {k b N : ℕ} (hb : 0 < b) (hbN : b ≤ N) : r k N * b ≤ 2 * N * r k b := by
  have hr : r k N ≤ (N / b + 1) * r k b :=
    r_le_of_forall (fun S hS hf => card_le_blocks hb hS hf)
  have hdiv : N / b * b ≤ N := Nat.div_mul_le_self N b
  calc r k N * b ≤ (N / b + 1) * r k b * b := Nat.mul_le_mul_right _ hr
    _ = (N / b * b + b) * r k b := by ring
    _ ≤ (N + b) * r k b := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 2 * N * r k b := Nat.mul_le_mul_right _ (by omega)

end OMA.S142blk

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1 := by
  intro k b N _ hb hbN
  exact OMA.S142blk.cover hb hbN
