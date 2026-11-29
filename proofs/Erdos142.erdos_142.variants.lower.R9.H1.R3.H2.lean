import OMAReductions.R_Erdos142_erdos_142_variants_lower_R9_H1_R3

open Erdos142

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r
  have hbdd : BddAbove {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
      (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x} := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  exact le_csSup hbdd ⟨S, hS, hfree, rfl⟩

lemma exists_extremizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let E : Set ℕ := {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT ⟨a, d, hcard, _⟩
    have hTempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    rw [hTempty] at hcard
    simp at hcard
    rw [← hcard]
    norm_num
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

lemma isAPFree_shift_down {k a : ℕ} {S : Finset ℕ}
    (hge : ∀ x ∈ S, a ≤ x) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (fun x => x - a) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT ⟨b, d, hcard, hmem⟩
  let f : ℕ → ℕ := fun y => y + a
  have hf_inj : Function.Injective f := fun x y h => by dsimp only [f] at h; omega
  have hsub : f '' T ⊆ (S : Set ℕ) := by
    rintro z ⟨y, hyT, rfl⟩
    have hyimg := hT hyT
    rw [Finset.mem_coe, Finset.mem_image] at hyimg
    obtain ⟨x, hxS, hxa⟩ := hyimg
    have hax := hge x hxS
    have : x - a + a = x := Nat.sub_add_cancel hax
    rwa [← hxa, show f (x - a) = x - a + a from rfl, this]
  have hT'_ap : (f '' T).IsAPOfLength k := by
    refine ⟨b + a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image f T hf_inj)]
      exact hcard
    · ext z
      simp only [Set.mem_image, hmem, Set.mem_ofPred_eq, f]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp [add_assoc, add_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨b + n • d, ⟨n, hn, rfl⟩, by simp [add_assoc, add_comm]⟩
  exact hfree (f '' T) hsub hT'_ap

lemma r_subadd (k M L : ℕ) : r k (M + L) ≤ r k M + r k L := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k (M + L)
  let S1 := S.filter (fun x => x ≤ M)
  let S2 := S.filter (fun x => ¬ x ≤ M)
  have hpart : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hS1_sub : S1 ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS1_free : (S1 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have h1 : S1.card ≤ r k M := card_le_r hS1_sub hS1_free
  have hS2_ge : ∀ x ∈ S2, M ≤ x := fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega
  have hS2_free : (S2 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have hS2_inj : Set.InjOn (fun x => x - M) (S2 : Set ℕ) := by
    intro x hx y hy hEq
    have hxM := hS2_ge x (Finset.mem_coe.mp hx)
    have hyM := hS2_ge y (Finset.mem_coe.mp hy)
    dsimp only at hEq
    omega
  have hS2_img_sub : S2.image (fun x => x - M) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hgtM⟩ := Finset.mem_filter.mp hx
    have hxle := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : S2.card ≤ r k L := by
    rw [← Finset.card_image_of_injOn hS2_inj]
    exact card_le_r hS2_img_sub (isAPFree_shift_down hS2_ge hS2_free)
  omega

lemma r_double_le (k M : ℕ) : r k (2 * M) ≤ 2 * r k M := by
  have h := r_subadd k M M
  have h2 : M + M = 2 * M := by omega
  rw [h2] at h
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R9_H1_R3.H2 := by
  intro k hk M
  exact r_double_le k M
