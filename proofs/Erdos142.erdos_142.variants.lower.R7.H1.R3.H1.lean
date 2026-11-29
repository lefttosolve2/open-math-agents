import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R3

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


lemma r_mono {k M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k M
  rw [← hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

lemma r_zero (k : ℕ) : r k 0 = 0 := by
  obtain ⟨S, hS, _, hcard⟩ := exists_extremizer k 0
  have hle : S.card ≤ (Finset.Icc 1 0).card := Finset.card_le_card hS
  have hcard0 : (Finset.Icc 1 0).card = 0 := by simp
  omega

lemma r_mul (k q M : ℕ) : r k (q * M) ≤ q * r k M := by
  induction q with
  | zero =>
    rw [Nat.zero_mul, r_zero, Nat.zero_mul]
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (r_subadd k (q * M) M).trans (Nat.add_le_add ih le_rfl)

lemma r_le_blocks {k M N : ℕ} (hM : 0 < M) : r k N ≤ (N / M + 1) * r k M := by
  have hdiv : N = N / M * M + N % M := by
    rw [Nat.mul_comm (N / M) M]
    exact (Nat.div_add_mod N M).symm
  have hmod : N % M ≤ M := Nat.le_of_lt (Nat.mod_lt N hM)
  calc
    r k N = r k (N / M * M + N % M) := congrArg (r k) hdiv
    _ ≤ r k (N / M * M) + r k (N % M) := r_subadd k (N / M * M) (N % M)
    _ ≤ N / M * r k M + r k (N % M) := Nat.add_le_add (r_mul k (N / M) M) le_rfl
    _ ≤ N / M * r k M + r k M := Nat.add_le_add_left (r_mono hmod) _
    _ = (N / M + 1) * r k M := (Nat.succ_mul (N / M) (r k M)).symm

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R3.H1 := by
  intro k b N hk hb hle
  have hblocks : r k N ≤ (N / b + 1) * r k b := r_le_blocks hb
  have hmul :
      (N / b + 1) * r k b * b = (N / b * b + b) * r k b := by
    rw [Nat.mul_assoc, Nat.mul_comm (r k b), ← Nat.mul_assoc, Nat.succ_mul]
  have htwo : (N + N) * r k b = 2 * N * r k b := by
    rw [← two_mul N, Nat.mul_assoc]
  calc
    r k N * b ≤ (N / b + 1) * r k b * b := Nat.mul_le_mul_right b hblocks
    _ = (N / b * b + b) * r k b := hmul
    _ ≤ (N + b) * r k b :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self N b) _)
    _ ≤ (N + N) * r k b := Nat.mul_le_mul_right _ (Nat.add_le_add_left hle _)
    _ = 2 * N * r k b := htwo
