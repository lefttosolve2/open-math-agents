import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4
import Mathlib

namespace OMA.S39A2

theorem freek_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (h : ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ A) → False) : A.IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  exfalso
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hle : t.encard ≤ 1 := by
      have := Set.encard_le_encard hsub
      simpa using this
    have hk' : t.encard = (k : ℕ∞) := hcard
    rw [hk'] at hle
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  · apply h a d hd
    intro i hi
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

theorem le_r (k L : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 L) (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ Erdos142.r k L := by
  have hbdd : BddAbove {n | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨L, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  exact le_csSup hbdd ⟨S, hS, hf, rfl⟩

theorem alteration (m N : ℕ) (hm : 2 ≤ m) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) :
    S.card ≤ Erdos142.r m N + ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ∀ i < m, p.1 + i * p.2 ∈ S)).card := by
  set B := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => ∀ i < m, p.1 + i * p.2 ∈ S) with hBdef
  set S' := S \ B.image Prod.fst with hS'
  have hc1 : S.card ≤ S'.card + B.card := by
    have h1 : S.card ≤ S'.card + (B.image Prod.fst).card :=
      Finset.card_le_card_sdiff_add_card
    have h2 : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    omega
  have hsub : S' ⊆ Finset.Icc 1 N := (Finset.sdiff_subset).trans hS
  have hfree : (S' : Set ℕ).IsAPOfLengthFree m := by
    apply freek_of_no_step (by omega)
    intro a d hd h
    have hm' : ∀ i < m, a + i * d ∈ S ∧ a + i * d ∉ B.image Prod.fst := by
      intro i hi
      have := h i hi
      rw [Finset.mem_coe, hS', Finset.mem_sdiff] at this
      exact this
    have ha := Finset.mem_Icc.mp (hS (hm' 0 (by omega)).1)
    have hl := Finset.mem_Icc.mp (hS (hm' (m - 1) (by omega)).1)
    have hdN : d ≤ N := by
      have : (m - 1) * d ≥ d := Nat.le_mul_of_pos_left d (by omega)
      omega
    apply (hm' 0 (by omega)).2
    refine Finset.mem_image.mpr ⟨(a, d), ?_, by simp⟩
    rw [hBdef, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_Icc.mpr ⟨by simpa using ha.1, by simpa using ha.2⟩, Finset.mem_Icc.mpr ⟨hd, hdN⟩⟩, ?_⟩
    intro i hi
    exact (hm' i hi).1
  have := le_r m N S' hsub hfree
  omega

end OMA.S39A2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R3_H2_R4.H1 := by
  intro k M S hk hS hB
  have h := OMA.S39A2.alteration (k - 1) M (by omega) S hS
  have e : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => ∀ i < k - 1, p.1 + i * p.2 ∈ S) =
      (Finset.range (M + 1) ×ˢ Finset.Icc 1 M).filter (fun p => ∀ i : ℕ, i < k - 1 → p.1 + i * p.2 ∈ S) := by
    ext ⟨x, d⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx, hd⟩, h⟩
      exact ⟨⟨by have := Finset.mem_Icc.mp hx; omega, hd⟩, h⟩
    · rintro ⟨⟨_, hd⟩, h⟩
      refine ⟨⟨?_, hd⟩, h⟩
      exact hS (by simpa using h 0 (by omega))
  rw [e] at h
  omega
