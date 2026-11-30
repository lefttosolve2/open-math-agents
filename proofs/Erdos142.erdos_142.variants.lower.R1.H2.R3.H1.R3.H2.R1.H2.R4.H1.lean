import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4
import Mathlib

namespace OMA.AgentJc
theorem no_step_of_free {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k) (a d : ℕ)
    (hd : 0 < d) (h : ∀ i < k, a + i * d ∈ A) : False := by
  have hsub : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} ⊆ A := by
    rintro x ⟨n, hn, rfl⟩
    have hnk : n < k := by exact_mod_cast hn
    simpa [smul_eq_mul] using h n hnk
  have hset : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} =
      (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    have h1 : m * d = n * d := by simpa using hmn
    exact Nat.eq_of_mul_eq_mul_right hd h1
  have hcard : ENat.card {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} = k := by
    show Set.encard _ = k
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj]
    simp
  have := hA _ hsub ⟨a, d, hcard, rfl⟩
  have : k ≤ 1 := by exact_mod_cast this
  omega

theorem free_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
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

theorem r_attained (k L : ℕ) (hk : 1 < k) :
    ∃ Y : Finset ℕ, Y ⊆ Finset.Icc 1 L ∧ (Y : Set ℕ).IsAPOfLengthFree k ∧ Y.card = Erdos142.r k L := by
  have hne : {n | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n}.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht _
    have : t = ∅ := by simpa using ht
    subst this
    exfalso
    exact Set.not_isAPOfLength_empty (α := ℕ) (l := (k : ℕ∞)) (by
      have : (0 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
      exact this) ‹_›
  have hbdd : BddAbove {n | ∃ (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 L) (_ : (S : Set ℕ).IsAPOfLengthFree k), S.card = n} := by
    refine ⟨L, ?_⟩
    rintro n ⟨S, hS, _, rfl⟩
    have := Finset.card_le_card hS
    simpa using this
  obtain ⟨S, hS, hf, hc⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hf, hc⟩

theorem card_le_r (k M : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 M)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k M := by
  apply le_csSup
  · refine ⟨M, ?_⟩
    rintro n ⟨T, hT, _, rfl⟩
    have := Finset.card_le_card hT
    simpa using this
  · exact ⟨S, hS, hf, rfl⟩

theorem three (k N M : ℕ) (hk : 2 ≤ k) (hM : 1 ≤ M) (hN : N ≤ 3 * M) :
    Erdos142.r k N ≤ 3 * Erdos142.r k M := by
  obtain ⟨Y, hY, hYf, hYc⟩ := r_attained k N (by omega)
  let T : ℕ → Finset ℕ := fun b => (Finset.Icc 1 M).filter (fun x => x + b * M ∈ Y)
  have hcover : Y ⊆ (Finset.range 3).biUnion (fun b => (T b).image (· + b * M)) := by
    intro y hy
    have hy1 := Finset.mem_Icc.mp (hY hy)
    have hdm := Nat.div_add_mod (y - 1) M
    have hml := Nat.mod_lt (y - 1) (show 0 < M by omega)
    have hdl : (y - 1) / M < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    generalize (y - 1) / M = q at hdm hdl
    generalize (y - 1) % M = r at hdm hml
    rw [Nat.mul_comm] at hdm
    rw [Finset.mem_biUnion]
    refine ⟨q, Finset.mem_range.mpr hdl, ?_⟩
    rw [Finset.mem_image]
    refine ⟨r + 1, ?_, by omega⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e : r + 1 + q * M = y := by omega
    rw [e]; exact hy
  have hcd : Y.card ≤ ∑ b ∈ Finset.range 3, (T b).card :=
    (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun b _ => Finset.card_image_le)))
  have hT : ∀ b, (T b).card ≤ Erdos142.r k M := by
    intro b
    apply card_le_r k M _ (Finset.filter_subset _ _)
    apply free_of_no_step (by omega)
    intro a d hd h
    apply no_step_of_free (by omega) hYf (a + b * M) d hd
    intro i hi
    have := h i hi
    rw [Finset.mem_coe, Finset.mem_filter] at this
    rw [Finset.mem_coe]
    have e : a + b * M + i * d = a + i * d + b * M := by ring
    rw [e]; exact this.2
  have hs : ∑ b ∈ Finset.range 3, (T b).card ≤ ∑ _b ∈ Finset.range 3, Erdos142.r k M :=
    Finset.sum_le_sum (fun b _ => hT b)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hs
  omega

end OMA.AgentJc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R4.H1 :=
  fun k N M hk hM hN => OMA.AgentJc.three k N M hk hM hN
