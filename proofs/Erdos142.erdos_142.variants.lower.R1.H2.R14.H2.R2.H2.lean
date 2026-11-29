import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2
import Mathlib

namespace OMA.S39G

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

theorem main (k t : ℕ) (hk : 4 ≤ k) : ∃ S : Finset ℕ, (S : Set ℕ).IsAPOfLengthFree k ∧
    (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ) ≤
      (2 * (2 : ℝ) ^ t) * ∑ n ∈ S, ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
  obtain ⟨Y, hY, hYf, hYc⟩ := r_attained k (2 ^ t) (by omega)
  set S : Finset ℕ := Y.image (fun y => y + 2 ^ t) with hS
  have hSc : S.card = Y.card := Finset.card_image_of_injective _ (add_left_injective _)
  have hmemS : ∀ n ∈ S, 2 ^ t + 1 ≤ n ∧ n ≤ 2 * 2 ^ t := by
    intro n hn
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_Icc.mp (hY hy)
    omega
  refine ⟨S, ?_, ?_⟩
  · apply free_of_no_step (by omega)
    intro a d hd h
    have hm : ∀ i < k, a + i * d - 2 ^ t ∈ Y ∧ 2 ^ t ≤ a + i * d := by
      intro i hi
      have := h i hi
      rw [Finset.mem_coe] at this
      obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp this
      have e : a + i * d - 2 ^ t = y := by omega
      exact ⟨e ▸ hy, by omega⟩
    have h0 := (hm 0 (by omega)).2
    apply no_step_of_free (by omega) hYf (a - 2 ^ t) d hd
    intro i hi
    have := (hm i hi).1
    have e : a + i * d - 2 ^ t = a - 2 ^ t + i * d := by
      simp only [zero_mul, add_zero] at h0
      omega
    rw [Finset.mem_coe, ← e]
    exact this
  · have hterm : ∀ n ∈ S, (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
      intro n hn
      obtain ⟨h1, h2⟩ := hmemS n hn
      have hlog : t ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnle : (n : ℝ) ≤ 2 * (2 : ℝ) ^ t := by exact_mod_cast h2
      have ht3 : (t : ℝ) ^ 3 ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 := by
        have : (t : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog
        exact pow_le_pow_left₀ (by positivity) this 3
      calc (t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t) := by
            gcongr
        _ ≤ ((Nat.log 2 n : ℕ) : ℝ) ^ 3 / (n : ℝ) := by
            apply div_le_div_of_nonneg_left (by positivity) hn0 hnle
    have hsum := Finset.card_nsmul_le_sum S _ _ hterm
    rw [nsmul_eq_mul, hSc, hYc] at hsum
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ t := by positivity
    calc (t : ℝ) ^ 3 * (Erdos142.r k (2 ^ t) : ℝ)
        = (2 * (2 : ℝ) ^ t) * ((Erdos142.r k (2 ^ t) : ℝ) * ((t : ℝ) ^ 3 / (2 * (2 : ℝ) ^ t))) := by
          field_simp
      _ ≤ _ := by gcongr

end OMA.S39G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R2.H2 := by
  intro k t hk
  exact OMA.S39G.main k t hk
