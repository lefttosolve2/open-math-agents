import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R3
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

theorem blk (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) : k * S.card ≤ (k - 1) * (N + k - 1) := by
  -- each block {k*b+1, ..., k*b+k} (b < m) is a k-AP of step 1, so it holds at most k-1 points of S
  set m := (N + k - 1) / k with hm
  have hcover : S ⊆ (Finset.range m).biUnion (fun b => (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)) := by
    intro x hx
    have hx1 := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_biUnion]
    refine ⟨(x - 1) / k, ?_, ?_⟩
    · rw [Finset.mem_range, hm]
      have e : (N + k - 1) / k = (N - 1) / k + 1 := by
        rw [show N + k - 1 = N - 1 + k by omega, Nat.add_div_right _ (by omega)]
      have : (x - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
      omega
    · rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, hx⟩
      · have := Nat.div_mul_le_self (x - 1) k
        rw [mul_comm]; omega
      · have h3 := Nat.div_add_mod (x - 1) k
        have h4 := Nat.mod_lt (x - 1) (by omega : 0 < k)
        omega
  have hblock : ∀ b, ((Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)).card ≤ k - 1 := by
    intro b
    by_contra hc
    push Not at hc
    have hsub : (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S) = Finset.Icc (k * b + 1) (k * b + k) := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      simp only [Nat.card_Icc]
      omega
    apply hfree
    refine ⟨k * b + 1, 1, by norm_num, fun i hi => ?_⟩
    have : k * b + 1 + i * 1 ∈ (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S) := by
      rw [hsub, Finset.mem_Icc]; omega
    exact (Finset.mem_filter.mp this).2
  have hc := Finset.card_le_card hcover
  have hb := Finset.card_biUnion_le (s := Finset.range m) (t := fun b => (Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S))
  have hs : ∑ b ∈ Finset.range m, ((Finset.Icc (k * b + 1) (k * b + k)).filter (· ∈ S)).card ≤ m * (k - 1) := by
    calc _ ≤ ∑ b ∈ Finset.range m, (k - 1) := Finset.sum_le_sum (fun b _ => hblock b)
      _ = m * (k - 1) := by simp
  have hmk : k * m ≤ N + k - 1 := by rw [hm]; exact Nat.mul_div_le (N + k - 1) k
  calc k * S.card ≤ k * (m * (k - 1)) := Nat.mul_le_mul_left k (hc.trans (hb.trans hs))
    _ = (k * m) * (k - 1) := by ring
    _ ≤ (N + k - 1) * (k - 1) := Nat.mul_le_mul_right _ hmk
    _ = (k - 1) * (N + k - 1) := by ring

end OMA.S39G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R3.H1 := by
  intro k N S hk hS hf
  exact OMA.S39G.blk k N S hk hS (fun ⟨a, d, hd, h⟩ => OMA.S39G.no_step_of_free (by omega) hf a d hd (fun i hi => by simpa using h i hi))
