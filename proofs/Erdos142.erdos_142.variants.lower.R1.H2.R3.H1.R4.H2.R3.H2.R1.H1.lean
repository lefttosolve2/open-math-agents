import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1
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

theorem main (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k) (hN : 2 ≤ N) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) (hpos : 0 < S.card) :
    ∃ s N' : ℕ, 1 ≤ N' ∧ N' ≤ N ∧
      (∀ j ∈ Finset.Icc 1 N', s + j ∈ Finset.Icc 1 N) ∧
      let S' := (Finset.Icc 1 N').filter (fun j => s + j ∈ S)
      S'.card = S.card ∧ 1 ∈ S' ∧ N' ∈ S' ∧ (S' : Set ℕ).IsAPOfLengthFree k ∧
      k * S'.card ≤ (k - 1) * (N' + k - 1) := by
  have hne : S.Nonempty := Finset.card_pos.mp hpos
  set lo := S.min' hne
  set hi := S.max' hne
  have hlo : lo ∈ S := Finset.min'_mem S hne
  have hhi : hi ∈ S := Finset.max'_mem S hne
  have hlo1 := Finset.mem_Icc.mp (hS hlo)
  have hhi1 := Finset.mem_Icc.mp (hS hhi)
  have hle : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi := fun x hx => ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
  have hlohi : lo ≤ hi := (hle lo hlo).2
  refine ⟨lo - 1, hi - lo + 1, by omega, by omega, ?_, ?_⟩
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro S'
    have hmem : ∀ j, j ∈ S' ↔ 1 ≤ j ∧ j ≤ hi - lo + 1 ∧ lo - 1 + j ∈ S := by
      intro j
      simp [S', Finset.mem_filter, Finset.mem_Icc, and_assoc]
    have hcard : S'.card = S.card := by
      apply Finset.card_bij (fun j _ => lo - 1 + j)
      · intro j hj
        exact ((hmem j).mp hj).2.2
      · intro i hi' j hj h
        have := (hmem i).mp hi'
        have := (hmem j).mp hj
        omega
      · intro x hx
        have := hle x hx
        refine ⟨x - (lo - 1), (hmem _).mpr ⟨by omega, by omega, ?_⟩, by omega⟩
        rw [show lo - 1 + (x - (lo - 1)) = x by omega]
        exact hx
    have h1 : 1 ∈ S' := (hmem 1).mpr ⟨le_rfl, by omega, by rw [show lo - 1 + 1 = lo by omega]; exact hlo⟩
    have h2 : hi - lo + 1 ∈ S' := (hmem _).mpr ⟨by omega, le_rfl, by rw [show lo - 1 + (hi - lo + 1) = hi by omega]; exact hhi⟩
    have hns : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S' := by
      rintro ⟨a, d, hd, h⟩
      apply no_step_of_free (by omega) hf (lo - 1 + a) d hd
      intro i hi'
      have := (hmem _).mp (h i hi')
      rw [Finset.mem_coe, show lo - 1 + a + i * d = lo - 1 + (a + i * d) by ring]
      exact this.2.2
    have hsub' : S' ⊆ Finset.Icc 1 (hi - lo + 1) := by
      intro j hj
      have := (hmem j).mp hj
      exact Finset.mem_Icc.mpr ⟨this.1, this.2.1⟩
    refine ⟨hcard, h1, h2, ?_, blk k _ S' hk hsub' hns⟩
    apply free_of_no_step (by omega)
    intro a d hd h
    exact hns ⟨a, d, hd, fun i hi' => by simpa using h i hi'⟩

end OMA.S39G

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1.H1 := by
  intro k N S hk hN hS hf hpos
  exact OMA.S39G.main k N S hk hN hS hf hpos
