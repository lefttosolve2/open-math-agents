import OMAReductions.R_oeis_a370740_R1
import Mathlib

namespace OeisA370740H4

open OMA.S_oeis_a370740 OMA.R_oeis_a370740_R1

lemma terms_length : ∀ k : ℕ, (terms k).length = k + 1
  | 0 => rfl
  | k + 1 => by simp [terms, terms_length k]

lemma a_one : a 1 = 1 := rfl

lemma a_add_two (k : ℕ) : a (k + 2) = next (terms k) := by
  change (terms (k + 2)).getD (k + 1) 0 = next (terms k)
  have hlen1 : k + 1 < (terms (k + 1)).length := by
    rw [terms_length (k + 1)]
    omega
  have h1 : (terms (k + 2)).getD (k + 1) 0 = (terms (k + 1)).getD (k + 1) 0 := by
    change (terms (k + 1) ++ [next (terms (k + 1))]).getD (k + 1) 0 = _
    exact List.getD_append _ _ 0 (k + 1) hlen1
  rw [h1]
  change (terms k ++ [next (terms k)]).getD (k + 1) 0 = next (terms k)
  rw [List.getD_append_right _ _ 0 (k + 1) (by rw [terms_length k]),
    terms_length k, Nat.sub_self]
  rfl

lemma terms_subset_le : ∀ {r s : ℕ}, r ≤ s → ∀ {x : ℕ}, x ∈ terms r → x ∈ terms s
  | r, 0, h, x, hx => by
    have hr : r = 0 := by omega
    subst hr
    exact hx
  | r, s + 1, h, x, hx => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact hx
    · simp only [terms, List.mem_append]
      exact Or.inl (terms_subset_le (by omega : r ≤ s) hx)

lemma sInf_mem_of_ne_zero {S : Set ℕ} (h : sInf S ≠ 0) : sInf S ∈ S := by
  refine Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr ?_)
  intro hemp
  rw [hemp, Nat.sInf_empty] at h
  exact h rfl

lemma rad_pow_mul_eq {p e f y : ℕ} (hp0 : p ≠ 0) (he : 1 ≤ e) (hf : 1 ≤ f) :
    rad (p ^ e * y) = rad (p ^ f * y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hpe : p ^ (e' + 1) ≠ 0 := pow_ne_zero _ hp0
    have hpf : p ^ (f' + 1) ≠ 0 := pow_ne_zero _ hp0
    unfold rad
    rw [Nat.primeFactors_mul hpe hy, Nat.primeFactors_mul hpf hy,
      Nat.primeFactors_pow_succ, Nat.primeFactors_pow_succ]

theorem prove_H4 : OMA.R_oeis_a370740_R1.H4 := by
  dsimp only [OMA.R_oeis_a370740_R1.H4]
  intro p hp i j e f hi hij he hf hai haj
  have hp2 : 2 ≤ p := hp.two_le
  have hpe2 : 2 ≤ p ^ e := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  have hpf_pos : 0 < p ^ f := pow_pos hp.pos f
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi1 : i = 1 := by omega
    rw [hi1, a_one] at hai
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 2 := ⟨j - 2, by omega⟩
  have hkm : k + 1 ≤ m := by omega
  rw [a_add_two k] at hai
  rw [a_add_two m] at haj
  have hmem_k : next (terms k) ∈
      {x : ℕ | 0 < x ∧ x ∉ terms k ∧
        rad (x * (terms k).getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms k}} :=
    sInf_mem_of_ne_zero (by unfold next at hai; omega)
  have hmem_m : next (terms m) ∈
      {x : ℕ | 0 < x ∧ x ∉ terms m ∧
        rad (x * (terms m).getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms m}} :=
    sInf_mem_of_ne_zero (by unfold next at haj; omega)
  have hpf_not_m : p ^ f ∉ terms m := by
    rw [← haj]
    exact hmem_m.2.1
  have hpf_not_k : p ^ f ∉ terms k := fun h =>
    hpf_not_m (terms_subset_le (by omega : k ≤ m) h)
  have hpe_in_m : p ^ e ∈ terms m := by
    apply terms_subset_le hkm
    rw [← hai]
    simp [terms]
  have hne : p ^ e ≠ p ^ f := fun heq => hpf_not_m (heq ▸ hpe_in_m)
  have hrad_eq : rad (p ^ f * (terms k).getLastD 1) =
      sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms k} := by
    rw [rad_pow_mul_eq hp.ne_zero hf he, ← hai]
    exact hmem_k.2.2
  have hpf_cand : p ^ f ∈
      {x : ℕ | 0 < x ∧ x ∉ terms k ∧
        rad (x * (terms k).getLastD 1) = sInf {q : ℕ | IsPrimorial q ∧ q ∉ terms k}} :=
    ⟨hpf_pos, hpf_not_k, hrad_eq⟩
  have hle : p ^ e ≤ p ^ f := by
    rw [← hai]
    exact Nat.sInf_le hpf_cand
  rw [a_add_two k, a_add_two m, hai, haj]
  omega


end OeisA370740H4

theorem OMA.solution : OMA.R_oeis_a370740_R1.H4 :=
  OeisA370740H4.prove_H4
