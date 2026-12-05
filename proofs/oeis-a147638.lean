import OMAStatements.S_oeis_a147638
import Mathlib
open OMA.S_oeis_a147638
private lemma posK {k b : ℕ} (h : b ∈ candidates k) : 0 < k := by
  by_contra! hz
  have : k = 0 := by omega
  subst k
  simp [candidates] at h
  omega
private lemma posR {k b : ℕ} (h : b ∈ candidates k) : 1 < r k b := by
  have hk := posK h
  obtain ⟨hb,hl,_⟩ := Finset.mem_filter.mp h
  have hb' := Finset.mem_range.mp hb
  have hz : 0 < b := by omega
  have ha : 0 < 2^k-b := by omega
  have hn : (2^k-b)*b*2^k ≠ 0 := by positivity
  have hd : 2 ∣ (2^k-b)*b*2^k := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) _
  have hm := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn⟩
  have hv : 2 ∣ r k b := Finset.dvd_prod_of_mem id hm
  have hp : 0 < r k b := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hle : 2 ≤ r k b := Nat.le_of_dvd hp hv
  omega
private lemma cmp2 {k j b d : ℕ} (h : b ∈ candidates k) (g : d ∈ candidates j) : quality j d < quality k b ↔ (r k b)^j < (r j d)^k := by
  have hb : (1:ℝ) < r k b := by exact_mod_cast posR h
  have hd : (1:ℝ) < r j d := by exact_mod_cast posR g
  unfold quality
  rw [div_lt_div_iff₀ (Real.log_pos hd) (Real.log_pos hb), Real.log_pow, Real.log_pow]
  have hh : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [mul_right_comm, mul_right_comm (k:ℝ), mul_lt_mul_iff_left₀ hh, ← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

private lemma searchSpec : ∀ k b : ℕ, b ∈ search k ↔ isRecord k b := by
  intro k b
  unfold isRecord
  simp only [search, Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hb
  apply and_congr
  · constructor
    · intro hle d hd
      by_contra hn
      exact not_lt_of_ge (Nat.pow_le_pow_left (hle d hd) k) ((cmp2 hd hb).mp (lt_of_not_ge hn))
    · intro hq d hd
      by_contra hn
      have hlt : r k d < r k b := Nat.lt_of_not_ge hn
      have hk := posK hb
      have hp : (r k d)^k < (r k b)^k := by gcongr <;> omega
      have hh : quality k b < quality k d := (cmp2 hd hb).mpr hp
      exact (not_lt_of_ge (hq d hd)) hh
  · constructor
    · intro H j hj d hd
      exact (cmp2 hb hd).mpr (H j hj d hd)
    · intro H j hj d hd
      exact (cmp2 hb hd).mp (H j hj d hd)


theorem OMA.solution : type_of% @OMA.S_oeis_a147638.main := by
  classical
  constructor
  · decide +kernel
  · intro K n
    have h : recordB K = (indexedTriples K).map (fun t => t.2.1) := by
      unfold recordB indexedTriples
      rw [List.map_flatMap]
      congr 1
      funext k
      simp only [List.map_map, Function.comp_def, List.map_id_fun']
      simp only [searchSpec, id_eq]
    simp [h]
