import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

/-! Move both source residues into 5 modulo 24 before splitting at a finite orbit minimum. -/

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R2.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R2.H2
-- Credit: @para1lel

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1

open CollatzConjecture Finset Classical
open OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

private theorem reaches_step {n : ℕ} (hn : n ≠ 1) :
    (∃ t : ℕ, collatzStep^[t] n = 1) ↔ ∃ t : ℕ, collatzStep^[t] (collatzStep n) = 1 := by
  constructor
  · rintro ⟨_|t,h⟩
    · exact (hn h).elim
    · exact ⟨t,h⟩
  · rintro ⟨t,h⟩; exact ⟨t+1,h⟩

private theorem lift_bad {m : ℕ} (hm : 1 < m) (ho : m%2 = 1)
    (h : ¬∃ t : ℕ, collatzStep^[t] m = 1) : ¬∃ t : ℕ, collatzStep^[t] (4*m+1) = 1 := by
  rw [reaches_step (by omega : 4*m+1 ≠ 1), collatzStep_odd_val (by omega),
    show 3*(4*m+1)+1 = 2*(2*(3*m+1)) by omega, reaches_one_iff_two_mul, reaches_one_iff_two_mul]
  rwa [reaches_step (by omega : m ≠ 1),collatzStep_odd_val ho] at h

private theorem transport {S U : Finset ℕ} (f : ℕ → ℕ) (c : ℕ) (hf : Function.Injective f)
    (hmem : ∀ m ∈ S, f m ∈ U) (hw : ∀ m ∈ S, 0 < m ∧ 0 < f m ∧ f m ≤ c*m) :
    ∑ m ∈ S, (1:ℚ)/m ≤ c * ∑ n ∈ U, (1:ℚ)/n := by
  calc
    _ ≤ ∑ m ∈ S, (c:ℚ)*(1/(f m:ℚ)) := by
      apply sum_le_sum; intro m hm
      obtain ⟨hp,hq,hb⟩ := hw m hm
      have hm' : (0:ℚ) < m := by exact_mod_cast hp
      have hf' : (0:ℚ) < f m := by exact_mod_cast hq
      rw [mul_one_div,div_le_div_iff₀ hm' hf',one_mul]; exact_mod_cast hb
    _ = c * ∑ n ∈ S.image f, (1:ℚ)/n := by rw [sum_image hf.injOn, mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) (fun _ _ _ => by positivity)

private theorem class_bound (k : ℕ) :
    let S := (range (3^k)).filter (fun m => 13 ≤ m ∧ (m%6 = 1 ∨ m%6 = 3) ∧
      ¬∃ t : ℕ, collatzStep^[t] m = 1)
    let U := (range (3^(k+3))).filter (fun n => n%24 = 5 ∧ ¬∃ t : ℕ, collatzStep^[t] n = 1)
    ∑ m ∈ S, (1:ℚ)/m ≤ 26 * ∑ n ∈ U, (1:ℚ)/n := by
  intro S U
  let P := S.filter (fun m => m%6 = 1)
  let Q := S.filter (fun m => ¬m%6 = 1)
  have hP (m) (hm : m ∈ P) := (mem_filter.mp hm)
  have hQ (m) (hm : m ∈ Q) := (mem_filter.mp hm)
  have hs (m) (hm : m ∈ S) := (mem_filter.mp hm)
  have hcut : 3^(k+3) = 3^k*27 := by rw [pow_add]; norm_num
  have one : ∑ m ∈ P, (1:ℚ)/m ≤ 5 * ∑ n ∈ U, (1:ℚ)/n := by
    apply transport (fun m => 4*m+1) 5 (by intro a b h; dsimp at h; omega)
    · intro m hm; obtain ⟨hS,hr⟩ := hP m hm; obtain ⟨hY,hm0,_,hbad⟩ := hs m hS
      rw [mem_range] at hY; apply mem_filter.mpr
      exact ⟨mem_range.mpr (by rw [hcut]; omega),by omega,lift_bad (by omega) (by omega) hbad⟩
    · intro m hm; have := (hs m (hP m hm).1).2.1; omega
  have three : ∑ m ∈ Q, (1:ℚ)/m ≤ 21 * ∑ n ∈ U, (1:ℚ)/n := by
    apply transport (fun m => 16*m+5) 21 (by intro a b h; dsimp at h; omega)
    · intro m hm; obtain ⟨hS,hr⟩ := hQ m hm; obtain ⟨hY,hm0,hr',hbad⟩ := hs m hS
      rw [mem_range] at hY; apply mem_filter.mpr
      refine ⟨mem_range.mpr (by rw [hcut]; omega),by omega,?_⟩
      rw [show 16*m+5 = 4*(4*m+1)+1 by omega]
      exact lift_bad (by omega) (by omega) (lift_bad (by omega) (by omega) hbad)
    · intro m hm; have := (hs m (hQ m hm).1).2.1; omega
  have hsum : (∑ m ∈ P, (1:ℚ)/m) + (∑ m ∈ Q, (1:ℚ)/m) = _ :=
    sum_filter_add_sum_filter_not S (fun m => m%6 = 1) (fun m => (1:ℚ)/m)
  linarith

/-- For large cutoffs the harmonic mass of orbits avoiding a finite initial segment is small. -/
def H1 : Prop := ∀ d : ℕ, 0 < d → ∃ B K : ℕ, ∀ k ≥ K,
    (d : ℚ) * ∑ n ∈ (range (3^k)).filter (fun n => n%24 = 5 ∧
      ∀ t : ℕ, B < collatzStep^[t] n), (1 : ℚ)/n ≤ k

/-- For each fixed finite initial segment, bound the basins of its nonconvergent seeds. -/
def H2 : Prop := ∀ B d M : ℕ, 0 < d → ∃ k ≥ M,
    (d : ℚ) * ∑ n ∈ (range (3^k)).filter (fun n => n%24 = 5 ∧
      ∃ a ≤ B, (¬ ∃ s : ℕ, collatzStep^[s] a = 1) ∧ ∃ t : ℕ, collatzStep^[t] n = a),
      (1 : ℚ)/n ≤ k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2.H2 := by
  intro htail hfinite d M hd
  obtain ⟨B,K,hK⟩ := htail (104*d) (by omega)
  obtain ⟨j,hj,hsmall⟩ := hfinite B (104*d) (max K (M+6)) (by omega)
  let k := j - 3
  have hkj : k+3 = j := by dsimp [k]; omega
  refine ⟨k,by dsimp [k]; omega,?_⟩
  let U := (range (3^j)).filter (fun n => n%24 = 5 ∧ ¬∃ t : ℕ, collatzStep^[t] n = 1)
  let A := (range (3^j)).filter (fun n => n%24 = 5 ∧ ∀ t : ℕ, B < collatzStep^[t] n)
  let D := (range (3^j)).filter (fun n => n%24 = 5 ∧
    ∃ a ≤ B, (¬∃ s : ℕ, collatzStep^[s] a = 1) ∧ ∃ t : ℕ, collatzStep^[t] n = a)
  have hsub : U ⊆ A ∪ D := by
    intro n hn; obtain ⟨hY,hr,hb⟩ := mem_filter.mp hn
    by_cases h : ∀ t : ℕ, B < collatzStep^[t] n
    · exact mem_union_left _ (mem_filter.mpr ⟨hY,hr,h⟩)
    · push Not at h; obtain ⟨t,ht⟩ := h
      refine mem_union_right _ (mem_filter.mpr ⟨hY,hr,_,ht,?_,t,rfl⟩)
      rintro ⟨s,hs⟩; exact hb ⟨s+t,by rwa [Function.iterate_add_apply]⟩
  let w := fun n : ℕ => (1:ℚ)/n
  have hAD : ∑ n ∈ U, w n ≤ (∑ n ∈ A, w n) + ∑ n ∈ D, w n := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by dsimp [w]; positivity)).trans ?_
    have h := sum_union_inter (s₁:=A) (s₂:=D) (f:=w)
    have hn : 0 ≤ ∑ n ∈ A ∩ D, w n := sum_nonneg (fun i _ => by dsimp [w]; positivity)
    linarith
  have hclass := class_bound k
  dsimp only at hclass; rw [hkj] at hclass
  have htail' := hK j (by omega)
  change (↑(104*d : ℕ) : ℚ) * (∑ n ∈ A, w n) ≤ j at htail'
  change (↑(104*d : ℕ) : ℚ) * (∑ n ∈ D, w n) ≤ j at hsmall
  push_cast at htail' hsmall
  have hnum : (j:ℚ) ≤ 2*k := by exact_mod_cast (show j ≤ 2*k by omega)
  have hcmp := mul_le_mul_of_nonneg_left (hclass.trans (mul_le_mul_of_nonneg_left hAD (by norm_num))) (show (0:ℚ) ≤ d by positivity)
  apply le_trans _ (show (d:ℚ)*(26*((∑ n ∈ A, w n) + ∑ n ∈ D, w n)) ≤ k by
    linear_combination htail'/4 + hsmall/4 + hnum/2)
  convert hcmp using 2
  apply sum_congr _ (fun _ _ => rfl)
  ext n; simp only [mem_filter]

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1
