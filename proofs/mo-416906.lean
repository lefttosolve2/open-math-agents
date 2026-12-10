import OMAStatements.S_mo_416906

open OMA.S_mo_416906
open Polynomial

namespace OMA.P_mo_416906

lemma len_le_sum (μ : List ℕ) (h : ∀ b ∈ μ, 0 < b) : μ.length ≤ μ.sum := by
  induction μ with
  | nil => simp
  | cons b μ ih =>
    have hb := h b (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma shifted_bound (μ : List ℕ) (t : ℕ) (h : ∀ b ∈ μ, b ≤ t) :
    ∀ b ∈ shifted μ, b ≤ t + μ.length := by
  induction μ with
  | nil => simp [shifted]
  | cons c μ ih =>
    intro b hb
    simp only [shifted, List.mem_cons] at hb
    rcases hb with rfl | hb
    · have hc := h c (by simp)
      simp only [List.length_cons]
      omega
    · have ht := ih (fun d hd => h d (by simp [hd])) b hb
      simp only [List.length_cons]
      omega

lemma head_bound (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    ∀ b ∈ shifted μ, b ≤ μ.headD 0 + μ.length := by
  cases μ with
  | nil => simp [shifted]
  | cons c μ =>
    apply shifted_bound
    intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · simp
    · exact (List.pairwise_cons.mp h).1 b hb

lemma vand_nonneg (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    0 ≤ vandermonde (shifted μ) := by
  induction μ with
  | nil => simp [shifted, vandermonde]
  | cons b μ ih =>
    obtain ⟨hb, ht⟩ := List.pairwise_cons.mp h
    simp only [shifted, vandermonde]
    apply mul_nonneg _ (ih ht)
    apply List.prod_nonneg
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    change c ∈ (shifted μ).flatMap (fun a : ℕ => [(a : ℚ)]) at hc
    obtain ⟨d, hd, hdc⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_singleton] at hdc
    subst c
    have hl := shifted_bound μ b hb d hd
    exact sub_nonneg.mpr (by exact_mod_cast hl)

lemma dim_nonneg (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) :
    0 ≤ dimension μ := by
  unfold dimension
  exact div_nonneg (mul_nonneg (by positivity) (vand_nonneg μ h))
    (List.prod_pos (by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      exact_mod_cast Nat.factorial_pos a)).le

lemma specialization (μ : List ℕ) (hl : μ.length ≤ μ.sum) :
    IsFixedPointSpecialization μ (fixedPointFormula μ) := by
  intro m hm
  have hs : μ.sum ≤ m := by omega
  let k := μ.sum - μ.length
  have hk : k ≤ m := by dsimp [k]; omega
  have ha : m - μ.sum + μ.length = m - k := by dsimp [k]; omega
  have hf : ((m - k).factorial : ℚ) * (m.descFactorial k : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have hcast : ((m - k : ℕ) : ℚ) = (m : ℚ) - (k : ℚ) := Nat.cast_sub hk
  have hp : ((shifted μ).map (fun a => (a.factorial : ℚ))).prod ≠ 0 := by
    apply ne_of_gt
    apply List.prod_pos
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact_mod_cast Nat.factorial_pos a
  simp only [fixedPointFormula, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    eval_list_prod, List.map_map, Function.comp_def, eval_sub, eval_X]
  change dimension μ / (μ.sum.factorial : ℚ) * (m.descFactorial k : ℚ) *
    ((shifted μ).map (fun a => (m : ℚ) - ((k : ℚ) + (a : ℚ)))).prod = _
  have he : (fun a : ℚ => (m : ℚ) - ((k : ℚ) + a)) =
      (fun a : ℚ => ((m - k : ℕ) : ℚ) - a) := by
    funext a
    rw [hcast]
    ring
  rw [he]
  simp only [dimension, List.sum_cons, Nat.sub_add_cancel hs, shifted, ha, vandermonde,
    List.map_cons, List.prod_cons]
  rw [← hf]
  field_simp
  <;> ring

lemma prod_bound (μ : List ℕ) (a : ℕ) (hl : μ.length ≤ a)
    (hb : ∀ b ∈ shifted μ, b ≤ a) :
    0 ≤ ((shifted μ).map (fun b => (a : ℚ) - (b : ℚ))).prod ∧
    ((shifted μ).map (fun b => (a : ℚ) - (b : ℚ))).prod ≤ (a.descFactorial μ.length : ℚ) := by
  induction μ with
  | nil => simp [shifted]
  | cons c μ ih =>
    have hc : c + μ.length ≤ a := hb _ (by simp [shifted])
    have ht := ih (by simp only [List.length_cons] at hl; omega)
      (fun b h => hb b (by simp [shifted, h]))
    have hle : (a : ℚ) - ((c + μ.length : ℕ) : ℚ) ≤ ((a - μ.length : ℕ) : ℚ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      linarith [show 0 ≤ (c : ℚ) by positivity]
    have hnon : 0 ≤ (a : ℚ) - ((c + μ.length : ℕ) : ℚ) :=
      sub_nonneg.mpr (by exact_mod_cast hc)
    simp only [shifted, List.map_cons, List.prod_cons, List.length_cons,
      Nat.descFactorial_succ, Nat.cast_mul]
    exact ⟨mul_nonneg hnon ht.1, mul_le_mul hle ht.2 ht.1 (by positivity)⟩

lemma bound (μ : List ℕ) (h : μ.Pairwise (fun a b => b ≤ a)) (hl : μ.length ≤ μ.sum)
    (m : ℕ) (hm : μ.sum + μ.headD 0 ≤ m) :
    |(fixedPointFormula μ).eval (m : ℚ)| ≤ (m.choose μ.sum : ℚ) * dimension μ := by
  let k := μ.sum - μ.length
  have hk : k ≤ m := by dsimp [k]; omega
  have ha : μ.headD 0 + μ.length ≤ m - k := by dsimp [k]; omega
  have ht := prod_bound μ (m - k) (by omega) (fun b hb => (head_bound μ h b hb).trans ha)
  have he : (fun a : ℚ => (m : ℚ) - ((k : ℚ) + a)) =
      (fun a : ℚ => ((m - k : ℕ) : ℚ) - a) := by
    funext a
    rw [Nat.cast_sub hk]
    ring
  simp only [fixedPointFormula, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    eval_list_prod, List.map_map, Function.comp_def, eval_sub, eval_X]
  change |dimension μ / (μ.sum.factorial : ℚ) * (m.descFactorial k : ℚ) *
    ((shifted μ).map (fun a => (m : ℚ) - ((k : ℚ) + (a : ℚ)))).prod| ≤ _
  rw [he, abs_of_nonneg (mul_nonneg (mul_nonneg (div_nonneg (dim_nonneg μ h) (by positivity))
    (by positivity)) ht.1)]
  have hd : ((m - k).descFactorial μ.length : ℚ) * (m.descFactorial k : ℚ) =
      (m.choose μ.sum : ℚ) * (μ.sum.factorial : ℚ) := by
    have h' := Nat.descFactorial_mul_descFactorial (n := m) (k := k) (m := μ.sum) (by dsimp [k]; omega)
    rw [show μ.sum - k = μ.length by dsimp [k]; omega, Nat.descFactorial_eq_factorial_mul_choose m μ.sum, Nat.mul_comm μ.sum.factorial] at h'
    exact_mod_cast h'
  calc
    _ ≤ dimension μ / (μ.sum.factorial : ℚ) * (m.descFactorial k : ℚ) *
        ((m - k).descFactorial μ.length : ℚ) :=
      mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (div_nonneg (dim_nonneg μ h) (by positivity)) (by positivity))
    _ = _ := by
      rw [mul_assoc, mul_comm (m.descFactorial k : ℚ), hd]
      field_simp
      <;> ring

end OMA.P_mo_416906

open OMA.P_mo_416906

theorem OMA.solution : type_of% @OMA.S_mo_416906.main := by
  refine ⟨?_, specialization [1, 1] (by decide), ?_, ?_⟩
  · intro μ p h hs hp
    have hl := len_le_sum μ hs
    have he : p = fixedPointFormula μ := by
      apply eq_of_infinite_eval_eq
      apply Set.infinite_of_injective_forall_mem
        (f := fun n : ℕ => ((n + (μ.sum + μ.headD 0) : ℕ) : ℚ))
      · intro a b hab
        change ((a + (μ.sum + μ.headD 0) : ℕ) : ℚ) = ((b + (μ.sum + μ.headD 0) : ℕ) : ℚ) at hab
        exact Nat.add_right_cancel (by exact_mod_cast hab)
      · intro n
        exact (hp _ (by omega)).trans ((specialization μ hl _ (by omega)).symm)
    subst p
    exact ⟨rfl, bound μ h hl⟩
  · norm_num [fixedPointFormula, dimension, vandermonde, shifted, eval_mul, eval_sub, eval_C,
      descPochhammer_zero]
  · norm_num
