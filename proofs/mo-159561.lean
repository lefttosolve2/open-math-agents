import OMAStatements.S_mo_159561

/-!
Correctness of the formal statement's exhaustive binary enumeration.
Source: Richard, MathOverflow159561, https://mathoverflow.net/questions/159561.
Formal statement and algorithm: @max-otc, PR94491.
The stronger invariant lists exactly the feasible binary integer vectors.
-/

namespace D8Binary
open OMA.S_mo_159561

def binary {n : ℕ} (z : Fin n → ℤ) : Prop := ∀ j, z j=0 ∨ z j=1

lemma binary_cons {n : ℕ} (c : ℤ) (w : Fin n → ℤ) :
    binary (Fin.cons c w) ↔ (c=0 ∨ c=1) ∧ binary w := by
  simp only [binary,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ]

lemma row_upper {m n : ℕ} (A : Rows m n) (z : Fin n → ℤ) (hz : binary z) (i : Fin m) :
    ∑ j, A i j * (z j : ℝ) ≤ ∑ j, max 0 (A i j) := by
  apply Finset.sum_le_sum
  intro j hj
  rcases hz j with h | h
  · rw [h,Int.cast_zero,mul_zero]
    exact le_max_left _ _
  · rw [h,Int.cast_one,mul_one]
    exact le_max_right _ _

lemma feasible_cons {m n : ℕ} (A : Rows m (n+1)) (b : Fin m → ℝ) (c : ℤ) (w : Fin n → ℤ) :
    feasible A b (fun j => (((Fin.cons c w : Fin (n+1) → ℤ) j) : ℝ)) ↔
      feasible (fun i j => A i j.succ) (fun i => b i-A i 0*(c:ℝ)) (fun j => (w j:ℝ)) := by
  unfold feasible
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  constructor <;> intro h i <;> have hi := h i <;> linarith

lemma points_spec (m n : ℕ) (A : Rows m n) (b : Fin m → ℝ) (z : Fin n → ℤ) :
    z ∈ points n A b ↔ feasible A b (fun j => (z j:ℝ)) ∧ binary z := by
  classical
  induction n generalizing b with
  | zero =>
    have hz : z=Fin.elim0 := Subsingleton.elim _ _
    subst z
    by_cases h : ∀ i, b i≤0 <;> simp [points,feasible,binary,h]
  | succ n ih =>
    let R : Rows m n := fun i j => A i j.succ
    by_cases ht : ∀ i, b i ≤ ∑ j, max 0 (A i j)
    · rw [points,if_pos ht,List.mem_append]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨w,hw,he⟩ := List.mem_map.mp h
          subst z
          obtain ⟨hf,hb⟩ := (ih R b w).mp hw
          refine ⟨(feasible_cons A b 0 w).mpr ?_,(binary_cons 0 w).mpr ⟨Or.inl rfl,hb⟩⟩
          simpa using hf
        · obtain ⟨w,hw,he⟩ := List.mem_map.mp h
          subst z
          obtain ⟨hf,hb⟩ := (ih R (fun i => b i-A i 0) w).mp hw
          refine ⟨(feasible_cons A b 1 w).mpr ?_,(binary_cons 1 w).mpr ⟨Or.inr rfl,hb⟩⟩
          simpa using hf
      · rintro ⟨hf,hb⟩
        have htail : binary (Fin.tail z) := fun j => hb j.succ
        rcases hb 0 with h0 | h1
        · apply Or.inl
          have hz : Fin.cons 0 (Fin.tail z)=z := by simpa only [h0] using Fin.cons_self_tail z
          have hc := (feasible_cons A b 0 (Fin.tail z)).mp (by simpa only [hz] using hf)
          exact List.mem_map.mpr ⟨Fin.tail z,(ih R b (Fin.tail z)).mpr ⟨by simpa using hc,htail⟩,hz⟩
        · apply Or.inr
          have hz : Fin.cons 1 (Fin.tail z)=z := by simpa only [h1] using Fin.cons_self_tail z
          have hc := (feasible_cons A b 1 (Fin.tail z)).mp (by simpa only [hz] using hf)
          exact List.mem_map.mpr ⟨Fin.tail z,(ih R (fun i => b i-A i 0) (Fin.tail z)).mpr ⟨by simpa using hc,htail⟩,hz⟩
    · rw [points,if_neg ht]
      constructor
      · intro h
        cases h
      · rintro ⟨hf,hb⟩
        exact False.elim (ht (fun i => (hf i).trans (row_upper A z hb i)))

lemma bounded_spec (m n : ℕ) (A : Rows m n) (b : Fin m → ℝ)
    (hbox : ∀ x, feasible A b x → ∀ j, 0≤x j ∧ x j≤1) (z : Fin n → ℤ) :
    z ∈ points n A b ↔ feasible A b (fun j => (z j:ℝ)) := by
  constructor
  · intro h
    exact ((points_spec m n A b z).mp h).1
  · intro h
    apply (points_spec m n A b z).mpr
    refine ⟨h,fun j => ?_⟩
    have hb := hbox (fun j => (z j:ℝ)) h j
    have hl : (0:ℤ)≤z j := by exact_mod_cast hb.1
    have hu : z j≤(1:ℤ) := by exact_mod_cast hb.2
    omega

end D8Binary
theorem OMA.solution : type_of% @OMA.S_mo_159561.main := by
  intro m n A b _ hbox _
  exact D8Binary.bounded_spec m n A b hbox
