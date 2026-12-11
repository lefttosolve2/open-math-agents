import ProfileEnergy
open Matrix
open scoped Matrix
namespace TriLower.PartitionProfile
variable {n : ℕ}

theorem total_signed (p : PartitionProfile n) : ∑ v,p.p v=1 := by
  have h := congrArg (fun f : Option (Fin n) → ℝ => ∑ l,f l)
    (funext (p.at_level 0))
  rw [Finset.sum_comm] at h
  simpa using h

theorem area (p : PartitionProfile n) : ∑ v,(p.p v)^2=1 := by
  have h := congrArg (dotProduct p.p) p.tile_matrix
  rw [dotProduct_add,Matrix.dotProduct_transpose_mulVec,p.balance_matrix] at h
  have H : dotProduct (fun row : Fin 3 × Option (Fin n) => p.height row.1 row.2) rhs = 0 := by
    simp [dotProduct,Fintype.sum_prod_type,rhs,mul_ite,p.boundary]
  rw [H,add_zero] at h
  simpa [dotProduct,pow_two,p.total_signed] using h

/-- A proposed solution of the rational incidence equations certifies the unique
signed widths for its three labeled partitions. -/
theorem certified_widths {tag : Fin 3 → Fin n → Option (Fin n)}
    {q : Fin n → ℝ} {x : Fin 3 × Option (Fin n) → ℝ}
    (edge : incidence tag *ᵥ q = rhs) (tile : q+(incidence tag)ᵀ *ᵥ x = fun _ => 1)
    (p : PartitionProfile n) (h : p.tag=tag) : p.p=q := by
  apply width_vector_unique (incidence tag)
  · rw [edge,←h,p.balance_matrix]
  · rw [tile,←h,p.tile_matrix]

theorem no_tag_of_widths {tag : Fin 3 → Fin n → Option (Fin n)}
    {q : Fin n → ℝ} {x : Fin 3 × Option (Fin n) → ℝ}
    (edge : incidence tag *ᵥ q = rhs) (tile : q+(incidence tag)ᵀ *ᵥ x = fun _ => 1)
    (bad : (∃ i, q i=0) ∨ ¬ Function.Injective q) :
    ∀ p : PartitionProfile n,p.tag≠tag := by
  intro p h
  have eq := certified_widths edge tile p h
  rcases bad with ⟨i,hi⟩|dup
  · exact p.nonzero i (eq ▸ hi)
  · exact dup (eq ▸ p.distinct)

theorem no_tag_of_kernel {tag : Fin 3 → Fin n → Option (Fin n)}
    {x : Fin 3 × Option (Fin n) → ℝ} (kernel : (incidence tag)ᵀ *ᵥ x = 0)
    (bad : x ⬝ᵥ rhs ≠ 0) : ∀ p : PartitionProfile n,p.tag≠tag := by
  intro p h
  have balance := p.balance_matrix
  rw [h] at balance
  have eq := (incidence tag).dotProduct_transpose_mulVec p.p x
  rw [kernel,balance,dotProduct_zero] at eq
  exact bad eq.symm

end TriLower.PartitionProfile
