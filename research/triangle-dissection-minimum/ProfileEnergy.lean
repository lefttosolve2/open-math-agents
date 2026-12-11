import PartitionProfile
open Matrix
open scoped Matrix
namespace TriLower

theorem width_vector_unique {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {p q : n → ℝ} {x y : m → ℝ}
    (balance : A *ᵥ p = A *ᵥ q) (tile : p + Aᵀ *ᵥ x = q + Aᵀ *ᵥ y) : p=q := by
  have kernel : A *ᵥ (p-q) = 0 := by rw [Matrix.mulVec_sub,balance,sub_self]
  have diff : p-q = Aᵀ *ᵥ (y-x) := by
    rw [Matrix.mulVec_sub]
    calc
      p-q = (p+Aᵀ *ᵥ x)-(q+Aᵀ *ᵥ y)+(Aᵀ *ᵥ y-Aᵀ *ᵥ x) := by abel
      _ = _ := by rw [tile,sub_self,zero_add]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  calc
    (p-q) ⬝ᵥ (p-q) = (p-q) ⬝ᵥ (Aᵀ *ᵥ (y-x)) := congrArg (dotProduct (p-q)) diff
    _ = (y-x) ⬝ᵥ (A *ᵥ (p-q)) := A.dotProduct_transpose_mulVec _ _
    _ = 0 := by rw [kernel,dotProduct_zero]

namespace PartitionProfile
variable {n : ℕ}

def incidence (tag : Fin 3 → Fin n → Option (Fin n)) : Matrix (Fin 3 × Option (Fin n)) (Fin n) ℝ :=
  fun (i,l) v => if tag i v = l then 1 else 0

def rhs (row : Fin 3 × Option (Fin n)) : ℝ := if row.2=none then 1 else 0

theorem balance_matrix (p : PartitionProfile n) :
    incidence p.tag *ᵥ p.p = rhs := by
  funext row
  obtain ⟨i,l⟩ := row
  change (∑ v,(if p.tag i v=l then (1:ℝ) else 0)*p.p v) = _
  simpa only [ite_mul,one_mul,zero_mul,rhs] using p.at_level i l

theorem tile_matrix (p : PartitionProfile n) :
    p.p+(incidence p.tag)ᵀ *ᵥ (fun row => p.height row.1 row.2) = (fun _ => 1) := by
  funext v
  change p.p v + (∑ row : Fin 3 × Option (Fin n),
    (if p.tag row.1 v=row.2 then (1:ℝ) else 0)*p.height row.1 row.2) = 1
  rw [Fintype.sum_prod_type]
  simpa only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true] using p.at_tile v

theorem widths_unique (p q : PartitionProfile n) (eq : p.tag=q.tag) : p.p=q.p := by
  apply width_vector_unique (incidence p.tag)
  · rw [p.balance_matrix,eq,q.balance_matrix]
  · have rhs := q.tile_matrix
    rw [←eq] at rhs
    exact p.tile_matrix.trans rhs.symm

end PartitionProfile
end TriLower
