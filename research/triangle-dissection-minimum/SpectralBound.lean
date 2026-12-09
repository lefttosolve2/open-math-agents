import RationalProfile
open Matrix BigOperators
namespace TriLower

/-- Product bound from nonnegative eigenvalues, a trace budget, and at most n rows. -/
private theorem product_trace_bound {r n : ℕ} (hr : r≤n) (z : Fin r → ℝ)
    (hn : ∀ i,0≤z i) (hs : ∑ i,z i ≤ 3*n) : ∏ i,z i ≤ 3^n := by
  have point (i : Fin r) : z i≤3*Real.exp (z i/3-1) := by
    linarith [Real.add_one_le_exp (z i/3-1)]
  have su : ∑ i,(z i/3-1)≤((n-r : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib,←Finset.sum_div]
    simp [Nat.cast_sub hr]
    linarith
  calc
    ∏ i,z i ≤ ∏ i,3*Real.exp (z i/3-1) := Finset.prod_le_prod (fun i _ => hn i) (fun i _ => point i)
    _ = 3^r * Real.exp (∑ i,(z i/3-1)) := by rw [Finset.prod_mul_distrib,Real.exp_sum]; simp
    _ ≤ 3^r * Real.exp ((n-r : ℕ) : ℝ) := by gcongr
    _ = 3^r * Real.exp 1^(n-r) := by rw [←Real.exp_nat_mul,mul_one]
    _ ≤ 3^r * 3^(n-r) := by gcongr; exact Real.exp_one_lt_three.le
    _ = 3^n := by rw [←pow_add,Nat.add_sub_of_le hr]

theorem sparse_gram_det_bound {n r : ℕ} (hr : r≤n) (B : Matrix (Fin r) (Fin n) ℤ)
    (binary : ∀ i j,B i j=0 ∨ B i j=1) (col : ∀ j,∑ i,B i j≤3) :
    0≤(B*Bᵀ).det ∧ (B*Bᵀ).det≤(3:ℤ)^n := by
  let C := B.map (Int.castRingHom ℝ)
  let M := C*Cᵀ
  have hpos : M.PosSemidef := by simpa [M,Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose C
  have castG : ((B*Bᵀ).det : ℝ)=M.det := by
    rw [Int.cast_det]
    change ((B*Bᵀ).map (Int.castRingHom ℝ)).det=M.det
    rw [Matrix.map_mul]; rfl
  have trace : M.trace≤3*n := by
    have square (i j) : C i j*C i j=C i j := by
      rcases binary i j with h|h <;> simp [C,Matrix.map_apply,h]
    have cap (j) : ∑ i,C i j ≤ 3 := by
      change ∑ i,(B i j : ℝ) ≤ 3
      exact_mod_cast col j
    change (∑ i,∑ j,C i j*C i j)≤_
    simp_rw [square]
    calc
      (∑ i : Fin r, ∑ j : Fin n,C i j) = ∑ j : Fin n, ∑ i : Fin r, C i j := Finset.sum_comm
      _ ≤ ∑ _ : Fin n,(3:ℝ) := Finset.sum_le_sum (fun j _ => cap j)
      _ = _ := by simp; ring
  have sum := hpos.isHermitian.trace_eq_sum_eigenvalues
  have prod := hpos.isHermitian.det_eq_prod_eigenvalues
  simp only [RCLike.ofReal_real_eq_id,id_eq] at sum prod
  have up := product_trace_bound hr _ hpos.eigenvalues_nonneg (sum ▸ trace)
  exact ⟨by exact_mod_cast (castG ▸ hpos.det_nonneg : 0≤((B*Bᵀ).det : ℝ)),
    by exact_mod_cast (castG ▸ prod ▸ up : ((B*Bᵀ).det : ℝ)≤3^n)⟩

end TriLower
