import OMAStatements.S_mo_130914

open OMA.S_mo_130914

namespace Aux130914

abbrev W (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
abbrev Cl (n : ℕ) := CliffordAlgebra (splitForm n)

noncomputable def ea (n : ℕ) (i : Fin n) : W n := (Pi.single i 1, 0)
noncomputable def eb (n : ℕ) (i : Fin n) : W n := (0, Pi.single i 1)

lemma splitForm_apply (n : ℕ) (w : W n) : splitForm n w = ∑ i, w.1 i * w.2 i := by
  simp [splitForm]

lemma polar_split (n : ℕ) (x y : W n) :
    QuadraticMap.polar (splitForm n) x y = ∑ i, (x.1 i * y.2 i + y.1 i * x.2 i) := by
  simp only [QuadraticMap.polar, splitForm_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma polar_ea (n : ℕ) (i : Fin n) (w : W n) :
    QuadraticMap.polar (splitForm n) (ea n i) w = w.2 i := by
  rw [polar_split]
  simp [ea, Pi.single_apply]

lemma polar_eb (n : ℕ) (i : Fin n) (w : W n) :
    QuadraticMap.polar (splitForm n) (eb n i) w = w.1 i := by
  rw [polar_split]
  simp [eb, Pi.single_apply]

lemma comm_two (n : ℕ) (x y w : W n) :
    (CliffordAlgebra.ι (splitForm n) x * CliffordAlgebra.ι (splitForm n) y)
        * CliffordAlgebra.ι (splitForm n) w
      - CliffordAlgebra.ι (splitForm n) w
        * (CliffordAlgebra.ι (splitForm n) x * CliffordAlgebra.ι (splitForm n) y)
    = (QuadraticMap.polar (splitForm n) y w) • CliffordAlgebra.ι (splitForm n) x
      - (QuadraticMap.polar (splitForm n) x w) • CliffordAlgebra.ι (splitForm n) y := by
  have h1 := CliffordAlgebra.ι_mul_ι_comm (Q := splitForm n) y w
  have h2 := CliffordAlgebra.ι_mul_ι_comm (Q := splitForm n) w x
  rw [QuadraticMap.polar_comm (splitForm n) w x] at h2
  calc _ = CliffordAlgebra.ι (splitForm n) x
          * (CliffordAlgebra.ι (splitForm n) y * CliffordAlgebra.ι (splitForm n) w)
        - (CliffordAlgebra.ι (splitForm n) w * CliffordAlgebra.ι (splitForm n) x)
          * CliffordAlgebra.ι (splitForm n) y := by noncomm_ring
    _ = _ := by
      rw [h1, h2]
      simp only [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, mul_assoc]
      abel

lemma decomp (n : ℕ) (x y : Fin n → ℂ) :
    CliffordAlgebra.ι (splitForm n) (x, y)
      = ∑ i, x i • CliffordAlgebra.ι (splitForm n) (ea n i)
        + ∑ j, y j • CliffordAlgebra.ι (splitForm n) (eb n j) := by
  have : ((x, y) : W n) = ∑ i, x i • ea n i + ∑ j, y j • eb n j := by
    refine Prod.ext ?_ ?_
    · ext k
      simp [ea, eb, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · ext k
      simp [ea, eb, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [this]
  simp [map_sum, map_add, map_smul]

noncomputable def rho (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Cl n where
  toFun A := ∑ i, ∑ j, A i j • (CliffordAlgebra.ι (splitForm n) (ea n i)
    * CliffordAlgebra.ι (splitForm n) (eb n j))
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum, smul_smul]

lemma rho_apply (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    rho n A = ∑ i, ∑ j, A i j • (CliffordAlgebra.ι (splitForm n) (ea n i)
    * CliffordAlgebra.ι (splitForm n) (eb n j)) := rfl

lemma comm_rho (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (w : W n) :
    rho n A * CliffordAlgebra.ι (splitForm n) w - CliffordAlgebra.ι (splitForm n) w * rho n A
      = CliffordAlgebra.ι (splitForm n) (A.mulVec w.1, -(A.transpose.mulVec w.2)) := by
  rw [rho_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have e1 : ∀ i, (∑ j, A i j • (CliffordAlgebra.ι (splitForm n) (ea n i)
        * CliffordAlgebra.ι (splitForm n) (eb n j))) * CliffordAlgebra.ι (splitForm n) w
      - CliffordAlgebra.ι (splitForm n) w * (∑ j, A i j • (CliffordAlgebra.ι (splitForm n) (ea n i)
        * CliffordAlgebra.ι (splitForm n) (eb n j)))
      = ∑ j, A i j • (w.1 j • CliffordAlgebra.ι (splitForm n) (ea n i)
          - w.2 i • CliffordAlgebra.ι (splitForm n) (eb n j)) := by
    intro i
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, comm_two, polar_eb, polar_ea]
  rw [Finset.sum_congr rfl (fun i _ => e1 i), decomp]
  simp only [smul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, A i j • w.1 j • CliffordAlgebra.ι (splitForm n) (ea n i)
      = ∑ i, A.mulVec w.1 i • CliffordAlgebra.ι (splitForm n) (ea n i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  have h2 : ∑ i, ∑ j, A i j • w.2 i • CliffordAlgebra.ι (splitForm n) (eb n j)
      = ∑ j, (A.transpose.mulVec w.2) j • CliffordAlgebra.ι (splitForm n) (eb n j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
  rw [h1, h2]
  simp [sub_eq_add_neg]

lemma rho_comm_ea (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    rho n A * CliffordAlgebra.ι (splitForm n) (ea n k)
      - CliffordAlgebra.ι (splitForm n) (ea n k) * rho n A
      = ∑ i, A i k • CliffordAlgebra.ι (splitForm n) (ea n i) := by
  rw [comm_rho]
  have : ((A.mulVec (ea n k).1, -(A.transpose.mulVec (ea n k).2)) : W n)
      = ((fun i => A i k), 0) := by
    ext i <;> simp [ea]
  rw [this, decomp]
  simp

lemma rho_comm_eb (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) :
    rho n A * CliffordAlgebra.ι (splitForm n) (eb n l)
      - CliffordAlgebra.ι (splitForm n) (eb n l) * rho n A
      = -∑ j, A l j • CliffordAlgebra.ι (splitForm n) (eb n j) := by
  rw [comm_rho]
  have : ((A.mulVec (eb n l).1, -(A.transpose.mulVec (eb n l).2)) : W n)
      = (0, fun j => - A l j) := by
    ext i <;> simp [eb]
  rw [this, decomp]
  simp [neg_smul, Finset.sum_neg_distrib]

lemma T1 {n : ℕ} (a b : Fin n → Cl n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k, ∑ l, B k l • ((∑ i, A i k • a i) * b l)
      = ∑ i, ∑ j, (A * B) i j • (a i * b j) := by
  have h : ∀ k l, B k l • ((∑ i, A i k • a i) * b l)
      = ∑ i, (A i k * B k l) • (a i * b l) := by
    intro k l
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_smul, mul_comm]
  simp_rw [h]
  simp only [Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

lemma T2 {n : ℕ} (a b : Fin n → Cl n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k, ∑ l, B k l • (a k * ∑ j, A l j • b j)
      = ∑ i, ∑ j, (B * A) i j • (a i * b j) := by
  have h : ∀ k l, B k l • (a k * ∑ j, A l j • b j)
      = ∑ j, (B k l * A l j) • (a k * b j) := by
    intro k l
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_smul]
  simp_rw [h]
  simp only [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma rho_mul (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    rho n A * rho n B - rho n B * rho n A = rho n (A * B - B * A) := by
  have key : ∀ (X y z : Cl n), X * (y * z) - (y * z) * X
      = (X * y - y * X) * z + y * (X * z - z * X) := by
    intro X y z; noncomm_ring
  have step : rho n A * rho n B - rho n B * rho n A
      = ∑ k, ∑ l, B k l • ((rho n A * (CliffordAlgebra.ι (splitForm n) (ea n k)
          * CliffordAlgebra.ι (splitForm n) (eb n l)))
        - (CliffordAlgebra.ι (splitForm n) (ea n k)
          * CliffordAlgebra.ι (splitForm n) (eb n l)) * rho n A) := by
    rw [rho_apply n B, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have step2 : ∀ k l, B k l • ((rho n A * (CliffordAlgebra.ι (splitForm n) (ea n k)
          * CliffordAlgebra.ι (splitForm n) (eb n l)))
        - (CliffordAlgebra.ι (splitForm n) (ea n k)
          * CliffordAlgebra.ι (splitForm n) (eb n l)) * rho n A)
      = B k l • ((∑ i, A i k • CliffordAlgebra.ι (splitForm n) (ea n i))
            * CliffordAlgebra.ι (splitForm n) (eb n l))
        - B k l • (CliffordAlgebra.ι (splitForm n) (ea n k)
            * ∑ j, A l j • CliffordAlgebra.ι (splitForm n) (eb n j)) := by
    intro k l
    rw [key, rho_comm_ea, rho_comm_eb, mul_neg, smul_add, smul_neg, sub_eq_add_neg]
  rw [step]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => step2 k l]
  simp only [Finset.sum_sub_distrib]
  rw [T1 (fun i => CliffordAlgebra.ι (splitForm n) (ea n i))
    (fun j => CliffordAlgebra.ι (splitForm n) (eb n j)) A B,
    T2 (fun i => CliffordAlgebra.ι (splitForm n) (ea n i))
    (fun j => CliffordAlgebra.ι (splitForm n) (eb n j)) A B,
    map_sub, rho_apply n (A * B), rho_apply n (B * A)]

end Aux130914

theorem OMA.solution : type_of% @OMA.S_mo_130914.main := by
  intro n
  refine ⟨Aux130914.rho n, fun A B => (Aux130914.rho_mul n A B).symm, ?_⟩
  intro A v f
  exact Aux130914.comm_rho n A (v, f)
