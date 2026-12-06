import OMAStatements.S_arxiv_2101_08090
import Mathlib

open Matrix

theorem OMA.ar2101.sq_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem OMA.ar2101.two_eq_zero : (2 : ZMod 2) = 0 := rfl

/-- For a symmetric matrix over `ZMod 2`, `x ⬝ (A x) = diag(A) ⬝ x`. -/
theorem OMA.ar2101.quad {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : Aᵀ = A)
    (x : Fin n → ZMod 2) : x ⬝ᵥ (A *ᵥ x) = (fun i => A i i) ⬝ᵥ x := by
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    rw [← transpose_apply A j i, hA]
  set g : Fin n → Fin n → ZMod 2 := fun i j => x i * A i j * x j with hg
  have hgs : ∀ i j, g i j = g j i := fun i j => by simp only [hg, hsym i j]; ring
  have e1 : x ⬝ᵥ (A *ᵥ x) = ∑ i, ∑ j, g i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, hg]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have split : ∀ i j, g i j = (if i < j then g i j else 0) + (if i = j then g i j else 0) +
      (if j < i then g i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  have e2 : ∑ i, ∑ j, g i j = (∑ i, ∑ j, (if i < j then g i j else 0)) +
      (∑ i, ∑ j, (if i = j then g i j else 0)) + (∑ i, ∑ j, (if j < i then g i j else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => split i j)
  have e3 : (∑ i, ∑ j, (if j < i then g i j else 0)) = ∑ i, ∑ j, (if i < j then g i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hgs]
  have e4 : (∑ i, ∑ j, (if i = j then g i j else 0)) = (fun i => A i i) ⬝ᵥ x := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, hg]
    rw [mul_comm (x i), mul_assoc, OMA.ar2101.sq_self]
  rw [e1, e2, e3, e4]
  have : ∀ T : ZMod 2, T + T = 0 := fun T => by rw [← two_mul, OMA.ar2101.two_eq_zero, zero_mul]
  rw [add_comm (∑ i, ∑ j, (if i < j then g i j else 0)) _, add_assoc, this, add_zero]

/-- The diagonal of a symmetric matrix over `ZMod 2` lies in its column space. -/
theorem OMA.ar2101.diag_mem {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hA : Aᵀ = A) :
    ∃ y : Fin n → ZMod 2, A *ᵥ y = fun i => A i i := by
  set d : Fin n → ZMod 2 := fun i => A i i with hd
  let φ : Module.Dual (ZMod 2) (Fin n → ZMod 2) :=
    { toFun := fun x => d ⬝ᵥ x
      map_add' := fun a b => dotProduct_add d a b
      map_smul' := fun c a => by simp [dotProduct_smul] }
  have hφ : φ ∈ (LinearMap.ker A.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    show d ⬝ᵥ x = 0
    rw [← OMA.ar2101.quad A hA x, hx, dotProduct_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨ψ, hψ⟩ := hφ
  refine ⟨fun j => ψ (Pi.single j 1), ?_⟩
  funext i
  have h1 : φ (Pi.single i 1) = d i := by
    show d ⬝ᵥ Pi.single i 1 = d i
    simp
  have h2 : (A.mulVecLin.dualMap ψ) (Pi.single i 1) = φ (Pi.single i 1) := by rw [hψ]
  rw [LinearMap.dualMap_apply, mulVecLin_apply] at h2
  rw [← h1, ← h2]
  have hv : A *ᵥ Pi.single i 1 = ∑ j, (A j i) • (Pi.single j (1 : ZMod 2) : Fin n → ZMod 2) := by
    funext k
    simp [mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← transpose_apply A j i, hA]

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_08090.main := by
  intro n N hsym hneg hdiag hoff hkill K hK
  set A : Matrix (Fin n) (Fin n) (ZMod 2) := N.map (Int.cast : ℤ → ZMod 2) with hAdef
  have hA : Aᵀ = A := by rw [hAdef, ← transpose_map, hsym]
  obtain ⟨y, hy⟩ := OMA.ar2101.diag_mem A hA
  set y' : Fin n → ℤ := fun i => ((y i).val : ℤ) with hy'
  have hcast : ∀ i, (((N *ᵥ y') i : ℤ) : ZMod 2) = ((N i i : ℤ) : ZMod 2) := by
    intro i
    have := congrFun hy i
    simp only [hAdef, mulVec, dotProduct, map_apply] at this
    simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hy', Int.cast_natCast,
      ZMod.natCast_zmod_val]
    exact this
  have hdvd : ∀ i, (2 : ℤ) ∣ (-N i i - 2) - (N *ᵥ y') i := by
    intro i
    have key : (((-N i i - 2) - (N *ᵥ y') i : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [hcast i]
      have : ∀ T : ZMod 2, -T - 2 - T = -(T + T) - 2 := fun T => by ring
      rw [this, ← two_mul, OMA.ar2101.two_eq_zero]; ring
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd ((-N i i - 2) - (N *ᵥ y') i) 2).mp key
    exact_mod_cast this
  choose v hv using hdvd
  obtain ⟨w, hw⟩ := hkill v
  have hint : N *ᵥ (y' + w) = fun i => -N i i - 2 := by
    rw [mulVec_add, hw]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    linarith [hv i]
  set z : Fin n → ℤ := y' + w
  have hzq : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (z i : ℚ)) =
      (fun i => ((-N i i - 2 : ℤ) : ℚ)) := by
    funext i
    have := congrFun hint i
    simp only [mulVec, dotProduct, map_apply] at this ⊢
    rw [← this]
    push_cast
    rfl
  have hdiff : (N.map (Int.cast : ℤ → ℚ)) *ᵥ (K - fun i => (z i : ℚ)) = 0 := by
    rw [mulVec_sub, hK, hzq, sub_self]
  have hK0 : K - (fun i => (z i : ℚ)) = 0 := by
    by_contra hne
    have := hneg _ hne
    rw [hdiff, dotProduct_zero] at this
    exact lt_irrefl _ this
  intro i
  refine ⟨z i, ?_⟩
  have := congrFun hK0 i
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith
