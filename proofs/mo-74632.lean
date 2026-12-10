import OMAStatements.S_mo_74632
import Mathlib

open OMA.S_mo_74632 Submodule

lemma memL_iff {k m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    x ∈ LinearMap.ker ((reduceVector k m).comp A.mulVecLin) ↔
      ∀ i, ∑ j, ((A i j : ℤ) : ZMod k) * (x j : ZMod k) = 0 := by
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply, funext_iff]
  apply forall_congr'
  intro i
  show (((A.mulVec x) i : ℤ) : ZMod k) = 0 ↔ _
  simp [Matrix.mulVec, dotProduct]

lemma orth_span {k m n : ℕ} (G : Fin m → Fin n → ZMod k) (y : Fin n → ZMod k)
    (hy : ∀ i, ∑ j, G i j * y j = 0) :
    ∀ v ∈ span (ZMod k) (Set.range G), ∑ j, v j * y j = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hy i
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp [mul_assoc, ← Finset.mul_sum, ha]

theorem OMA.solution : type_of% @OMA.S_mo_74632.main := by
  intro k m n A hk G M L
  have : NeZero k := ⟨hk.ne'⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L
    exact ⟨r, ⟨b⟩⟩
  · intro r b u
    set S := span (ZMod k) (Set.range fun i => reduceVector k n (b i).val) with hS
    constructor
    · intro horth
      let x : Fin n → ℤ := fun j => ((u j).val : ℤ)
      have hxu : ∀ j, ((x j : ℤ) : ZMod k) = u j := by
        intro j; simp [x]
      have hxL : x ∈ L := by
        rw [memL_iff]
        intro i
        simp only [hxu]
        exact horth (G i) (subset_span ⟨i, rfl⟩)
      let φ : L →ₗ[ℤ] (Fin n → ZMod k) := (reduceVector k n).comp L.subtype
      have htop : (⊤ : Submodule ℤ L) ≤ (S.restrictScalars ℤ).comap φ := by
        rw [← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact subset_span ⟨i, rfl⟩
      have h := htop (Submodule.mem_top (x := (⟨x, hxL⟩ : L)))
      have hφ : φ ⟨x, hxL⟩ = u := by
        funext j
        exact hxu j
      rw [Submodule.mem_comap, hφ, Submodule.restrictScalars_mem] at h
      exact h
    · intro hu
      induction hu using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        apply orth_span G
        intro i'
        exact (memL_iff A (b i).val).mp (b i).2 i'
      | zero => intro v _; simp
      | add a c _ _ ha hc =>
        intro v hv
        simp [mul_add, Finset.sum_add_distrib, ha v hv, hc v hv]
      | smul c a _ ha =>
        intro v hv
        have := ha v hv
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j, v j * (c * a j) = c * ∑ j, v j * a j := by
              rw [Finset.mul_sum]; congr 1; ext j; ring
          _ = 0 := by rw [this, mul_zero]
