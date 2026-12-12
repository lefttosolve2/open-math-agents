import OMAStatements.S_mo_302006
import Mathlib

-- Problem: mo-302006
-- Upstream: https://mathoverflow.net/questions/302006
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_302006

open OMA.S_mo_302006

variable {H I P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem compatible_of_continuous_or_finite (B : Module.End ℂ H)
    (h : Continuous B ∨ Finite P) : Compatible P B := by
  intro f x y hx hy
  rcases h with hB | hP
  · exact (hx.map B.toAddMonoidHom hB).unique hy
  · let := Fintype.ofFinite P
    rw [← (hasSum_fintype f).unique hx, ← (hasSum_fintype (fun p => B (f p))).unique hy]
    exact map_sum B f Finset.univ

private theorem eq_zero_of_double {A : Module.End ℂ H} (h : A + A = 0) : A = 0 := by
  have hh : (2 : ℂ) • A = 0 := by simpa [two_smul] using h
  exact (smul_eq_zero.mp hh).resolve_left two_ne_zero

private theorem trace_criterion [Fintype I] (X : Matrix I I (Module.End ℂ H)) :
    Matrix.trace (X * X) = 0 ↔
      ∑ i, ∑ j, (X i j * X j i + X j i * X i j) = 0 := by
  classical
  have swapped : (∑ i, ∑ j, X j i * X i j) = ∑ i, ∑ j, X i j * X j i :=
    Finset.sum_comm
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib,
    swapped]
  exact ⟨fun h => by rw [h, add_zero], eq_zero_of_double⟩

private theorem trace_zero [Fintype I] (X : Matrix I I (Module.End ℂ H))
    (h : ∀ i j k l, X i j * X k l + X k l * X i j = 0) :
    Matrix.trace (X * X) = 0 := by
  apply (trace_criterion X).mpr
  simp only [h, Finset.sum_const_zero]

private theorem submodule_criteria [Fintype I] [Nonempty I]
    (S : Submodule ℂ (Module.End ℂ H)) :
    ((∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0) ∧
    ((∀ A ∈ S, A * A = 0) ↔
      ∀ X : Matrix I I (Module.End ℂ H), (∀ i j, X i j ∈ S) →
        Matrix.trace (X * X) = 0) := by
  have square :
      (∀ A ∈ S, ∀ B ∈ S, A * B + B * A = 0) ↔ ∀ A ∈ S, A * A = 0 := by
    constructor
    · intro h A hA
      exact eq_zero_of_double (h A hA A hA)
    · intro h A hA B hB
      calc
        A * B + B * A = (A + B) * (A + B) - A * A - B * B := by noncomm_ring
        _ = 0 := by rw [h _ (S.add_mem hA hB), h _ hA, h _ hB, sub_zero, sub_zero]
  refine ⟨square, ?_, ?_⟩
  · intro h X hX
    exact trace_zero X (fun i j k l => square.mpr h _ (hX i j) _ (hX k l))
  · classical
    intro h A hA
    let i : I := Classical.choice inferInstance
    have single_mem (j k : I) : Matrix.single i i A j k ∈ S := by
      rw [Matrix.single_apply]
      split
      · exact hA
      · exact S.zero_mem
    simpa using h (Matrix.single i i A) single_mem

private theorem span_anticomm {s : Set (Module.End ℂ H)}
    (h : ∀ A ∈ s, ∀ B ∈ s, A * B + B * A = 0) :
    ∀ A ∈ Submodule.span ℂ s, ∀ B ∈ Submodule.span ℂ s, A * B + B * A = 0 := by
  intro A hA B hB
  refine Submodule.span_induction₂ (p := fun X Y _ _ => X * Y + Y * X = 0)
    (fun X Y hX hY => h X hX Y hY) (by simp) (by simp) ?_ ?_ ?_ ?_ hA hB
  · intro X Y Z _ _ _ hX hY
    rw [add_mul, mul_add, add_add_add_comm, hX, hY, add_zero]
  · intro X Y Z _ _ _ hY hZ
    rw [mul_add, add_mul, add_add_add_comm, hY, hZ, add_zero]
  · intro r X Y _ _ hXY
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, hXY, smul_zero]
  · intro r X Y _ _ hXY
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hXY, smul_zero]

private theorem anticomm_sum (B X : Module.End ℂ H) (a : P → Module.End ℂ H)
    (hB : Compatible P B) (hX : ∀ v, HasSum (fun p => a p v) (X v))
    (h : ∀ p, B * a p + a p * B = 0) : B * X + X * B = 0 := by
  ext v
  have hpoint (p : P) : B (a p v) = -(a p (B v)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] using
      DFunLike.congr_fun (h p) v
  have hsum : HasSum (fun p => B (a p v)) (-(X (B v))) := by
    simp only [hpoint]
    exact (hX (B v)).neg
  have hv := hB _ _ _ (hX v) hsum
  change B (X v) + X (B v) = 0
  rw [hv, neg_add_cancel]

private theorem oscillator_sums [Fintype I] (a : P → I → I → Module.End ℂ H)
    (h : ∀ p i j q k l, a p i j * a q k l + a q k l * a p i j = 0)
    (X : Matrix I I (Module.End ℂ H)) (ha : ∀ p i j, Compatible P (a p i j))
    (hX : ∀ i j, Compatible P (X i j))
    (hs : ∀ i j v, HasSum (fun p => a p i j v) (X i j v)) :
    (∀ i j k l, X i j * X k l + X k l * X i j = 0) ∧ Matrix.trace (X * X) = 0 := by
  have hpair (i j k l : I) : X i j * X k l + X k l * X i j = 0 := by
    apply anticomm_sum (X i j) (X k l) (fun q => a q k l) (hX i j) (hs k l)
    intro q
    rw [add_comm]
    exact anticomm_sum (a q k l) (X i j) (fun p => a p i j) (ha q k l) (hs i j)
      (fun p => h q k l p i j)
  exact ⟨hpair, trace_zero X hpair⟩

private theorem complementary_modes :
    ∃ c d : Module.End ℂ (H × H), c * c = 0 ∧ d * d = 0 ∧
      c * d + d * c = 1 ∧
      ∀ T : Module.End ℂ H, ∃ U : Module.End ℂ (H × H),
        (∀ x y, U (x,y) = (T x,T y)) ∧ U * c = c * U ∧ U * d = d * U := by
  let c : Module.End ℂ (H × H) := (LinearMap.snd ℂ H H).prod 0
  let d : Module.End ℂ (H × H) := (0 : H × H →ₗ[ℂ] H).prod (LinearMap.fst ℂ H H)
  refine ⟨c, d, ?_, ?_, ?_, ?_⟩
  · ext v <;> simp [c, Module.End.mul_apply]
  · ext v <;> simp [d, Module.End.mul_apply]
  · ext v <;> simp [c, d, Module.End.mul_apply]
  · intro T
    refine ⟨T.prodMap T, fun _ _ => rfl, ?_, ?_⟩
    · ext v <;> simp [c, Module.End.mul_apply]
    · ext v <;> simp [d, Module.End.mul_apply]

end OMA.Aux_mo_302006

open OMA.Aux_mo_302006 in
theorem OMA.solution : type_of% @OMA.S_mo_302006.main := by
  intro H I P _ _ _ _
  refine ⟨fun B h => compatible_of_continuous_or_finite B h, trace_criterion,
    submodule_criteria, ?_, complementary_modes⟩
  intro a h
  refine ⟨span_anticomm ?_, fun X ha hX hs => oscillator_sums a h X ha hX hs⟩
  rintro _ ⟨⟨p, i, j⟩, rfl⟩ _ ⟨⟨q, k, l⟩, rfl⟩
  exact h p i j q k l
