import OMAStatements.S_mo_416488
import Mathlib
-- Credit: @pankajarm
open Polynomial LaurentPolynomial DirectSum

namespace OMA.X416488

lemma smul_eq' {R : Type*} [CommRing R] (p : R[X]) (f : R[T;T⁻¹]) :
    p • f = toLaurent p * f := by
  rw [Algebra.smul_def, algebraMap_eq_toLaurent]

lemma notFin (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Module.Finite R[X] R[T;T⁻¹] := by
  intro hfin
  obtain ⟨S, hS⟩ := hfin.fg_top
  -- choose for each s a shift
  have hex : ∀ s : R[T;T⁻¹], ∃ n : ℕ, ∃ f' : R[X], toLaurent f' = s * T n :=
    fun s => s.exists_T_pow
  choose nn ff hff using hex
  let N : ℕ := S.sup nn
  let L : R[X] →ₗ[R[X]] R[T;T⁻¹] :=
    { toFun := fun g => T (-(N : ℤ)) * toLaurent g
      map_add' := fun a b => by simp [mul_add]
      map_smul' := fun a b => by
        show T _ * toLaurent (a * b) = toLaurent a * (T _ * toLaurent b)
        rw [map_mul]; ring }
  have hsub : (Submodule.span R[X] (S : Set R[T;T⁻¹])) ≤ LinearMap.range L := by
    rw [Submodule.span_le]
    intro s hs
    have hle : nn s ≤ N := Finset.le_sup hs
    refine ⟨X ^ (N - nn s) * ff s, ?_⟩
    change T (-(N : ℤ)) * toLaurent (X ^ (N - nn s) * ff s) = s
    rw [map_mul, hff, toLaurent_X_pow]
    have : (s * T (nn s) : R[T;T⁻¹]) = s * T (nn s) := rfl
    calc T (-(N : ℤ)) * (T ((N - nn s : ℕ) : ℤ) * (s * T (nn s)))
        = s * (T (-(N : ℤ)) * T ((N - nn s : ℕ) : ℤ) * T (nn s)) := by ring
      _ = s := by
        rw [← T_add, ← T_add, Nat.cast_sub hle]
        rw [show -(N : ℤ) + ((N : ℤ) - (nn s : ℤ)) + (nn s : ℤ) = 0 by ring, T_zero, mul_one]
  have hmem : (T (-(N : ℤ) - 1) : R[T;T⁻¹]) ∈ LinearMap.range L := by
    apply hsub; rw [hS]; trivial
  obtain ⟨g, hg⟩ := hmem
  change T (-(N : ℤ)) * toLaurent g = T (-(N : ℤ) - 1) at hg
  have h2 : toLaurent (g * X) = toLaurent (1 : R[X]) := by
    rw [map_mul, toLaurent_X, map_one]
    calc toLaurent g * T 1 = T (N : ℤ) * (T (-(N : ℤ)) * toLaurent g) * T 1 := by
          rw [← mul_assoc, ← T_add]; simp
      _ = T (N : ℤ) * T (-(N : ℤ) - 1) * T 1 := by rw [hg]
      _ = 1 := by
          rw [← T_add, ← T_add, show (N : ℤ) + (-(N : ℤ) - 1) + 1 = 0 by ring, T_zero]
  have h3 := Polynomial.toLaurent_injective h2
  have := congrArg (fun p => Polynomial.coeff p 0) h3
  simp at this

lemma endo (R : Type*) [CommRing R]
    (φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹]) :
    ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c := by
  refine ⟨φ 1, ?_, ?_⟩
  · intro x
    obtain ⟨n, f', hf⟩ := x.exists_T_pow
    have h1 : φ (x * T n) = toLaurent f' * φ 1 := by
      rw [← hf, ← smul_eq', ← map_smul, smul_eq', mul_one]
    have h2 : φ (x * T n) = T n * φ x := by
      rw [mul_comm, ← toLaurent_X_pow, ← smul_eq', map_smul, smul_eq']
    rw [h2, hf] at h1
    have hu := isUnit_T (R := R) (n : ℤ)
    apply hu.mul_left_cancel
    rw [h1]; ring
  · intro c hc
    have := hc 1
    rw [one_mul] at this
    exact this.symm

lemma conv (R : Type*) [CommRing R] (c : R[T;T⁻¹]) :
    ∃ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c :=
  ⟨{ toFun := fun x => x * c
     map_add' := fun a b => by ring
     map_smul' := fun a b => by
       show (a • b) * c = a • (b * c)
       rw [smul_eq', smul_eq']; ring }, fun _ => rfl⟩

lemma part2 (k : Type*) [Field k] (H : ℤ → ℕ → Type*)
    [∀ n q, AddCommGroup (H n q)] [∀ n q, Module k (H n q)]
    (h0 : ∀ q, FiniteDimensional k (H 0 q))
    (h2 : ∀ q, 2 ≤ q → Subsingleton (H 0 q))
    (hn : ∀ n : ℕ, 1 ≤ n → ∀ q, Subsingleton (H (-(n : ℤ)) q)) (q : ℕ) :
    Nonempty ((⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q) ∧
    FiniteDimensional k (⨁ n : ℕ, H (-(n : ℤ)) q) ∧
    (2 ≤ q → Subsingleton (⨁ n : ℕ, H (-(n : ℤ)) q)) := by
  classical
  let e : (⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H (-((0 : ℕ) : ℤ)) q :=
    { toFun := DirectSum.component k ℕ (fun n => H (-(n : ℤ)) q) 0
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := DirectSum.lof k ℕ (fun n => H (-(n : ℤ)) q) 0
      left_inv := by
        intro x
        apply DirectSum.ext_component k
        intro i
        by_cases hi : i = 0
        · subst hi
          exact DirectSum.component.lof_self k _ _
        · haveI := hn i (Nat.one_le_iff_ne_zero.mpr hi) q
          exact Subsingleton.elim _ _
      right_inv := by
        intro y
        exact DirectSum.component.lof_self k _ _ }
  let e' : (⨁ n : ℕ, H (-(n : ℤ)) q) ≃ₗ[k] H 0 q := e
  have := h0 q
  refine ⟨⟨e'⟩, LinearEquiv.finiteDimensional e'.symm, fun hq => ?_⟩
  have := h2 q hq
  exact e'.toEquiv.subsingleton

lemma part3 (k : Type*) [Field k] (a b : ℤ)
    (P : ℤ → Type*) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    (hP : ∀ i, FiniteDimensional k (P i))
    (hz : ∀ i, i ∉ Finset.Icc a b → Subsingleton (P i)) (m : ℤ) :
    FiniteDimensional k (OMA.S_mo_416488.BoundedComplexHom k a b P m) ∧
    (b - a < m → Subsingleton (OMA.S_mo_416488.BoundedComplexHom k a b P m)) ∧
    (m < a - b → Subsingleton (OMA.S_mo_416488.BoundedComplexHom k a b P m)) := by
  have hsub : (∀ i : Finset.Icc a b, Subsingleton (P (i.1 + m))) →
      Subsingleton (OMA.S_mo_416488.BoundedComplexHom k a b P m) := by
    intro h
    constructor
    intro f g
    funext i
    haveI := h i
    ext x
    exact Subsingleton.elim _ _
  refine ⟨?_, fun hm => hsub fun i => hz _ ?_, fun hm => hsub fun i => hz _ ?_⟩
  · unfold OMA.S_mo_416488.BoundedComplexHom
    infer_instance
  · have := Finset.mem_Icc.mp i.2
    rw [Finset.mem_Icc]; omega
  · have := Finset.mem_Icc.mp i.2
    rw [Finset.mem_Icc]; omega

end OMA.X416488

theorem OMA.solution : type_of% @OMA.S_mo_416488.main := by
  refine ⟨fun R _ _ => ⟨OMA.X416488.notFin R, OMA.X416488.endo R, OMA.X416488.conv R⟩,
    fun k _ H _ _ h0 h2 hn q => OMA.X416488.part2 k H h0 h2 hn q,
    fun k _ a b P _ _ hP hz m => OMA.X416488.part3 k a b P hP hz m, ?_⟩
  intro k _
  refine ⟨fun _ _ => PUnit, fun _ _ => inferInstance, fun _ _ => inferInstance, ?_, ?_,
    OMA.X416488.endo _, OMA.X416488.notFin _⟩
  · intro q
    infer_instance
  · intro q _
    infer_instance
