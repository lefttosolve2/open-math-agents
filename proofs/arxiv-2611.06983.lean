import OMAStatements.S_arxiv_2611_06983
import Mathlib

open OMA.S_arxiv_2611_06983 in
theorem OMA.a2611b_coord {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A} (hd : IsDual f b d)
    (x : A) (i : ι) : f (x * d i) = b.repr x i := by
  have hd' : ∀ i j, f (b i * d j) = if i = j then 1 else 0 := hd
  conv_lhs => rw [← b.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  simp_rw [smul_mul_assoc, map_smul, hd']
  simp

open OMA.S_arxiv_2611_06983 in
theorem OMA.a2611b_expand {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A} (hd : IsDual f b d)
    (x : A) : x = ∑ i, f (x * d i) • b i := by
  simp_rw [OMA.a2611b_coord hd]
  exact (b.sum_repr x).symm

open OMA.S_arxiv_2611_06983 in
theorem OMA.a2611b_nondeg {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A} (hd : IsDual f b d)
    (z : A) (hz : ∀ x, f (x * z) = 0) : z = 0 := by
  rw [OMA.a2611b_expand hd z]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm, hz, zero_smul]

open OMA.S_arxiv_2611_06983 in
theorem OMA.a2611b_indep {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A} (hd : IsDual f b d)
    {κ : Type*} [Fintype κ] [DecidableEq κ] {c : Module.Basis κ ℂ A} {g : κ → A}
    (hg : IsDual f c g) : euler b d = euler c g := by
  have hdi : ∀ i, d i = ∑ k, f (c k * d i) • g k := by
    intro i
    have := OMA.a2611b_nondeg hd (d i - ∑ k, f (c k * d i) • g k) (by
      intro x
      have hx := OMA.a2611b_expand hg x
      have h1 : f (x * d i) = ∑ j, f (x * g j) * f (c j * d i) := by
        conv_lhs => rw [hx]
        rw [Finset.sum_mul, map_sum]
        simp_rw [smul_mul_assoc, map_smul, smul_eq_mul]
      rw [mul_sub, map_sub, h1, Finset.mul_sum, map_sum]
      simp_rw [mul_smul_comm, map_smul, smul_eq_mul]
      rw [sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring)
    exact sub_eq_zero.1 this
  unfold euler
  calc ∑ i, b i * d i = ∑ i, b i * ∑ k, f (c k * d i) • g k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hdi]
    _ = ∑ k, (∑ i, f (c k * d i) • b i) * g k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul_comm, smul_mul_assoc]
    _ = ∑ k, c k * g k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← OMA.a2611b_expand hd (c k)]

open OMA.S_arxiv_2611_06983 in
theorem OMA.a2611b_trace {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : A →ₗ[ℂ] ℂ} {b : Module.Basis ι ℂ A} {d : ι → A} (hd : IsDual f b d)
    (a : A) : f (euler b d * a) = Algebra.trace ℂ A a := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, ← OMA.a2611b_coord hd]
  unfold euler
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

open OMA.S_arxiv_2611_06983 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06983.main := by
  intro A _ _ ι _ _ f b d hd
  dsimp only
  haveI : Module.Finite ℂ A := Module.Finite.of_basis b
  have htr := OMA.a2611b_trace hd
  have hfe : f (euler b d) = Module.finrank ℂ A := by
    have := htr 1
    rw [mul_one, show (1 : A) = algebraMap ℂ A 1 from (map_one _).symm,
      Algebra.trace_algebraMap] at this
    rw [this, nsmul_eq_mul, mul_one]
  refine ⟨fun c g hg => OMA.a2611b_indep hd hg, fun a => htr a, hfe, ?_⟩
  intro _
  haveI : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  -- every element of the maximal ideal is nilpotent
  have hnil : ∀ y ∈ IsLocalRing.maximalIdeal A, IsNilpotent y := by
    intro y hy
    obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hn
    refine ⟨n, ?_⟩
    have := Ideal.pow_mem_pow hy n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact this
  -- every element is a scalar modulo the maximal ideal
  have hsc : ∀ a : A, ∃ μ : ℂ, a - algebraMap ℂ A μ ∈ IsLocalRing.maximalIdeal A := by
    intro a
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Algebra.lmul ℂ A a)
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨μ, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hv.2
    have h1 : a * v = μ • v := hv.apply_eq_smul
    have h2 : (a - algebraMap ℂ A μ) * v = 0 := by
      rw [sub_mul, h1, Algebra.smul_def, sub_self]
    exact (hu.mul_right_eq_zero).1 h2
  have hf_ne : f (euler b d) ≠ 0 := by
    rw [hfe, Nat.cast_ne_zero]
    exact Module.finrank_pos.ne'
  have hesoc : ∀ y ∈ IsLocalRing.maximalIdeal A, euler b d * y = 0 := by
    intro y hy
    apply OMA.a2611b_nondeg hd
    intro x
    rw [mul_left_comm, htr]
    have : IsNilpotent (x * y) := hnil _ (Ideal.mul_mem_left _ x hy)
    exact (Algebra.isNilpotent_trace_of_isNilpotent this).eq_zero
  have hsocle : {x : A | ∀ y ∈ IsLocalRing.maximalIdeal A, x * y = 0} =
      (Submodule.span ℂ {euler b d} : Set A) := by
    ext x
    simp only [Set.mem_setOf_eq, SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨f x / f (euler b d), ?_⟩
      have hz : x - (f x / f (euler b d)) • euler b d = 0 := by
        apply OMA.a2611b_nondeg hd
        intro a
        obtain ⟨μ, hμ⟩ := hsc a
        have ha : a = algebraMap ℂ A μ + (a - algebraMap ℂ A μ) := by abel
        have hz1 : ∀ y ∈ IsLocalRing.maximalIdeal A,
            (x - (f x / f (euler b d)) • euler b d) * y = 0 := by
          intro y hy
          rw [sub_mul, smul_mul_assoc, hx y hy, hesoc y hy, smul_zero, sub_zero]
        rw [ha, add_mul, map_add, mul_comm (a - _), hz1 _ hμ, map_zero, add_zero,
          ← Algebra.smul_def, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul,
          div_mul_cancel₀ _ hf_ne, sub_self, mul_zero]
      exact (sub_eq_zero.1 hz).symm
    · rintro ⟨μ, rfl⟩ y hy
      rw [smul_mul_assoc, hesoc y hy, smul_zero]
  refine ⟨hsocle, fun hne => ?_⟩
  have hem : euler b d ∈ IsLocalRing.maximalIdeal A := by
    by_contra hnm
    have hu : IsUnit (euler b d) := by
      by_contra h; exact hnm ((IsLocalRing.mem_maximalIdeal _).2 h)
    have hm0 : ∀ y ∈ IsLocalRing.maximalIdeal A, y = 0 := fun y hy =>
      (hu.mul_right_eq_zero).1 (hesoc y hy)
    apply hne
    have hsurj : Function.Surjective (algebraMap ℂ A) := by
      intro a
      obtain ⟨μ, hμ⟩ := hsc a
      exact ⟨μ, (sub_eq_zero.1 (hm0 _ hμ)).symm⟩
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ A)
      ⟨(algebraMap ℂ A).injective, hsurj⟩).symm⟩
  exact ⟨hem, by rw [pow_two]; exact hesoc _ hem⟩
