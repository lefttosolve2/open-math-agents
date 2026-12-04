import OMAStatements.S_mo_112484
import Mathlib

open scoped nonZeroDivisors NumberField

namespace OMA.MO112484

section Abstract

lemma sup_eq_top_mul {R : Type*} [CommRing R] {I I' C : Ideal R} (h1 : I ⊔ C = ⊤)
    (h2 : I' ⊔ C = ⊤) : I * I' ⊔ C = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq] at *
  exact h1.mul_left h2


variable {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Module.IsTorsionFree A B] [IsDedekindDomain B]

lemma exists_coprime_rep (M : Ideal B) (hM : M ≠ ⊥) (x : ClassGroup B) :
    ∃ J : (Ideal B)⁰, ClassGroup.mk0 J = x ∧ (J : Ideal B) ⊔ M = ⊤ := by
  obtain ⟨N, hN⟩ := ClassGroup.mk0_surjective x⁻¹
  have hN0 : (N : Ideal B) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_sup_span_eq (I := (N : Ideal B) * M) (J := N)
    (Ideal.mul_le_inf.trans inf_le_left) (mul_ne_zero hN0 hM)
  have hyN : Ideal.span {y} ≤ (N : Ideal B) := hy ▸ le_sup_right
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hyN
  have hMJ : M ⊔ J = ⊤ := by
    have : (N : Ideal B) * (M ⊔ J) = (N : Ideal B) * ⊤ := by
      rw [Ideal.mul_sup, ← hJ, hy, Ideal.mul_top]
    exact mul_left_cancel₀ hN0 this
  by_cases hJ0 : J = ⊥
  · have hMtop : M = ⊤ := by simpa [hJ0] using hMJ
    obtain ⟨J0, hJ0'⟩ := ClassGroup.mk0_surjective x
    exact ⟨J0, hJ0', by rw [hMtop, sup_top_eq]⟩
  · let J' : (Ideal B)⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
    refine ⟨J', ?_, by rw [sup_comm]; exact hMJ⟩
    have h1 : ClassGroup.mk0 (N * J') = 1 := by
      have hmem : (N : Ideal B) * J ∈ (Ideal B)⁰ := (N * J').2
      have := (ClassGroup.mk0_eq_one_iff hmem).mpr (by rw [← hJ]; exact ⟨⟨y, rfl⟩⟩)
      exact this
    rw [map_mul, hN] at h1
    exact (inv_mul_eq_one.mp h1).symm

variable (m : B) (hm : ∀ b : B, ∃ a : A, algebraMap A B a = m * b)
include hm

lemma comap_map_eq (I : Ideal A)
    (hI : I ⊔ (Ideal.span {m}).comap (algebraMap A B) = ⊤) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  refine le_antisymm ?_ Ideal.le_comap_map
  intro x hx
  have key : ∀ z ∈ I.map (algebraMap A B), ∀ b' : B,
      ∃ a ∈ I, algebraMap A B a = z * (b' * m) := by
    intro z (hz' : z ∈ Ideal.span (algebraMap A B '' I))
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, hi, rfl⟩ := hz
      intro b'
      obtain ⟨a', ha'⟩ := hm b'
      refine ⟨i * a', I.mul_mem_right _ hi, ?_⟩
      rw [map_mul, ha']; ring
    | zero => intro b'; exact ⟨0, I.zero_mem, by simp⟩
    | add z1 z2 _ _ h1 h2 =>
      intro b'
      obtain ⟨a1, ha1, e1⟩ := h1 b'
      obtain ⟨a2, ha2, e2⟩ := h2 b'
      exact ⟨a1 + a2, I.add_mem ha1 ha2, by rw [map_add, e1, e2]; ring⟩
    | smul r z1 _ h1 =>
      intro b'
      obtain ⟨a1, ha1, e1⟩ := h1 (r * b')
      exact ⟨a1, ha1, by rw [e1, smul_eq_mul]; ring⟩
  have h1 : (1 : A) ∈ I ⊔ (Ideal.span {m}).comap (algebraMap A B) := hI ▸ Submodule.mem_top
  obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.mp h1
  have hc' : algebraMap A B c ∈ Ideal.span {m} := hc
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hc'
  obtain ⟨a, ha, e⟩ := key _ hx b
  have hxc : x * c = a := by
    apply FaithfulSMul.algebraMap_injective A B
    rw [e, map_mul, hb]
  have : x = x * i + x * c := by rw [← mul_add, hic, mul_one]
  rw [this, hxc]
  exact I.add_mem (I.mul_mem_left _ hi) ha

lemma comap_props (J : Ideal B) (hJ : J ⊔ Ideal.span {m} = ⊤) :
    J.comap (algebraMap A B) ⊔ (Ideal.span {m}).comap (algebraMap A B) = ⊤ ∧
      (J.comap (algebraMap A B)).map (algebraMap A B) = J := by
  have h1 : (1 : B) ∈ J ⊔ Ideal.span {m} := hJ ▸ Submodule.mem_top
  obtain ⟨j, hj, s, hs, hjs⟩ := Submodule.mem_sup.mp h1
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hs
  obtain ⟨a, ha⟩ := hm b
  have hj' : algebraMap A B (1 - a) = j := by
    rw [map_sub, map_one, ha, ← hjs]; ring
  have h1a : (1 - a) ∈ J.comap (algebraMap A B) := by
    show algebraMap A B (1 - a) ∈ J
    rw [hj']; exact hj
  have ha' : a ∈ (Ideal.span {m}).comap (algebraMap A B) := by
    show algebraMap A B a ∈ Ideal.span {m}
    rw [ha, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self m)
  refine ⟨?_, ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have : (1 : A) = (1 - a) + a := by ring
    rw [this]
    exact Submodule.add_mem_sup h1a ha'
  · refine le_antisymm Ideal.map_comap_le ?_
    intro y hy
    have hy1 : y = y * algebraMap A B (1 - a) + m * (y * b) := by
      rw [hj']; linear_combination (-y) * hjs
    rw [hy1]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ h1a)) ?_
    obtain ⟨a2, ha2⟩ := hm (y * b)
    rw [← ha2]
    apply Ideal.mem_map_of_mem
    show algebraMap A B a2 ∈ J
    rw [ha2, mul_comm, mul_assoc]
    exact J.mul_mem_right _ hy

theorem surjective_of_conductor (hm0 : m ≠ 0) :
    Function.Surjective (ClassGroup.extendedHom A B) := by
  intro x
  set f := algebraMap A B with hf
  set M : Ideal B := Ideal.span {m} with hMdef
  have hM : M ≠ ⊥ := by rw [hMdef, Ne, Ideal.span_singleton_eq_bot]; exact hm0
  obtain ⟨J, hJx, hJM⟩ := exists_coprime_rep M hM x
  obtain ⟨J'', hJ''x, hJ''M⟩ := exists_coprime_rep M hM x⁻¹
  have hJJ : ClassGroup.mk0 (J * J'') = 1 := by rw [map_mul, hJx, hJ''x, mul_inv_cancel]
  have hP : ((J : Ideal B) * J'').IsPrincipal := (ClassGroup.mk0_eq_one_iff (J * J'').2).mp hJJ
  obtain ⟨δ, hδ⟩ := hP
  have hδ' : (J : Ideal B) * J'' = Ideal.span {δ} := hδ
  have hJne : (J : Ideal B) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have hJ''ne : (J'' : Ideal B) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J''
  have hδ0 : δ ≠ 0 := by
    intro h; rw [h, Ideal.span_singleton_eq_bot.mpr rfl] at hδ'
    exact (mul_ne_zero hJne hJ''ne) hδ'
  have hJJM : (J : Ideal B) * J'' ⊔ M = ⊤ := sup_eq_top_mul hJM hJ''M
  -- e * δ + t * m = 1 with e ≠ 0
  obtain ⟨e, t, he0, het⟩ : ∃ e t : B, e ≠ 0 ∧ e * δ + t * m = 1 := by
    have h1 : (1 : B) ∈ Ideal.span {δ} ⊔ M := by rw [← hδ', hJJM]; exact Submodule.mem_top
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp h1
    obtain ⟨e, rfl⟩ := Ideal.mem_span_singleton'.mp hp
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    by_cases he : e = 0
    · exact ⟨m, t - δ, hm0, by rw [← hpq, he]; ring⟩
    · exact ⟨e, t, he, hpq⟩
  set J' : Ideal B := (J'' : Ideal B) * Ideal.span {e} with hJ'def
  have heM : Ideal.span {e} ⊔ M = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← het]
    exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self e))
      (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self m))
  have hJ'M : J' ⊔ M = ⊤ := sup_eq_top_mul hJ''M heM
  have hJJ' : (J : Ideal B) * J' = Ideal.span {e * δ} := by
    rw [hJ'def, ← mul_assoc, hδ', Ideal.span_singleton_mul_span_singleton, mul_comm]
  obtain ⟨a, ha⟩ := hm t
  set γ : A := 1 - a with hγ
  have hfγ : f γ = e * δ := by
    rw [hγ, map_sub, map_one, ha, ← het]; ring
  set c : Ideal A := M.comap f with hcdef
  have hac : a ∈ c := by
    show f a ∈ M
    rw [ha, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self m)
  have hγc : Ideal.span {γ} ⊔ c = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have : (1 : A) = γ + a := by rw [hγ]; ring
    rw [this]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton_self γ) hac
  obtain ⟨hIc, hIJ⟩ := comap_props m hm (J : Ideal B) hJM
  obtain ⟨hI'c, hI'J⟩ := comap_props m hm J' hJ'M
  set I := (J : Ideal B).comap f with hIdef
  set I' := J'.comap f with hI'def
  have hII'c : I * I' ⊔ c = ⊤ := sup_eq_top_mul hIc hI'c
  have hII' : I * I' = Ideal.span {γ} := by
    rw [← comap_map_eq m hm (I * I') hII'c, ← comap_map_eq m hm (Ideal.span {γ}) hγc,
      Ideal.map_mul, hIJ, hI'J, hJJ', Ideal.map_span, Set.image_singleton, hfγ]
  have hγ0 : γ ≠ 0 := by
    intro h
    have : f γ = 0 := by rw [h, map_zero]
    rw [hfγ] at this
    exact mul_ne_zero he0 hδ0 this
  -- the unit
  let L := FractionRing A
  have hγL : algebraMap A L γ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hγ0)
  have hmul : (I : FractionalIdeal A⁰ L) * ((I' : FractionalIdeal A⁰ L) *
      FractionalIdeal.spanSingleton A⁰ (algebraMap A L γ)⁻¹) = 1 := by
    rw [← mul_assoc, ← FractionalIdeal.coeIdeal_mul, hII', FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀ hγL,
      FractionalIdeal.spanSingleton_one]
  let u : (FractionalIdeal A⁰ L)ˣ := ⟨(I : FractionalIdeal A⁰ L), (I' : FractionalIdeal A⁰ L) *
      FractionalIdeal.spanSingleton A⁰ (algebraMap A L γ)⁻¹, hmul, by rw [mul_comm]; exact hmul⟩
  refine ⟨ClassGroup.mk L u, ?_⟩
  rw [ClassGroup.extendedHom_mk, ← hJx, ← ClassGroup.mk_mk0 (FractionRing B)]
  congr 1
  apply Units.ext
  rw [Units.coe_map, FractionalIdeal.coe_mk0]
  show FractionalIdeal.extendedHom (FractionRing B) B (I : FractionalIdeal A⁰ L) = _
  rw [FractionalIdeal.extendedHom_coeIdeal_eq_map, hIJ]

end Abstract

section Concrete

variable {K : Type} [Field K] [NumberField K]

lemma exists_conductor_elem (θ : 𝓞 K) (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    ∃ m : 𝓞 K, m ≠ 0 ∧ ∀ b : 𝓞 K, m * b ∈ Algebra.adjoin ℤ {θ} := by
  have hint : IsIntegral ℤ (θ : K) := NumberField.RingOfIntegers.isIntegral_coe θ
  have hintQ : IsIntegral ℚ (θ : K) := hint.tower_top
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinEqTop hintQ hθ
  have hgen : pb.gen = (θ : K) := rfl
  have hd0 : Algebra.discr ℚ pb.basis ≠ 0 := Algebra.discr_not_zero_of_basis ℚ pb.basis
  have hdint : IsIntegral ℤ (Algebra.discr ℚ pb.basis) := by
    apply Algebra.discr_isIntegral
    intro i
    rw [PowerBasis.coe_basis, hgen]
    exact hint.pow _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hdint
  refine ⟨(n : 𝓞 K), ?_, ?_⟩
  · intro h
    apply hd0
    rw [← hn]
    have hn0 : n = 0 := by exact_mod_cast h
    rw [hn0, map_zero]
  · intro b
    have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := ℤ) (K := ℚ) (L := K) (B := pb)
      (by rw [hgen]; exact hint) (NumberField.RingOfIntegers.isIntegral_coe b)
    rw [hgen] at hmem
    have h2 : (algebraMap (𝓞 K) K) ((n : 𝓞 K) * b) ∈ Algebra.adjoin ℤ {(θ : K)} := by
      convert hmem using 1
      rw [map_mul, map_intCast, ← hn, Algebra.smul_def]
      simp
    let φ : 𝓞 K →ₐ[ℤ] K := IsScalarTower.toAlgHom ℤ (𝓞 K) K
    have hmap : (Algebra.adjoin ℤ {θ}).map φ = Algebra.adjoin ℤ {(θ : K)} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← hmap] at h2
    obtain ⟨y, hy, hyeq⟩ := Subalgebra.mem_map.mp h2
    have hy' : y = (n : 𝓞 K) * b := FaithfulSMul.algebraMap_injective (𝓞 K) K hyeq
    rw [← hy']
    exact hy

end Concrete

end OMA.MO112484

theorem OMA.solution : type_of% @OMA.S_mo_112484.main := by
  intro K _ _ θ hθ
  obtain ⟨m, hm0, hm⟩ := OMA.MO112484.exists_conductor_elem θ hθ
  exact OMA.MO112484.surjective_of_conductor (A := Algebra.adjoin ℤ {θ}) (B := 𝓞 K) m
    (fun b => ⟨⟨m * b, hm b⟩, rfl⟩) hm0
