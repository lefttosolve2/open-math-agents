import OMAStatements.S_mo_414766

open scoped BigOperators
open Set Topology PrimeSpectrum

namespace OMA.S_mo_414766

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

private theorem power_span {n : ℕ} (x : Fin n → R) (a : R) :
    (∃ (k : ℕ) (c : Fin n → R), a ^ k = ∑ i, c i * x i) ↔
      a ∈ (Ideal.span (range x)).radical := by
  simp only [Ideal.mem_radical_iff, Ideal.mem_span_range_iff_exists_fun, eq_comm]

private theorem power_span_singleton (a b : R) :
    (∃ (k : ℕ) (d : R), a ^ k = d * b) ↔
      a ∈ (Ideal.span ({b} : Set R)).radical := by
  simp only [Ideal.mem_radical_iff, Ideal.mem_span_singleton', eq_comm]

private theorem power_span_iff_zeroLocus {n : ℕ} (x : Fin n → R) (a : R) :
    (∃ (k : ℕ) (c : Fin n → R), a ^ k = ∑ i, c i * x i) ↔
      zeroLocus (range x) ⊆ zeroLocus {a} := by
  rw [power_span, subset_zeroLocus_iff_subset_vanishingIdeal, singleton_subset_iff,
    ← zeroLocus_span (range x), vanishingIdeal_zeroLocus_eq_radical]
  rfl

private theorem power_generation_iff_zeroLocus {n : ℕ} (x : Fin n → R) (b : R) :
    ((∃ (k : ℕ) (c : Fin n → R), b ^ k = ∑ i, c i * x i) ∧
      (∀ i, ∃ (k : ℕ) (d : R), x i ^ k = d * b)) ↔
      zeroLocus (range x) = zeroLocus {b} := by
  rw [subset_antisymm_iff, ← power_span_iff_zeroLocus]
  apply and_congr_right
  intro _
  constructor
  · intro h p hp
    rintro _ ⟨i, rfl⟩
    have hi := (zeroLocus_subset_zeroLocus_singleton_iff b (x i)).2
      ((power_span_singleton (x i) b).1 (h i)) hp
    exact singleton_subset_iff.mp hi
  · intro h i
    apply (power_span_singleton (x i) b).2
    apply (zeroLocus_subset_zeroLocus_singleton_iff b (x i)).1
    exact h.trans (zeroLocus_anti_mono (singleton_subset_iff.mpr (mem_range_self i)))

private theorem finite_as_range {S : Type*} (s : Finset S) :
    ∃ (n : ℕ) (x : Fin n → S), range x = (s : Set S) := by
  classical
  let e := Fintype.equivFin ↥s
  refine ⟨_, fun i => (e.symm i).val, ?_⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    exact (e.symm i).property
  · intro ha
    exact ⟨e ⟨a, ha⟩, congrArg Subtype.val (e.symm_apply_apply _)⟩

private theorem reflects_of_homeomorph {f : A →+* B} (hf : IsHomeomorph (comap f)) :
    ReflectsPowerRelations f := by
  intro n a x h
  have hz := (power_span_iff_zeroLocus (f ∘ x) (f a)).1 h
  rw [range_comp, ← image_singleton, ← preimage_comap_zeroLocus,
    ← preimage_comap_zeroLocus] at hz
  apply (power_span_iff_zeroLocus x a).2
  intro p hp
  obtain ⟨q, rfl⟩ := hf.surjective p
  exact hz hp

private theorem generates_of_homeomorph {f : A →+* B} (hf : IsHomeomorph (comap f)) :
    GeneratesPowerRelations f := by
  intro b
  have hc := (isCompact_basicOpen b).image hf.continuous
  have ho := hf.isOpenMap (basicOpen b : Set (PrimeSpectrum B)) isOpen_basicOpen
  obtain ⟨s, hs⟩ := isCompact_isOpen_iff.1 ⟨hc, ho⟩
  obtain ⟨n, x, hx⟩ := finite_as_range s
  refine ⟨n, x, (power_generation_iff_zeroLocus (f ∘ x) b).2 ?_⟩
  have heq := congrArg (fun U => comap f ⁻¹' U) hs
  change comap f ⁻¹' (zeroLocus (s : Set A))ᶜ =
    comap f ⁻¹' (comap f '' (basicOpen b : Set (PrimeSpectrum B))) at heq
  rw [preimage_compl, preimage_comap_zeroLocus, preimage_image_eq _ hf.injective,
    basicOpen_eq_zeroLocus_compl, ← hx, ← range_comp] at heq
  exact compl_injective heq

private theorem surjective_of_reflects {f : A →+* B} (hf : ReflectsPowerRelations f) :
    Function.Surjective (comap f) := by
  intro p
  let : p.asIdeal.IsPrime := p.isPrime
  have hcontract : (p.asIdeal.map f).comap f ≤ p.asIdeal := by
    intro a ha
    change f a ∈ Ideal.span (f '' (p.asIdeal : Set A)) at ha
    obtain ⟨s, hs, has⟩ := Submodule.mem_span_finite_of_mem_span ha
    obtain ⟨n, w, hw⟩ := finite_as_range s
    have hmem (i : Fin n) : w i ∈ f '' (p.asIdeal : Set A) :=
      hs (hw ▸ mem_range_self i)
    choose x hx he using hmem
    have hcomp : f ∘ x = w := funext he
    rw [← hw, ← hcomp] at has
    have hrad : f a ∈ (Ideal.span (range (f ∘ x))).radical := Ideal.le_radical has
    have hrel := hf n a x ((power_span (f ∘ x) (f a)).2 hrad)
    have hxle : Ideal.span (range x) ≤ p.asIdeal := Ideal.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact hx i)
    exact (p.isPrime.radical_le_iff.mpr hxle) ((power_span x a).1 hrel)
  obtain ⟨Q, hQ, hP, hle⟩ :=
    Ideal.exists_ideal_comap_le_prime p.asIdeal (p.asIdeal.map f) hcontract
  refine ⟨⟨Q, hP⟩, ?_⟩
  apply PrimeSpectrum.ext
  exact le_antisymm hle (Ideal.map_le_iff_le_comap.mp hQ)

private theorem inducing_of_generates {f : A →+* B} (hf : GeneratesPowerRelations f) :
    IsInducing (comap f) := by
  classical
  have hpull (s : Set B) : ∃ t : Set A, comap f ⁻¹' zeroLocus t = zeroLocus s := by
    have hex (b : s) : ∃ (n : ℕ) (x : Fin n → A),
        zeroLocus (f '' range x) = zeroLocus {(b : B)} := by
      obtain ⟨n, x, hx⟩ := hf b
      refine ⟨n, x, ?_⟩
      rw [← range_comp]
      exact (power_generation_iff_zeroLocus (f ∘ x) (b : B)).1 hx
    choose n x hx using hex
    refine ⟨⋃ b : s, range (x b), ?_⟩
    rw [preimage_comap_zeroLocus, image_iUnion, zeroLocus_iUnion]
    simp_rw [hx]
    ext p
    simp only [mem_iInter, mem_zeroLocus, singleton_subset_iff]
    exact ⟨fun h b hb => h ⟨b, hb⟩, fun h b => h b.property⟩
  refine ⟨TopologicalSpace.ext_isClosed fun C => ?_⟩
  rw [isClosed_induced_iff]
  constructor
  · intro hC
    obtain ⟨s, rfl⟩ := (isClosed_iff_zeroLocus C).mp hC
    obtain ⟨t, ht⟩ := hpull s
    exact ⟨zeroLocus t, isClosed_zeroLocus t, ht⟩
  · rintro ⟨C', hC', rfl⟩
    exact hC'.preimage (continuous_comap f)

end OMA.S_mo_414766

open OMA.S_mo_414766

theorem OMA.solution : type_of% @OMA.S_mo_414766.main := by
  intro A B _ _ f
  constructor
  · intro h
    exact ⟨reflects_of_homeomorph h, generates_of_homeomorph h⟩
  · rintro ⟨hr, hg⟩
    have hi := inducing_of_generates hg
    exact isHomeomorph_iff_isEmbedding_surjective.2
      ⟨⟨hi, hi.injective⟩, surjective_of_reflects hr⟩
