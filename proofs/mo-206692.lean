import OMAStatements.S_mo_206692
import Mathlib

open scoped nonZeroDivisors

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by
  classical
  intro A F _ _ _ _ _ s hs hm
  let S : Submonoid A := {
    carrier := {b | ∀ m ∈ s, b ∉ m}
    one_mem' := by
      intro m h hm1
      exact (hm m h).ne_top (m.eq_top_of_isUnit_mem hm1 isUnit_one)
    mul_mem' := by
      intro a b ha hb m h hab
      exact ((hm m h).isPrime.mem_or_mem hab).elim (ha m h) (hb m h) }
  have hn (b : S) : (b : A) ≠ 0 := by
    obtain ⟨m, hms⟩ := hs
    intro h
    exact b.property m hms (h ▸ m.zero_mem)
  have hS : S ≤ nonZeroDivisors A := by
    intro b hb
    exact mem_nonZeroDivisors_of_ne_zero (hn ⟨b, hb⟩)
  let L := Localization S
  have hu : ∀ y : S, IsUnit ((Algebra.ofId A F) y) := by
    intro y
    apply isUnit_iff_ne_zero.mpr
    exact fun h => hn y (IsFractionRing.injective A F (by simpa using h))
  let f : L →ₐ[A] F := IsLocalization.liftAlgHom hu
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift hu : L →+* F)
    apply (IsLocalization.lift_injective_iff hu).2
    intro x y
    exact ⟨fun h => congrArg (algebraMap A F) (IsLocalization.injective L hS h),
      fun h => congrArg (algebraMap A L) (IsFractionRing.injective A F h)⟩
  let R : Subalgebra A F := f.range
  let g : L ≃ₐ[A] R := AlgEquiv.ofInjective f hf
  letI : IsLocalization S R := IsLocalization.isLocalization_of_algEquiv S g
  let e : s → Ideal R := fun i => Ideal.map (algebraMap A R) i.val
  have hd (i : s) : Disjoint (S : Set A) (i.val : Set A) := by
    exact Set.disjoint_left.mpr (fun _ hb hi => hb i.val i.property hi)
  have hcomap (i : s) : Ideal.comap (algebraMap A R) (e i) = i.val :=
    IsLocalization.comap_map_of_isPrime_disjoint S R (hm i i.property).isPrime (hd i)
  have hproper (i : s) : e i ≠ ⊤ :=
    (IsLocalization.isPrime_of_isPrime_disjoint S R i.val (hm i i.property).isPrime (hd i)).ne_top
  have hmax (i : s) : (e i).IsMaximal := by
    obtain ⟨M, hM, hiM⟩ := Ideal.exists_le_maximal (e i) (hproper i)
    have hc : i.val ≤ Ideal.comap (algebraMap A R) M := by
      rw [← hcomap i]
      exact Ideal.comap_mono hiM
    have hct : Ideal.comap (algebraMap A R) M ≠ ⊤ :=
      Ideal.comap_ne_top _ hM.ne_top
    have heq := (hm i i.property).eq_of_le hct hc
    have heM : e i = M := by
      change Ideal.map (algebraMap A R) i.val = M
      rw [heq]
      exact IsLocalization.map_comap S R M
    rwa [heM]
  refine ⟨R, e, ?_, ?_, ?_, hcomap⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S (⟨x, hx⟩ : R)
      refine ⟨a, b, b.property, ?_⟩
      have hb : algebraMap A F (b : A) ≠ 0 :=
        fun h => hn b (IsFractionRing.injective A F (by simpa using h))
      apply (eq_div_iff hb).2
      exact congrArg (fun z : R => (z : F)) hab
    · rintro ⟨a, b, hb, rfl⟩
      let z := IsLocalization.mk' R a (⟨b, hb⟩ : S)
      have hb0 : algebraMap A F b ≠ 0 :=
        fun h => hn ⟨b, hb⟩ (IsFractionRing.injective A F (by simpa using h))
      have hz : (z : F) = algebraMap A F a / algebraMap A F b := by
        apply (eq_div_iff hb0).2
        exact congrArg (fun z : R => (z : F)) (IsLocalization.mk'_spec R a (⟨b, hb⟩ : S))
      rw [← hz]
      exact z.property
  · intro i j h
    exact Subtype.ext ((hcomap i).symm.trans ((congrArg (Ideal.comap (algebraMap A R)) h).trans (hcomap j)))
  · intro M
    constructor
    · intro hM
      have hdM := (IsLocalization.disjoint_under_iff S R M).2 hM.ne_top
      have hsub : (Ideal.comap (algebraMap A R) M : Set A) ⊆ ⋃ m ∈ (s : Set (Ideal A)), (m : Set A) := by
        intro b hb
        by_contra h
        have hbS : b ∈ S := by
          intro m hms hbm
          exact h (Set.mem_iUnion₂.mpr ⟨m, hms, hbm⟩)
        exact Set.disjoint_left.mp hdM hbS hb
      obtain ⟨m, hms, hle⟩ := (Ideal.subset_union_prime (⊥ : Ideal A) ⊥ (fun m h _ _ => (hm m h).isPrime)).1 hsub
      refine ⟨⟨m, hms⟩, ?_⟩
      apply Eq.symm
      apply hM.eq_of_le (hproper ⟨m, hms⟩)
      rw [← IsLocalization.map_comap S R M]
      exact Ideal.map_mono hle
    · rintro ⟨i, rfl⟩
      exact hmax i
