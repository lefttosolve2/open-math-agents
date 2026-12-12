import OMAStatements.S_mo_294743
open Finsupp OMA.S_mo_294743
namespace PathProof

variable {K P R I : Type*} [Field K] [CommRing P] [Algebra K P] [CommRing R] [Algebra K R]

private theorem applyLC (l : P →ₗ[K] R) (c : I → P) (v : I →₀ K) :
    l (linearCombination K c v) = linearCombination K (fun i => l (c i)) v := by
  have e : l.comp (linearCombination K c) = linearCombination K (fun i => l (c i)) := by
    apply Finsupp.lhom_ext
    intro a b
    simp
  exact LinearMap.congr_fun e v

private theorem separate (x : R) (h : ∀ l : R →ₗ[K] K, l x = 0) : x = 0 := by
  let b := Module.Free.chooseBasis K R
  apply b.repr.injective
  ext i
  simpa using h (b.coord i)

private theorem fromEntries (c : I → P) (hc : Function.Surjective (linearCombination K c))
    (l m : P →ₗ[K] R) (e : ∀ i, l (c i) = m (c i)) : l = m := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := hc x
  rw [applyLC, applyLC, funext e]

private theorem multiplicative (c : I → P) (hc : Function.Surjective (linearCombination K c))
    (l : P →ₗ[K] R) (h : ∀ i j, l (c i * c j) = l (c i) * l (c j)) :
    ∀ x y, l (x * y) = l x * l y := by
  have span : ∀ x : P, x ∈ Submodule.span K (Set.range c) := by
    rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top.mpr hc]
    exact fun _ => Submodule.mem_top
  intro x y
  induction span x using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    induction span y using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨j, rfl⟩ := hb
      exact h i j
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add, ha, hb]
    | smul t a _ ha => simp [ha]
  | zero => simp
  | add a b _ _ ha hb => simp [add_mul, ha, hb]
  | smul t a _ ha => simp [ha]

end PathProof

open PathProof

theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c h R _ _
  have lin : ∀ T : D.Entry → R, D.NaturalFamily T ↔
      ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
    intro T
    constructor
    · intro ht
      have kills : ∀ v, linearCombination K c v = 0 → linearCombination K T v = 0 := by
        intro v hv
        apply separate (K := K)
        intro l
        rw [applyLC]
        apply (h.equalOnFamilies v).mp hv
        intro X Y f i j
        rw [← applyLC, ht f i j, map_zero]
      let q := linearCombination K c
      obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr h.finiteExpansion)
      let l := (linearCombination K T).comp s
      have fact : ∀ v, l (q v) = linearCombination K T v := by
        intro v
        change linearCombination K T (s (q v)) = _
        apply sub_eq_zero.mp
        rw [← map_sub]
        apply kills
        change q (s (q v) - v) = 0
        rw [map_sub, sub_eq_zero]
        exact LinearMap.congr_fun hs (q v)
      have he : ∀ i, l (c i) = T i := by
        intro i
        simpa [q] using fact (single i 1)
      refine ⟨l, he, ?_⟩
      intro m hm
      exact fromEntries c h.finiteExpansion m l fun i => (hm i).trans (he i).symm
    · rintro ⟨l, hl, _⟩ X Y f i j
      have hz := (h.equalOnFamilies (D.rel f i j)).mpr (fun _ ht => ht f i j)
      rw [← funext hl, ← applyLC, hz, map_zero]
  have bridge : ∀ T : D.Entry → R, D.Commutes T ↔ D.NaturalFamily T := by
    intro T
    unfold Fibres.Commutes Fibres.NaturalFamily
    simp only [Fibres.rel, map_sub, map_sum, linearCombination_single,
      Algebra.smul_def, sub_eq_zero]
    simp only [mul_comm]
  simp only [bridge]
  refine ⟨lin, ?_⟩
  intro T
  constructor
  · rintro ⟨ht, hu, hm⟩
    obtain ⟨l, hl, uniq⟩ := (lin T).mp ht
    have one : l 1 = 1 := by rw [← h.counit, hl, hu]
    have mul : ∀ a b, l (a * b) = l a * l b := by
      apply multiplicative c h.finiteExpansion
      intro i j
      rw [← h.coproduct, hl, hl, hl, hm]
    refine ⟨AlgHom.ofLinearMap l one mul, hl, ?_⟩
    intro χ hχ
    apply AlgHom.ext
    intro a
    exact LinearMap.congr_fun (uniq χ.toLinearMap hχ) a
  · rintro ⟨χ, hχ, _⟩
    refine ⟨(lin T).mpr ⟨χ.toLinearMap, hχ, ?_⟩, ?_, ?_⟩
    · intro l hl
      exact fromEntries c h.finiteExpansion l χ.toLinearMap fun i => (hl i).trans (hχ i).symm
    · rw [← hχ, h.counit, map_one]
    · intro i j
      rw [← hχ, h.coproduct, map_mul, hχ, hχ]


