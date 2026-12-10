import OMAStatements.S_mo_360141

open OMA.S_mo_360141

open Polynomial

namespace OMA.P_mo_360141

theorem clear (R : Type) [CommRing R] [IsDomain R] (c : (FractionRing R)[X]) :
    ∃ b : R, b ≠ 0 ∧ ∃ q : R[X],
      C (algebraMap R (FractionRing R) b) * c = q.map (algebraMap R (FractionRing R)) := by
  obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) c
  refine ⟨b, nonZeroDivisors.ne_zero hb,
    IsLocalization.integerNormalization (nonZeroDivisors R) c, ?_⟩
  rw [hq, ← algebraMap_smul (FractionRing R) b c, smul_eq_C_mul]

theorem key (R : Type) [CommRing R] [IsDomain R] (P : Ideal R[X]) (z : (FractionRing R)[X])
    (hz : z ∈ Ideal.map (mapRingHom (algebraMap R (FractionRing R))) P) :
    ∃ a : R, a ≠ 0 ∧ ∃ p ∈ P,
      C (algebraMap R (FractionRing R) a) * z = p.map (algebraMap R (FractionRing R)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    exact ⟨1, one_ne_zero, p, hp, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, P.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a1, ha1, p1, hp1, e1⟩ := hx
    obtain ⟨a2, ha2, p2, hp2, e2⟩ := hy
    refine ⟨a1 * a2, mul_ne_zero ha1 ha2, C a2 * p1 + C a1 * p2,
      P.add_mem (P.mul_mem_left _ hp1) (P.mul_mem_left _ hp2), ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, map_mul, ← e1, ← e2]
    ring
  | smul c x _ hx =>
    obtain ⟨a, ha, p, hp, e⟩ := hx
    obtain ⟨b, hb, q, eq⟩ := clear R c
    refine ⟨b * a, mul_ne_zero hb ha, q * p, P.mul_mem_left _ hp, ?_⟩
    simp only [smul_eq_mul, Polynomial.map_mul, ← e, ← eq, map_mul]
    ring

end OMA.P_mo_360141

theorem OMA.solution : type_of% @OMA.S_mo_360141.main := by
  intro R _ _ P f hP hmap
  set ι := algebraMap R (FractionRing R) with hι
  have inj : Function.Injective (Polynomial.map ι : R[X] → (FractionRing R)[X]) :=
    Polynomial.map_injective ι (IsFractionRing.injective R (FractionRing R))
  have hunit : ∀ a : R, a ≠ 0 → IsUnit (C (ι a)) := fun a ha =>
    isUnit_C.mpr (IsUnit.mk0 _ (by
      rw [hι, ne_eq, IsFractionRing.to_map_eq_zero_iff]; exact ha))
  -- (A)
  have hA : ∀ g : R[X], g.map ι ∈ Ideal.span {f.map ι} → ∃ a : R, a ≠ 0 ∧ C a * g ∈ P := by
    intro g hg
    rw [← hmap] at hg
    obtain ⟨a, ha, p, hp, e⟩ := OMA.P_mo_360141.key R P _ hg
    refine ⟨a, ha, ?_⟩
    have : (C a * g).map ι = p.map ι := by
      rw [Polynomial.map_mul, map_C]; exact e
    rw [inj this]; exact hp
  -- (B)
  have hB : ∀ g : R[X], ∀ a : R, a ≠ 0 → C a * g ∈ P → g.map ι ∈ Ideal.span {f.map ι} := by
    intro g a ha h
    rw [← hmap]
    have h2 := Ideal.mem_map_of_mem (mapRingHom ι) h
    rw [coe_mapRingHom, Polynomial.map_mul, map_C] at h2
    exact (Ideal.unit_mul_mem_iff_mem _ (hunit a ha)).mp h2
  -- (C)
  have hC : ∀ g : R[X], g.map ι ∈ Ideal.span {f.map ι} ↔
      ∃ b : R, b ≠ 0 ∧ C b * g ∈ Ideal.span {f} := by
    intro g
    constructor
    · intro hg
      obtain ⟨h, eh⟩ := Ideal.mem_span_singleton'.mp hg
      obtain ⟨b, hb, q, eq⟩ := OMA.P_mo_360141.clear R h
      refine ⟨b, hb, Ideal.mem_span_singleton'.mpr ⟨q, inj ?_⟩⟩
      rw [Polynomial.map_mul, Polynomial.map_mul, map_C, ← eq, ← eh]
      ring
    · rintro ⟨b, hb, hbg⟩
      obtain ⟨k, ek⟩ := Ideal.mem_span_singleton'.mp hbg
      have h2 : C (ι b) * g.map ι ∈ Ideal.span {f.map ι} := by
        apply Ideal.mem_span_singleton'.mpr
        refine ⟨k.map ι, ?_⟩
        rw [← Polynomial.map_mul, ek, Polynomial.map_mul, map_C]
      exact (Ideal.unit_mul_mem_iff_mem _ (hunit b hb)).mp h2
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [← hC]
    constructor
    · rintro ⟨a, ha, h⟩; exact hB g a ha h
    · exact hA g
  · exact hA f (Ideal.subset_span rfl)
  · intro hprime
    ext g
    rw [Ideal.mem_comap, coe_mapRingHom]
    constructor
    · intro hg
      exact hB g 1 one_ne_zero (by simpa using hg)
    · intro hg
      obtain ⟨a, ha, h⟩ := hA g hg
      rcases hprime.mem_or_mem h with h1 | h1
      · exfalso
        have : a ∈ Ideal.comap C P := h1
        rw [hP, Ideal.mem_bot] at this
        exact ha this
      · exact h1
