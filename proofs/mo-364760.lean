import OMAStatements.S_mo_364760
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_364760 Polynomial

namespace OMA.P_mo_364760

theorem mul_one_coeff {R : Type*} [Semiring R] (p q : R[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ]

theorem specKer (p : Qtu) :
    specFiberProj p = 0 ∧ specFiberNilp p = 0 ↔
      ∃ r : Qtu, InFlatFamily r ∧ p = famT * r := by
  constructor
  · rintro ⟨hp, hn⟩
    have hd : famT ∣ p := (C_dvd_iff_dvd_coeff X p).mpr fun n =>
      X_dvd_iff.mpr (by simpa [specFiberProj, coeff_map] using congrArg (fun q : ℚ[X] => q.coeff n) hp)
    obtain ⟨r, rfl⟩ := hd
    exact ⟨r, by simpa [specFiberNilp, InFlatFamily, famT, coeff_C_mul, coeff_X_mul] using hn, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨by simp [specFiberProj, famT, Polynomial.map_mul],
      by simpa [specFiberNilp, InFlatFamily, famT, coeff_C_mul, coeff_X_mul] using hr⟩

theorem genericFiber (t : ℚ) (ht : t ≠ 0) :
    (∀ q : ℚ[X], ∃ p : Qtu, InFlatFamily p ∧ evalAt t p = q) ∧
    (∀ p : Qtu, InFlatFamily p →
      (evalAt t p = 0 ↔ ∃ r : Qtu, InFlatFamily r ∧ p = (famT - C (C t)) * r)) := by
  constructor
  · intro q
    refine ⟨q.map C + monomial 1 ((X - C t) * C (q.coeff 1 / t)), ?_, ?_⟩
    · simp [InFlatFamily, coeff_map, map_mul, coeff_sub, coeff_C_zero]
      field_simp
      <;> ring
    · ext n
      simp [evalAt, coeff_map, coeff_monomial, apply_ite (evalRingHom t)]
  · intro p hp
    have he : ∀ p : Qtu, evalAt t p = 0 ↔ ∀ n, (p.coeff n).eval t = 0 := fun p => by
      simp [Polynomial.ext_iff, evalAt, coeff_map]
    simp only [he, ← IsRoot.def, ← dvd_iff_isRoot, ← C_dvd_iff_dvd_coeff, map_sub, famT]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, ?_, hr⟩
      simp [hr, InFlatFamily, famT, ← map_sub, coeff_C_mul, coeff_sub, coeff_C_zero,
        map_mul] at hp
      simpa only [InFlatFamily] using hp.resolve_left ht
    · rintro ⟨r, _, hr⟩
      exact ⟨r, hr⟩

theorem lesDims {K X Y : CohomologyPair} (s : CohomologyLES K X Y)
    (hk : IsLengthOneSkyscraper K) : h0 X = h0 Y + 1 ∧ h1 X = h1 Y := by
  obtain ⟨hk0, hk1⟩ := hk
  have hz : ∀ x : K.H1, x = 0 := finrank_zero_iff_forall_zero.mp hk1
  have hd : s.delta = 0 := LinearMap.ext fun v => hz (s.delta v)
  have hi : s.i1 = 0 := LinearMap.ext fun v => by rw [hz v]; simp
  have htop := s.exact_at_HC0
  have hbot := s.exact_at_HX1
  have hmid := s.exact_at_HX0
  unfold IsExactAt at htop hbot hmid
  rw [hd, LinearMap.ker_zero] at htop
  rw [hi, LinearMap.range_zero] at hbot
  have h0i := s.i0.finrank_range_add_finrank_ker
  have h0p := s.p0.finrank_range_add_finrank_ker
  have h1p := s.p1.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot_of_injective s.i0_injective, finrank_bot, add_zero] at h0i
  rw [htop, finrank_top, ← hmid, h0i] at h0p
  rw [LinearMap.range_eq_top_of_surjective _ s.p1_surjective, finrank_top,
    ← hbot, finrank_bot, add_zero] at h1p
  change Module.finrank ℚ K.H0 = 1 at hk0
  exact ⟨by simpa only [h0, hk0] using h0p.symm, h1p.symm⟩

abbrev mkPair (A B : Type) [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B] : CohomologyPair :=
  ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

abbrev Vec (n : ℕ) := Fin n → ℚ

theorem model (Y : CohomologyPair) :
    Nonempty (CohomologyLES (mkPair ℚ (Vec 0)) (mkPair (ℚ × Y.H0) Y.H1) Y) := by
  refine ⟨⟨LinearMap.inl ℚ ℚ Y.H0, LinearMap.snd ℚ ℚ Y.H0, 0, 0, LinearMap.id,
    LinearMap.inl_injective, LinearMap.range_inl _ _ _, ?_, ?_, ?_, fun x => ⟨x, rfl⟩⟩⟩
  · exact (LinearMap.range_eq_top_of_surjective _ LinearMap.snd_surjective).trans
      LinearMap.ker_zero.symm
  · change LinearMap.range (0 : Y.H0 →ₗ[ℚ] Vec 0) = LinearMap.ker (0 : Vec 0 →ₗ[ℚ] Y.H1)
    simp only [LinearMap.range_zero, LinearMap.ker_zero]
    ext x
    have hx : x = 0 := Subsingleton.elim _ _
    simp [hx]
  · exact LinearMap.range_zero.trans LinearMap.ker_id.symm

theorem dims (a b : ℕ) : h0 (mkPair (Vec a) (Vec b)) = a ∧ h1 (mkPair (Vec a) (Vec b)) = b := by
  change Module.finrank ℚ (Fin a → ℚ) = a ∧ Module.finrank ℚ (Fin b → ℚ) = b
  exact ⟨(Module.finrank_pi ℚ).trans (Fintype.card_fin a),
    (Module.finrank_pi ℚ).trans (Fintype.card_fin b)⟩

end OMA.P_mo_364760

open OMA.P_mo_364760

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_364760.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, genericFiber⟩
    all_goals try solve | simp [InFlatFamily, famT, famX, famY, famZ, coeff_C_mul, coeff_one] | (simp only [famT, famX, famY, famZ]; ring)
    · intro p q hp hq
      simp [InFlatFamily, mul_one_coeff] at hp hq ⊢
      simp [hp, hq]
    · intro p q hp hq
      refine ⟨by simpa [InFlatFamily, InCuspidalCubic, specFiberProj, coeff_map] using hp, ?_, specKer p⟩
      unfold InFlatFamily at hp hq
      simp [specFiberProj, specFiberNilp, specialFiberMul, Polynomial.map_mul, coeff_map,
        mul_one_coeff, hp, hq]
    · intro q c hq
      unfold InCuspidalCubic at hq
      exact ⟨q.map C + monomial 1 (C c * X),
        by simp [InFlatFamily, coeff_map, hq],
        by ext n; simp [specFiberProj, coeff_map, coeff_monomial, apply_ite constantCoeff],
        by simp [specFiberNilp, coeff_map, coeff_C_mul]⟩
    all_goals simp [specFiberProj, specFiberNilp, specialFiberMul, famX, famY, famZ,
      Polynomial.map_mul, Polynomial.map_pow, coeff_C_mul, coeff_map]
  · intro K X Y G hs hk hc hg
    have d : ∀ m : ℤ, h0 (X m) = h0 (Y m) + 1 ∧ h1 (X m) = h1 (Y m) :=
      fun m => lesDims (hs m).some (hk m)
    obtain ⟨c0, cp, cn⟩ := hc
    obtain ⟨gp, gn⟩ := hg
    have g0 := gp 0 (by omega)
    have d0 := d 0
    refine ⟨d, by simpa using g0.1, g0.2, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro m
      have hm := d m
      unfold chi
      rcases lt_trichotomy m 0 with hn | rfl | hp
      · obtain ⟨a,b⟩ := cn m (by omega)
        obtain ⟨c,e⟩ := gn m (by omega)
        omega
      · omega
      · obtain ⟨a,b⟩ := cp m (by omega)
        obtain ⟨c,e⟩ := gp m (by omega)
        omega
    · intro m hm
      have := d m
      have := cp m hm
      have := gp m (by omega)
      omega
    · intro m hm
      rcases eq_or_lt_of_le hm with rfl | hn
      · omega
      · have := d m
        have := cn m (by omega)
        have := gn m (by omega)
        omega
  · let Y (m : ℤ) := mkPair (Vec (if m = 0 then 1 else (3 * m).toNat))
        (Vec (if m = 0 then 1 else (-3 * m).toNat))
    let G (m : ℤ) := mkPair (Vec (3 * m + 1).toNat) (Vec (-3 * m - 1).toNat)
    refine ⟨fun _ => mkPair ℚ (Vec 0), fun m => mkPair (ℚ × (Y m).H0) (Y m).H1,
      Y, G, fun m => model (Y m), ?_, ?_, ?_⟩
    · intro m
      change Module.finrank ℚ ℚ = 1 ∧ Module.finrank ℚ (Fin 0 → ℚ) = 0
      exact ⟨CommSemiring.finrank_self ℚ, (dims 0 0).2⟩
    · refine ⟨by simpa [Y] using dims 1 1, ?_, ?_⟩
      · intro m hm
        have h := dims (if m = 0 then 1 else (3 * m).toNat) (if m = 0 then 1 else (-3 * m).toNat)
        simp [show m ≠ 0 by omega, Y] at h ⊢
        omega
      · intro m hm
        have h := dims (if m = 0 then 1 else (3 * m).toNat) (if m = 0 then 1 else (-3 * m).toNat)
        simp [show m ≠ 0 by omega, Y] at h ⊢
        omega
    · constructor <;> intro m hm <;>
        have h := dims (3 * m + 1).toNat (-3 * m - 1).toNat <;> simp [G] <;> omega
