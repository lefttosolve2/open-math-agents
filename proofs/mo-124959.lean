import OMAStatements.S_mo_124959
import Mathlib

open Polynomial in
theorem OMA.mo124959_ev (x : OMA.S_mo_124959.pullback) (s : ℕ) (hs : 1 ≤ s) :
    (2 : ℤ) ∣ x.val.1.coeff s := by
  have h : Polynomial.map (Int.castRingHom (ZMod 2)) x.val.1 = C x.val.2 := x.prop
  have h2 := congrArg (fun p => Polynomial.coeff p s) h
  simp only [coeff_map, coeff_C, show s ≠ 0 by omega, if_false] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2

open Polynomial in
theorem OMA.mo124959_gen_mem (i : ℕ) :
    ((2 * X ^ i : ℤ[X]), (0 : ZMod 2)) ∈ OMA.S_mo_124959.pullback := by
  show Polynomial.map (Int.castRingHom (ZMod 2)) (2 * X ^ i) = C 0
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_ofNat, show (2 : (ZMod 2)[X]) = 0 from CharTwo.two_eq_zero,
    zero_mul, map_zero]

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro hN
  set R := OMA.S_mo_124959.pullback
  let g : ℕ → R := fun i => ⟨((2 * X ^ i : ℤ[X]), (0 : ZMod 2)), OMA.mo124959_gen_mem i⟩
  let T : ℕ → Ideal R := fun n =>
    { carrier := {x | x.val.2 = 0 ∧ (∀ j, (2 : ℤ) ∣ x.val.1.coeff j) ∧
        ∀ j, n < j → (4 : ℤ) ∣ x.val.1.coeff j}
      add_mem' := by
        rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
        refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
        · show a.val.2 + b.val.2 = 0
          rw [ha1, hb1, add_zero]
        · show (2 : ℤ) ∣ (a.val.1 + b.val.1).coeff j
          rw [coeff_add]; exact dvd_add (ha2 j) (hb2 j)
        · show (4 : ℤ) ∣ (a.val.1 + b.val.1).coeff j
          rw [coeff_add]; exact dvd_add (ha3 j hj) (hb3 j hj)
      zero_mem' := ⟨rfl, fun j => by simp, fun j _ => by simp⟩
      smul_mem' := by
        rintro c x ⟨hx1, hx2, hx3⟩
        refine ⟨?_, fun j => ?_, fun j hj => ?_⟩
        · show c.val.2 * x.val.2 = 0
          rw [hx1, mul_zero]
        · show (2 : ℤ) ∣ (c.val.1 * x.val.1).coeff j
          rw [coeff_mul]
          exact Finset.dvd_sum fun p _ => dvd_mul_of_dvd_right (hx2 p.2) _
        · show (4 : ℤ) ∣ (c.val.1 * x.val.1).coeff j
          rw [coeff_mul]
          refine Finset.dvd_sum fun p hp => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          by_cases ht : n < p.2
          · exact dvd_mul_of_dvd_right (hx3 p.2 ht) _
          · have h1 := OMA.mo124959_ev c p.1 (by omega)
            have h2 := hx2 p.2
            have := mul_dvd_mul h1 h2
            norm_num at this
            exact this }
  let F : ℕ →o Ideal R :=
    ⟨fun n => Ideal.span (g '' {i | i ≤ n}), fun a b hab =>
      Ideal.span_mono (Set.image_mono fun i (hi : i ≤ a) => le_trans hi hab)⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN F
  have hle : F n ≤ T n := by
    show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    refine ⟨rfl, fun j => ?_, fun j hj => ?_⟩
    · show (2 : ℤ) ∣ (2 * X ^ i : ℤ[X]).coeff j
      rw [coeff_ofNat_mul]
      exact dvd_mul_right _ _
    · show (4 : ℤ) ∣ (2 * X ^ i : ℤ[X]).coeff j
      rw [coeff_ofNat_mul, coeff_X_pow, if_neg (by simp only [Set.mem_setOf_eq] at hi; omega)]
      simp
  have hmem : g (n + 1) ∈ F (n + 1) := Ideal.subset_span ⟨n + 1, show n + 1 ≤ n + 1 from le_rfl, rfl⟩
  rw [← hn (n + 1) (by omega)] at hmem
  have := (hle hmem).2.2 (n + 1) (by omega)
  have e : (2 * X ^ (n + 1) : ℤ[X]).coeff (n + 1) = 2 := by
    rw [coeff_ofNat_mul, coeff_X_pow, if_pos rfl, mul_one]
  change (4 : ℤ) ∣ (2 * X ^ (n + 1) : ℤ[X]).coeff (n + 1) at this
  rw [e] at this
  norm_num at this
