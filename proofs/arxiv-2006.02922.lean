import OMAStatements.S_arxiv_2006_02922
import Mathlib

open OMA.S_arxiv_2006_02922 Polynomial

namespace OMA.X_arxiv_2006_02922

theorem three_eq : (3 : Plane) = 0 := by
  exact_mod_cast CharP.cast_eq_zero Plane 3

theorem orbit_shift : orbit.comp shift = orbit := by
  simp only [orbit, shift, sub_comp, pow_comp, mul_comp, X_comp, C_comp, map_pow]
  linear_combination (X ^ 2 * C (X : Coeff) + X * C (X : Coeff) ^ 2) * three_eq

theorem orbit_monic : orbit.Monic := by
  unfold orbit
  exact monic_X_pow_sub ((degree_C_mul_X_le _).trans_lt (WithBot.coe_lt_coe.mpr (by norm_num)))

theorem orbit_natDegree : orbit.natDegree = 3 := by
  unfold orbit
  rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp

theorem shift_natDegree : shift.natDegree = 1 := by
  unfold shift; exact natDegree_X_add_C _

theorem small (r : Plane) (hr : r.natDegree < 3) (hinv : r.comp shift = r) :
    r = C (r.coeff 0) := by
  set a0 := r.coeff 0
  set a1 := r.coeff 1
  set a2 := r.coeff 2
  have e : r = C a0 + C a1 * X + C a2 * X ^ 2 := by
    refine Polynomial.ext fun n => ?_
    simp only [coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | n
    · simp [a0]
    · simp [a1]
    · simp [a2]
    · simp only [show n + 1 + 1 + 1 ≠ 0 by omega, show n + 1 + 1 + 1 ≠ 1 by omega,
        show n + 1 + 1 + 1 ≠ 2 by omega, if_false, add_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : r.comp shift = C a0 + C a1 * (X + C X) + C a2 * (X + C X) ^ 2 := by
    rw [e]; simp [shift]
  rw [h2] at hinv
  have hd : C (a2 * 2 * X) * X + C (a1 * X + a2 * X ^ 2) = 0 := by
    have : (2 : Plane) = C 2 := (map_ofNat C 2).symm
    rw [map_mul, map_mul, map_add, map_mul, map_mul, map_pow, ← this]
    linear_combination hinv + e
  have c1 := congrArg (coeff · 1) hd
  have c0 := congrArg (coeff · 0) hd
  simp only [coeff_add, coeff_C_mul_X, coeff_C, coeff_zero, if_true, one_ne_zero, if_false,
    add_zero, zero_add, zero_ne_one] at c1 c0
  have hX : (X : Coeff) ≠ 0 := X_ne_zero
  have h2ne : (2 : Coeff) ≠ 0 := by
    rw [show (2 : Coeff) = C 2 from (map_ofNat C 2).symm]
    exact C_ne_zero.mpr (by decide)
  have ha2 : a2 = 0 := by
    rcases mul_eq_zero.mp c1 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h h2ne
    · exact absurd h hX
  rw [ha2, zero_mul, add_zero] at c0
  have ha1 : a1 = 0 := (mul_eq_zero.mp c0).resolve_right hX
  rw [e, ha1, ha2]; simp

theorem shift_eq (p : Plane) : p.comp shift = taylor (X : Coeff) p := by
  rw [taylor_apply]; rfl

theorem degree_shift (p : Plane) : (p.comp shift).degree = p.degree := by
  by_cases h : p = 0
  · subst h; simp
  · have h' : p.comp shift ≠ 0 := by rw [shift_eq]; exact (taylor_eq_zero _ _).not.mpr h
    rw [degree_eq_natDegree h, degree_eq_natDegree h', shift_eq, natDegree_taylor]

theorem split_inv (p : Plane) (hp : p.comp shift = p) :
    (p /ₘ orbit).comp shift = p /ₘ orbit ∧ (p %ₘ orbit).comp shift = p %ₘ orbit := by
  have h := modByMonic_add_div p orbit
  have h' : (p %ₘ orbit).comp shift + orbit * (p /ₘ orbit).comp shift = p := by
    conv_rhs => rw [← hp, ← h]
    rw [add_comp, mul_comp, orbit_shift]
  have hdeg : ((p %ₘ orbit).comp shift).degree < orbit.degree := by
    rw [degree_shift]; exact degree_modByMonic_lt _ orbit_monic
  obtain ⟨h1, h2⟩ := div_modByMonic_unique _ _ orbit_monic ⟨h', hdeg⟩
  exact ⟨h1.symm, h2.symm⟩

theorem inv_form (n : ℕ) : ∀ p : Plane, p.natDegree = n → p.comp shift = p →
    ∃ q : Plane, p = q.comp orbit := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hn hp
  obtain ⟨hq, hr⟩ := split_inv p hp
  have horb1 : orbit ≠ 1 := by
    intro h; have := orbit_natDegree; rw [h, natDegree_one] at this; omega
  have hrdeg : (p %ₘ orbit).natDegree < 3 := by
    have := natDegree_modByMonic_lt p orbit_monic horb1; rwa [orbit_natDegree] at this
  obtain ⟨a, ha⟩ : ∃ a, p %ₘ orbit = C a := ⟨_, small _ hrdeg hr⟩
  have h := modByMonic_add_div p orbit
  rw [ha] at h
  by_cases hq0 : p /ₘ orbit = 0
  · refine ⟨C a, ?_⟩
    rw [hq0, mul_zero, add_zero] at h
    rw [← h, C_comp]
  · have hdeg : ¬ p.degree < orbit.degree := fun hlt => hq0 ((divByMonic_eq_zero_iff orbit_monic).mpr hlt)
    have hn3 : 3 ≤ n := by
      rw [← hn]
      by_contra hc
      apply hdeg
      rw [degree_eq_natDegree orbit_monic.ne_zero, orbit_natDegree]
      exact (degree_le_natDegree).trans_lt (by exact_mod_cast (show p.natDegree < 3 by omega))
    have hqn : (p /ₘ orbit).natDegree < n := by
      rw [natDegree_divByMonic _ orbit_monic, orbit_natDegree, hn]; omega
    obtain ⟨q', hq'⟩ := ih _ hqn _ rfl hq
    refine ⟨C a + X * q', ?_⟩
    rw [add_comp, C_comp, mul_comp, X_comp, ← hq', h]

theorem part1 (p : Plane) : p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit := by
  constructor
  · exact inv_form _ p rfl
  · rintro ⟨q, rfl⟩
    rw [comp_assoc, orbit_shift]

end OMA.X_arxiv_2006_02922

open OMA.X_arxiv_2006_02922 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := by
  refine ⟨part1, fun p => ?_⟩
  constructor
  · intro h
    have h1 : p.fst.comp shift = p.fst := congrArg TrivSqZeroExt.fst h
    have h2 : p.snd.comp shift = p.snd := congrArg TrivSqZeroExt.snd h
    obtain ⟨q, hq⟩ := (part1 _).mp h1
    obtain ⟨r, hr⟩ := (part1 _).mp h2
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    apply TrivSqZeroExt.ext
    · exact (part1 _).mpr ⟨q, rfl⟩
    · exact (part1 _).mpr ⟨r, rfl⟩
