import OMAStatements.S_mo_300238
import Mathlib

-- Disproof against the statement in pull request 127648: p = q = 2, n = 6. By Cayley-Hamilton
-- every integer power of a matrix is a combination of its first six powers, so the products
-- s1 t1 s2 t2 s3 take at most 4^30 values, fewer than the 4^36 matrices.

namespace OMA.S_mo_300238.W
open OMA.S_mo_300238 Polynomial

abbrev R := ZMod (2 * 2)
abbrev M6 := Matrix (Fin 6) (Fin 6) R

instance fact4 : Fact (1 < 2 * 2) := ⟨by norm_num⟩

theorem pow_of_int (a v : M6) (h : IsIntegerPower a v) : ∃ j : ℕ, v = a ^ j := by
  rcases h with ⟨k, hk⟩ | ⟨b, hab, hba, k, hk⟩
  · exact ⟨k, hk⟩
  · let u : M6ˣ := ⟨a, b, hab, hba⟩
    have hpos : 0 < orderOf u := orderOf_pos u
    have hinv : u⁻¹ = u ^ (orderOf u - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    have hb : b = a ^ (orderOf u - 1) := by
      have := congrArg Units.val hinv
      simpa [u] using this
    exact ⟨(orderOf u - 1) * k, by rw [hk, hb, pow_mul]⟩

noncomputable def F (a : M6) (c : Fin 6 → R) : M6 := ∑ i : Fin 6, c i • a ^ (i : ℕ)

theorem pow_mem (a : M6) (j : ℕ) : ∃ c, a ^ j = F a c := by
  set χ := a.charpoly with hχ
  have hmon : χ.Monic := Matrix.charpoly_monic a
  have hdeg : χ.natDegree = 6 := by
    rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  set r := (X ^ j : R[X]) %ₘ χ with hr
  have hsplit := modByMonic_add_div (X ^ j : R[X]) χ
  have h1 : a ^ j = aeval a r := by
    have := congrArg (aeval a) hsplit
    rw [map_add, map_mul, Matrix.aeval_self_charpoly, zero_mul, add_zero, map_pow, aeval_X] at this
    rw [← hr] at this
    exact this.symm
  have hrdeg : r.natDegree < 6 := by
    have hlt := degree_modByMonic_lt (X ^ j : R[X]) hmon
    rw [← hr] at hlt
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0, degree_eq_natDegree hmon.ne_zero, hdeg] at hlt
      exact_mod_cast hlt
  refine ⟨fun i => r.coeff i, ?_⟩
  have hs := as_sum_range' r 6 hrdeg
  rw [h1]
  conv_lhs => rw [hs]
  rw [map_sum, Finset.sum_range (fun x => aeval a (monomial x (r.coeff x)))]
  unfold F
  apply Finset.sum_congr rfl
  intro i _
  rw [aeval_monomial, Algebra.smul_def]

theorem rep_mem (s t x : M6) (h : HasRepresentation s t x) :
    ∃ w : (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R),
      x = F s w.1 * F t w.2.1 * F s w.2.2.1 * F t w.2.2.2.1 * F s w.2.2.2.2 := by
  obtain ⟨s1, t1, s2, t2, s3, h1, h2, h3, h4, h5, rfl⟩ := h
  obtain ⟨j1, rfl⟩ := pow_of_int s s1 h1
  obtain ⟨j2, rfl⟩ := pow_of_int t t1 h2
  obtain ⟨j3, rfl⟩ := pow_of_int s s2 h3
  obtain ⟨j4, rfl⟩ := pow_of_int t t2 h4
  obtain ⟨j5, rfl⟩ := pow_of_int s s3 h5
  obtain ⟨c1, e1⟩ := pow_mem s j1
  obtain ⟨c2, e2⟩ := pow_mem t j2
  obtain ⟨c3, e3⟩ := pow_mem s j3
  obtain ⟨c4, e4⟩ := pow_mem t j4
  obtain ⟨c5, e5⟩ := pow_mem s j5
  exact ⟨(c1, c2, c3, c4, c5), by rw [e1, e2, e3, e4, e5]⟩

theorem disp : ¬ (∀ p q n : ℕ, p.Prime → q.Prime → 0 < n →
      ∃ s t : Matrix (Fin n) (Fin n) (ZMod (p * q)),
        ∀ x, HasRepresentation s t x) := by
  intro h
  obtain ⟨s, t, hst⟩ := h 2 2 6 Nat.prime_two Nat.prime_two (by norm_num)
  classical
  let G : (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R) × (Fin 6 → R) → M6 :=
    fun w => F s w.1 * F t w.2.1 * F s w.2.2.1 * F t w.2.2.2.1 * F s w.2.2.2.2
  have hsurj : Function.Surjective G := by
    intro x
    obtain ⟨w, hw⟩ := rep_mem s t x (hst x)
    exact ⟨w, hw.symm⟩
  have hc := Fintype.card_le_of_surjective G hsurj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  have : Fintype.card M6 = (2 * 2) ^ (6 * 6) := by
    show Fintype.card (Fin 6 → Fin 6 → R) = _
    simp [Fintype.card_fun, ZMod.card]
  rw [this] at hc
  norm_num at hc

end OMA.S_mo_300238.W

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := OMA.S_mo_300238.W.disp
