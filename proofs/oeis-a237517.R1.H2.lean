import OMAReductions.R_oeis_a237517_R1

/-!
Wall's prime-power period lifting under the strict first lift.
The Fibonacci matrix test follows @perturbedmuffin's parent reduction.
-/

namespace A237517.Wall

open Finset Matrix OMA.S_oeis_a237517
open scoped BigOperators Matrix

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev IntMat := Mat ℤ

private def fibMatrix (R : Type*) [Semiring R] : Mat R := !![1, 1; 1, 0]

private def reduce (m : ℕ) : IntMat →+* Mat (ZMod m) :=
  (Int.castRingHom (ZMod m)).mapMatrix

private theorem reduce_fibMatrix (m : ℕ) : reduce m (fibMatrix ℤ) = fibMatrix (ZMod m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [reduce, fibMatrix]

private theorem reduce_modulus (m : ℕ) : reduce m (m : IntMat) = 0 := by
  rw [map_natCast]
  simpa only [map_natCast, map_zero] using
    congrArg (Matrix.scalar (Fin 2)) (ZMod.natCast_self m)

private theorem natScale_mul (m : ℕ) (B : IntMat) :
    (m : IntMat) * B = (m : ℤ) • B := by
  rw [Matrix.smul_eq_diagonal_mul, ← Matrix.scalar_apply, map_natCast]

private theorem intScale_pow_apply (p s : ℕ) (B : IntMat) (i j : Fin 2) :
    (((p : IntMat) ^ s) * B) i j = (p : ℤ) ^ s * B i j := by
  rw [← Nat.cast_pow, natScale_mul, Matrix.smul_apply]
  change ((p ^ s : ℕ) : ℤ) * B i j = _
  rw [Nat.cast_pow]

private theorem reduce_zero_iff (m : ℕ) (A : IntMat) :
    reduce m A = 0 ↔ ∃ B : IntMat, A = (m : IntMat) * B := by
  constructor
  · intro hm
    classical
    have hdiv (i j : Fin 2) : (m : ℤ) ∣ A i j := by
      have h := congrFun (congrFun hm i) j
      have hz : (0 : ZMod m) = (A i j : ZMod m) := h.symm
      have hzero : ((0 : ℤ) : ZMod m) = 0 := Int.cast_zero
      simpa only [sub_zero] using
        (ZMod.intCast_eq_intCast_iff_dvd_sub 0 (A i j) m).mp (hzero.trans hz)
    let B : IntMat := Matrix.of fun i j => (hdiv i j).choose
    refine ⟨B, ?_⟩
    rw [natScale_mul]
    ext i j
    rw [Matrix.smul_apply]
    exact (hdiv i j).choose_spec
  · rintro ⟨B, rfl⟩
    rw [map_mul, reduce_modulus, zero_mul]

private theorem reduce_one_iff (m : ℕ) (A : IntMat) :
    reduce m A = 1 ↔ ∃ B : IntMat, A = 1 + (m : IntMat) * B := by
  constructor
  · intro hm
    have hzero : reduce m (A - 1) = 0 := by rw [map_sub, hm, map_one, sub_self]
    obtain ⟨B, hB⟩ := (reduce_zero_iff m _).mp hzero
    refine ⟨B, ?_⟩
    rw [← hB]
    abel
  · rintro ⟨B, rfl⟩
    rw [map_add, map_one, map_mul, reduce_modulus, zero_mul, add_zero]

private theorem fibMatrix_pow (m k : ℕ) : (fibMatrix (ZMod m)) ^ k =
    !![(Nat.fib (k + 1) : ZMod m), (Nat.fib k : ZMod m);
      (Nat.fib k : ZMod m), (Nat.fib (k + 1) : ZMod m) - (Nat.fib k : ZMod m)] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, fibMatrix, Nat.fib_add_two, Nat.cast_add] <;> ring

private theorem fibMatrix_period_iff (m k : ℕ) :
    (fibMatrix (ZMod m)) ^ k = 1 ↔ Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
  rw [fibMatrix_pow]
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_one]
  constructor
  · intro h
    have h₀ := congrFun (congrFun h (0 : Fin 2)) (1 : Fin 2)
    have h₁ := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
    simpa [Matrix.one_apply] using And.intro h₀ h₁
  · rintro ⟨h₀, h₁⟩
    rw [h₀, h₁]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem pisano_eq_order (m : ℕ) (hm : 0 < m) :
    ∃ U : GL (Fin 2) (ZMod m), (↑U : Mat (ZMod m)) = fibMatrix (ZMod m) ∧
      pisano m = orderOf U := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let U := Matrix.GeneralLinearGroup.mk'' (fibMatrix (ZMod m))
    (by simp [fibMatrix, Matrix.det_fin_two])
  have hU (k : ℕ) : U ^ k = 1 ↔
      Nat.fib k ≡ 0 [MOD m] ∧ Nat.fib (k + 1) ≡ 1 [MOD m] := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact fibMatrix_period_iff m k
  refine ⟨U, rfl, ?_⟩
  have hmem : orderOf U ∈ {k : ℕ | 0 < k ∧ Nat.fib k ≡ 0 [MOD m] ∧
      Nat.fib (k + 1) ≡ 1 [MOD m]} :=
    ⟨orderOf_pos U, (hU _).mp (pow_orderOf_eq_one U)⟩
  apply le_antisymm (Nat.sInf_le hmem)
  have hleast := Nat.sInf_mem ⟨orderOf U, hmem⟩
  exact Nat.le_of_dvd hleast.1 (orderOf_dvd_iff_pow_eq_one.mpr ((hU _).mpr hleast.2))

private theorem pisano_pos {m : ℕ} (hm : 0 < m) : 0 < pisano m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  obtain ⟨U, _, hU⟩ := pisano_eq_order m hm
  rw [hU]
  exact orderOf_pos U

private theorem pisano_dvd_pow_eq_one {m : ℕ} (hm : 0 < m) (k : ℕ) :
    pisano m ∣ k ↔ reduce m ((fibMatrix ℤ) ^ k) = 1 := by
  obtain ⟨U, hU, horder⟩ := pisano_eq_order m hm
  rw [map_pow, reduce_fibMatrix, ← hU, horder, orderOf_dvd_iff_pow_eq_one,
    Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

private theorem pisano_dvd_of_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    pisano m ∣ pisano n := by
  have hnperiod := (pisano_dvd_pow_eq_one hn _).mp dvd_rfl
  rw [map_pow, reduce_fibMatrix, fibMatrix_period_iff] at hnperiod
  apply (pisano_dvd_pow_eq_one hm _).mpr
  rw [map_pow, reduce_fibMatrix, fibMatrix_period_iff]
  exact ⟨hnperiod.1.of_dvd h, hnperiod.2.of_dvd h⟩

private theorem pisano_two : pisano 2 = 3 := by
  have h : pisano 2 ∣ 3 := (pisano_dvd_pow_eq_one (by decide) _).mpr (by decide)
  rcases (Nat.dvd_prime Nat.prime_three).mp h with h | h
  · have hQ := (pisano_dvd_pow_eq_one (by decide : 0 < (2 : ℕ)) 1).mp (by simp [h])
    exact ((by decide : reduce 2 ((fibMatrix ℤ) ^ 1) ≠ 1) hQ).elim
  · exact h

private theorem level_reduces (p s : ℕ) {A C : IntMat}
    (he : A = 1 + (p : IntMat) ^ s * C) : reduce (p ^ s) A = 1 := by
  rw [he, ← Nat.cast_pow]
  exact (reduce_one_iff _ _).mpr ⟨C, rfl⟩

private theorem exact_level_reduction (p s : ℕ) (hp : 0 < p) {A C : IntMat}
    (he : A = 1 + (p : IntMat) ^ s * C) (hC : reduce p C ≠ 0) :
    reduce (p ^ (s + 1)) A ≠ 1 := by
  intro hn
  obtain ⟨D, hD⟩ := (reduce_one_iff _ _).mp hn
  have hscaled : (p : IntMat) ^ s * C = (p : IntMat) ^ (s + 1) * D := by
    rw [he, Nat.cast_pow] at hD
    exact add_left_cancel hD
  have hC' : C = (p : IntMat) * D := by
    ext i j
    have hij := congrFun (congrFun hscaled i) j
    rw [intScale_pow_apply, intScale_pow_apply, pow_succ, mul_assoc] at hij
    have hm : (p : ℤ) ^ s ≠ 0 := by positivity
    rw [natScale_mul, Matrix.smul_apply]
    exact mul_left_cancel₀ hm hij
  exact hC ((reduce_zero_iff _ _).mpr ⟨D, hC'⟩)

private theorem sq_zero_pow {R : Type*} [MonoidWithZero R] {x : R}
    (hx : x ^ 2 = 0) {k : ℕ} (hk : 2 ≤ k) : x ^ k = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hx, zero_mul]

private theorem add_one_pow_of_sq_zero {R : Type*} [Ring R] {x : R}
    (hx : x ^ 2 = 0) (k : ℕ) : (1 + x) ^ k = 1 + (k : R) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      (1 + (k : R) * x) * (1 + x) =
          1 + ((k : R) + 1) * x + (k : R) * x ^ 2 := by noncomm_ring
      _ = 1 + ((k : R) + 1) * x := by rw [hx, mul_zero, add_zero]

-- The matrix geometric sum is congruent to the scalar p modulo p².
private theorem reduce_geometric_sum (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s)
    (hguard : p ≠ 2 ∨ 2 ≤ s) (C : IntMat) :
    reduce (p ^ 2) (∑ i ∈ range p, (1 + (p : IntMat) ^ s * C) ^ i) =
      (p : Mat (ZMod (p ^ 2))) := by
  let R := Mat (ZMod (p ^ 2))
  let Y : R := reduce (p ^ 2) C
  let X : R := (p : R) ^ s * Y
  have hp2nil : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    simpa only [map_natCast] using reduce_modulus (p ^ 2)
  have hsq : X ^ 2 = 0 := by
    change ((p : R) ^ s * Y) ^ 2 = 0
    rw [((Nat.cast_commute p Y).pow_left s).mul_pow, ← pow_mul,
      sq_zero_pow hp2nil (show 2 ≤ s * 2 by omega), zero_mul]
  have hmix : ((∑ i ∈ range p, i : ℕ) : R) * X = 0 := by
    rcases hguard with hp_ne_2 | hbig
    · have hdiv : p ∣ (∑ i ∈ range p, i) * 2 := by
        rw [Finset.sum_range_id_mul_two]
        exact dvd_mul_right p (p - 1)
      have hndiv : ¬ p ∣ 2 := by
        intro h
        have hle := Nat.le_of_dvd (by decide : 0 < 2) h
        exact hp_ne_2 (le_antisymm hle hp.two_le)
      obtain ⟨u, hu⟩ := (hp.dvd_mul.mp hdiv).resolve_right hndiv
      have hpX : (p : R) * X = 0 := by
        change (p : R) * ((p : R) ^ s * Y) = 0
        rw [← mul_assoc, ← pow_succ', sq_zero_pow hp2nil (show 2 ≤ s + 1 by omega),
          zero_mul]
      rw [hu, Nat.cast_mul, (Nat.cast_commute p (u : R)).eq, mul_assoc, hpX, mul_zero]
    · have hX : X = 0 := by
        change (p : R) ^ s * Y = 0
        rw [sq_zero_pow hp2nil hbig, zero_mul]
      rw [hX, mul_zero]
  calc
    reduce (p ^ 2) (∑ i ∈ range p, (1 + (p : IntMat) ^ s * C) ^ i) =
        ∑ i ∈ range p, (1 + X) ^ i := by
      rw [map_sum]
      simp only [map_pow, map_add, map_one, map_mul, map_natCast, X, Y]
    _ = ∑ i ∈ range p, (1 + (i : R) * X) :=
      Finset.sum_congr rfl fun i _ => add_one_pow_of_sq_zero hsq i
    _ = (p : R) + ((∑ i ∈ range p, i : ℕ) : R) * X := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum]
      simp only [Finset.sum_const, Finset.card_range, nsmul_one]
    _ = (p : R) := by rw [hmix, add_zero]

private theorem strict_lift (p s : ℕ) (hp : p.Prime) (hs : 1 ≤ s)
    (hguard : p ≠ 2 ∨ 2 ≤ s) (C : IntMat) :
    ∃ D : IntMat, (1 + (p : IntMat) ^ s * C) ^ p =
      1 + (p : IntMat) ^ (s + 1) * (C + (p : IntMat) * D) := by
  let A : IntMat := 1 + (p : IntMat) ^ s * C
  let S : IntMat := ∑ i ∈ range p, A ^ i
  have hsRed : reduce (p ^ 2) (S - (p : IntMat)) = 0 := by
    rw [map_sub, map_natCast]
    exact sub_eq_zero.mpr (reduce_geometric_sum p s hp hs hguard C)
  obtain ⟨D, hD⟩ := (reduce_zero_iff _ _).mp hsRed
  have hsEq : S = (p : IntMat) + (p : IntMat) ^ 2 * D := by
    rw [Nat.cast_pow] at hD
    rw [← hD]
    abel
  have hgeom : (A - 1) * S = A ^ p - 1 := mul_geom_sum A p
  have hsub : A - 1 = (p : IntMat) ^ s * C := by
    dsimp only [A]
    abel
  rw [hsub, hsEq] at hgeom
  have hc₁ : C * (p : IntMat) = (p : IntMat) * C := (Nat.cast_commute p C).symm.eq
  have hc₂ : C * (p : IntMat) ^ 2 = (p : IntMat) ^ 2 * C :=
    ((Nat.cast_commute p C).symm.pow_right 2).eq
  refine ⟨C * D, ?_⟩
  calc
    A ^ p = 1 + (A ^ p - 1) := by abel
    _ = 1 + ((p : IntMat) ^ s * C) * ((p : IntMat) + (p : IntMat) ^ 2 * D) := by
      rw [hgeom]
    _ = 1 + ((p : IntMat) ^ s * (C * (p : IntMat))) +
          ((p : IntMat) ^ s * (C * (p : IntMat) ^ 2)) * D := by noncomm_ring
    _ = 1 + (p : IntMat) ^ (s + 1) * (C + (p : IntMat) * (C * D)) := by
      rw [hc₁, hc₂, pow_succ (p : IntMat) s]
      noncomm_ring

private theorem base_coefficient (p : ℕ) (hp : p.Prime) (hstrict : pisano (p ^ 2) ≠ pisano p) :
    ∃ C : IntMat, (fibMatrix ℤ) ^ pisano p = 1 + (p : IntMat) * C ∧ reduce p C ≠ 0 := by
  have h := (pisano_dvd_pow_eq_one hp.pos (pisano p)).mp dvd_rfl
  obtain ⟨C, hC⟩ := (reduce_one_iff _ _).mp h
  refine ⟨C, hC, ?_⟩
  intro hn
  obtain ⟨D, hD⟩ := (reduce_zero_iff _ _).mp hn
  have he : (fibMatrix ℤ) ^ pisano p = 1 + (p : IntMat) ^ 2 * D := by
    rw [hC, hD, pow_two, mul_assoc]
  have hforward : pisano (p ^ 2) ∣ pisano p :=
    (pisano_dvd_pow_eq_one (pow_pos hp.pos 2) _).mpr (level_reduces p 2 he)
  have hback : pisano p ∣ pisano (p ^ 2) :=
    pisano_dvd_of_dvd hp.pos (pow_pos hp.pos 2) (dvd_pow_self p (by decide))
  exact hstrict (Nat.dvd_antisymm hforward hback)

private theorem two_coefficient :
    ∃ C : IntMat, (fibMatrix ℤ) ^ 6 = 1 + (2 : IntMat) ^ 2 * C ∧ reduce 2 C ≠ 0 := by
  refine ⟨(fibMatrix ℤ) ^ 3, ?_, ?_⟩ <;> decide

-- Each step preserves the nonzero reduction of the coefficient at the first possible power.
private theorem all_exact_levels (p : ℕ) (hp : p.Prime)
    (hstrict : pisano (p ^ 2) ≠ pisano p) (e : ℕ) :
    ∃ C : IntMat, (fibMatrix ℤ) ^ (pisano p * p ^ e) =
      1 + (p : IntMat) ^ (e + 1) * C ∧ reduce p C ≠ 0 := by
  induction e with
  | zero =>
    simpa only [pow_zero, mul_one, zero_add, pow_one] using base_coefficient p hp hstrict
  | succ e ih =>
    by_cases hspecial : p = 2 ∧ e = 0
    · obtain ⟨hp', he'⟩ := hspecial
      subst p
      subst e
      rw [pisano_two]
      exact two_coefficient
    · obtain ⟨C, hC, hnz⟩ := ih
      have hguard : p ≠ 2 ∨ 2 ≤ e + 1 := by omega
      obtain ⟨D, hD⟩ := strict_lift p (e + 1) hp (by omega) hguard C
      refine ⟨C + (p : IntMat) * D, ?_, ?_⟩
      · rw [pow_succ p e, ← Nat.mul_assoc, pow_mul, hC, hD]
      · rwa [map_add, map_mul, reduce_modulus, zero_mul, add_zero]

theorem wall_lifting : OMA.R_oeis_a237517_R1.H2 := by
  intro p hp hstrict e
  induction e with
  | zero => simp
  | succ e ih =>
    let L := pisano p * p ^ e
    have hL : pisano (p ^ (e + 1)) = L := by simpa [L, Nat.mul_comm] using ih
    have hlow : L ∣ pisano (p ^ (e + 2)) := by
      rw [← hL]
      exact pisano_dvd_of_dvd (pow_pos hp.pos _) (pow_pos hp.pos _)
        (pow_dvd_pow p (by omega))
    have hhigh : pisano (p ^ (e + 2)) ∣ L * p := by
      obtain ⟨D, hD, _⟩ := all_exact_levels p hp hstrict (e + 1)
      apply (pisano_dvd_pow_eq_one (pow_pos hp.pos _) _).mpr
      have hpow : L * p = pisano p * p ^ (e + 1) := by
        rw [pow_succ p e, ← Nat.mul_assoc]
      rw [hpow]
      exact level_reduces p (e + 2) hD
    obtain ⟨u, hu⟩ := hlow
    have hup : u ∣ p := by
      rw [hu] at hhigh
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (pisano_pos hp.pos) (pow_pos hp.pos _)) hhigh
    rcases (Nat.dvd_prime hp).mp hup with h | h
    · have hthat : pisano (p ^ (e + 2)) = L := by simpa only [h, mul_one] using hu
      have hperiod : reduce (p ^ (e + 2)) ((fibMatrix ℤ) ^ L) = 1 :=
        (pisano_dvd_pow_eq_one (pow_pos hp.pos _) _).mp
          (by simpa only [hthat] using (dvd_rfl : L ∣ L))
      obtain ⟨C, hC, hnz⟩ := all_exact_levels p hp hstrict e
      exact (exact_level_reduction p (e + 1) hp.pos hC hnz hperiod).elim
    · calc
        pisano (p ^ (e + 2)) = (pisano p * p ^ e) * p := by simpa only [h, L] using hu
        _ = p ^ (e + 1) * pisano p := by
          rw [pow_succ p e, Nat.mul_comm (p ^ e * p) (pisano p), Nat.mul_assoc]

end A237517.Wall

theorem OMA.solution : OMA.R_oeis_a237517_R1.H2 :=
  A237517.Wall.wall_lifting
