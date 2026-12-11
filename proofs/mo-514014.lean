import OMAStatements.S_mo_514014

namespace OMA.P_mo_514014

open OMA.S_mo_514014

/-! ### Section 1: Basic `Fin` case-splits and `Qi` arithmetic -/

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma fin2_cases {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) :
    ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1

private lemma qi_ext {a b : Qi} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1; subst h2; rfl

private lemma qi_norm_mul (a b : Qi) : (Qi.mul a b).norm = a.norm * b.norm := by
  unfold Qi.mul Qi.norm; ring

private lemma qi_norm_conj (a : Qi) : a.conj.norm = a.norm := by
  unfold Qi.conj Qi.norm; ring

private def qiInv (z : Qi) : Qi := ⟨z.re / z.norm, -z.im / z.norm⟩

private lemma qi_norm_inv {z : Qi} (hn : z.norm ≠ 0) : (qiInv z).norm = 1 / z.norm := by
  have h1 : (qiInv z).norm = (z.re * z.re + -z.im * -z.im) / (z.norm * z.norm) := by
    change z.re / z.norm * (z.re / z.norm) + -z.im / z.norm * (-z.im / z.norm) = _
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
  have h2 : z.re * z.re + -z.im * -z.im = z.norm := by unfold Qi.norm; ring
  rw [h1, h2, div_eq_div_iff (mul_ne_zero hn hn) hn]
  ring

/-! ### Section 2: `isRatInt2` and `isInt2` ($2$-local integrality) -/

private lemma isRatInt2_iff (q : ℚ) :
    isRatInt2 q ↔ ∃ (n : ℤ) (d : ℕ), d % 2 = 1 ∧ q = (n : ℚ) / (d : ℚ) := by
  constructor
  · intro h
    exact ⟨q.num, q.den, h, (Rat.num_div_den q).symm⟩
  · rintro ⟨n, d, hd_odd, hq⟩
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hq_den_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (n : ℚ) / (d : ℚ) := by
      rw [Rat.num_div_den, hq]
    have h2 : (q.num : ℚ) * (d : ℚ) = (n : ℚ) * (q.den : ℚ) :=
      (div_eq_div_iff hq_den_ne hd_ne).mp h1
    have h3 : q.num * (d : ℤ) = n * (q.den : ℤ) := by
      exact_mod_cast h2
    have hdvd_int : (q.den : ℤ) ∣ q.num * (d : ℤ) := ⟨n, by rw [h3]; ring⟩
    have hdvd_nat : q.den ∣ q.num.natAbs * d := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_mul] using this
    have hdvd : q.den ∣ d := q.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    rcases hdvd with ⟨k, hk⟩
    unfold isRatInt2
    have hmod : (q.den * k) % 2 = 1 := by rwa [← hk]
    rw [Nat.mul_mod] at hmod
    have hqd : q.den % 2 = 0 ∨ q.den % 2 = 1 := by omega
    rcases hqd with h0 | h1'
    · rw [h0] at hmod; omega
    · exact h1'

private lemma odd_mul_odd {d1 d2 : ℕ} (h1 : d1 % 2 = 1) (h2 : d2 % 2 = 1) :
    (d1 * d2) % 2 = 1 := by
  rw [Nat.mul_mod, h1, h2]

private lemma isRatInt2_zero : isRatInt2 0 :=
  (isRatInt2_iff 0).mpr ⟨0, 1, by omega, by norm_num⟩

private lemma isRatInt2_one : isRatInt2 1 :=
  (isRatInt2_iff 1).mpr ⟨1, 1, by omega, by norm_num⟩

private lemma isRatInt2_neg {q : ℚ} (hq : isRatInt2 q) : isRatInt2 (-q) := by
  rw [isRatInt2_iff] at hq ⊢
  rcases hq with ⟨n, d, hd, rfl⟩
  exact ⟨-n, d, hd, by push_cast; ring⟩

private lemma isRatInt2_add {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) :
    isRatInt2 (a + b) := by
  rw [isRatInt2_iff] at ha hb ⊢
  rcases ha with ⟨n1, d1, hd1, rfl⟩
  rcases hb with ⟨n2, d2, hd2, rfl⟩
  have h1 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨n1 * d2 + n2 * d1, d1 * d2, odd_mul_odd hd1 hd2, ?_⟩
  rw [div_add_div _ _ h1 h2]
  push_cast; ring

private lemma isRatInt2_sub {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) :
    isRatInt2 (a - b) := by
  rw [sub_eq_add_neg]; exact isRatInt2_add ha (isRatInt2_neg hb)

private lemma isRatInt2_mul {a b : ℚ} (ha : isRatInt2 a) (hb : isRatInt2 b) :
    isRatInt2 (a * b) := by
  rw [isRatInt2_iff] at ha hb ⊢
  rcases ha with ⟨n1, d1, hd1, rfl⟩
  rcases hb with ⟨n2, d2, hd2, rfl⟩
  refine ⟨n1 * n2, d1 * d2, odd_mul_odd hd1 hd2, ?_⟩
  push_cast; ring

private lemma isInt2_zero : isInt2 Qi.zero := ⟨isRatInt2_zero, isRatInt2_zero⟩

private lemma isInt2_one : isInt2 Qi.one := ⟨isRatInt2_one, isRatInt2_zero⟩

private lemma isInt2_neg {z : Qi} (hz : isInt2 z) : isInt2 (Qi.neg z) :=
  ⟨isRatInt2_neg hz.1, isRatInt2_neg hz.2⟩

private lemma isInt2_conj {z : Qi} (hz : isInt2 z) : isInt2 z.conj :=
  ⟨hz.1, isRatInt2_neg hz.2⟩

private lemma isInt2_add {a b : Qi} (ha : isInt2 a) (hb : isInt2 b) :
    isInt2 (Qi.add a b) :=
  ⟨isRatInt2_add ha.1 hb.1, isRatInt2_add ha.2 hb.2⟩

private lemma isInt2_mul {a b : Qi} (ha : isInt2 a) (hb : isInt2 b) :
    isInt2 (Qi.mul a b) :=
  ⟨isRatInt2_sub (isRatInt2_mul ha.1 hb.1) (isRatInt2_mul ha.2 hb.2),
   isRatInt2_add (isRatInt2_mul ha.1 hb.2) (isRatInt2_mul ha.2 hb.1)⟩

private def piInv : Qi := ⟨1 / 2, -1 / 2⟩

private lemma isInt2_mul_piInv_of_norm_even {z : Qi} (hz : isInt2 z)
    (heven : isRatInt2 (z.norm / 2)) : isInt2 (Qi.mul z piInv) := by
  rcases (isRatInt2_iff _).mp hz.1 with ⟨n1, d1, hd1, hre⟩
  rcases (isRatInt2_iff _).mp hz.2 with ⟨n2, d2, hd2, him⟩
  rcases (isRatInt2_iff _).mp heven with ⟨m, e, he, hnorm⟩
  have hd1_ne : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2_ne : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_ne : (2 * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd1_ne)) (pow_ne_zero 2 hd2_ne)
  have hnorm_eq :
      ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2) /
        (2 * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2) = (m : ℚ) / (e : ℚ) := by
    rw [← hnorm]; unfold Qi.norm; rw [hre, him]
    rw [div_eq_div_iff hden_ne (by norm_num : (2 : ℚ) ≠ 0)]
    have hmul :
        ((n1 : ℚ) / (d1 : ℚ) * ((n1 : ℚ) / (d1 : ℚ)) +
          (n2 : ℚ) / (d2 : ℚ) * ((n2 : ℚ) / (d2 : ℚ))) *
          (2 * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2) =
        2 * ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2) := by
      have hsq1 : ((n1 : ℚ) / (d1 : ℚ)) * ((n1 : ℚ) / (d1 : ℚ)) * (d1 : ℚ) ^ 2 = (n1 : ℚ) ^ 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hd1_ne)]
      have hsq2 : ((n2 : ℚ) / (d2 : ℚ)) * ((n2 : ℚ) / (d2 : ℚ)) * (d2 : ℚ) ^ 2 = (n2 : ℚ) ^ 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hd2_ne)]
      calc ((n1 : ℚ) / (d1 : ℚ) * ((n1 : ℚ) / (d1 : ℚ)) +
              (n2 : ℚ) / (d2 : ℚ) * ((n2 : ℚ) / (d2 : ℚ))) *
              (2 * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2)
          = 2 * (((n1 : ℚ) / (d1 : ℚ) * ((n1 : ℚ) / (d1 : ℚ)) * (d1 : ℚ) ^ 2) * (d2 : ℚ) ^ 2 +
                 ((n2 : ℚ) / (d2 : ℚ) * ((n2 : ℚ) / (d2 : ℚ)) * (d2 : ℚ) ^ 2) * (d1 : ℚ) ^ 2) := by ring
        _ = 2 * ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2) := by rw [hsq1, hsq2]
    rw [hmul]; ring
  have hcross_q :
      (e : ℚ) * ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2) =
        2 * (m : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 := by
    have hc := (div_eq_div_iff hden_ne he_ne).mp hnorm_eq
    calc (e : ℚ) * ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2)
        = ((n1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 + (n2 : ℚ) ^ 2 * (d1 : ℚ) ^ 2) * (e : ℚ) := by ring
      _ = (m : ℚ) * (2 * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2) := hc
      _ = 2 * (m : ℚ) * (d1 : ℚ) ^ 2 * (d2 : ℚ) ^ 2 := by ring
  have hcross :
      (e : ℤ) * (n1 ^ 2 * (d2 : ℤ) ^ 2 + n2 ^ 2 * (d1 : ℤ) ^ 2) =
        2 * m * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 := by
    exact_mod_cast hcross_q
  have hd1z : ((d1 : ℤ) % 2) = 1 := by omega
  have hd2z : ((d2 : ℤ) % 2) = 1 := by omega
  have hez : ((e : ℤ) % 2) = 1 := by omega
  have hpar : (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) % 2 = 0 := by
    have hsq : (n1 ^ 2 * (d2 : ℤ) ^ 2 + n2 ^ 2 * (d1 : ℤ) ^ 2) % 2 = 0 := by
      have hmod := congrArg (fun x : ℤ => x % 2) hcross
      rw [Int.mul_emod, hez] at hmod
      have hrhs : (2 * m * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2) % 2 = 0 := by
        rw [show 2 * m * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2 = 2 * (m * (d1 : ℤ) ^ 2 * (d2 : ℤ) ^ 2) by ring]
        omega
      rw [hrhs] at hmod
      omega
    have hs1 : (n1 ^ 2) % 2 = (n1 % 2) * (n1 % 2) % 2 := by rw [sq, Int.mul_emod]
    have hs2 : (n2 ^ 2) % 2 = (n2 % 2) * (n2 % 2) % 2 := by rw [sq, Int.mul_emod]
    have hs3 : ((d1 : ℤ) ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hd1z]; norm_num
    have hs4 : ((d2 : ℤ) ^ 2) % 2 = 1 := by rw [sq, Int.mul_emod, hd2z]; norm_num
    have hmod_sum :
        (n1 ^ 2 * (d2 : ℤ) ^ 2 + n2 ^ 2 * (d1 : ℤ) ^ 2) % 2 =
          ((n1 % 2) * (n1 % 2) + (n2 % 2) * (n2 % 2)) % 2 := by
      rw [Int.add_emod, Int.mul_emod, hs1, hs4, Int.mul_emod (n2 ^ 2), hs2, hs3]
      omega
    have hmn1 : n1 % 2 = 0 ∨ n1 % 2 = 1 := by omega
    have hmn2 : n2 % 2 = 0 ∨ n2 % 2 = 1 := by omega
    have hsum_mod : (n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) % 2 = (n1 % 2 + n2 % 2) % 2 := by
      rw [Int.add_emod, Int.mul_emod, hd2z, Int.mul_emod n2, hd1z]
      omega
    rcases hmn1 with h1 | h1 <;> rcases hmn2 with h2 | h2
    · rw [h1, h2] at hsum_mod; exact hsum_mod
    · rw [h1, h2] at hmod_sum; omega
    · rw [h1, h2] at hmod_sum; omega
    · rw [h1, h2] at hsum_mod; exact hsum_mod
  have hpar2 : (n2 * (d1 : ℤ) - n1 * (d2 : ℤ)) % 2 = 0 := by omega
  have hd12_odd : (d1 * d2) % 2 = 1 := odd_mul_odd hd1 hd2
  have hd12_ne : ((d1 : ℚ) * (d2 : ℚ)) ≠ 0 := mul_ne_zero hd1_ne hd2_ne
  constructor
  · rw [isRatInt2_iff]
    refine ⟨(n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) / 2, d1 * d2, hd12_odd, ?_⟩
    have hdiv : 2 * ((n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) / 2) = n1 * (d2 : ℤ) + n2 * (d1 : ℤ) := by
      omega
    have hdiv_q :
        (2 : ℚ) * (((n1 * (d2 : ℤ) + n2 * (d1 : ℤ)) / 2 : ℤ) : ℚ) =
          (n1 : ℚ) * (d2 : ℚ) + (n2 : ℚ) * (d1 : ℚ) := by
      exact_mod_cast hdiv
    simp only [Qi.mul, piInv]
    rw [hre, him]
    have hlhs :
        (n1 : ℚ) / (d1 : ℚ) * (1 / 2) - (n2 : ℚ) / (d2 : ℚ) * (-1 / 2) =
          ((n1 : ℚ) * (d2 : ℚ) + (n2 : ℚ) * (d1 : ℚ)) / (2 * ((d1 : ℚ) * (d2 : ℚ))) := by
      rw [show (n1 : ℚ) / (d1 : ℚ) * (1 / 2) - (n2 : ℚ) / (d2 : ℚ) * (-1 / 2) =
            ((n1 : ℚ) / (d1 : ℚ) + (n2 : ℚ) / (d2 : ℚ)) / 2 by ring,
          div_add_div _ _ hd1_ne hd2_ne, div_div]
      ring
    rw [hlhs, ← hdiv_q]
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd12_ne) hd12_ne]
    ring
  · rw [isRatInt2_iff]
    refine ⟨(n2 * (d1 : ℤ) - n1 * (d2 : ℤ)) / 2, d1 * d2, hd12_odd, ?_⟩
    have hdiv : 2 * ((n2 * (d1 : ℤ) - n1 * (d2 : ℤ)) / 2) = n2 * (d1 : ℤ) - n1 * (d2 : ℤ) := by
      omega
    have hdiv_q :
        (2 : ℚ) * (((n2 * (d1 : ℤ) - n1 * (d2 : ℤ)) / 2 : ℤ) : ℚ) =
          (n2 : ℚ) * (d1 : ℚ) - (n1 : ℚ) * (d2 : ℚ) := by
      exact_mod_cast hdiv
    simp only [Qi.mul, piInv]
    rw [hre, him]
    have hlhs :
        (n1 : ℚ) / (d1 : ℚ) * (-1 / 2) + (n2 : ℚ) / (d2 : ℚ) * (1 / 2) =
          ((n2 : ℚ) * (d1 : ℚ) - (n1 : ℚ) * (d2 : ℚ)) / (2 * ((d1 : ℚ) * (d2 : ℚ))) := by
      rw [show (n1 : ℚ) / (d1 : ℚ) * (-1 / 2) + (n2 : ℚ) / (d2 : ℚ) * (1 / 2) =
            ((n2 : ℚ) / (d2 : ℚ) - (n1 : ℚ) / (d1 : ℚ)) / 2 by ring,
          div_sub_div _ _ hd2_ne hd1_ne, div_div]
      ring
    rw [hlhs, ← hdiv_q]
    push_cast
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hd12_ne) hd12_ne]
    ring

private lemma isInt2_mul_pi_of_isInt2 {z : Qi} (hz : isInt2 z) :
    isInt2 (Qi.mul z pi) :=
  isInt2_mul hz ⟨isRatInt2_one, isRatInt2_one⟩

private lemma isInt2_of_mul_piInv {z : Qi} (hz : isInt2 (Qi.mul z piInv)) :
    isInt2 z := by
  have h := isInt2_mul_pi_of_isInt2 hz
  have heq : Qi.mul (Qi.mul z piInv) pi = z := by
    apply qi_ext <;> simp [Qi.mul, piInv, pi] <;> ring
  rwa [heq] at h

private lemma isInt2_mul_piInv_conj {z : Qi} (hz : isInt2 (Qi.mul z piInv)) :
    isInt2 (Qi.mul z.conj piInv) := by
  have hmi : isInt2 ⟨0, -1⟩ := ⟨isRatInt2_zero, isRatInt2_neg isRatInt2_one⟩
  have h := isInt2_mul (isInt2_conj hz) hmi
  have heq : Qi.mul (Qi.mul z piInv).conj ⟨0, -1⟩ = Qi.mul z.conj piInv := by
    apply qi_ext <;> simp [Qi.mul, Qi.conj, piInv] <;> ring
  rwa [heq] at h

/-! ### Section 3: Matrix algebra, determinant, and adjugate -/

private lemma mat_ext {A B : Mat3} (h : ∀ i j, A i j = B i j) : A = B := by
  funext i j; exact h i j

private lemma matMul_assoc (A B C : Mat3) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matMul, Qi.add, Qi.mul] <;> ring

private lemma matMul_id_left (A : Mat3) : matMul matId A = A := by
  apply mat_ext; intro i j; revert i
  refine fin3_cases ?_ ?_ ?_ <;>
    (apply qi_ext <;> simp [matMul, matId, Qi.add, Qi.mul, Qi.one, Qi.zero])

private lemma matMul_id_right (A : Mat3) : matMul A matId = A := by
  apply mat_ext; intro i j; revert j
  refine fin3_cases ?_ ?_ ?_ <;>
    (apply qi_ext <;> simp [matMul, matId, Qi.add, Qi.mul, Qi.one, Qi.zero])

private lemma matVec_mul (A B : Mat3) (v : Vec3) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  apply qi_ext <;> simp [matVec, matMul, Qi.add, Qi.mul] <;> ring

private lemma matVec_id (v : Vec3) : matVec matId v = v := by
  funext i; revert i
  refine fin3_cases ?_ ?_ ?_ <;>
    (apply qi_ext <;> simp [matVec, matId, Qi.add, Qi.mul, Qi.one, Qi.zero])

private lemma matConjT_mul (A B : Mat3) :
    matConjT (matMul A B) = matMul (matConjT B) (matConjT A) := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matConjT, matMul, Qi.add, Qi.mul, Qi.conj] <;> ring

private lemma matConjT_conjT (A : Mat3) : matConjT (matConjT A) = A := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matConjT, Qi.conj]

private lemma matMul_HJ_HJ : matMul H_J H_J = matId := by
  apply mat_ext; intro i j; revert j; revert i
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply qi_ext <;> simp [matMul, H_J, matId, Qi.add, Qi.mul, Qi.one, Qi.zero])

private lemma matDet_mul (A B : Mat3) :
    matDet (matMul A B) = Qi.mul (matDet A) (matDet B) := by
  apply qi_ext <;> simp [matDet, matMul, Qi.add, Qi.mul, Qi.neg] <;> ring

private lemma matDet_conjT (A : Mat3) : matDet (matConjT A) = (matDet A).conj := by
  apply qi_ext <;> simp [matDet, matConjT, Qi.add, Qi.mul, Qi.neg, Qi.conj] <;> ring

private lemma matDet_scale (c : Qi) (A : Mat3) :
    matDet (matScale c A) = Qi.mul (Qi.mul (Qi.mul c c) c) (matDet A) := by
  apply qi_ext <;> simp [matDet, matScale, Qi.add, Qi.mul, Qi.neg] <;> ring

private lemma matDet_HJ : matDet H_J = Qi.neg Qi.one := by
  apply qi_ext <;> simp [matDet, H_J, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]

private lemma matDet_id : matDet matId = Qi.one := by
  apply qi_ext <;> simp [matDet, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]

private def matAdj (A : Mat3) : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.add (Qi.mul (A 1 1) (A 2 2)) (Qi.neg (Qi.mul (A 1 2) (A 2 1)))
    | 0, 1 => Qi.add (Qi.mul (A 0 2) (A 2 1)) (Qi.neg (Qi.mul (A 0 1) (A 2 2)))
    | 0, 2 => Qi.add (Qi.mul (A 0 1) (A 1 2)) (Qi.neg (Qi.mul (A 0 2) (A 1 1)))
    | 1, 0 => Qi.add (Qi.mul (A 1 2) (A 2 0)) (Qi.neg (Qi.mul (A 1 0) (A 2 2)))
    | 1, 1 => Qi.add (Qi.mul (A 0 0) (A 2 2)) (Qi.neg (Qi.mul (A 0 2) (A 2 0)))
    | 1, 2 => Qi.add (Qi.mul (A 0 2) (A 1 0)) (Qi.neg (Qi.mul (A 0 0) (A 1 2)))
    | 2, 0 => Qi.add (Qi.mul (A 1 0) (A 2 1)) (Qi.neg (Qi.mul (A 1 1) (A 2 0)))
    | 2, 1 => Qi.add (Qi.mul (A 0 1) (A 2 0)) (Qi.neg (Qi.mul (A 0 0) (A 2 1)))
    | 2, 2 => Qi.add (Qi.mul (A 0 0) (A 1 1)) (Qi.neg (Qi.mul (A 0 1) (A 1 0)))

private lemma matMul_adj_right (A : Mat3) :
    matMul A (matAdj A) = matScale (matDet A) matId := by
  apply mat_ext; intro i j; revert j; revert i
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
    (apply qi_ext <;> simp [matMul, matAdj, matScale, matDet, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero] <;> ring)

private def gInvHJ (g : Mat3) : Mat3 := matMul H_J (matMul (matConjT g) H_J)

private lemma gInvHJ_mul_left {g : Mat3} (hg : inU H_J g) :
    matMul (gInvHJ g) g = matId := by
  unfold gInvHJ
  rw [matMul_assoc, matMul_assoc, hg, matMul_HJ_HJ]

private lemma gInvHJ_mul_right {g : Mat3} (hg : inSU H_J g) :
    matMul g (gInvHJ g) = matId := by
  have h1 : matMul (gInvHJ g) g = matId := gInvHJ_mul_left hg.1
  have h2 : matMul g (matAdj g) = matId := by
    rw [matMul_adj_right, hg.2]
    apply mat_ext; intro i j
    apply qi_ext <;> simp [matScale, Qi.mul, Qi.one]
  have heq : gInvHJ g = matAdj g := by
    calc gInvHJ g = matMul (gInvHJ g) matId := (matMul_id_right _).symm
      _ = matMul (gInvHJ g) (matMul g (matAdj g)) := by rw [h2]
      _ = matMul (matMul (gInvHJ g) g) (matAdj g) := (matMul_assoc _ _ _).symm
      _ = matMul matId (matAdj g) := by rw [h1]
      _ = matAdj g := matMul_id_left _
  rw [heq, h2]

private lemma gInvHJ_inU {g : Mat3} (hg : inSU H_J g) : inU H_J (gInvHJ g) := by
  have hR := gInvHJ_mul_right hg
  have hHJ_ct : matConjT H_J = H_J := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matConjT, H_J, Qi.conj, Qi.one, Qi.zero])
  unfold inU gInvHJ
  rw [matConjT_mul, matConjT_mul, matConjT_conjT, hHJ_ct]
  simp only [matMul_assoc]
  rw [← matMul_assoc H_J H_J, matMul_HJ_HJ, matMul_id_left]
  change matMul H_J (matMul g (gInvHJ g)) = H_J
  rw [hR, matMul_id_right]

private lemma gInvHJ_entry (g : Mat3) :
    gInvHJ g 1 0 = (g 2 1).conj ∧ gInvHJ g 1 2 = (g 0 1).conj ∧
    gInvHJ g 0 0 = (g 2 2).conj ∧ gInvHJ g 0 1 = (g 1 2).conj ∧
    gInvHJ g 0 2 = (g 0 2).conj ∧ gInvHJ g 1 1 = (g 1 1).conj ∧
    gInvHJ g 2 0 = (g 2 0).conj ∧ gInvHJ g 2 1 = (g 1 0).conj ∧
    gInvHJ g 2 2 = (g 0 0).conj := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply qi_ext <;> simp [gInvHJ, matMul, matConjT, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero])

/-! ### Section 4: Part 1 — Resolution of L_1 and SL_3(O_L) conjugacy -/

private lemma part1_lam_eq : Qi.add lam lam.conj = Qi.neg Qi.one := by
  apply qi_ext <;> simp [lam, Qi.add, Qi.conj, Qi.neg, Qi.one]

private lemma part1_lam_pi (z : Qi) :
    isInt2 (Qi.mul z lamInv) ↔ isInt2 (Qi.mul z pi) := by
  have hi : isInt2 ⟨0, 1⟩ := ⟨isRatInt2_zero, isRatInt2_one⟩
  have hmi : isInt2 ⟨0, -1⟩ := ⟨isRatInt2_zero, isRatInt2_neg isRatInt2_one⟩
  constructor
  · intro h
    have h2 := isInt2_mul h hmi
    have heq : Qi.mul (Qi.mul z lamInv) ⟨0, -1⟩ = Qi.mul z pi := by
      apply qi_ext <;> simp [Qi.mul, lamInv, pi] <;> ring
    rwa [heq] at h2
  · intro h
    have h2 := isInt2_mul h hi
    have heq : Qi.mul (Qi.mul z pi) ⟨0, 1⟩ = Qi.mul z lamInv := by
      apply qi_ext <;> simp [Qi.mul, lamInv, pi] <;> ring
    rwa [heq] at h2

private lemma isIntMat_gInvHJ {g : Mat3} (hg : isIntMat g) : isIntMat (gInvHJ g) := by
  have he := gInvHJ_entry g
  intro i j; revert j; revert i
  refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
  · rw [he.2.2.1]; exact isInt2_conj (hg 2 2)
  · rw [he.2.2.2.1]; exact isInt2_conj (hg 1 2)
  · rw [he.2.2.2.2.1]; exact isInt2_conj (hg 0 2)
  · rw [he.1]; exact isInt2_conj (hg 2 1)
  · rw [he.2.2.2.2.2.1]; exact isInt2_conj (hg 1 1)
  · rw [he.2.1]; exact isInt2_conj (hg 0 1)
  · rw [he.2.2.2.2.2.2.1]; exact isInt2_conj (hg 2 0)
  · rw [he.2.2.2.2.2.2.2.1]; exact isInt2_conj (hg 1 0)
  · rw [he.2.2.2.2.2.2.2.2]; exact isInt2_conj (hg 0 0)

private lemma unitary_col_pi_div {g : Mat3} (hu : inU H_J g) (hint : isIntMat g) :
    isInt2 (Qi.mul (g 1 0) piInv) ∧ isInt2 (Qi.mul (g 1 2) piInv) := by
  have h00 : matMul (matConjT g) (matMul H_J g) 0 0 = H_J 0 0 := by rw [hu]
  have h22 : matMul (matConjT g) (matMul H_J g) 2 2 = H_J 2 2 := by rw [hu]
  constructor
  · apply isInt2_mul_piInv_of_norm_even (hint 1 0)
    have hre := congrArg Qi.re h00
    simp [matMul, matConjT, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero] at hre
    have heq : (g 1 0).norm / 2 = -(Qi.mul (g 0 0).conj (g 2 0)).re := by
      unfold Qi.norm Qi.mul Qi.conj
      have h1 : (g 1 0).re * (g 1 0).re + (g 1 0).im * (g 1 0).im =
          -2 * ((g 0 0).re * (g 2 0).re + (g 0 0).im * (g 2 0).im) := by
        calc (g 1 0).re * (g 1 0).re + (g 1 0).im * (g 1 0).im
            = ((g 0 0).re * (g 2 0).re + (g 0 0).im * (g 2 0).im +
               ((g 1 0).re * (g 1 0).re + (g 1 0).im * (g 1 0).im) +
               ((g 2 0).re * (g 0 0).re + (g 2 0).im * (g 0 0).im)) -
              2 * ((g 0 0).re * (g 2 0).re + (g 0 0).im * (g 2 0).im) := by ring
          _ = 0 - 2 * ((g 0 0).re * (g 2 0).re + (g 0 0).im * (g 2 0).im) := by rw [hre]
          _ = -2 * ((g 0 0).re * (g 2 0).re + (g 0 0).im * (g 2 0).im) := by ring
      rw [h1]; ring
    rw [heq]
    exact isRatInt2_neg (isInt2_mul (isInt2_conj (hint 0 0)) (hint 2 0)).1
  · apply isInt2_mul_piInv_of_norm_even (hint 1 2)
    have hre := congrArg Qi.re h22
    simp [matMul, matConjT, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero] at hre
    have heq : (g 1 2).norm / 2 = -(Qi.mul (g 0 2).conj (g 2 2)).re := by
      unfold Qi.norm Qi.mul Qi.conj
      have h1 : (g 1 2).re * (g 1 2).re + (g 1 2).im * (g 1 2).im =
          -2 * ((g 0 2).re * (g 2 2).re + (g 0 2).im * (g 2 2).im) := by
        calc (g 1 2).re * (g 1 2).re + (g 1 2).im * (g 1 2).im
            = ((g 0 2).re * (g 2 2).re + (g 0 2).im * (g 2 2).im +
               ((g 1 2).re * (g 1 2).re + (g 1 2).im * (g 1 2).im) +
               ((g 2 2).re * (g 0 2).re + (g 2 2).im * (g 0 2).im)) -
              2 * ((g 0 2).re * (g 2 2).re + (g 0 2).im * (g 2 2).im) := by ring
          _ = 0 - 2 * ((g 0 2).re * (g 2 2).re + (g 0 2).im * (g 2 2).im) := by rw [hre]
          _ = -2 * ((g 0 2).re * (g 2 2).re + (g 0 2).im * (g 2 2).im) := by ring
      rw [h1]; ring
    rw [heq]
    exact isRatInt2_neg (isInt2_mul (isInt2_conj (hint 0 2)) (hint 2 2)).1

private lemma inL1_map_of_isIntMat {g : Mat3} (hg : inSU H_J g) (hint : isIntMat g)
    {v : Vec3} (hv : inL1 v) : inL1 (matVec g v) := by
  have hcol := unitary_col_pi_div hg.1 hint
  have hv0 : isInt2 (Qi.mul (v 0) pi) := hv.1
  have hv1 : isInt2 (v 1) := hv.2.1
  have hv2 : isInt2 (Qi.mul (v 2) pi) := (part1_lam_pi (v 2)).mp hv.2.2
  refine ⟨?_, ?_, (part1_lam_pi _).mpr ?_⟩
  · have hmul :
        Qi.mul (matVec g v 0) pi =
          Qi.add (Qi.add (Qi.mul (g 0 0) (Qi.mul (v 0) pi))
                         (Qi.mul (Qi.mul (g 0 1) pi) (v 1)))
                 (Qi.mul (g 0 2) (Qi.mul (v 2) pi)) := by
      apply qi_ext <;> simp [matVec, Qi.add, Qi.mul, pi] <;> ring
    rw [hmul]
    exact isInt2_add (isInt2_add (isInt2_mul (hint 0 0) hv0)
      (isInt2_mul (isInt2_mul_pi_of_isInt2 (hint 0 1)) hv1))
      (isInt2_mul (hint 0 2) hv2)
  · have hmul :
        matVec g v 1 =
          Qi.add (Qi.add (Qi.mul (Qi.mul (g 1 0) piInv) (Qi.mul (v 0) pi))
                         (Qi.mul (g 1 1) (v 1)))
                 (Qi.mul (Qi.mul (g 1 2) piInv) (Qi.mul (v 2) pi)) := by
      apply qi_ext <;> simp [matVec, Qi.add, Qi.mul, pi, piInv] <;> ring
    rw [hmul]
    exact isInt2_add (isInt2_add (isInt2_mul hcol.1 hv0) (isInt2_mul (hint 1 1) hv1))
      (isInt2_mul hcol.2 hv2)
  · have hmul :
        Qi.mul (matVec g v 2) pi =
          Qi.add (Qi.add (Qi.mul (g 2 0) (Qi.mul (v 0) pi))
                         (Qi.mul (Qi.mul (g 2 1) pi) (v 1)))
                 (Qi.mul (g 2 2) (Qi.mul (v 2) pi)) := by
      apply qi_ext <;> simp [matVec, Qi.add, Qi.mul, pi] <;> ring
    rw [hmul]
    exact isInt2_add (isInt2_add (isInt2_mul (hint 2 0) hv0)
      (isInt2_mul (isInt2_mul_pi_of_isInt2 (hint 2 1)) hv1))
      (isInt2_mul (hint 2 2) hv2)

private lemma stabs_inL1_iff_isIntMat (g : Mat3) (hg : inSU H_J g) :
    stabs inL1 g ↔ isIntMat g := by
  constructor
  · intro hst
    have hinv_st : ∀ v, inL1 v → inL1 (matVec (gInvHJ g) v) := by
      intro v hv
      have hback : matVec g (matVec (gInvHJ g) v) = v := by
        rw [← matVec_mul, gInvHJ_mul_right hg, matVec_id]
      exact (hst (matVec (gInvHJ g) v)).mpr (by rwa [hback])
    let e0 : Vec3 := fun i => if i = 0 then piInv else Qi.zero
    let e1 : Vec3 := fun i => if i = 1 then Qi.one else Qi.zero
    let e2 : Vec3 := fun i => if i = 2 then piInv else Qi.zero
    have he0 : inL1 e0 := by
      refine ⟨?_, isInt2_zero, (part1_lam_pi _).mpr ?_⟩
      · have : Qi.mul piInv pi = Qi.one := by apply qi_ext <;> simp [Qi.mul, piInv, pi, Qi.one] <;> ring
        simpa [e0, this] using isInt2_one
      · have : Qi.mul Qi.zero pi = Qi.zero := by apply qi_ext <;> simp [Qi.mul, Qi.zero]
        simpa [e0, this] using isInt2_zero
    have he1 : inL1 e1 := by
      refine ⟨?_, isInt2_one, (part1_lam_pi _).mpr ?_⟩ <;>
        (have : Qi.mul Qi.zero pi = Qi.zero := by apply qi_ext <;> simp [Qi.mul, Qi.zero];
         simpa [e1, this] using isInt2_zero)
    have he2 : inL1 e2 := by
      refine ⟨?_, isInt2_zero, (part1_lam_pi _).mpr ?_⟩
      · have : Qi.mul Qi.zero pi = Qi.zero := by apply qi_ext <;> simp [Qi.mul, Qi.zero]
        simpa [e2, this] using isInt2_zero
      · have : Qi.mul piInv pi = Qi.one := by apply qi_ext <;> simp [Qi.mul, piInv, pi, Qi.one] <;> ring
        simpa [e2, this] using isInt2_one
    have hg0 := (hst e0).mp he0
    have hg1 := (hst e1).mp he1
    have hg2 := (hst e2).mp he2
    have hgi0 := hinv_st e0 he0
    have hgi2 := hinv_st e2 he2
    have hv_e0 : ∀ A : Mat3, ∀ i, matVec A e0 i = Qi.mul (A i 0) piInv := by
      intro A i; apply qi_ext <;> simp [matVec, e0, Qi.add, Qi.mul, Qi.zero]
    have hv_e1 : ∀ A : Mat3, ∀ i, matVec A e1 i = A i 1 := by
      intro A i; apply qi_ext <;> simp [matVec, e1, Qi.add, Qi.mul, Qi.one, Qi.zero]
    have hv_e2 : ∀ A : Mat3, ∀ i, matVec A e2 i = Qi.mul (A i 2) piInv := by
      intro A i; apply qi_ext <;> simp [matVec, e2, Qi.add, Qi.mul, Qi.zero]
    have hmul_id : ∀ z : Qi, Qi.mul (Qi.mul z piInv) pi = z := by
      intro z; apply qi_ext <;> simp [Qi.mul, piInv, pi] <;> ring
    have he := gInvHJ_entry g
    intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
    · have h := hg0.1; rw [hv_e0, hmul_id] at h; exact h
    · have h := hgi2.2.1; rw [hv_e2, he.2.1] at h
      have h' := isInt2_of_mul_piInv h
      have hcc : (g 0 1).conj.conj = g 0 1 := by apply qi_ext <;> simp [Qi.conj]
      rw [← hcc]; exact isInt2_conj h'
    · have h := hg2.1; rw [hv_e2, hmul_id] at h; exact h
    · have h := hg0.2.1; rw [hv_e0] at h; exact isInt2_of_mul_piInv h
    · have h := hg1.2.1; rw [hv_e1] at h; exact h
    · have h := hg2.2.1; rw [hv_e2] at h; exact isInt2_of_mul_piInv h
    · have h := (part1_lam_pi _).mp hg0.2.2; rw [hv_e0, hmul_id] at h; exact h
    · have h := hgi0.2.1; rw [hv_e0, he.1] at h
      have h' := isInt2_of_mul_piInv h
      have hcc : (g 2 1).conj.conj = g 2 1 := by apply qi_ext <;> simp [Qi.conj]
      rw [← hcc]; exact isInt2_conj h'
    · have h := (part1_lam_pi _).mp hg2.2.2; rw [hv_e2, hmul_id] at h; exact h
  · intro hint v
    constructor
    · exact inL1_map_of_isIntMat hg hint
    · intro hv
      have hinv_su : inSU H_J (gInvHJ g) := by
        refine ⟨gInvHJ_inU hg, ?_⟩
        have h1 : matDet (matMul (gInvHJ g) g) = matDet matId := by rw [gInvHJ_mul_left hg.1]
        rw [matDet_mul, hg.2, matDet_id] at h1
        have h2 : Qi.mul (matDet (gInvHJ g)) Qi.one = matDet (gInvHJ g) := by
          apply qi_ext <;> simp [Qi.mul, Qi.one]
        rwa [h2] at h1
      have hback := inL1_map_of_isIntMat hinv_su (isIntMat_gInvHJ hint) hv
      have heq : matVec (gInvHJ g) (matVec g v) = v := by
        rw [← matVec_mul, gInvHJ_mul_left hg.1, matVec_id]
      rwa [heq] at hback

private def Umat : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.neg Qi.one
    | 0, 1 => Qi.neg Qi.one
    | 0, 2 => Qi.zero
    | 1, 0 => Qi.zero
    | 1, 1 => Qi.neg Qi.one
    | 1, 2 => Qi.one
    | 2, 0 => Qi.neg Qi.one
    | 2, 1 => Qi.neg Qi.one
    | 2, 2 => Qi.one

private def UinvMat : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.zero
    | 0, 1 => Qi.one
    | 0, 2 => Qi.neg Qi.one
    | 1, 0 => Qi.neg Qi.one
    | 1, 1 => Qi.neg Qi.one
    | 1, 2 => Qi.one
    | 2, 0 => Qi.neg Qi.one
    | 2, 1 => Qi.zero
    | 2, 2 => Qi.one

private lemma isIntMat_mul {A B : Mat3} (hA : isIntMat A) (hB : isIntMat B) :
    isIntMat (matMul A B) := by
  intro i j
  exact isInt2_add (isInt2_add (isInt2_mul (hA i 0) (hB 0 j))
    (isInt2_mul (hA i 1) (hB 1 j))) (isInt2_mul (hA i 2) (hB 2 j))

private lemma part1_conj :
    ∃ U Uinv : Mat3,
      isIntMat U ∧ isIntMat Uinv ∧
      matDet U = Qi.one ∧
      matMul U Uinv = matId ∧ matMul Uinv U = matId ∧
      matMul (matConjT U) (matMul H_diag U) = H_J ∧
      ∀ g : Mat3,
        (inSU H_J g ∧ stabs inL1 g) ↔
          (inSU H_diag (matMul U (matMul g Uinv)) ∧
            isIntMat (matMul U (matMul g Uinv))) := by
  have hUint : isIntMat Umat := by
    intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
    · exact isInt2_neg isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_zero
    · exact isInt2_zero
    · exact isInt2_neg isInt2_one
    · exact isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_one
  have hUiint : isIntMat UinvMat := by
    intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
    · exact isInt2_zero
    · exact isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_one
    · exact isInt2_neg isInt2_one
    · exact isInt2_zero
    · exact isInt2_one
  have hdetU : matDet Umat = Qi.one := by
    apply qi_ext <;> simp [matDet, Umat, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]
  have hdetUi : matDet UinvMat = Qi.one := by
    apply qi_ext <;> simp [matDet, UinvMat, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]
  have hUU : matMul Umat UinvMat = matId := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matMul, Umat, UinvMat, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero])
  have hUiU : matMul UinvMat Umat = matId := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matMul, Umat, UinvMat, matId, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero])
  have hform : matMul (matConjT Umat) (matMul H_diag Umat) = H_J := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matMul, matConjT, Umat, H_diag, H_J, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one, Qi.zero])
  have hform_inv : matMul (matConjT UinvMat) (matMul H_J UinvMat) = H_diag := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matMul, matConjT, UinvMat, H_diag, H_J, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one, Qi.zero])
  refine ⟨Umat, UinvMat, hUint, hUiint, hdetU, hUU, hUiU, hform, ?_⟩
  intro g
  let g' := matMul Umat (matMul g UinvMat)
  have hdet_eq : matDet g' = matDet g := by
    simp only [g', matDet_mul, hdetU, hdetUi]
    apply qi_ext <;> simp [Qi.mul, Qi.one]
  have hU_equiv : inU H_J g ↔ inU H_diag g' := by
    constructor
    · intro hg
      unfold inU g'
      rw [matConjT_mul, matConjT_mul]
      simp only [matMul_assoc]
      rw [← matMul_assoc H_diag Umat, ← matMul_assoc (matConjT Umat) (matMul H_diag Umat), hform]
      rw [← matMul_assoc H_J g, ← matMul_assoc (matConjT g) (matMul H_J g), hg]
      exact hform_inv
    · intro hg'
      unfold inU at hg' ⊢
      have hg_rec : g = matMul UinvMat (matMul g' Umat) := by
        simp only [g']
        calc g = matMul matId (matMul g matId) := by rw [matMul_id_left, matMul_id_right]
          _ = matMul (matMul UinvMat Umat) (matMul g (matMul UinvMat Umat)) := by rw [hUiU]
          _ = matMul UinvMat (matMul (matMul Umat (matMul g UinvMat)) Umat) := by simp only [matMul_assoc]
      rw [hg_rec, matConjT_mul, matConjT_mul]
      simp only [matMul_assoc]
      rw [← matMul_assoc H_J UinvMat, ← matMul_assoc (matConjT UinvMat) (matMul H_J UinvMat), hform_inv]
      rw [← matMul_assoc H_diag g', ← matMul_assoc (matConjT g') (matMul H_diag g'), hg']
      exact hform
  constructor
  · rintro ⟨hg, hst⟩
    have hint : isIntMat g := (stabs_inL1_iff_isIntMat g hg).mp hst
    exact ⟨⟨hU_equiv.mp hg.1, by rw [hdet_eq, hg.2]⟩,
      isIntMat_mul hUint (isIntMat_mul hint hUiint)⟩
  · rintro ⟨hg', hint'⟩
    have hg : inSU H_J g := ⟨hU_equiv.mpr hg'.1, by rw [← hdet_eq, hg'.2]⟩
    have hg_rec : g = matMul UinvMat (matMul g' Umat) := by
      simp only [g']
      calc g = matMul matId (matMul g matId) := by rw [matMul_id_left, matMul_id_right]
        _ = matMul (matMul UinvMat Umat) (matMul g (matMul UinvMat Umat)) := by rw [hUiU]
        _ = matMul UinvMat (matMul (matMul Umat (matMul g UinvMat)) Umat) := by simp only [matMul_assoc]
    have hint : isIntMat g := by
      rw [hg_rec]; exact isIntMat_mul hUiint (isIntMat_mul hint' hUint)
    exact ⟨hg, (stabs_inL1_iff_isIntMat g hg).mpr hint⟩

/-! ### Section 5: Part 2 — Integrality, strict chain, and incomparability for L_0 -/

private lemma part2_L0_integral (v : Vec3) (hv : inL0 v) :
    isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0 := by
  have hv0 : isInt2 (v 0) := hv.1
  have hv1 : isInt2 (v 1) := hv.2.1
  have hv2 : isInt2 (Qi.mul (v 2) pi) := (part1_lam_pi (v 2)).mp hv.2.2
  have hz : isInt2 (Qi.mul (Qi.mul (v 0).conj (v 2)) pi) := by
    have heq : Qi.mul (Qi.mul (v 0).conj (v 2)) pi = Qi.mul (v 0).conj (Qi.mul (v 2) pi) := by
      apply qi_ext <;> simp [Qi.mul] <;> ring
    rw [heq]; exact isInt2_mul (isInt2_conj hv0) hv2
  constructor
  · have hre :
        (hermForm H_J v v).re =
          (Qi.mul (Qi.mul (v 0).conj (v 2)) pi).re +
          (Qi.mul (Qi.mul (v 0).conj (v 2)) pi).im +
          (v 1).norm := by
      simp [hermForm, matVec, H_J, Qi.add, Qi.mul, Qi.conj, Qi.norm, Qi.one, Qi.zero, pi]; ring
    rw [hre]
    exact isRatInt2_add (isRatInt2_add hz.1 hz.2)
      (isRatInt2_add (isRatInt2_mul hv1.1 hv1.1) (isRatInt2_mul hv1.2 hv1.2))
  · simp [hermForm, matVec, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero]; ring

private lemma not_isRatInt2_half : ¬ isRatInt2 (1 / 2) := by
  intro h
  rcases (isRatInt2_iff _).mp h with ⟨n, d, hd, hq⟩
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (1 : ℚ) * (d : ℚ) = (n : ℚ) * 2 := (div_eq_div_iff (by norm_num) hd_ne).mp hq
  have h3 : (d : ℤ) = n * 2 := by exact_mod_cast (by simpa using h2 : (d : ℚ) = (n : ℚ) * 2)
  omega

private lemma not_isRatInt2_neg_half : ¬ isRatInt2 (-1 / 2) := by
  intro h
  have h2 := isRatInt2_neg h
  have heq : -(-1 / 2 : ℚ) = 1 / 2 := by ring
  rw [heq] at h2
  exact not_isRatInt2_half h2

private def LpMat : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.one
    | 0, 1 => Qi.zero
    | 0, 2 => Qi.zero
    | 1, 0 => Qi.one
    | 1, 1 => Qi.one
    | 1, 2 => Qi.zero
    | 2, 0 => lam
    | 2, 1 => Qi.neg Qi.one
    | 2, 2 => Qi.one

private def J0Mat : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.zero
    | 0, 1 => Qi.zero
    | 0, 2 => Qi.one
    | 1, 0 => Qi.zero
    | 1, 1 => Qi.neg Qi.one
    | 1, 2 => Qi.zero
    | 2, 0 => Qi.one
    | 2, 1 => Qi.zero
    | 2, 2 => Qi.zero

private lemma part2_all :
    (∀ v : Vec3, inL0 v → isRatInt2 (hermForm H_J v v).re ∧ (hermForm H_J v v).im = 0) ∧
    (∀ v : Vec3, inStd v → inL0 v) ∧ (∃ v : Vec3, inL0 v ∧ ¬ inStd v) ∧
    (∀ v : Vec3, inL0 v → inL1 v) ∧ (∃ v : Vec3, inL1 v ∧ ¬ inL0 v) ∧
    (∃ g : Mat3, inSU H_J g ∧ stabs inL0 g ∧ ¬ stabs inL1 g) ∧
    (∃ g : Mat3, inSU H_J g ∧ stabs inL1 g ∧ ¬ stabs inL0 g) := by
  refine ⟨part2_L0_integral, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact ⟨hv.1, hv.2.1, (part1_lam_pi _).mpr (isInt2_mul_pi_of_isInt2 hv.2.2)⟩
  · refine ⟨fun i => if i = 2 then lam else Qi.zero, ?_, ?_⟩
    · refine ⟨isInt2_zero, isInt2_zero, ?_⟩
      have : Qi.mul lam lamInv = Qi.one := by apply qi_ext; (simp [Qi.mul, lam, lamInv, Qi.one]; ring); simp [Qi.mul, lam, lamInv, Qi.one]
      simpa [this] using isInt2_one
    · intro h; exact not_isRatInt2_neg_half h.2.2.1
  · intro v hv
    exact ⟨isInt2_mul_pi_of_isInt2 hv.1, hv.2.1, hv.2.2⟩
  · refine ⟨fun i => if i = 0 then piInv else Qi.zero, ?_, ?_⟩
    · refine ⟨?_, isInt2_zero, (part1_lam_pi _).mpr ?_⟩
      · have : Qi.mul piInv pi = Qi.one := by apply qi_ext <;> simp [Qi.mul, piInv, pi, Qi.one] <;> ring
        simpa [this] using isInt2_one
      · have : Qi.mul Qi.zero pi = Qi.zero := by apply qi_ext <;> simp [Qi.mul, Qi.zero]
        simpa [this] using isInt2_zero
    · intro h; exact not_isRatInt2_half h.1.1
  · have hLp_su : inSU H_J LpMat := by
      refine ⟨?_, ?_⟩
      · apply mat_ext; intro i j; revert j; revert i
        refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
          (apply qi_ext <;> simp [matMul, matConjT, LpMat, H_J, lam, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one, Qi.zero] <;> ring)
      · apply qi_ext <;> simp [matDet, LpMat, lam, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]
    refine ⟨LpMat, hLp_su, ?_, ?_⟩
    · intro v
      have h0 : matVec LpMat v 0 = v 0 := by
        apply qi_ext <;> simp [matVec, LpMat, Qi.add, Qi.mul, Qi.one, Qi.zero]
      have h1 : matVec LpMat v 1 = Qi.add (v 0) (v 1) := by
        apply qi_ext <;> simp [matVec, LpMat, Qi.add, Qi.mul, Qi.one, Qi.zero]
      have h2 :
          Qi.mul (matVec LpMat v 2) lamInv =
            Qi.add (Qi.add (v 0) (Qi.mul (Qi.neg (v 1)) lamInv)) (Qi.mul (v 2) lamInv) := by
        apply qi_ext <;> simp [matVec, LpMat, lam, lamInv, Qi.add, Qi.mul, Qi.neg, Qi.one] <;> ring
      have hlamInv_int : isInt2 lamInv := ⟨isRatInt2_neg isRatInt2_one, isRatInt2_one⟩
      constructor
      · intro hv
        refine ⟨by rw [h0]; exact hv.1, by rw [h1]; exact isInt2_add hv.1 hv.2.1, ?_⟩
        rw [h2]
        exact isInt2_add (isInt2_add hv.1 (isInt2_mul (isInt2_neg hv.2.1) hlamInv_int)) hv.2.2
      · intro hv
        have hv0 : isInt2 (v 0) := by rw [← h0]; exact hv.1
        have hv1 : isInt2 (v 1) := by
          have heq : v 1 = Qi.add (matVec LpMat v 1) (Qi.neg (v 0)) := by
            rw [h1]; apply qi_ext <;> simp [Qi.add, Qi.neg]
          rw [heq]; exact isInt2_add hv.2.1 (isInt2_neg hv0)
        refine ⟨hv0, hv1, ?_⟩
        have heq :
            Qi.mul (v 2) lamInv =
              Qi.add (Qi.mul (matVec LpMat v 2) lamInv)
                (Qi.add (Qi.neg (v 0)) (Qi.mul (v 1) lamInv)) := by
          rw [h2]; apply qi_ext <;> simp [Qi.add, Qi.mul, Qi.neg] <;> ring
        rw [heq]
        exact isInt2_add hv.2.2 (isInt2_add (isInt2_neg hv0) (isInt2_mul hv1 hlamInv_int))
    · intro hst
      have hint := (stabs_inL1_iff_isIntMat LpMat hLp_su).mp hst
      exact not_isRatInt2_neg_half (hint 2 0).1
  · have hJ0_su : inSU H_J J0Mat := by
      refine ⟨?_, ?_⟩
      · apply mat_ext; intro i j; revert j; revert i
        refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
          (apply qi_ext <;> simp [matMul, matConjT, J0Mat, H_J, Qi.add, Qi.mul, Qi.neg, Qi.conj, Qi.one, Qi.zero])
      · apply qi_ext <;> simp [matDet, J0Mat, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]
    have hJ0_int : isIntMat J0Mat := by
      intro i j; revert j; revert i
      refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_
      · exact isInt2_zero
      · exact isInt2_zero
      · exact isInt2_one
      · exact isInt2_zero
      · exact isInt2_neg isInt2_one
      · exact isInt2_zero
      · exact isInt2_one
      · exact isInt2_zero
      · exact isInt2_zero
    refine ⟨J0Mat, hJ0_su, (stabs_inL1_iff_isIntMat J0Mat hJ0_su).mpr hJ0_int, ?_⟩
    intro hst
    let v : Vec3 := fun i => if i = 2 then lam else Qi.zero
    have hv : inL0 v := by
      refine ⟨isInt2_zero, isInt2_zero, ?_⟩
      have : Qi.mul lam lamInv = Qi.one := by apply qi_ext; (simp [Qi.mul, lam, lamInv, Qi.one]; ring); simp [Qi.mul, lam, lamInv, Qi.one]
      simpa [v, this] using isInt2_one
    have hgv0 : isInt2 (matVec J0Mat v 0) := ((hst v).mp hv).1
    have h0 : matVec J0Mat v 0 = lam := by
      apply qi_ext <;> simp [matVec, J0Mat, v, Qi.add, Qi.mul, Qi.one, Qi.zero]
    rw [h0] at hgv0
    exact not_isRatInt2_neg_half hgv0.1

/-! ### Section 6: Part 3 — Exact relation between PU(2, 1) and SU(2, 1) -/

private lemma matMul_scale_left (c : Qi) (A B : Mat3) :
    matMul (matScale c A) B = matScale c (matMul A B) := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matMul, matScale, Qi.add, Qi.mul] <;> ring

private lemma matMul_scale_right (c : Qi) (A B : Mat3) :
    matMul A (matScale c B) = matScale c (matMul A B) := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matMul, matScale, Qi.add, Qi.mul] <;> ring

private lemma matConjT_scale (c : Qi) (A : Mat3) :
    matConjT (matScale c A) = matScale c.conj (matConjT A) := by
  apply mat_ext; intro i j
  apply qi_ext
  · simp [matConjT, matScale, Qi.mul, Qi.conj]
  · simp [matConjT, matScale, Qi.mul, Qi.conj]; ring

private lemma matScale_scale (c d : Qi) (A : Mat3) :
    matScale c (matScale d A) = matScale (Qi.mul c d) A := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matScale, Qi.mul] <;> ring

private lemma matScale_one (A : Mat3) : matScale Qi.one A = A := by
  apply mat_ext; intro i j
  apply qi_ext <;> simp [matScale, Qi.mul, Qi.one]

private lemma inU_scale_iff {g : Mat3} (hg : inU H_J g) (c : Qi) :
    inU H_J (matScale c g) ↔ c.norm = 1 := by
  unfold inU
  rw [matConjT_scale, matMul_scale_right, matMul_scale_left, matMul_scale_right, matScale_scale, hg]
  have hcc : Qi.mul c.conj c = ⟨c.norm, 0⟩ := by
    apply qi_ext
    · simp [Qi.mul, Qi.conj, Qi.norm]
    · simp [Qi.mul, Qi.conj]; ring
  rw [hcc]
  constructor
  · intro h
    have h11 := congrArg (fun M : Mat3 => (M 1 1).re) h
    simp [matScale, H_J, Qi.mul, Qi.one] at h11
    exact h11
  · intro hc
    rw [hc]; exact matScale_one H_J

private lemma part3_all :
    (∀ (g : Mat3) (μ : ℚ), inGU H_J g μ → ∃ c : Qi, c ≠ Qi.zero ∧ inU H_J (matScale c g)) ∧
    (∀ (g : Mat3) (c : Qi), inSU H_J g → matScale c g = matId →
      c.norm = 1 ∧ Qi.mul (Qi.mul c c) c = Qi.one) ∧
    (∀ g : Mat3, inU H_J g →
      ((∃ c : Qi, inSU H_J (matScale c g)) ↔
        ∃ w : Qi, w.norm = 1 ∧ Qi.mul (Qi.mul w w) w = matDet g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g μ ⟨hμ, hgu⟩
    have hdet_eq := congrArg matDet hgu
    rw [matDet_mul, matDet_mul, matDet_conjT, matDet_scale, matDet_HJ] at hdet_eq
    have hre := congrArg Qi.re hdet_eq
    simp only [Qi.mul, Qi.conj, Qi.neg, Qi.one] at hre
    have hnorm : (matDet g).norm = μ ^ 3 := by
      unfold Qi.norm
      have hneg : -((matDet g).re * (matDet g).re + (matDet g).im * (matDet g).im) = -(μ ^ 3) := by
        calc -((matDet g).re * (matDet g).re + (matDet g).im * (matDet g).im)
            = (matDet g).re * (-1 * (matDet g).re - -0 * (matDet g).im) -
              -(matDet g).im * (-1 * (matDet g).im + -0 * (matDet g).re) := by ring
          _ = ((μ * μ - 0 * 0) * μ - (μ * 0 + 0 * μ) * 0) * -1 -
              ((μ * μ - 0 * 0) * 0 + (μ * 0 + 0 * μ) * μ) * -0 := hre
          _ = -(μ ^ 3) := by ring
      exact neg_inj.mp hneg
    have hnorm_ne : (matDet g).norm ≠ 0 := by
      rw [hnorm]; exact pow_ne_zero 3 hμ
    let c : Qi := Qi.mul ⟨μ, 0⟩ (qiInv (matDet g))
    have hc_norm : c.norm = 1 / μ := by
      rw [qi_norm_mul, qi_norm_inv hnorm_ne, hnorm]
      have hμn : (⟨μ, 0⟩ : Qi).norm = μ * μ := by simp [Qi.norm]
      rw [hμn]
      rw [mul_one_div, div_eq_div_iff (pow_ne_zero 3 hμ) hμ]
      ring
    have hc_ne : c ≠ Qi.zero := by
      intro h0
      have hcn0 : c.norm = 0 := by rw [h0]; simp [Qi.norm, Qi.zero]
      rw [hcn0] at hc_norm
      have h10 : (0 : ℚ) = 1 := by
        have := congrArg (fun x => x * μ) hc_norm
        rw [zero_mul, one_div_mul_cancel hμ] at this
        exact this
      norm_num at h10
    refine ⟨c, hc_ne, ?_⟩
    unfold inU
    rw [matConjT_scale, matMul_scale_right, matMul_scale_left, matMul_scale_right,
        matScale_scale, hgu, matScale_scale]
    have hsc : Qi.mul (Qi.mul c.conj c) ⟨μ, 0⟩ = Qi.one := by
      have h1 : Qi.mul c.conj c = ⟨c.norm, 0⟩ := by
        apply qi_ext
        · simp [Qi.mul, Qi.conj, Qi.norm]
        · simp [Qi.mul, Qi.conj]; ring
      rw [h1, hc_norm]
      apply qi_ext <;> simp [Qi.mul, Qi.one]
      exact inv_mul_cancel₀ hμ
    rw [hsc, matScale_one]
  · intro g c hg hsc
    have hdet_eq := congrArg matDet hsc
    rw [matDet_scale, hg.2, matDet_id] at hdet_eq
    have hcube : Qi.mul (Qi.mul c c) c = Qi.one := by
      have h1 : Qi.mul (Qi.mul (Qi.mul c c) c) Qi.one = Qi.mul (Qi.mul c c) c := by
        apply qi_ext <;> simp [Qi.mul, Qi.one]
      rwa [h1] at hdet_eq
    have hnorm : c.norm = 1 := by
      have hid_u : inU H_J matId := by
        unfold inU
        have hct : matConjT matId = matId := by
          apply mat_ext; intro i j; revert j; revert i
          refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
            (apply qi_ext <;> simp [matConjT, matId, Qi.conj, Qi.one, Qi.zero])
        rw [hct, matMul_id_left, matMul_id_right]
      rw [← hsc] at hid_u
      exact (inU_scale_iff hg.1 c).mp hid_u
    exact ⟨hnorm, hcube⟩
  · intro g hg
    constructor
    · rintro ⟨c, hcu, hcdet⟩
      have hcn : c.norm = 1 := (inU_scale_iff hg c).mp hcu
      rw [matDet_scale] at hcdet
      refine ⟨c.conj, by rw [qi_norm_conj, hcn], ?_⟩
      have hc2 : c.re * c.re + c.im * c.im = 1 := hcn
      have hcube_mul :
          Qi.mul (Qi.mul (Qi.mul c.conj c.conj) c.conj)
            (Qi.mul (Qi.mul (Qi.mul c c) c) (matDet g)) = matDet g := by
        apply qi_ext <;> simp only [Qi.mul, Qi.conj]
        · calc ((c.re * c.re - -c.im * -c.im) * c.re - (c.re * -c.im + -c.im * c.re) * -c.im) *
              (((c.re * c.re - c.im * c.im) * c.re - (c.re * c.im + c.im * c.re) * c.im) * (matDet g).re -
               ((c.re * c.re - c.im * c.im) * c.im + (c.re * c.im + c.im * c.re) * c.re) * (matDet g).im) -
              ((c.re * c.re - -c.im * -c.im) * -c.im + (c.re * -c.im + -c.im * c.re) * c.re) *
              (((c.re * c.re - c.im * c.im) * c.re - (c.re * c.im + c.im * c.re) * c.im) * (matDet g).im +
               ((c.re * c.re - c.im * c.im) * c.im + (c.re * c.im + c.im * c.re) * c.re) * (matDet g).re)
              = (c.re * c.re + c.im * c.im) ^ 3 * (matDet g).re := by ring
            _ = (matDet g).re := by rw [hc2]; ring
        · calc ((c.re * c.re - -c.im * -c.im) * c.re - (c.re * -c.im + -c.im * c.re) * -c.im) *
              (((c.re * c.re - c.im * c.im) * c.re - (c.re * c.im + c.im * c.re) * c.im) * (matDet g).im +
               ((c.re * c.re - c.im * c.im) * c.im + (c.re * c.im + c.im * c.re) * c.re) * (matDet g).re) +
              ((c.re * c.re - -c.im * -c.im) * -c.im + (c.re * -c.im + -c.im * c.re) * c.re) *
              (((c.re * c.re - c.im * c.im) * c.re - (c.re * c.im + c.im * c.re) * c.im) * (matDet g).re -
               ((c.re * c.re - c.im * c.im) * c.im + (c.re * c.im + c.im * c.re) * c.re) * (matDet g).im)
              = (c.re * c.re + c.im * c.im) ^ 3 * (matDet g).im := by ring
            _ = (matDet g).im := by rw [hc2]; ring
      rw [hcdet] at hcube_mul
      have h1 : Qi.mul (Qi.mul (Qi.mul c.conj c.conj) c.conj) Qi.one =
          Qi.mul (Qi.mul c.conj c.conj) c.conj := by
        apply qi_ext <;> simp [Qi.mul, Qi.one]
      rw [h1] at hcube_mul
      exact hcube_mul
    · rintro ⟨w, hwn, hwcube⟩
      refine ⟨w.conj, (inU_scale_iff hg w.conj).mpr (by rw [qi_norm_conj, hwn]), ?_⟩
      rw [matDet_scale, ← hwcube]
      have hw : w.re * w.re + w.im * w.im = 1 := hwn
      apply qi_ext <;> simp only [Qi.mul, Qi.conj, Qi.one]
      · calc ((w.re * w.re - -w.im * -w.im) * w.re - (w.re * -w.im + -w.im * w.re) * -w.im) *
            ((w.re * w.re - w.im * w.im) * w.re - (w.re * w.im + w.im * w.re) * w.im) -
            ((w.re * w.re - -w.im * -w.im) * -w.im + (w.re * -w.im + -w.im * w.re) * w.re) *
            ((w.re * w.re - w.im * w.im) * w.im + (w.re * w.im + w.im * w.re) * w.re)
            = (w.re * w.re + w.im * w.im) ^ 3 := by ring
          _ = 1 := by rw [hw]; ring
      · ring

/-! ### Section 7: Part 4 — Non-lifting projective stabilizer via `(3 + 4i) / 5` -/

private lemma mod5_cube_zero (x : ℤ) (hx : (x ^ 3) % 5 = 0) : x % 5 = 0 := by
  have hpow : (x ^ 3) % 5 = ((x % 5) * ((x % 5) * (x % 5))) % 5 := by
    rw [show x ^ 3 = x * (x * x) by ring, Int.mul_emod, Int.mul_emod x x]
    simp [Int.mul_emod]
  rw [hpow] at hx
  have hcases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h <;> rw [h] at hx <;> omega

private lemma descent_345 :
    ∀ n : ℕ, ∀ p q r : ℤ, r.natAbs = n → r ≠ 0 →
      5 * (p ^ 3 - 3 * p * q ^ 2) = 3 * r ^ 3 →
      5 * (3 * p ^ 2 * q - q ^ 3) = 4 * r ^ 3 → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q r hrn hr0 hre him
    have hr3 : (r ^ 3) % 5 = 0 := by omega
    have hr5 : 5 ∣ r := Int.dvd_of_emod_eq_zero (mod5_cube_zero r hr3)
    rcases hr5 with ⟨r', rfl⟩
    have hr'0 : r' ≠ 0 := fun h => hr0 (by simp [h])
    have hp1 : p ^ 3 - 3 * p * q ^ 2 = 75 * r' ^ 3 := by
      have : 5 * (p ^ 3 - 3 * p * q ^ 2) = 5 * (75 * r' ^ 3) := by
        rw [hre]; ring
      omega
    have hp2 : 3 * p ^ 2 * q - q ^ 3 = 100 * r' ^ 3 := by
      have : 5 * (3 * p ^ 2 * q - q ^ 3) = 5 * (100 * r' ^ 3) := by
        rw [him]; ring
      omega
    have hplus : (p + 2 * q) ^ 3 % 5 = 0 := by
      have hid : (p + 2 * q) ^ 3 =
          (p ^ 3 - 3 * p * q ^ 2) + 2 * (3 * p ^ 2 * q - q ^ 3) + 5 * (3 * p * q ^ 2 + 2 * q ^ 3) := by
        ring
      rw [hid, hp1, hp2]; omega
    have hminus : (p - 2 * q) ^ 3 % 5 = 0 := by
      have hid : (p - 2 * q) ^ 3 =
          (p ^ 3 - 3 * p * q ^ 2) - 2 * (3 * p ^ 2 * q - q ^ 3) + 5 * (3 * p * q ^ 2 - 2 * q ^ 3) := by
        ring
      rw [hid, hp1, hp2]; omega
    have h1 : (p + 2 * q) % 5 = 0 := mod5_cube_zero _ hplus
    have h2 : (p - 2 * q) % 5 = 0 := mod5_cube_zero _ hminus
    have hp5 : 5 ∣ p := Int.dvd_of_emod_eq_zero (by omega)
    have hq5 : 5 ∣ q := Int.dvd_of_emod_eq_zero (by omega)
    rcases hp5 with ⟨p', rfl⟩
    rcases hq5 with ⟨q', rfl⟩
    have hlt : r'.natAbs < n := by
      have h5 : (5 : ℤ).natAbs = 5 := rfl
      rw [← hrn, Int.natAbs_mul, h5]
      have : r'.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr'0
      omega
    have hre' : 5 * (p' ^ 3 - 3 * p' * q' ^ 2) = 3 * r' ^ 3 := by
      have : 125 * (5 * (p' ^ 3 - 3 * p' * q' ^ 2)) = 125 * (3 * r' ^ 3) := by
        calc 125 * (5 * (p' ^ 3 - 3 * p' * q' ^ 2))
            = 5 * ((5 * p') ^ 3 - 3 * (5 * p') * (5 * q') ^ 2) := by ring
          _ = 3 * (5 * r') ^ 3 := hre
          _ = 125 * (3 * r' ^ 3) := by ring
      omega
    have him' : 5 * (3 * p' ^ 2 * q' - q' ^ 3) = 4 * r' ^ 3 := by
      have : 125 * (5 * (3 * p' ^ 2 * q' - q' ^ 3)) = 125 * (4 * r' ^ 3) := by
        calc 125 * (5 * (3 * p' ^ 2 * q' - q' ^ 3))
            = 5 * (3 * (5 * p') ^ 2 * (5 * q') - (5 * q') ^ 3) := by ring
          _ = 4 * (5 * r') ^ 3 := him
          _ = 125 * (4 * r' ^ 3) := by ring
      omega
    exact ih r'.natAbs hlt p' q' r' rfl hr'0 hre' him'

private lemma not_cube_345 :
    ¬ ∃ w : Qi, w.norm = 1 ∧ Qi.mul (Qi.mul w w) w = ⟨3 / 5, 4 / 5⟩ := by
  rintro ⟨w, _, hcube⟩
  have hre := congrArg Qi.re hcube
  have him := congrArg Qi.im hcube
  simp only [Qi.mul] at hre him
  let d1 : ℕ := w.re.den
  let d2 : ℕ := w.im.den
  let p : ℤ := w.re.num * (d2 : ℤ)
  let q : ℤ := w.im.num * (d1 : ℤ)
  let r : ℤ := (d1 : ℤ) * (d2 : ℤ)
  have hd1 : (d1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.re.den_nz
  have hd2 : (d2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr w.im.den_nz
  have hr0 : r ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr w.re.den_nz) (Int.ofNat_ne_zero.mpr w.im.den_nz)
  have hwr0 : w.re = (w.re.num : ℚ) / (d1 : ℚ) := (Rat.num_div_den w.re).symm
  have hwi0 : w.im = (w.im.num : ℚ) / (d2 : ℚ) := (Rat.num_div_den w.im).symm
  have hwr : w.re = (p : ℚ) / (r : ℚ) := by
    rw [hwr0]; simp only [p, r]; push_cast
    rw [div_eq_div_iff hd1 (mul_ne_zero hd1 hd2)]; ring
  have hwi : w.im = (q : ℚ) / (r : ℚ) := by
    rw [hwi0]; simp only [q, r]; push_cast
    rw [div_eq_div_iff hd2 (mul_ne_zero hd1 hd2)]; ring
  have hrq : (r : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hr0
  have hr3_ne : (r : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 hrq
  have hre_q : 5 * ((p : ℚ) ^ 3 - 3 * (p : ℚ) * (q : ℚ) ^ 2) = 3 * (r : ℚ) ^ 3 := by
    rw [hwr, hwi] at hre
    have h1 : ((p : ℚ) ^ 3 - 3 * (p : ℚ) * (q : ℚ) ^ 2) / (r : ℚ) ^ 3 = 3 / 5 := by
      rw [← hre]; ring
    have h2 := (div_eq_div_iff hr3_ne (by norm_num : (5 : ℚ) ≠ 0)).mp h1
    calc 5 * ((p : ℚ) ^ 3 - 3 * (p : ℚ) * (q : ℚ) ^ 2)
        = ((p : ℚ) ^ 3 - 3 * (p : ℚ) * (q : ℚ) ^ 2) * 5 := by ring
      _ = 3 * (r : ℚ) ^ 3 := h2
  have him_q : 5 * (3 * (p : ℚ) ^ 2 * (q : ℚ) - (q : ℚ) ^ 3) = 4 * (r : ℚ) ^ 3 := by
    rw [hwr, hwi] at him
    have h1 : (3 * (p : ℚ) ^ 2 * (q : ℚ) - (q : ℚ) ^ 3) / (r : ℚ) ^ 3 = 4 / 5 := by
      rw [← him]; ring
    have h2 := (div_eq_div_iff hr3_ne (by norm_num : (5 : ℚ) ≠ 0)).mp h1
    calc 5 * (3 * (p : ℚ) ^ 2 * (q : ℚ) - (q : ℚ) ^ 3)
        = (3 * (p : ℚ) ^ 2 * (q : ℚ) - (q : ℚ) ^ 3) * 5 := by ring
      _ = 4 * (r : ℚ) ^ 3 := h2
  exact descent_345 r.natAbs p q r rfl hr0 (by exact_mod_cast hre_q) (by exact_mod_cast him_q)

private def diag345 : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.one
    | 1, 1 => ⟨3 / 5, 4 / 5⟩
    | 2, 2 => Qi.one
    | _, _ => Qi.zero

private lemma part4_all :
    ∃ g : Mat3,
      inU H_J g ∧ isIntMat g ∧ stabs inStd g ∧ stabs inL0 g ∧ stabs inL1 g ∧
      ∀ c : Qi, ¬ inSU H_J (matScale c g) := by
  have hu : inU H_J diag345 := by
    apply mat_ext; intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      (apply qi_ext <;> simp [matMul, matConjT, diag345, H_J, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero] <;> ring)
  have hu_int : isInt2 ⟨3 / 5, 4 / 5⟩ :=
    ⟨(isRatInt2_iff _).mpr ⟨3, 5, by omega, by norm_num⟩,
     (isRatInt2_iff _).mpr ⟨4, 5, by omega, by norm_num⟩⟩
  have hu_conj_int : isInt2 ⟨3 / 5, -4 / 5⟩ :=
    ⟨(isRatInt2_iff _).mpr ⟨3, 5, by omega, by norm_num⟩,
     (isRatInt2_iff _).mpr ⟨-4, 5, by omega, by norm_num⟩⟩
  have hint : isIntMat diag345 := by
    intro i j; revert j; revert i
    refine fin3_cases ?_ ?_ ?_ <;> refine fin3_cases ?_ ?_ ?_ <;>
      first | exact isInt2_zero | exact isInt2_one | exact hu_int
  have hvec : ∀ v : Vec3,
      matVec diag345 v 0 = v 0 ∧
      matVec diag345 v 1 = Qi.mul ⟨3 / 5, 4 / 5⟩ (v 1) ∧
      matVec diag345 v 2 = v 2 := by
    intro v
    refine ⟨?_, ?_, ?_⟩ <;>
      (apply qi_ext <;> simp [matVec, diag345, Qi.add, Qi.mul, Qi.one, Qi.zero])
  have h1_iff : ∀ z : Qi, isInt2 z ↔ isInt2 (Qi.mul ⟨3 / 5, 4 / 5⟩ z) := by
    intro z
    constructor
    · exact isInt2_mul hu_int
    · intro hz
      have h := isInt2_mul hu_conj_int hz
      have heq : Qi.mul ⟨3 / 5, -4 / 5⟩ (Qi.mul ⟨3 / 5, 4 / 5⟩ z) = z := by
        apply qi_ext <;> simp [Qi.mul] <;> ring
      rwa [heq] at h
  refine ⟨diag345, hu, hint, ?_, ?_, ?_, ?_⟩
  · intro v; rcases hvec v with ⟨h0, h1, h2⟩
    unfold inStd; rw [h0, h1, h2, ← h1_iff]
  · intro v; rcases hvec v with ⟨h0, h1, h2⟩
    unfold inL0; rw [h0, h1, h2, ← h1_iff]
  · intro v; rcases hvec v with ⟨h0, h1, h2⟩
    unfold inL1; rw [h0, h1, h2, ← h1_iff]
  · intro c hsu
    have hdet : matDet diag345 = ⟨3 / 5, 4 / 5⟩ := by
      apply qi_ext <;> simp [matDet, diag345, Qi.add, Qi.mul, Qi.neg, Qi.one, Qi.zero]
    have hlift := (part3_all.2.2 diag345 hu).mp ⟨c, hsu⟩
    rw [hdet] at hlift
    exact not_cube_345 hlift

/-! ### Section 8: Part 5 — Even-dimension PU(1, 1) alcove-swapping witness -/

private def g2Mat : Mat2 :=
  fun i j =>
    match i, j with
    | 0, 0 => Qi.zero
    | 0, 1 => ⟨1 / 2, -1 / 2⟩
    | 1, 0 => ⟨1, -1⟩
    | 1, 1 => Qi.zero

private lemma not_sq_i : ¬ ∃ c : Qi, Qi.mul c c = ⟨0, 1⟩ := by
  rintro ⟨c, hc⟩
  have hre := congrArg Qi.re hc
  have him := congrArg Qi.im hc
  simp only [Qi.mul] at hre him
  have hsq : (c.re - c.im) * (c.re + c.im) = 0 := by
    calc (c.re - c.im) * (c.re + c.im) = c.re * c.re - c.im * c.im := by ring
      _ = 0 := hre
  have h2a : 2 * c.re ^ 2 = 1 := by
    rcases mul_eq_zero.mp hsq with h | h
    · have heq : c.im = c.re := (sub_eq_zero.mp h).symm
      rw [heq] at him
      calc 2 * c.re ^ 2 = c.re * c.re + c.re * c.re := by ring
        _ = 1 := him
    · have heq : c.im = -c.re := eq_neg_of_add_eq_zero_right h
      rw [heq] at him
      have hneg : 2 * c.re ^ 2 = -1 := by
        have : -(2 * c.re ^ 2) = 1 := by
          calc -(2 * c.re ^ 2) = c.re * -c.re + -c.re * c.re := by ring
            _ = 1 := him
        exact neg_eq_iff_eq_neg.mp this
      have hnonneg : (0 : ℚ) ≤ 2 * c.re ^ 2 := mul_nonneg (by norm_num) (sq_nonneg c.re)
      rw [hneg] at hnonneg
      exact absurd hnonneg (by norm_num)
  have hd_ne : (c.re.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c.re.den_nz
  have hrat : 2 * ((c.re.num : ℚ) / (c.re.den : ℚ)) ^ 2 = 1 := by
    rwa [Rat.num_div_den]
  have hint_q : 2 * (c.re.num : ℚ) ^ 2 = (c.re.den : ℚ) ^ 2 := by
    have h1 : (2 * (c.re.num : ℚ) ^ 2) / (c.re.den : ℚ) ^ 2 = 1 / 1 := by
      rw [div_pow] at hrat
      rw [mul_div_assoc, hrat]; ring
    have h2 := (div_eq_div_iff (pow_ne_zero 2 hd_ne) (by norm_num : (1 : ℚ) ≠ 0)).mp h1
    simpa using h2
  have hint : 2 * c.re.num ^ 2 = (c.re.den : ℤ) ^ 2 := by exact_mod_cast hint_q
  have hden_even : 2 ∣ c.re.den := by
    have h2 : ((c.re.den : ℤ) ^ 2) % 2 = 0 := by omega
    have hsq2 : ((c.re.den : ℤ) ^ 2) % 2 = ((c.re.den : ℤ) % 2) * ((c.re.den : ℤ) % 2) % 2 := by
      rw [sq, Int.mul_emod]
    have hmod : (c.re.den : ℤ) % 2 = 0 ∨ (c.re.den : ℤ) % 2 = 1 := by omega
    rcases hmod with hm | hm
    · exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [hm] at hsq2; omega
  rcases hden_even with ⟨k, hk⟩
  have hnum_even : 2 ∣ c.re.num.natAbs := by
    have h2 : 2 * c.re.num ^ 2 = 4 * (k : ℤ) ^ 2 := by
      rw [hk] at hint; push_cast at hint
      calc 2 * c.re.num ^ 2 = (2 * (k : ℤ)) ^ 2 := hint
        _ = 4 * (k : ℤ) ^ 2 := by ring
    have h3 : (c.re.num ^ 2) % 2 = 0 := by omega
    have hsq2 : (c.re.num ^ 2) % 2 = (c.re.num % 2) * (c.re.num % 2) % 2 := by
      rw [sq, Int.mul_emod]
    have hmod : c.re.num % 2 = 0 ∨ c.re.num % 2 = 1 := by omega
    rcases hmod with hm | hm
    · exact Nat.dvd_of_mod_eq_zero (by omega)
    · rw [hm] at hsq2; omega
  have hcop := c.re.reduced
  have hdvd1 : 2 ∣ Nat.gcd c.re.num.natAbs c.re.den :=
    Nat.dvd_gcd hnum_even ⟨k, hk⟩
  rw [hcop.gcd_eq_one] at hdvd1
  omega

private lemma part5_all :
    ∃ g : Mat2,
      inU2 g ∧
      (∃ c : Qi, c.norm = 1 ∧ mat2Mul g g = mat2Scale c mat2Id) ∧
      stabs2 inIwahori2 g ∧
      ¬ stabs2 inStd2 g ∧
      ∀ c : Qi, ¬ inSU2 (mat2Scale c g) := by
  refine ⟨g2Mat, ?_, ?_, ?_, ?_, ?_⟩
  · funext i j; revert j; revert i
    refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;>
      (apply qi_ext <;> simp [mat2Mul, mat2ConjT, g2Mat, H2, Qi.add, Qi.mul, Qi.conj, Qi.one, Qi.zero] <;> ring)
  · refine ⟨⟨0, -1⟩, by simp [Qi.norm], ?_⟩
    funext i j; revert j; revert i
    refine fin2_cases ?_ ?_ <;> refine fin2_cases ?_ ?_ <;>
      (apply qi_ext <;> simp [mat2Mul, mat2Scale, mat2Id, g2Mat, Qi.add, Qi.mul, Qi.one, Qi.zero] <;> ring)
  · intro v
    have h0 : mat2Vec g2Mat v 0 = Qi.mul (v 1) ⟨1 / 2, -1 / 2⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2Mat, Qi.add, Qi.mul, Qi.zero] <;> ring
    have h1 : Qi.mul (mat2Vec g2Mat v 1) ⟨1 / 2, -1 / 2⟩ = Qi.mul (v 0) ⟨0, -1⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2Mat, Qi.add, Qi.mul, Qi.zero] <;> ring
    have hi : isInt2 ⟨0, 1⟩ := ⟨isRatInt2_zero, isRatInt2_one⟩
    have hmi : isInt2 ⟨0, -1⟩ := ⟨isRatInt2_zero, isRatInt2_neg isRatInt2_one⟩
    have hmi_iff : ∀ z : Qi, isInt2 z ↔ isInt2 (Qi.mul z ⟨0, -1⟩) := by
      intro z
      constructor
      · exact fun hz => isInt2_mul hz hmi
      · intro hz
        have h := isInt2_mul hz hi
        have heq : Qi.mul (Qi.mul z ⟨0, -1⟩) ⟨0, 1⟩ = z := by
          apply qi_ext <;> simp [Qi.mul]
        rwa [heq] at h
    unfold inIwahori2
    rw [h0, h1, ← hmi_iff (v 0)]
    exact and_comm
  · intro hst
    let v : Vec2 := fun i => if i = 1 then Qi.one else Qi.zero
    have hv : inStd2 v := ⟨isInt2_zero, isInt2_one⟩
    have hgv0 : isInt2 (mat2Vec g2Mat v 0) := ((hst v).mp hv).1
    have h0 : mat2Vec g2Mat v 0 = ⟨1 / 2, -1 / 2⟩ := by
      apply qi_ext <;> simp [mat2Vec, g2Mat, v, Qi.add, Qi.mul, Qi.one, Qi.zero]
    rw [h0] at hgv0
    exact not_isRatInt2_half hgv0.1
  · intro c ⟨_, hdet⟩
    have hsq : Qi.mul (Qi.mul c c) ⟨0, 1⟩ = Qi.one := by
      have heq : mat2Det (mat2Scale c g2Mat) = Qi.mul (Qi.mul c c) ⟨0, 1⟩ := by
        apply qi_ext <;> simp [mat2Det, mat2Scale, g2Mat, Qi.add, Qi.mul, Qi.neg, Qi.zero] <;> ring
      rwa [heq] at hdet
    have hci : Qi.mul c.conj c.conj = ⟨0, 1⟩ := by
      have hre := congrArg Qi.re hsq
      have him := congrArg Qi.im hsq
      simp only [Qi.mul, Qi.one] at hre him
      apply qi_ext <;> simp only [Qi.mul, Qi.conj]
      · calc c.re * c.re - -c.im * -c.im
            = (c.re * c.re - c.im * c.im) * 1 + (c.re * c.im + c.im * c.re) * 0 := by ring
          _ = 0 := him
      · calc c.re * -c.im + -c.im * c.re
            = (c.re * c.re - c.im * c.im) * 0 - (c.re * c.im + c.im * c.re) * 1 := by ring
          _ = 1 := hre
    exact not_sq_i ⟨c.conj, hci⟩

end OMA.P_mo_514014

theorem OMA.solution : type_of% @OMA.S_mo_514014.main :=
  ⟨⟨OMA.P_mo_514014.part1_lam_eq,
    OMA.P_mo_514014.part1_lam_pi,
    OMA.P_mo_514014.stabs_inL1_iff_isIntMat,
    OMA.P_mo_514014.part1_conj⟩,
   OMA.P_mo_514014.part2_all,
   OMA.P_mo_514014.part3_all,
   OMA.P_mo_514014.part4_all,
   OMA.P_mo_514014.part5_all⟩
