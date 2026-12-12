import OMAStatements.S_oeis_a351657
import Mathlib


open OMA.S_oeis_a351657

namespace OMA.A351657Proof

open Polynomial

noncomputable def q0 (R : Type*) [CommRing R] (r : ℕ) : R[X] :=
  X ^ (r + 1) - 2 * X ^ r + 1

lemma qw (r T : ℕ) :
    IsPeriod r T ↔ 0 < T ∧ state r T = state r 0 := by
  constructor
  · rintro ⟨hT, h⟩
    exact ⟨hT, by simpa using h 0⟩
  · rintro ⟨hT, h⟩
    refine ⟨hT, ?_⟩
    intro t
    induction t with
    | zero => simpa using h
    | succ t ih => simp [Nat.succ_add, state, ih]

noncomputable def q1 {r : ℕ} (v : Fin r → ZMod r) : (ZMod r)[X] :=
  ofFn r (fun i => v i.rev)

noncomputable def q2 {r : ℕ} (v : Fin r → ZMod r) : (ZMod r)[X] :=
  (X - 2) * q1 v + C (∑ i, v i)

lemma qx {r : ℕ} (v : Fin r → ZMod r) (i : Fin r) :
    (q1 v).coeff i = v i.rev := by
  simp [q1]

lemma qp (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    q1 (step v) = X * q1 v - C (v 0) * X ^ (n + 1) +
      C (∑ i, v i) := by
  ext j
  cases j with
  | zero => simp [q1, step, Fin.rev]
  | succ j =>
    by_cases hj : j < n
    · have hj1 : j + 1 < n + 1 := by omega
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_mul,
        coeff_C, Nat.succ_ne_zero, ite_false, add_zero]
      unfold q1
      rw [ofFn_coeff_eq_val_of_lt _ hj1, ofFn_coeff_eq_val_of_lt _ (by omega)]
      simp only [step, Fin.rev, Fin.val_mk]
      rw [dif_pos (by omega), if_neg (by omega)]
      simp only [mul_zero, sub_zero]
      congr 1
      apply Fin.ext
      simp
      omega
    · by_cases hje : j = n
      · subst j
        simp [q1, ofFn_coeff_eq_zero_of_ge, Fin.rev]
      · have hnj : n + 1 ≤ j := by omega
        simp [q1, ofFn_coeff_eq_zero_of_ge, hnj, show n + 1 ≤ j + 1 by omega, hje]

lemma qy (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    (∑ i, step v i) = 2 * (∑ i, v i) - v 0 := by
  have h : ∀ i : Fin n, step v i.castSucc = v i.succ := by
    intro i
    simp [step, i.isLt]
    rfl
  have hl : step v (Fin.last n) = ∑ i, v i := by simp [step]
  rw [Fin.sum_univ_castSucc (f := step v)]
  simp only [h, hl]
  rw [Fin.sum_univ_succ (f := v)]
  ring

lemma qq (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    q2 (step v) = X * q2 v - C (v 0) * q0 (ZMod (n + 1)) (n + 1) := by
  rw [q2, qp, qy]
  simp only [map_sub, map_mul, map_ofNat]
  unfold q2 q0
  rw [pow_succ]
  ring

lemma qi (n : ℕ) : q1 (state (n + 1) 0) = 1 := by
  ext j
  by_cases hj : j < n + 1
  · simp only [q1, ofFn_coeff_eq_val_of_lt _ hj, state, Fin.rev, Fin.val_mk,
      coeff_one]
    by_cases h0 : j = 0
    · simp [h0]
    · simp [h0, show n - j ≠ n by omega]
  · unfold q1
    rw [ofFn_coeff_eq_zero_of_ge _ (by omega : n + 1 ≤ j)]
    symm
    exact coeff_eq_zero_of_natDegree_lt (by simpa using (show 0 < j by omega))

lemma qu (n : ℕ) : (∑ i, state (n + 1) 0 i) = 1 := by
  have h : ∀ i : Fin n, state (n + 1) 0 i.castSucc = 0 := by
    intro i
    simp only [state, Fin.val_castSucc]
    rw [if_neg (by omega)]
  rw [Fin.sum_univ_castSucc (f := state (n + 1) 0)]
  simp only [h, Finset.sum_const_zero, zero_add]
  simp [state]

lemma qa (n : ℕ) : q2 (state (n + 1) 0) = X - 1 := by
  rw [q2, qi, qu]
  simp only [map_one, mul_one]
  ring

lemma qh {r : ℕ} :
    Function.Injective (@q2 r) := by
  intro v w h
  have hs : (∑ i, v i) = ∑ i, w i := by
    have he := congrArg (eval 2) h
    simpa only [q2, eval_add, eval_sub, eval_ofNat, eval_mul, eval_X, eval_one, eval_C,
      sub_self, zero_mul, zero_add] using he
  have hp : q1 v = q1 w := by
    apply (monic_X_sub_C (2 : ZMod r)).isRegular.left
    change (X - 2) * q1 v = (X - 2) * q1 w
    unfold q2 at h
    rw [hs] at h
    exact add_right_cancel h
  have hv := injective_ofFn r hp
  funext i
  have he := congrFun hv i.rev
  simpa using he

lemma qd (n : ℕ) (v : Fin (n + 1) → ZMod (n + 1)) :
    (q2 v).natDegree ≤ n + 1 := by
  have hb : (q1 v).natDegree ≤ n := by
    have := ofFn_natDegree_lt (by omega : 1 ≤ n + 1) (fun i => v i.rev)
    exact Nat.le_of_lt_succ this
  have hx : (X - 2 : (ZMod (n + 1))[X]).natDegree ≤ 1 := by compute_degree
  unfold q2
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_mul_le).trans (by omega)) (by rw [natDegree_C]; omega))

lemma q3 {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (q0 R r).natDegree = r + 1 := by
  have h : (2 * (X : R[X]) ^ r).natDegree ≤ r := by compute_degree
  have hs : ((X : R[X]) ^ (r + 1) - 2 * X ^ r).natDegree = r + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp_all
  unfold q0
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact hs
  · rw [hs]; simp

lemma q4 {R : Type*} [CommRing R] [Nontrivial R] (r : ℕ) :
    (q0 R r).Monic := by
  rw [Monic, leadingCoeff, q3]
  simp [q0, coeff_one]

abbrev A (R : Type*) [CommRing R] (r : ℕ) := AdjoinRoot (q0 R r)

noncomputable def root (R : Type*) [CommRing R] (r : ℕ) : A R r :=
  AdjoinRoot.root (q0 R r)

lemma qb {R : Type*} [CommRing R] (r : ℕ) :
    root R r ^ (r + 1) = 2 * root R r ^ r - 1 := by
  have h := AdjoinRoot.mk_self (f := q0 R r)
  change (AdjoinRoot.mk (q0 R r))
    (X ^ (r + 1) - 2 * X ^ r + 1) = 0 at h
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one] at h
  change root R r ^ (r + 1) - 2 * root R r ^ r + 1 = 0 at h
  linear_combination h

lemma q9 (n t : ℕ) :
    AdjoinRoot.mk (q0 (ZMod (n + 1)) (n + 1))
      (q2 (state (n + 1) t)) =
        root (ZMod (n + 1)) (n + 1) ^ t * (root (ZMod (n + 1)) (n + 1) - 1) := by
  induction t with
  | zero => simp [qa, root]
  | succ t ih =>
    rw [state, qq]
    simp only [map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero, ih]
    change root _ _ * (root _ _ ^ t * (root _ _ - 1)) = _
    rw [pow_succ]
    ring

lemma qk (n T : ℕ) [Nontrivial (ZMod (n + 1))] :
    IsPeriod (n + 1) T ↔ 0 < T ∧
      root (ZMod (n + 1)) (n + 1) ^ T * (root (ZMod (n + 1)) (n + 1) - 1) =
        root (ZMod (n + 1)) (n + 1) - 1 := by
  rw [qw]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    have he := q9 n T
    rw [h, qa] at he
    simpa [root] using he.symm
  · intro h
    apply qh
    have he : AdjoinRoot.mk (q0 (ZMod (n + 1)) (n + 1))
        (q2 (state (n + 1) T) - q2 (state (n + 1) 0)) = 0 := by
      rw [map_sub, q9, q9]
      simpa using sub_eq_zero.mpr h
    apply sub_eq_zero.mp
    by_contra hn
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (q4 (n + 1)) hn _ he
    rw [q3]
    exact lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt
      (by have := qd n (state (n + 1) T); omega)
      (by have := qd n (state (n + 1) 0); omega))

lemma q7 (m r : ℕ) : (m : A (ZMod m) r) = 0 := by
  have h := congrArg (AdjoinRoot.of (q0 (ZMod m) r)) (ZMod.natCast_self m)
  simpa only [map_natCast, map_zero] using h

lemma q8 (r : ℕ) : root (ZMod 2) r ^ (r + 1) = 1 := by
  have h := qb (R := ZMod 2) r
  have h2 := q7 2 r
  linear_combination h + (root (ZMod 2) r ^ r - 1) * h2

lemma qc (r d : ℕ) (hr : 2 ≤ r) (hd : 0 < d) (hdr : d < r + 1) :
    (root (ZMod 2) r ^ d - 1) * (root (ZMod 2) r - 1) ≠ 0 := by
  by_cases h : d < r
  · have hn : ((X : (ZMod 2)[X]) ^ d - 1) * (X - 1) ≠ 0 := by
      apply mul_ne_zero
      · exact X_pow_sub_C_ne_zero hd 1
      · exact X_sub_C_ne_zero 1
    have hb : (((X : (ZMod 2)[X]) ^ d - 1) * (X - 1)).natDegree <
        (q0 (ZMod 2) r).natDegree := by
      rw [q3]
      have : (((X : (ZMod 2)[X]) ^ d - 1) * (X - 1)).natDegree ≤ d + 1 := by
        compute_degree
      omega
    simpa [root] using AdjoinRoot.mk_ne_zero_of_natDegree_lt
      (q4 r) hn hb
  · have he : d = r := by omega
    subst d
    have hn : (X ^ r + X : (ZMod 2)[X]) ≠ 0 := by
      intro hz
      have hc := congrArg (fun p : (ZMod 2)[X] => p.coeff r) hz
      simp [coeff_X, show 1 ≠ r by omega] at hc
    have hb : (X ^ r + X : (ZMod 2)[X]).natDegree <
        (q0 (ZMod 2) r).natDegree := by
      rw [q3]
      have : (X ^ r + X : (ZMod 2)[X]).natDegree ≤ r := by compute_degree; omega
      omega
    have hn' : root (ZMod 2) r ^ r + root (ZMod 2) r ≠ 0 := by
      simpa [root] using AdjoinRoot.mk_ne_zero_of_natDegree_lt
        (q4 r) hn hb
    intro hz
    apply hn'
    have hp := q8 r
    rw [pow_succ] at hp
    have h2 := q7 2 r
    linear_combination hp - hz + h2

lemma qv {S : Type*} [Monoid S] (t a : S) (D q : ℕ)
    (h : t ^ D * a = a) : t ^ (D * q) * a = a := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, pow_add, mul_assoc, h, ih]

lemma qm {S : Type*} [Monoid S] (t a : S) (D T : ℕ)
    (h : t ^ D * a = a) : t ^ T * a = t ^ (T % D) * a := by
  conv_lhs => rw [← Nat.mod_add_div T D]
  rw [pow_add, mul_assoc, qv t a D (T / D) h]

lemma ql (r T : ℕ) (hr : 2 ≤ r)
    (h : root (ZMod 2) r ^ T * (root (ZMod 2) r - 1) = root (ZMod 2) r - 1) :
    r + 1 ∣ T := by
  have hp : root (ZMod 2) r ^ (r + 1) * (root (ZMod 2) r - 1) =
      root (ZMod 2) r - 1 := by rw [q8, one_mul]
  rw [qm _ _ (r + 1) T hp] at h
  apply Nat.dvd_of_mod_eq_zero
  by_contra hz
  apply qc r (T % (r + 1)) hr (Nat.pos_of_ne_zero hz)
    (Nat.mod_lt _ (by omega))
  linear_combination h

noncomputable def q6 {m : ℕ} (hm : 2 ∣ m) (r : ℕ) :
    A (ZMod m) r →+* A (ZMod 2) r :=
  AdjoinRoot.map (ZMod.castHom hm (ZMod 2))
    (q0 (ZMod m) r) (q0 (ZMod 2) r)
    (by simp [q0])

@[simp] lemma qf {m : ℕ} (hm : 2 ∣ m) (r : ℕ) :
    q6 hm r (root (ZMod m) r) = root (ZMod 2) r := by
  simp [q6, AdjoinRoot.map, root]

lemma qr {m : ℕ} (hm : 2 ∣ m) (r : ℕ) (p : (ZMod m)[X]) :
    q6 hm r (AdjoinRoot.mk (q0 (ZMod m) r) p) =
      AdjoinRoot.mk (q0 (ZMod 2) r) (p.map (ZMod.castHom hm (ZMod 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [q6, AdjoinRoot.map, AdjoinRoot.lift_mk, eval₂_C,
      RingHom.comp_apply, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, AdjoinRoot.mk_X,
      AdjoinRoot.lift_root]
    rfl

lemma qj {m n : ℕ} [NeZero m] (hm : 2 ∣ m) (hn : 0 < n)
    (hd : 2 * n ∣ m) (z : ZMod m) (hz : (n : ZMod m) * z = 0) :
    ZMod.castHom hm (ZMod 2) z = 0 := by
  have hd' : m ∣ n * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using hz
  have hc : 2 ∣ z.val := by
    apply Nat.dvd_of_mul_dvd_mul_left hn
    simpa [Nat.mul_comm] using hd.trans hd'
  rw [← ZMod.natCast_zmod_val z, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hc

lemma qe {m n : ℕ} [NeZero m] [Nontrivial (ZMod m)]
    (hm : 2 ∣ m) (hn : 0 < n) (hd : 2 * n ∣ m) (r : ℕ)
    (a : A (ZMod m) r) (ha : (n : A (ZMod m) r) * a = 0) :
    q6 hm r a = 0 := by
  let f := q0 (ZMod m) r
  let H := AdjoinRoot.modByMonicHom (q4 (R := ZMod m) r)
  have hs : (n : ZMod m) • a = 0 := by
    simpa only [Algebra.smul_def, map_natCast] using ha
  have hp : (n : ZMod m) • H a = 0 := by
    simpa only [map_smul, map_zero] using congrArg H hs
  have hmap : (H a).map (ZMod.castHom hm (ZMod 2)) = 0 := by
    ext i
    have hc := congrArg (fun p : (ZMod m)[X] => p.coeff i) hp
    simp only [coeff_smul, smul_eq_mul, coeff_zero] at hc
    simpa using qj hm hn hd ((H a).coeff i) hc
  have he : AdjoinRoot.mk f (H a) = a := AdjoinRoot.mk_leftInverse _ a
  rw [← he, qr, hmap, map_zero]

def q5 {S : Type*} [CommRing S] (b : S) : ℕ → S
  | 0 => b
  | s + 1 => q5 b s + 2 ^ s * (q5 b s) ^ 2

lemma qo {S : Type*} [CommRing S] (t b : S) (L : ℕ)
    (h : t ^ L = 1 + 2 * b) (s : ℕ) :
    t ^ (L * 2 ^ s) = 1 + 2 ^ (s + 1) * q5 b s := by
  induction s with
  | zero => simpa [q5] using h
  | succ s ih =>
    rw [pow_succ (n := s), ← Nat.mul_assoc, pow_mul, ih, q5]
    rw [pow_succ, pow_succ]
    ring

lemma qg {m : ℕ} (hm : 2 ∣ m) (r s : ℕ) :
    q6 hm r (q5 (root (ZMod m) r ^ r - 1) s) =
      if s = 0 then root (ZMod 2) r ^ r - 1
      else root (ZMod 2) r ^ r * (root (ZMod 2) r ^ r - 1) := by
  induction s with
  | zero => simp [q5]
  | succ s ih =>
    simp only [q5, map_add, map_mul, map_pow, map_ofNat, ih]
    rw [if_neg (by omega : s + 1 ≠ 0)]
    by_cases hs : s = 0
    · subst s
      simp only [ite_true, pow_zero, one_mul]
      ring
    · have h2 : (2 : A (ZMod 2) r) = 0 := by
        simpa only [Nat.cast_ofNat] using q7 2 r
      rw [if_neg hs, h2, zero_pow hs, zero_mul, add_zero]

lemma qn {m : ℕ} [NeZero m] [Nontrivial (ZMod m)] (hm : 2 ∣ m)
    (r s : ℕ) (hr : 2 ≤ r) (hd : 2 * 2 ^ (s + 1) ∣ m) :
    (root (ZMod m) r ^ ((r + 1) * 2 ^ s) - 1) * (root (ZMod m) r - 1) ≠ 0 := by
  have hrel : root (ZMod m) r ^ (r + 1) = 1 + 2 * (root (ZMod m) r ^ r - 1) := by
    linear_combination qb (R := ZMod m) r
  rw [qo _ _ _ hrel, add_sub_cancel_left, mul_assoc]
  intro hz
  have hz' : ((2 ^ (s + 1) : ℕ) : A (ZMod m) r) *
      (q5 (root (ZMod m) r ^ r - 1) s * (root (ZMod m) r - 1)) = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
  have he := qe hm (by positivity : 0 < 2 ^ (s + 1)) hd r _ hz'
  rw [map_mul, qg, map_sub, qf, map_one] at he
  have hb := qc r r hr (by omega) (by omega)
  by_cases hs : s = 0
  · rw [if_pos hs] at he
    exact hb he
  · rw [if_neg hs] at he
    apply hb
    have hc := congrArg (fun z => root (ZMod 2) r * z) he
    have hp := q8 r
    rw [pow_succ] at hp
    calc
      (root (ZMod 2) r ^ r - 1) * (root (ZMod 2) r - 1) =
          (root (ZMod 2) r ^ r * root (ZMod 2) r) *
            ((root (ZMod 2) r ^ r - 1) * (root (ZMod 2) r - 1)) := by rw [hp, one_mul]
      _ = root (ZMod 2) r *
          (root (ZMod 2) r ^ r * (root (ZMod 2) r ^ r - 1) *
            (root (ZMod 2) r - 1)) := by ring
      _ = 0 := by simpa using hc

lemma qt (k r : ℕ) (hk : 1 ≤ k) :
    root (ZMod (2 ^ k)) r ^ ((r + 1) * 2 ^ (k - 1)) = 1 := by
  have hrel : root (ZMod (2 ^ k)) r ^ (r + 1) =
      1 + 2 * (root (ZMod (2 ^ k)) r ^ r - 1) := by
    linear_combination qb (R := ZMod (2 ^ k)) r
  rw [qo _ _ _ hrel, Nat.sub_add_cancel hk]
  have hz : (2 : A (ZMod (2 ^ k)) r) ^ k = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using q7 (2 ^ k) r
  rw [hz, zero_mul, add_zero]

lemma qs {S : Type*} [Monoid S] (t a : S) (L e : ℕ) (hL : 0 < L)
    (hu : t ^ (L * 2 ^ e) * a = a)
    (hd : ∀ T, 0 < T → t ^ T * a = a → L ∣ T)
    (hn : ∀ j, j < e → t ^ (L * 2 ^ j) * a ≠ a) :
    IsLeast {T : ℕ | 0 < T ∧ t ^ T * a = a} (L * 2 ^ e) := by
  classical
  have hex : ∃ T : ℕ, 0 < T ∧ t ^ T * a = a := ⟨L * 2 ^ e, by positivity, hu⟩
  let D := Nat.find hex
  have hD : 0 < D ∧ t ^ D * a = a := Nat.find_spec hex
  have hmin : ∀ T, 0 < T → t ^ T * a = a → D ≤ T := by
    intro T hT he
    exact Nat.find_min' hex ⟨hT, he⟩
  have hDM : D ∣ L * 2 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hz
    have he : t ^ ((L * 2 ^ e) % D) * a = a := by
      rw [← qm t a D (L * 2 ^ e) hD.2]
      exact hu
    have := hmin _ (Nat.pos_of_ne_zero hz) he
    have := Nat.mod_lt (L * 2 ^ e) hD.1
    omega
  obtain ⟨q, hq⟩ := hd D hD.1 hD.2
  have hqdiv : q ∣ 2 ^ e := by
    apply Nat.dvd_of_mul_dvd_mul_left hL
    rwa [← hq]
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hqdiv
  have hje : j = e := by
    by_contra hne
    apply hn j (by omega)
    simpa [hq, he] using hD.2
  have hDe : D = L * 2 ^ e := by rw [hq, he, hje]
  refine ⟨⟨by positivity, hu⟩, ?_⟩
  intro T hT
  rw [← hDe]
  exact hmin T hT.1 hT.2

lemma least_root (k : ℕ) (hk : 1 ≤ k) :
    IsLeast {T : ℕ | 0 < T ∧
      root (ZMod (2 ^ k)) (2 ^ k) ^ T * (root (ZMod (2 ^ k)) (2 ^ k) - 1) =
        root (ZMod (2 ^ k)) (2 ^ k) - 1}
      ((2 ^ k + 1) * 2 ^ (k - 1)) := by
  have hr : 2 ≤ 2 ^ k := Nat.le_pow (by omega : 0 < k)
  let : Fact (1 < 2 ^ k) := ⟨by omega⟩
  have hm : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega : k ≠ 0)
  apply qs _ _ (2 ^ k + 1) (k - 1) (by positivity)
  · rw [qt k (2 ^ k) hk, one_mul]
  · intro T _ hT
    apply ql (2 ^ k) T hr
    have he := congrArg (q6 hm (2 ^ k)) hT
    simpa only [map_mul, map_pow, map_sub, map_one, qf] using he
  · intro j hj hT
    have hd : 2 * 2 ^ (j + 1) ∣ 2 ^ k := by
      rw [← pow_succ']
      exact pow_dvd_pow 2 (by omega : j + 1 + 1 ≤ k)
    apply qn hm (2 ^ k) j hr hd
    linear_combination hT

lemma period_iff_root' (r T : ℕ) (hr : 0 < r) [Nontrivial (ZMod r)] :
    IsPeriod r T ↔ 0 < T ∧ root (ZMod r) r ^ T * (root (ZMod r) r - 1) =
      root (ZMod r) r - 1 := by
  cases r with
  | zero => omega
  | succ n => exact qk n T

end OMA.A351657Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a351657.main := by
  intro k hk
  have hr : 2 ≤ 2 ^ k := Nat.le_pow (by omega : 0 < k)
  let : Fact (1 < 2 ^ k) := ⟨by omega⟩
  have h := OMA.A351657Proof.least_root k hk
  have he : {T : ℕ | IsPeriod (2 ^ k) T} = {T : ℕ | 0 < T ∧
      OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) ^ T *
        (OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) - 1) =
          OMA.A351657Proof.root (ZMod (2 ^ k)) (2 ^ k) - 1} := by
    ext T
    exact OMA.A351657Proof.period_iff_root' (2 ^ k) T (by omega)
  rw [he]
  simpa only [Nat.add_comm, Nat.mul_comm] using h
