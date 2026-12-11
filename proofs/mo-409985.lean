import OMAStatements.S_mo_409985

namespace OMA_Helpers

open OMA.S_mo_409985 CoxeterSystem

lemma simpleReflection_sq {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (i : Fin n) :
    simpleReflection D i * simpleReflection D i = 1 := by
  ext v
  exact Module.involutive_reflection (by rw [D.pairing, D.diagonal]; norm_num) v

lemma simpleReflection_mul_pow {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (i j : Fin n) :
    (simpleReflection D i * simpleReflection D j) ^ (coxeterMatrix D.A).M i j = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [(coxeterMatrix D.A).diagonal, pow_one, simpleReflection_sq]
  · have hM : (coxeterMatrix D.A).M i j = coxeterExponent D.A i j := rfl
    rw [hM, coxeterExponent, if_neg hij]
    have hpi : D.coroot i (D.root i) = 2 := by rw [D.pairing, D.diagonal]; norm_num
    have hpj : D.coroot j (D.root j) = 2 := by rw [D.pairing, D.diagonal]; norm_num
    have hmul : (D.coroot i (D.root j)) * (D.coroot j (D.root i)) =
        ((D.A i j * D.A j i : ℤ) : ℂ) := by
      simp [D.pairing]
    split
    · next h0 =>
      have ha : D.A i j = 0 ∧ D.A j i = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact ⟨h, D.zeroSymmetric i j h⟩
        · exact ⟨D.zeroSymmetric j i h, h⟩
      have hcomm : simpleReflection D i * simpleReflection D j =
          simpleReflection D j * simpleReflection D i := by
        ext v
        simp [simpleReflection, Module.reflection_apply, D.pairing, ha.1, ha.2, sub_sub, add_comm]
      rw [pow_two, ← mul_assoc, mul_assoc (simpleReflection D i) (simpleReflection D j),
        ← hcomm, ← mul_assoc, simpleReflection_sq, one_mul, simpleReflection_sq]
    · next h1 =>
      apply LinearEquiv.toLinearMap_injective
      have h := Module.reflection_mul_reflection_pow hpi hpj 3
        (D.coroot i (D.root j) * D.coroot j (D.root i) - 2) rfl
      simp only [simpleReflection] at h ⊢
      rw [h, hmul, h1]
      norm_num [Polynomial.Chebyshev.S]
    · next h2 =>
      apply LinearEquiv.toLinearMap_injective
      have h := Module.reflection_mul_reflection_pow hpi hpj 4
        (D.coroot i (D.root j) * D.coroot j (D.root i) - 2) rfl
      simp only [simpleReflection] at h ⊢
      rw [h, hmul, h2]
      norm_num [Polynomial.Chebyshev.S]
    · next h3 =>
      apply LinearEquiv.toLinearMap_injective
      have h := Module.reflection_mul_reflection_pow hpi hpj 6
        (D.coroot i (D.root j) * D.coroot j (D.root i) - 2) rfl
      simp only [simpleReflection] at h ⊢
      rw [h, hmul, h3]
      have hS2 : Polynomial.eval (1 : ℂ) (Polynomial.Chebyshev.S ℂ 2) = 0 := by
        rw [show (2 : ℤ) = 0 + 2 from rfl, Polynomial.Chebyshev.S_add_two]
        norm_num [Polynomial.Chebyshev.S]
      have hS3 : Polynomial.eval (1 : ℂ) (Polynomial.Chebyshev.S ℂ 3) = -1 := by
        rw [show (3 : ℤ) = 1 + 2 from rfl, Polynomial.Chebyshev.S_add_two]
        norm_num [Polynomial.Chebyshev.S, hS2]
      norm_num [Polynomial.Chebyshev.S, hS2, hS3]
    · simp

def altLeft {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) : ℕ → W
  | 0 => 1
  | k + 1 => cs.simple a * altLeft cs b a k

lemma simple_inv {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a : B) : (cs.simple a)⁻¹ = cs.simple a :=
  inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self a)

lemma length_altLeft_le {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) (k : ℕ) : cs.length (altLeft cs a b k) ≤ k := by
  induction k generalizing a b with
  | zero => simp [altLeft]
  | succ k ih =>
    calc cs.length (cs.simple a * altLeft cs b a k)
        ≤ cs.length (cs.simple a) + cs.length (altLeft cs b a k) := cs.length_mul_le _ _
      _ ≤ 1 + k := by rw [cs.length_simple]; exact Nat.add_le_add_left (ih b a) 1
      _ = k + 1 := Nat.add_comm 1 k

lemma altLeft_add {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) (m d : ℕ) :
    altLeft cs a b (m + d) =
      altLeft cs a b m * altLeft cs (if Even m then a else b) (if Even m then b else a) d := by
  induction m generalizing a b with
  | zero => simp [altLeft]
  | succ m ih =>
    rw [Nat.succ_add, altLeft, altLeft, ih b a, mul_assoc]
    congr 2
    by_cases hm : Even m
    · have hm1 : ¬Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]

lemma altLeft_succ_right {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) (k : ℕ) :
    altLeft cs a b (k + 1) = altLeft cs a b k * cs.simple (if Even k then a else b) := by
  rw [altLeft_add]
  simp [altLeft]

lemma altLeft_two_mul {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) (q : ℕ) :
    altLeft cs a b (2 * q) = (cs.simple a * cs.simple b) ^ q := by
  induction q with
  | zero => simp [altLeft]
  | succ q ih =>
    rw [Nat.mul_succ, altLeft, altLeft, ih, ← mul_assoc, ← pow_succ']

lemma altLeft_two_mul_add_one {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a b : B) (q : ℕ) :
    altLeft cs a b (2 * q + 1) = (cs.simple a * cs.simple b) ^ q * cs.simple a := by
  rw [altLeft_add, altLeft_two_mul]
  have hev : Even (2 * q) := even_two_mul q
  simp [hev, altLeft]

lemma altLeft_braid {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i j : B) :
    altLeft cs j i (M.M i j) = altLeft cs i j (M.M i j) := by
  have hpow : (cs.simple i * cs.simple j) ^ M.M i j = 1 := cs.simple_mul_simple_pow i j
  have hinv : (cs.simple i * cs.simple j)⁻¹ = cs.simple j * cs.simple i := by
    rw [mul_inv_rev, simple_inv, simple_inv]
  rcases Nat.even_or_odd (M.M i j) with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [← two_mul] at hq
    rw [hq, altLeft_two_mul, altLeft_two_mul]
    have hpow2 : ((cs.simple i * cs.simple j) ^ q) * ((cs.simple i * cs.simple j) ^ q) = 1 := by
      rw [← pow_add, ← two_mul, ← hq]; exact hpow
    have hsq : (cs.simple i * cs.simple j) ^ q = ((cs.simple i * cs.simple j) ^ q)⁻¹ :=
      eq_inv_of_mul_eq_one_left hpow2
    rw [hsq, ← inv_pow, hinv]
  · rw [hq, altLeft_two_mul_add_one, altLeft_two_mul_add_one]
    have h1 : (cs.simple i * cs.simple j) ^ q * cs.simple i *
        (cs.simple j * (cs.simple i * cs.simple j) ^ q) = 1 := by
      calc (cs.simple i * cs.simple j) ^ q * cs.simple i *
            (cs.simple j * (cs.simple i * cs.simple j) ^ q)
          = (cs.simple i * cs.simple j) ^ q * (cs.simple i * cs.simple j) *
              (cs.simple i * cs.simple j) ^ q := by group
        _ = (cs.simple i * cs.simple j) ^ (2 * q + 1) := by
              rw [← pow_succ, ← pow_add]; congr 1; omega
        _ = 1 := hq ▸ hpow
    have h2 : (cs.simple i * cs.simple j) ^ q * cs.simple i =
        (cs.simple j * (cs.simple i * cs.simple j) ^ q)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    rw [mul_inv_rev, ← inv_pow, hinv, simple_inv] at h2
    exact h2.symm

lemma peel_altLeft {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (m : ℕ) (w : W) (a b : B), cs.length w ≤ m → ¬cs.IsLeftDescent w b →
      ∃ (k : ℕ) (v : W), w = altLeft cs a b k * v ∧ cs.length w = k + cs.length v ∧
        ¬cs.IsLeftDescent v a ∧ ¬cs.IsLeftDescent v b
  | 0, w, a, b, hlen, hb => by
    have hw : w = 1 := cs.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    exact ⟨0, 1, by simp [altLeft], by simp, cs.not_isLeftDescent_one a, cs.not_isLeftDescent_one b⟩
  | m + 1, w, a, b, hlen, hb => by
    by_cases ha : cs.IsLeftDescent w a
    · have hlen' : cs.length (cs.simple a * w) + 1 = cs.length w := cs.isLeftDescent_iff.mp ha
      have ha' : ¬cs.IsLeftDescent (cs.simple a * w) a :=
        (cs.isLeftDescent_iff_not_isLeftDescent_mul).mp ha
      obtain ⟨k, v, hw', hlk, hvb, hva⟩ :=
        peel_altLeft cs m (cs.simple a * w) b a (by omega) ha'
      refine ⟨k + 1, v, ?_, ?_, hva, hvb⟩
      · calc w = cs.simple a * (cs.simple a * w) := by
              rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
          _ = cs.simple a * (altLeft cs b a k * v) := by rw [hw']
          _ = altLeft cs a b (k + 1) * v := by rw [altLeft, mul_assoc]
      · omega
    · exact ⟨0, w, by simp [altLeft], by simp, ha, hb⟩

lemma peel_altLeft_lt {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {w v : W} {i j : B} {k : ℕ} (hij : i ≠ j) (hm : M.M i j ≠ 0)
    (hw : w = altLeft cs j i k * v) (hlen : cs.length w = k + cs.length v)
    (hi : ¬cs.IsLeftDescent w i) : k < M.M i j := by
  by_contra hge
  push Not at hge
  have hm2 : 2 ≤ M.M i j := by
    have hne1 : M.M i j ≠ 1 := M.off_diagonal i j hij
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
  have hsi : cs.length (cs.simple i * w) = cs.length w + 1 := cs.not_isLeftDescent_iff.mp hi
  have hbraid : altLeft cs j i (M.M i j) = cs.simple i * altLeft cs j i (M.M i j - 1) := by
    rw [altLeft_braid cs i j]
    conv_lhs => rw [show M.M i j = (M.M i j - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm]
    rfl
  have hw2 : cs.simple i * w = altLeft cs j i (M.M i j - 1) *
      (altLeft cs (if Even (M.M i j) then j else i) (if Even (M.M i j) then i else j) d * v) := by
    rw [hw, hd, altLeft_add, mul_assoc, hbraid]
    simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul]
  have hle : cs.length (cs.simple i * w) ≤ (M.M i j - 1) + d + cs.length v := by
    rw [hw2]
    calc cs.length (altLeft cs j i (M.M i j - 1) *
          (altLeft cs (if Even (M.M i j) then j else i) (if Even (M.M i j) then i else j) d * v))
        ≤ cs.length (altLeft cs j i (M.M i j - 1)) +
            cs.length (altLeft cs (if Even (M.M i j) then j else i) (if Even (M.M i j) then i else j) d * v) :=
          cs.length_mul_le _ _
      _ ≤ (M.M i j - 1) + (d + cs.length v) := by
          gcongr
          · exact length_altLeft_le cs j i (M.M i j - 1)
          · calc cs.length (altLeft cs _ _ d * v)
                ≤ cs.length (altLeft cs _ _ d) + cs.length v := cs.length_mul_le _ _
              _ ≤ d + cs.length v := by gcongr; exact length_altLeft_le cs _ _ d
      _ = (M.M i j - 1) + d + cs.length v := by ring
  omega

def altCoeff (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := altCoeff a b k
    if Even k then (p.1, -b * p.1 - p.2) else (-p.1 - a * p.2, p.2)

def psSeq (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | q + 1 =>
    let r := psSeq x q
    let p' := x * r.2 - r.1
    (p', p' - r.2)

lemma psSeq_bound {x : ℤ} (hx : 4 ≤ x) (q : ℕ) :
    1 ≤ (psSeq x q).2 ∧ (psSeq x q).2 ≤ (psSeq x q).1 ∧
      (psSeq x q).1 ≤ (x - 2) * (psSeq x q).2 := by
  induction q with
  | zero => simp [psSeq]; omega
  | succ q ih =>
    rcases ih with ⟨hs1, hsp, hpx⟩
    dsimp [psSeq]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma altCoeff_eq_psSeq (a b : ℤ) (q : ℕ) :
    (altCoeff a b (2 * q)).1 = (psSeq (a * b) q).1 ∧
    (altCoeff a b (2 * q + 1)).1 = (psSeq (a * b) q).1 ∧
    (altCoeff a b (2 * q)).2 = (if q = 0 then 0 else -b * (psSeq (a * b) (q - 1)).2) ∧
    (altCoeff a b (2 * q + 1)).2 = -b * (psSeq (a * b) q).2 := by
  induction q with
  | zero =>
    have hev : Even 0 := by decide
    simp [altCoeff, psSeq, hev]
  | succ q ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    have hev2 : Even (2 * (q + 1)) := even_two_mul (q + 1)
    have hodd : ¬Even (2 * q + 1) := by
      rw [Nat.even_add_one]; simp [even_two_mul q]
    have ha2 : altCoeff a b (2 * (q + 1)) =
        (-(altCoeff a b (2 * q + 1)).1 - a * (altCoeff a b (2 * q + 1)).2,
         (altCoeff a b (2 * q + 1)).2) := by
      rw [Nat.mul_succ]; simp [altCoeff, hodd]
    have ha21 : altCoeff a b (2 * (q + 1) + 1) =
        ((altCoeff a b (2 * (q + 1))).1,
         -b * (altCoeff a b (2 * (q + 1))).1 - (altCoeff a b (2 * (q + 1))).2) := by
      rw [altCoeff, if_pos hev2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha2]; dsimp [psSeq]; rw [h2, h4]; ring
    · rw [ha21, ha2]; dsimp [psSeq]; rw [h2, h4]; ring
    · rw [ha2]; simp [h4]
    · rw [ha21, ha2]; dsimp [psSeq]; rw [h2, h4]; ring

lemma altCoeff_pos {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0)
    (hz : a = 0 ↔ b = 0) (k : ℕ)
    (hk0 : a * b = 0 → k < 2) (hk1 : a * b = 1 → k < 3)
    (hk2 : a * b = 2 → k < 4) (hk3 : a * b = 3 → k < 6) :
    0 ≤ (altCoeff a b k).1 ∧ 0 ≤ (altCoeff a b k).2 ∧
      (0 < (altCoeff a b k).1 ∨ 0 < (altCoeff a b k).2) := by
  have hab_nonneg : 0 ≤ a * b := mul_nonneg_of_nonpos_of_nonpos ha hb
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [← two_mul] at hq; subst hq
    have hq_eq := altCoeff_eq_psSeq a b q
    rw [hq_eq.1, hq_eq.2.2.1]
    by_cases h0 : a * b = 0
    · have hq0 : q = 0 := by have := hk0 h0; omega
      subst hq0; simp [psSeq]
    · by_cases h1 : a * b = 1
      · have hb_neg : b < 0 := lt_of_le_of_ne hb fun hb0 => by rw [hb0, mul_zero] at h1; omega
        rcases (show q = 0 ∨ q = 1 by have := hk1 h1; omega) with rfl | rfl <;>
          (simp [psSeq, h1, hb_neg]; try omega)
      · by_cases h2 : a * b = 2
        · rcases (show q = 0 ∨ q = 1 by have := hk2 h2; omega) with rfl | rfl <;>
            (simp [psSeq, h2]; try omega)
        · by_cases h3 : a * b = 3
          · rcases (show q = 0 ∨ q = 1 ∨ q = 2 by have := hk3 h3; omega) with rfl | rfl | rfl <;>
              (simp [psSeq, h3]; try omega)
          · have hge4 : 4 ≤ a * b := by omega
            have hb' := psSeq_bound hge4 q
            split_ifs
            · exact ⟨by omega, le_rfl, Or.inl (by omega)⟩
            · have hb_prev := psSeq_bound hge4 (q - 1)
              exact ⟨by omega, by nlinarith, Or.inl (by omega)⟩
  · subst hq
    have hq_eq := altCoeff_eq_psSeq a b q
    rw [hq_eq.2.1, hq_eq.2.2.2]
    by_cases h0 : a * b = 0
    · have hb0 : b = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact hz.mp h
        · exact h
      have hq0 : q = 0 := by have := hk0 h0; omega
      subst hq0; simp [psSeq, hb0]
    · by_cases h1 : a * b = 1
      · have hq0 : q = 0 := by have := hk1 h1; omega
        subst hq0; simp [psSeq]; omega
      · by_cases h2 : a * b = 2
        · rcases (show q = 0 ∨ q = 1 by have := hk2 h2; omega) with rfl | rfl <;>
            (simp [psSeq, h2]; try omega)
        · by_cases h3 : a * b = 3
          · rcases (show q = 0 ∨ q = 1 ∨ q = 2 by have := hk3 h3; omega) with rfl | rfl | rfl <;>
              (simp [psSeq, h3]; try omega)
          · have hge4 : 4 ≤ a * b := by omega
            have hb' := psSeq_bound hge4 q
            exact ⟨by omega, by nlinarith, Or.inl (by omega)⟩

noncomputable def weylCS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    CoxeterSystem (coxeterMatrix A) (coxeterMatrix A).Group :=
  (coxeterMatrix A).toCoxeterSystem

noncomputable def weylHom {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) :
    (coxeterMatrix D.A).Group →* weylGroup D :=
  (weylCS D.A).lift
    ⟨fun i => ⟨simpleReflection D i, Subgroup.subset_closure ⟨i, rfl⟩⟩,
     fun i j => Subtype.ext (by
       push_cast
       exact simpleReflection_mul_pow D i j)⟩

lemma weylHom_simple {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (i : Fin n) :
    ((weylHom D ((coxeterMatrix D.A).simple i) : weylGroup D) : V ≃ₗ[ℂ] V) =
      simpleReflection D i :=
  congrArg Subtype.val ((weylCS D.A).lift_apply_simple _ i)

lemma simpleReflection_root {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (a b : Fin n) :
    simpleReflection D a (D.root b) = D.root b - (D.A a b : ℤ) • D.root a := by
  simp only [simpleReflection, Module.reflection_apply, D.pairing, Int.cast_smul_eq_zsmul]

lemma weylHom_altLeft_inv_root {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (i j : Fin n) (k : ℕ) :
    ((weylHom D (altLeft (weylCS D.A) j i k)⁻¹ : weylGroup D) :
        V ≃ₗ[ℂ] V) (D.root i) =
      (altCoeff (D.A i j) (D.A j i) k).1 • D.root i +
        (altCoeff (D.A i j) (D.A j i) k).2 • D.root j := by
  set cs := weylCS D.A
  induction k with
  | zero => simp [altLeft, altCoeff]
  | succ k ih =>
    rw [altLeft_succ_right, mul_inv_rev, simple_inv, map_mul]
    change ((weylHom D (cs.simple (if Even k then j else i)) : weylGroup D) : V ≃ₗ[ℂ] V)
        (((weylHom D (altLeft cs j i k)⁻¹ : weylGroup D) : V ≃ₗ[ℂ] V) (D.root i)) = _
    rw [ih]
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte]
      have hs : ((weylHom D (cs.simple j) : weylGroup D) : V ≃ₗ[ℂ] V) =
          simpleReflection D j := weylHom_simple D j
      rw [hs, map_add, map_zsmul, map_zsmul, simpleReflection_root, simpleReflection_root,
        D.diagonal]
      simp only [altCoeff, hk, ↓reduceIte]
      module
    · simp only [hk, ↓reduceIte]
      have hs : ((weylHom D (cs.simple i) : weylGroup D) : V ≃ₗ[ℂ] V) =
          simpleReflection D i := weylHom_simple D i
      rw [hs, map_add, map_zsmul, map_zsmul, simpleReflection_root, simpleReflection_root,
        D.diagonal]
      simp only [altCoeff, hk, ↓reduceIte]
      module

def PosDual {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) (f : Module.Dual ℂ V) : Prop :=
  ∀ k : Fin n, ∃ r : ℝ, 0 < r ∧ f (D.root k) = (r : ℂ)

lemma pos_of_not_isLeftDescent {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) :
    ∀ (m : ℕ) (w : (coxeterMatrix D.A).Group) (i : Fin n) (f : Module.Dual ℂ V),
      (weylCS D.A).length w ≤ m →
      ¬(weylCS D.A).IsLeftDescent w i →
      PosDual D f →
      ∃ r : ℝ, 0 < r ∧
        f (((weylHom D w⁻¹ : weylGroup D) : V ≃ₗ[ℂ] V) (D.root i)) = (r : ℂ)
  | 0, w, i, f, hlen, _, hf => by
    have hw : w = 1 := (weylCS D.A).length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hw
    simpa using hf i
  | m + 1, w, i, f, hlen, hni, hf => by
    set cs := weylCS D.A
    by_cases hw1 : w = 1
    · subst hw1
      simpa using hf i
    · obtain ⟨j, hj⟩ := cs.exists_leftDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨k, v, hw, hlk, hnj, hni'⟩ :=
        peel_altLeft cs (cs.length w) w j i le_rfl hni
      have hk_ne : k ≠ 0 := by
        rintro rfl
        simp [altLeft] at hw
        exact hnj (hw ▸ hj)
      have hlen_v : cs.length v ≤ m := by omega
      have hlt_exp : ∀ (p : ℕ), (coxeterMatrix D.A).M i j = p → p ≠ 0 → k < p := by
        rintro p hp hp0
        rw [← hp]
        exact peel_altLeft_lt cs hij (hp ▸ hp0) hw hlk hni
      have hM : ∀ p, (coxeterMatrix D.A).M i j = p ↔ coxeterExponent D.A i j = p := fun _ => Iff.rfl
      have hc := altCoeff_pos (D.offDiagonal i j hij) (D.offDiagonal j i hij.symm)
        ⟨D.zeroSymmetric i j, D.zeroSymmetric j i⟩ k
        (fun h0 => hlt_exp 2 (by simp [hM, coxeterExponent, hij, h0]) (by omega))
        (fun h1 => hlt_exp 3 (by simp [hM, coxeterExponent, hij, h1]) (by omega))
        (fun h2 => hlt_exp 4 (by simp [hM, coxeterExponent, hij, h2]) (by omega))
        (fun h3 => hlt_exp 6 (by simp [hM, coxeterExponent, hij, h3]) (by omega))
      obtain ⟨r₁, hr₁, hfr₁⟩ := pos_of_not_isLeftDescent D m v i f hlen_v hni' hf
      obtain ⟨r₂, hr₂, hfr₂⟩ := pos_of_not_isLeftDescent D m v j f hlen_v hnj hf
      refine ⟨((altCoeff (D.A i j) (D.A j i) k).1 : ℝ) * r₁ +
          ((altCoeff (D.A i j) (D.A j i) k).2 : ℝ) * r₂, ?_, ?_⟩
      · rcases hc with ⟨hc1, hc2, hc3 | hc3⟩
        · have : 0 < ((altCoeff (D.A i j) (D.A j i) k).1 : ℝ) := by exact_mod_cast hc3
          have : 0 ≤ ((altCoeff (D.A i j) (D.A j i) k).2 : ℝ) := by exact_mod_cast hc2
          nlinarith
        · have : 0 ≤ ((altCoeff (D.A i j) (D.A j i) k).1 : ℝ) := by exact_mod_cast hc1
          have : 0 < ((altCoeff (D.A i j) (D.A j i) k).2 : ℝ) := by exact_mod_cast hc3
          nlinarith
      · have hinv : w⁻¹ = v⁻¹ * (altLeft cs j i k)⁻¹ := by
          rw [hw, mul_inv_rev]
        rw [hinv, map_mul]
        change f (((weylHom D v⁻¹ : weylGroup D) : V ≃ₗ[ℂ] V)
            (((weylHom D (altLeft cs j i k)⁻¹ : weylGroup D) : V ≃ₗ[ℂ] V) (D.root i))) = _
        rw [weylHom_altLeft_inv_root, map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul,
          hfr₁, hfr₂]
        push_cast
        ring

lemma exists_posDual {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : CartanRealization n V) :
    ∃ f : Module.Dual ℂ V, PosDual D f := by
  let b := Module.Basis.span D.rootIndependent
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (b.constr ℂ (fun _ => (1 : ℂ)))
  refine ⟨f, fun k => ⟨1, one_pos, ?_⟩⟩
  have hk : D.root k ∈ Submodule.span ℂ (Set.range D.root) := Submodule.subset_span ⟨k, rfl⟩
  calc f (D.root k)
      = (f ∘ₗ (Submodule.span ℂ (Set.range D.root)).subtype) ⟨D.root k, hk⟩ := rfl
    _ = (b.constr ℂ (fun _ => (1 : ℂ))) ⟨D.root k, hk⟩ := by rw [hf]
    _ = (b.constr ℂ (fun _ => (1 : ℂ))) (b k) := by rw [Module.Basis.span_apply]
    _ = (1 : ℝ) := by simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_409985.main := by
  intro n V _ _ _ D
  let φ := OMA_Helpers.weylHom D
  have hsurj : Function.Surjective φ := by
    rintro ⟨g, hg⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact ⟨(OMA.S_mo_409985.coxeterMatrix D.A).simple i,
        Subtype.ext (OMA_Helpers.weylHom_simple D i)⟩
    | one => exact ⟨1, map_one φ⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨wx, hwx⟩
      rcases hy with ⟨wy, hwy⟩
      exact ⟨wx * wy, by simp [map_mul, hwx, hwy]⟩
    | inv x _ hx =>
      rcases hx with ⟨wx, hwx⟩
      exact ⟨wx⁻¹, Subtype.ext (by simp [map_inv, hwx])⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro w hw
    by_contra hw1
    set cs := OMA_Helpers.weylCS D.A
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
    have hni : ¬cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    obtain ⟨f, hf⟩ := OMA_Helpers.exists_posDual D
    obtain ⟨r, hr, hfr⟩ := OMA_Helpers.pos_of_not_isLeftDescent D (cs.length (cs.simple i * w))
      (cs.simple i * w) i f le_rfl hni hf
    have hact : ((φ (cs.simple i * w)⁻¹ : OMA.S_mo_409985.weylGroup D) : V ≃ₗ[ℂ] V)
        (D.root i) = -D.root i := by
      rw [mul_inv_rev, map_mul, map_inv, hw, inv_one, one_mul, OMA_Helpers.simple_inv]
      dsimp [φ, cs, OMA_Helpers.weylCS]
      rw [OMA_Helpers.weylHom_simple]
      exact Module.reflection_apply_self (by rw [D.pairing, D.diagonal]; norm_num)
    rw [hact, map_neg] at hfr
    obtain ⟨r₀, hr₀, hfr₀⟩ := hf i
    rw [hfr₀] at hfr
    have hreal : (-r₀ : ℝ) = r := Complex.ofReal_injective (by simpa using hfr)
    linarith
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩, fun i => OMA_Helpers.weylHom_simple D i⟩
