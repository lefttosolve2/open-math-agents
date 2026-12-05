import OMAStatements.S_mo_398284
import Mathlib

namespace MO398284
open QuaternionAlgebra

abbrev A : Type := QuaternionAlgebra ℚ (-2) 1 (-1)
abbrev HZ : Type := QuaternionAlgebra ℤ (-2) 1 (-1)

def nrm {R : Type} [CommRing R] (x : QuaternionAlgebra R (-2) 1 (-1)) : R :=
  x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2 + x.imJ ^ 2 + x.imJ * x.imK + 2 * x.imK ^ 2

lemma nrm_mul {R : Type} [CommRing R] (x y : QuaternionAlgebra R (-2) 1 (-1)) :
    nrm (x * y) = nrm x * nrm y := by
  simp only [nrm, re_mul, imI_mul, imJ_mul, imK_mul]; ring

lemma nrm_one {R : Type} [CommRing R] : nrm (1 : QuaternionAlgebra R (-2) 1 (-1)) = 1 := by
  simp [nrm]

lemma nrm_pow {R : Type} [CommRing R] (x : QuaternionAlgebra R (-2) 1 (-1)) (n : ℕ) :
    nrm (x ^ n) = nrm x ^ n := by
  induction n with
  | zero => simp [nrm_one]
  | succ n ih => rw [pow_succ, nrm_mul, ih, pow_succ]

lemma nrm_smul (m : ℤ) (x : A) : nrm (m • x) = (m : ℚ) ^ 2 * nrm x := by
  simp [nrm]; ring

def BA : QuaternionAlgebra.Basis A (-2 : ℤ) 1 (-1) where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, 1, 0⟩
  k := ⟨0, 0, 0, 1⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by ext <;> simp
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp

def iota : HZ →ₐ[ℤ] A := BA.liftHom

lemma iota_apply (q : HZ) : iota q = ⟨q.re, q.imI, q.imJ, q.imK⟩ := by
  ext <;> simp [iota, Basis.lift, BA]

lemma iota_inj : Function.Injective iota := by
  intro q r h
  rw [iota_apply, iota_apply] at h
  simp only [QuaternionAlgebra.mk.injEq, Int.cast_inj] at h
  ext <;> tauto

def O : Subalgebra ℤ A := iota.range

lemma mem_O {x : A} : x ∈ O ↔ ∃ a b c d : ℤ, x = ⟨a, b, c, d⟩ := by
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨_, _, _, _, iota_apply q⟩
  · rintro ⟨a, b, c, d, rfl⟩; exact ⟨⟨a, b, c, d⟩, iota_apply _⟩

lemma fullO : OMA.S_mo_398284.IsFullOrder O := by
  refine ⟨?_, ?_⟩
  · exact Module.Finite.of_surjective iota.rangeRestrict.toLinearMap iota.rangeRestrict_surjective
  · rw [eq_top_iff]
    intro x _
    have hx : x = x.re • (⟨1, 0, 0, 0⟩ : A) + x.imI • (⟨0, 1, 0, 0⟩ : A)
        + x.imJ • (⟨0, 0, 1, 0⟩ : A) + x.imK • (⟨0, 0, 0, 1⟩ : A) := by
      ext <;> simp
    rw [hx]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_O.mpr ⟨1, 0, 0, 0, by simp⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_O.mpr ⟨0, 1, 0, 0, by simp⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_O.mpr ⟨0, 0, 1, 0, by simp⟩))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_O.mpr ⟨0, 0, 0, 1, by simp⟩))

lemma clear_den (x : A) : ∃ m : ℤ, m ≠ 0 ∧ m • x ∈ O := by
  have e0 := Rat.mul_den_eq_num x.re
  have e1 := Rat.mul_den_eq_num x.imI
  have e2 := Rat.mul_den_eq_num x.imJ
  have e3 := Rat.mul_den_eq_num x.imK
  refine ⟨x.re.den * x.imI.den * x.imJ.den * x.imK.den, ?_, ?_⟩
  · simp
  · rw [mem_O]
    refine ⟨x.re.num * x.imI.den * x.imJ.den * x.imK.den,
      x.re.den * x.imI.num * x.imJ.den * x.imK.den,
      x.re.den * x.imI.den * x.imJ.num * x.imK.den,
      x.re.den * x.imI.den * x.imJ.den * x.imK.num, ?_⟩
    ext
    · simp
      linear_combination (x.imI.den * x.imJ.den * x.imK.den : ℚ) * e0
    · simp
      linear_combination (x.re.den * x.imJ.den * x.imK.den : ℚ) * e1
    · simp
      linear_combination (x.re.den * x.imI.den * x.imK.den : ℚ) * e2
    · simp
      linear_combination (x.re.den * x.imI.den * x.imJ.den : ℚ) * e3

lemma bounded_den (O' : Subalgebra ℤ A) (hfin : Module.Finite ℤ O') :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ O', m • y ∈ O := by
  have hfg : (Subalgebra.toSubmodule O').FG := Module.Finite.iff_fg.mp hfin
  have key : ∀ (N : Submodule ℤ A), N.FG → ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ N, m • y ∈ O := by
    intro N hN
    induction N, hN using Submodule.fg_induction with
    | singleton x =>
      obtain ⟨m, hm, hmx⟩ := clear_den x
      refine ⟨m, hm, fun y hy => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [smul_comm]
      exact O.smul_mem hmx c
    | sup N₁ N₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₁, hm₁, k₁⟩ := ih₁
      obtain ⟨m₂, hm₂, k₂⟩ := ih₂
      refine ⟨m₁ * m₂, mul_ne_zero hm₁ hm₂, fun y hy => ?_⟩
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
      have e : (m₁ * m₂) • (y₁ + y₂) = m₂ • (m₁ • y₁) + m₁ • (m₂ • y₂) := by
        module
      rw [e]
      exact add_mem (O.smul_mem (k₁ y₁ hy₁) m₂) (O.smul_mem (k₂ y₂ hy₂) m₁)
  exact key _ hfg

lemma nrm_int_of_mem {x : A} (hx : x ∈ O) : ∃ z : ℤ, nrm x = z := by
  obtain ⟨a, b, c, d, rfl⟩ := mem_O.mp hx
  exact ⟨a ^ 2 + a * b + 2 * b ^ 2 + c ^ 2 + c * d + 2 * d ^ 2, by simp [nrm]⟩

lemma rat_int_of_pow (r : ℚ) (m : ℤ) (hm : m ≠ 0)
    (h : ∀ n : ℕ, ∃ z : ℤ, (m : ℚ) ^ 2 * r ^ n = z) : ∃ z : ℤ, r = z := by
  have hd : r.den = 1 := by
    by_contra hne
    have h2 : 2 ≤ r.den := by have := r.den_pos; omega
    obtain ⟨z, hz⟩ := h (m ^ 2).natAbs
    have key : (r.den : ℤ) ^ (m ^ 2).natAbs ∣ m ^ 2 * r.num ^ (m ^ 2).natAbs := by
      refine ⟨z, ?_⟩
      have hr : r = r.num / r.den := (Rat.num_div_den r).symm
      have hd0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [hr, div_pow] at hz
      field_simp at hz
      have hz' : (m : ℚ) ^ 2 * (r.num : ℚ) ^ (m ^ 2).natAbs = (r.den : ℚ) ^ (m ^ 2).natAbs * z := by
        linear_combination hz
      exact_mod_cast hz'
    have cop : IsCoprime ((r.den : ℤ) ^ (m ^ 2).natAbs) (r.num ^ (m ^ 2).natAbs) := by
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      simpa [Int.gcd] using r.reduced
    have hdvd : (r.den : ℤ) ^ (m ^ 2).natAbs ∣ m ^ 2 := cop.dvd_of_dvd_mul_right key
    have hle := Int.le_of_dvd (by positivity) hdvd
    have h3 : (2 : ℤ) ^ (m ^ 2).natAbs ≤ (r.den : ℤ) ^ (m ^ 2).natAbs := by
      apply pow_le_pow_left₀ (by norm_num); exact_mod_cast h2
    have h4 : ((m ^ 2).natAbs : ℤ) < 2 ^ (m ^ 2).natAbs := by
      exact_mod_cast Nat.lt_two_pow_self
    have h5 : ((m ^ 2).natAbs : ℤ) = m ^ 2 := Int.natAbs_of_nonneg (by positivity)
    omega
  exact ⟨r.num, ((Rat.den_eq_one_iff r).mp hd).symm⟩

lemma nrm_int (O' : Subalgebra ℤ A) (hfin : Module.Finite ℤ O') {y : A} (hy : y ∈ O') :
    ∃ z : ℤ, nrm y = z := by
  obtain ⟨m, hm, hmO⟩ := bounded_den O' hfin
  apply rat_int_of_pow (nrm y) m hm
  intro n
  obtain ⟨z, hz⟩ := nrm_int_of_mem (hmO _ (pow_mem hy n))
  exact ⟨z, by rw [← hz, nrm_smul, nrm_pow]⟩


lemma sq_add_sq_mod7 (a b : ℤ) (h : (7 : ℤ) ∣ a ^ 2 + b ^ 2) : (7 : ℤ) ∣ a ∧ (7 : ℤ) ∣ b := by
  have key : ∀ u v : ZMod 7, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  have h0 : ((a : ZMod 7)) ^ 2 + ((b : ZMod 7)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) 7).mpr (by exact_mod_cast h)
    push_cast at this
    exact this
  obtain ⟨ha, hb⟩ := key _ _ h0
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 7).mp hb⟩

lemma max_arith (x : A) (h0 : ∃ z : ℤ, nrm x = (z : ℚ))
    (h1 : ∃ z : ℤ, nrm (x + 1 : A) = (z : ℚ))
    (hi : ∃ z : ℤ, nrm (x + (⟨0, 1, 0, 0⟩ : A)) = (z : ℚ))
    (hj : ∃ z : ℤ, nrm (x + (⟨0, 0, 1, 0⟩ : A)) = (z : ℚ))
    (hk : ∃ z : ℤ, nrm (x + (⟨0, 0, 0, 1⟩ : A)) = (z : ℚ)) : x ∈ O := by
  obtain ⟨n, hn⟩ := h0
  obtain ⟨z1, h1⟩ := h1
  obtain ⟨zi, hi⟩ := hi
  obtain ⟨zj, hj⟩ := hj
  obtain ⟨zk, hk⟩ := hk
  simp only [nrm, re_add, imI_add, imJ_add, imK_add, re_one, imI_one, imJ_one, imK_one, add_zero]
    at hn h1 hi hj hk
  obtain ⟨t0, E0⟩ : ∃ t : ℤ, 2 * x.re + x.imI = t :=
    ⟨z1 - n - 1, by push_cast; linear_combination h1 - hn⟩
  obtain ⟨t1, E1⟩ : ∃ t : ℤ, x.re + 4 * x.imI = t :=
    ⟨zi - n - 2, by push_cast; linear_combination hi - hn⟩
  obtain ⟨t2, E2⟩ : ∃ t : ℤ, 2 * x.imJ + x.imK = t :=
    ⟨zj - n - 1, by push_cast; linear_combination hj - hn⟩
  obtain ⟨t3, E3⟩ : ∃ t : ℤ, x.imJ + 4 * x.imK = t :=
    ⟨zk - n - 2, by push_cast; linear_combination hk - hn⟩
  have hq : (7 * n : ℚ) = 2 * t0 ^ 2 - t0 * t1 + t1 ^ 2 + 2 * t2 ^ 2 - t2 * t3 + t3 ^ 2 := by
    rw [← hn, ← E0, ← E1, ← E2, ← E3]; ring
  have h7 : (7 : ℤ) * n = 2 * t0 ^ 2 - t0 * t1 + t1 ^ 2 + 2 * t2 ^ 2 - t2 * t3 + t3 ^ 2 := by
    exact_mod_cast hq
  have d7 : (7 : ℤ) ∣ (t0 + 5 * t1) ^ 2 + (t2 + 5 * t3) ^ 2 :=
    ⟨4 * n - t0 ^ 2 + 2 * t0 * t1 + 3 * t1 ^ 2 - t2 ^ 2 + 2 * t2 * t3 + 3 * t3 ^ 2, by
      linear_combination (-4) * h7⟩
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩⟩ := sq_add_sq_mod7 _ _ d7
  have hmq : (t0 : ℚ) + 5 * t1 = 7 * m := by exact_mod_cast hm
  have hmq' : (t2 : ℚ) + 5 * t3 = 7 * m' := by exact_mod_cast hm'
  refine mem_O.mpr ⟨4 * m - 3 * t1, t1 - m, 4 * m' - 3 * t3, t3 - m', ?_⟩
  ext
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith

lemma maxO : OMA.S_mo_398284.IsMaxOrder O := by
  refine ⟨fullO, fun O' hO' hle => le_antisymm ?_ hle⟩
  intro x hx
  have h1 : (1 : A) ∈ O' := one_mem _
  have hi : (⟨0, 1, 0, 0⟩ : A) ∈ O' := hle (mem_O.mpr ⟨0, 1, 0, 0, by simp⟩)
  have hj : (⟨0, 0, 1, 0⟩ : A) ∈ O' := hle (mem_O.mpr ⟨0, 0, 1, 0, by simp⟩)
  have hk : (⟨0, 0, 0, 1⟩ : A) ∈ O' := hle (mem_O.mpr ⟨0, 0, 0, 1, by simp⟩)
  exact max_arith x (nrm_int O' hO'.1 hx) (nrm_int O' hO'.1 (add_mem hx h1))
    (nrm_int O' hO'.1 (add_mem hx hi)) (nrm_int O' hO'.1 (add_mem hx hj))
    (nrm_int O' hO'.1 (add_mem hx hk))

lemma nrm_eq_zero {x : A} (h : nrm x = 0) : x = 0 := by
  unfold nrm at h
  have h1 : x.imI = 0 := by
    nlinarith [sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK), sq_nonneg x.imI,
      sq_nonneg x.imK]
  have h3 : x.imK = 0 := by
    nlinarith [sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK), sq_nonneg x.imI,
      sq_nonneg x.imK]
  have h0 : x.re = 0 := by
    nlinarith [sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK), sq_nonneg x.re,
      sq_nonneg x.imJ]
  have h2 : x.imJ = 0 := by
    nlinarith [sq_nonneg (2 * x.re + x.imI), sq_nonneg (2 * x.imJ + x.imK), sq_nonneg x.re,
      sq_nonneg x.imJ]
  ext <;> simp [h0, h1, h2, h3]

lemma star_mul_eq (x : A) : star x * x = algebraMap ℚ A (nrm x) := by
  ext <;> simp [nrm, algebraMap_eq] <;> ring

instance simpleA : IsSimpleRing A :=
  IsSimpleRing.of_eq_bot_or_eq_top fun I => by
    rw [or_iff_not_imp_left, ← I.one_mem_iff]
    intro H
    obtain ⟨x, hx1, hx2 : x ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr H : ⊥ < I)
    have hn : nrm x ≠ 0 := fun h => hx2 (nrm_eq_zero h)
    have h1 : algebraMap ℚ A (nrm x)⁻¹ * (star x * x) = 1 := by
      rw [star_mul_eq, ← map_mul, inv_mul_cancel₀ hn, map_one]
    rw [← h1, ← mul_assoc]
    exact I.mul_mem_left _ _ hx1

lemma central (a : A) (h : ∀ x : A, Commute a x) : ∃ q : ℚ, a = algebraMap ℚ A q := by
  have h1 := h ⟨0, 1, 0, 0⟩
  have h2 := h ⟨0, 0, 1, 0⟩
  rw [Commute, SemiconjBy, QuaternionAlgebra.ext_iff] at h1 h2
  simp at h1 h2
  refine ⟨a.re, ?_⟩
  ext <;> simp [algebraMap_eq] <;> linarith

lemma finrankA : Module.finrank ℚ A = 2 ^ 2 := by
  rw [finrank_eq_four]; norm_num


abbrev MP (p : ℕ) : Type := Matrix (Fin 2) (Fin 2) (ZMod p)

def BM (p : ℕ) (s : ZMod p) (hs : s * s = -1) : QuaternionAlgebra.Basis (MP p) (-2 : ℤ) 1 (-1) where
  i := !![0, -2; 1, 1]
  j := !![s, s; 0, -s]
  k := !![0, 2 * s; s, 0]
  i_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp
  j_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.smul_apply,
      Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp <;> exact hs
  i_mul_j := by
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> simp
  j_mul_i := by
    ext a b; fin_cases a <;> fin_cases b <;> simp only [Matrix.smul_apply, Matrix.sub_apply,
      Matrix.mul_apply, Fin.sum_univ_two] <;> simp
    ring

def psi (p : ℕ) (s : ZMod p) (hs : s * s = -1) : HZ →ₐ[ℤ] MP p := (BM p s hs).liftHom

lemma psi_apply (p : ℕ) (s : ZMod p) (hs : s * s = -1) (q : HZ) :
    psi p s hs q = !![(q.re : ZMod p) + s * q.imJ, -2 * q.imI + s * q.imJ + 2 * s * q.imK;
      (q.imI : ZMod p) + s * q.imK, q.re + q.imI - s * q.imJ] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [psi, Basis.lift, BM, Matrix.intCast_apply] <;> ring

noncomputable def eO : HZ ≃ₐ[ℤ] O := AlgEquiv.ofInjective iota iota_inj

noncomputable def rho (p : ℕ) (s : ZMod p) (hs : s * s = -1) : O →+* MP p :=
  (psi p s hs : HZ →+* MP p).comp (eO.symm : O →+* HZ)

lemma rho_e (p : ℕ) (s : ZMod p) (hs : s * s = -1) (q : HZ) :
    rho p s hs (eO q) = psi p s hs q := by
  simp [rho]

lemma exists_eO (x : O) : ∃ q : HZ, x = eO q := ⟨eO.symm x, (eO.apply_symm_apply x).symm⟩

lemma psi_surj (p : ℕ) [Fact p.Prime] (h7 : (7 : ZMod p) ≠ 0) (s : ZMod p) (hs : s * s = -1)
    (M : MP p) : ∃ q : HZ, psi p s hs q = M := by
  have h77 : (7 : ZMod p) * 7⁻¹ = 1 := mul_inv_cancel₀ h7
  obtain ⟨z0, hz0⟩ := ZMod.intCast_surjective
    (M 0 0 - (M 0 1 + 2 * M 1 0 - 4 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹)))
  obtain ⟨z1, hz1⟩ := ZMod.intCast_surjective
    (M 1 0 - (2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹)
  obtain ⟨z2, hz2⟩ := ZMod.intCast_surjective
    (-s * (M 0 1 + 2 * M 1 0 - 4 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹)))
  obtain ⟨z3, hz3⟩ := ZMod.intCast_surjective
    (-s * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹))
  refine ⟨⟨z0, z1, z2, z3⟩, ?_⟩
  rw [psi_apply]
  ext a b
  fin_cases a <;> fin_cases b
  · simp only [hz0, hz2]
    simp
    linear_combination (-(M 0 1 + 2 * M 1 0 - 4 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹))) * hs
  · simp only [hz1, hz2, hz3]
    simp
    linear_combination (-((M 0 1 + 2 * M 1 0 - 4 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹))
      + 2 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹))) * hs
  · simp only [hz1, hz3]
    simp
    linear_combination (-((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹)) * hs
  · simp only [hz0, hz1, hz2]
    simp
    linear_combination (M 0 1 + 2 * M 1 0 - 4 * ((2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * 7⁻¹)) * hs
      + (2 * M 0 1 + 3 * M 1 0 - M 0 0 + M 1 1) * h77

lemma psi_ker (p : ℕ) [Fact p.Prime] (h7 : (7 : ZMod p) ≠ 0) (s : ZMod p) (hs : s * s = -1)
    (q : HZ) (h : psi p s hs q = 0) : ∃ q' : HZ, q = (p : HZ) * q' := by
  rw [psi_apply] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  have h11 := congrFun (congrFun h 1) 1
  simp at h00 h01 h10 h11
  have e3 : (q.imK : ZMod p) = 0 := by
    have : (7 : ZMod p) * (q.imK : ZMod p) = 0 := by
      linear_combination (-s) * h11 + s * h00 - 3 * s * h10 - 2 * s * h01 + 7 * (q.imK : ZMod p) * hs
    exact (mul_eq_zero.mp this).resolve_left h7
  have e1 : (q.imI : ZMod p) = 0 := by
    linear_combination h10 - s * e3
  have e2 : (q.imJ : ZMod p) = 0 := by
    linear_combination (-s) * h01 + (q.imJ : ZMod p) * hs - 2 * s * e1 + (2 * s * s) * e3
  have e0 : (q.re : ZMod p) = 0 := by
    linear_combination h00 - s * e2
  obtain ⟨c0, hc0⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e0
  obtain ⟨c1, hc1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e1
  obtain ⟨c2, hc2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e2
  obtain ⟨c3, hc3⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e3
  refine ⟨⟨c0, c1, c2, c3⟩, ?_⟩
  ext <;> simp [hc0, hc1, hc2, hc3]

lemma split_rho (p : ℕ) [Fact p.Prime] (h7 : (7 : ZMod p) ≠ 0) (s : ZMod p) (hs : s * s = -1) :
    OMA.S_mo_398284.SplitReduction O p 2 (rho p s hs) := by
  refine ⟨?_, ?_⟩
  · intro M
    obtain ⟨q, hq⟩ := psi_surj p h7 s hs M
    exact ⟨eO q, by rw [rho_e, hq]⟩
  · intro x
    obtain ⟨q, rfl⟩ := exists_eO x
    rw [rho_e]
    constructor
    · intro h0
      obtain ⟨q', rfl⟩ := psi_ker p h7 s hs q h0
      exact ⟨eO q', by rw [map_mul, map_natCast]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨q', rfl⟩ := exists_eO y
      have hq : q = (p : HZ) * q' := eO.injective (by rw [hy, map_mul, map_natCast])
      rw [hq, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

lemma unit_im (q q' : HZ) (h : q * q' = 1) : q.imI = 0 ∧ q.imK = 0 := by
  have hn : nrm q * nrm q' = 1 := by rw [← nrm_mul, h, nrm_one]
  have hpos : 0 ≤ nrm q := by
    unfold nrm
    nlinarith [sq_nonneg (2 * q.re + q.imI), sq_nonneg (2 * q.imJ + q.imK), sq_nonneg q.imI,
      sq_nonneg q.imK]
  have h1 : nrm q = 1 := Int.eq_one_of_mul_eq_one_right hpos hn
  unfold nrm at h1
  constructor
  · by_contra hne
    have : 0 < q.imI ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * q.re + q.imI), sq_nonneg (2 * q.imJ + q.imK), sq_nonneg q.imK]
  · by_contra hne
    have : 0 < q.imK ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * q.re + q.imI), sq_nonneg (2 * q.imJ + q.imK), sq_nonneg q.imI]

lemma rho_unit (p : ℕ) (s : ZMod p) (hs : s * s = -1) (u : Oˣ) :
    rho p s hs (u : O) 1 0 = 0 := by
  have h : eO.symm (u : O) * eO.symm ((u⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  obtain ⟨h1, h3⟩ := unit_im _ _ h
  have e : rho p s hs (u : O) = psi p s hs (eO.symm (u : O)) := rfl
  rw [e, psi_apply]
  simp [h1, h3]

end MO398284

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 2 le_rfl MO398284.A MO398284.central MO398284.finrankA MO398284.O
    MO398284.maxO
  obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N 7) (by norm_num : (4 : ℕ) ≠ 0)
  have hfact : Fact p.Prime := ⟨hp⟩
  have hN' : N < p := lt_of_le_of_lt (le_max_left _ _) hlt
  have h7' : 7 < p := lt_of_le_of_lt (le_max_right _ _) hlt
  have h7 : (7 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((7 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by norm_num) h0'
    omega
  obtain ⟨s, hs⟩ : ∃ s : ZMod p, s * s = -1 := by
    have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by
      have h4 : p % 4 = 1 % 4 := hmod
      omega)
    obtain ⟨s, hs⟩ := hsq
    exact ⟨s, hs.symm⟩
  obtain ⟨u, i, j, hij, hne⟩ := hN p hp hN' (MO398284.rho p s hs) (MO398284.split_rho p h7 s hs)
  have key : ∀ i j : Fin 2, j < i → MO398284.rho p s hs (u : MO398284.O) i j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact MO398284.rho_unit p s hs u
    · exact absurd hij (by decide)
  exact hne (key i j hij)
