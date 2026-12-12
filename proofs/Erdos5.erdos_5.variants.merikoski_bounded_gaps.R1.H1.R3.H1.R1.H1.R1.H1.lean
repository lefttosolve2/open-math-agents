import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1
import Mathlib

-- Proof of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R3.H1.R1.H1.R1.H1
-- Adapted material (Apache-2.0, open-math-agents): proofs/Erdos445.erdos_445.variants.heath_brown.lean and
-- proofs/Erdos1141.erdos_1141.variants.pollack_1_3.R1.H1.lean (Stepanov method), proofs/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.lean (Landau–Page setup),
-- proofs/Erdos32.erdos_32.variants.log_squared.lean (zero-free region for ζ). Comments were removed to fit the size limit.

section
section ExtBoundSection

open Polynomial

def ExtBound (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (m : ℕ)
    (a : Fin m → ZMod p) (ε : Fin m → Bool) : Prop :=
  ∃ C : ℝ, ∀ ν : ℕ, 1 ≤ ν →
    letI := Fintype.ofFinite (GaloisField p ν)
    ‖∑ x : GaloisField p ν, ∏ i, (if ε i then χ else χ⁻¹)
        (Algebra.norm (ZMod p) (x + algebraMap (ZMod p) (GaloisField p ν) (a i)))‖ ≤
      C * Real.sqrt ((p : ℝ) ^ ν)

end ExtBoundSection

noncomputable section

namespace Erdos387

open Polynomial

namespace RationalWeil

noncomputable def Zq47
    {K : Type*} [Field K] (n : ℕ) (c : Fin n → K) : K[X] :=
  ((degreeLTEquiv K n).symm c).1

noncomputable def Zq44
    {K : Type*} [Field K] (n : ℕ) (c : Fin n → K) : K[X] :=
  X ^ n + Zq47 n c

theorem Zq227
    {K : Type*} [Field K] (n : ℕ) (c d : Fin n → K) :
    Zq47 n (c + d) =
      Zq47 n c + Zq47 n d := by
  change (((degreeLTEquiv K n).symm (c + d)).1 : K[X]) = _
  rw [map_add]
  rfl

noncomputable def Zq127
    {K : Type*} [Field K] (n : ℕ) (H : K[X])
    (hH : H ∈ degreeLT K n) : Fin n → K :=
  degreeLTEquiv K n ⟨H, hH⟩

theorem Zq96
    {K : Type*} [Field K] (n : ℕ) (H : K[X])
    (hH : H ∈ degreeLT K n) :
    Zq47 n (Zq127 n H hH) = H := by
  change (((degreeLTEquiv K n).symm
    (degreeLTEquiv K n ⟨H, hH⟩)).1 : K[X]) = H
  rw [LinearEquiv.symm_apply_apply]

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

namespace RationalWeil

variable {R : Type*} [CommRing R]

noncomputable def Zq14 (e : Nat) (z : R) : PowerSeries R :=
  PowerSeries.subst (PowerSeries.X ^ e)
    (PowerSeries.rescale z (PowerSeries.mk 1))

@[simp]

theorem Zq86 (z : R) {e n : Nat} (he : e ≠ 0) :
    PowerSeries.coeff n (Zq14 e z) =
      if e ∣ n then z ^ (n / e) else 0 := by
  rw [Zq14, PowerSeries.coeff_subst_X_pow he,
    PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp

theorem Zq126 (z : R) {e : Nat} (he : e ≠ 0) :
    Zq14 e z *
      (1 - PowerSeries.C z * PowerSeries.X ^ e) = 1 := by
  have hbase := PowerSeries.mk_one_mul_one_sub_eq_one R
  have hscale := congrArg (PowerSeries.rescale z) hbase
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X] at hscale
  let hs := PowerSeries.HasSubst.X_pow (R := R) he
  let phi : PowerSeries R →ₐ[R] PowerSeries R :=
    PowerSeries.substAlgHom hs
  have hsubst := congrArg phi hscale
  simp only [map_mul, map_sub, map_one, phi,
    PowerSeries.substAlgHom_X] at hsubst
  rw [PowerSeries.coe_substAlgHom hs] at hsubst
  rw [PowerSeries.subst_C] at hsubst
  exact hsubst

private theorem Zq58 (z : R) (e : Nat) :
    PowerSeries.derivative R
        (1 - PowerSeries.C z * PowerSeries.X ^ e) =
      -PowerSeries.C ((e : R) * z) * PowerSeries.X ^ (e - 1) := by
  rw [map_sub, ← map_one (PowerSeries.C (R := R)),
    PowerSeries.derivative_C, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_pow,
    PowerSeries.derivative_X]
  simp only [smul_eq_mul, mul_one, zero_sub]
  rw [map_mul]
  simp only [map_natCast]
  ring

theorem Zq137 (z : R) {e : Nat} (he : e ≠ 0) :
    PowerSeries.X * PowerSeries.derivative R (Zq14 e z) =
      PowerSeries.C (e : R) * Zq14 e z * (Zq14 e z - 1) := by
  let L : PowerSeries R := Zq14 e z
  let Q : PowerSeries R :=
    1 - PowerSeries.C z * PowerSeries.X ^ e
  have hInv : L * Q = 1 := Zq126 z he
  have hDer :
      L * PowerSeries.derivative R Q +
          Q * PowerSeries.derivative R L = 0 := by
    have h := congrArg (PowerSeries.derivative R) hInv
    rw [Derivation.leibniz,
      Derivation.map_one_eq_zero] at h
    simpa only [smul_eq_mul, add_comm] using h
  have hQDer :
      PowerSeries.derivative R Q =
        -PowerSeries.C ((e : R) * z) *
          PowerSeries.X ^ (e - 1) :=
    Zq58 z e
  rw [hQDer] at hDer
  have hPow :
      PowerSeries.X * PowerSeries.X ^ (e - 1) =
        (PowerSeries.X : PowerSeries R) ^ e := by
    cases e with
    | zero => exact (he rfl).elim
    | succ e =>
        rw [Nat.succ_sub_one, pow_succ]
        ac_rfl
  rw [map_mul] at hDer
  simp only [map_natCast] at hDer
  rw [map_natCast]
  linear_combination
    (PowerSeries.X * L) * hDer -
      (PowerSeries.X * PowerSeries.derivative R L +
        (e : PowerSeries R) * L) * hInv +
      ((e : PowerSeries R) * PowerSeries.C z * L ^ 2) * hPow

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open Polynomial

namespace RationalWeil

structure MonicIrreducibleLE (K : Type*) [CommRing K] (N : Nat) where
  poly : K[X]
  Zq38 : Irreducible poly
  monic : poly.Monic
  natDegree_le : poly.natDegree ≤ N

namespace MonicIrreducibleLE

variable {K : Type*} [Field K] {N : Nat}

noncomputable def Zq248 (P : MonicIrreducibleLE K N) :
    degreeLT K (N + 1) :=
  ⟨P.poly, by
    rw [mem_degreeLT, degree_eq_natDegree P.Zq38.ne_zero]
    exact_mod_cast Nat.lt_succ_of_le P.natDegree_le⟩

theorem Zq214 :
    Function.Injective (Zq248 : MonicIrreducibleLE K N → degreeLT K (N + 1)) := by
  intro P Q h
  cases P
  cases Q
  simp only [Zq248] at h
  cases h
  rfl

noncomputable instance [Fintype K] : Fintype (MonicIrreducibleLE K N) := by
  letI : Fintype (degreeLT K (N + 1)) :=
    Fintype.ofEquiv (Fin (N + 1) → K) (degreeLTEquiv K (N + 1)).toEquiv.symm
  exact Fintype.ofInjective Zq248 Zq214

theorem Zq183 :
    Function.Injective (MonicIrreducibleLE.poly : MonicIrreducibleLE K N → K[X]) := by
  intro P Q h
  cases P
  cases Q
  cases h
  rfl

theorem natDegree_pos (P : MonicIrreducibleLE K N) : 0 < P.poly.natDegree :=
  P.Zq38.natDegree_pos

end MonicIrreducibleLE

variable {K : Type*} [Field K] {N : Nat}

noncomputable def Zq19
    (m : MonicIrreducibleLE K N →₀ Nat) : K[X] :=
  (m.toMultiset.map MonicIrreducibleLE.poly).prod

noncomputable def Zq11 :
    (MonicIrreducibleLE K N →₀ Nat) →+ Nat :=
  Finsupp.weight (fun P ↦ P.poly.natDegree)

theorem Zq179
    (m : MonicIrreducibleLE K N →₀ Nat) :
    (Zq19 m).Monic := by
  apply monic_multiset_prod_of_monic
  intro P hP
  exact P.monic

private theorem Zq89
    (m : MonicIrreducibleLE K N →₀ Nat)
    (w : MonicIrreducibleLE K N → Nat) :
    (m.toMultiset.map w).sum = m.sum (fun P c ↦ c • w P) := by
  classical
  refine m.induction ?_ ?_
  · simp [Finsupp.toMultiset_zero]
  · intro P n f hP hn ih
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih,
      Finsupp.sum_add_index' (by simp) (by intros; exact add_nsmul _ _ _),
      Finsupp.sum_single_index (by simp), Finsupp.toMultiset_single,
      Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
      Multiset.sum_singleton]

theorem Zq87
    (m : MonicIrreducibleLE K N →₀ Nat) :
    (Zq19 m).natDegree = Zq11 m := by
  have hmonic :
      ∀ f ∈ (m.toMultiset.map MonicIrreducibleLE.poly), f.Monic := by
    intro f hf
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hf
    exact P.monic
  rw [Zq19, natDegree_multiset_prod_of_monic _ hmonic,
    Zq11, Finsupp.weight_apply]
  simpa only [Multiset.map_map, Function.comp_apply] using
    Zq89 m (fun P ↦ P.poly.natDegree)

variable [DecidableEq K]

theorem Zq49
    (m : MonicIrreducibleLE K N →₀ Nat) :
    UniqueFactorizationMonoid.normalizedFactors (Zq19 m) =
      m.toMultiset.map MonicIrreducibleLE.poly := by
  let s := m.toMultiset.map MonicIrreducibleLE.poly
  have hirr : ∀ f ∈ s, Irreducible f := by
    intro f hf
    obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hf
    exact P.Zq38
  change UniqueFactorizationMonoid.normalizedFactors s.prod = s
  rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq s hirr]
  calc
    s.map normalize = s.map id := by
      apply Multiset.map_congr rfl
      intro f hf
      obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hf
      exact P.monic.normalize_eq_self
    _ = s := Multiset.map_id s

omit [DecidableEq K] in

theorem Zq84 :
    Function.Injective
      (Zq19 : (MonicIrreducibleLE K N →₀ Nat) → K[X]) := by
  classical
  intro m r h
  have hmaps :
      m.toMultiset.map MonicIrreducibleLE.poly =
        r.toMultiset.map MonicIrreducibleLE.poly := by
    rw [← Zq49,
      ← Zq49, h]
  have hmulti : m.toMultiset = r.toMultiset :=
    Multiset.map_injective MonicIrreducibleLE.Zq183 hmaps
  calc
    m = Multiset.toFinsupp m.toMultiset :=
      (Finsupp.toMultiset_toFinsupp m).symm
    _ = Multiset.toFinsupp r.toMultiset := congrArg Multiset.toFinsupp hmulti
    _ = r := Finsupp.toMultiset_toFinsupp r

noncomputable def Zq190
    {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n})
    (P : {P // P ∈ UniqueFactorizationMonoid.normalizedFactors F.1}) :
    MonicIrreducibleLE K N := by
  classical
  have hdata := (Polynomial.mem_normalizedFactors_iff F.2.1.ne_zero).mp P.2
  exact
    { poly := P.1
      Zq38 := hdata.1
      monic := hdata.2.1
      natDegree_le :=
        (Polynomial.natDegree_le_of_dvd hdata.2.2 F.2.1.ne_zero).trans
          (F.2.2.le.trans hnN) }

noncomputable def Zq71 {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n}) :
    Multiset (MonicIrreducibleLE K N) :=
  (UniqueFactorizationMonoid.normalizedFactors F.1).attach.map
    (Zq190 hnN F)

theorem Zq156 {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n}) :
    (Zq71 hnN F).map MonicIrreducibleLE.poly =
      UniqueFactorizationMonoid.normalizedFactors F.1 := by
  rw [Zq71, Multiset.map_map]
  exact Multiset.attach_map_val _

noncomputable def Zq48 {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n}) :
    MonicIrreducibleLE K N →₀ Nat := by
  classical
  exact Multiset.toFinsupp (Zq71 hnN F)

theorem Zq23 {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n}) :
    Zq19 (Zq48 hnN F) = F.1 := by
  classical
  rw [Zq19, Zq48,
    Multiset.toFinsupp_toMultiset, Zq156,
    UniqueFactorizationMonoid.prod_normalizedFactors_eq F.2.1.ne_zero,
    F.2.1.normalize_eq_self]

theorem Zq130 {n : Nat} (hnN : n ≤ N)
    (F : {F : K[X] // F.Monic ∧ F.natDegree = n}) :
    Zq11 (Zq48 hnN F) = n := by
  rw [← Zq87, Zq23 hnN F,
    F.2.2]

noncomputable def Zq194 (n : Nat) :
    {m : MonicIrreducibleLE K N →₀ Nat // Zq11 m = n} →
      {F : K[X] // F.Monic ∧ F.natDegree = n} :=
  fun m ↦ ⟨Zq19 m.1, Zq179 m.1,
    (Zq87 m.1).trans m.2⟩

noncomputable def Zq175 {n : Nat} (hnN : n ≤ N) :
    {m : MonicIrreducibleLE K N →₀ Nat // Zq11 m = n} ≃
      {F : K[X] // F.Monic ∧ F.natDegree = n} :=
  Equiv.ofBijective (Zq194 n) ⟨by
    intro m r h
    apply Subtype.ext
    apply Zq84
    exact congrArg Subtype.val h, by
    intro F
    let m : MonicIrreducibleLE K N →₀ Nat := Zq48 hnN F
    have hm : Zq11 m = n := Zq130 hnN F
    refine ⟨⟨m, hm⟩, ?_⟩
    apply Subtype.ext
    exact Zq23 hnN F⟩

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open Polynomial

open scoped BigOperators

namespace RationalWeil

variable {K R : Type*} [Field K] [Fintype K] [CommRing R] {N n : Nat}

noncomputable def Zq93
    {K : Type*} [Field K] (n : ℕ) :
    {F : K[X] // F.Monic ∧ F.natDegree = n} ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

noncomputable instance instFintypeMonicNatDegree
    {K : Type*} [Field K] [Fintype K] (n : ℕ) :
    Fintype {F : K[X] // F.Monic ∧ F.natDegree = n} :=
  Fintype.ofEquiv (Fin n → K) (Zq93 n).symm

theorem Zq122
    {K : Type*} [Field K] (n : ℕ) (c : Fin n → K) :
    ((Zq93 n).symm c).1 = Zq44 n c := by
  rfl

noncomputable instance weightedFactorsFintype :
    Fintype
      {m : MonicIrreducibleLE K N →₀ Nat // Zq11 m = n} := by
  classical
  exact (Finsupp.finite_of_nat_weight_eq
    (fun P : MonicIrreducibleLE K N ↦ P.poly.natDegree)
    (fun P ↦ P.natDegree_pos.ne') n).fintype

noncomputable def Zq8
    (w : MonicIrreducibleLE K N → R)
    (m : MonicIrreducibleLE K N →₀ Nat) : R :=
  ∏ P, w P ^ m P

theorem Zq61
    (w : MonicIrreducibleLE K N → R)
    (m : MonicIrreducibleLE K N →₀ Nat) :
    (m.toMultiset.map w).prod = Zq8 w m := by
  rw [Zq8, ← Finsupp.prod_pow]
  induction m using Finsupp.induction with
  | zero => simp [Finsupp.toMultiset_zero]
  | @single_add P e f hP he ih =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih]
      calc
        (Multiset.map w (Finsupp.toMultiset (Finsupp.single P e))).prod *
            f.prod (fun Q a ↦ w Q ^ a) =
            w P ^ e * f.prod (fun Q a ↦ w Q ^ a) := by
          rw [Finsupp.toMultiset_single, Multiset.map_nsmul,
            Multiset.map_singleton, Multiset.prod_nsmul,
            Multiset.prod_singleton]
        _ = (Finsupp.single P e).prod (fun Q a ↦ w Q ^ a) *
              f.prod (fun Q a ↦ w Q ^ a) := by
          rw [Finsupp.prod_single_index]
          exact pow_zero _
        _ = (Finsupp.single P e + f).prod (fun Q a ↦ w Q ^ a) := by
          symm
          exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
            (fun _ _ _ ↦ pow_add _ _ _)

noncomputable def Zq56
    (m : MonicIrreducibleLE K N →₀ Nat) :
    MonicIrreducibleLE K N →₀ Nat :=
  Finsupp.onFinset Finset.univ
    (fun P ↦ P.poly.natDegree * m P) (by simp)

@[simp]

theorem Zq187
    (m : MonicIrreducibleLE K N →₀ Nat)
    (P : MonicIrreducibleLE K N) :
    Zq56 m P = P.poly.natDegree * m P := by
  simp [Zq56]

noncomputable def Zq28
    (l : MonicIrreducibleLE K N →₀ Nat) :
    MonicIrreducibleLE K N →₀ Nat :=
  Finsupp.onFinset Finset.univ
    (fun P ↦ l P / P.poly.natDegree) (by simp)

@[simp]

theorem Zq109
    (l : MonicIrreducibleLE K N →₀ Nat)
    (P : MonicIrreducibleLE K N) :
    Zq28 l P = l P / P.poly.natDegree := by
  simp [Zq28]

theorem Zq167
    (m : MonicIrreducibleLE K N →₀ Nat) :
    Zq28 (Zq56 m) = m := by
  ext P
  simp [Nat.mul_div_cancel_left _ P.natDegree_pos]

theorem Zq170
    (l : MonicIrreducibleLE K N →₀ Nat)
    (hl : ∀ P, P.poly.natDegree ∣ l P) :
    Zq56 (Zq28 l) = l := by
  ext P
  simp only [Zq187, Zq109]
  rw [mul_comm, Nat.div_mul_cancel (hl P)]

private theorem Zq64
    (m : MonicIrreducibleLE K N →₀ Nat) :
    ∑ P, Zq56 m P = Zq11 m := by
  classical
  rw [Zq11, Finsupp.weight_apply,
    Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro P hP
    simp [mul_comm]
  · intro P
    simp

private theorem Zq51
    (l : MonicIrreducibleLE K N →₀ Nat)
    (hl : ∀ P, P.poly.natDegree ∣ l P) :
    Zq11 (Zq28 l) = ∑ P, l P := by
  classical
  rw [Zq11, Finsupp.weight_apply,
    Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro P hP
    simp only [Zq109, nsmul_eq_mul]
    exact Nat.div_mul_cancel (hl P)
  · intro P
    simp

theorem Zq66
    (w : MonicIrreducibleLE K N → R) :
    PowerSeries.coeff n
        (∏ P : MonicIrreducibleLE K N,
          Zq14 P.poly.natDegree (w P)) =
      ∑ m : {m : MonicIrreducibleLE K N →₀ Nat //
          Zq11 m = n},
        Zq8 w m.1 := by
  classical
  rw [PowerSeries.coeff_prod]
  let good : Finset (MonicIrreducibleLE K N →₀ Nat) :=
    (Finset.finsuppAntidiag Finset.univ n).filter
      (fun l ↦ ∀ P, P.poly.natDegree ∣ l P)
  have hterm (l : MonicIrreducibleLE K N →₀ Nat) :
      (∏ P, PowerSeries.coeff (l P)
        (Zq14 P.poly.natDegree (w P))) =
        if (∀ P, P.poly.natDegree ∣ l P) then
          ∏ P, w P ^ (l P / P.poly.natDegree) else 0 := by
    by_cases hl : ∀ P, P.poly.natDegree ∣ l P
    · rw [if_pos hl]
      apply Finset.prod_congr rfl
      intro P hP
      rw [Zq86 (w P) P.natDegree_pos.ne', if_pos (hl P)]
    · rw [if_neg hl]
      push Not at hl
      obtain ⟨P, hP⟩ := hl
      apply Finset.prod_eq_zero (Finset.mem_univ P)
      rw [Zq86 (w P) P.natDegree_pos.ne', if_neg hP]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  change (∑ l ∈ good, ∏ P, w P ^ (l P / P.poly.natDegree)) = _
  symm
  apply Finset.sum_bij
      (fun m _ ↦ Zq56 m.1)
  · intro m hm
    simp only [good, Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, Finset.subset_univ _⟩, ?_⟩
    · rw [Zq64]
      exact m.2
    · intro P
      simp
  · intro a ha b hb hab
    apply Subtype.ext
    simpa only [Zq167] using
      congrArg Zq28 hab
  · intro l hl
    simp only [good, Finset.mem_filter, Finset.mem_finsuppAntidiag] at hl
    let m : MonicIrreducibleLE K N →₀ Nat := Zq28 l
    have hm : Zq11 m = n := by
      rw [Zq51 l hl.2, ← hl.1.1]
    refine ⟨⟨m, hm⟩, Finset.mem_univ _, ?_⟩
    exact Zq170 l hl.2
  · intro m hm
    simp [Zq8,
      Nat.mul_div_cancel_left _ (MonicIrreducibleLE.natDegree_pos _)]

variable [DecidableEq K]

theorem Zq106
    (hnN : n ≤ N) (w : MonicIrreducibleLE K N → R) :
    PowerSeries.coeff n
        (∏ P : MonicIrreducibleLE K N,
          Zq14 P.poly.natDegree (w P)) =
      ∑ F : {F : K[X] // F.Monic ∧ F.natDegree = n},
        Zq8 w (Zq48 hnN F) := by
  rw [Zq66]
  apply Fintype.sum_equiv (Zq175 hnN)
  intro m
  congr 1
  apply Zq84
  rw [Zq23]
  rfl

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open PowerSeries

open scoped PowerSeries

namespace RationalWeil

variable {R : Type*} [CommSemiring R]

theorem Zq29
    {L B : R⟦X⟧} (h : X * PowerSeries.derivative R L = L * B) (n : Nat) :
    coeff n L * (n : R) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, coeff p.1 L * coeff p.2 B := by
  cases n with
  | zero =>
      have hn := congrArg (coeff 0) h
      rw [coeff_zero_X_mul, coeff_mul] at hn
      simpa only [Nat.cast_zero, mul_zero] using hn
  | succ n =>
      have hn := congrArg (coeff (n + 1)) h
      rw [coeff_succ_X_mul, coeff_derivative, coeff_mul] at hn
      simpa only [Nat.cast_add, Nat.cast_one] using hn

theorem Zq40
    {L B : R⟦X⟧} (h : X * PowerSeries.derivative R L = L * B) (n : Nat) :
    (n : R) * coeff n L =
      ∑ i ∈ Finset.range (n + 1), coeff (n - i) L * coeff i B := by
  rw [mul_comm]
  rw [Zq29 h n]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff j L * coeff i B) n

theorem Zq16
    {L B : R⟦X⟧} (h : X * PowerSeries.derivative R L = L * B)
    (hB : constantCoeff B = 0) (n : Nat) :
    (n : R) * coeff n L =
      ∑ i ∈ Finset.range n, coeff (n - (i + 1)) L * coeff (i + 1) B := by
  rw [Zq40 h n,
    Finset.sum_range_succ']
  simp only [coeff_zero_eq_constantCoeff_apply, hB, mul_zero, add_zero]

theorem Zq85
    [IsLeftCancelAdd R] {L A B C : R⟦X⟧} {N : Nat}
    (hLB : X * PowerSeries.derivative R L = L * B)
    (hAC : X * PowerSeries.derivative R A = A * C)
    (hB0 : constantCoeff B = 0) (hC0 : constantCoeff C = 0)
    (hL0 : coeff 0 L = 1)
    (hcoeff : ∀ j, j ≤ N → coeff j L = coeff j A)
    {n : Nat} (hnN : n ≤ N) :
    coeff n B = coeff n C := by
  have hA0 : coeff 0 A = 1 := by
    rw [← hcoeff 0 (Nat.zero_le N)]
    exact hL0
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          simp only [coeff_zero_eq_constantCoeff_apply, hB0, hC0]
      | succ k =>
          have hrecL :=
            Zq16
              hLB hB0 (k + 1)
          have hrecA :=
            Zq16
              hAC hC0 (k + 1)
          have hsums :
              (∑ i ∈ Finset.range (k + 1),
                coeff (k + 1 - (i + 1)) L * coeff (i + 1) B) =
              ∑ i ∈ Finset.range (k + 1),
                coeff (k + 1 - (i + 1)) A * coeff (i + 1) C := by
            rw [← hrecL, ← hrecA, hcoeff (k + 1) hnN]
          rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsums
          have hprevious :
              (∑ i ∈ Finset.range k,
                coeff (k + 1 - (i + 1)) L * coeff (i + 1) B) =
              ∑ i ∈ Finset.range k,
                coeff (k + 1 - (i + 1)) A * coeff (i + 1) C := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hcoeff _ (Nat.le_trans (Nat.sub_le _ _) hnN)]
            rw [ih (i + 1)
              (by simp only [Finset.mem_range] at hi; omega)
              (by simp only [Finset.mem_range] at hi; omega)]
          rw [hprevious] at hsums
          simp only [Nat.sub_self, hL0, hA0, one_mul] at hsums
          exact add_left_cancel hsums

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open Polynomial

namespace RationalWeil

variable {K R : Type*} [Field K] [Fintype K] [CommRing R] {N n : Nat}

noncomputable def Zq68
    (w : MonicIrreducibleLE K N → R) : PowerSeries R :=
  ∏ P : MonicIrreducibleLE K N,
    Zq14 P.poly.natDegree (w P)

noncomputable def Zq17
    (w : MonicIrreducibleLE K N → R) : PowerSeries R :=
  ∑ P : MonicIrreducibleLE K N,
    PowerSeries.C (P.poly.natDegree : R) *
      (Zq14 P.poly.natDegree (w P) - 1)

private theorem Zq41
    {I : Type*} [Fintype I] (e : I → Nat) (he : ∀ i, e i ≠ 0)
    (z : I → R) :
    PowerSeries.X * PowerSeries.derivative R
        (∏ i : I, Zq14 (e i) (z i)) =
      (∏ i : I, Zq14 (e i) (z i)) *
        (∑ i : I, PowerSeries.C (e i : R) *
          (Zq14 (e i) (z i) - 1)) := by
  classical
  let s : Finset I := Finset.univ
  change PowerSeries.X * PowerSeries.derivative R
      (∏ i ∈ s, Zq14 (e i) (z i)) =
    (∏ i ∈ s, Zq14 (e i) (z i)) *
      (∑ i ∈ s, PowerSeries.C (e i : R) *
        (Zq14 (e i) (z i) - 1))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Derivation.leibniz]
      simp only [smul_eq_mul]
      have hlocal := Zq137 (z a) (he a)
      linear_combination
        Zq14 (e a) (z a) * ih +
          (∏ i ∈ s, Zq14 (e i) (z i)) * hlocal

theorem Zq92
    (w : MonicIrreducibleLE K N → R) :
    PowerSeries.X *
        PowerSeries.derivative R (Zq68 w) =
      Zq68 w * Zq17 w := by
  rw [Zq68, Zq17]
  exact Zq41
    (fun P : MonicIrreducibleLE K N ↦ P.poly.natDegree)
    (fun P ↦ P.natDegree_pos.ne') w

theorem Zq139 (hn : n ≠ 0)
    (w : MonicIrreducibleLE K N → R) :
    PowerSeries.coeff n (Zq17 w) =
      ∑ P : MonicIrreducibleLE K N,
        if P.poly.natDegree ∣ n then
          (P.poly.natDegree : R) *
            w P ^ (n / P.poly.natDegree)
        else 0 := by
  classical
  rw [Zq17, map_sum]
  apply Finset.sum_congr rfl
  intro P hP
  rw [PowerSeries.coeff_C_mul, map_sub,
    Zq86 (w P) P.natDegree_pos.ne',
    PowerSeries.coeff_one, if_neg hn]
  simp only [sub_zero]
  split_ifs <;> simp

theorem Zq98
    (w : MonicIrreducibleLE K N → R) :
    PowerSeries.constantCoeff (Zq17 w) = 0 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    Zq17, map_sum]
  apply Finset.sum_eq_zero
  intro P hP
  rw [PowerSeries.coeff_C_mul, map_sub,
    Zq86 (w P) P.natDegree_pos.ne',
    PowerSeries.coeff_one]
  simp

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open Polynomial PowerSeries

open scoped BigOperators PowerSeries

namespace RationalWeil

theorem Zq99
    {R : Type*} [Semiring R] {A : R[X]} (hA0 : A.coeff 0 ≠ 0) :
    A.reverse.reverse = A := by
  have htrail : A.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (Or.inr hA0)
  rw [reverse, reverse_natDegree, htrail, Nat.sub_zero]
  exact reflect_reflect

theorem Zq128
    {R : Type*} [CommRing R] [IsDomain R] (s : Multiset R[X]) :
    s.prod.reverse = (s.map reverse).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [reverse]
  | cons F s ih => simp [reverse_mul_of_domain, ih]

theorem Zq265 (a : ℂ) :
    (Polynomial.X - Polynomial.C a : ℂ[X]).reverse =
      1 - Polynomial.C a * Polynomial.X := by
  rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X,
    reflect_C, pow_one]

noncomputable def Zq6 (a : ℂ) : PowerSeries ℂ :=
  1 - PowerSeries.C a * PowerSeries.X

noncomputable def Zq7 (a : ℂ) : PowerSeries ℂ :=
  PowerSeries.C (-a) * PowerSeries.X * Zq14 1 a

noncomputable def Zq5
    (s : Multiset ℂ) : PowerSeries ℂ :=
  (s.map Zq6).prod

noncomputable def Zq2
    (s : Multiset ℂ) : PowerSeries ℂ :=
  (s.map Zq7).sum

@[simp]

theorem Zq168 (a : ℂ) (s : Multiset ℂ) :
    Zq5 (a ::ₘ s) =
      Zq6 a * Zq5 s := by
  simp [Zq5]

@[simp]

theorem Zq35
    (a : ℂ) (s : Multiset ℂ) :
    Zq2 (a ::ₘ s) =
      Zq7 a + Zq2 s := by
  simp [Zq2]

theorem Zq104 (a : ℂ) :
    PowerSeries.X *
        PowerSeries.derivative ℂ (Zq6 a) =
      Zq6 a * Zq7 a := by
  have hinverse : Zq14 1 a * Zq6 a = 1 := by
    simpa only [Zq6, pow_one] using
      (Zq126 (R := ℂ) a (e := 1) one_ne_zero)
  have hderivative :
      PowerSeries.derivative ℂ (Zq6 a) =
        PowerSeries.C (-a) := by
    change PowerSeries.derivative ℂ
      (1 - PowerSeries.C a * PowerSeries.X) = _
    rw [map_sub, ← map_one (PowerSeries.C (R := ℂ)),
      PowerSeries.derivative_C, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one, zero_sub, map_neg]
  rw [hderivative]
  calc
    PowerSeries.X * PowerSeries.C (-a) =
        PowerSeries.C (-a) * PowerSeries.X := mul_comm _ _
    _ = PowerSeries.C (-a) * PowerSeries.X *
        (Zq14 1 a * Zq6 a) := by
      rw [hinverse, mul_one]
    _ = Zq6 a * Zq7 a := by
      simp only [Zq7]
      ac_rfl

theorem Zq162 (a : ℂ) {n : Nat}
    (hn : n ≠ 0) :
    PowerSeries.coeff n (Zq7 a) = -(a ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Zq7]
  rw [show PowerSeries.C (-a) * PowerSeries.X * Zq14 1 a =
      PowerSeries.C (-a) * (PowerSeries.X * Zq14 1 a) by
        rw [mul_assoc]]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    Zq86 a one_ne_zero, if_pos (one_dvd k)]
  simp only [Nat.div_one]
  rw [pow_succ]
  ring

theorem Zq97
    (s : Multiset ℂ) :
    PowerSeries.X *
        PowerSeries.derivative ℂ (Zq5 s) =
      Zq5 s * Zq2 s := by
  induction s using Multiset.induction_on with
  | empty =>
      simp [Zq5, Zq2]
  | cons a s ih =>
      rw [Zq168,
        Zq35]
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      calc
        PowerSeries.X *
            (Zq6 a *
                PowerSeries.derivative ℂ (Zq5 s) +
              Zq5 s *
                PowerSeries.derivative ℂ (Zq6 a)) =
            Zq6 a *
                (PowerSeries.X *
                  PowerSeries.derivative ℂ (Zq5 s)) +
              Zq5 s *
                (PowerSeries.X *
                  PowerSeries.derivative ℂ (Zq6 a)) := by
          rw [mul_add]
          congr 1 <;> ac_rfl
        _ = Zq6 a *
              (Zq5 s * Zq2 s) +
            Zq5 s *
              (Zq6 a * Zq7 a) := by
          rw [ih, Zq104]
        _ = Zq6 a * Zq5 s *
            (Zq7 a + Zq2 s) := by
          rw [mul_add]
          ac_rfl

theorem Zq114
    (s : Multiset ℂ) {n : Nat} (hn : n ≠ 0) :
    PowerSeries.coeff n (Zq2 s) =
      -(s.map (fun a ↦ a ^ n)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [Zq2]
  | cons a s ih =>
      rw [Zq35, Multiset.map_cons,
        Multiset.sum_cons]
      change PowerSeries.coeff n
          (Zq7 a + Zq2 s) =
        -(a ^ n + (s.map (fun z ↦ z ^ n)).sum)
      rw [map_add, Zq162 a hn, ih]
      rw [neg_add]

theorem Zq79
    (s : Multiset ℂ) :
    PowerSeries.constantCoeff (Zq2 s) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  induction s using Multiset.induction_on with
  | empty => simp [Zq2]
  | cons a s ih =>
      rw [Zq35, map_add, ih, add_zero,
        Zq7]
      rw [show PowerSeries.C (-a) * PowerSeries.X * Zq14 1 a =
          PowerSeries.C (-a) * (PowerSeries.X * Zq14 1 a) by
        rw [mul_assoc], PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_X_mul, mul_zero]

end RationalWeil

end Erdos387

end

noncomputable section

namespace Erdos387

open Polynomial

open scoped BigOperators

namespace RationalWeil

def Zq1 (K : Type*) [Field K] (n : Nat) :=
  {P : MonicIrreducibleLE K n // P.poly.natDegree ∣ n}

namespace Zq1

variable {K : Type*} [Field K] {n : Nat}

def poly (P : Zq1 K n) : K[X] := P.1.poly

theorem monic (P : Zq1 K n) : P.poly.Monic := P.1.monic

theorem Zq38 (P : Zq1 K n) : Irreducible P.poly :=
  P.1.Zq38

theorem Zq234 (P : Zq1 K n) : P.poly.natDegree ∣ n :=
  P.2

end Zq1

variable (K : Type*) [Field K] [Fintype K]

variable (p n : Nat) [Fact p.Prime] [CharP K p] [NeZero n]

noncomputable local instance : Fintype (FiniteField.Extension K p n) :=
  Fintype.ofFinite _

private noncomputable def Zq15
    (c : ConjRootClass K (FiniteField.Extension K p n)) :
    Zq1 K n := by
  let P : K[X] := c.minpoly
  have hdiv : P.natDegree ∣ n := by
    rw [← FiniteField.finrank_extension K p n]
    exact c.irreducible_minpoly.natDegree_dvd_finrank c.splits_minpoly
  exact
    ⟨{ poly := P
       Zq38 := c.irreducible_minpoly
       monic := c.monic_minpoly
       natDegree_le := Nat.le_of_dvd (NeZero.pos n) hdiv }, hdiv⟩

private theorem Zq39 :
    Function.Injective (Zq15 K p n) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg (fun P : Zq1 K n ↦ P.poly) h

omit [Fintype K] in

private theorem Zq55 [Finite K]
    (P : Zq1 K n) :
    ∃ x : FiniteField.Extension K p n, minpoly K x = P.poly := by
  let : Fact (Irreducible P.poly) := ⟨P.Zq38⟩
  have hfinrank : Module.finrank K (AdjoinRoot P.poly) = P.poly.natDegree := by
    rw [(AdjoinRoot.powerBasis P.Zq38.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have hdvd : Module.finrank K (AdjoinRoot P.poly) ∣
      Module.finrank K (FiniteField.Extension K p n) := by
    rw [hfinrank, FiniteField.finrank_extension K p n]
    exact P.Zq234
  let f : AdjoinRoot P.poly →ₐ[K] FiniteField.Extension K p n :=
    (FiniteField.nonempty_algHom_of_finrank_dvd hdvd).some
  let x : FiniteField.Extension K p n := f (AdjoinRoot.root P.poly)
  refine ⟨x, ?_⟩
  have hroot : aeval (AdjoinRoot.root P.poly) P.poly = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root P.poly
  have hminpoly : minpoly K (AdjoinRoot.root P.poly) = P.poly := by
    have h := minpoly.eq_of_irreducible P.Zq38 hroot
    simpa [P.monic.leadingCoeff] using h.symm
  calc
    minpoly K x = minpoly K (AdjoinRoot.root P.poly) :=
      minpoly.algHom_eq f f.injective _
    _ = P.poly := hminpoly

private theorem Zq37 :
    Function.Surjective (Zq15 K p n) := by
  intro P
  obtain ⟨x, hx⟩ := Zq55 K p n P
  refine ⟨ConjRootClass.mk K x, ?_⟩
  apply Subtype.ext
  apply MonicIrreducibleLE.Zq183
  exact hx

noncomputable def Zq141 :
    ConjRootClass K (FiniteField.Extension K p n) ≃ Zq1 K n :=
  Equiv.ofBijective (Zq15 K p n)
    ⟨Zq39 K p n,
      Zq37 K p n⟩

noncomputable local instance : Fintype (Zq1 K n) := by
  unfold Zq1
  infer_instance

noncomputable local instance :
    Fintype (ConjRootClass K (FiniteField.Extension K p n)) :=
  Fintype.ofEquiv (Zq1 K n)
    (Zq141 K p n).symm

noncomputable local instance
    (c : ConjRootClass K (FiniteField.Extension K p n)) : Fintype c.carrier :=
  Fintype.ofFinite _

section ArbitraryExtension

variable (L : Type*) [Field L] [Finite L] [Algebra K L]

variable [FiniteDimensional K L]

noncomputable local instance : Fintype L := Fintype.ofFinite _

private noncomputable def Zq9
    (hfin : Module.finrank K L = n)
    (c : ConjRootClass K L) : Zq1 K n := by
  let P : K[X] := c.minpoly
  have hdiv : P.natDegree ∣ n := by
    rw [← hfin]
    exact c.irreducible_minpoly.natDegree_dvd_finrank c.splits_minpoly
  exact
    ⟨{ poly := P
       Zq38 := c.irreducible_minpoly
       monic := c.monic_minpoly
       natDegree_le := Nat.le_of_dvd (NeZero.pos n) hdiv }, hdiv⟩

omit [Fintype K] [FiniteDimensional K L] in

private theorem Zq34
    (hfin : Module.finrank K L = n) :
    Function.Injective (Zq9 K n L hfin) := by
  intro c d h
  apply ConjRootClass.minpoly_injective
  exact congrArg (fun P : Zq1 K n ↦ P.poly) h

omit [Fintype K] [NeZero n] [FiniteDimensional K L] in

private theorem Zq27
    (hfin : Module.finrank K L = n)
    (P : Zq1 K n) :
    ∃ x : L, minpoly K x = P.poly := by
  let : Fact (Irreducible P.poly) := ⟨P.Zq38⟩
  have hrootFinrank :
      Module.finrank K (AdjoinRoot P.poly) = P.poly.natDegree := by
    rw [(AdjoinRoot.powerBasis P.Zq38.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have hdvd : Module.finrank K (AdjoinRoot P.poly) ∣
      Module.finrank K L := by
    rw [hrootFinrank, hfin]
    exact P.Zq234
  let f : AdjoinRoot P.poly →ₐ[K] L :=
    (FiniteField.nonempty_algHom_of_finrank_dvd hdvd).some
  let x : L := f (AdjoinRoot.root P.poly)
  refine ⟨x, ?_⟩
  have hroot : aeval (AdjoinRoot.root P.poly) P.poly = 0 := by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root P.poly
  have hminpoly : minpoly K (AdjoinRoot.root P.poly) = P.poly := by
    have h := minpoly.eq_of_irreducible P.Zq38 hroot
    simpa [P.monic.leadingCoeff] using h.symm
  calc
    minpoly K x = minpoly K (AdjoinRoot.root P.poly) :=
      minpoly.algHom_eq f f.injective _
    _ = P.poly := hminpoly

omit [Fintype K] [FiniteDimensional K L] in

private theorem Zq30
    (hfin : Module.finrank K L = n) :
    Function.Surjective (Zq9 K n L hfin) := by
  intro P
  obtain ⟨x, hx⟩ :=
    Zq27 K n L hfin P
  refine ⟨ConjRootClass.mk K x, ?_⟩
  apply Subtype.ext
  apply MonicIrreducibleLE.Zq183
  exact hx

noncomputable def Zq52
    (hfin : Module.finrank K L = n) :
    ConjRootClass K L ≃ Zq1 K n :=
  Equiv.ofBijective (Zq9 K n L hfin)
    ⟨Zq34 K n L hfin,
      Zq30 K n L hfin⟩

noncomputable local instance : Fintype (Zq1 K n) := by
  unfold Zq1
  infer_instance

noncomputable local instance
    (c : ConjRootClass K L) : Fintype c.carrier := Fintype.ofFinite _

omit [Fintype K] [FiniteDimensional K L] in

theorem Zq117
    (c : ConjRootClass K L) :
    Fintype.card c.carrier = c.minpoly.natDegree := by
  calc
    Fintype.card c.carrier = Fintype.card (c.minpoly.rootSet L) :=
      Fintype.card_congr
        (Equiv.setCongr c.rootSet_minpoly_eq_carrier).symm
    _ = c.minpoly.natDegree :=
      Polynomial.card_rootSet_eq_natDegree c.separable_minpoly c.splits_minpoly

omit [Fintype K] [NeZero n] in

theorem Zq73
    (_hfin : Module.finrank K L = n)
    [Fintype (ConjRootClass K L)]
    {A : Type*} [AddCommMonoid A] (f : K[X] → A) :
    (∑ x : L, f (minpoly K x)) =
      ∑ c : ConjRootClass K L,
        c.minpoly.natDegree • f c.minpoly := by
  classical
  rw [← Fintype.sum_fiberwise (ConjRootClass.mk K)
    (fun x : L ↦ f (minpoly K x))]
  apply Finset.sum_congr rfl
  intro c hc
  calc
    (∑ x : {x : L // ConjRootClass.mk K x = c},
        f (minpoly K x.1)) =
        ∑ _x : {x : L // ConjRootClass.mk K x = c}, f c.minpoly := by
      apply Fintype.sum_congr
      intro x
      rw [← ConjRootClass.minpoly_mk (K := K) x.1, x.2]
    _ = Fintype.card {x : L // ConjRootClass.mk K x = c} •
        f c.minpoly := by
      simp
    _ = Fintype.card c.carrier • f c.minpoly := by
      congr 1
      apply Fintype.card_congr
      exact
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    _ = c.minpoly.natDegree • f c.minpoly := by
      rw [Zq117 K L c]

theorem Zq101
    (hfin : Module.finrank K L = n)
    {A : Type*} [AddCommMonoid A] (f : K[X] → A) :
    (∑ x : L, f (minpoly K x)) =
      ∑ P : MonicIrreducibleLE K n,
        if P.poly.natDegree ∣ n then P.poly.natDegree • f P.poly else 0 := by
  classical
  let : Fintype (ConjRootClass K L) :=
    Fintype.ofEquiv (Zq1 K n)
      (Zq52 K n L hfin).symm
  rw [Zq73 K n L hfin]
  calc
    (∑ c : ConjRootClass K L,
        c.minpoly.natDegree • f c.minpoly) =
        ∑ P : Zq1 K n, P.poly.natDegree • f P.poly := by
      exact (Zq52 K n L hfin).sum_comp
        (fun P ↦ P.poly.natDegree • f P.poly)
    _ = ∑ P ∈ (Finset.univ : Finset (MonicIrreducibleLE K n)).filter
          (fun P ↦ P.poly.natDegree ∣ n), P.poly.natDegree • f P.poly := by
      symm
      apply Finset.sum_subtype
      intro P
      simp
    _ = ∑ P : MonicIrreducibleLE K n,
          if P.poly.natDegree ∣ n then P.poly.natDegree • f P.poly else 0 := by
      exact Finset.sum_filter _ _

end ArbitraryExtension

end RationalWeil

end Erdos387

end

noncomputable section

namespace Waring.Analytic

open scoped BigOperators

namespace Weil

theorem Zq82 {N : Nat}
    (z w : Fin N → Complex) (hz : Function.Injective z)
    (hw : ∀ i, w i ≠ 0) (C : Real) (n0 : Nat)
    (hbound : ∀ n, n0 ≤ n →
      norm (∑ i, w i * z i ^ n) ≤ C) :
    ∀ i, norm (z i) ≤ 1 := by
  let V : Matrix (Fin N) (Fin N) Complex := Matrix.vandermonde z
  have hdet : V.det ≠ 0 := by
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hz
  intro i
  have hC : 0 ≤ C :=
    (norm_nonneg (∑ k, w k * z k ^ n0)).trans (hbound n0 le_rfl)
  let D : Real := ∑ j : Fin N, C * norm (V.adjugate j i)
  have hwindow (n : Nat) :
      (fun j : Fin N => ∑ k, w k * z k ^ (n + (j : Nat))) =
        Matrix.vecMul (fun k => w k * z k ^ n) V := by
    funext j
    simp only [Matrix.vecMul_apply_eq_sum, V, Matrix.vandermonde_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add]
    ring
  have hisolate (n : Nat) :
      Matrix.vecMul
          (fun j : Fin N => ∑ k, w k * z k ^ (n + (j : Nat)))
          V.adjugate i = V.det * (w i * z i ^ n) := by
    rw [hwindow, Matrix.vecMul_vecMul, Matrix.mul_adjugate]
    rw [Matrix.vecMul_smul, Matrix.vecMul_one]
    rfl
  have hlinear (n : Nat) :
      V.det * (w i * z i ^ n) =
        ∑ j : Fin N,
          (∑ k, w k * z k ^ (n + (j : Nat))) * V.adjugate j i := by
    rw [← hisolate n]
    rfl
  have hfinite (n : Nat) (hn : n0 ≤ n) :
      norm (V.det * (w i * z i ^ n)) ≤ D := by
    rw [hlinear]
    calc
      norm (∑ j : Fin N,
          (∑ k, w k * z k ^ (n + (j : Nat))) * V.adjugate j i) ≤
          ∑ j : Fin N,
            norm ((∑ k, w k * z k ^ (n + (j : Nat))) *
              V.adjugate j i) := norm_sum_le _ _
      _ = ∑ j : Fin N,
          norm (∑ k, w k * z k ^ (n + (j : Nat))) *
            norm (V.adjugate j i) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [norm_mul]
      _ ≤ ∑ j : Fin N, C * norm (V.adjugate j i) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right
          (hbound (n + (j : Nat)) (by omega)) (norm_nonneg _)
      _ = D := rfl
  by_contra hi
  have hiOne : 1 < norm (z i) := lt_of_not_ge hi
  have hdetNorm : 0 < norm V.det := norm_pos_iff.mpr hdet
  have hwNorm : 0 < norm (w i) := norm_pos_iff.mpr (hw i)
  have hscale : 0 < norm V.det * norm (w i) := mul_pos hdetNorm hwNorm
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt
    (D / (norm V.det * norm (w i))) hiOne
  let n := m + n0
  have hm_le_n : m ≤ n := by omega
  have hn0_le_n : n0 ≤ n := by omega
  have hpow : norm (z i) ^ m ≤ norm (z i) ^ n :=
    pow_le_pow_right₀ hiOne.le hm_le_n
  have hgrowth : D < (norm V.det * norm (w i)) * norm (z i) ^ n := by
    have hm' : D < norm (z i) ^ m * (norm V.det * norm (w i)) :=
      (div_lt_iff₀ hscale).mp hm
    nlinarith
  have hupper := hfinite n hn0_le_n
  rw [norm_mul, norm_mul, norm_pow] at hupper
  nlinarith

theorem Zq57
    {ι : Type*} [Fintype ι] (z w : ι → Complex)
    (hz : Function.Injective z) (hw : ∀ i, w i ≠ 0)
    (C : Real) (n0 : Nat)
    (hbound : ∀ n, n0 ≤ n → norm (∑ i, w i * z i ^ n) ≤ C) :
    ∀ i, norm (z i) ≤ 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let z' : Fin (Fintype.card ι) → Complex := fun j => z (e.symm j)
  let w' : Fin (Fintype.card ι) → Complex := fun j => w (e.symm j)
  have hz' : Function.Injective z' := by
    intro a b hab
    exact e.symm.injective (hz hab)
  have hw' : ∀ j, w' j ≠ 0 := fun j => hw (e.symm j)
  have hbound' : ∀ n, n0 ≤ n →
      norm (∑ j, w' j * z' j ^ n) ≤ C := by
    intro n hn
    have hsum := e.sum_comp (fun j => w' j * z' j ^ n)
    rw [← hsum]
    simpa [z', w'] using hbound n hn
  have hcore := Zq82
    z' w' hz' hw' C n0 hbound'
  intro i
  simpa [z'] using hcore (e i)

theorem Zq83
    (s : Multiset Complex) (C : Real) (n0 : Nat)
    (hbound : ∀ n, n0 ≤ n →
      norm ((s.map fun z => z ^ n).sum) ≤ C) :
    ∀ z ∈ s, norm z ≤ 1 := by
  classical
  let t := s.toFinset
  let w : t → Complex := fun z => (s.count (z : Complex) : Complex)
  have hw : ∀ z : t, w z ≠ 0 := by
    intro z
    dsimp [w]
    exact Nat.cast_ne_zero.mpr
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)).ne'
  have hbound' : ∀ n, n0 ≤ n →
      norm (∑ z : t, w z * (z : Complex) ^ n) ≤ C := by
    intro n hn
    have hgroup :
        (∑ z ∈ s.toFinset, (s.count z : Complex) * z ^ n) =
          (s.map fun z => z ^ n).sum := by
      simpa [nsmul_eq_mul] using
        (Finset.sum_multiset_map_count s (fun z : Complex => z ^ n)).symm
    rw [show (∑ z : t, w z * (z : Complex) ^ n) =
        ∑ z ∈ s.toFinset, (s.count z : Complex) * z ^ n by
      simpa [t, w] using
        (s.toFinset.sum_attach
          (fun z => (s.count z : Complex) * z ^ n))]
    rw [hgroup]
    exact hbound n hn
  have hcore := Zq57
    (fun z : t => (z : Complex)) w Subtype.val_injective hw C n0 hbound'
  intro z hz
  exact hcore ⟨z, Multiset.mem_toFinset.mpr hz⟩

theorem Zq67
    (s : Multiset Complex) {q C : Real} (hq : 0 < q) (n0 : Nat)
    (hbound : ∀ m, n0 ≤ m →
      norm ((s.map fun z => z ^ (2 * m)).sum) ≤ C * q ^ m) :
    ∀ z ∈ s, norm z ≤ Real.sqrt q := by
  let u : Multiset Complex := s.map fun z => z ^ 2 / (q : Complex)
  have huBound : ∀ m, n0 ≤ m →
      norm ((u.map fun z => z ^ m).sum) ≤ C := by
    intro m hm
    have hpower :
        (u.map fun z => z ^ m).sum =
          (s.map fun z => z ^ (2 * m)).sum / (q : Complex) ^ m := by
      dsimp [u]
      rw [Multiset.map_map]
      rw [show ((fun z : Complex => z ^ m) ∘
          fun z => z ^ 2 / (q : Complex)) =
          fun z => z ^ (2 * m) / (q : Complex) ^ m by
        funext z
        rw [Function.comp_apply, div_pow, ← pow_mul]]
      exact Multiset.sum_map_div s (fun z => z ^ (2 * m)) ((q : Complex) ^ m)
    rw [hpower, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hq.le]
    rw [div_le_iff₀ (pow_pos hq m)]
    simpa [mul_comm] using hbound m hm
  have hu := Zq83 u C n0 huBound
  intro z hz
  have hzMem : z ^ 2 / (q : Complex) ∈ u := by
    exact Multiset.mem_map.mpr ⟨z, hz, rfl⟩
  have hzNorm := hu _ hzMem
  rw [norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hq.le] at hzNorm
  exact Real.le_sqrt_of_sq_le ((div_le_one₀ hq).mp hzNorm)

end Weil

end Waring.Analytic

end

noncomputable section

namespace Erdos387

open Polynomial PowerSeries

open scoped BigOperators PowerSeries

namespace RationalWeil

section Generic

variable {p : ℕ} [Fact p.Prime]

def Zq12 (w : (ZMod p)[X] → ℂ) (n : ℕ) : ℂ :=
  ∑ c : Fin n → ZMod p, w (Zq44 n c)

def artinL (w : (ZMod p)[X] → ℂ) (M : ℕ) : ℂ[X] :=
  ∑ n ∈ Finset.range M, Polynomial.monomial n (Zq12 w n)

theorem Zq219 (w : (ZMod p)[X] → ℂ) {M : ℕ}
    (hvan : ∀ n, M ≤ n → Zq12 w n = 0) (n : ℕ) :
    (artinL w M).coeff n = Zq12 w n := by
  classical
  rw [artinL, finsetSum_coeff]
  by_cases hn : n < M
  · rw [Finset.sum_eq_single n]
    · simp
    · intro k hk hkn
      rw [Polynomial.coeff_monomial]
      simp only [if_neg hkn]
    · simp [hn]
  · rw [hvan n (not_lt.mp hn)]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Polynomial.coeff_monomial]
    have hkn : k ≠ n := by
      intro h
      subst k
      exact hn (Finset.mem_range.mp hk)
    simp only [if_neg hkn]

theorem Zq151
    {K : Type*} [Field K] (c : Fin 0 → K) :
    Zq44 0 c = 1 := by
  rw [Zq44]
  have hc : c = 0 := Subsingleton.elim _ _
  subst c
  simp [Zq47]

theorem Zq113 (w : (ZMod p)[X] → ℂ) (hone : w 1 = 1) :
    Zq12 w 0 = 1 := by
  classical
  rw [Zq12]
  simp only [Zq151, hone]
  simp

theorem Zq243 (w : (ZMod p)[X] → ℂ) (hone : w 1 = 1) {M : ℕ}
    (hvan : ∀ n, M ≤ n → Zq12 w n = 0) :
    (artinL w M).coeff 0 = 1 := by
  rw [Zq219 w hvan, Zq113 w hone]

theorem Zq229 (w : (ZMod p)[X] → ℂ) (hone : w 1 = 1) {M : ℕ}
    (hvan : ∀ n, M ≤ n → Zq12 w n = 0) :
    (artinL w M).natDegree < M := by
  have hM : 0 < M := by
    by_contra h
    have := hvan 0 (by omega)
    rw [Zq113 w hone] at this
    exact one_ne_zero this
  rw [Nat.lt_iff_le_pred hM]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [Zq219 w hvan]
  exact hvan n (by omega)

theorem Zq267 (w : (ZMod p)[X] → ℂ)
    (hmul : ∀ F G, w (F * G) = w F * w G) (hone : w 1 = 1)
    (s : Multiset (ZMod p)[X]) :
    w s.prod = (s.map w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [hone]
  | cons F s ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        hmul, ih]

theorem Zq153 (w : (ZMod p)[X] → ℂ)
    (hmul : ∀ F G, w (F * G) = w F * w G) (hone : w 1 = 1) {N : ℕ}
    (m : MonicIrreducibleLE (ZMod p) N →₀ Nat) :
    Zq8 (fun P ↦ w P.poly) m =
      w (Zq19 m) := by
  let s : Multiset (ZMod p)[X] :=
    m.toMultiset.map MonicIrreducibleLE.poly
  calc
    Zq8 (fun P ↦ w P.poly) m =
        (m.toMultiset.map (fun P ↦ w P.poly)).prod :=
      (Zq61 _ m).symm
    _ = (s.map w).prod := by
      simp only [s, Multiset.map_map, Function.comp_apply]
    _ = w s.prod := (Zq267 w hmul hone s).symm
    _ = w (Zq19 m) := rfl

theorem Zq150 (w : (ZMod p)[X] → ℂ) (n : ℕ) :
    (∑ F : {F : (ZMod p)[X] // F.Monic ∧ F.natDegree = n}, w F.1) =
      Zq12 w n := by
  rw [Zq12]
  let e := Zq93 (K := ZMod p) n
  calc
    (∑ F : {F : (ZMod p)[X] // F.Monic ∧ F.natDegree = n}, w F.1) =
        ∑ c : Fin n → ZMod p, w (e.symm c).1 :=
      (e.symm.sum_comp (fun F ↦ w F.1)).symm
    _ = ∑ c : Fin n → ZMod p, w (Zq44 n c) := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Zq122]

theorem Zq33 (w : (ZMod p)[X] → ℂ)
    (hmul : ∀ F G, w (F * G) = w F * w G) (hone : w 1 = 1) {N n : ℕ}
    (hnN : n ≤ N) :
    PowerSeries.coeff n
        (∏ P : MonicIrreducibleLE (ZMod p) N,
          Zq14 P.poly.natDegree (w P.poly)) =
      Zq12 w n := by
  classical
  rw [Zq106 hnN]
  calc
    (∑ F : {F : (ZMod p)[X] // F.Monic ∧ F.natDegree = n},
        Zq8 (fun P ↦ w P.poly)
          (Zq48 hnN F)) =
        ∑ F : {F : (ZMod p)[X] // F.Monic ∧ F.natDegree = n}, w F.1 := by
      apply Finset.sum_congr rfl
      intro F hF
      rw [Zq153 w hmul hone,
        Zq23]
    _ = Zq12 w n := Zq150 w n

theorem Zq160 {A : ℂ[X]} (hA0 : A.coeff 0 = 1) :
    A.reverse.Monic := by
  rw [Monic, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero (by rw [hA0]; exact one_ne_zero), hA0]

theorem Zq158 {A : ℂ[X]} (hA0 : A.coeff 0 = 1) :
    A = (A.reverse.roots.map
        (fun a ↦ (1 : ℂ[X]) - Polynomial.C a * Polynomial.X)).prod := by
  let Q := A.reverse
  have hA0' : A.coeff 0 ≠ 0 := by rw [hA0]; exact one_ne_zero
  have hQmonic : Q.Monic := Zq160 hA0
  have hsplit : Q.Splits := IsAlgClosed.splits Q
  have hfactor := hsplit.eq_prod_roots_of_monic hQmonic
  have hreversed := congrArg reverse hfactor
  rw [Zq99 hA0'] at hreversed
  rw [Zq128] at hreversed
  simpa only [Q, Multiset.map_map, Function.comp_apply,
    Zq265] using hreversed

theorem Zq207 {A : ℂ[X]} {M : ℕ} (h : A.natDegree < M) :
    Multiset.card A.reverse.roots < M := by
  rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits A.reverse)]
  exact (reverse_natDegree_le _).trans_lt h

theorem Zq154 {A : ℂ[X]} (hA0 : A.coeff 0 = 1) :
    (A : PowerSeries ℂ) = Zq5 A.reverse.roots := by
  let s := A.reverse.roots
  calc
    (A : PowerSeries ℂ) =
        (((s.map
          (fun a ↦ 1 - Polynomial.C a * Polynomial.X)).prod :
            Polynomial ℂ) : PowerSeries ℂ) :=
      congrArg (fun F : Polynomial ℂ ↦ (F : PowerSeries ℂ))
        (Zq158 hA0)
    _ = (s.map
          (fun a ↦ ((((1 : Polynomial ℂ) -
            Polynomial.C a * Polynomial.X) : Polynomial ℂ) :
              PowerSeries ℂ))).prod := by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih => simp [ih]
    _ = Zq5 s := by
      rw [Zq5]
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro a ha
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
        Polynomial.coe_C, Polynomial.coe_X]
      rfl

theorem Zq218 {A : ℂ[X]} (hA0 : A.coeff 0 = 1) :
    PowerSeries.X * PowerSeries.derivative ℂ (A : PowerSeries ℂ) =
      (A : PowerSeries ℂ) * Zq2 A.reverse.roots := by
  rw [Zq154 hA0]
  exact Zq97 _

theorem Zq136 (w : (ZMod p)[X] → ℂ)
    (hmul : ∀ F G, w (F * G) = w F * w G) (hone : w 1 = 1) {M : ℕ}
    (hvan : ∀ n, M ≤ n → Zq12 w n = 0) {n : ℕ} (hn : n ≠ 0) :
    (∑ P : MonicIrreducibleLE (ZMod p) n,
      if P.poly.natDegree ∣ n then
        (P.poly.natDegree : ℂ) * w P.poly ^ (n / P.poly.natDegree)
      else 0) =
      -((artinL w M).reverse.roots.map (fun a ↦ a ^ n)).sum := by
  classical
  rw [← Zq139 hn]
  let W : MonicIrreducibleLE (ZMod p) n → ℂ := fun P ↦ w P.poly
  have h0 := Zq243 w hone hvan
  calc
    PowerSeries.coeff n (Zq17 W) =
        PowerSeries.coeff n (Zq2
          (artinL w M).reverse.roots) := by
      refine Zq85
        (Zq92 W)
        (Zq218 h0)
        (Zq98 W)
        (Zq79 _) ?_ ?_ le_rfl
      · rw [Zq68,
          Zq33 w hmul hone
            (Nat.zero_le n), Zq113 w hone]
      · intro j hj
        rw [Zq68,
          Zq33 w hmul hone hj,
          Polynomial.coeff_coe, Zq219 w hvan]
    _ = -((artinL w M).reverse.roots.map (fun a ↦ a ^ n)).sum :=
      Zq114 _ hn

theorem Zq148 (w : (ZMod p)[X] → ℂ)
    (hmul : ∀ F G, w (F * G) = w F * w G) (hone : w 1 = 1) {M : ℕ}
    (hvan : ∀ n, M ≤ n → Zq12 w n = 0) {n : ℕ} (hn : n ≠ 0)
    (L : Type*) [Field L] [Finite L] [Algebra (ZMod p) L]
    [FiniteDimensional (ZMod p) L] [Fintype L]
    (hfin : Module.finrank (ZMod p) L = n) :
    (∑ x : L, w (minpoly (ZMod p) x) ^ (n / (minpoly (ZMod p) x).natDegree)) =
      -((artinL w M).reverse.roots.map (fun a ↦ a ^ n)).sum := by
  classical
  have : NeZero n := ⟨hn⟩
  obtain rfl : ‹Fintype L› = Fintype.ofFinite L := Subsingleton.elim _ _
  have h := Zq101
    (ZMod p) n L hfin
    (fun P : (ZMod p)[X] ↦ w P ^ (n / P.natDegree))
  rw [h]
  simpa only [nsmul_eq_mul] using Zq136 w hmul hone hvan hn

end Generic

end RationalWeil

end Erdos387

end

section NormSection

open Polynomial IntermediateField

theorem Zq197 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (x : L) (a : K) :
    Algebra.norm K (x + algebraMap K L a) =
      ((-1) ^ (minpoly K x).natDegree * (minpoly K x).eval (-a)) ^
        (Module.finrank K L / (minpoly K x).natDegree) := by
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set y : L := x + algebraMap K L a with hy
  have hyi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hmin : minpoly K y = (minpoly K x).comp (X - C a) := by
    rw [hy, minpoly.add_algebraMap]
  have hdeg : (minpoly K y).natDegree = (minpoly K x).natDegree := by
    rw [hmin, natDegree_comp, natDegree_X_sub_C, mul_one]
  rw [Algebra.norm_eq_norm_adjoin K y]
  have h1 : Algebra.norm K (IntermediateField.AdjoinSimple.gen K y) =
      (-1) ^ (minpoly K x).natDegree * (minpoly K x).eval (-a) := by
    rw [← IntermediateField.adjoin.powerBasis_gen hyi,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
      IntermediateField.adjoin.powerBasis_dim, hdeg]
    congr 1
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hmin,
      coeff_zero_eq_eval_zero, eval_comp]
    simp
  rw [h1]
  congr 1
  have hd : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hx
  have hfr := Module.finrank_mul_finrank K K⟮y⟯ L
  rw [IntermediateField.adjoin.finrank hyi, hdeg] at hfr
  rw [← hfr, Nat.mul_div_cancel_left _ hd]

end NormSection

section SumSection

open Polynomial

theorem Zq244 {G M : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup M]
    [Fintype M] [DecidableEq M] (f : G →+ M) (hf : Function.Surjective f) (g : M → ℂ) :
    (∑ c, g (f c)) = ((Finset.univ.filter (fun c => f c = 0)).card : ℂ) * ∑ y, g y := by
  classical
  calc (∑ c, g (f c)) = ∑ y, ∑ c ∈ Finset.univ.filter (fun c => f c = y), g (f c) :=
        (Finset.sum_fiberwise Finset.univ f (fun c => g (f c))).symm
    _ = ∑ y, ((Finset.univ.filter (fun c => f c = 0)).card : ℂ) * g y := by
        apply Finset.sum_congr rfl
        intro y _
        have hc : (Finset.univ.filter (fun c => f c = y)).card =
            (Finset.univ.filter (fun c => f c = 0)).card :=
          AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) ⟨0, map_zero f⟩
        rw [Finset.sum_congr rfl (g := fun _ => g y)
          (fun c hc => by rw [(Finset.mem_filter.mp hc).2])]
        rw [Finset.sum_const, hc, nsmul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]

end SumSection

noncomputable section

namespace Erdos387.RationalWeil

open Polynomial

section Weight

variable {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) {m : ℕ} (a : Fin m → ZMod p)
  (ε : Fin m → Bool)

def chiAt (i : Fin m) : MulChar (ZMod p) ℂ := if ε i then χ else χ⁻¹

def wt (F : (ZMod p)[X]) : ℂ :=
  ∏ i, chiAt χ ε i ((-1) ^ F.natDegree * F.eval (-a i))

theorem wt_one : wt χ a ε (1 : (ZMod p)[X]) = 1 := by
  simp [wt]

theorem wt_zero (hm : 0 < m) : wt χ a ε (0 : (ZMod p)[X]) = 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i⟩ := this
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [MulChar.map_zero]

theorem wt_mul (hm : 0 < m) (F G : (ZMod p)[X]) :
    wt χ a ε (F * G) = wt χ a ε F * wt χ a ε G := by
  by_cases hF : F = 0
  · subst hF; simp [wt_zero χ a ε hm]
  by_cases hG : G = 0
  · subst hG; simp [wt_zero χ a ε hm]
  unfold wt
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [natDegree_mul hF hG, eval_mul, ← map_mul]
  congr 1
  ring

theorem Zq174 {K : Type*} [Field K] (n : ℕ) (c : Fin n → K) :
    (Zq44 n c).natDegree = n := by
  unfold Zq44
  have h1 : (Zq47 n c).degree < n := by
    have := ((degreeLTEquiv K n).symm c).2
    exact mem_degreeLT.mp this
  rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]

def Zq225 (n : ℕ) : (Fin n → ZMod p) →+ (Fin m → ZMod p) :=
  AddMonoidHom.mk' (fun c i => (Zq47 n c).eval (-a i)) (by
    intro c d
    funext i
    simp [Zq227])

theorem Zq213 (ha : Function.Injective a) {n : ℕ} (hn : m ≤ n) :
    Function.Surjective (Zq225 a n) := by
  intro y
  have hinj : Set.InjOn (fun i => -a i) (↑(Finset.univ : Finset (Fin m))) :=
    fun i _ j _ h => ha (neg_injective h)
  let r := Lagrange.interpolate (Finset.univ : Finset (Fin m)) (fun i => -a i) y
  have hdeg : r ∈ degreeLT (ZMod p) n := by
    rw [mem_degreeLT]
    refine lt_of_lt_of_le (Lagrange.degree_interpolate_lt y hinj) ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hn
  refine ⟨Zq127 n r hdeg, ?_⟩
  funext i
  simp only [Zq225, AddMonoidHom.mk'_apply]
  rw [Zq96]
  exact Lagrange.eval_interpolate_at_node y hinj (Finset.mem_univ i)

theorem Zq173 (hχ : χ ≠ 1) (ha : Function.Injective a)
    (hε : ∃ i, ε i = true) {n : ℕ} (hn : m ≤ n) :
    Zq12 (wt χ a ε) n = 0 := by
  classical
  obtain ⟨i0, hi0⟩ := hε
  set v : Fin m → ZMod p := fun i => (-a i) ^ n with hv
  set G : (Fin m → ZMod p) → ℂ :=
    fun y => ∏ i, chiAt χ ε i ((-1) ^ n * y i) with hG
  have h1 : Zq12 (wt χ a ε) n =
      ∑ c : Fin n → ZMod p, G (Zq225 a n c + v) := by
    unfold Zq12
    apply Finset.sum_congr rfl
    intro c _
    unfold wt
    rw [Zq174]
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    simp [Zq44, Zq225, hv, add_comm]
  rw [h1]
  have h2 := Zq244 (Zq225 a n) (Zq213 a ha hn)
    (fun y => G (y + v))
  rw [h2]
  have h3 : (∑ y : Fin m → ZMod p, G (y + v)) = ∑ y, G y :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ (fun y => rfl)
  rw [h3, hG]
  have h4 : (∑ y : Fin m → ZMod p, ∏ i, chiAt χ ε i ((-1) ^ n * y i)) =
      ∏ i, ∑ t : ZMod p, chiAt χ ε i ((-1) ^ n * t) := by
    rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (ZMod p)))
      (fun i t => chiAt χ ε i ((-1) ^ n * t))]
    simp [Fintype.piFinset_univ]
  rw [h4]
  have h5 : (∑ t : ZMod p, chiAt χ ε i0 ((-1) ^ n * t)) = 0 := by
    have hu : ((-1 : ZMod p) ^ n) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have : (∑ t : ZMod p, chiAt χ ε i0 ((-1) ^ n * t)) = ∑ t : ZMod p, chiAt χ ε i0 t :=
      Fintype.sum_equiv (Equiv.mulLeft₀ _ hu) _ _ (fun t => rfl)
    rw [this]
    simp only [chiAt, hi0, if_true]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  rw [Finset.prod_eq_zero (Finset.mem_univ i0) h5, mul_zero]

end Weight

end Erdos387.RationalWeil

end

noncomputable section

namespace Erdos387.RationalWeil

section Final

variable {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) {m : ℕ} (a : Fin m → ZMod p)
  (ε : Fin m → Bool)

theorem Zq252 (hχ : χ ≠ 1) (ha : Function.Injective a) (hε : ∃ i, ε i = true) :
    ∀ n, m ≤ n → Zq12 (wt χ a ε) n = 0 :=
  fun _ hn => Zq173 χ a ε hχ ha hε hn

theorem Zq300 (hχ : χ ≠ 1) (ha : Function.Injective a) (hε : ∃ i, ε i = true)
    {n : ℕ} (hn : n ≠ 0)
    (L : Type*) [Field L] [Finite L] [Algebra (ZMod p) L]
    [FiniteDimensional (ZMod p) L] [Fintype L]
    (hfin : Module.finrank (ZMod p) L = n) :
    (∑ x : L, ∏ i, (if ε i then χ else χ⁻¹)
        (Algebra.norm (ZMod p) (x + algebraMap (ZMod p) L (a i)))) =
      -((artinL (wt χ a ε) m).reverse.roots.map (fun z ↦ z ^ n)).sum := by
  have hm : 0 < m := by
    obtain ⟨i, _⟩ := hε
    exact Fin.pos i
  rw [← Zq148 (wt χ a ε) (wt_mul χ a ε hm) (wt_one χ a ε)
    (Zq252 χ a ε hχ ha hε) hn L hfin]
  apply Finset.sum_congr rfl
  intro x _
  unfold wt
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have h1 := Zq197 (K := ZMod p) (L := L) x (a i)
  rw [hfin] at h1
  change chiAt χ ε i _ = _
  rw [h1, map_pow]

end Final

end Erdos387.RationalWeil

end

section FinalThm

open Erdos387.RationalWeil

theorem Zq278 (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (m : ℕ)
    (a : Fin m → ZMod p) (ha : Function.Injective a) (ε : Fin m → Bool)
    (hε : ∃ i, ε i = true) (hB : ExtBound p χ m a ε) :
    ‖∑ x : ZMod p, ∏ i, (if ε i then χ else χ⁻¹) (x + a i)‖ ≤ ((m : ℝ) - 1) * Real.sqrt p := by
  classical
  obtain ⟨C, hC⟩ := hB
  have hm : 0 < m := by
    obtain ⟨i, _⟩ := hε
    exact Fin.pos i
  have hpReal : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set roots := (artinL (wt χ a ε) m).reverse.roots with hroots
  have hpowers : ∀ k, 1 ≤ k → ‖(roots.map fun z ↦ z ^ (2 * k)).sum‖ ≤ C * (p : ℝ) ^ k := by
    intro k hk
    have hk0 : 2 * k ≠ 0 := by omega
    have h1 := hC (2 * k) (by omega)
    let _ := Fintype.ofFinite (GaloisField p (2 * k))
    have h2 := Zq300 χ a ε hχ ha hε hk0 (GaloisField p (2 * k))
      (GaloisField.finrank p hk0)
    have h3 : Real.sqrt ((p : ℝ) ^ (2 * k)) = (p : ℝ) ^ k := by
      rw [pow_mul', Real.sqrt_sq (by positivity)]
    rw [h3] at h1
    rw [← norm_neg, ← h2]
    exact h1
  have hradius : ∀ z ∈ roots, ‖z‖ ≤ Real.sqrt (p : ℝ) :=
    Waring.Analytic.Weil.Zq67 roots hpReal 1 hpowers
  have hcard : roots.card ≤ m - 1 := by
    have : roots.card < m := Zq207
      (Zq229 (wt χ a ε) (wt_one χ a ε) (Zq252 χ a ε hχ ha hε))
    omega
  have h1 := Zq300 χ a ε hχ ha hε one_ne_zero (ZMod p) (by simp)
  have h1' : (∑ x : ZMod p, ∏ i, (if ε i then χ else χ⁻¹) (x + a i)) = -roots.sum := by
    simpa using h1
  rw [h1', norm_neg]
  calc ‖roots.sum‖ ≤ (roots.map fun z ↦ ‖z‖).sum := norm_multiset_sum_le roots
    _ ≤ roots.card • Real.sqrt (p : ℝ) := by
        have hmapped := Multiset.sum_le_card_nsmul
          (roots.map fun z ↦ ‖z‖) (Real.sqrt (p : ℝ)) (by
            intro r hr
            obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
            exact hradius z hz)
        simpa only [Multiset.card_map] using hmapped
    _ = (roots.card : ℝ) * Real.sqrt (p : ℝ) := by rw [nsmul_eq_mul]
    _ ≤ ((m : ℝ) - 1) * Real.sqrt p := by
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        have : (roots.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
        rw [Nat.cast_sub hm, Nat.cast_one] at this
        exact this

end FinalThm

open Polynomial

noncomputable section

namespace W1A

section Lucas

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem Zq191 {ν n k : ℕ} (h : n % p ^ ν < k % p ^ ν) :
    (n.choose k : K) = 0 := by
  classical
  have hq : 0 < p ^ ν := pow_pos (Fact.out : p.Prime).pos _
  have key : ((X + 1 : K[X]) ^ n) =
      expand K (p ^ ν) ((X + 1 : K[X]) ^ (n / p ^ ν)) * (X + 1) ^ (n % p ^ ν) := by
    conv_lhs => rw [← Nat.div_add_mod n (p ^ ν), pow_add, pow_mul]
    rw [map_pow, map_add, expand_X, map_one, add_pow_char_pow, one_pow]
  have h1 := Polynomial.coeff_X_add_one_pow K n k
  rw [key, coeff_mul] at h1
  rw [← h1]
  apply Finset.sum_eq_zero
  intro ij hij
  have hs : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [coeff_expand hq]
  by_cases hd : p ^ ν ∣ ij.1
  · rw [if_pos hd, Polynomial.coeff_X_add_one_pow]
    by_cases hj : ij.2 ≤ n % p ^ ν
    · exfalso
      obtain ⟨c, hc⟩ := hd
      have hk2 : k % p ^ ν = ij.2 % p ^ ν := by
        rw [← hs, hc, Nat.mul_add_mod]
      have hk3 := Nat.mod_le ij.2 (p ^ ν)
      omega
    · rw [Polynomial.coeff_X_add_one_pow, Nat.choose_eq_zero_of_lt (n := n % p ^ ν) (k := ij.2) (by omega)]; simp
  · rw [if_neg hd, zero_mul]

end Lucas

section Box

variable {K : Type*} [Field K] {q A : ℕ}

def Zq32 (q A : ℕ) (P : K[X]) : Prop :=
  ∀ n : ℕ, P.coeff n ≠ 0 → n % q < A

theorem Zq32.taylor
    (hq : ∀ n k : ℕ, n % q < k % q → (n.choose k : K) = 0)
    {P : K[X]} (hP : Zq32 q A P) (x : K) :
    Zq32 q A (Polynomial.taylor x P) := by
  intro k hk
  by_contra hkle
  have hkA : A ≤ k % q := Nat.le_of_not_gt hkle
  apply hk
  rw [taylor_coeff, hasseDeriv_apply, Polynomial.sum_def, eval_finsetSum]
  apply Finset.sum_eq_zero
  intro n hn
  have hnA := hP n (Polynomial.mem_support_iff.mp hn)
  have hchoose : (n.choose k : K) = 0 := hq n k (hnA.trans_le hkA)
  simp [hchoose]

theorem Zq32.Zq188
    (hq : ∀ n k : ℕ, n % q < k % q → (n.choose k : K) = 0)
    {P : K[X]}
    (hP : Zq32 q A P) (hP0 : P ≠ 0) (x : K) :
    P.rootMultiplicity x % q < A := by
  have hT : Polynomial.taylor x P ≠ 0 := (Polynomial.taylor_eq_zero x P).not.mpr hP0
  have hcoeff : (Polynomial.taylor x P).coeff (Polynomial.taylor x P).natTrailingDegree ≠ 0 :=
    Polynomial.coeff_natTrailingDegree_ne_zero.mpr hT
  have hres := (hP.taylor hq x) _ hcoeff
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  exact hres

theorem Zq177 {f : K[X]} (hf : f ≠ 0) (x : K) (t : ℕ) :
    (f ^ t).rootMultiplicity x = t * f.rootMultiplicity x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hf) hf), ih]
    ring

def Zq74 (q : ℕ) {A B : ℕ} (i : Fin A × Fin B) : ℕ := i.1 + q * i.2

theorem Zq211 {A B : ℕ} (hA : A ≤ q) (i : Fin A × Fin B) :
    Zq74 q i % q = i.1 := by
  simp [Zq74, Nat.add_mod, Nat.mod_eq_of_lt (i.1.isLt.trans_le hA)]

theorem Zq201 {A B : ℕ} (hA : A ≤ q) :
    Function.Injective (Zq74 q : Fin A × Fin B → ℕ) := by
  intro i j hij
  have ha : (i.1 : ℕ) = j.1 := by
    simpa only [Zq211 hA] using congrArg (fun n => n % q) hij
  have hp0 : 0 < q := (Nat.zero_le _).trans_lt (i.1.isLt.trans_le hA)
  have hmul : q * (i.2 : ℕ) = q * (j.2 : ℕ) := by
    simpa only [Zq74, ha, Nat.add_left_cancel_iff] using hij
  exact Prod.ext (Fin.ext ha) (Fin.ext (Nat.eq_of_mul_eq_mul_left hp0 hmul))

def Zq31 (q : ℕ) {A B : ℕ} (a : Fin A × Fin B → K) : K[X] :=
  ∑ i : Fin A × Fin B, monomial (Zq74 q i) (a i)

theorem Zq221 {A B : ℕ} (hA : A ≤ q)
    (a : Fin A × Fin B → K) (i : Fin A × Fin B) :
    (Zq31 q a).coeff (Zq74 q i) = a i := by
  classical
  rw [Zq31, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne := (Zq201 hA).ne hji
    simp [coeff_monomial, hne]
  · simp

theorem Zq189 {A B : ℕ} (hA : A ≤ q) :
    Function.Injective (Zq31 (K := K) q (A := A) (B := B)) := by
  intro a b hab
  funext i
  simpa only [Zq221 hA] using
    congrArg (fun P : K[X] => P.coeff (Zq74 q i)) hab

theorem Zq132 {A B : ℕ} (hA : A ≤ q)
    (a : Fin A × Fin B → K) : Zq32 q A (Zq31 q a) := by
  classical
  intro n hn
  by_contra hnot
  apply hn
  rw [Zq31, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hne : Zq74 q i ≠ n := by
    intro h
    have : n % q = i.1 := h ▸ Zq211 hA i
    exact hnot (this ▸ i.1.isLt)
  simp [coeff_monomial, hne]

theorem Zq204 {A B : ℕ} (hA : A ≤ q)
    {a : Fin A × Fin B → K} (ha : a ≠ 0) : Zq31 q a ≠ 0 := by
  intro h
  apply ha
  apply Zq189 (K := K) hA
  simpa [Zq31] using h

theorem Zq171 {A B : ℕ} (a : Fin A × Fin B → K) :
    (Zq31 q a).natDegree ≤ A + q * B := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_monomial_le (a i)).trans
  dsimp [Zq74]
  have hmul := Nat.mul_le_mul_left q i.2.isLt.le
  have ha := i.1.isLt.le
  omega

theorem Zq169
    {E : Type*} [Field E] {I : Type*}
    (r : E) (u : Finset I) (F : I → E[X])
    (hu : u.Nonempty) (hF : ∀ z ∈ u, F z ≠ 0)
    (hinj : Set.InjOn (fun z => (F z).rootMultiplicity r) (u : Set I)) :
    ∑ z ∈ u, F z ≠ 0 := by
  classical
  obtain ⟨z, hz, hmin⟩ := u.exists_min_image
    (fun w => (F w).rootMultiplicity r) hu
  let n := (F z).rootMultiplicity r
  have hdiv : (X - C r) ^ (n + 1) ∣ ∑ w ∈ u.erase z, F w := by
    apply Finset.dvd_sum
    intro w hw
    have hwu : w ∈ u := Finset.mem_of_mem_erase hw
    have hle : n ≤ (F w).rootMultiplicity r := hmin w hwu
    have hne : (F w).rootMultiplicity r ≠ n := by
      intro heq
      have hwz : w = z := hinj hwu hz (by simpa only [n] using heq)
      exact (Finset.ne_of_mem_erase hw) hwz
    apply (le_rootMultiplicity_iff (hF w hwu)).mp
    omega
  intro hsum
  have hdecomp := Finset.sum_erase_add u F hz
  rw [hsum] at hdecomp
  have hzEq : F z = -(∑ w ∈ u.erase z, F w) :=
    eq_neg_of_add_eq_zero_right hdecomp
  have hdvz : (X - C r) ^ (n + 1) ∣ F z := by
    rw [hzEq]
    exact dvd_neg.mpr hdiv
  exact (pow_rootMultiplicity_not_dvd (hF z hz) r) (by
    simpa only [n] using hdvz)

theorem Zq228
    (hq : ∀ n k : ℕ, n % q < k % q → (n.choose k : K) = 0)
    {d t : ℕ} {P : Fin d → K[X]} (hP : ∀ l, Zq32 q A (P l))
    (hne : ∃ l, P l ≠ 0) {G : K[X]} {x : K} (hG : G ≠ 0)
    (hx : G.rootMultiplicity x = 1) (hAt : A ≤ t) (hdt : d * t ≤ q) :
    ∑ l : Fin d, G ^ ((l : ℕ) * t) * P l ≠ 0 := by
  classical
  obtain ⟨l0, hl0⟩ := hne
  let u : Finset (Fin d) := Finset.univ.filter (fun l => P l ≠ 0)
  have hu : u.Nonempty := ⟨l0, by simp [u, hl0]⟩
  have hsum : ∑ l : Fin d, G ^ ((l : ℕ) * t) * P l =
      ∑ l ∈ u, G ^ ((l : ℕ) * t) * P l := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro l _ hl
    have : P l = 0 := by simpa [u] using hl
    simp [this]
  rw [hsum]
  have hPl : ∀ l ∈ u, P l ≠ 0 := fun l hl => by simpa [u] using hl
  have hmod : ∀ l ∈ u, (G ^ ((l : ℕ) * t) * P l).rootMultiplicity x % q =
      (l : ℕ) * t + (P l).rootMultiplicity x % q ∧
      (P l).rootMultiplicity x % q < t ∧ (l : ℕ) * t + (P l).rootMultiplicity x % q < q := by
    intro l hl
    have hr := Zq32.Zq188 hq (hP l) (hPl l hl) x
    have hl1 : ((l : ℕ) + 1) * t ≤ d * t := Nat.mul_le_mul_right t l.isLt
    have hl2 : ((l : ℕ) + 1) * t = (l : ℕ) * t + t := by ring
    have hm : (G ^ ((l : ℕ) * t) * P l).rootMultiplicity x =
        (l : ℕ) * t + (P l).rootMultiplicity x := by
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hG) (hPl l hl)),
        Zq177 hG, hx, mul_one]
    have hlt : (l : ℕ) * t + (P l).rootMultiplicity x % q < q := by omega
    refine ⟨?_, by omega, hlt⟩
    rw [hm]
    have hdec : (l : ℕ) * t + (P l).rootMultiplicity x =
        ((l : ℕ) * t + (P l).rootMultiplicity x % q) + q * ((P l).rootMultiplicity x / q) := by
      have := Nat.mod_add_div ((P l).rootMultiplicity x) q
      omega
    rw [hdec, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  apply Zq169 x u _ hu
  · intro l hl; exact mul_ne_zero (pow_ne_zero _ hG) (hPl l hl)
  · intro l hl l' hl' heq
    have h1 := hmod l hl
    have h2 := hmod l' hl'
    have heq' : (l : ℕ) * t + (P l).rootMultiplicity x % q =
        (l' : ℕ) * t + (P l').rootMultiplicity x % q := by
      rw [← h1.1, ← h2.1]; exact congrArg (· % q) heq
    by_contra hne
    have hne' : (l : ℕ) ≠ l' := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have : ((l : ℕ) + 1) * t ≤ (l' : ℕ) * t := Nat.mul_le_mul_right t hlt
      have h3 : ((l : ℕ) + 1) * t = (l : ℕ) * t + t := by ring
      omega
    · have : ((l' : ℕ) + 1) * t ≤ (l : ℕ) * t := Nat.mul_le_mul_right t hlt
      have h3 : ((l' : ℕ) + 1) * t = (l' : ℕ) * t + t := by ring
      omega

end Box

section Red

variable {K : Type*} [Field K]

theorem Zq298 (G : K[X]) (t : ℕ) : ∀ i : ℕ, ∃ e : K[X],
    G ^ i * hasseDeriv i (G ^ t) = G ^ t * e := by
  induction t with
  | zero =>
    intro i
    exact ⟨G ^ i * hasseDeriv i (G ^ 0), by simp⟩
  | succ t ih =>
    choose e he using ih
    intro i
    let w : ℕ → K[X] := fun a => if a = 0 then 1 else G ^ (a - 1) * hasseDeriv a G
    have hw : ∀ a, G ^ a * hasseDeriv a G = G * w a := by
      intro a
      rcases a with _ | a
      · simp [w]
      · simp only [w, if_neg (Nat.succ_ne_zero a), Nat.add_sub_cancel]
        ring
    refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, w x.1 * e x.2, ?_⟩
    rw [pow_succ', hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hxs : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hGi : G ^ i = G ^ x.1 * G ^ x.2 := by rw [← pow_add, hxs]
    have h1 := hw x.1
    have h2 := he x.2
    rw [hGi]
    linear_combination (G ^ x.2 * hasseDeriv x.2 (G ^ t)) * h1 + (G * w x.1) * h2

def redCoef (G : K[X]) (t i : ℕ) : K[X] := (Zq298 G t i).choose

theorem Zq261 (G : K[X]) (t i : ℕ) :
    G ^ i * hasseDeriv i (G ^ t) = G ^ t * redCoef G t i :=
  (Zq298 G t i).choose_spec

theorem Zq217 {G : K[X]} (hG : G ≠ 0) (t i : ℕ) :
    (redCoef G t i).natDegree ≤ i * G.natDegree := by
  by_cases he : redCoef G t i = 0
  · simp [he]
  have h := congrArg Polynomial.natDegree (Zq261 G t i)
  rw [Polynomial.natDegree_mul (pow_ne_zero _ hG) he, Polynomial.natDegree_pow] at h
  have h1 := Polynomial.natDegree_mul_le (p := G ^ i) (q := hasseDeriv i (G ^ t))
  have h2 := natDegree_hasseDeriv_le (G ^ t) i
  rw [Polynomial.natDegree_pow] at h1 h2
  have h3 : i * G.natDegree + (t * G.natDegree - i) ≤ i * G.natDegree + t * G.natDegree :=
    Nat.add_le_add_left (Nat.sub_le _ _) _
  have h4 := Nat.add_le_add_left h2 (G ^ i).natDegree
  rw [Polynomial.natDegree_pow] at h4
  omega

def redD (G : K[X]) (t k : ℕ) (r : K[X]) : K[X] :=
  ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal k, G ^ uv.2 * redCoef G t uv.1 * hasseDeriv uv.2 r

theorem red_spec (G : K[X]) (t k : ℕ) (r : K[X]) :
    G ^ k * hasseDeriv k (G ^ t * r) = G ^ t * redD G t k r := by
  rw [hasseDeriv_mul, redD, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have hxs : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hGi : G ^ k = G ^ x.1 * G ^ x.2 := by rw [← pow_add, hxs]
  have h2 := Zq261 G t x.1
  rw [hGi]
  linear_combination (G ^ x.2 * hasseDeriv x.2 r) * h2

theorem Zq247 {G : K[X]} (hG : G ≠ 0) (t k : ℕ) (r : K[X]) :
    (redD G t k r).natDegree ≤ k * G.natDegree + r.natDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x hx
  have hxs : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have h1 := Polynomial.natDegree_mul_le (p := G ^ x.2 * redCoef G t x.1)
    (q := hasseDeriv x.2 r)
  have h2 := Polynomial.natDegree_mul_le (p := G ^ x.2) (q := redCoef G t x.1)
  rw [Polynomial.natDegree_pow] at h2
  have h3 := Zq217 hG t x.1
  have h4 := natDegree_hasseDeriv_le r x.2
  have h5 : k * G.natDegree = x.1 * G.natDegree + x.2 * G.natDegree := by
    rw [← hxs]; ring
  omega

end Red

section Expand

theorem Zq134
    {R : Type*} [CommSemiring R] {F G : R[X]} {r : Nat}
    (hG : ∀ j, 0 < j → j ≤ r → G.coeff j = 0) :
    (F * G).coeff r = F.coeff r * G.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (r, 0)]
  · intro ij hij hne
    have hijsum : ij.1 + ij.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hjle : ij.2 ≤ r := by omega
    have hjpos : 0 < ij.2 := by
      by_contra hj
      have hjzero : ij.2 = 0 := Nat.eq_zero_of_not_pos hj
      have hizero : ij.1 = r := by omega
      exact hne (Prod.ext hizero hjzero)
    rw [hG ij.2 hjpos hjle, mul_zero]
  · simp

theorem Zq184
    {E : Type*} [CommRing E] {p n : Nat} [Fact p.Prime]
    [CharP E p] (x : E) (g : E[X]) :
  taylor x (expand E (p ^ n) g) =
      expand E (p ^ n) (taylor (x ^ (p ^ n)) g) := by
  simp only [taylor_apply, expand_eq_comp_X_pow, comp_assoc, X_pow_comp,
    add_comp, X_comp, C_comp]
  rw [add_pow_char_pow]
  rw [← map_pow]

theorem Zq125
    {E : Type*} [CommRing E] {p n r : Nat} [Fact p.Prime]
    [CharP E p] (hp : 0 < p) (x : E) (g : E[X])
    (hrpos : 0 < r) (hr : r < p ^ n) :
    (taylor x (expand E (p ^ n) g)).coeff r = 0 := by
  rw [Zq184 x g, coeff_expand (Nat.pow_pos hp),
    if_neg (Nat.not_dvd_of_pos_of_lt hrpos hr)]

theorem Zq157
    {E : Type*} [CommRing E] {p n : Nat} [Fact p.Prime]
    [CharP E p] (hp : 0 < p) (x : E) (g : E[X]) :
    (taylor x (expand E (p ^ n) g)).coeff 0 =
      g.eval (x ^ (p ^ n)) := by
  rw [Zq184 x g, coeff_expand (Nat.pow_pos hp),
    if_pos (dvd_zero (p ^ n))]
  simp

theorem Zq138
    {E : Type*} [CommRing E] {p n r : Nat} [Fact p.Prime]
    [CharP E p] (hp : 0 < p) (x : E) (e g : E[X])
    (hr : r < p ^ n) :
    (hasseDeriv r (e * expand E (p ^ n) g)).eval x =
      (hasseDeriv r e).eval x * g.eval (x ^ (p ^ n)) := by
  rw [← taylor_coeff, taylor_mul]
  calc
    (taylor x e * taylor x (expand E (p ^ n) g)).coeff r =
        (taylor x e).coeff r *
          (taylor x (expand E (p ^ n) g)).coeff 0 := by
      apply Zq134
      intro j hjpos hjr
      exact Zq125 hp x g hjpos
        (hjr.trans_lt hr)
    _ = (taylor x e).coeff r * g.eval (x ^ (p ^ n)) := by
      rw [Zq157 hp x g]
    _ = (hasseDeriv r e).eval x * g.eval (x ^ (p ^ n)) := by
      rw [taylor_coeff]

end Expand

section Main

variable {K : Type*} [Field K]

theorem Zq65
    {F : K[X]} {x : K} {r : Nat}
    (hF : F ≠ 0)
    (hvanish : (k : Nat) -> k < r -> (hasseDeriv k F).eval x = 0) :
    r <= F.rootMultiplicity x := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  apply Polynomial.le_natTrailingDegree
  · exact (Polynomial.taylor_eq_zero x F).not.mpr hF
  · intro k hk
    change (Polynomial.taylor x F).coeff k = 0
    rw [Polynomial.taylor_coeff]
    exact hvanish k hk

theorem Zq63
    {F : K[X]} {points : Finset K}
    {r : Nat} (hF : F ≠ 0)
    (hvanish : (x : K) -> x ∈ points -> (k : Nat) -> k < r ->
      (hasseDeriv k F).eval x = 0) :
    r * points.card <= F.natDegree := by
  classical
  by_cases hr : r = 0
  · simp [hr]
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  have hmult : (x : K) -> x ∈ points -> r <= F.rootMultiplicity x := by
    intro x hx
    exact Zq65 hF
      (hvanish x hx)
  have hsubset : points <= F.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    rw [Polynomial.count_roots]
    exact hrpos.trans_le (hmult x hx)
  calc
    r * points.card = ∑ x ∈ points, r := by
      simp [Nat.mul_comm]
    _ <= ∑ x ∈ points, F.rootMultiplicity x :=
      Finset.sum_le_sum hmult
    _ = ∑ x ∈ points, F.roots.count x := by
      simp only [Polynomial.count_roots]
    _ <= ∑ x ∈ F.roots.toFinset, F.roots.count x :=
      Finset.sum_le_sum_of_subset hsubset
    _ = F.roots.card := Multiset.toFinset_sum_count_eq F.roots
    _ <= F.natDegree := Polynomial.card_roots' F

def condTerm (G : K[X]) (ζ : K) (t A B : ℕ) {d : ℕ} (k : ℕ)
    (x : Fin d × (Fin A × Fin B)) : K[X] :=
  C (ζ ^ (x.1 : ℕ)) * (redD G ((x.1 : ℕ) * t) k (X ^ (x.2.1 : ℕ)) * X ^ (x.2.2 : ℕ))

def condPoly (G : K[X]) (ζ : K) (t A B : ℕ) {d : ℕ} (k : ℕ)
    (a : Fin d × (Fin A × Fin B) → K) : K[X] :=
  ∑ x, C (a x) * condTerm G ζ t A B k x

theorem Zq206 {G : K[X]} (hG : G ≠ 0) (ζ : K) (t A B : ℕ) {d : ℕ} (k : ℕ)
    (a : Fin d × (Fin A × Fin B) → K) :
    (condPoly G ζ t A B k a).natDegree ≤ A + B + k * G.natDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  unfold condTerm
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have h1 := Polynomial.natDegree_mul_le (p := redD G ((x.1 : ℕ) * t) k (X ^ (x.2.1 : ℕ)))
    (q := X ^ (x.2.2 : ℕ))
  have h2 := Zq247 hG ((x.1 : ℕ) * t) k (X ^ (x.2.1 : ℕ) : K[X])
  simp only [natDegree_X_pow] at h1 h2
  have ha := x.2.1.isLt
  have hb := x.2.2.isLt
  omega

def Zq326 (G : K[X]) (ζ : K) (t A B d D H : ℕ) :
    (Fin d × (Fin A × Fin B) → K) →ₗ[K] (Fin D → Fin H → K) where
  toFun a k j := (condPoly G ζ t A B (k : ℕ) a).coeff j
  map_add' a b := by
    funext k j
    have : condPoly G ζ t A B (k : ℕ) (a + b) =
        condPoly G ζ t A B (k : ℕ) a + condPoly G ζ t A B (k : ℕ) b := by
      simp [condPoly, add_mul, Finset.sum_add_distrib]
    simp [this]
  map_smul' c a := by
    funext k j
    have : condPoly G ζ t A B (k : ℕ) (c • a) = C c * condPoly G ζ t A B (k : ℕ) a := by
      simp [condPoly, Finset.mul_sum, mul_assoc]
    simp [this, coeff_C_mul]

theorem Zq180 {G : K[X]} (hG : G ≠ 0) (ζ : K) (t A B d D : ℕ)
    (hdim : D * (A + B + D * G.natDegree + 1) < d * (A * B)) :
    ∃ a : Fin d × (Fin A × Fin B) → K, a ≠ 0 ∧
      ∀ k : ℕ, k < D → condPoly G ζ t A B k a = 0 := by
  classical
  let H := A + B + D * G.natDegree + 1
  let T := Zq326 G ζ t A B d D H
  have hker : LinearMap.ker T ≠ ⊥ := by
    intro hbot
    have hle := T.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    have hsource : Module.finrank K (Fin d × (Fin A × Fin B) → K) = d * (A * B) := by
      simp
    have htarget : Module.finrank K (Fin D → Fin H → K) = D * H := by
      simp [Module.finrank_pi_fintype]
    rw [hsource, htarget] at hle
    exact (not_le_of_gt hdim) hle
  obtain ⟨a, ha, hane⟩ := (LinearMap.ker T).ne_bot_iff.mp hker
  refine ⟨a, hane, ?_⟩
  intro k hk
  have hdegree : (condPoly G ζ t A B k a).natDegree < H := by
    have hdeg := Zq206 hG ζ t A B k a
    have hmul := Nat.mul_le_mul_right G.natDegree hk.le
    omega
  ext n
  rw [coeff_zero]
  by_cases hn : n < H
  · exact congrFun (congrFun ha ⟨k, hk⟩) ⟨n, hn⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.trans_le (Nat.le_of_not_gt hn))

def auxPoly (q : ℕ) (G : K[X]) (t A B d : ℕ) (a : Fin d × (Fin A × Fin B) → K) : K[X] :=
  ∑ x, C (a x) * (G ^ ((x.1 : ℕ) * t) * (X ^ (x.2.1 : ℕ) * expand K q (X ^ (x.2.2 : ℕ))))

theorem Zq294 (q : ℕ) (G : K[X]) (t A B d : ℕ) (a : Fin d × (Fin A × Fin B) → K) :
    auxPoly q G t A B d a =
      ∑ l : Fin d, G ^ ((l : ℕ) * t) * Zq31 q (fun i : Fin A × Fin B => a (l, i)) := by
  classical
  unfold auxPoly Zq31
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, Zq74, map_pow, expand_X, ← pow_mul, pow_add]
  ring

theorem eval_aux {p ν : ℕ} [Fact p.Prime] [CharP K p] (G : K[X]) (ζ : K) (t A B d k : ℕ)
    (hk : k < p ^ ν) (a : Fin d × (Fin A × Fin B) → K) (x : K) (hx : x ^ (p ^ ν) = x)
    (hGx : G.eval x ^ t = ζ) :
    G.eval x ^ k * (hasseDeriv k (auxPoly (p ^ ν) G t A B d a)).eval x =
      (condPoly G ζ t A B k a).eval x := by
  classical
  unfold auxPoly condPoly
  rw [map_sum, eval_finsetSum, Finset.mul_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro y _
  have hC : ∀ (c : K) (f : K[X]), hasseDeriv k (C c * f) = C c * hasseDeriv k f := by
    intro c f
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  have e1 : G ^ ((y.1 : ℕ) * t) * (X ^ (y.2.1 : ℕ) * expand K (p ^ ν) (X ^ (y.2.2 : ℕ))) =
      (G ^ ((y.1 : ℕ) * t) * X ^ (y.2.1 : ℕ)) * expand K (p ^ ν) (X ^ (y.2.2 : ℕ)) := by ring
  rw [hC, e1]
  unfold condTerm
  simp only [eval_mul, eval_C]
  rw [Zq138 (Fact.out : p.Prime).pos x _ _ hk]
  have h1 := congrArg (fun P : K[X] => P.eval x) (red_spec G ((y.1 : ℕ) * t) k (X ^ (y.2.1 : ℕ)))
  simp only [eval_mul, eval_pow] at h1
  have h2 : G.eval x ^ ((y.1 : ℕ) * t) = ζ ^ (y.1 : ℕ) := by rw [mul_comm, pow_mul, hGx]
  rw [h2] at h1
  simp only [eval_mul, eval_pow, eval_X, hx, eval_C]
  linear_combination (a y * x ^ (y.2.2 : ℕ)) * h1

theorem Zq256 {p ν : ℕ} [Fact p.Prime] [CharP K p] (G : K[X]) {x₀ : K}
    (hG : G ≠ 0) (hroot : G.rootMultiplicity x₀ = 1) {d t A B D : ℕ}
    (hAt : A ≤ t) (hdt : d * t ≤ p ^ ν) (hDq : D ≤ p ^ ν)
    (hdim : D * (A + B + D * G.natDegree + 1) < d * (A * B)) (ζ : K) (S : Finset K)
    (hS : ∀ x ∈ S, x ^ (p ^ ν) = x ∧ G.eval x ≠ 0 ∧ G.eval x ^ t = ζ) :
    D * S.card ≤ A + p ^ ν * B + (d - 1) * t * G.natDegree := by
  classical
  obtain ⟨a, ha, hcond⟩ := Zq180 hG ζ t A B d D hdim
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hdim
    · exact h
  have hAq : A ≤ p ^ ν := hAt.trans ((Nat.le_mul_of_pos_left t hd).trans hdt)
  have hq : ∀ n k : ℕ, n % p ^ ν < k % p ^ ν → (n.choose k : K) = 0 :=
    fun n k h => Zq191 h
  have hF : auxPoly (p ^ ν) G t A B d a ≠ 0 := by
    rw [Zq294]
    apply Zq228 hq (P := fun l => Zq31 (p ^ ν) (fun i => a (l, i)))
      (fun l => Zq132 hAq _) _ hG hroot hAt hdt
    obtain ⟨y, hy⟩ := Function.ne_iff.mp ha
    refine ⟨y.1, Zq204 hAq ?_⟩
    intro h0
    apply hy
    exact congrFun h0 y.2
  have hdeg : (auxPoly (p ^ ν) G t A B d a).natDegree ≤ A + p ^ ν * B + (d - 1) * t * G.natDegree := by
    rw [Zq294]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l _
    have h1 := Polynomial.natDegree_mul_le (p := G ^ ((l : ℕ) * t))
      (q := Zq31 (p ^ ν) (fun i : Fin A × Fin B => a (l, i)))
    rw [Polynomial.natDegree_pow] at h1
    have h2 := Zq171 (K := K) (q := p ^ ν) (fun i : Fin A × Fin B => a (l, i))
    have h3 : (l : ℕ) ≤ d - 1 := by have := l.isLt; omega
    have h4 : (l : ℕ) * t * G.natDegree ≤ (d - 1) * t * G.natDegree :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
    omega
  refine (Zq63 hF ?_).trans hdeg
  intro x hx k hk
  obtain ⟨hxq, hGx, hGt⟩ := hS x hx
  have heval := eval_aux (p := p) (ν := ν) G ζ t A B d k (hk.trans_le hDq) a x hxq hGt
  rw [hcond k hk, eval_zero] at heval
  exact (mul_eq_zero.mp heval).resolve_left (pow_ne_zero _ hGx)

theorem real_aux (s Q d B n t c : ℝ) (hd : 2 ≤ d) (hB : 1 ≤ B) (hn : 0 ≤ n) (ht : 0 ≤ t)
    (hq : d * t + 1 = Q) (hQB : Q ≤ c * (B * B))
    (hc : (d * B - 1) * s ≤ t + Q * B + (d - 1) * t * n) (hs : 0 ≤ s) :
    s ≤ Q / d + 2 * (2 + (d - 1) * n) / d ^ 2 * Real.sqrt c * Real.sqrt Q := by
  have hQpos : 0 < Q := by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) ht]
  have hd0 : (0 : ℝ) < d := by linarith
  have hc1 : 0 ≤ 2 + (d - 1) * n := by nlinarith
  have key : (d * B - 1) * (d * s - Q) ≤ Q * (2 + (d - 1) * n) := by
    have h1 := mul_le_mul_of_nonneg_left hc hd0.le
    have h2 : (d - 1) * n * (d * t) ≤ (d - 1) * n * Q := by
      apply mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hn)
    nlinarith
  have hs1 : (d * s - Q) * (d * B) ≤ 2 * (Q * (2 + (d - 1) * n)) := by
    by_cases hneg : d * s - Q ≤ 0
    · have : 0 ≤ Q * (2 + (d - 1) * n) := mul_nonneg hQpos.le hc1
      nlinarith [mul_nonneg hd0.le (by linarith : (0:ℝ) ≤ B)]
    · push Not at hneg
      have hdB : 2 ≤ d * B := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ d * B - 2) hneg.le]
  have hc0 : 0 ≤ c := by
    by_contra h
    push Not at h
    nlinarith [mul_self_nonneg B]
  have hsq : Real.sqrt Q ≤ Real.sqrt c * B := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hc0]
    nlinarith
  have hQB' : Q / B ≤ Real.sqrt c * Real.sqrt Q := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : Q = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt hQpos.le).symm
    have h2 := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg Q)
    nlinarith
  have hfin : s ≤ Q / d + 2 * (2 + (d - 1) * n) / d ^ 2 * (Q / B) := by
    have h1 : d * s - Q ≤ 2 * (Q * (2 + (d - 1) * n)) / (d * B) := by
      rw [le_div_iff₀ (by positivity)]; exact hs1
    have h2 : s - Q / d ≤ 2 * (2 + (d - 1) * n) / d ^ 2 * (Q / B) := by
      have : s - Q / d = (d * s - Q) / d := by field_simp
      rw [this, div_le_iff₀ hd0]
      calc d * s - Q ≤ 2 * (Q * (2 + (d - 1) * n)) / (d * B) := h1
        _ = 2 * (2 + (d - 1) * n) / d ^ 2 * (Q / B) * d := by field_simp
    linarith
  have hC : 0 ≤ 2 * (2 + (d - 1) * n) / d ^ 2 := by positivity
  calc s ≤ Q / d + 2 * (2 + (d - 1) * n) / d ^ 2 * (Q / B) := hfin
    _ ≤ Q / d + 2 * (2 + (d - 1) * n) / d ^ 2 * (Real.sqrt c * Real.sqrt Q) := by gcongr
    _ = _ := by ring

theorem Zq289 {p ν : ℕ} [Fact p.Prime] [CharP K p] (G : K[X]) {x₀ : K}
    (hG : G ≠ 0) (hroot : G.rootMultiplicity x₀ = 1) {d t : ℕ} (hd : 2 ≤ d)
    (hq : d * t + 1 = p ^ ν) (hM : 2 * d * (d * G.natDegree + 2) ≤ t) (ζ : K) (S : Finset K)
    (hS : ∀ x ∈ S, x ^ (p ^ ν) = x ∧ G.eval x ≠ 0 ∧ G.eval x ^ t = ζ) :
    (S.card : ℝ) ≤ ((p ^ ν : ℕ) : ℝ) / d +
      (2 * (2 + ((d : ℝ) - 1) * G.natDegree) / (d : ℝ) ^ 2 *
        Real.sqrt (8 * d * (2 * d * (d * G.natDegree + 2)))) * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
  set n := G.natDegree with hn
  set q := p ^ ν with hqdef
  set M := 2 * d * (d * n + 2) with hMdef
  have hMpos : 0 < M := by positivity
  have htpos : 0 < t := lt_of_lt_of_le hMpos hM
  set B := Nat.sqrt (t / M) with hBdef
  have hB1 : 1 ≤ B := Nat.sqrt_pos.mpr (Nat.div_pos hM hMpos)
  have hBM : B * B * M ≤ t := (Nat.le_div_iff_mul_le hMpos).mp (Nat.sqrt_le (t / M))
  have hBlow : t < (B + 1) * (B + 1) * M :=
    (Nat.div_lt_iff_lt_mul hMpos).mp (Nat.lt_succ_sqrt (t / M))
  have hdB : 2 ≤ d * B := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D + 1 = d * B := ⟨d * B - 1, by omega⟩
  have hdim : D * (t + B + D * n + 1) < d * (t * B) := by
    have h1 : d * (t * B) = (D + 1) * t := by rw [hD]; ring
    have h2 : D ≤ d * B := by omega
    have h3 : D * (B + D * n + 1) < t := by
      have h4 : D * (B + D * n + 1) ≤ (d * B) * (B * (d * n + 2)) := by
        apply Nat.mul_le_mul h2
        have : D * n ≤ d * B * n := Nat.mul_le_mul_right n h2
        nlinarith
      have h5 : (d * B) * (B * (d * n + 2)) * 2 = B * B * M := by rw [hMdef]; ring
      omega
    rw [h1]
    nlinarith
  have hDq : D ≤ q := by
    have : B ≤ t := by nlinarith
    have : d * B ≤ d * t := Nat.mul_le_mul_left d this
    omega
  have hcount := Zq256 G hG hroot (p := p) (ν := ν) (A := t) (B := B) (D := D) (d := d)
    (t := t) le_rfl (by omega) hDq (by simpa [hn] using hdim) ζ S hS
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hc : (D : ℝ) * S.card ≤ t + q * B + ((d : ℝ) - 1) * t * n := by
    rw [← hd1]; exact_mod_cast hcount
  have hDr : (D : ℝ) = d * B - 1 := by
    have : ((D + 1 : ℕ) : ℝ) = ((d * B : ℕ) : ℝ) := by rw [hD]
    push_cast at this; linarith
  have hqr : (d : ℝ) * t + 1 = q := by exact_mod_cast hq
  have hqB : q ≤ 8 * d * M * (B * B) := by
    have h1 : (B + 1) * (B + 1) ≤ 4 * (B * B) := by nlinarith
    have h2 : t < 4 * (B * B) * M := lt_of_lt_of_le hBlow (by nlinarith)
    have h3 : d * t < d * (4 * (B * B) * M) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
    have h4 : 0 < d * M * (B * B) := by positivity
    nlinarith
  have hqBr : (q : ℝ) ≤ (8 * d * M : ℕ) * ((B : ℝ) * B) := by exact_mod_cast hqB
  rw [hDr] at hc
  have := real_aux (S.card : ℝ) (q : ℝ) (d : ℝ) (B : ℝ) (n : ℝ) (t : ℝ) ((8 * d * M : ℕ) : ℝ)
    (by exact_mod_cast hd) (by exact_mod_cast hB1) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hqr hqBr hc (Nat.cast_nonneg _)
  push_cast [hMdef] at this ⊢
  exact this

end Main

theorem Zq346 (d : ℕ) (hd : 2 ≤ d) (ω : ℂ) (hω : ω ^ d = 1) (hω1 : ω ≠ 1) (N : ℕ → ℝ)
    (Q n E : ℝ) (hn : 0 ≤ n) (hE : 0 ≤ E) (hup : ∀ j < d, N j ≤ Q / d + E)
    (hsum : Q - n ≤ ∑ j ∈ Finset.range d, N j) :
    ‖∑ j ∈ Finset.range d, ω ^ j * (N j : ℂ)‖ ≤ d * (n + (d - 1) * E) := by
  have hnorm : ‖ω‖ = 1 := by
    have : ‖ω‖ ^ d = 1 := by rw [← norm_pow, hω, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  have hgeom : ∑ j ∈ Finset.range d, ω ^ j = 0 := by
    rw [geom_sum_eq hω1, hω]; simp
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hdev : ∀ j < d, |N j - Q / d| ≤ n + (d - 1) * E := by
    intro j hj
    rw [abs_le]
    constructor
    · have h1 : ∑ i ∈ (Finset.range d).erase j, N i ≤ ((d : ℝ) - 1) * (Q / d + E) := by
        have := Finset.sum_le_card_nsmul ((Finset.range d).erase j) N (Q / d + E)
          (fun i hi => hup i (Finset.mem_range.mp (Finset.mem_of_mem_erase hi)))
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range,
          nsmul_eq_mul] at this
        have hc : ((d - 1 : ℕ) : ℝ) = d - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rwa [hc] at this
      have h2 := Finset.add_sum_erase (Finset.range d) N (Finset.mem_range.mpr hj)
      have h3 : ((d : ℝ) - 1) * (Q / d) = Q - Q / d := by field_simp
      nlinarith
    · have := hup j hj
      nlinarith
  have hdecomp : ∑ j ∈ Finset.range d, ω ^ j * (N j : ℂ) =
      ∑ j ∈ Finset.range d, ω ^ j * ((N j - Q / d : ℝ) : ℂ) := by
    have : ∑ j ∈ Finset.range d, ω ^ j * ((N j - Q / d : ℝ) : ℂ) =
        ∑ j ∈ Finset.range d, ω ^ j * (N j : ℂ) - ((Q / d : ℝ) : ℂ) * ∑ j ∈ Finset.range d, ω ^ j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      push_cast
      ring
    rw [this, hgeom]; simp
  rw [hdecomp]
  calc ‖∑ j ∈ Finset.range d, ω ^ j * ((N j - Q / d : ℝ) : ℂ)‖
      ≤ ∑ j ∈ Finset.range d, ‖ω ^ j * ((N j - Q / d : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range d, (n + ((d : ℝ) - 1) * E) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_mul, norm_pow, hnorm, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hdev j (Finset.mem_range.mp hj)
    _ = d * (n + (d - 1) * E) := by simp; ring

def Cfib (d n : ℕ) : ℝ :=
  2 * (2 + ((d : ℝ) - 1) * n) / (d : ℝ) ^ 2 * Real.sqrt (8 * d * (2 * d * (d * n + 2)))

def Cmain (d n : ℕ) : ℝ :=
  max (Real.sqrt (d * (2 * d * (d * n + 2)))) (d * n + d * (d - 1) * Cfib d n)

theorem Zq273 (d n : ℕ) (hd : 2 ≤ d) : 0 ≤ Cfib d n := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold Cfib
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  apply div_nonneg _ (by positivity)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

theorem Zq282 {K : Type*} [Field K] [Fintype K] {p ν : ℕ} [Fact p.Prime] [CharP K p]
    (hcard : Fintype.card K = p ^ ν) {d n : ℕ} (hd : 2 ≤ d) (hdq : d ∣ p ^ ν - 1)
    (ψ : K → ℂ) (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b) (hzero : ψ 0 = 0)
    (hpow : ∀ a, a ≠ 0 → ψ a ^ d = 1) (hnt : ∃ a, a ≠ 0 ∧ ψ a ≠ 1)
    (G : K[X]) (hG : G ≠ 0) (hn : G.natDegree = n) {x₀ : K}
    (hroot : G.rootMultiplicity x₀ = 1) :
    ‖∑ x, ψ (G.eval x)‖ ≤ Cmain d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
  classical
  have hq1 : 1 ≤ p ^ ν := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  obtain ⟨t, ht⟩ := hdq
  have hqt : d * t + 1 = p ^ ν := by omega
  have hψnorm : ∀ a, ‖ψ a‖ ≤ 1 := by
    intro a
    by_cases ha : a = 0
    · simp [ha, hzero]
    · have : ‖ψ a‖ ^ d = 1 := by rw [← norm_pow, hpow a ha, norm_one]
      exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this).le
  have hdr : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hqr : (1 : ℝ) ≤ ((p ^ ν : ℕ) : ℝ) := by exact_mod_cast hq1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hqr
  by_cases hsmall : t < 2 * d * (d * n + 2)
  ·
    have h1 : ‖∑ x, ψ (G.eval x)‖ ≤ (p ^ ν : ℕ) := by
      calc ‖∑ x, ψ (G.eval x)‖ ≤ ∑ x, ‖ψ (G.eval x)‖ := norm_sum_le _ _
        _ ≤ ∑ _x : K, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hψnorm _)
        _ = (p ^ ν : ℕ) := by simp [hcard]
    have h2 : (p ^ ν : ℕ) ≤ d * (2 * d * (d * n + 2)) := by nlinarith
    have h2r : (((p ^ ν : ℕ) : ℝ)) ≤ d * (2 * d * (d * n + 2)) := by exact_mod_cast h2
    have h3 : Real.sqrt ((p ^ ν : ℕ) : ℝ) ≤ Real.sqrt (d * (2 * d * (d * n + 2))) :=
      Real.sqrt_le_sqrt h2r
    have h4 : (((p ^ ν : ℕ) : ℝ)) = Real.sqrt ((p ^ ν : ℕ) : ℝ) * Real.sqrt ((p ^ ν : ℕ) : ℝ) :=
      (Real.mul_self_sqrt (by positivity)).symm
    calc ‖∑ x, ψ (G.eval x)‖ ≤ (p ^ ν : ℕ) := h1
      _ ≤ Real.sqrt (d * (2 * d * (d * n + 2))) * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
        calc (((p ^ ν : ℕ) : ℝ)) = Real.sqrt ((p ^ ν : ℕ) : ℝ) * Real.sqrt ((p ^ ν : ℕ) : ℝ) := h4
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg ((p ^ ν : ℕ) : ℝ))
            exact this
      _ ≤ Cmain d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · push Not at hsmall
    have htpos : 0 < t := by
      have : 0 < 2 * d * (d * n + 2) := by positivity
      omega

    obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hcardU : Fintype.card Kˣ = p ^ ν - 1 := by rw [Fintype.card_units, hcard]
    have hordγ : orderOf (γ : K) = d * t := by
      rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card,
        hcardU, ht]
    set g : K := (γ : K) with hgdef
    set ζ₀ : K := g ^ t with hζdef
    have hordζ : orderOf ζ₀ = d := by
      rw [hζdef, orderOf_pow_of_dvd htpos.ne' (by rw [hordγ]; exact dvd_mul_left _ _), hordγ]
      exact Nat.mul_div_cancel _ htpos
    have hψ1 : ψ 1 = 1 := by
      have h1 : ψ 1 = ψ 1 * ψ 1 := by simpa using hmul 1 1
      have h2 : ψ 1 ≠ 0 := by
        intro h0
        have := hpow 1 one_ne_zero
        rw [h0, zero_pow (by omega)] at this
        exact zero_ne_one this
      exact (mul_left_cancel₀ h2 (by rw [← h1, mul_one])).symm
    have hψpow : ∀ (a : K) (k : ℕ), ψ (a ^ k) = ψ a ^ k := by
      intro a k
      induction k with
      | zero => simpa using hψ1
      | succ k ih => rw [pow_succ, hmul, ih, pow_succ]
    set ω : ℂ := ψ g with hωdef
    have hω : ω ^ d = 1 := hpow g (Units.ne_zero γ)
    have hrep : ∀ a : K, a ≠ 0 → ∃ k : ℕ, g ^ k = a := by
      intro a ha0
      have hmem := hγ (Units.mk0 a ha0)
      rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hmem
      obtain ⟨k, hk⟩ := hmem
      exact ⟨k, by simpa using congrArg (fun u : Kˣ => (u : K)) hk⟩
    have hω1 : ω ≠ 1 := by
      obtain ⟨a, ha0, ha1⟩ := hnt
      obtain ⟨k, hk⟩ := hrep a ha0
      intro h
      apply ha1
      rw [← hk, hψpow, ← hωdef, h, one_pow]

    let cond : ℕ → K → Prop := fun j x => G.eval x ≠ 0 ∧ G.eval x ^ t = ζ₀ ^ j
    have hex : ∀ x, G.eval x ≠ 0 → ∃ j ∈ Finset.range d, cond j x ∧ ψ (G.eval x) = ω ^ j := by
      intro x hx
      obtain ⟨k, hk⟩ := hrep _ hx
      refine ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ⟨hx, ?_⟩, ?_⟩
      · rw [← hk, ← pow_mul, mul_comm, pow_mul, ← hζdef, ← hordζ, pow_mod_orderOf]
      · rw [← hk, hψpow, ← hωdef]
        conv_lhs => rw [← Nat.div_add_mod k d, pow_add, pow_mul, hω, one_pow, one_mul]
    have huniq : ∀ x j j', j ∈ Finset.range d → j' ∈ Finset.range d → cond j x → cond j' x →
        j = j' := by
      intro x j j' hj hj' h1 h2
      apply pow_injOn_Iio_orderOf (x := ζ₀)
      · simpa [hordζ] using hj
      · simpa [hordζ] using hj'
      · exact h1.2.symm.trans h2.2
    have hpt : ∀ x, ψ (G.eval x) =
        ∑ j ∈ Finset.range d, if cond j x then ω ^ j else 0 := by
      intro x
      by_cases hx : G.eval x = 0
      · rw [show ψ (G.eval x) = 0 by rw [hx, hzero]]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h; exact h.1 hx
      · obtain ⟨j0, hj0, hc0, hψ0⟩ := hex x hx
        rw [Finset.sum_eq_single j0, if_pos hc0, hψ0]
        · intro j hj hne
          rw [if_neg]
          intro h; exact hne (huniq x j j0 hj hj0 h hc0)
        · intro h; exact absurd hj0 h
    have hpt1 : ∀ x, (if G.eval x ≠ 0 then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range d, if cond j x then (1 : ℝ) else 0 := by
      intro x
      by_cases hx : G.eval x = 0
      · rw [if_neg (not_not.mpr hx)]
        symm
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h; exact h.1 hx
      · obtain ⟨j0, hj0, hc0, -⟩ := hex x hx
        rw [if_pos hx, Finset.sum_eq_single j0, if_pos hc0]
        · intro j hj hne
          rw [if_neg]
          intro h; exact hne (huniq x j j0 hj hj0 h hc0)
        · intro h; exact absurd hj0 h
    let F : ℕ → Finset K := fun j => Finset.univ.filter (fun x => cond j x)
    have hS1 : ∑ x, ψ (G.eval x) = ∑ j ∈ Finset.range d, ω ^ j * (((F j).card : ℝ) : ℂ) := by
      simp_rw [hpt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have : ∀ x : K, (if cond j x then ω ^ j else 0) = (if cond j x then (1 : ℂ) else 0) * ω ^ j := by
        intro x; split_ifs <;> simp
      simp_rw [this]
      rw [← Finset.sum_mul, Finset.sum_boole, mul_comm]
      simp [F]
    have hZ : (Finset.univ.filter (fun x : K => G.eval x = 0)).card ≤ n := by
      have hsub : Finset.univ.filter (fun x : K => G.eval x = 0) ⊆ G.roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hG]
        exact (Finset.mem_filter.mp hx).2
      exact ((Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)).trans
        ((Polynomial.card_roots' G).trans hn.le)
    have hsumF : ∑ j ∈ Finset.range d, ((F j).card : ℝ) =
        ((Finset.univ.filter (fun x : K => G.eval x ≠ 0)).card : ℝ) := by
      have h1 : ∀ j, ((F j).card : ℝ) = ∑ x : K, if cond j x then (1 : ℝ) else 0 := by
        intro j; rw [Finset.sum_boole]
      simp_rw [h1]
      rw [Finset.sum_comm]
      simp_rw [← hpt1]
      rw [Finset.sum_boole]
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K))
      (fun x : K => G.eval x = 0)
    have hS2 : (((p ^ ν : ℕ)) : ℝ) - n ≤ ∑ j ∈ Finset.range d, ((F j).card : ℝ) := by
      rw [hsumF]
      have : (Finset.univ.filter (fun x : K => G.eval x = 0)).card +
          (Finset.univ.filter (fun x : K => G.eval x ≠ 0)).card = p ^ ν := by
        rw [← hcard, ← Finset.card_univ]; exact hsplit
      have h2 : ((Finset.univ.filter (fun x : K => G.eval x = 0)).card : ℝ) ≤ n := by
        exact_mod_cast hZ
      have h3 : (((Finset.univ.filter (fun x : K => G.eval x = 0)).card +
          (Finset.univ.filter (fun x : K => G.eval x ≠ 0)).card : ℕ) : ℝ) = ((p ^ ν : ℕ) : ℝ) := by
        rw [this]
      push_cast at h3 ⊢
      linarith
    have hup : ∀ j < d, ((F j).card : ℝ) ≤ ((p ^ ν : ℕ) : ℝ) / d +
        Cfib d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
      intro j _
      have := Zq289 (p := p) (ν := ν) G hG hroot hd hqt (by rw [hn]; exact hsmall) (ζ₀ ^ j)
        (F j) (by
          intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          refine ⟨?_, hx'.1, hx'.2⟩
          have := FiniteField.pow_card x
          rwa [hcard] at this)
      rw [hn] at this
      exact this
    have hfinal := Zq346 d hd ω hω hω1 (fun j => ((F j).card : ℝ)) ((p ^ ν : ℕ) : ℝ) n
      (Cfib d n * Real.sqrt ((p ^ ν : ℕ) : ℝ)) (Nat.cast_nonneg _)
      (mul_nonneg (Zq273 d n hd) (Real.sqrt_nonneg _)) hup hS2
    rw [hS1]
    refine hfinal.trans ?_
    have hC : 0 ≤ Cfib d n := Zq273 d n hd
    have hmax : (d : ℝ) * n + d * (d - 1) * Cfib d n ≤ Cmain d n := le_max_right _ _
    have hnr : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ Real.sqrt ((p ^ ν : ℕ) : ℝ) := Real.sqrt_nonneg _
    have h1 : (d : ℝ) * (n + (d - 1) * (Cfib d n * Real.sqrt ((p ^ ν : ℕ) : ℝ))) =
        d * n + d * (d - 1) * Cfib d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by ring
    rw [h1]
    have h2 : (d : ℝ) * n ≤ d * n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ d * n := by positivity
      nlinarith
    have h3 : (d : ℝ) * n * Real.sqrt ((p ^ ν : ℕ) : ℝ) +
        d * (d - 1) * Cfib d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) ≤ Cmain d n * Real.sqrt ((p ^ ν : ℕ) : ℝ) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right hmax hs0
    linarith

theorem Zq253 {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → K) (e : ι → ℕ) {i0 : ι} (hi0 : i0 ∈ s) (he : e i0 = 1)
    (hc : ∀ i ∈ s, i ≠ i0 → c i ≠ c i0) :
    (∏ i ∈ s, (X + C (c i)) ^ (e i)).rootMultiplicity (-c i0) = 1 ∧
      (∏ i ∈ s, (X + C (c i)) ^ (e i)) ≠ 0 ∧
      (∏ i ∈ s, (X + C (c i)) ^ (e i)).natDegree = ∑ i ∈ s, e i := by
  have hne : ∀ i ∈ s, ((X + C (c i)) ^ (e i) : K[X]) ≠ 0 :=
    fun i _ => pow_ne_zero _ (X_add_C_ne_zero _)
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr hne, ?_⟩
  · rw [← Finset.mul_prod_erase s _ hi0]
    have hH : (∏ i ∈ s.erase i0, (X + C (c i)) ^ (e i) : K[X]) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i hi => hne i (Finset.mem_of_mem_erase hi))
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_add_C_ne_zero _)) hH),
      he, pow_one]
    have h1 : (X + C (c i0) : K[X]) = X - C (-c i0) := by simp
    rw [h1, Polynomial.rootMultiplicity_X_sub_C_self]
    have h2 : ¬ (∏ i ∈ s.erase i0, (X + C (c i)) ^ (e i) : K[X]).IsRoot (-c i0) := by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      have hii := Finset.ne_of_mem_erase hi
      have := hc i (Finset.mem_of_mem_erase hi) hii
      simp only [eval_pow, eval_add, eval_X, eval_C]
      apply pow_ne_zero
      intro h; apply this; linear_combination h
    rw [Polynomial.rootMultiplicity_eq_zero h2]
  · rw [Polynomial.natDegree_prod _ _ hne]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]

end W1A

theorem extBound (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) (m : ℕ)
    (a : Fin m → ZMod p) (ha : Function.Injective a) (ε : Fin m → Bool)
    (hε : ∃ i, ε i = true) : ExtBound p χ m a ε := by
  classical
  obtain ⟨i0, hi0⟩ := hε
  set d := orderOf χ with hddef
  have hdvd : d ∣ p - 1 := by
    have := MulChar.orderOf_dvd_card_sub_one (ZMod p) χ
    simpa [ZMod.card] using this
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hdvd
    have := (Fact.out : p.Prime).two_le
    omega
  have hd2 : 2 ≤ d := by
    have : d ≠ 1 := fun h => hχ (orderOf_eq_one_iff.mp h)
    omega
  have hχd : χ ^ d = 1 := pow_orderOf_eq_one χ
  have hχinv : χ⁻¹ = χ ^ (d - 1) := by
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hχd]
  set e : Fin m → ℕ := fun i => if ε i then 1 else d - 1 with hedef
  have hchar : ∀ (i : Fin m) (w : ZMod p), (if ε i then χ else χ⁻¹) w = (χ w) ^ (e i) := by
    intro i w
    by_cases h : ε i
    · simp [hedef, h]
    · have he' : e i = d - 1 := by simp [hedef, h]
      rw [if_neg h, he', hχinv, MulChar.pow_apply' χ (by omega)]
  have hχpow : ∀ w : ZMod p, w ≠ 0 → (χ w) ^ d = 1 := by
    intro w hw
    rw [← MulChar.pow_apply' χ hd0, hχd, MulChar.one_apply (IsUnit.mk0 w hw)]
  refine ⟨W1A.Cmain d (∑ i, e i), fun ν hν => ?_⟩
  letI := Fintype.ofFinite (GaloisField p ν)
  have hcard : Fintype.card (GaloisField p ν) = p ^ ν := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p ν (by omega)
  have hdq : d ∣ p ^ ν - 1 := by
    refine hdvd.trans ?_
    exact Nat.sub_one_dvd_pow_sub_one p ν
  set ψ : GaloisField p ν → ℂ := fun y => χ (Algebra.norm (ZMod p) y) with hψdef
  have hmul : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    intro x y; simp [hψdef]
  have hzero : ψ 0 = 0 := by simp [hψdef, MulChar.map_zero]
  have hpow : ∀ y, y ≠ 0 → ψ y ^ d = 1 := by
    intro y hy
    exact hχpow _ ((Algebra.norm_ne_zero_iff).mpr hy)
  have hnt : ∃ y, y ≠ 0 ∧ ψ y ≠ 1 := by
    by_contra hcon
    push Not at hcon
    apply hχ
    apply MulChar.ext'
    intro w
    by_cases hw : w = 0
    · subst hw; rw [MulChar.map_zero, MulChar.map_zero]
    · obtain ⟨y, hy⟩ := FiniteField.norm_surjective (ZMod p) (GaloisField p ν) w
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp at hy; exact hw hy.symm
      have := hcon y hy0
      simp only [hψdef, hy] at this
      rw [this, MulChar.one_apply (IsUnit.mk0 w hw)]
  let G : (GaloisField p ν)[X] :=
    ∏ i, (X + C (algebraMap (ZMod p) (GaloisField p ν) (a i))) ^ (e i)
  obtain ⟨hroot, hG, hn⟩ := W1A.Zq253 (Finset.univ : Finset (Fin m))
    (fun i => algebraMap (ZMod p) (GaloisField p ν) (a i)) e (Finset.mem_univ i0)
    (by simp [hedef, hi0])
    (fun i _ hne h => hne (ha ((algebraMap (ZMod p) (GaloisField p ν)).injective h)))
  have hpt : ∀ x : GaloisField p ν, ∏ i, (if ε i then χ else χ⁻¹)
      (Algebra.norm (ZMod p) (x + algebraMap (ZMod p) (GaloisField p ν) (a i))) =
      ψ (G.eval x) := by
    intro x
    simp only [hchar, hψdef, G, eval_prod, eval_pow, eval_add, eval_X, eval_C, map_prod, map_pow]
  have hbound := W1A.Zq282 (K := GaloisField p ν) (p := p) (ν := ν) hcard hd2 hdq ψ hmul
    hzero hpow hnt G hG hn hroot
  simp_rw [hpt]
  simpa using hbound

end

def Zq124 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ (m : ℕ)
    (a : Fin m → ZMod p), Function.Injective a → ∀ (ε : Fin m → Bool), (∃ i, ε i = true) →
    ‖∑ x : ZMod p, ∏ i, (if ε i then χ else χ⁻¹) (x + a i)‖ ≤ ((m : ℝ) - 1) * Real.sqrt p

theorem W1_holds : Zq124 := by
  intro p _ χ hχ m a ha ε hε
  exact Zq278 p χ hχ m a ha ε hε (extBound p χ hχ m a ha ε hε)
end
section
namespace W2P
open Finset

noncomputable def S (F : ℤ → ℂ) (a : ℤ) (N : ℕ) : ℂ := ∑ i ∈ range N, F (a + i)

lemma Zq320 (F : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (a : ℤ) (N : ℕ) :
    ‖S F (a + 1) N - S F a N‖ ≤ 2 := by
  have h1 : S F (a + 1) N = S F a (N + 1) - F a := by
    unfold S
    rw [sum_range_succ' (fun i => F (a + (i:ℤ)))]
    simp only [Nat.cast_add, Nat.cast_one, add_zero]
    have : ∑ i ∈ range N, F (a + 1 + (i:ℤ)) = ∑ i ∈ range N, F (a + ((i:ℤ) + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; ring
    rw [this]; ring
  have h2 : S F a (N + 1) = S F a N + F (a + N) := by
    unfold S; rw [sum_range_succ]
  rw [h1, h2]
  have : S F a N + F (a + N) - F a - S F a N = F (a + N) - F a := by ring
  rw [this]
  calc ‖F (a + N) - F a‖ ≤ ‖F (a + N)‖ + ‖F a‖ := norm_sub_le _ _
    _ ≤ 2 := by linarith [hF (a + N), hF a]

lemma S_shift (F : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (a : ℤ) (N t : ℕ) :
    ‖S F (a + t) N - S F a N‖ ≤ 2 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have := Zq320 F hF (a + t) N
    have e : a + ((t + 1 : ℕ) : ℤ) = a + t + 1 := by push_cast; ring
    rw [e]
    calc ‖S F (a + t + 1) N - S F a N‖
        = ‖(S F (a + t + 1) N - S F (a + t) N) + (S F (a + t) N - S F a N)‖ := by ring_nf
      _ ≤ ‖S F (a + t + 1) N - S F (a + t) N‖ + ‖S F (a + t) N - S F a N‖ := norm_add_le _ _
      _ ≤ 2 * ((t + 1 : ℕ) : ℝ) := by push_cast; linarith

lemma per_mul (A : ℤ → ℂ) (Q : ℕ) (hper : ∀ n, A (n + Q) = A n) (h : ℕ) (n : ℤ) :
    A (n + (h * Q : ℕ)) = A n := by
  induction h with
  | zero => simp
  | succ h ih =>
    have : n + ((((h + 1) * Q : ℕ)) : ℤ) = (n + (h * Q : ℕ)) + Q := by push_cast; ring
    rw [this, hper, ih]

lemma Zq335 (A B : ℤ → ℂ) (hA : ∀ n, ‖A n‖ ≤ 1) (hB : ∀ n, ‖B n‖ ≤ 1) (Q : ℕ)
    (hper : ∀ n, A (n + Q) = A n) (H : ℕ) (hH : 0 < H) (a : ℤ) (N : ℕ) :
    ‖S (fun n => A n * B n) a N‖ ≤ (H : ℝ) * Q +
      Real.sqrt ((N : ℝ) / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H,
        ‖S (fun n => B (n + (h * Q : ℕ)) * (starRingEnd ℂ) (B (n + (h' * Q : ℕ)))) a N‖) := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hHc : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  set U : ℕ → ℂ := fun i => (1 / (H : ℂ)) * ∑ h ∈ range H, B (a + i + (h * Q : ℕ)) with hU
  set W : ℂ := ∑ i ∈ range N, A (a + i) * U i with hW

  have hshift : ∀ h : ℕ, ‖S (fun n => A n * B n) a N - ∑ i ∈ range N, A (a + i) * B (a + i + (h * Q : ℕ))‖
      ≤ 2 * ((h * Q : ℕ) : ℝ) := by
    intro h
    have e : S (fun n => A n * B n) (a + (h * Q : ℕ)) N = ∑ i ∈ range N, A (a + i) * B (a + i + (h * Q : ℕ)) := by
      unfold S
      apply sum_congr rfl; intro i _
      have : a + ((h * Q : ℕ) : ℤ) + i = (a + i) + (h * Q : ℕ) := by ring
      beta_reduce
      rw [this, per_mul A Q hper h]
    have := S_shift (fun n => A n * B n) (fun n => by simpa using mul_le_one₀ (hA n) (norm_nonneg _) (hB n)) a N (h * Q)
    rw [e] at this
    rwa [norm_sub_rev]
  have hSW : ‖S (fun n => A n * B n) a N - W‖ ≤ (H : ℝ) * Q := by
    have e : S (fun n => A n * B n) a N - W = (1 / (H : ℂ)) * ∑ h ∈ range H,
        (S (fun n => A n * B n) a N - ∑ i ∈ range N, A (a + i) * B (a + i + (h * Q : ℕ))) := by
      simp only [hW, hU]
      rw [sum_sub_distrib, sum_const, card_range]
      simp only [nsmul_eq_mul]
      have : ∑ i ∈ range N, A (a + i) * ((1 / (H : ℂ)) * ∑ h ∈ range H, B (a + i + (h * Q : ℕ)))
          = (1 / (H : ℂ)) * ∑ h ∈ range H, ∑ i ∈ range N, A (a + i) * B (a + i + (h * Q : ℕ)) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring
      rw [this]; field_simp
    rw [e, norm_mul]
    have hn : ‖(1 / (H : ℂ))‖ = 1 / (H : ℝ) := by simp
    rw [hn]
    calc 1 / (H : ℝ) * ‖∑ h ∈ range H, (S (fun n => A n * B n) a N - ∑ i ∈ range N, A (a + i) * B (a + i + (h * Q : ℕ)))‖
        ≤ 1 / (H : ℝ) * ∑ h ∈ range H, 2 * ((h * Q : ℕ) : ℝ) := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => hshift h)
      _ ≤ (H : ℝ) * Q := by
          have hs : ∑ h ∈ range H, 2 * ((h * Q : ℕ) : ℝ) = (H : ℝ) * ((H : ℝ) - 1) * Q := by
            have h2 : (∑ h ∈ range H, (h : ℝ)) * 2 = H * (H - 1) := by
              have := Finset.sum_range_id_mul_two H
              have h3 : ((∑ h ∈ range H, h : ℕ) : ℝ) * 2 = ((H * (H - 1) : ℕ) : ℝ) := by exact_mod_cast this
              rcases Nat.exists_eq_succ_of_ne_zero hH.ne' with ⟨m, rfl⟩
              push_cast at h3 ⊢; simpa using h3
            calc ∑ h ∈ range H, 2 * ((h * Q : ℕ) : ℝ) = 2 * Q * ∑ h ∈ range H, (h : ℝ) := by
                  rw [mul_sum]; apply sum_congr rfl; intro h _; push_cast; ring
              _ = _ := by nlinarith [h2]
          rw [hs]
          have : (0:ℝ) ≤ Q := Nat.cast_nonneg _
          field_simp
          nlinarith

  have hW1 : ‖W‖ ≤ ∑ i ∈ range N, ‖U i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    calc ‖A (a + i)‖ * ‖U i‖ ≤ 1 * ‖U i‖ := by gcongr; exact hA _
      _ = _ := one_mul _
  have hcs : (∑ i ∈ range N, ‖U i‖) ^ 2 ≤ N * ∑ i ∈ range N, ‖U i‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range N) (f := fun i => ‖U i‖)
    simpa using this
  have hUU : ∑ i ∈ range N, ‖U i‖ ^ 2 ≤ 1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H,
      ‖S (fun n => B (n + (h * Q : ℕ)) * (starRingEnd ℂ) (B (n + (h' * Q : ℕ)))) a N‖ := by
    have e : ((∑ i ∈ range N, ‖U i‖ ^ 2 : ℝ) : ℂ) = (1 / (H : ℂ)) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H,
        S (fun n => B (n + (h * Q : ℕ)) * (starRingEnd ℂ) (B (n + (h' * Q : ℕ)))) a N := by
      push_cast
      have : ∀ i ∈ range N, ((‖U i‖ : ℂ)) ^ 2 = U i * (starRingEnd ℂ) (U i) := by
        intro i _
        rw [Complex.mul_conj']
      rw [sum_congr rfl this]
      simp only [hU, map_mul, map_sum, mul_sum, sum_mul, S]
      simp only [map_div₀, map_one, Complex.conj_natCast]
      rw [sum_comm]
      conv_lhs => arg 2; ext x1; rw [sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => sum_congr rfl fun h' _ => sum_congr rfl fun i _ => ?_
      push_cast
      ring_nf
    have := congrArg (fun z : ℂ => ‖z‖) e
    simp only [Complex.norm_real, norm_mul] at this
    have hnn : 0 ≤ ∑ i ∈ range N, ‖U i‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    rw [Real.norm_of_nonneg hnn] at this
    rw [this]
    have hn : ‖(1 / (H : ℂ)) ^ 2‖ = 1 / (H : ℝ) ^ 2 := by simp
    rw [hn]
    gcongr
    exact (norm_sum_le _ _).trans (sum_le_sum fun h _ => norm_sum_le _ _)
  have hWb : ‖W‖ ≤ Real.sqrt ((N : ℝ) / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H,
        ‖S (fun n => B (n + (h * Q : ℕ)) * (starRingEnd ℂ) (B (n + (h' * Q : ℕ)))) a N‖) := by
    apply Real.le_sqrt_of_sq_le
    calc ‖W‖ ^ 2 ≤ (∑ i ∈ range N, ‖U i‖) ^ 2 := by gcongr
      _ ≤ N * ∑ i ∈ range N, ‖U i‖ ^ 2 := hcs
      _ ≤ _ := by
        calc (N : ℝ) * ∑ i ∈ range N, ‖U i‖ ^ 2 ≤ N * (1 / (H : ℝ) ^ 2 * _) := by gcongr
          _ = _ := by ring
  calc ‖S (fun n => A n * B n) a N‖ = ‖(S (fun n => A n * B n) a N - W) + W‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hSW hWb)

end W2P

namespace W2P
open Finset

abbrev St := List (Bool × ℤ)

def cj (b : Bool) (z : ℂ) : ℂ := if b then z else (starRingEnd ℂ) z

def gprod (ψ : ℤ → ℂ) (st : St) (n : ℤ) : ℂ := (st.map fun x => cj x.1 (ψ (n + x.2))).prod

def Dst (Q h h' : ℕ) (st : St) : St :=
  st.map (fun x => (x.1, x.2 + ((h * Q : ℕ) : ℤ))) ++ st.map (fun x => (!x.1, x.2 + ((h' * Q : ℕ) : ℤ)))

lemma norm_cj (b : Bool) (z : ℂ) : ‖cj b z‖ = ‖z‖ := by
  unfold cj; split_ifs <;> simp

lemma cj_mul (b : Bool) (z w : ℂ) : cj b (z * w) = cj b z * cj b w := by
  unfold cj; split_ifs <;> simp

lemma Zq196 (ψ : ℤ → ℂ) (hψ : ∀ n, ‖ψ n‖ ≤ 1) (st : St) (n : ℤ) : ‖gprod ψ st n‖ ≤ 1 := by
  unfold gprod
  induction st with
  | nil => simp
  | cons x st ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    rw [norm_cj]
    exact mul_le_one₀ (hψ _) (norm_nonneg _) ih

lemma Zq342 (A ψ : ℤ → ℂ) (st : St) (n : ℤ) :
    gprod (fun m => A m * ψ m) st n = gprod A st n * gprod ψ st n := by
  unfold gprod
  induction st with
  | nil => simp
  | cons x st ih =>
    simp only [List.map_cons, List.prod_cons] at *
    rw [ih, cj_mul]; ring

lemma Zq311 (A : ℤ → ℂ) (Q : ℕ) (hper : ∀ n, A (n + Q) = A n) (st : St) (n : ℤ) :
    gprod A st (n + Q) = gprod A st n := by
  unfold gprod
  congr 1
  apply List.map_congr_left
  intro x _
  have : A (n + (Q:ℤ) + x.2) = A (n + x.2) := by
    have := hper (n + x.2); rw [← this]; congr 1; ring
  simp only [this]

lemma gprod_D (ψ : ℤ → ℂ) (Q h h' : ℕ) (st : St) (n : ℤ) :
    gprod ψ (Dst Q h h' st) n =
      gprod ψ st (n + ((h * Q : ℕ) : ℤ)) * (starRingEnd ℂ) (gprod ψ st (n + ((h' * Q : ℕ) : ℤ))) := by
  unfold gprod Dst
  rw [List.map_append, List.prod_append]
  congr 1
  · congr 1
    simp only [List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    congr 2; ring
  · rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp]
    have : n + (x.2 + ((h' * Q : ℕ) : ℤ)) = n + ((h' * Q : ℕ) : ℤ) + x.2 := by ring
    rw [this]
    cases x.1 <;> simp [cj]

noncomputable def Z (ψ : ℤ → ℂ) (a : ℤ) (N : ℕ) (st : St) : ℝ := ‖S (gprod ψ st) a N‖ / N

lemma Z_nonneg ψ a N st : 0 ≤ Z ψ a N st := by unfold Z; positivity

lemma one_step (A ψ : ℤ → ℂ) (hA : ∀ n, ‖A n‖ ≤ 1) (hψ : ∀ n, ‖ψ n‖ ≤ 1) (Q : ℕ)
    (hper : ∀ n, A (n + Q) = A n) (H : ℕ) (hH : 0 < H) (a : ℤ) (N : ℕ) (hN : 0 < N) (st : St) :
    Z (fun n => A n * ψ n) a N st ≤ (H : ℝ) * Q / N +
      Real.sqrt (1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, Z ψ a N (Dst Q h h' st)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key := Zq335 (gprod A st) (gprod ψ st) (Zq196 A hA st) (Zq196 ψ hψ st) Q
    (Zq311 A Q hper st) H hH a N
  have e1 : S (gprod (fun n => A n * ψ n) st) a N = S (fun n => gprod A st n * gprod ψ st n) a N := by
    unfold S; apply sum_congr rfl; intro i _; rw [Zq342]
  have e2 : ∀ h h' : ℕ, S (fun n => gprod ψ st (n + ((h * Q : ℕ) : ℤ)) *
      (starRingEnd ℂ) (gprod ψ st (n + ((h' * Q : ℕ) : ℤ)))) a N = S (gprod ψ (Dst Q h h' st)) a N := by
    intro h h'; unfold S; apply sum_congr rfl; intro i _; rw [gprod_D]
  simp only [e2] at key
  unfold Z
  rw [e1, div_le_iff₀ hNr]
  refine key.trans ?_
  set T : ℝ := ∑ h ∈ range H, ∑ h' ∈ range H, ‖S (gprod ψ (Dst Q h h' st)) a N‖ with hT
  have hsum : ∑ h ∈ range H, ∑ h' ∈ range H, ‖S (gprod ψ (Dst Q h h' st)) a N‖ / N = T / N := by
    rw [hT, sum_div]; apply sum_congr rfl; intro h _; rw [sum_div]
  rw [hsum]
  have : Real.sqrt (1 / (H : ℝ) ^ 2 * (T / N)) * N = Real.sqrt ((N : ℝ) / (H : ℝ) ^ 2 * T) := by
    calc Real.sqrt (1 / (H : ℝ) ^ 2 * (T / N)) * N
        = Real.sqrt (1 / (H : ℝ) ^ 2 * (T / N)) * Real.sqrt ((N : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hNr.le]
      _ = Real.sqrt (1 / (H : ℝ) ^ 2 * (T / N) * (N : ℝ) ^ 2) :=
          (Real.sqrt_mul (by have := Z_nonneg ψ a N st; positivity) _).symm
      _ = _ := by congr 1; field_simp
  have h2 : ((H : ℝ) * Q / N + Real.sqrt (1 / (H : ℝ) ^ 2 * (T / N))) * N
      = (H : ℝ) * Q + Real.sqrt ((N : ℝ) / (H : ℝ) ^ 2 * T) := by
    rw [add_mul, this]; field_simp
  rw [h2]

end W2P

namespace W2P
open Finset

noncomputable def finalAvg (Φ : St → ℝ) : List (ℕ × ℕ) → St → ℝ
  | [], st => Φ st
  | (Q, H) :: L, st => 1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, finalAvg Φ L (Dst Q h h' st)

noncomputable def gfun (a : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => a + Real.sqrt (gfun a k x)

lemma Zq315 {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gfun a k x := by
  induction k with
  | zero => simpa [gfun] using hx
  | succ k ih => simp only [gfun]; positivity

lemma Zq341 {a : ℝ} (k : ℕ) {x y : ℝ} (h : x ≤ y) : gfun a k x ≤ gfun a k y := by
  induction k with
  | zero => simpa [gfun] using h
  | succ k ih => simp only [gfun]; gcongr

lemma Zq316 {a : ℝ} (ha : 0 ≤ a) {ι : Type*} (t : Finset ι) (w W : ι → ℝ)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hW : ∀ i ∈ t, 0 ≤ W i) (k : ℕ) :
    ∑ i ∈ t, w i * gfun a k (W i) ≤ gfun a k (∑ i ∈ t, w i * W i) := by
  induction k with
  | zero => simp [gfun]
  | succ k ih =>
    simp only [gfun]
    have hnn : 0 ≤ ∑ i ∈ t, w i * W i := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hW i hi)
    have e : ∑ i ∈ t, w i * (a + Real.sqrt (gfun a k (W i))) =
        a + ∑ i ∈ t, w i * Real.sqrt (gfun a k (W i)) := by
      simp only [mul_add, sum_add_distrib, ← sum_mul, hw1, one_mul]
    rw [e]
    have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := t) (w := w)
      (p := fun i => gfun a k (W i)) hw hw1 (fun i hi => Zq315 ha k (hW i hi))
    simp only [smul_eq_mul] at hj
    have : Real.sqrt (∑ i ∈ t, w i * gfun a k (W i)) ≤ Real.sqrt (gfun a k (∑ i ∈ t, w i * W i)) :=
      Real.sqrt_le_sqrt ih
    linarith

noncomputable def pairWt (H : ℕ) : ℝ := 1 / (H : ℝ) ^ 2

lemma Zq270 (Φ : St → ℝ) (hΦ : ∀ st, 0 ≤ Φ st) (L : List (ℕ × ℕ)) (st : St) :
    0 ≤ finalAvg Φ L st := by
  induction L generalizing st with
  | nil => exact hΦ st
  | cons l L ih =>
    obtain ⟨Q, H⟩ := l
    simp only [finalAvg]
    exact mul_nonneg (by positivity) (sum_nonneg fun h _ => sum_nonneg fun h' _ => ih _)

def FactL : List (ℕ × ℕ) → (ℤ → ℂ) → (ℤ → ℂ) → Prop
  | [], ψ, ψe => ψ = ψe
  | (Q, H) :: L, ψ, ψe => ∃ A ψ1 : ℤ → ℂ, (∀ n, ‖A n‖ ≤ 1) ∧ (∀ n, A (n + Q) = A n) ∧
      (∀ n, ‖ψ1 n‖ ≤ 1) ∧ ψ = (fun n => A n * ψ1 n) ∧ 0 < H ∧ FactL L ψ1 ψe

theorem Zq281 (a : ℤ) (N : ℕ) (hN : 0 < N) (a0 : ℝ) (ha0 : 0 ≤ a0) :
    ∀ (L : List (ℕ × ℕ)) (ψ ψe : ℤ → ℂ), FactL L ψ ψe →
      (∀ l ∈ L, (l.2 : ℝ) * l.1 / N ≤ a0) → ∀ st : St,
      Z ψ a N st ≤ gfun a0 L.length (finalAvg (fun st => Z ψe a N st) L st) := by
  intro L
  induction L with
  | nil => intro ψ ψe h _ st; simp only [FactL] at h; subst h; simp [gfun, finalAvg]
  | cons l L ih =>
    obtain ⟨Q, H⟩ := l
    intro ψ ψe hF hL st
    obtain ⟨A, ψ1, hA, hper, hψ1, rfl, hH, hF'⟩ := hF
    have h1 := one_step A ψ1 hA hψ1 Q hper H hH a N hN st
    have hHQ : (H : ℝ) * Q / N ≤ a0 := hL (Q, H) (by simp)
    have hL' : ∀ l ∈ L, (l.2 : ℝ) * l.1 / N ≤ a0 := fun l hl => hL l (by simp [hl])
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH

    set W : ℕ × ℕ → ℝ := fun p => finalAvg (fun st => Z ψe a N st) L (Dst Q p.1 p.2 st) with hWdef
    have hWnn : ∀ p ∈ range H ×ˢ range H, 0 ≤ W p := fun p _ =>
      Zq270 _ (fun st => Z_nonneg _ _ _ _) L _
    have hj := Zq316 ha0 (range H ×ˢ range H) (fun _ => 1 / (H : ℝ) ^ 2) W
      (fun _ _ => by positivity) (by
        simp only [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast; field_simp) hWnn L.length
    simp only [sum_product, ← mul_sum] at hj

    have h2 : ∑ h ∈ range H, ∑ h' ∈ range H, Z ψ1 a N (Dst Q h h' st) ≤
        ∑ h ∈ range H, ∑ h' ∈ range H, gfun a0 L.length (W (h, h')) :=
      sum_le_sum fun h _ => sum_le_sum fun h' _ => ih ψ1 ψe hF' hL' _
    have h3 : 1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, Z ψ1 a N (Dst Q h h' st) ≤
        gfun a0 L.length (1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, W (h, h')) := by
      refine le_trans ?_ hj
      gcongr
    have h4 : Real.sqrt (1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, Z ψ1 a N (Dst Q h h' st)) ≤
        Real.sqrt (gfun a0 L.length (finalAvg (fun st => Z ψe a N st) ((Q, H) :: L) st)) := by
      apply Real.sqrt_le_sqrt
      refine h3.trans (le_of_eq ?_)
      simp only [finalAvg, W]
    simp only [List.length_cons, gfun]
    linarith

end W2P

namespace W2P
open Finset

lemma per_iter {M : Type*} (F : ℕ → M) (r : ℕ) (hper : ∀ n, F (n + r) = F n) (m n : ℕ) :
    F (n + r * m) = F n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : n + r * (m + 1) = (n + r * m) + r := by ring
    rw [this, hper, ih]

lemma per_mod {M : Type*} (F : ℕ → M) (r : ℕ) (hper : ∀ n, F (n + r) = F n) (n : ℕ) :
    F n = F (n % r) := by
  conv_lhs => rw [← Nat.mod_add_div n r]
  exact per_iter F r hper _ _

lemma Zq135 {R : Type*} [CommSemiring R] (F : ℕ → R) (r : ℕ)
    (hper : ∀ n, F (n + r) = F n) (m : ℕ) :
    ∑ i ∈ range (r * m), F i = (m : R) * ∑ i ∈ range r, F i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : r * (m + 1) = r * m + r := by ring
    rw [this, sum_range_add, ih]
    have : ∑ x ∈ range r, F (r * m + x) = ∑ i ∈ range r, F i := by
      apply sum_congr rfl; intro x _
      rw [add_comm, per_iter F r hper]
    rw [this]; push_cast; ring

lemma Zq129 {R : Type*} [CommSemiring R] (F : ℕ → R) (r H : ℕ)
    (hper : ∀ n, F (n + r) = F n) (hd : r ∣ H) :
    ∑ i ∈ range H, F i = ((H / r : ℕ) : R) * ∑ i ∈ range r, F i := by
  obtain ⟨m, rfl⟩ := hd
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [Zq135 F r hper, Nat.mul_div_cancel_left _ hr]

lemma Zq203 {R : Type*} [CommSemiring R] (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (f g : ℕ → R) (hf : ∀ n, f (n + a) = f n) (hg : ∀ n, g (n + b) = g n) :
    ∑ i ∈ range (a * b), f i * g i = (∑ i ∈ range a, f i) * (∑ i ∈ range b, g i) := by
  rw [sum_mul_sum, ← sum_product']
  symm
  refine Finset.sum_bij (fun (x : ℕ × ℕ) _ => (Nat.chineseRemainder hab x.1 x.2 : ℕ) % (a * b)) ?_ ?_ ?_ ?_
  · intro x _; simp only [mem_range]; exact Nat.mod_lt _ (Nat.mul_pos ha hb)
  · intro x hx y hy hxy
    simp only [mem_product, mem_range] at hx hy
    have h1 := (Nat.chineseRemainder hab x.1 x.2).2
    have h2 := (Nat.chineseRemainder hab y.1 y.2).2
    have ea : (Nat.chineseRemainder hab x.1 x.2 : ℕ) % a = x.1 := by
      rw [h1.1]; exact Nat.mod_eq_of_lt hx.1
    have eb : (Nat.chineseRemainder hab x.1 x.2 : ℕ) % b = x.2 := by
      rw [h1.2]; exact Nat.mod_eq_of_lt hx.2
    have ea' : (Nat.chineseRemainder hab y.1 y.2 : ℕ) % a = y.1 := by
      rw [h2.1]; exact Nat.mod_eq_of_lt hy.1
    have eb' : (Nat.chineseRemainder hab y.1 y.2 : ℕ) % b = y.2 := by
      rw [h2.2]; exact Nat.mod_eq_of_lt hy.2
    have ma : (Nat.chineseRemainder hab x.1 x.2 : ℕ) % a = (Nat.chineseRemainder hab x.1 x.2 : ℕ) % (a*b) % a :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_right a b)).symm
    have mb : (Nat.chineseRemainder hab x.1 x.2 : ℕ) % b = (Nat.chineseRemainder hab x.1 x.2 : ℕ) % (a*b) % b :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_left b a)).symm
    have ma' : (Nat.chineseRemainder hab y.1 y.2 : ℕ) % a = (Nat.chineseRemainder hab y.1 y.2 : ℕ) % (a*b) % a :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_right a b)).symm
    have mb' : (Nat.chineseRemainder hab y.1 y.2 : ℕ) % b = (Nat.chineseRemainder hab y.1 y.2 : ℕ) % (a*b) % b :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_left b a)).symm
    rw [hxy] at ma mb
    exact Prod.ext (by rw [← ea, ma, ← ma', ea']) (by rw [← eb, mb, ← mb', eb'])
  · intro i hi
    simp only [mem_range] at hi
    refine ⟨(i % a, i % b), ?_, ?_⟩
    · simp [mem_product, mem_range, Nat.mod_lt _ ha, Nat.mod_lt _ hb]
    · have h1 := (Nat.chineseRemainder hab (i % a) (i % b)).2
      have e1 : (Nat.chineseRemainder hab (i % a) (i % b) : ℕ) ≡ i [MOD a] := h1.1.trans (Nat.mod_modEq _ _)
      have e2 : (Nat.chineseRemainder hab (i % a) (i % b) : ℕ) ≡ i [MOD b] := h1.2.trans (Nat.mod_modEq _ _)
      have e3 := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨e1, e2⟩
      have : (Nat.chineseRemainder hab (i % a) (i % b) : ℕ) % (a * b) = i % (a * b) := e3
      simpa [Nat.mod_eq_of_lt hi] using this
  · intro x hx
    simp only [mem_product, mem_range] at hx
    have h1 := (Nat.chineseRemainder hab x.1 x.2).2
    set k := (Nat.chineseRemainder hab x.1 x.2 : ℕ)
    have ea : k % (a * b) % a = x.1 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b), h1.1]; exact Nat.mod_eq_of_lt hx.1
    have eb : k % (a * b) % b = x.2 := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b a), h1.2]; exact Nat.mod_eq_of_lt hx.2
    rw [per_mod f a hf (k % (a * b)), per_mod g b hg (k % (a * b)), ea, eb]

end W2P

namespace W2P
open Finset

lemma crt_prod {R : Type*} [CommSemiring R] (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℕ → R)
    (hf : ∀ p ∈ s, ∀ y, f p (y + p) = f p y) :
    ∑ y ∈ range (∏ p ∈ s, p), ∏ p ∈ s, f p y = ∏ p ∈ s, ∑ y ∈ range p, f p y := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s' hp ih =>
    have hs' : ∀ q ∈ s', q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hpp : p.Prime := hs p (mem_insert_self _ _)
    have hf' : ∀ q ∈ s', ∀ y, f q (y + q) = f q y := fun q hq => hf q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s', q := Finset.prod_pos fun q hq => (hs' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ s', q) :=
      Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hpp (hs' q hq)).mpr (fun h => hp (h ▸ hq))
    rw [prod_insert hp, prod_insert hp]
    simp only [prod_insert hp]
    rw [Zq203 p _ hpp.pos hpos hcop (f p) (fun y => ∏ q ∈ s', f q y) (hf p (mem_insert_self _ _)),
      ih hs' hf']
    intro y
    apply prod_congr rfl; intro q hq
    obtain ⟨c, hc⟩ : q ∣ ∏ q ∈ s', q := dvd_prod_of_mem _ hq
    rw [hc]; exact per_iter (f q) q (hf' q hq) c y

lemma S_succ (F : ℤ → ℂ) (a : ℤ) (N : ℕ) : S F (a + 1) N = S F a N - F a + F (a + N) := by
  have h1 : S F (a + 1) N = S F a (N + 1) - F a := by
    unfold S
    rw [sum_range_succ' (fun i => F (a + (i:ℤ)))]
    simp only [Nat.cast_add, Nat.cast_one, add_zero]
    have : ∑ i ∈ range N, F (a + 1 + (i:ℤ)) = ∑ i ∈ range N, F (a + ((i:ℤ) + 1)) := by
      apply sum_congr rfl; intro i _; congr 1; ring
    rw [this]; ring
  have h2 : S F a (N + 1) = S F a N + F (a + N) := by
    unfold S; rw [sum_range_succ]
  rw [h1, h2]; ring

lemma S_window (F : ℤ → ℂ) (r : ℕ) (hper : ∀ n, F (n + r) = F n) (a : ℤ) : S F a r = S F 0 r := by
  induction a using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [S_succ, ih, hper]; ring
  | pred i ih =>
    have := S_succ F (-(i:ℤ) - 1) r
    rw [show -(i:ℤ) - 1 + 1 = -i by ring, hper] at this
    linear_combination ih - this

lemma S_add (F : ℤ → ℂ) (a : ℤ) (N1 N2 : ℕ) : S F a (N1 + N2) = S F a N1 + S F (a + N1) N2 := by
  unfold S
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl; intro i _; congr 1; push_cast; ring

lemma Zq260 (F : ℤ → ℂ) (hF : ∀ n, ‖F n‖ ≤ 1) (r : ℕ) (hr : 0 < r)
    (hper : ∀ n, F (n + r) = F n) (a : ℤ) (N : ℕ) :
    ‖S F a N - ((N / r : ℕ) : ℂ) * S F 0 r‖ ≤ r := by
  have hN : N = r * (N / r) + N % r := (Nat.div_add_mod N r).symm
  have hs1 : S F a (r * (N / r)) = ((N / r : ℕ) : ℂ) * S F 0 r := by
    unfold S
    have := Zq135 (fun i : ℕ => F (a + i)) r (fun n => by
      have := hper (a + n); rw [← this]; congr 1; push_cast; ring) (N / r)
    rw [this]
    congr 1
    exact S_window F r hper a
  have hs2 : ‖S F (a + ((r * (N / r) : ℕ) : ℤ)) (N % r)‖ ≤ r := by
    unfold S
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i ∈ range (N % r), ‖F (a + ((r * (N / r) : ℕ) : ℤ) + i)‖ ≤ ∑ i ∈ range (N % r), (1 : ℝ) :=
          sum_le_sum fun i _ => hF _
      _ = (N % r : ℕ) := by simp
      _ ≤ r := by exact_mod_cast (Nat.mod_lt N hr).le
  have : S F a N = S F a (r * (N / r)) + S F (a + ((r * (N / r) : ℕ) : ℤ)) (N % r) := by
    conv_lhs => rw [hN]
    exact S_add F a _ _
  rw [this, hs1]
  simpa using hs2

lemma Zq338 (ψ : ℤ → ℂ) (hψ : ∀ n, ‖ψ n‖ ≤ 1) (r : ℕ) (hr : 0 < r)
    (hper : ∀ n, ψ (n + r) = ψ n) (a : ℤ) (N : ℕ) (hN : 0 < N) (st : St) :
    Z ψ a N st ≤ (r : ℝ) / N + ‖S (gprod ψ st) 0 r‖ / r := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have key := Zq260 (gprod ψ st) (Zq196 ψ hψ st) r hr (Zq311 ψ r hper st) a N
  unfold Z
  have h1 : ‖S (gprod ψ st) a N‖ ≤ ((N / r : ℕ) : ℝ) * ‖S (gprod ψ st) 0 r‖ + r := by
    calc ‖S (gprod ψ st) a N‖ = ‖(S (gprod ψ st) a N - ((N / r : ℕ) : ℂ) * S (gprod ψ st) 0 r) +
        ((N / r : ℕ) : ℂ) * S (gprod ψ st) 0 r‖ := by ring_nf
      _ ≤ _ := (norm_add_le _ _).trans (by
        rw [norm_mul]; simp only [Complex.norm_natCast]; linarith)
  have h2 : ((N / r : ℕ) : ℝ) ≤ (N : ℝ) / r := Nat.cast_div_le
  rw [div_le_iff₀ hNr]
  calc ‖S (gprod ψ st) a N‖ ≤ _ := h1
    _ ≤ ((N : ℝ) / r) * ‖S (gprod ψ st) 0 r‖ + r := by gcongr
    _ = ((r : ℝ) / N + ‖S (gprod ψ st) 0 r‖ / r) * N - 0 := by field_simp; ring
    _ ≤ _ := by linarith

end W2P

namespace W2P
open Finset

variable (lc : ∀ p : ℕ, MulChar (ZMod p) ℂ)

noncomputable def psiX (X : Finset ℕ) (n : ℤ) : ℂ := ∏ p ∈ X, lc p (n : ZMod p)

lemma Zq329 (p : ℕ) (z : ZMod p) : ‖lc p z‖ ≤ 1 :=
  DirichletCharacter.norm_le_one (lc p) z

lemma Zq216 (X : Finset ℕ) (n : ℤ) : ‖psiX lc X n‖ ≤ 1 := by
  unfold psiX
  rw [norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun p _ => Zq329 lc p _)

lemma psiX_per (T : Finset ℕ) (n : ℤ) :
    psiX lc T (n + ((∏ p ∈ T, p : ℕ) : ℤ)) = psiX lc T n := by
  unfold psiX
  apply prod_congr rfl; intro p hp
  have : (((∏ p ∈ T, p : ℕ) : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact dvd_prod_of_mem _ hp
  rw [Int.cast_add, this, add_zero]

lemma Zq336 {T X : Finset ℕ} (h : T ⊆ X) (n : ℤ) :
    psiX lc X n = psiX lc T n * psiX lc (X \ T) n := by
  unfold psiX
  rw [mul_comm, prod_sdiff h]

def unionT : List (Finset ℕ × ℕ) → Finset ℕ
  | [] => ∅
  | l :: L => l.1 ∪ unionT L

def layersOK : List (Finset ℕ × ℕ) → Finset ℕ → Prop
  | [], _ => True
  | l :: L, X => l.1 ⊆ X ∧ 0 < l.2 ∧ layersOK L (X \ l.1)

def layerQ (l : Finset ℕ × ℕ) : ℕ × ℕ := (∏ p ∈ l.1, p, l.2)

lemma Zq246 : ∀ (L : List (Finset ℕ × ℕ)) (X : Finset ℕ), layersOK L X →
    FactL (L.map layerQ) (psiX lc X) (psiX lc (X \ unionT L)) := by
  intro L
  induction L with
  | nil => intro X _; simp [FactL, unionT]
  | cons l L ih =>
    intro X ⟨h1, h2, h3⟩
    refine ⟨psiX lc l.1, psiX lc (X \ l.1), Zq216 lc _, psiX_per lc _, Zq216 lc _, ?_, h2, ?_⟩
    · funext n; exact Zq336 lc h1 n
    · have := ih (X \ l.1) h3
      rw [sdiff_sdiff_left] at this
      simpa [unionT] using this

end W2P

namespace W2P
open Finset

variable (lc : ∀ p : ℕ, MulChar (ZMod p) ℂ)

abbrev StP (p : ℕ) := List (Bool × ZMod p)

def stP (p : ℕ) (st : St) : StP p := st.map fun x => (x.1, (x.2 : ZMod p))

def DP (p Q h h' : ℕ) (st : StP p) : StP p :=
  st.map (fun x => (x.1, x.2 + ((h * Q : ℕ) : ZMod p))) ++
    st.map (fun x => (!x.1, x.2 + ((h' * Q : ℕ) : ZMod p)))

lemma stP_D (p Q h h' : ℕ) (st : St) : stP p (Dst Q h h' st) = DP p Q h h' (stP p st) := by
  simp only [stP, Dst, DP, List.map_append, List.map_map]
  congr 1 <;> (apply List.map_congr_left; intro x _; simp)

noncomputable def Cp (p : ℕ) (χ : MulChar (ZMod p) ℂ) (st : StP p) : ℂ :=
  ∑ y ∈ range p, (st.map fun x => cj x.1 (χ ((y : ZMod p) + x.2))).prod

noncomputable def Zq18 (p : ℕ) (Φ : StP p → ℝ) : List ℕ → StP p → ℝ
  | [], st => Φ st
  | Q :: L, st => 1 / (p : ℝ) ^ 2 * ∑ h ∈ range p, ∑ h' ∈ range p, Zq18 p Φ L (DP p Q h h' st)

lemma cj_prod {ι : Type*} (b : Bool) (s : Finset ι) (f : ι → ℂ) : cj b (∏ i ∈ s, f i) = ∏ i ∈ s, cj b (f i) := by
  unfold cj; split_ifs
  · rfl
  · exact map_prod _ _ _

lemma Zq337 (X : Finset ℕ) (st : St) (n : ℤ) :
    gprod (psiX lc X) st n =
      ∏ p ∈ X, ((stP p st).map fun x => cj x.1 (lc p ((n : ZMod p) + x.2))).prod := by
  induction st with
  | nil => simp [gprod, stP]
  | cons x st ih =>
    have ih' : (st.map fun x => cj x.1 (psiX lc X (n + x.2))).prod = _ := ih
    simp only [gprod, List.map_cons, List.prod_cons, ih', stP]
    unfold psiX
    rw [cj_prod, ← prod_mul_distrib]
    apply prod_congr rfl; intro p _
    simp [Int.cast_add]

lemma Zq245 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (st : St) :
    S (gprod (psiX lc s) st) 0 (∏ p ∈ s, p) = ∏ p ∈ s, Cp p (lc p) (stP p st) := by
  unfold S Cp
  have : ∀ i ∈ range (∏ p ∈ s, p), gprod (psiX lc s) st (0 + (i : ℤ)) =
      ∏ p ∈ s, ((stP p st).map fun x => cj x.1 (lc p (((i : ℕ) : ZMod p) + x.2))).prod := by
    intro i _
    rw [Zq337]; simp
  rw [sum_congr rfl this]
  exact crt_prod s hs (fun p y => ((stP p st).map fun x => cj x.1 (lc p (((y : ℕ) : ZMod p) + x.2))).prod)
    (fun p hp y => by simp)

lemma crt_avg2 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (H : ℕ) (hH : 0 < H) (hd : ∏ p ∈ s, p ∣ H)
    (f : ℕ → ℕ → ℕ → ℝ) (hf1 : ∀ p ∈ s, ∀ h h', f p (h + p) h' = f p h h')
    (hf2 : ∀ p ∈ s, ∀ h h', f p h (h' + p) = f p h h') :
    1 / (H : ℝ) ^ 2 * ∑ h ∈ range H, ∑ h' ∈ range H, ∏ p ∈ s, f p h h' =
      ∏ p ∈ s, (1 / (p : ℝ) ^ 2 * ∑ h ∈ range p, ∑ h' ∈ range p, f p h h') := by
  set r := ∏ p ∈ s, p with hr
  have hrpos : 0 < r := Finset.prod_pos fun p hp => (hs p hp).pos
  obtain ⟨t, rfl⟩ := hd
  have htpos : (0 : ℝ) < t := by
    have : 0 < t := Nat.pos_of_mul_pos_left hH
    exact_mod_cast this
  have hper : ∀ F : ℕ → ℕ → ℝ, (∀ p ∈ s, ∀ h, F p (h + p) = F p h) → ∀ h : ℕ,
      ∏ p ∈ s, F p (h + r) = ∏ p ∈ s, F p h := by
    intro F hF h
    apply prod_congr rfl; intro p hp
    obtain ⟨c, hc⟩ : p ∣ r := dvd_prod_of_mem _ hp
    rw [hc]; exact per_iter (F p) p (hF p hp) c h
  have inner : ∀ h : ℕ, ∑ h' ∈ range (r * t), ∏ p ∈ s, f p h h' =
      (t : ℝ) * ∏ p ∈ s, ∑ b ∈ range p, f p h b := by
    intro h
    have := Zq129 (fun h' => ∏ p ∈ s, f p h h') r (r * t)
      (hper (fun p h' => f p h h') (fun p hp h' => hf2 p hp h h')) (dvd_mul_right r t)
    rw [this, Nat.mul_div_cancel_left _ hrpos, crt_prod s hs (fun p b => f p h b) (fun p hp b => hf2 p hp h b)]
  simp only [inner]
  rw [← mul_sum]
  have outer := Zq129 (fun h => ∏ p ∈ s, ∑ b ∈ range p, f p h b) r (r * t)
    (hper (fun p h => ∑ b ∈ range p, f p h b) (fun p hp h => by
      apply sum_congr rfl; intro b _; exact hf1 p hp h b)) (dvd_mul_right r t)
  rw [outer, Nat.mul_div_cancel_left _ hrpos,
    crt_prod s hs (fun p h => ∑ b ∈ range p, f p h b) (fun p hp h => by
      apply sum_congr rfl; intro b _; exact hf1 p hp h b)]
  have e1 : ∏ p ∈ s, (1 / (p : ℝ) ^ 2 * ∑ h ∈ range p, ∑ h' ∈ range p, f p h h') =
      (∏ p ∈ s, (1 / (p : ℝ) ^ 2)) * ∏ p ∈ s, ∑ h ∈ range p, ∑ h' ∈ range p, f p h h' := prod_mul_distrib
  rw [e1]
  have e2 : ∏ p ∈ s, (1 / (p : ℝ) ^ 2) = 1 / (r : ℝ) ^ 2 := by
    rw [hr]; push_cast
    simp only [one_div]
    rw [prod_inv_distrib, prod_pow]
  rw [e2]
  have : (0 : ℝ) < r := by exact_mod_cast hrpos
  push_cast
  field_simp

theorem Zq297 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (Φp : ∀ p, StP p → ℝ) :
    ∀ (Ls : List (ℕ × ℕ)), (∀ l ∈ Ls, 0 < l.2 ∧ ∏ p ∈ s, p ∣ l.2) → ∀ st : St,
    finalAvg (fun st => ∏ p ∈ s, Φp p (stP p st)) Ls st =
      ∏ p ∈ s, Zq18 p (Φp p) (Ls.map Prod.fst) (stP p st) := by
  intro Ls
  induction Ls with
  | nil => intro _ st; simp [finalAvg, Zq18]
  | cons l Ls ih =>
    obtain ⟨Q, H⟩ := l
    intro hd st
    simp only [finalAvg, List.map_cons, Zq18]
    have hL : ∀ l ∈ Ls, 0 < l.2 ∧ ∏ p ∈ s, p ∣ l.2 := fun l hl => hd l (by simp [hl])
    have : ∀ h h' : ℕ, finalAvg (fun st => ∏ p ∈ s, Φp p (stP p st)) Ls (Dst Q h h' st) =
        ∏ p ∈ s, Zq18 p (Φp p) (Ls.map Prod.fst) (DP p Q h h' (stP p st)) := by
      intro h h'; rw [ih hL]; simp only [stP_D]
    simp only [this]
    exact crt_avg2 s hs H (hd (Q, H) (by simp)).1 (hd (Q, H) (by simp)).2
      (fun p h h' => Zq18 p (Φp p) (Ls.map Prod.fst) (DP p Q h h' (stP p st)))
      (fun p hp h h' => by simp [DP])
      (fun p hp h h' => by simp [DP])

end W2P

namespace W2P
open Finset

lemma Zq284 (p : ℕ) [NeZero p] {R : Type*} [AddCommMonoid R] (f : ZMod p → R) :
    ∑ y ∈ range p, f (y : ZMod p) = ∑ z : ZMod p, f z := by
  refine Finset.sum_nbij (fun y : ℕ => (y : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    simp only [mem_coe, mem_range] at ha hb
    have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro z _
    refine ⟨z.val, ?_, by simp⟩
    simp only [mem_coe, mem_range]; exact ZMod.val_lt z

def HasTrue {p : ℕ} (st : StP p) : Prop := ∃ x ∈ st, x.1 = true

noncomputable def badP {p : ℕ} (st : StP p) : ℝ := by
  classical exact if (st.map Prod.snd).Nodup then 0 else 1

lemma Zq302 {α M : Type*} [CommMonoid M] (f : α → M) (l : List α) :
    (l.map f).prod = ∏ i : Fin l.length, f (l.get i) := by
  have : l.map f = List.ofFn (fun i : Fin l.length => f (l.get i)) := by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]; rfl
  rw [this, List.prod_ofFn]

lemma Zq354 (p : ℕ) (χ : MulChar (ZMod p) ℂ) (b : Bool) (z : ZMod p) :
    cj b (χ z) = (if b then χ else χ⁻¹) z := by
  unfold cj; cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [← MulChar.star_apply']; rfl
  · simp

lemma Zq266 (p : ℕ) (χ : MulChar (ZMod p) ℂ) (y : ZMod p) (st : StP p) :
    ‖(st.map fun x => cj x.1 (χ (y + x.2))).prod‖ ≤ 1 := by
  induction st with
  | nil => simp
  | cons x st ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, norm_cj]
    exact mul_le_one₀ (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) ih

lemma Zq330 (p : ℕ) (χ : MulChar (ZMod p) ℂ) (st : StP p) : ‖Cp p χ st‖ ≤ p := by
  unfold Cp
  refine (norm_sum_le _ _).trans ?_
  calc ∑ y ∈ range p, ‖(st.map fun x => cj x.1 (χ ((y : ZMod p) + x.2))).prod‖ ≤ ∑ y ∈ range p, (1 : ℝ) :=
        sum_le_sum fun y _ => Zq266 p χ _ st
    _ = p := by simp

lemma Zq279 (hW1 : Zq124) (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (st : StP p) (hT : HasTrue st) (hnd : (st.map Prod.snd).Nodup) :
    ‖Cp p χ st‖ ≤ ((st.length : ℝ) - 1) * Real.sqrt p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have e : Cp p χ st = ∑ x : ZMod p, ∏ i : Fin st.length,
      (if (st.get i).1 then χ else χ⁻¹) (x + (st.get i).2) := by
    unfold Cp
    rw [Zq284 p (fun y => (st.map fun x => cj x.1 (χ (y + x.2))).prod)]
    apply sum_congr rfl; intro z _
    rw [Zq302]
    apply prod_congr rfl; intro i _
    exact Zq354 p χ _ _
  rw [e]
  apply hW1 p χ hχ st.length (fun i => (st.get i).2)
  · intro i j hij
    have h1 : st.Nodup := hnd.of_map _
    have h2 := List.inj_on_of_nodup_map hnd (List.get_mem st i) (List.get_mem st j) hij
    exact (List.nodup_iff_injective_get.mp h1) h2
  · obtain ⟨x, hx, hx1⟩ := hT
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i, hx1⟩

end W2P

namespace W2P
open Finset

lemma Zq269 (hW1 : Zq124) (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (st : StP p) (hT : HasTrue st) :
    ‖Cp p χ st‖ / p ≤ st.length / Real.sqrt p + badP st := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  by_cases hnd : (st.map Prod.snd).Nodup
  · have h1 := Zq279 hW1 p χ hχ st hT hnd
    have : badP st = 0 := by unfold badP; simp [hnd]
    rw [this, add_zero, div_le_iff₀ hp]
    refine h1.trans ?_
    have : (st.length : ℝ) / Real.sqrt p * p = st.length * Real.sqrt p := by
      field_simp; nlinarith [hsq]
    rw [this]
    have := Real.sqrt_nonneg (p : ℝ)
    nlinarith
  · have : badP st = 1 := by unfold badP; simp [hnd]
    rw [this, div_le_iff₀ hp]
    refine (Zq330 p χ st).trans ?_
    have : 0 ≤ (st.length : ℝ) / Real.sqrt p := by positivity
    nlinarith

lemma Zq310 (p Q h h' : ℕ) (st : StP p) : (DP p Q h h' st).length = 2 * st.length := by
  simp [DP]; ring

lemma Zq334 (p Q h h' : ℕ) (st : StP p) (hT : HasTrue st) : HasTrue (DP p Q h h' st) := by
  obtain ⟨x, hx, hx1⟩ := hT
  refine ⟨(x.1, x.2 + ((h * Q : ℕ) : ZMod p)), ?_, hx1⟩
  simp only [DP, List.mem_append, List.mem_map]
  exact Or.inl ⟨x, hx, rfl⟩

lemma Zq176 (p : ℕ) (Inv : StP p → Prop)
    (hInv : ∀ st Q h h', Inv st → Inv (DP p Q h h' st)) (Φ Ψ : StP p → ℝ)
    (h : ∀ st, Inv st → Φ st ≤ Ψ st) :
    ∀ (L : List ℕ) (st : StP p), Inv st → Zq18 p Φ L st ≤ Zq18 p Ψ L st := by
  intro L
  induction L with
  | nil => intro st hst; exact h st hst
  | cons Q L ih =>
    intro st hst
    simp only [Zq18]
    gcongr with h1 _ h2 _
    exact ih _ (hInv _ _ _ _ hst)

lemma Zq295 (p : ℕ) (Φ Ψ : StP p → ℝ) (L : List ℕ) (st : StP p) :
    Zq18 p (fun s => Φ s + Ψ s) L st = Zq18 p Φ L st + Zq18 p Ψ L st := by
  induction L generalizing st with
  | nil => simp [Zq18]
  | cons Q L ih =>
    simp only [Zq18, ih, sum_add_distrib]; ring

lemma Zq209 (p : ℕ) (hp : 0 < p) (c : ℝ) (L : List ℕ) (st : StP p) :
    Zq18 p (fun _ => c) L st = c := by
  induction L generalizing st with
  | nil => simp [Zq18]
  | cons Q L ih =>
    simp only [Zq18, ih, sum_const, card_range, nsmul_eq_mul]
    have : (0 : ℝ) < p := by exact_mod_cast hp
    field_simp

lemma Zq293 (p : ℕ) (hp : 0 < p) (c : ℝ) (L : List ℕ) (st : StP p) :
    Zq18 p (fun s => c * s.length) L st = c * (2 ^ L.length * st.length) := by
  induction L generalizing st with
  | nil => simp [Zq18]
  | cons Q L ih =>
    simp only [Zq18, ih, Zq310, sum_const, card_range, nsmul_eq_mul, List.length_cons]
    have : (0 : ℝ) < p := by exact_mod_cast hp
    push_cast
    field_simp
    ring

lemma Zq271 {p : ℕ} (st : StP p) (σ : Bool → Bool) (c : ZMod p)
    (h : (st.map Prod.snd).Nodup) :
    ((st.map (fun x => (σ x.1, x.2 + c))).map Prod.snd).Nodup := by
  rw [List.map_map]
  have : (Prod.snd ∘ fun x : Bool × ZMod p => (σ x.1, x.2 + c)) = (fun z => z + c) ∘ Prod.snd := by
    funext x; rfl
  rw [this, ← List.map_map]
  exact h.map (add_left_injective c)

lemma nodup_DP {p : ℕ} (Q h h' : ℕ) (st : StP p) (hnd : (st.map Prod.snd).Nodup)
    (hd : ∀ x ∈ st, ∀ y ∈ st, x.2 + ((h * Q : ℕ) : ZMod p) ≠ y.2 + ((h' * Q : ℕ) : ZMod p)) :
    ((DP p Q h h' st).map Prod.snd).Nodup := by
  unfold DP
  rw [List.map_append, List.nodup_append]
  refine ⟨Zq271 st id _ hnd, Zq271 st (fun b => !b) _ hnd, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := ha
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hb
  exact hd x hx y hy

end W2P

namespace W2P
open Finset

lemma Zq307 (p : ℕ) [Fact p.Prime] (Q h : ℕ) (hQ : ¬ p ∣ Q) (a b : ZMod p) :
    ∑ h' ∈ range p, (if a + ((h * Q : ℕ) : ZMod p) = b + ((h' * Q : ℕ) : ZMod p) then (1 : ℝ) else 0) ≤ 1 := by
  rw [sum_boole]
  have : (filter (fun h' => a + ((h * Q : ℕ) : ZMod p) = b + ((h' * Q : ℕ) : ZMod p)) (range p)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [mem_filter, mem_range] at hx hy
    have hQ0 : (Q : ZMod p) ≠ 0 := by
      intro h0; exact hQ ((ZMod.natCast_eq_zero_iff Q p).mp h0)
    have h1 : ((x : ℕ) : ZMod p) * Q = ((y : ℕ) : ZMod p) * Q := by
      have := hx.2.symm.trans hy.2
      push_cast at this
      linear_combination this
    have h2 := mul_right_cancel₀ hQ0 h1
    have := (ZMod.natCast_eq_natCast_iff' x y p).mp h2
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at this
  exact_mod_cast this

lemma Zq306 (p : ℕ) [Fact p.Prime] (Q : ℕ) (hQ : ¬ p ∣ Q) (st : StP p)
    (hnd : (st.map Prod.snd).Nodup) :
    ∑ h ∈ range p, ∑ h' ∈ range p, badP (DP p Q h h' st) ≤ p * (st.length : ℝ) ^ 2 := by
  have step : ∀ h : ℕ, ∑ h' ∈ range p, badP (DP p Q h h' st) ≤ (st.length : ℝ) ^ 2 := by
    intro h
    have pt : ∀ h' : ℕ, badP (DP p Q h h' st) ≤ ∑ i : Fin st.length, ∑ j : Fin st.length,
        (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
          then (1 : ℝ) else 0) := by
      intro h'
      by_cases hn : ((DP p Q h h' st).map Prod.snd).Nodup
      · have : badP (DP p Q h h' st) = 0 := by unfold badP; simp [hn]
        rw [this]
        exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split_ifs <;> norm_num
      · have : badP (DP p Q h h' st) = 1 := by unfold badP; simp [hn]
        rw [this]
        have hex : ∃ x ∈ st, ∃ y ∈ st, x.2 + ((h * Q : ℕ) : ZMod p) = y.2 + ((h' * Q : ℕ) : ZMod p) := by
          by_contra hcon
          push Not at hcon
          exact hn (nodup_DP Q h h' st hnd hcon)
        obtain ⟨x, hx, y, hy, hxy⟩ := hex
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hy
        calc (1 : ℝ) = (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
              then (1 : ℝ) else 0) := by rw [if_pos hxy]
          _ ≤ ∑ j : Fin st.length, (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
              then (1 : ℝ) else 0) :=
            single_le_sum (f := fun j : Fin st.length => (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
              then (1 : ℝ) else 0)) (fun j _ => by split_ifs <;> norm_num) (mem_univ j)
          _ ≤ _ :=
            single_le_sum (f := fun i : Fin st.length => ∑ j : Fin st.length, (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
              then (1 : ℝ) else 0)) (fun i _ => sum_nonneg fun j _ => by split_ifs <;> norm_num) (mem_univ i)
    calc ∑ h' ∈ range p, badP (DP p Q h h' st) ≤ ∑ h' ∈ range p, ∑ i : Fin st.length, ∑ j : Fin st.length,
        (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
          then (1 : ℝ) else 0) := sum_le_sum fun h' _ => pt h'
      _ = ∑ i : Fin st.length, ∑ j : Fin st.length, ∑ h' ∈ range p,
        (if (st.get i).2 + ((h * Q : ℕ) : ZMod p) = (st.get j).2 + ((h' * Q : ℕ) : ZMod p)
          then (1 : ℝ) else 0) := by
        rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
      _ ≤ ∑ i : Fin st.length, ∑ j : Fin st.length, (1 : ℝ) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => Zq307 p Q h hQ _ _
      _ = (st.length : ℝ) ^ 2 := by simp [sq]
  calc ∑ h ∈ range p, ∑ h' ∈ range p, badP (DP p Q h h' st) ≤ ∑ h ∈ range p, (st.length : ℝ) ^ 2 :=
        sum_le_sum fun h _ => step h
    _ = p * (st.length : ℝ) ^ 2 := by simp

lemma Zq323 {p : ℕ} (st : StP p) : badP st ≤ 1 := by unfold badP; split_ifs <;> norm_num

end W2P

namespace W2P
open Finset

lemma Zq255 (p : ℕ) (hp : 0 < p) (Φ : StP p → ℝ) (hΦ : ∀ st, Φ st ≤ 1) (L : List ℕ) (st : StP p) :
    Zq18 p Φ L st ≤ 1 := by
  have := Zq176 p (fun _ => True) (fun _ _ _ _ _ => trivial) Φ (fun _ => 1) (fun st _ => hΦ st) L st trivial
  rwa [Zq209 p hp] at this

lemma Zq301 (p : ℕ) [Fact p.Prime] : ∀ (L : List ℕ) (st : StP p), (∀ Q ∈ L, ¬ p ∣ Q) →
    Zq18 p badP L st ≤ badP st + (st.length : ℝ) ^ 2 * (4 ^ L.length - 1) / (3 * p) := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  intro L
  induction L with
  | nil => intro st _; simp [Zq18]
  | cons Q L ih =>
    intro st hQ
    have hQ' : ∀ Q' ∈ L, ¬ p ∣ Q' := fun Q' h => hQ Q' (by simp [h])
    have hpos : (0 : ℝ) ≤ (st.length : ℝ) ^ 2 * (4 ^ (Q :: L).length - 1) / (3 * p) := by
      have : (1 : ℝ) ≤ 4 ^ (Q :: L).length := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) ≤ 4 ^ (Q :: L).length - 1 := by linarith
      positivity
    by_cases hnd : (st.map Prod.snd).Nodup
    · have hb0 : badP st = 0 := by unfold badP; simp [hnd]
      rw [hb0, zero_add]
      simp only [Zq18]
      set n : ℝ := (st.length : ℝ)
      have h1 : ∀ h h' : ℕ, Zq18 p badP L (DP p Q h h' st) ≤
          badP (DP p Q h h' st) + (2 * n) ^ 2 * (4 ^ L.length - 1) / (3 * p) := by
        intro h h'
        have := ih (DP p Q h h' st) hQ'
        rw [Zq310] at this
        simpa [n] using this
      have h2 := Zq306 p Q (hQ Q (by simp)) st hnd
      calc 1 / (p : ℝ) ^ 2 * ∑ h ∈ range p, ∑ h' ∈ range p, Zq18 p badP L (DP p Q h h' st)
          ≤ 1 / (p : ℝ) ^ 2 * ∑ h ∈ range p, ∑ h' ∈ range p,
            (badP (DP p Q h h' st) + (2 * n) ^ 2 * (4 ^ L.length - 1) / (3 * p)) := by
            gcongr with h _ h' _; exact h1 h h'
        _ = 1 / (p : ℝ) ^ 2 * (∑ h ∈ range p, ∑ h' ∈ range p, badP (DP p Q h h' st))
            + (2 * n) ^ 2 * (4 ^ L.length - 1) / (3 * p) := by
            simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
            field_simp
        _ ≤ 1 / (p : ℝ) ^ 2 * (p * n ^ 2) + (2 * n) ^ 2 * (4 ^ L.length - 1) / (3 * p) := by
            gcongr
        _ = _ := by
            simp only [List.length_cons, pow_succ]
            field_simp
            ring
    · have hb1 : badP st = 1 := by unfold badP; simp [hnd]
      rw [hb1]
      have : Zq18 p badP (Q :: L) st ≤ 1 :=
        Zq255 p hp0 badP (fun st => Zq323 st) _ st
      linarith

theorem Zq343 (hW1 : Zq124) (p : ℕ) [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (L : List ℕ) (hL : ∀ Q ∈ L, ¬ p ∣ Q) :
    Zq18 p (fun st => ‖Cp p χ st‖ / p) L [(true, (0 : ZMod p))] ≤
      2 ^ L.length / Real.sqrt p + 4 ^ L.length / p := by
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := by exact_mod_cast hp0
  have hT : HasTrue [(true, (0 : ZMod p))] := ⟨(true, 0), by simp, rfl⟩
  have step1 := Zq176 p HasTrue (fun st Q h h' => Zq334 p Q h h' st)
    (fun st => ‖Cp p χ st‖ / p) (fun st => (1 / Real.sqrt p) * st.length + badP st)
    (fun st hst => by
      have := Zq269 hW1 p χ hχ st hst
      simpa [div_eq_inv_mul, mul_comm] using this) L _ hT
  rw [Zq295, Zq293 p hp0] at step1
  have step2 := Zq301 p L [(true, (0 : ZMod p))] hL
  have hb : badP [(true, (0 : ZMod p))] = 0 := by unfold badP; simp
  rw [hb] at step2
  simp only [List.length_singleton, Nat.cast_one, one_pow, one_mul, zero_add] at step1 step2
  have h4 : (4 : ℝ) ^ L.length - 1 ≤ 4 ^ L.length := by linarith
  have h5 : ((4 : ℝ) ^ L.length - 1) / (3 * p) ≤ 4 ^ L.length / p := by
    rw [div_le_div_iff₀ (by positivity) hp]
    have : (0 : ℝ) ≤ 4 ^ L.length := by positivity
    nlinarith
  calc _ ≤ _ := step1
    _ ≤ 1 / Real.sqrt p * 2 ^ L.length + ((4 : ℝ) ^ L.length - 1) / (3 * p) := by linarith
    _ ≤ _ := by
      rw [one_div, inv_mul_eq_div]; linarith

end W2P

namespace W2P
open Finset

lemma Zq290 (Φ Ψ : St → ℝ) (h : ∀ st, Φ st ≤ Ψ st) :
    ∀ (L : List (ℕ × ℕ)) (st : St), finalAvg Φ L st ≤ finalAvg Ψ L st := by
  intro L
  induction L with
  | nil => intro st; exact h st
  | cons l L ih =>
    obtain ⟨Q, H⟩ := l
    intro st
    simp only [finalAvg]
    gcongr with h1 _ h2 _
    exact ih _

lemma Zq231 (c : ℝ) (Ψ : St → ℝ) :
    ∀ (L : List (ℕ × ℕ)), (∀ l ∈ L, 0 < l.2) → ∀ st : St,
    finalAvg (fun st => c + Ψ st) L st = c + finalAvg Ψ L st := by
  intro L
  induction L with
  | nil => intro _ st; simp [finalAvg]
  | cons l L ih =>
    obtain ⟨Q, H⟩ := l
    intro hH st
    have hHp : (0 : ℝ) < H := by exact_mod_cast hH (Q, H) (by simp)
    have hL : ∀ l ∈ L, 0 < l.2 := fun l hl => hH l (by simp [hl])
    simp only [finalAvg, ih hL, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp

lemma Zq249 (p : ℕ) (hp : 0 < p) (Φ : StP p → ℝ) (hΦ : ∀ st, 0 ≤ Φ st) (L : List ℕ) (st : StP p) :
    0 ≤ Zq18 p Φ L st := by
  have := Zq176 p (fun _ => True) (fun _ _ _ _ _ => trivial) (fun _ => 0) Φ (fun st _ => hΦ st) L st trivial
  rwa [Zq209 p hp] at this

lemma Zq291 (p k : ℕ) (hp : 4 ^ (2 * k + 2) ≤ p) :
    2 ^ k / Real.sqrt p + 4 ^ k / (p : ℝ) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hp1 : (1 : ℝ) ≤ p := by
    have : 1 ≤ 4 ^ (2 * k + 2) := Nat.one_le_pow _ _ (by norm_num)
    exact_mod_cast this.trans hp
  have hp0 : (0 : ℝ) < p := by linarith
  set q : ℝ := (p : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hp0 _
  have hq4 : q ^ 4 = p := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hneg : (p : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / q := by
    rw [Real.rpow_neg hp0.le, hq, one_div]
    simp [one_div]
  rw [hneg]
  have hsq : Real.sqrt p = q ^ 2 := by
    rw [← hq4, show q ^ 4 = (q ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hk : (2 : ℝ) ^ (k + 1) ≤ q := by
    have h1 : ((2 : ℝ) ^ (k + 1)) ^ 4 ≤ q ^ 4 := by
      rw [hq4, ← pow_mul]
      have : ((4 ^ (2 * k + 2) : ℕ) : ℝ) ≤ p := by exact_mod_cast hp
      push_cast at this
      calc ((2 : ℝ) ^ ((k + 1) * 4)) = 4 ^ (2 * k + 2) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
        _ ≤ p := this
    exact le_of_pow_le_pow_left₀ (by norm_num) hq0.le h1
  have hq1 : 1 ≤ q := le_trans (one_le_pow₀ (by norm_num)) hk
  rw [hsq, ← hq4]
  have e1 : (2 : ℝ) ^ k = 2 ^ (k + 1) / 2 := by rw [pow_succ]; ring
  have e2 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2k : (2 : ℝ) ^ k ≤ q / 2 := by rw [e1]; linarith
  have h2k0 : (0 : ℝ) ≤ 2 ^ k := by positivity
  calc (2 : ℝ) ^ k / q ^ 2 + 4 ^ k / q ^ 4 ≤ (q / 2) / q ^ 2 + ((q / 2) ^ 2) / q ^ 4 := by
        rw [e2]; gcongr
    _ ≤ 1 / q := by
        have : (q / 2) / q ^ 2 = 1 / (2 * q) := by field_simp
        have h3 : ((q / 2) ^ 2) / q ^ 4 = 1 / (4 * q ^ 2) := by field_simp; ring
        rw [this, h3]
        rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hq0]
        nlinarith [mul_pos hq0 hq0]

end W2P

namespace W2P
open Finset

lemma Zq193 (p : ℕ) (hp : p.Prime) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (h : p ∉ T) :
    ¬ p ∣ ∏ q ∈ T, q := by
  intro hd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hp.prime _).mp hd
  have := (Nat.prime_dvd_prime_iff_eq hp (hT q hq)).mp hpq
  exact h (this ▸ hq)

lemma Zq328 {L : List (Finset ℕ × ℕ)} {l : Finset ℕ × ℕ} (hl : l ∈ L) : l.1 ⊆ unionT L := by
  induction L with
  | nil => simp at hl
  | cons l' L ih =>
    simp only [unionT]
    rcases List.mem_cons.mp hl with rfl | h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

lemma Zq305 {L : List (Finset ℕ × ℕ)} {X : Finset ℕ} (h : layersOK L X) : ∀ l ∈ L, 0 < l.2 := by
  induction L generalizing X with
  | nil => simp
  | cons l L ih =>
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | h'
    · exact h.2.1
    · exact ih h.2.2 l' h'

lemma Zq308 {L : List (Finset ℕ × ℕ)} {X : Finset ℕ} (h : layersOK L X) : ∀ l ∈ L, l.1 ⊆ X := by
  induction L generalizing X with
  | nil => simp
  | cons l L ih =>
    intro l' hl'
    rcases List.mem_cons.mp hl' with rfl | h'
    · exact h.1
    · exact (ih h.2.2 l' h').trans sdiff_subset

theorem core (hW1 : Zq124) (lc : ∀ p : ℕ, MulChar (ZMod p) ℂ) (S0 : Finset ℕ)
    (hS0 : ∀ p ∈ S0, p.Prime) (L : List (Finset ℕ × ℕ)) (hL : layersOK L S0)
    (hlc : ∀ p ∈ S0 \ unionT L, lc p ≠ 1)
    (hbig : ∀ p ∈ S0 \ unionT L, 4 ^ (2 * L.length + 2) ≤ p)
    (hH : ∀ l ∈ L, ∏ p ∈ S0 \ unionT L, p ∣ l.2)
    (a : ℤ) (N : ℕ) (hN : 0 < N) (a0 : ℝ) (ha0 : 0 ≤ a0)
    (hQ : ∀ l ∈ L, (l.2 : ℝ) * (∏ p ∈ l.1, p : ℕ) / N ≤ a0) :
    Z (psiX lc S0) a N [(true, 0)] ≤ gfun a0 L.length
      (((∏ p ∈ S0 \ unionT L, p : ℕ) : ℝ) / N + ((∏ p ∈ S0 \ unionT L, p : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
  set s := S0 \ unionT L with hs
  have hsP : ∀ p ∈ s, p.Prime := fun p hp => hS0 p (mem_sdiff.mp hp).1
  set r : ℕ := ∏ p ∈ s, p with hr
  have hrpos : 0 < r := Finset.prod_pos fun p hp => (hsP p hp).pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hFact := Zq246 lc L S0 hL
  have hLpos := Zq305 hL

  have h1 := Zq281 a N hN a0 ha0 (L.map layerQ) _ _ hFact (by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact hQ l' hl') [(true, 0)]
  rw [List.length_map] at h1
  refine h1.trans (Zq341 _ ?_)

  have hpt : ∀ st : St, Z (psiX lc s) a N st ≤ (r : ℝ) / N + ∏ p ∈ s, (‖Cp p (lc p) (stP p st)‖ / p) := by
    intro st
    have := Zq338 (psiX lc s) (Zq216 lc s) r hrpos (psiX_per lc s) a N hN st
    refine this.trans ?_
    rw [hr, Zq245 lc s hsP st, norm_prod, prod_div_distrib]
    simp
  have hmono := Zq290 _ _ hpt (L.map layerQ) [(true, 0)]
  have hLpos' : ∀ l ∈ L.map layerQ, 0 < l.2 := by
    intro l hl; obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl; exact hLpos l' hl'
  rw [Zq231 _ _ _ hLpos'] at hmono
  have hprod := Zq297 s hsP (fun p st => ‖Cp p (lc p) st‖ / p) (L.map layerQ)
    (fun l hl => by
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact ⟨hLpos l' hl', hH l' hl'⟩) [(true, 0)]
  rw [hprod] at hmono
  have hloc : ∏ p ∈ s, Zq18 p (fun st => ‖Cp p (lc p) st‖ / p) ((L.map layerQ).map Prod.fst)
      (stP p [(true, 0)]) ≤ ∏ p ∈ s, (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
    apply prod_le_prod
    · intro p hp
      haveI : Fact p.Prime := ⟨hsP p hp⟩
      exact Zq249 p (hsP p hp).pos _ (fun st => by positivity) _ _
    · intro p hp
      haveI : Fact p.Prime := ⟨hsP p hp⟩
      have hp' := Zq343 hW1 p (lc p) (hlc p hp) ((L.map layerQ).map Prod.fst) (by
        intro Q hQ'
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hQ'
        obtain ⟨l'', hl'', rfl⟩ := List.mem_map.mp hl'
        have hpl : p ∉ l''.1 := by
          intro hmem
          have := Zq328 hl'' hmem
          exact (mem_sdiff.mp hp).2 this
        have hTp : ∀ q ∈ l''.1, q.Prime := fun q hq => hS0 q (Zq308 hL l'' hl'' hq)
        exact Zq193 p (hsP p hp) l''.1 hTp hpl)
      have : (stP p [(true, (0 : ℤ))]) = [(true, (0 : ZMod p))] := by simp [stP]
      rw [this]
      refine hp'.trans ?_
      simp only [List.length_map]
      exact Zq291 p L.length (hbig p hp)
  have hrp : ∏ p ∈ s, (p : ℝ) ^ (-(1 / 4 : ℝ)) = (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [hr]; push_cast
    rw [Real.finsetProd_rpow]
    intro p hp; positivity
  rw [hrp] at hloc
  linarith

end W2P

namespace W2P
open Finset

noncomputable def Phi (q p : ℕ) (hp : p ∣ q) (hc : Nat.Coprime p (q / p)) :
    ZMod q ≃+* ZMod p × ZMod (q / p) :=
  (ZMod.ringEquivCongr (Nat.mul_div_cancel' hp).symm).trans (ZMod.chineseRemainder hc)

lemma Zq272 (q p : ℕ) (hp : p ∣ q) (hc : Nat.Coprime p (q / p)) (n : ℤ) :
    Phi q p hp hc (n : ZMod q) = ((n : ZMod p), (n : ZMod (q / p))) := by
  rw [map_intCast]
  ext <;> simp

noncomputable def locChar (q : ℕ) (χ : MulChar (ZMod q) ℂ) (p : ℕ) : MulChar (ZMod p) ℂ :=
  if h : p ∣ q ∧ Nat.Coprime p (q / p) then
    { toFun := fun x => χ ((Phi q p h.1 h.2).symm (x, 1))
      map_one' := by
        show χ ((Phi q p h.1 h.2).symm ((1 : ZMod p), (1 : ZMod (q / p)))) = 1
        rw [show ((1 : ZMod p), (1 : ZMod (q / p))) = 1 from rfl, map_one, map_one]
      map_mul' := by
        intro x y
        have : ((Phi q p h.1 h.2).symm (x * y, 1)) =
            (Phi q p h.1 h.2).symm (x, 1) * (Phi q p h.1 h.2).symm (y, 1) := by
          rw [← map_mul]; simp
        simp only [this, map_mul]
      map_nonunit' := by
        intro x hx
        apply χ.map_nonunit
        intro hu
        apply hx
        have := hu.map (Phi q p h.1 h.2)
        simp only [RingEquiv.apply_symm_apply] at this
        exact (Prod.isUnit_iff.mp this).1 }
  else 1

lemma Zq239 (q : ℕ) (χ : MulChar (ZMod q) ℂ) (p : ℕ) (h : p ∣ q ∧ Nat.Coprime p (q / p))
    (x : ZMod p) : locChar q χ p x = χ ((Phi q p h.1 h.2).symm (x, 1)) := by
  unfold locChar; rw [dif_pos h]; rfl

lemma Zq283 (q : ℕ) (hq : q ≠ 0) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (p : ℕ)
    (hp : p.Prime) (h : p ∣ q ∧ Nat.Coprime p (q / p)) : locChar q χ p ≠ 1 := by
  intro h1
  haveI : NeZero q := ⟨hq⟩
  have hd : q / p ∣ q := Nat.div_dvd_of_dvd h.1
  have hft : χ.FactorsThrough (q / p) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (n := q) (u : ZMod q)
    have hPhi := Zq272 q p h.1 h.2 m
    rw [hm] at hPhi
    have h2 : (m : ZMod (q / p)) = 1 := by
      have := congrArg (ZMod.castHom hd (ZMod (q / p))) hm
      have hu' : ZMod.castHom hd (ZMod (q / p)) (u : ZMod q) = 1 := by
        have := congrArg (fun v : (ZMod (q / p))ˣ => (v : ZMod (q / p))) hu
        simpa [ZMod.unitsMap] using this
      rw [hu'] at this
      simpa using this
    have hu2 : Phi q p h.1 h.2 (u : ZMod q) = ((m : ZMod p), 1) := by
      rw [hPhi, h2]
    have hunit : IsUnit (m : ZMod p) := by
      have := (u.isUnit).map (Phi q p h.1 h.2)
      rw [hu2] at this
      exact (Prod.isUnit_iff.mp this).1
    have : (u : ZMod q) = (Phi q p h.1 h.2).symm ((m : ZMod p), 1) := by
      rw [← hu2]; simp
    apply Units.ext
    simp only [MulChar.coe_toUnitHom, Units.val_one]
    rw [this, ← Zq239 q χ p h, h1, MulChar.one_apply hunit]
  have hle : χ.conductor ≤ q / p := Nat.sInf_le hft
  rw [hχ] at hle
  have hp2 := hp.two_le
  have : q / p < q := Nat.div_lt_self (Nat.pos_of_ne_zero hq) hp.one_lt
  omega

end W2P

namespace W2P
open Finset

lemma Zq222 (q : ℕ) (hq : Squarefree q) (p : ℕ) (hp : p ∈ q.primeFactors) :
    p ∣ q ∧ Nat.Coprime p (q / p) := by
  have hd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  refine ⟨hd, ?_⟩
  apply Nat.coprime_of_squarefree_mul
  rwa [Nat.mul_div_cancel' hd]

lemma Zq309 (q : ℕ) (hq : Squarefree q) (hq0 : q ≠ 0) (χ : MulChar (ZMod q) ℂ) (n : ℤ) :
    χ (n : ZMod q) = ∏ p ∈ q.primeFactors, locChar q χ p (n : ZMod p) := by
  classical
  set P := q.primeFactors with hP
  let y : ℕ → ZMod q := fun p =>
    if h : p ∣ q ∧ Nat.Coprime p (q / p) then (Phi q p h.1 h.2).symm ((n : ZMod p), 1) else 1
  have hy : ∀ p ∈ P, locChar q χ p (n : ZMod p) = χ (y p) := by
    intro p hp
    have h := Zq222 q hq p hp
    rw [Zq239 q χ p h]
    simp only [y, dif_pos h]
  have hm : ∀ p, ∃ m : ℤ, (m : ZMod q) = y p := fun p => ZMod.intCast_surjective _
  choose m hm using hm
  have hmP : ∀ p ∈ P, (m p : ZMod p) = (n : ZMod p) ∧ (m p : ZMod (q / p)) = 1 := by
    intro p hp
    have h := Zq222 q hq p hp
    have e := Zq272 q p h.1 h.2 (m p)
    rw [hm p] at e
    simp only [y, dif_pos h, RingEquiv.apply_symm_apply] at e
    exact ⟨(Prod.ext_iff.mp e).1.symm, (Prod.ext_iff.mp e).2.symm⟩
  have key : (n : ZMod q) = ((∏ p ∈ P, m p : ℤ) : ZMod q) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hqP : ∏ p ∈ P, p = q := Nat.prod_primeFactors_of_squarefree hq
    have hdiv : ∀ p0 ∈ P, p0 ∣ (((∏ p ∈ P, m p : ℤ) - n).natAbs) := by
      intro p0 hp0
      have hp0p : p0.Prime := Nat.prime_of_mem_primeFactors hp0
      have heq : (n : ZMod p0) = ((∏ p ∈ P, m p : ℤ) : ZMod p0) := by
        push_cast
        rw [← Finset.mul_prod_erase P (fun p => (m p : ZMod p0)) hp0, (hmP p0 hp0).1]
        rw [Finset.prod_eq_one, mul_one]
        intro p hp
        have hpP := (Finset.mem_erase.mp hp)
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpP.2
        have h := Zq222 q hq p hpP.2
        have hp0q : p0 ∣ q / p := by
          have : p0 ∣ p * (q / p) := by rw [Nat.mul_div_cancel' h.1]; exact Nat.dvd_of_mem_primeFactors hp0
          rcases (Nat.Prime.dvd_mul hp0p).mp this with h1 | h1
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp0p hpp).mp h1).symm hpP.1
          · exact h1
        have h1 := (hmP p hpP.2).2
        have h2 : (((m p : ℤ)) : ZMod (q / p)) = ((1 : ℤ) : ZMod (q / p)) := by simpa using h1
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
        have h3 : (p0 : ℤ) ∣ 1 - m p := (Int.natCast_dvd_natCast.mpr hp0q).trans h2
        have := (ZMod.intCast_eq_intCast_iff_dvd_sub (m p) 1 p0).mpr h3
        simpa using this
      exact Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub n _ p0).mp heq)
    have := Finset.prod_primes_dvd (((∏ p ∈ P, m p : ℤ) - n).natAbs) (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hdiv
    rw [hqP] at this
    exact Int.natCast_dvd.mpr this
  rw [key, show ((∏ p ∈ P, m p : ℤ) : ZMod q) = ∏ p ∈ P, (m p : ZMod q) by push_cast; rfl, map_prod]
  apply prod_congr rfl
  intro p hp
  rw [hy p hp, hm p]

end W2P

namespace W2P

theorem Zq303 (q : ℕ) (hq : Squarefree q) (hq1 : 1 < q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ∃ lc : ∀ p : ℕ, MulChar (ZMod p) ℂ,
      (∀ n : ℤ, χ (n : ZMod q) = psiX lc q.primeFactors n) ∧
      ∀ p ∈ q.primeFactors, lc p ≠ 1 := by
  refine ⟨locChar q χ, fun n => Zq309 q hq (by omega) χ n, ?_⟩
  intro p hp
  exact Zq283 q (by omega) χ hχ p (Nat.prime_of_mem_primeFactors hp) (Zq222 q hq p hp)

end W2P

namespace W2P
open Finset

lemma Zq208 (X : Finset ℕ) (P T : ℝ) (hX : ∀ p ∈ X, 0 < p ∧ (p : ℝ) ≤ P) (hP : 0 < P)
    (hT1 : 1 ≤ T) (hT : T < ((∏ p ∈ X, p : ℕ) : ℝ)) :
    ∃ Y ⊆ X, T / P < ((∏ p ∈ Y, p : ℕ) : ℝ) ∧ ((∏ p ∈ Y, p : ℕ) : ℝ) ≤ T := by
  classical
  set C := X.powerset.filter (fun Y => ((∏ p ∈ Y, p : ℕ) : ℝ) ≤ T) with hC
  have hne : C.Nonempty := ⟨∅, by simp [hC, hT1]⟩
  obtain ⟨Y, hYC, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [hC, mem_filter, mem_powerset] at hYC
  refine ⟨Y, hYC.1, ?_, hYC.2⟩
  have hYX : Y ≠ X := by
    rintro rfl; linarith [hYC.2]
  obtain ⟨x, hxX, hxY⟩ : ∃ x ∈ X, x ∉ Y := by
    by_contra hcon
    push Not at hcon
    exact hYX (Finset.Subset.antisymm hYC.1 hcon)
  have hnot : ¬ (((∏ p ∈ insert x Y, p : ℕ) : ℝ) ≤ T) := by
    intro hle
    have : insert x Y ∈ C := by
      simp only [hC, mem_filter, mem_powerset]
      exact ⟨insert_subset hxX hYC.1, hle⟩
    have := hmax _ this
    rw [card_insert_of_notMem hxY] at this
    omega
  rw [prod_insert hxY] at hnot
  push Not at hnot
  rw [Nat.cast_mul] at hnot
  obtain ⟨hx0, hxP⟩ := hX x hxX
  have hx0' : (0 : ℝ) < x := by exact_mod_cast hx0
  rw [div_lt_iff₀ hP]
  have hprodnn : (0 : ℝ) ≤ ((∏ p ∈ Y, p : ℕ) : ℝ) := Nat.cast_nonneg _
  calc T < (x : ℝ) * ((∏ p ∈ Y, p : ℕ) : ℝ) := hnot
    _ ≤ P * ((∏ p ∈ Y, p : ℕ) : ℝ) := by gcongr
    _ = _ := by ring

theorem Zq259 (P T : ℝ) (hP : 0 < P) (hT1 : 1 ≤ T) (hPT : 1 < T / P) :
    ∀ (m : ℕ) (X : Finset ℕ), 1 ≤ m → (∀ p ∈ X, 0 < p ∧ (p : ℝ) ≤ P) →
    ((∏ p ∈ X, p : ℕ) : ℝ) ≤ T * (T / P) ^ (m - 1) →
    ∃ Ls : List (Finset ℕ), Ls.length ≤ m ∧ Ls.Pairwise Disjoint ∧ (∀ t ∈ Ls, t ⊆ X) ∧
      Ls.foldr (· ∪ ·) ∅ = X ∧ (∀ t ∈ Ls, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T) := by
  intro m
  induction m with
  | zero => intro X h; omega
  | succ m ih =>
    intro X _ hX hprod
    by_cases hle : ((∏ p ∈ X, p : ℕ) : ℝ) ≤ T
    · refine ⟨[X], by simp, by simp, by simp, by simp, by simpa using hle⟩
    · push Not at hle
      obtain ⟨Y, hYX, hY1, hY2⟩ := Zq208 X P T hX hP hT1 hle
      have hYpos : (0 : ℝ) < ((∏ p ∈ Y, p : ℕ) : ℝ) := by linarith [div_pos (by linarith : (0 : ℝ) < T) hP]
      have hm : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        rw [show 0 + 1 - 1 = 0 from rfl, pow_zero, mul_one] at hprod
        linarith
      have hsplit : ((∏ p ∈ X \ Y, p : ℕ) : ℝ) * ((∏ p ∈ Y, p : ℕ) : ℝ) = ((∏ p ∈ X, p : ℕ) : ℝ) := by
        rw [← Nat.cast_mul, Finset.prod_sdiff hYX]
      have hrest : ((∏ p ∈ X \ Y, p : ℕ) : ℝ) ≤ T * (T / P) ^ (m - 1) := by
        have hTP : 0 < T / P := by linarith
        have h1 : ((∏ p ∈ X \ Y, p : ℕ) : ℝ) * (T / P) ≤ T * (T / P) ^ (m + 1 - 1) := by
          calc ((∏ p ∈ X \ Y, p : ℕ) : ℝ) * (T / P) ≤ ((∏ p ∈ X \ Y, p : ℕ) : ℝ) * ((∏ p ∈ Y, p : ℕ) : ℝ) := by
                gcongr
            _ ≤ _ := by rw [hsplit]; exact hprod
        have h2 : T * (T / P) ^ (m + 1 - 1) = T * (T / P) ^ (m - 1) * (T / P) := by
          rw [Nat.add_sub_cancel]
          obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
          simp; ring
        rw [h2] at h1
        exact le_of_mul_le_mul_right h1 hTP
      obtain ⟨Ls, hlen, hpw, hsub, hun, hbd⟩ := ih (X \ Y) hm
        (fun p hp => hX p (sdiff_subset hp)) hrest
      refine ⟨Y :: Ls, by simp; omega, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hpw⟩
        intro t ht
        exact Finset.disjoint_of_subset_right (hsub t ht) Finset.disjoint_sdiff
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact hYX
        · exact (hsub t h).trans sdiff_subset
      · simp only [List.foldr_cons, hun]
        exact Finset.union_sdiff_of_subset hYX
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact hY2
        · exact hbd t h

end W2P

namespace W2P
open Finset

lemma gfun_le (a0 ε x : ℝ) (hε : 0 < ε) (h0 : 0 ≤ a0) (ha : a0 ≤ ε) (hε1 : ε ≤ 1) (hx : x ≤ ε) :
    ∀ k : ℕ, gfun a0 k x ≤ ((k : ℝ) + 1) * ε ^ ((1 / 2 : ℝ) ^ k) := by
  intro k
  induction k with
  | zero => simpa [gfun] using hx
  | succ k ih =>
    simp only [gfun]
    set c : ℝ := (1 / 2 : ℝ) ^ k with hc
    have hc0 : 0 < c := by positivity
    have hc1 : c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc' : (1 / 2 : ℝ) ^ (k + 1) = c / 2 := by rw [pow_succ, ← hc]; ring
    rw [hc']
    have hsq : Real.sqrt (gfun a0 k x) ≤ Real.sqrt (((k : ℝ) + 1) * ε ^ c) := Real.sqrt_le_sqrt ih
    have e1 : Real.sqrt (((k : ℝ) + 1) * ε ^ c) = Real.sqrt ((k : ℝ) + 1) * ε ^ (c / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ε ^ c), ← Real.rpow_mul hε.le]
      congr 2
    have hs1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    have hp : 0 < ε ^ (c / 2) := Real.rpow_pos_of_pos hε _
    have hεle : ε ≤ ε ^ (c / 2) := by
      have : ε ^ (1 : ℝ) ≤ ε ^ (c / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
      simpa using this
    calc a0 + Real.sqrt (gfun a0 k x) ≤ ε + Real.sqrt ((k : ℝ) + 1) * ε ^ (c / 2) := by
          rw [← e1]; linarith
      _ ≤ ε ^ (c / 2) + ((k : ℝ) + 1) * ε ^ (c / 2) := by gcongr
      _ = (((k + 1 : ℕ) : ℝ) + 1) * ε ^ (c / 2) := by push_cast; ring

lemma Zq352 (u : ℝ) (k : ℕ) :
    (2 * Real.exp (-u / 24)) ^ ((1 / 2 : ℝ) ^ k) ≤ 2 * Real.exp (-u / (24 * 2 ^ k)) := by
  have hc0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hc1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
  have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) ≤ 2 ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
  rw [Real.rpow_one] at h2
  have : -u / 24 * (1 / 2 : ℝ) ^ k = -u / (24 * 2 ^ k) := by
    rw [one_div, inv_pow]; field_simp
  rw [this]
  gcongr

end W2P

namespace W2P
open Finset

lemma select (S0 : Finset ℕ) (P u L : ℝ) (k pstar : ℕ) (hk : 1 ≤ k)
    (hS0 : ∀ p ∈ S0, p.Prime ∧ (p : ℝ) ≤ P) (hP : 1 ≤ P)
    (hu : 0 < u) (hlogP : Real.log P ≤ u / 6)
    (Hlow : Real.exp u ≤ ((∏ p ∈ S0, p : ℕ) : ℝ))
    (Hq : ((∏ p ∈ S0, p : ℕ) : ℝ) ≤ Real.exp L)
    (hCnt : L ≤ u / 2 + ((k - 1 : ℕ) : ℝ) * (u / 2 - Real.log P))
    (HC : (pstar : ℝ) * Real.log 4 < 2 / 3 * u) :
    ∃ (s : Finset ℕ) (Ls : List (Finset ℕ)), s ⊆ S0 ∧ (∀ p ∈ s, pstar ≤ p) ∧
      Real.exp (u / 3) / P < ((∏ p ∈ s, p : ℕ) : ℝ) ∧ ((∏ p ∈ s, p : ℕ) : ℝ) ≤ Real.exp (u / 3) ∧
      Ls.length ≤ k ∧ Ls.Pairwise Disjoint ∧ (∀ t ∈ Ls, t ⊆ S0) ∧
      Ls.foldr (· ∪ ·) ∅ = S0 \ s ∧ (∀ t ∈ Ls, ((∏ p ∈ t, p : ℕ) : ℝ) ≤ Real.exp (u / 2)) := by
  classical
  have hP0 : 0 < P := by linarith
  set Xl := S0.filter (fun p => pstar ≤ p) with hXl
  set Xs := S0.filter (fun p => ¬ pstar ≤ p) with hXs
  have hprod : ((∏ p ∈ S0, p : ℕ) : ℝ) = ((∏ p ∈ Xs, p : ℕ) : ℝ) * ((∏ p ∈ Xl, p : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, hXl, hXs, mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have hXs4 : ((∏ p ∈ Xs, p : ℕ) : ℝ) ≤ 4 ^ pstar := by
    have h1 : ∏ p ∈ Xs, p ≤ primorial pstar := by
      unfold primorial
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p hp
        simp only [hXs, mem_filter] at hp
        simp only [mem_filter, mem_range]
        exact ⟨by omega, (hS0 p hp.1).1⟩
      · intro p hp _
        simp only [mem_filter] at hp
        exact hp.2.one_lt.le
    have := primorial_le_4_pow pstar
    exact_mod_cast h1.trans this
  have hT3 : Real.exp (u / 3) < ((∏ p ∈ Xl, p : ℕ) : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : Real.exp u ≤ 4 ^ pstar * Real.exp (u / 3) := by
      calc Real.exp u ≤ _ := Hlow
        _ ≤ _ := by rw [hprod]; gcongr
    have h2 : u ≤ (pstar : ℝ) * Real.log 4 + u / 3 := by
      have := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at this
      exact this
    linarith
  have hXlP : ∀ p ∈ Xl, 0 < p ∧ (p : ℝ) ≤ P := by
    intro p hp
    simp only [hXl, mem_filter] at hp
    exact ⟨(hS0 p hp.1).1.pos, (hS0 p hp.1).2⟩
  obtain ⟨s, hsX, hs1, hs2⟩ := Zq208 Xl P (Real.exp (u / 3)) hXlP hP0
    (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)) hT3
  have hsS0 : s ⊆ S0 := hsX.trans (filter_subset _ _)
  have hX0 : ∀ p ∈ S0 \ s, 0 < p ∧ (p : ℝ) ≤ P := fun p hp =>
    ⟨(hS0 p (mem_sdiff.mp hp).1).1.pos, (hS0 p (mem_sdiff.mp hp).1).2⟩
  have hlogT : Real.log P < u / 2 := by linarith
  have hPT : 1 < Real.exp (u / 2) / P := by
    rw [lt_div_iff₀ hP0, one_mul]
    calc P = Real.exp (Real.log P) := (Real.exp_log hP0).symm
      _ < _ := Real.exp_lt_exp.mpr hlogT
  have hTP : Real.exp (u / 2) / P = Real.exp (u / 2 - Real.log P) := by
    rw [Real.exp_sub, Real.exp_log hP0]
  have hcnt : ((∏ p ∈ S0 \ s, p : ℕ) : ℝ) ≤ Real.exp (u / 2) * (Real.exp (u / 2) / P) ^ (k - 1) := by
    calc ((∏ p ∈ S0 \ s, p : ℕ) : ℝ) ≤ ((∏ p ∈ S0, p : ℕ) : ℝ) := by
          exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le' (sdiff_subset) (fun p hp _ => (hS0 p hp).1.one_lt.le)
      _ ≤ Real.exp L := Hq
      _ ≤ Real.exp (u / 2 + ((k - 1 : ℕ) : ℝ) * (u / 2 - Real.log P)) := Real.exp_le_exp.mpr hCnt
      _ = _ := by rw [Real.exp_add, hTP, ← Real.exp_nat_mul]
  obtain ⟨Ls, hlen, hpw, hsub, hun, hbd⟩ := Zq259 P (Real.exp (u / 2)) hP0
    (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)) hPT k (S0 \ s) hk hX0 hcnt
  exact ⟨s, Ls, hsS0, fun p hp => by have := hsX hp; simp only [hXl, mem_filter] at this; exact this.2,
    hs1, hs2, hlen, hpw, fun t ht => (hsub t ht).trans sdiff_subset, hun, hbd⟩

end W2P

namespace W2P
open Finset

lemma Zq340 (Ls : List (Finset ℕ)) (H : ℕ) :
    unionT (Ls.map fun t => (t, H)) = Ls.foldr (· ∪ ·) ∅ := by
  induction Ls with
  | nil => rfl
  | cons t Ls ih => simp [unionT, ih]

lemma Zq304 (H : ℕ) (hH : 0 < H) : ∀ (Ls : List (Finset ℕ)) (X : Finset ℕ),
    Ls.Pairwise Disjoint → (∀ t ∈ Ls, t ⊆ X) → layersOK (Ls.map fun t => (t, H)) X := by
  intro Ls
  induction Ls with
  | nil => intro X _ _; trivial
  | cons t Ls ih =>
    intro X hpw hsub
    refine ⟨hsub t (by simp), hH, ih _ (List.pairwise_cons.mp hpw).2 ?_⟩
    intro t' ht'
    intro x hx
    rw [mem_sdiff]
    refine ⟨hsub t' (by simp [ht']) hx, ?_⟩
    intro hxt
    exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hpw).1 t' ht') hxt hx

lemma sum_eq_Z (lc : ∀ p : ℕ, MulChar (ZMod p) ℂ) (q : ℕ) (χ : DirichletCharacter ℂ q)
    (X : Finset ℕ) (hχ : ∀ n : ℤ, χ (n : ZMod q) = psiX lc X n) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ =
      N * Z (psiX lc X) ((M : ℤ) + 1) N [(true, 0)] := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold Z
  rw [mul_div_cancel₀ _ hNr.ne']
  congr 1
  have e1 : ∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q) = ∑ i ∈ range N, χ (((M + 1 + i : ℕ) : ℤ) : ZMod q) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    have : M + N + 1 - (M + 1) = N := by omega
    rw [this]
    apply sum_congr rfl
    intro i _
    simp
  rw [e1]
  unfold S
  apply sum_congr rfl
  intro i _
  rw [hχ]
  simp [gprod, cj]

end W2P

namespace W2P
open Finset

theorem assembly (hW1 : Zq124) (B : ℝ) (q N M : ℕ) (hB : 1 ≤ B) (hq : Squarefree q) (hq1 : 1 < q)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ B)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hN2 : 2 ≤ N) (hNq : N ≤ q)
    (hL1 : 1 ≤ Real.log q)
    (H1 : 6 * (B * Real.log (Real.log q)) ≤ Real.log N)
    (H2 : Real.log q ≤ Real.log N / 2 + (2 * (Real.log q / Real.log N) + 1) *
        (Real.log N / 2 - B * Real.log (Real.log q)))
    (H3 : ((4 ^ (2 * (⌈2 * (Real.log q / Real.log N)⌉₊ + 2) + 2) : ℕ) : ℝ) * Real.log 4 <
        2 / 3 * Real.log N)
    (H4 : 24 * Real.log 2 ≤ Real.log N) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
      N * (2 * (((⌈2 * (Real.log q / Real.log N)⌉₊ + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-Real.log N / (24 * 2 ^ (⌈2 * (Real.log q / Real.log N)⌉₊ + 2)))) := by
  classical
  set u := Real.log N with hu
  set L := Real.log q with hL
  set k := ⌈2 * (L / u)⌉₊ + 2 with hk
  set pstar : ℕ := 4 ^ (2 * k + 2) with hpstar
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hu0 : 0 < u := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hexpu : Real.exp u = N := Real.exp_log hNpos
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hexpL : Real.exp L = q := Real.exp_log hqpos
  have huL : u ≤ L := Real.log_le_log hNpos (by exact_mod_cast hNq)
  have hB0 : 0 ≤ B := by linarith
  set P : ℝ := L ^ B with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB0
  have hP0 : 0 < P := by linarith
  have hlogP : Real.log P = B * Real.log L := by rw [hP, Real.log_rpow (by linarith)]
  have hlogP6 : Real.log P ≤ u / 6 := by rw [hlogP]; linarith
  have hD : 0 ≤ u / 2 - Real.log P := by linarith
  have hkm : (2 * (L / u) + 1) ≤ ((k - 1 : ℕ) : ℝ) := by
    have h1 : (2 * (L / u)) ≤ (⌈2 * (L / u)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : k - 1 = ⌈2 * (L / u)⌉₊ + 1 := by omega
    rw [h2]; push_cast; linarith
  have hCnt : L ≤ u / 2 + ((k - 1 : ℕ) : ℝ) * (u / 2 - Real.log P) := by
    have : (2 * (L / u) + 1) * (u / 2 - Real.log P) ≤ ((k - 1 : ℕ) : ℝ) * (u / 2 - Real.log P) :=
      mul_le_mul_of_nonneg_right hkm hD
    rw [hlogP] at this ⊢
    linarith
  have hS0 : ∀ p ∈ q.primeFactors, p.Prime ∧ (p : ℝ) ≤ P := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, hprime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)⟩
  have hprodq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hq
  obtain ⟨s, Ls, hsS0, hsbig, hs1, hs2, hlen, hpw, hsub, hun, hbd⟩ :=
    select q.primeFactors P u L k pstar (by omega) hS0 hP1 hu0 hlogP6
      (by rw [hprodq, hexpu]; exact_mod_cast hNq) (by rw [hprodq, hexpL]) hCnt H3
  obtain ⟨lc, hlc1, hlc2⟩ := Zq303 q hq hq1 χ hχ
  set S0 := q.primeFactors with hS0def
  set r : ℕ := ∏ p ∈ s, p with hr
  have hrpos : 0 < r := Finset.prod_pos fun p hp => (hS0 p (hsS0 hp)).1.pos
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  set T3 := Real.exp (u / 3) with hT3
  have hT3pos : 0 < T3 := Real.exp_pos _
  have hfl : 1 ≤ ⌊T3 / r⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hrR, one_mul]; exact hs2
  set H : ℕ := r * ⌊T3 / r⌋₊ with hH
  have hHpos : 0 < H := Nat.mul_pos hrpos (by omega)
  have hHle : (H : ℝ) ≤ T3 := by
    rw [hH]; push_cast
    calc (r : ℝ) * (⌊T3 / r⌋₊ : ℝ) ≤ r * (T3 / r) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = T3 := by field_simp
  set L' : List (Finset ℕ × ℕ) := Ls.map fun t => (t, H) with hL'
  have hlay : layersOK L' S0 := Zq304 H hHpos Ls S0 hpw hsub
  have hunL : unionT L' = S0 \ s := by rw [hL', Zq340, hun]
  have hdiff : S0 \ unionT L' = s := by rw [hunL]; exact Finset.sdiff_sdiff_eq_self hsS0
  have hlenL : L'.length = Ls.length := by simp [hL']
  set a0 : ℝ := Real.exp (-u / 6) with ha0
  have hcore := core hW1 lc S0 (fun p hp => (hS0 p hp).1) L' hlay
    (by rw [hdiff]; intro p hp; exact hlc2 p (hsS0 hp))
    (by
      rw [hdiff]; intro p hp
      have : 4 ^ (2 * L'.length + 2) ≤ pstar := by
        rw [hpstar]; apply Nat.pow_le_pow_right (by norm_num); rw [hlenL]; omega
      exact this.trans (hsbig p hp))
    (by
      rw [hdiff]; intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      exact dvd_mul_right r _)
    ((M : ℤ) + 1) N (by omega) a0 (Real.exp_pos _).le (by
      intro l hl
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
      simp only
      have h1 := hbd t ht
      have h2 : (H : ℝ) * ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T3 * Real.exp (u / 2) :=
        mul_le_mul hHle h1 (Nat.cast_nonneg _) hT3pos.le
      rw [div_le_iff₀ hNpos, ← hexpu, ha0, ← Real.exp_add]
      calc (H : ℝ) * ((∏ p ∈ t, p : ℕ) : ℝ) ≤ T3 * Real.exp (u / 2) := h2
        _ = Real.exp (u / 3 + u / 2) := by rw [hT3, Real.exp_add]
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith))
  rw [hdiff] at hcore
  set ε : ℝ := 2 * Real.exp (-u / 24) with hε
  have hε0 : 0 < ε := by positivity
  have hexp24 : Real.exp (-u / 24) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp (u / 24) := by
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    have : Real.exp (-u / 24) = (Real.exp (u / 24))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [this]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using h2
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  have ha : a0 ≤ ε := by
    rw [ha0, hε]
    have : Real.exp (-u / 6) ≤ Real.exp (-u / 24) := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-u / 24)]
  have hx1 : (r : ℝ) / N ≤ Real.exp (-u / 24) := by
    rw [div_le_iff₀ hNpos, ← hexpu, ← Real.exp_add]
    exact hs2.trans (Real.exp_le_exp.mpr (by linarith))
  have hx2 : (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ Real.exp (-u / 24) := by
    rw [Real.rpow_def_of_pos hrR]
    apply Real.exp_le_exp.mpr
    have hlogr : u / 3 - Real.log P < Real.log r := by
      have := Real.log_lt_log (by positivity) hs1
      rwa [Real.log_div (Real.exp_pos _).ne' hP0.ne', Real.log_exp] at this
    nlinarith
  have hx : (r : ℝ) / N + (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε := by rw [hε]; linarith
  have hg := gfun_le a0 ε _ hε0 (Real.exp_pos _).le ha hε1 hx L'.length
  have hlk : L'.length ≤ k := by rw [hlenL]; exact hlen
  have hmono : ε ^ ((1 / 2 : ℝ) ^ L'.length) ≤ ε ^ ((1 / 2 : ℝ) ^ k) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlk)
  have hfin : Z (psiX lc S0) ((M : ℤ) + 1) N [(true, 0)] ≤
      2 * ((k : ℝ) + 1) * Real.exp (-u / (24 * 2 ^ k)) := by
    refine hcore.trans (hg.trans ?_)
    have hb := Zq352 u k
    have hkk : ((L'.length : ℝ) + 1) ≤ (k : ℝ) + 1 := by
      have : (L'.length : ℝ) ≤ k := by exact_mod_cast hlk
      linarith
    calc ((L'.length : ℝ) + 1) * ε ^ ((1 / 2 : ℝ) ^ L'.length)
        ≤ ((k : ℝ) + 1) * ε ^ ((1 / 2 : ℝ) ^ k) := by
          apply mul_le_mul hkk hmono (Real.rpow_pos_of_pos hε0 _).le (by positivity)
      _ ≤ ((k : ℝ) + 1) * (2 * Real.exp (-u / (24 * 2 ^ k))) := by gcongr
      _ = _ := by ring
  rw [sum_eq_Z lc q χ S0 hlc1 M N]
  exact mul_le_mul_of_nonneg_left hfin hNpos.le

end W2P

namespace W2P

lemma Zq333 (B L u : ℝ) (hB : 1 ≤ B) (hL : 0 < L) (hℓ : 1 ≤ Real.log L)
    (hu1 : 20 * L / Real.log L ≤ u) (hu2 : u ≤ L)
    (K2 : (B * (Real.log L / 10 + 1) + 6 * B + 24) * Real.log L ^ 2 ≤ 20 * L) :
    6 * (B * Real.log L) ≤ u ∧
    L ≤ u / 2 + (2 * (L / u) + 1) * (u / 2 - B * Real.log L) ∧
    24 * Real.log 2 ≤ u := by
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hlam : L / u ≤ ℓ / 20 := by
    rw [div_le_iff₀ hu0]
    have : 20 * L / ℓ ≤ u := hu1
    rw [div_le_iff₀ hℓ0] at this
    nlinarith
  have hLu : L / u * u = L := by field_simp
  have key1 : ∀ c : ℝ, 0 ≤ c → c * ℓ ^ 2 ≤ 20 * L → c * ℓ ≤ u := by
    intro c hc h
    refine le_trans ?_ hu1
    rw [le_div_iff₀ hℓ0]; nlinarith
  have hK2a : 0 ≤ B * (ℓ / 10 + 1) := by positivity
  have hℓ2 : ℓ ≤ ℓ ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have := key1 (6 * B) (by positivity) (by nlinarith [sq_nonneg ℓ])
    linarith
  · have := key1 (B * (ℓ / 10 + 1)) hK2a (by nlinarith [sq_nonneg ℓ])
    have h2 : (2 * (L / u) + 1) * (B * ℓ) ≤ B * (ℓ / 10 + 1) * ℓ := by
      have : 2 * (L / u) + 1 ≤ ℓ / 10 + 1 := by linarith
      nlinarith [mul_nonneg hB0 hℓ0.le]
    nlinarith
  · have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have := key1 24 (by norm_num) (by nlinarith [sq_nonneg ℓ])
    nlinarith

end W2P

namespace W2P

lemma Zq322 (L u : ℝ) (hL : 0 < L) (hℓ : 1 ≤ Real.log L)
    (hu1 : 20 * L / Real.log L ≤ u) (hu2 : u ≤ L)
    (K3 : 91752 * L ^ (7 / 25 : ℝ) * Real.log L < 13 * L) :
    ((4 ^ (2 * (⌈2 * (L / u)⌉₊ + 2) + 2) : ℕ) : ℝ) * Real.log 4 < 2 / 3 * u := by
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hlam : L / u ≤ ℓ / 20 := by
    rw [div_le_iff₀ hu0]
    have : 20 * L / ℓ ≤ u := hu1
    rw [div_le_iff₀ hℓ0] at this
    nlinarith
  have hlam0 : 0 ≤ L / u := by positivity
  set k := ⌈2 * (L / u)⌉₊ + 2 with hk
  have hkR : (k : ℝ) ≤ ℓ / 10 + 3 := by
    have : (⌈2 * (L / u)⌉₊ : ℝ) < 2 * (L / u) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hk]; push_cast; linarith
  have hlog4a : Real.log 4 < 7 / 5 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have hlog4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL1 : 1 ≤ L := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hL.le h.le
    linarith
  have h4 : (4 : ℝ) ^ (2 * k + 2) ≤ 65536 * L ^ (7 / 25 : ℝ) := by
    have e1 : (4 : ℝ) ^ (2 * k + 2) = Real.exp (((2 * k + 2 : ℕ) : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [e1]
    have e2 : Real.exp ((ℓ / 5 + 8) * Real.log 4) = 65536 * L ^ (Real.log 4 / 5) := by
      rw [add_mul, Real.exp_add, Real.rpow_def_of_pos hL]
      have : Real.exp (8 * Real.log 4) = 65536 := by
        rw [show (8 : ℝ) * Real.log 4 = ((8 : ℕ) : ℝ) * Real.log 4 by norm_num, Real.exp_nat_mul,
          Real.exp_log (by norm_num)]; norm_num
      rw [mul_comm, this]
      congr 2; ring
    calc Real.exp (((2 * k + 2 : ℕ) : ℝ) * Real.log 4) ≤ Real.exp ((ℓ / 5 + 8) * Real.log 4) := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith
      _ = 65536 * L ^ (Real.log 4 / 5) := e2
      _ ≤ 65536 * L ^ (7 / 25 : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 (show Real.log 4 / 5 ≤ 7 / 25 by linarith)
          linarith
  rw [Nat.cast_pow]
  push_cast at h4 ⊢
  have hLc : 0 < L ^ (7 / 25 : ℝ) := Real.rpow_pos_of_pos hL _
  have hlow : 20 * L / ℓ ≤ u := hu1
  have : 91752 * L ^ (7 / 25 : ℝ) < 13 * L / ℓ := by
    rw [lt_div_iff₀ hℓ0]; exact K3
  have h5 : 13 * L / ℓ ≤ 3 / 2 * (20 * L / ℓ) * (13 / 20) * (2 / 3) * (3 / 2) := by
    have : 0 < L / ℓ := by positivity
    have e : 13 * L / ℓ = 13 * (L / ℓ) := by ring
    have e' : 20 * L / ℓ = 20 * (L / ℓ) := by ring
    rw [e, e']; nlinarith
  calc (4 : ℝ) ^ (2 * k + 2) * Real.log 4 ≤ 65536 * L ^ (7 / 25 : ℝ) * (7 / 5) := by
        gcongr
    _ < 13 * L / ℓ := by nlinarith
    _ ≤ 2 / 3 * u := by
        have e' : 20 * L / ℓ = 20 * (L / ℓ) := by ring
        have e : 13 * L / ℓ = 13 * (L / ℓ) := by ring
        rw [e]; rw [e'] at hlow
        have : 0 < L / ℓ := by positivity
        nlinarith

end W2P

namespace W2P

lemma Zq317 (L u : ℝ) (hL : 0 < L) (hℓ : 1 ≤ Real.log L)
    (hu1 : 20 * L / Real.log L ≤ u) (hu2 : u ≤ L)
    (K4 : 1968 * Real.log L ^ 2 ≤ L ^ (93 / 100 : ℝ)) :
    2 * (((⌈2 * (L / u)⌉₊ + 2 : ℕ) : ℝ) + 1) * Real.exp (-u / (24 * 2 ^ (⌈2 * (L / u)⌉₊ + 2))) ≤
      Real.exp (-((4 : ℝ) ^ (-(L / u)) / 200) * u) := by
  set ℓ := Real.log L with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hlam : L / u ≤ ℓ / 20 := by
    rw [div_le_iff₀ hu0]
    have : 20 * L / ℓ ≤ u := hu1
    rw [div_le_iff₀ hℓ0] at this
    nlinarith
  have hlam0 : 0 ≤ L / u := by positivity
  set lam := L / u with hlamdef
  set k := ⌈2 * lam⌉₊ + 2 with hk
  have hkR : (k : ℝ) ≤ 2 * lam + 3 := by
    have : (⌈2 * lam⌉₊ : ℝ) < 2 * lam + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hk]; push_cast; linarith
  have hL1 : 1 ≤ L := by
    by_contra h
    push Not at h
    have := Real.log_nonpos hL.le h.le
    linarith
  set w : ℝ := (4 : ℝ) ^ lam with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow (by norm_num) hlam0
  have hw0 : 0 < w := by linarith
  have hlog4a : Real.log 4 < 7 / 5 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have hwL : w ≤ L ^ (7 / 100 : ℝ) := by
    rw [hw, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    have hlog4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
    nlinarith
  have h2k : (2 : ℝ) ^ k ≤ 8 * w := by
    have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
    rw [this]
    calc (2 : ℝ) ^ (k : ℝ) ≤ (2 : ℝ) ^ (2 * lam + 3) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hkR
      _ = 8 * w := by
          rw [Real.rpow_add (by norm_num), hw, mul_comm]
          have : (4 : ℝ) ^ lam = (2 : ℝ) ^ (2 * lam) := by
            rw [Real.rpow_mul (by norm_num)]; norm_num
          rw [this]; norm_num
  have hθ : (4 : ℝ) ^ (-lam) / 200 = 1 / (200 * w) := by
    rw [Real.rpow_neg (by norm_num), ← hw]; field_simp
  rw [hθ]
  have hk0 : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
  have hpow0 : (0 : ℝ) < 2 ^ k := by positivity

  have hlogk : Real.log (2 * ((k : ℝ) + 1)) ≤ ℓ / 5 + 8 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * ((k : ℝ) + 1) by positivity)
    have : (k : ℝ) ≤ ℓ / 10 + 3 := by linarith
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < 2 * ((k : ℝ) + 1) by positivity)]
  have hu3 : (ℓ / 5 + 8) ≤ u / (4800 * w) := by
    have h1 : L ^ (93 / 100 : ℝ) / (240 * ℓ) ≤ u / (4800 * w) := by
      have hprod : L ^ (93 / 100 : ℝ) * L ^ (7 / 100 : ℝ) = L := by
        rw [← Real.rpow_add hL]; norm_num
      have hLp : 0 < L ^ (93 / 100 : ℝ) := Real.rpow_pos_of_pos hL _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 20 * L ≤ u * ℓ := by
        have := hu1; rw [div_le_iff₀ hℓ0] at this; exact this
      calc L ^ (93 / 100 : ℝ) * (4800 * w) ≤ L ^ (93 / 100 : ℝ) * (4800 * L ^ (7 / 100 : ℝ)) := by gcongr
        _ = 4800 * (L ^ (93 / 100 : ℝ) * L ^ (7 / 100 : ℝ)) := by ring
        _ = 4800 * L := by rw [hprod]
        _ ≤ u * (240 * ℓ) := by nlinarith
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hexp : Real.log (2 * ((k : ℝ) + 1)) - u / (24 * 2 ^ k) ≤ -(1 / (200 * w)) * u := by
    have h3 : u / (192 * w) ≤ u / (24 * 2 ^ k) := by
      apply div_le_div_of_nonneg_left hu0.le (by positivity); nlinarith
    have h4 : u / (192 * w) - u / (200 * w) = u / (4800 * w) := by field_simp; ring
    have : -(1 / (200 * w)) * u = -(u / (200 * w)) := by ring
    rw [this]
    linarith
  calc 2 * (((k : ℕ) : ℝ) + 1) * Real.exp (-u / (24 * 2 ^ k))
      = Real.exp (Real.log (2 * ((k : ℝ) + 1))) * Real.exp (-u / (24 * 2 ^ k)) := by
        rw [Real.exp_log (by positivity)]
    _ = Real.exp (Real.log (2 * ((k : ℝ) + 1)) + -u / (24 * 2 ^ k)) := by rw [Real.exp_add]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have : -u / (24 * 2 ^ k) = -(u / (24 * 2 ^ k)) := by ring
        linarith

end W2P

namespace W2P
open Filter

lemma Zq182 (n : ℕ) (a C : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := 1 / (|C| + 1)) (by positivity)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 < x := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hx
  have hp : 0 ≤ Real.log x ^ n := by positivity
  have h1 : (|C| + 1) * Real.log x ^ n ≤ x ^ a := by
    have := hx
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at this
    linarith
  calc C * Real.log x ^ n ≤ |C| * Real.log x ^ n := by gcongr; exact le_abs_self C
    _ ≤ (|C| + 1) * Real.log x ^ n := by nlinarith
    _ ≤ _ := h1

lemma Zq258 (B : ℝ) (hB : 1 ≤ B) : ∃ L0 : ℝ, ∀ L : ℝ, L0 ≤ L →
    1 ≤ Real.log L ∧
    (B * (Real.log L / 10 + 1) + 6 * B + 24) * Real.log L ^ 2 ≤ 20 * L ∧
    91752 * L ^ (7 / 25 : ℝ) * Real.log L < 13 * L ∧
    1968 * Real.log L ^ 2 ≤ L ^ (93 / 100 : ℝ) := by
  have e1 : ∀ᶠ L : ℝ in atTop, 1 ≤ Real.log L := by
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with L hL
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hL)).mpr hL
  have e2 : ∀ᶠ L : ℝ in atTop, (B / 10 + 7 * B + 24) * Real.log L ^ 3 ≤ L ^ (1 : ℝ) :=
    Zq182 3 1 _ one_pos
  have e3 : ∀ᶠ L : ℝ in atTop, 91752 * Real.log L ^ 1 ≤ L ^ (1 / 2 : ℝ) :=
    Zq182 1 (1 / 2) _ (by norm_num)
  have e4 : ∀ᶠ L : ℝ in atTop, 1968 * Real.log L ^ 2 ≤ L ^ (93 / 100 : ℝ) :=
    Zq182 2 (93 / 100) _ (by norm_num)
  have e5 : ∀ᶠ L : ℝ in atTop, 1 ≤ L := eventually_ge_atTop 1
  obtain ⟨L0, hL0⟩ := eventually_atTop.mp (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨L0, fun L hL => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL0 L hL
  have hL0' : 0 < L := by linarith
  refine ⟨h1, ?_, ?_, h4⟩
  · rw [Real.rpow_one] at h2
    have hl3 : Real.log L ^ 2 ≤ Real.log L ^ 3 := by
      apply pow_le_pow_right₀ h1 (by norm_num)
    have hl : Real.log L ≤ Real.log L ^ 2 := by nlinarith
    have : (B * (Real.log L / 10 + 1) + 6 * B + 24) * Real.log L ^ 2 ≤
        (B / 10 + 7 * B + 24) * Real.log L ^ 3 := by
      have hB0 : 0 ≤ B := by linarith
      have : (B * (Real.log L / 10 + 1) + 6 * B + 24) ≤ (B / 10 + 7 * B + 24) * Real.log L := by nlinarith
      calc _ ≤ ((B / 10 + 7 * B + 24) * Real.log L) * Real.log L ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  · simp only [pow_one] at h3
    have hLc : 0 < L ^ (7 / 25 : ℝ) := Real.rpow_pos_of_pos hL0' _
    have : 91752 * L ^ (7 / 25 : ℝ) * Real.log L ≤ L ^ (1 / 2 : ℝ) * L ^ (7 / 25 : ℝ) := by nlinarith
    have h6 : L ^ (1 / 2 : ℝ) * L ^ (7 / 25 : ℝ) = L ^ (39 / 50 : ℝ) := by
      rw [← Real.rpow_add hL0']; norm_num
    have h7 : L ^ (39 / 50 : ℝ) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h5 (by norm_num)
    rw [Real.rpow_one] at h7
    linarith

end W2P

theorem W2_of_W1 (hW1 : Zq124) (B : ℝ) (hB : 1 ≤ B) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ B) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ M N : ℕ, N ≤ q →
        Real.exp (20 * Real.log q / Real.log (Real.log q)) ≤ N →
        ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
          (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(Real.log q / Real.log N)) / 200) := by
  obtain ⟨L0, hL0⟩ := W2P.Zq258 B hB
  refine ⟨⌈Real.exp (max L0 1)⌉₊ + 3, ?_⟩
  intro q hq hsq hprime χ hχ M N hNq hN
  have hq3 : 3 ≤ q := by omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqexp : Real.exp (max L0 1) ≤ q := by
    have := Nat.le_ceil (Real.exp (max L0 1))
    have h2 : ((⌈Real.exp (max L0 1)⌉₊ : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : ⌈Real.exp (max L0 1)⌉₊ ≤ q)
    linarith
  have hLge : max L0 1 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le hqpos]; exact hqexp
  have hL0q : L0 ≤ Real.log q := le_trans (le_max_left _ _) hLge
  have hL1 : 1 ≤ Real.log q := le_trans (le_max_right _ _) hLge
  obtain ⟨K1, K2, K3, K4⟩ := hL0 _ hL0q
  set L := Real.log q with hL
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have hu1 : 20 * L / Real.log L ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos _) hN
    rwa [Real.log_exp] at this
  have hu2 : Real.log N ≤ L := Real.log_le_log hNpos (by exact_mod_cast hNq)
  obtain ⟨H1, H2, H4⟩ := W2P.Zq333 B L (Real.log N) hB hLpos K1 hu1 hu2 K2
  have H3 := W2P.Zq322 L (Real.log N) hLpos K1 hu1 hu2 K3
  have F5 := W2P.Zq317 L (Real.log N) hLpos K1 hu1 hu2 K4
  have hN2 : 2 ≤ N := by
    have : Real.log 2 < Real.log N := by
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have h2 := (Real.log_lt_log_iff (by norm_num) hNpos).mp this
    exact_mod_cast h2.le
  have hmain := W2P.assembly hW1 B q N M hB hsq (by omega) hprime χ hχ hN2 hNq hL1 H1 H2 H3 H4
  refine hmain.trans ?_
  have hu0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hu1
  calc (N : ℝ) * (2 * (((⌈2 * (L / Real.log N)⌉₊ + 2 : ℕ) : ℝ) + 1) *
        Real.exp (-Real.log N / (24 * 2 ^ (⌈2 * (L / Real.log N)⌉₊ + 2))))
      ≤ (N : ℝ) * Real.exp (-((4 : ℝ) ^ (-(L / Real.log N)) / 200) * Real.log N) :=
        mul_le_mul_of_nonneg_left F5 hNpos.le
    _ = (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(L / Real.log N)) / 200) := by
        rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log hNpos]
        rw [Real.log_exp, ← Real.exp_add]
        congr 1
        ring_nf
end
section
open Finset

lemma w3a_abel (a f : ℕ → ℂ) (N₀ : ℕ) (X : ℕ) (hX : N₀ ≤ X) :
    ∑ n ∈ Ioc N₀ X, a n * f n =
      (∑ m ∈ Ioc N₀ X, a m) * f (X+1) +
      ∑ n ∈ Ioc N₀ X, (∑ m ∈ Ioc N₀ n, a m) * (f n - f (n+1)) := by
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ X hX ih =>
    simp only [Finset.sum_Ioc_succ_top hX, ih]
    ring

lemma Zq236 (s : ℂ) (hs : 0 ≤ s.re + 1) (n : ℕ) (hn : 1 ≤ n) :
    ‖((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hder : ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
      HasDerivWithinAt (fun x : ℝ => ((x : ℂ)) ^ (-s)) (-s * (x : ℂ) ^ (-s - 1))
        (Set.Icc (n : ℝ) (n + 1)) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1
    have hsl : (x : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]; left; simpa using hx0
    have h1 := (hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hsl
    have h2 := h1.comp_ofReal
    simp only [id, mul_one] at h2
    exact h2.hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Icc (n : ℝ) (n + 1), ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    gcongr
    have : (-s - 1).re = -s.re - 1 := by simp
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos hn0 hx.1 (by linarith)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc (n:ℝ) (n+1))
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  simp only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] at this
  rw [norm_sub_rev]
  have h3 : ‖((n : ℝ) + 1 - n)‖ = 1 := by simp
  rw [h3, mul_one] at this
  simpa using this

lemma w3a_step (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (m : ℕ) (hm : 1 ≤ m) :
    (((m + 1 : ℕ) : ℝ)) ^ (-(1 + b)) ≤ ((m : ℝ) ^ (-b) - (((m + 1 : ℕ) : ℝ)) ^ (-b)) / b := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set y : ℝ := ((m + 1 : ℕ) : ℝ) with hy
  have hy1 : y = m + 1 := by simp [hy]
  have hy0 : 0 < y := by rw [hy1]; linarith
  have hy2 : 2 ≤ y := by rw [hy1]; linarith
  have hB := rpow_one_add_le_one_add_mul_self (s := -1 / y) (by
    rw [le_div_iff₀ hy0]; linarith) hb0.le hb1
  have hxy : (m : ℝ) = y * (1 + -1 / y) := by
    rw [hy1]; field_simp; ring
  have hpos : (0:ℝ) ≤ 1 + -1 / y := by
    have : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith
    have h2 : -1 / y = -(1/y) := by ring
    linarith
  have hxb : (m : ℝ) ^ b ≤ y ^ b * (1 + b * (-1 / y)) := by
    rw [hxy, Real.mul_rpow hy0.le hpos]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hxpos : 0 < (m : ℝ) ^ b := Real.rpow_pos_of_pos hm0 b
  have hypos : 0 < y ^ b := Real.rpow_pos_of_pos hy0 b
  have hc : 0 < 1 + b * (-1 / y) := by
    have : b / y ≤ 1/2 := by rw [div_le_iff₀ hy0]; nlinarith
    have h2 : b * (-1 / y) = -(b / y) := by ring
    linarith

  have key : y ^ (-b) * (1 + b / y) ≤ (m : ℝ) ^ (-b) := by
    rw [Real.rpow_neg hy0.le, Real.rpow_neg hm0.le]
    rw [inv_mul_eq_div, div_le_iff₀ hypos, ← div_eq_inv_mul, le_div_iff₀ hxpos]
    have h3 : (1 + b / y) * (1 + b * (-1 / y)) ≤ 1 := by
      have : b * (-1 / y) = -(b / y) := by ring
      rw [this]; nlinarith [sq_nonneg (b / y)]
    calc (1 + b / y) * (m : ℝ) ^ b ≤ (1 + b / y) * (y ^ b * (1 + b * (-1 / y))) := by
          gcongr
      _ = y ^ b * ((1 + b / y) * (1 + b * (-1 / y))) := by ring
      _ ≤ y ^ b * 1 := by gcongr
      _ = y ^ b := mul_one _
  have e1 : y ^ (-(1 + b)) = y ^ (-b) * (1 / y) := by
    rw [show -(1 + b) = -b + (-1) by ring, Real.rpow_add hy0, Real.rpow_neg_one]; simp
  rw [le_div_iff₀ hb0, e1]
  have : y ^ (-b) * (b / y) = y ^ (-b) * (1 / y) * b := by ring
  nlinarith [key]

lemma Zq292 (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) (hN : 1 ≤ N) (K : ℕ) :
    ∑ k ∈ range K, (((k + (N + 1) : ℕ) : ℝ)) ^ (-(1 + b)) ≤
      ((N : ℝ) ^ (-b) - (((N + K : ℕ) : ℝ)) ^ (-b)) / b := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have h := w3a_step b hb0 hb1 (N + K) (by omega)
    have e : (K + (N + 1) : ℕ) = N + K + 1 := by omega
    rw [e]
    have e2 : (N + (K + 1) : ℕ) = N + K + 1 := by omega
    rw [e2]
    have : ((N : ℝ) ^ (-b) - (((N + K + 1 : ℕ) : ℝ)) ^ (-b)) / b =
        ((N : ℝ) ^ (-b) - (((N + K : ℕ) : ℝ)) ^ (-b)) / b +
        ((((N + K : ℕ) : ℝ)) ^ (-b) - (((N + K + 1 : ℕ) : ℝ)) ^ (-b)) / b := by ring
    rw [this]
    linarith

lemma w3a_tail (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun k : ℕ => (((k + (N + 1) : ℕ) : ℝ)) ^ (-(1 + b))) ∧
    ∑' k : ℕ, (((k + (N + 1) : ℕ) : ℝ)) ^ (-(1 + b)) ≤ (N : ℝ) ^ (-b) / b := by
  have hs : Summable (fun k : ℕ => (((k + (N + 1) : ℕ) : ℝ)) ^ (-(1 + b))) := by
    rw [summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ (-(1 + b))) (N + 1)]
    exact Real.summable_nat_rpow.mpr (by linarith)
  refine ⟨hs, ?_⟩
  refine hs.tsum_le_of_sum_range_le (fun K => ?_)
  refine (Zq292 b hb0 hb1 N hN K).trans ?_
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have : 0 ≤ (((N + K : ℕ) : ℝ)) ^ (-b) := Real.rpow_nonneg (by positivity) _
  gcongr
  linarith

lemma Zq277 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ∑ n ∈ Ioc M (M + q), χ (n : ZMod q) = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : ∑ n ∈ Ioc M (M + q), χ (n : ZMod q) = ∑ k ∈ range q, χ (((M + 1 + k : ℕ)) : ZMod q) := by
    rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
    simp only [show M + q + 1 - (M + 1) = q by omega]
  rw [h1]
  have hinj : Set.InjOn (fun k : ℕ => (((M + 1 + k : ℕ)) : ZMod q)) (range q : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have : ((M + 1 + a : ℕ) : ZMod q) = ((M + 1 + b : ℕ) : ZMod q) := hab
    rw [ZMod.natCast_eq_natCast_iff'] at this
    have h2 := Nat.ModEq.add_left_cancel' (M + 1) this
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have himg : (range q).image (fun k : ℕ => (((M + 1 + k : ℕ)) : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, ZMod.card]
  rw [← Finset.sum_image (f := fun x : ZMod q => χ x) hinj, himg]
  exact MulChar.sum_eq_zero_of_ne_one hχ

lemma Zq210 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (M : ℕ) :
    ∀ N : ℕ, ∃ r : ℕ, r < q ∧ r ≤ N ∧
      ∑ n ∈ Ioc M (M + N), χ (n : ZMod q) = ∑ n ∈ Ioc M (M + r), χ (n : ZMod q) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < q
    · exact ⟨N, hN, le_rfl, rfl⟩
    · obtain ⟨r, hr1, hr2, hr3⟩ := ih (N - q) (by have := Nat.pos_of_ne_zero (NeZero.ne q); omega)
      refine ⟨r, hr1, by omega, ?_⟩
      rw [← hr3]
      have : M + N = (M + (N - q)) + q := by omega
      rw [this, ← Finset.sum_Ioc_consecutive _ (show M ≤ M + (N - q) by omega)
        (show M + (N - q) ≤ M + (N - q) + q by omega), Zq277 q χ hχ, add_zero]

lemma Zq237 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M r : ℕ) :
    ‖∑ n ∈ Ioc M (M + r), χ (n : ZMod q)‖ ≤ r := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Ioc M (M + r), ‖χ (n : ZMod q)‖ ≤ ∑ n ∈ Ioc M (M + r), (1 : ℝ) :=
        Finset.sum_le_sum (fun n _ => DirichletCharacter.norm_le_one χ _)
    _ = r := by simp

noncomputable def w3aS (q : ℕ) (χ : DirichletCharacter ℂ q) (N₀ n : ℕ) : ℂ :=
  ∑ m ∈ Ioc N₀ n, χ (m : ZMod q)

lemma w3aS_le (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ n : ℕ) :
    ‖w3aS q χ N₀ n‖ ≤ q := by
  unfold w3aS
  by_cases h : n ≤ N₀
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  · obtain ⟨r, hr1, hr2, hr3⟩ := Zq210 q χ hχ N₀ (n - N₀)
    rw [show n = N₀ + (n - N₀) by omega, hr3]
    exact (Zq237 q χ N₀ r).trans (by exact_mod_cast hr1.le)

lemma Zq242 (s : ℂ) (hs : 0 < s.re) (c : ℝ) (N₀ : ℕ) :
    Summable (fun k : ℕ => c * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-s.re - 1)) := by
  have : Summable (fun k : ℕ => (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-s.re - 1)) := by
    rw [summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ (-s.re - 1)) (N₀ + 1)]
    exact Real.summable_nat_rpow.mpr (by linarith)
  exact this.mul_left c

lemma Zq224 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (s : ℂ) (hs : 0 < s.re) (k : ℕ) :
    ‖w3aS q χ N₀ (k + (N₀ + 1)) *
      ((((k + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((k + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s))‖ ≤
      (q * ‖s‖) * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-s.re - 1) := by
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (w3aS_le q χ hχ N₀ _) (Zq236 s (by linarith) _ (by omega))
    (norm_nonneg _) (by positivity)

lemma Zq240 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    Summable (fun k : ℕ => w3aS q χ N₀ (k + (N₀ + 1)) *
      ((((k + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((k + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s))) :=
  Summable.of_norm_bounded (Zq242 s hs _ N₀) (Zq224 q χ hχ N₀ s hs)

noncomputable def w3aG (q : ℕ) (χ : DirichletCharacter ℂ q) (N₀ : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, w3aS q χ N₀ (k + (N₀ + 1)) *
      ((((k + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((k + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s))

noncomputable def w3aH (q : ℕ) (χ : DirichletCharacter ℂ q) (N₀ : ℕ) (s : ℂ) : ℂ :=
  ∑ i ∈ range N₀, χ ((i + 1 : ℕ) : ZMod q) * (((i + 1 : ℕ) : ℂ)) ^ (-s)

lemma Zq347 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ) :
    DifferentiableOn ℂ (w3aG q χ N₀) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set δ : ℝ := s₀.re / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set R : ℝ := ‖s₀‖ + 1 with hR
  let U : Set ℂ := {s | δ < s.re} ∩ Metric.ball 0 R
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs₀U : s₀ ∈ U := by
    refine ⟨?_, ?_⟩
    · show δ < s₀.re; rw [hδ]; linarith
    · simp [hR]
  have hsum : Summable (fun k : ℕ => (q * R) * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-δ - 1)) := by
    have : Summable (fun k : ℕ => (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-δ - 1)) := by
      rw [summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ (-δ - 1)) (N₀ + 1)]
      exact Real.summable_nat_rpow.mpr (by linarith)
    exact this.mul_left _
  have hd : DifferentiableOn ℂ (w3aG q χ N₀) U := Complex.differentiableOn_tsum_of_summable_norm (U := U) hsum
    (F := fun (k : ℕ) (s : ℂ) => w3aS q χ N₀ (k + (N₀ + 1)) *
      ((((k + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((k + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s)))
    (fun k => by
      have h1 : ((((k + (N₀ + 1) : ℕ) : ℂ))) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : ((((k + (N₀ + 1) + 1 : ℕ) : ℂ))) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.sub ?_ ?_
      · intro s _; exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl h1)).differentiableWithinAt
      · intro s _; exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl h2)).differentiableWithinAt)
    hU
    (fun k s hs => by
      have hsre : 0 < s.re := by have : δ < s.re := hs.1; linarith
      refine (Zq224 q χ hχ N₀ s hsre k).trans ?_
      have hsR : ‖s‖ ≤ R := by have := hs.2; rw [mem_ball_zero_iff] at this; exact this.le
      have hn : (1 : ℝ) ≤ (((k + (N₀ + 1) : ℕ) : ℝ)) := by
        exact_mod_cast (by omega : 1 ≤ k + (N₀ + 1))
      have hre : δ ≤ s.re := hs.1.le
      calc (q * ‖s‖) * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-s.re - 1)
          ≤ (q * R) * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-s.re - 1) := by gcongr
        _ ≤ (q * R) * (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-δ - 1) := by
          gcongr)
  exact (hd.differentiableAt (hU.mem_nhds hs₀U)).differentiableWithinAt

lemma Zq238 (N₀ K : ℕ) (h : ℕ → ℂ) :
    ∑ n ∈ Ioc N₀ (N₀ + K), h n = ∑ i ∈ range K, h (i + (N₀ + 1)) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range]
  simp only [show N₀ + K + 1 - (N₀ + 1) = K by omega]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_comm]

lemma Zq332 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (s : ℂ) (hs : 1 < s.re) :
    χ.LFunction s = w3aH q χ N₀ s + w3aG q χ N₀ s := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable (LSeries.term (fun n : ℕ => χ (n : ZMod q)) s) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries]
  rw [← hsum.sum_add_tsum_nat_add (N₀ + 1), Finset.sum_range_succ']
  have hterm : ∀ n : ℕ, 1 ≤ n → LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n =
      χ (n : ZMod q) * ((n : ℂ)) ^ (-s) := by
    intro n hn
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg, div_eq_mul_inv]
  have hH : ∑ i ∈ range N₀, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + 1) =
      w3aH q χ N₀ s := by
    unfold w3aH
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hterm _ (by omega)]
  rw [LSeries.term_zero, add_zero, hH]
  congr 1

  have hsumT : Summable (fun i : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + (N₀ + 1))) :=
    (summable_nat_add_iff (N₀ + 1)).mpr hsum
  have hA := hsumT.hasSum.tendsto_sum_nat
  have hB := (Zq240 q χ hχ N₀ s hs0).hasSum.tendsto_sum_nat
  have hC : Filter.Tendsto (fun K : ℕ => w3aS q χ N₀ (N₀ + K) *
      (((N₀ + K + 1 : ℕ) : ℂ)) ^ (-s)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K : ℕ => ((q : ℝ)) * (((N₀ + K + 1 : ℕ) : ℝ)) ^ (-s.re))
        Filter.atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop hs0).comp (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun K : ℕ => (by omega : K ≤ N₀ + K + 1)) Filter.tendsto_id))
      simpa using this.const_mul (q : ℝ)
    refine squeeze_zero_norm (fun K => ?_) h1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    simp only [Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (w3aS_le q χ hχ N₀ _) (by positivity)
  have hE : ∀ K : ℕ, ∑ i ∈ range K, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + (N₀ + 1)) =
      w3aS q χ N₀ (N₀ + K) * (((N₀ + K + 1 : ℕ) : ℂ)) ^ (-s) +
      ∑ i ∈ range K, w3aS q χ N₀ (i + (N₀ + 1)) *
      ((((i + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((i + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s)) := by
    intro K
    have h1 := w3a_abel (fun n : ℕ => χ (n : ZMod q)) (fun n : ℕ => ((n : ℂ)) ^ (-s)) N₀ (N₀ + K)
      (by omega)
    have e1 : ∑ n ∈ Ioc N₀ (N₀ + K), χ (n : ZMod q) * ((n : ℂ)) ^ (-s) =
        ∑ i ∈ range K, χ ((i + (N₀ + 1) : ℕ) : ZMod q) * (((i + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) :=
      Zq238 N₀ K (fun n => χ (n : ZMod q) * ((n : ℂ)) ^ (-s))
    have e2 : ∑ n ∈ Ioc N₀ (N₀ + K), (∑ m ∈ Ioc N₀ n, χ (m : ZMod q)) *
          (((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)) =
        ∑ i ∈ range K, w3aS q χ N₀ (i + (N₀ + 1)) *
          ((((i + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((i + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s)) :=
      Zq238 N₀ K (fun n => (∑ m ∈ Ioc N₀ n, χ (m : ZMod q)) *
          (((n : ℂ)) ^ (-s) - (((n + 1 : ℕ) : ℂ)) ^ (-s)))
    rw [e1, e2] at h1
    have h2 : ∑ i ∈ range K, LSeries.term (fun n : ℕ => χ (n : ZMod q)) s (i + (N₀ + 1)) =
        ∑ i ∈ range K, χ ((i + (N₀ + 1) : ℕ) : ZMod q) * (((i + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) :=
      Finset.sum_congr rfl (fun i _ => hterm _ (by omega))
    rw [h2, h1]
    rfl
  have hD := hC.add hB
  rw [zero_add] at hD
  exact tendsto_nhds_unique hA (hD.congr (fun K => (hE K).symm))

lemma Zq345 (q : ℕ) (χ : DirichletCharacter ℂ q) (N₀ : ℕ) :
    Differentiable ℂ (w3aH q χ N₀) := by
  unfold w3aH
  refine Differentiable.fun_sum (fun i _ => ?_)
  refine Differentiable.const_mul ?_ _
  intro s
  exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

lemma w3a_rep (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = w3aH q χ N₀ s + w3aG q χ N₀ s := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hF : AnalyticOnNhd ℂ (fun s => w3aH q χ N₀ s + w3aG q χ N₀ s) {s : ℂ | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (((Zq345 q χ N₀).differentiableOn).add
      (Zq347 q χ hχ N₀)) hopen
  have hL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {s : ℂ | 0 < s.re} :=
    DifferentiableOn.analyticOnNhd (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
      hopen
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := by
    have : Convex ℝ {s : ℂ | 0 < s.re} := convex_halfSpace_re_gt 0
    exact this.isPreconnected
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  refine hL.eqOn_of_preconnected_of_eventuallyEq hF hconv h2 ?_ hs
  have : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [this] with t ht
  exact Zq332 q χ hχ N₀ t ht

lemma Zq276 (q : ℕ) (χ : DirichletCharacter ℂ q) (N₀ : ℕ) (hN : 1 ≤ N₀) (ρ : ℝ)
    (hρ0 : 0 < ρ) (s : ℂ) (hs : 1 - ρ ≤ s.re) :
    ‖w3aH q χ N₀ s‖ ≤ (N₀ : ℝ) ^ ρ * (1 + Real.log N₀) := by
  have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN
  unfold w3aH
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range N₀, ‖χ ((i + 1 : ℕ) : ZMod q) * (((i + 1 : ℕ) : ℂ)) ^ (-s)‖ ≤
      (N₀ : ℝ) ^ ρ * (((i : ℝ) + 1)⁻¹) := by
    intro i hi
    have hi' : i < N₀ := Finset.mem_range.mp hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have hi2 : (i : ℝ) + 1 ≤ N₀ := by exact_mod_cast hi'
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
    have hc : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
    simp only [Complex.neg_re]
    rw [hc]
    have h1 : ‖χ ((i + 1 : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have h2 : ((i : ℝ) + 1) ^ (-s.re) ≤ ((i : ℝ) + 1) ^ (ρ - 1) :=
      Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
    have h3 : ((i : ℝ) + 1) ^ (ρ - 1) = ((i : ℝ) + 1) ^ ρ * (((i : ℝ) + 1)⁻¹) := by
      rw [Real.rpow_sub (by linarith), Real.rpow_one, div_eq_mul_inv]
    have h4 : ((i : ℝ) + 1) ^ ρ ≤ (N₀ : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) hi2 hρ0.le
    calc ‖χ ((i + 1 : ℕ) : ZMod q)‖ * ((i : ℝ) + 1) ^ (-s.re) ≤ 1 * ((i : ℝ) + 1) ^ (ρ - 1) := by
          gcongr
      _ = ((i : ℝ) + 1) ^ ρ * (((i : ℝ) + 1)⁻¹) := by rw [one_mul, h3]
      _ ≤ (N₀ : ℝ) ^ ρ * (((i : ℝ) + 1)⁻¹) := by gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  have := harmonic_le_one_add_log N₀
  have e : ((harmonic N₀ : ℚ) : ℝ) = ∑ i ∈ range N₀, (((i : ℝ) + 1)⁻¹) := by
    simp [harmonic]
  rw [e] at this
  exact this

lemma Zq324 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (hN : 1 ≤ N₀) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hS : ∀ n : ℕ, N₀ < n → ‖w3aS q χ N₀ n‖ ≤ N₀ + (n : ℝ) ^ (1 - 4 * ρ))
    (s : ℂ) (hs : 1 - ρ ≤ s.re) :
    ‖w3aG q χ N₀ s‖ ≤ ‖s‖ * (2 * (N₀ : ℝ) ^ ρ + 1 / (3 * ρ)) := by
  have hs0 : 0 < s.re := by linarith
  have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N₀ := by linarith
  obtain ⟨hT1s, hT1⟩ := w3a_tail (1 - ρ) (by linarith) (by linarith) N₀ hN
  obtain ⟨hT2s, hT2⟩ := w3a_tail (3 * ρ) (by linarith) (by linarith) N₀ hN
  let T1 : ℕ → ℝ := fun k => (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-(1 + (1 - ρ)))
  let T2 : ℕ → ℝ := fun k => (((k + (N₀ + 1) : ℕ) : ℝ)) ^ (-(1 + 3 * ρ))
  have hg : Summable (fun k => ‖s‖ * ((N₀ : ℝ) * T1 k + T2 k)) :=
    ((hT1s.mul_left (N₀ : ℝ)).add hT2s).mul_left ‖s‖
  have hb : ∀ k : ℕ, ‖w3aS q χ N₀ (k + (N₀ + 1)) *
      ((((k + (N₀ + 1) : ℕ) : ℂ)) ^ (-s) - ((((k + (N₀ + 1) + 1 : ℕ)) : ℂ)) ^ (-s))‖ ≤
      ‖s‖ * ((N₀ : ℝ) * T1 k + T2 k) := by
    intro k
    have hn : (1 : ℝ) ≤ (((k + (N₀ + 1) : ℕ) : ℝ)) := by
      exact_mod_cast (by omega : 1 ≤ k + (N₀ + 1))
    set n : ℝ := (((k + (N₀ + 1) : ℕ) : ℝ)) with hn_def
    rw [norm_mul]
    have h1 := hS (k + (N₀ + 1)) (by omega)
    have h2 := Zq236 s (by linarith) (k + (N₀ + 1)) (by omega)
    have e1 : n ^ (-s.re - 1) ≤ n ^ (-(1 + (1 - ρ))) :=
      Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    have e2 : n ^ (1 - 4 * ρ) * n ^ (-s.re - 1) ≤ n ^ (-(1 + 3 * ρ)) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
    calc ‖w3aS q χ N₀ (k + (N₀ + 1))‖ * ‖_‖ ≤ (N₀ + n ^ (1 - 4 * ρ)) * (‖s‖ * n ^ (-s.re - 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = ‖s‖ * (N₀ * n ^ (-s.re - 1) + n ^ (1 - 4 * ρ) * n ^ (-s.re - 1)) := by ring
      _ ≤ ‖s‖ * ((N₀ : ℝ) * T1 k + T2 k) := by
          gcongr
  unfold w3aG
  refine (tsum_of_norm_bounded hg.hasSum hb).trans ?_
  rw [Summable.tsum_mul_left _ ((hT1s.mul_left (N₀ : ℝ)).add hT2s),
    Summable.tsum_add (hT1s.mul_left (N₀ : ℝ)) hT2s, Summable.tsum_mul_left _ hT1s]
  have a1 : (N₀ : ℝ) * ∑' k, T1 k ≤ 2 * (N₀ : ℝ) ^ ρ := by
    have h : ∑' k, T1 k ≤ (N₀ : ℝ) ^ (-(1 - ρ)) / (1 - ρ) := hT1
    have h2 : (N₀ : ℝ) ^ (-(1 - ρ)) / (1 - ρ) ≤ 2 * (N₀ : ℝ) ^ (-(1 - ρ)) := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ (N₀ : ℝ) ^ (-(1 - ρ)) := by positivity
      nlinarith
    have h3 : (N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 - ρ)) = (N₀ : ℝ) ^ ρ := by
      rw [show (N₀ : ℝ) ^ ρ = (N₀ : ℝ) ^ (1 + (-(1 - ρ))) by ring_nf, Real.rpow_add hN0,
        Real.rpow_one]
    calc (N₀ : ℝ) * ∑' k, T1 k ≤ (N₀ : ℝ) * (2 * (N₀ : ℝ) ^ (-(1 - ρ))) := by gcongr; exact h.trans h2
      _ = 2 * ((N₀ : ℝ) * (N₀ : ℝ) ^ (-(1 - ρ))) := by ring
      _ = 2 * (N₀ : ℝ) ^ ρ := by rw [h3]
  have a2 : ∑' k, T2 k ≤ 1 / (3 * ρ) := by
    have h : ∑' k, T2 k ≤ (N₀ : ℝ) ^ (-(3 * ρ)) / (3 * ρ) := hT2
    refine h.trans ?_
    gcongr
    exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  gcongr

lemma Zq348 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (hN : 1 ≤ N₀) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4)
    (hS : ∀ n : ℕ, N₀ < n → ‖w3aS q χ N₀ n‖ ≤ N₀ + (n : ℝ) ^ (1 - 4 * ρ))
    (s : ℂ) (hs : 1 - ρ ≤ s.re) :
    ‖χ.LFunction s‖ ≤ (N₀ : ℝ) ^ ρ * (1 + Real.log N₀) +
      ‖s‖ * (2 * (N₀ : ℝ) ^ ρ + 1 / (3 * ρ)) := by
  rw [w3a_rep q χ hχ N₀ s (by linarith)]
  exact (norm_add_le _ _).trans (add_le_add (Zq276 q χ N₀ hN ρ hρ0 s hs)
    (Zq324 q χ hχ N₀ hN ρ hρ0 hρ1 hS s hs))

lemma Zq318 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N₀ : ℕ)
    (ρ : ℝ) (hρ1 : ρ ≤ 1 / 4)
    (h1 : ∀ M N : ℕ, N₀ ≤ N → N < q →
      ‖∑ n ∈ Ioc M (M + N), χ (n : ZMod q)‖ ≤ (N : ℝ) ^ (1 - 4 * ρ)) :
    ∀ n : ℕ, N₀ < n → ‖w3aS q χ N₀ n‖ ≤ N₀ + (n : ℝ) ^ (1 - 4 * ρ) := by
  intro n hn
  unfold w3aS
  obtain ⟨r, hr1, hr2, hr3⟩ := Zq210 q χ hχ N₀ (n - N₀)
  rw [show n = N₀ + (n - N₀) by omega, hr3]
  have hpos : 0 ≤ ((N₀ + (n - N₀) : ℕ) : ℝ) ^ (1 - 4 * ρ) := by positivity
  by_cases hr : r < N₀
  · have := Zq237 q χ N₀ r
    have h2 : (r : ℝ) ≤ N₀ := by exact_mod_cast hr.le
    linarith
  · replace hr := not_lt.mp hr
    have := h1 N₀ r hr hr1
    refine this.trans ?_
    have h3 : (r : ℝ) ≤ ((N₀ + (n - N₀) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h4 := Real.rpow_le_rpow (Nat.cast_nonneg r) h3 (by linarith : 0 ≤ 1 - 4 * ρ)
    have h5 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
    linarith

lemma Zq351 (d : ℕ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ρ Y : ℝ)
    (hρ0 : 0 < ρ) (hY : 1 ≤ Y) (hYρ : Y ^ ρ ≤ Real.exp 1)
    (hp : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Y) (s : ℂ) (hs : 1 - ρ ≤ s.re) :
    ‖∏ p ∈ d.primeFactors, (1 - χ (p : ZMod q) * ((p : ℂ)) ^ (-s))‖ ≤
      Real.exp (3 * (1 + Real.log Y)) := by
  rw [norm_prod]
  have hY0 : 0 < Y := by linarith
  have hf : ∀ p ∈ d.primeFactors, ‖1 - χ (p : ZMod q) * ((p : ℂ)) ^ (-s)‖ ≤
      Real.exp (Y ^ ρ * (p : ℝ)⁻¹) := by
    intro p hpm
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hpm).one_lt.le
    have hp0 : (0 : ℝ) < p := by linarith
    have hpY := hp p hpm
    calc ‖1 - χ (p : ZMod q) * ((p : ℂ)) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod q) * ((p : ℂ)) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 1 + (p : ℝ) ^ (ρ - 1) := by
          rw [norm_one, norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hp0)]
          simp only [Complex.neg_re]
          have h1 : ‖χ (p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
          have h2 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (ρ - 1) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          have h3 : 0 ≤ (p : ℝ) ^ (-s.re) := by positivity
          have : ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (ρ - 1) :=
            mul_le_mul h1 h2 h3 (by norm_num)
          linarith
      _ ≤ 1 + Y ^ ρ * (p : ℝ)⁻¹ := by
          have h3 : (p : ℝ) ^ (ρ - 1) = (p : ℝ) ^ ρ * (p : ℝ)⁻¹ := by
            rw [Real.rpow_sub hp0, Real.rpow_one, div_eq_mul_inv]
          have h4 : (p : ℝ) ^ ρ ≤ Y ^ ρ := Real.rpow_le_rpow hp0.le hpY hρ0.le
          rw [h3]
          gcongr
      _ ≤ Real.exp (Y ^ ρ * (p : ℝ)⁻¹) := by
          have := Real.add_one_le_exp (Y ^ ρ * (p : ℝ)⁻¹)
          linarith
  refine (Finset.prod_le_prod (fun p _ => norm_nonneg _) hf).trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have hsub : d.primeFactors ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro p hpm
    have := hp p hpm
    rw [Finset.mem_Icc]
    exact ⟨(Nat.prime_of_mem_primeFactors hpm).one_lt.le, Nat.le_floor this⟩
  have hsum : ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹ ≤ 1 + Real.log Y := by
    calc ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹ ≤ ∑ i ∈ Finset.Icc 1 ⌊Y⌋₊, ((i : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
      _ = ((harmonic ⌊Y⌋₊ : ℚ) : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ 1 + Real.log (⌊Y⌋₊ : ℝ) := harmonic_le_one_add_log _
      _ ≤ 1 + Real.log Y := by
          have h1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using hY)
          have h2 : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY0.le
          have := Real.log_le_log (by linarith) h2
          linarith
  have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    linarith
  calc Y ^ ρ * ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹ ≤ Real.exp 1 * (1 + Real.log Y) := by
        have h0 : 0 ≤ ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹ :=
          Finset.sum_nonneg (fun i _ => by positivity)
        calc Y ^ ρ * ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹
            ≤ Real.exp 1 * ∑ p ∈ d.primeFactors, ((p : ℝ))⁻¹ := by gcongr
          _ ≤ Real.exp 1 * (1 + Real.log Y) := by gcongr
    _ ≤ 3 * (1 + Real.log Y) := by gcongr

lemma Zq230 (c a : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in Filter.atTop, c * Real.log L ≤ L ^ a := by
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, |c| * (2 / a) ≤ L ^ (a / 2) :=
    (tendsto_rpow_atTop (by linarith : 0 < a / 2)).eventually_ge_atTop _
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
  have hL0 : 0 < L := by linarith
  have h2 := Real.log_le_rpow_div hL0.le (by linarith : 0 < a / 2)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have h3 : c * Real.log L ≤ |c| * Real.log L := by gcongr; exact le_abs_self c
  have h4 : L ^ a = L ^ (a / 2) * L ^ (a / 2) := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have h5 : |c| * Real.log L ≤ |c| * (L ^ (a / 2) / (a / 2)) := by gcongr
  have h6 : |c| * (L ^ (a / 2) / (a / 2)) = (|c| * (2 / a)) * L ^ (a / 2) := by
    field_simp
  have h7 : (|c| * (2 / a)) * L ^ (a / 2) ≤ L ^ (a / 2) * L ^ (a / 2) := by
    gcongr
  linarith

lemma Zq350 (B : ℝ) (hB : 1 ≤ B) (q₀ : ℕ) :
    ∀ᶠ L : ℝ in Filter.atTop,
      1 < Real.log L ∧ L ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 ∧
      B * L ^ (-(1 / 10 : ℝ)) * Real.log L ≤ 1 ∧
      8 + (3 * B + 1) * Real.log L ≤ L ^ (-(1 / 10 : ℝ)) * (20 * L / Real.log L) ∧
      Real.exp 1 ≤ 20 * L / Real.log L ∧ (q₀ : ℝ) ≤ Real.exp (20 * L / Real.log L) ∧
      L ^ B ≤ (20 * L / Real.log L) ^ (B + 1) ∧
      4 * L ^ (-(1 / 10 : ℝ)) ≤ Real.exp (-(7 / 100) * Real.log L) / 200 := by
  have e1 := Filter.eventually_gt_atTop (Real.exp 1)
  have e2 : ∀ᶠ L : ℝ in Filter.atTop, 4 ≤ L ^ (1 / 10 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop _
  have e3 := Zq230 B (1 / 10) (by norm_num)
  have e4 := Zq230 (3 * B + 9) (9 / 20) (by norm_num)
  have e5 := Zq230 1 (9 / 20) (by norm_num)
  have e6 := Zq230 1 (1 / 2) (by norm_num)
  have e7 : ∀ᶠ L : ℝ in Filter.atTop, ((q₀ : ℝ) + 3) / 20 ≤ L ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop _
  have e8 := Zq230 1 (1 / (B + 1)) (by positivity)
  have e9 : ∀ᶠ L : ℝ in Filter.atTop, 800 ≤ L ^ (3 / 100 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 100)).eventually_ge_atTop _
  filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with L h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hL0 : 0 < L := lt_trans (Real.exp_pos 1) h1
  have hu : 1 < Real.log L := (Real.lt_log_iff_exp_lt hL0).mpr h1
  have hu0 : 0 < Real.log L := by linarith
  have hρ : L ^ (-(1 / 10 : ℝ)) = (L ^ (1 / 10 : ℝ))⁻¹ := Real.rpow_neg hL0.le _
  have hρ0 : 0 < L ^ (-(1 / 10 : ℝ)) := Real.rpow_pos_of_pos hL0 _
  have hP : 0 < L ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hρℓ : L ^ (-(1 / 10 : ℝ)) * (20 * L / Real.log L) = 20 * L ^ (9 / 10 : ℝ) / Real.log L := by
    have : L ^ (9 / 10 : ℝ) = L ^ (-(1 / 10 : ℝ)) * L ^ (1 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    rw [this, Real.rpow_one]; ring
  have hℓ : 20 * L ^ (1 / 2 : ℝ) ≤ 20 * L / Real.log L := by
    have : L = L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    rw [le_div_iff₀ hu0]
    have h6' : Real.log L ≤ L ^ (1 / 2 : ℝ) := by simpa using h6
    calc 20 * L ^ (1 / 2 : ℝ) * Real.log L ≤ 20 * L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by gcongr
      _ = 20 * L := by rw [mul_assoc, ← this]
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ]
    rw [inv_le_comm₀ hP (by norm_num)]
    linarith
  · have : B * Real.log L ≤ L ^ (1 / 10 : ℝ) := h3
    calc B * L ^ (-(1 / 10 : ℝ)) * Real.log L = L ^ (-(1 / 10 : ℝ)) * (B * Real.log L) := by ring
      _ ≤ L ^ (-(1 / 10 : ℝ)) * L ^ (1 / 10 : ℝ) := by gcongr
      _ = 1 := by rw [hρ]; field_simp
  · rw [hρℓ, le_div_iff₀ hu0]
    have h4' : (3 * B + 9) * Real.log L ≤ L ^ (9 / 20 : ℝ) := h4
    have h5' : Real.log L ≤ L ^ (9 / 20 : ℝ) := by simpa using h5
    have hsq : (3 * B + 9) * Real.log L * Real.log L ≤ L ^ (9 / 20 : ℝ) * L ^ (9 / 20 : ℝ) := by
      gcongr
    have hLL : L ^ (9 / 20 : ℝ) * L ^ (9 / 20 : ℝ) = L ^ (9 / 10 : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hLpos : 0 ≤ L ^ (9 / 10 : ℝ) := by positivity
    nlinarith [hsq, hLL, hu, hB, hLpos]
  · have : (q₀ : ℝ) + 3 ≤ 20 * L ^ (1 / 2 : ℝ) := by linarith
    have h3' := Real.exp_one_lt_d9
    have hq : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
    linarith
  · have : (q₀ : ℝ) + 3 ≤ 20 * L ^ (1 / 2 : ℝ) := by linarith
    have := Real.add_one_le_exp (20 * L / Real.log L)
    have hq : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
    linarith
  · have h8' : Real.log L ≤ L ^ (1 / (B + 1)) := by simpa using h8
    have hB1 : (0 : ℝ) ≤ B + 1 := by linarith
    have hup : Real.log L ^ (B + 1) ≤ L := by
      calc Real.log L ^ (B + 1) ≤ (L ^ (1 / (B + 1))) ^ (B + 1) :=
            Real.rpow_le_rpow hu0.le h8' hB1
        _ = L := by
          rw [← Real.rpow_mul hL0.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
    have hupos : 0 < Real.log L ^ (B + 1) := Real.rpow_pos_of_pos hu0 _
    have hLu : L / Real.log L ≤ 20 * L / Real.log L := by
      gcongr; linarith
    calc L ^ B = L ^ (B + 1) / L := by
          rw [Real.rpow_add_one hL0.ne', mul_div_cancel_right₀ _ hL0.ne']
      _ ≤ L ^ (B + 1) / Real.log L ^ (B + 1) := by
          gcongr
      _ = (L / Real.log L) ^ (B + 1) := (Real.div_rpow hL0.le hu0.le _).symm
      _ ≤ (20 * L / Real.log L) ^ (B + 1) := Real.rpow_le_rpow (by positivity) hLu hB1
  · have hexp : Real.exp (-(7 / 100) * Real.log L) = L ^ (-(1 / 10 : ℝ)) * L ^ (3 / 100 : ℝ) := by
      rw [← Real.rpow_add hL0, Real.rpow_def_of_pos hL0]
      congr 1; ring
    rw [hexp]
    have : 800 * L ^ (-(1 / 10 : ℝ)) ≤ L ^ (-(1 / 10 : ℝ)) * L ^ (3 / 100 : ℝ) := by
      nlinarith [h9, hρ0]
    linarith

lemma w3a_h1 (B : ℝ) (hB : 1 ≤ B) (q₀ : ℕ)
    (hW2 : ∀ q : ℕ, q₀ ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ (B + 1)) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ M N : ℕ, N ≤ q →
        Real.exp (20 * Real.log q / Real.log (Real.log q)) ≤ N →
        ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
          (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(Real.log q / Real.log N)) / 200))
    (Q : ℕ) (ρ ℓ : ℝ) (hρ : 0 < ρ)
    (hu : 1 < Real.log (Real.log Q))
    (hℓdef : ℓ = 20 * Real.log Q / Real.log (Real.log Q))
    (hℓ1 : Real.exp 1 ≤ ℓ) (hq₀ : (q₀ : ℝ) ≤ Real.exp ℓ)
    (hLB : Real.log Q ^ B ≤ ℓ ^ (B + 1))
    (hθ : 4 * ρ ≤ Real.exp (-(7 / 100) * Real.log (Real.log Q)) / 200)
    (c : ℕ) [NeZero c] (χ : DirichletCharacter ℂ c) (hprim : χ.IsPrimitive)
    (hsq : Squarefree c) (hcQ : c ≤ Q)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) ≤ Real.log Q ^ B)
    (M N : ℕ) (hN : Real.exp ℓ ≤ N) (hNc : N < c) :
    ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod c)‖ ≤ (N : ℝ) ^ (1 - 4 * ρ) := by
  set L := Real.log Q with hL
  set u := Real.log L with hu_def
  have hu0 : 0 < u := by linarith
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (Real.exp_pos 1) hℓ1
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (Real.exp_pos ℓ) hN
  have hNc' : (N : ℝ) < c := by exact_mod_cast hNc
  have hc0 : (0 : ℝ) < c := by linarith
  have hQ0 : (0 : ℝ) < Q := by
    have : (0 : ℕ) < Q := lt_of_lt_of_le (NeZero.pos c) hcQ
    exact_mod_cast this
  have hcQ' : (c : ℝ) ≤ Q := by exact_mod_cast hcQ
  have hlc_ge : ℓ ≤ Real.log c := by
    rw [Real.le_log_iff_exp_le hc0]; linarith
  have hlc_le : Real.log c ≤ L := Real.log_le_log hc0 hcQ'
  have hq₀c : q₀ ≤ c := by
    have : (q₀ : ℝ) ≤ c := by linarith
    exact_mod_cast this
  have hprimes : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) ≤ Real.log c ^ (B + 1) := by
    intro p hp hpc
    calc (p : ℝ) ≤ L ^ B := hpr p hp hpc
      _ ≤ ℓ ^ (B + 1) := hLB
      _ ≤ Real.log c ^ (B + 1) := Real.rpow_le_rpow hℓ0.le hlc_ge (by linarith)
  have hmono : 20 * Real.log c / Real.log (Real.log c) ≤ ℓ := by
    have he : Real.exp 1 ≤ Real.log c := hℓ1.trans hlc_ge
    have hlogc : 0 < Real.log c := lt_of_lt_of_le (Real.exp_pos 1) he
    have hanti := Real.log_div_self_antitoneOn he (hℓ1.trans hlc_ge |>.trans hlc_le) hlc_le
    have hL1 : Real.exp 1 ≤ L := he.trans hlc_le
    have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL1
    have hloglogc : 0 < Real.log (Real.log c) := by
      rw [Real.log_pos_iff hlogc.le]
      exact lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) he
    simp only at hanti
    rw [hℓdef, div_le_div_iff₀ hloglogc hu0]
    rw [div_le_div_iff₀ hLpos hlogc] at hanti
    nlinarith [hanti]
  have hexp : Real.exp (20 * Real.log c / Real.log (Real.log c)) ≤ N :=
    (Real.exp_le_exp.mpr hmono).trans hN
  have hW := hW2 c hq₀c hsq hprimes χ hprim M N hNc.le hexp
  refine hW.trans ?_
  have hN1 : (1 : ℝ) ≤ N := by
    have := Real.add_one_le_exp ℓ
    linarith
  refine Real.rpow_le_rpow_of_exponent_le hN1 ?_

  have hlogN : ℓ ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; exact hN
  have ht : Real.log c / Real.log N ≤ u / 20 := by
    have hlN0 : 0 < Real.log N := lt_of_lt_of_le hℓ0 hlogN
    rw [div_le_iff₀ hlN0]
    have h1 : Real.log c ≤ L := hlc_le
    have h2 : u / 20 * ℓ = L := by
      rw [hℓdef]; field_simp
    calc Real.log c ≤ L := h1
      _ = u / 20 * ℓ := h2.symm
      _ ≤ u / 20 * Real.log N := by gcongr
  have hlog4 : Real.log 4 ≤ 7 / 5 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2 := Real.log_two_lt_d9
    rw [this]; linarith
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h4 : Real.exp (-(7 / 100) * u) ≤ (4 : ℝ) ^ (-(Real.log c / Real.log N)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply Real.exp_le_exp.mpr
    have h5 : Real.log 4 * (Real.log c / Real.log N) ≤ 7 / 5 * (u / 20) := by
      have : 0 ≤ Real.log c / Real.log N := by
        apply div_nonneg
        · exact Real.log_nonneg (by
            have : (1 : ℝ) ≤ c := by
              have := Real.add_one_le_exp ℓ
              have := Real.exp_pos ℓ
              linarith
            exact this)
        · exact Real.log_nonneg hN1
      calc Real.log 4 * (Real.log c / Real.log N) ≤ (7 / 5) * (Real.log c / Real.log N) := by gcongr
        _ ≤ 7 / 5 * (u / 20) := by gcongr
    nlinarith [h5]
  linarith

lemma Zq344 (B L u ρ ℓ X σn P Λ : ℝ) (hB : 1 ≤ B) (hL1 : 1 ≤ L) (hu : u = Real.log L)
    (hu1 : 1 < u) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 4) (hρL : 1 / (3 * ρ) ≤ L) (hℓ0 : 0 < ℓ)
    (hℓL : ℓ ≤ 20 * L) (hX1 : Real.exp ℓ ≤ X) (hX2 : X ≤ Real.exp ℓ + 1)
    (hfin : 8 + (3 * B + 1) * u ≤ ρ * ℓ) (hσ : 0 ≤ σn) (hP0 : 0 ≤ P)
    (hP : P ≤ Real.exp (3 * (1 + B * u)))
    (hΛ : Λ ≤ X ^ ρ * (1 + Real.log X) + σn * (2 * X ^ ρ + 1 / (3 * ρ))) (hΛ0 : 0 ≤ Λ) :
    P * Λ ≤ (σn + 2) * Real.exp (2 * (ρ * ℓ)) := by
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos ℓ) hX1
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have heℓ : 1 ≤ Real.exp ℓ := Real.one_le_exp hℓ0.le
  have hXe : X ≤ Real.exp (ℓ + 1) := by
    rw [Real.exp_add]; nlinarith
  have hXρ : X ^ ρ ≤ Real.exp (ρ * ℓ + 1) := by
    calc X ^ ρ ≤ (Real.exp (ℓ + 1)) ^ ρ := Real.rpow_le_rpow hX0.le hXe hρ0.le
      _ = Real.exp ((ℓ + 1) * ρ) := by rw [← Real.exp_mul]
      _ ≤ Real.exp (ρ * ℓ + 1) := by
          apply Real.exp_le_exp.mpr; nlinarith
  have hlogX : Real.log X ≤ ℓ + 1 := by
    have := Real.log_le_log hX0 hXe
    rwa [Real.log_exp] at this
  set E := Real.exp (ρ * ℓ + 1) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by nlinarith)
  have hXρ0 : 0 ≤ X ^ ρ := by positivity
  have h1 : X ^ ρ * (1 + Real.log X) ≤ E * (ℓ + 2) := by
    have hl : 0 ≤ 1 + Real.log X := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ X by linarith)
      linarith
    calc X ^ ρ * (1 + Real.log X) ≤ E * (1 + Real.log X) := by gcongr
      _ ≤ E * (ℓ + 2) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : σn * (2 * X ^ ρ + 1 / (3 * ρ)) ≤ σn * (E * (2 + L)) := by
    gcongr
    nlinarith
  have h3 : Λ ≤ (σn + 1) * (E * (ℓ + 2 + L)) := by
    have hE0 : 0 ≤ E := by linarith
    nlinarith [mul_nonneg hE0 hL0.le, mul_nonneg (mul_nonneg hσ hE0) hℓ0.le]
  have h4 : ℓ + 2 + L ≤ Real.exp (u + 4) := by
    have hexp4 : (23 : ℝ) ≤ Real.exp 4 := by
      have h : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h]
      have := Real.exp_one_gt_d9
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7) (by linarith : (2.7 : ℝ) ≤ Real.exp 1) 4]
    rw [Real.exp_add, hu, Real.exp_log hL0]
    nlinarith
  have h5 : Λ ≤ (σn + 1) * (E * Real.exp (u + 4)) := by
    refine h3.trans ?_
    gcongr
  have hPΛ : P * Λ ≤ Real.exp (3 * (1 + B * u)) * ((σn + 1) * (E * Real.exp (u + 4))) :=
    mul_le_mul hP h5 hΛ0 (Real.exp_pos _).le
  refine hPΛ.trans ?_
  have : Real.exp (3 * (1 + B * u)) * ((σn + 1) * (E * Real.exp (u + 4))) =
      (σn + 1) * Real.exp (ρ * ℓ + 1 + (u + 4) + 3 * (1 + B * u)) := by
    rw [hE]; simp only [Real.exp_add]; ring
  rw [this]
  have h6 : Real.exp (ρ * ℓ + 1 + (u + 4) + 3 * (1 + B * u)) ≤ Real.exp (2 * (ρ * ℓ)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have := Real.exp_pos (2 * (ρ * ℓ))
  nlinarith

noncomputable def ρW (Q : ℝ) : ℝ := Real.log Q ^ (-(1 / 10 : ℝ))
noncomputable def ℓW (Q : ℝ) : ℝ := 20 * Real.log Q / Real.log (Real.log Q)

def LStrip (Q : ℕ) (B : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) →
    ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ∀ s : ℂ, 1 - ρW Q ≤ s.re →
      ‖χ.LFunction s‖ ≤ (‖s‖ + 2) * Real.exp (2 * ρW Q * ℓW Q)

theorem Zq349 (B : ℝ) (hB : 1 ≤ B)
    (hW2 : ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ (B + 1)) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ M N : ℕ, N ≤ q →
        Real.exp (20 * Real.log q / Real.log (Real.log q)) ≤ N →
        ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
          (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(Real.log q / Real.log N)) / 200)) :
    ∀ᶠ Q : ℕ in Filter.atTop, LStrip Q B := by
  obtain ⟨q₀, hq₀⟩ := hW2
  have hev := Zq350 B hB q₀
  have hQ : ∀ᶠ Q : ℕ in Filter.atTop, (fun L : ℝ => 1 < Real.log L ∧
      L ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 ∧
      B * L ^ (-(1 / 10 : ℝ)) * Real.log L ≤ 1 ∧
      8 + (3 * B + 1) * Real.log L ≤ L ^ (-(1 / 10 : ℝ)) * (20 * L / Real.log L) ∧
      Real.exp 1 ≤ 20 * L / Real.log L ∧ (q₀ : ℝ) ≤ Real.exp (20 * L / Real.log L) ∧
      L ^ B ≤ (20 * L / Real.log L) ^ (B + 1) ∧
      4 * L ^ (-(1 / 10 : ℝ)) ≤ Real.exp (-(7 / 100) * Real.log L) / 200) (Real.log Q) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually hev
  filter_upwards [hQ] with Q hQf
  obtain ⟨hu, hρ4, hBρ, hfin, hℓ1, hqexp, hLB, hθ⟩ := hQf
  intro d _ hdQ hsq hpr χ hχ s hs
  set L := Real.log Q with hL
  set u := Real.log L with hu_def
  have hρdef : ρW Q = L ^ (-(1 / 10 : ℝ)) := rfl
  have hℓdef : ℓW Q = 20 * L / u := rfl
  set ρ := ρW Q with hρ
  set ℓ := ℓW Q with hℓ
  have hL0 : 0 < L := lt_of_le_of_ne (Real.log_natCast_nonneg Q) (fun h => by
    have h' : u = 0 := by rw [hu_def, ← h]; simp
    linarith)
  have hL1 : Real.exp 1 < L := (Real.lt_log_iff_exp_lt hL0).mp hu
  have hLge1 : 1 ≤ L := by have := Real.add_one_le_exp 1; linarith
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hρ1 : ρ ≤ 1 / 4 := hρ4
  have hu0 : 0 < u := by linarith
  have hℓ0 : 0 < ℓ := by rw [hℓdef]; positivity
  have hℓL : ℓ ≤ 20 * L := by
    rw [hℓdef]; exact div_le_self (by positivity) hu.le
  have hρL : 1 / (3 * ρ) ≤ L := by
    have h1 : 1 / (3 * ρ) ≤ 1 / ρ := by
      apply one_div_le_one_div_of_le hρ0; linarith
    have h2 : 1 / ρ = L ^ (1 / 10 : ℝ) := by
      rw [hρdef, Real.rpow_neg hL0.le, one_div, inv_inv]
    have h3 : L ^ (1 / 10 : ℝ) ≤ L := by
      calc L ^ (1 / 10 : ℝ) ≤ L ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hLge1 (by norm_num)
        _ = L := Real.rpow_one L
    linarith

  haveI hcne : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
  set c := χ.conductor with hc
  set χs := χ.primitiveCharacter with hχs
  have hcd : c ∣ d := χ.conductor_dvd_level
  have hχs1 : χs ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, ← hχs, h]
    exact DirichletCharacter.changeLevel_one hcd
  have hfac : χ.LFunction s = χs.LFunction s *
      ∏ p ∈ d.primeFactors, (1 - χs (p : ZMod c) * ((p : ℂ)) ^ (-s)) := by
    have := DirichletCharacter.LFunction_changeLevel hcd χs (s := s) (Or.inl hχs1)
    rwa [χ.changeLevel_primitiveCharacter] at this
  have hsqc : Squarefree c := hsq.squarefree_of_dvd hcd
  have hcQ : c ≤ Q := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hcd).trans hdQ
  have hprc : ∀ p : ℕ, p.Prime → p ∣ c → (p : ℝ) ≤ L ^ B :=
    fun p hp hpc => hpr p hp (hpc.trans hcd)

  have hY1 : 1 ≤ L ^ B := Real.one_le_rpow hLge1 (by linarith)
  have hYρ : (L ^ B) ^ ρ ≤ Real.exp 1 := by
    rw [← Real.rpow_mul hL0.le, Real.rpow_def_of_pos hL0]
    apply Real.exp_le_exp.mpr
    have : B * L ^ (-(1 / 10 : ℝ)) * u ≤ 1 := hBρ
    rw [hρdef]; nlinarith [this]
  have hE := Zq351 d c χs ρ (L ^ B) hρ0 hY1 hYρ
    (fun p hp => hpr p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) s hs
  rw [Real.log_rpow hL0] at hE

  set N₀ : ℕ := ⌈Real.exp ℓ⌉₊ with hN₀
  have hN₀1 : Real.exp ℓ ≤ N₀ := Nat.le_ceil _
  have hN₀2 : (N₀ : ℝ) ≤ Real.exp ℓ + 1 := (Nat.ceil_lt_add_one (Real.exp_pos ℓ).le).le
  have hN₀pos : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ N₀ := (Real.one_le_exp hℓ0.le).trans hN₀1
    exact_mod_cast this
  have h1 : ∀ M N : ℕ, N₀ ≤ N → N < c →
      ‖∑ n ∈ Finset.Ioc M (M + N), χs (n : ZMod c)‖ ≤ (N : ℝ) ^ (1 - 4 * ρ) := by
    intro M N hN hNc
    have hNr : Real.exp ℓ ≤ N := hN₀1.trans (by exact_mod_cast hN)
    exact w3a_h1 B hB q₀ hq₀ Q ρ ℓ hρ0 hu hℓdef hℓ1 hqexp hLB hθ c χs
      χ.primitiveCharacter_isPrimitive hsqc hcQ hprc M N hNr hNc
  have hS := Zq318 c χs hχs1 N₀ ρ hρ1 h1
  have hΛ := Zq348 c χs hχs1 N₀ hN₀pos ρ hρ0 hρ1 hS s hs
  have hfin' : 8 + (3 * B + 1) * u ≤ ρ * ℓ := hfin
  have key := Zq344 B L u ρ ℓ (N₀ : ℝ) ‖s‖ ‖∏ p ∈ d.primeFactors, (1 - χs (p : ZMod c) * ((p : ℂ)) ^ (-s))‖
    ‖χs.LFunction s‖ hB hLge1 rfl hu hρ0 hρ1 hρL hℓ0 hℓL hN₀1 hN₀2 hfin' (norm_nonneg _)
    (norm_nonneg _) hE hΛ (norm_nonneg _)
  rw [hfac, norm_mul, mul_comm, mul_assoc 2 ρ ℓ]
  exact key
end
section
noncomputable section

open Complex DirichletCharacter Filter Topology

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect

theorem Zq80 {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (Λ n : ℂ)) s = -deriv riemannZeta s / riemannZeta s := by
  simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs

theorem Zq50 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => χ n * (Λ n : ℂ)) s =
      -deriv (LFunction χ) s / LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs, deriv_LFunction_eq_deriv_LSeries χ hs]
  exact LSeries_twist_vonMangoldt_eq χ hs

def Zq355 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n

end RHDirect

end

noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage3RealAnalyticLandau

def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

theorem Zq108 (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

theorem Zq172 (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma Zq149 (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [Zq108 a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma Zq110 (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by rw [ae_iff]; simp
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  exact (congrArg (· * φ' t) (Zq108 a k ht.1.le (lt_of_le_of_ne ht.2 hne))).symm

theorem Zq192 (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)

  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := Zq110 a m (hc.mono hsub_u)
      have hval_step := Zq149 a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le

  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [Zq108 a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

theorem Zq181 (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t := by
      exact (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1))) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := Zq192 a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

theorem Zq21 {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

theorem Zq70 {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := Zq21 hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_ (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

theorem Zq60 {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => 1 + s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  have hd := Zq70 hE hC hbd hs
  exact (differentiableAt_const (1 : ℂ)).add
    (differentiableAt_id.mul hd.differentiableAt) |>.differentiableWithinAt

theorem Zq145 {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by

  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]

  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring

  have hint := Zq21 (Zq172 a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := Zq181 a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

theorem Zq120 {a : ℕ → ℂ} {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t) {s : ℂ} (hs : 1 < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s - 1 / (s - 1) =
      1 + s * ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) := by
  have hs1 : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha_pow : (-s).re < -1 := by simp; linarith
  have hlin_int : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_cpow_of_lt ha_pow zero_lt_one).congr_fun (fun t ht => ?_)
      measurableSet_Ioi
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    dsimp only
    rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
  have hlin_val : ∫ t in Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (-s - 1) = 1 / (s - 1) := by
    have hcongr : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (-s - 1))
        (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := fun t ht => by
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
      dsimp only
      rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_cpow_of_lt ha_pow zero_lt_one, Complex.ofReal_one, Complex.one_cpow]
    have h1s : -s + 1 = -(s - 1) := by ring
    rw [h1s]; field_simp
  have hstep_int : IntegrableOn (fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
    Zq21 (Zq172 a)
      (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs
  have hL := Zq145
    (fun t ht => by simpa [Real.rpow_one] using hbd t ht) hs hsum
  have hsub_eq : ∫ t in Ioi (1 : ℝ), (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1) =
      (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) - 1 / (s - 1) := by
    have hpt : (fun t : ℝ => (stepSum a t - (t : ℂ)) * (t : ℂ) ^ (-s - 1)) =
        fun t : ℝ => stepSum a t * (t : ℂ) ^ (-s - 1) - (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
      funext t; ring
    rw [hpt, integral_sub hstep_int hlin_int, hlin_val]
  rw [hL, hsub_eq]
  field_simp
  ring

end RHDirect.Stage3RealAnalyticLandau

end

noncomputable section

open Complex DirichletCharacter Finset RHDirect

open scoped ArithmeticFunction.vonMangoldt

namespace RHDirect.Stage3ZeroFreeRegion

def Zq4 (s : ℂ) : ℂ :=
  -deriv riemannZeta s / riemannZeta s

def Zq3 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s

theorem Zq43 {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have hns : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h1 : Complex.normSq z = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have h2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rw [Complex.normSq_apply] at h1
    linarith
  have hsq : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]
    ring
  rw [hsq]
  nlinarith [sq_nonneg (1 + z.re)]

theorem Zq25 {s : ℂ} (hs : 1 < s.re) :
    Zq4 s = LSeries (fun n => (Λ n : ℂ)) s :=
  (RHDirect.Zq80 hs).symm

theorem Zq10 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Zq3 χ s = LSeries (fun n => χ n * (Λ n : ℂ)) s :=
  (RHDirect.Zq50 χ hs).symm

private lemma Zq59 (f : ℕ → ℂ) (σ t : ℝ) (n : ℕ) :
    LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => f m * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_add _ _ hnC, Complex.cpow_neg]
    ring

theorem Zq94 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    3 * Zq3 (1 : DirichletCharacter ℂ q) (σ : ℂ) +
      4 * Zq3 χ ((σ : ℂ) + I * (t : ℂ)) +
      Zq3 (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ)) =
    LSeries (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ) := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  rw [Zq10 (1 : DirichletCharacter ℂ q) hs0,
      Zq10 χ hs1,
      Zq10 (χ ^ 2) hs2]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : LSeriesSummable (fun n => χ n * (Λ n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs1
  have hsum2 : LSeriesSummable (fun n => (χ ^ 2) n * (Λ n : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) :=
    (χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n :=
    fun n => Zq59 _ σ t n
  have hterm2 : ∀ n, LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact Zq59 _ σ (2 * t) n
  have hsum1' : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum1.congr hterm1
  have hsum2' : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    hsum2.congr hterm2
  unfold LSeries
  rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1'.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1'.mul_left 4)).tsum_add hsum2']
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn, ↓reduceIte]
    ring

private lemma Zq91 {f : ℕ → ℂ} (hf : Summable f)
    (hre : ∀ n, 0 ≤ (f n).re) : 0 ≤ (∑' n, f n).re := by
  have hsum_re : Summable (fun n => (f n).re) := Complex.reCLM.summable hf
  have heq : (∑' n, f n).re = ∑' n, (f n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hf
  rw [heq]
  exact tsum_nonneg hre

private lemma Zq186 {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(I * (t : ℂ))).re = 0 := by simp
  rw [hre, Real.rpow_zero]

theorem Zq102 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Zq3 (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
        4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Zq3 (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hre_comb :
      3 * (Zq3 (1 : DirichletCharacter ℂ q) (σ : ℂ)).re +
          4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
          (Zq3 (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * Zq3 (1 : DirichletCharacter ℂ q) (σ : ℂ) +
          4 * Zq3 χ ((σ : ℂ) + I * (t : ℂ)) +
          Zq3 (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
    simp
  rw [hre_comb, Zq94 χ hσ t]
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hsum0 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs0
  have hsum1 : Summable (fun n =>
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr (fun n => Zq59 _ σ t n)
  have hsum2 : Summable (fun n =>
      LSeries.term (fun m => (χ ^ 2) m * (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) := by
    refine ((χ ^ 2).LSeriesSummable_twist_vonMangoldt hs2).congr fun n => ?_
    have h2 : (σ : ℂ) + 2 * I * (t : ℂ) = (σ : ℂ) + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
    have h2' : -(2 * I * (t : ℂ)) = -(I * ((2 * t : ℝ) : ℂ)) := by push_cast; ring
    rw [h2, h2']
    exact Zq59 _ σ (2 * t) n
  have hsumm : Summable (LSeries.term (fun n => (Λ n : ℂ) *
      (3 * (1 : DirichletCharacter ℂ q) n +
        4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
        (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ))))) (σ : ℂ)) := by
    refine (((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2).congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      ring
  refine Zq91 hsumm fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · simp only [LSeries.term, hn.ne', ↓reduceIte]
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    rw [hcpow, div_eq_mul_inv, ← Complex.ofReal_inv]
    have hcoeff :
        ((Λ n : ℂ) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
          ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)).re =
        (Λ n * ((n : ℝ) ^ σ)⁻¹) *
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re := by
      have hreorder :
          (Λ n : ℂ) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) *
            ((((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ) =
          (((Λ n * ((n : ℝ) ^ σ)⁻¹ : ℝ) : ℂ)) *
            (3 * (1 : DirichletCharacter ℂ q) n +
              4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
              (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
        push_cast; ring
      rw [hreorder, Complex.re_ofReal_mul]
    rw [hcoeff]
    refine mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (inv_nonneg.mpr (Real.rpow_nonneg hnR.le σ))) ?_
    by_cases hu : IsUnit (n : ZMod q)
    · set z : ℂ := χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz_sq : (χ ^ 2) (n : ZMod q) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        have hpow2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = ((n : ℂ) ^ (-(I * (t : ℂ)))) ^ 2 := by
          rw [sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
          congr 1; ring
        rw [sq, MulChar.mul_apply, hpow2]
        dsimp only [z]
        ring
      have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := MulChar.one_apply hu
      have hz_norm : ‖z‖ ≤ 1 := by
        rw [norm_mul, Zq186 hn t, mul_one]
        exact χ.norm_le_one _
      have hre_z :
          (3 * (1 : DirichletCharacter ℂ q) n +
            4 * χ n * (n : ℂ) ^ (-(I * (t : ℂ))) +
            (χ ^ 2) n * (n : ℂ) ^ (-(2 * I * (t : ℂ)))).re =
          3 + 4 * z.re + (z ^ 2).re := by
        rw [h1, hz_sq]
        have h4 : 4 * χ (n : ZMod q) * (n : ℂ) ^ (-(I * (t : ℂ))) = 4 * z := by
          dsimp only [z]; ring
        rw [h4]
        simp
      rw [hre_z]
      exact Zq43 hz_norm
    · rw [MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu, MulChar.map_nonunit _ hu]
      simp

theorem Zq81 {q : ℕ} [NeZero q] {σ : ℝ} (hσ : 1 < σ) :
    (Zq3 (1 : DirichletCharacter ℂ q) (σ : ℂ)).re ≤ (Zq4 (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [Zq10 (1 : DirichletCharacter ℂ q) hs, Zq25 hs]
  have hsum1 : LSeriesSummable (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ) :=
    (1 : DirichletCharacter ℂ q).LSeriesSummable_twist_vonMangoldt hs
  have hsumZ : LSeriesSummable (fun n => (Λ n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hdiff : 0 ≤ (LSeries (fun n => (Λ n : ℂ)) (σ : ℂ) -
      LSeries (fun n => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (σ : ℂ)).re := by
    unfold LSeries
    rw [← Summable.tsum_sub hsumZ hsum1]
    refine Zq91 (Summable.sub hsumZ hsum1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn.ne', ↓reduceIte]
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
      rw [hcpow]
      by_cases hu : IsUnit (n : ZMod q)
      · rw [MulChar.one_apply hu, one_mul, sub_self, Complex.zero_re]
      · rw [MulChar.map_nonunit _ hu, zero_mul, zero_div, sub_zero, ← Complex.ofReal_div,
          Complex.ofReal_re]
        exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)
  simpa [Complex.sub_re] using hdiff

theorem Zq78 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Zq4 (σ : ℂ)).re +
        4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Zq3 (χ ^ 2) ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have h1 := Zq102 χ hσ t
  have h2 := Zq81 (q := q) hσ
  linarith

end RHDirect.Stage3ZeroFreeRegion

end

noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage5ZetaZeroFree

theorem Zq152 {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  have hA_nonneg : 0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]

  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono

  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

theorem Zq115 {f : ℂ → ℂ} {z₀ : ℂ} {M R : ℝ}
    (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M) :
    ‖deriv f z₀‖ ≤ (2 / R) * (M - (f z₀).re) := by
  have hd : HasDerivAt f (deriv f z₀) z₀ :=
    (hf.differentiableAt (Metric.ball_mem_nhds z₀ hR)).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => ‖(f (z₀ + (t : ℂ)) - f z₀) / (t : ℂ)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 ‖deriv f z₀‖) := by
    have h1 : Tendsto (fun w : ℂ => (f (z₀ + w) - f z₀) / w) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv f z₀)) := by
      have hs := hd.tendsto_slope_zero
      refine hs.congr' (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h2 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    exact (h1.comp h2).norm
  have hlim_rhs : Tendsto (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 / R) * (M - (f z₀).re))) := by
    have hcont : ContinuousAt (fun t : ℝ => (2 / (R - t)) * (M - (f z₀).re)) 0 := by
      have hsub : ContinuousAt (fun t : ℝ => R - t) 0 := continuousAt_const.sub continuousAt_id
      have hne : R - (0 : ℝ) ≠ 0 := by simpa using hR.ne'
      exact ((continuousAt_const.div hsub hne).mul continuousAt_const)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlim hlim_rhs ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with t ht
  have ht0 : 0 < t := ht.1
  have htR : t < R := ht.2
  have hbc := Zq152 hR htR hf hre
    (z := z₀ + (t : ℂ)) (r := t) (by simp [Real.norm_of_nonneg ht0.le])
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0]
  have hmul : (2 / (R - t)) * (M - (f z₀).re) * t = (2 * t / (R - t)) * (M - (f z₀).re) := by
    ring
  linarith

def Zq0 (s₀ : ℂ) (R : ℝ) (ρ z : ℂ) : ℂ :=
  (R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))

lemma Zq54 {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : ‖z - s₀‖ ≤ R) :
    (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀) ≠ 0 := by
  intro h0
  have heq : (R : ℂ) ^ 2 = starRingEnd ℂ (ρ - s₀) * (z - s₀) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj] at hn
  have hlt : ‖ρ - s₀‖ * ‖z - s₀‖ < R ^ 2 := by nlinarith [norm_nonneg (ρ - s₀), norm_nonneg (z - s₀)]
  linarith

theorem Zq107 {s₀ ρ z : ℂ} {R : ℝ}
    (hR : 0 < R) (hρ : ‖ρ - s₀‖ < R) (hz : z ∈ Metric.sphere s₀ R) :
    ‖Zq0 s₀ R ρ z‖ = 1 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hz
  have hden := Zq54 hR hρ hz.le
  unfold Zq0
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]

  have hsq : ‖(R : ℂ) * (z - ρ)‖ ^ 2 = ‖(R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    set a : ℂ := ρ - s₀
    set w : ℂ := z - s₀
    have hzr : z - ρ = w - a := by simp [a, w]
    have hw_sq : Complex.normSq w = R ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, hz]
    rw [hzr, map_mul, Complex.normSq_ofReal]
    have h1 : Complex.normSq (w - a) = Complex.normSq w - 2 * (w * starRingEnd ℂ a).re + Complex.normSq a := by
      rw [Complex.normSq_sub, Complex.normSq_apply, Complex.normSq_apply]
      simp [Complex.mul_re]; ring
    have h2 : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) =
        R ^ 4 - 2 * R ^ 2 * (w * starRingEnd ℂ a).re + Complex.normSq a * Complex.normSq w := by
      rw [Complex.normSq_sub, map_pow, Complex.normSq_ofReal, map_mul, Complex.normSq_conj]
      have hre : ((R : ℂ) ^ 2 * starRingEnd ℂ (starRingEnd ℂ a * w)).re =
          R ^ 2 * (w * starRingEnd ℂ a).re := by
        rw [map_mul, Complex.conj_conj]
        have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hR2, Complex.re_ofReal_mul]
        have hconj : (a * starRingEnd ℂ w).re = (w * starRingEnd ℂ a).re := by
          have := Complex.conj_re (a * starRingEnd ℂ w)
          rw [map_mul, Complex.conj_conj, mul_comm] at this
          exact this.symm
        rw [hconj]
      rw [hre]; ring
    rw [h1, h2, hw_sq]; ring
  nlinarith [norm_nonneg ((R : ℂ) * (z - ρ)),
    norm_nonneg ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))]

theorem Zq62 {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    Zq0 s₀ R ρ s₀ = -(ρ - s₀) / (R : ℂ) := by
  unfold Zq0
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem Zq103 {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    ‖Zq0 s₀ R ρ s₀‖ = ‖ρ - s₀‖ / R := by
  rw [Zq62 hR, norm_div, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le]

theorem Zq36 {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) :
    HasDerivAt (Zq0 s₀ R ρ)
      (1 / (R : ℂ) - (ρ - s₀) * starRingEnd ℂ (ρ - s₀) / (R : ℂ) ^ 3) s₀ := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hnum : HasDerivAt (fun z : ℂ => (R : ℂ) * (z - ρ)) (R : ℂ) s₀ := by
    simpa using ((hasDerivAt_id s₀).sub_const ρ).const_mul (R : ℂ)
  have hden : HasDerivAt (fun z : ℂ => (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))
      (-(starRingEnd ℂ (ρ - s₀))) s₀ := by
    have h1 := ((hasDerivAt_id s₀).sub_const s₀).const_mul (starRingEnd ℂ (ρ - s₀))
    simpa using (hasDerivAt_const s₀ ((R : ℂ) ^ 2)).fun_sub h1
  have hden_ne : (R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (s₀ - s₀) ≠ 0 := by
    simp [pow_ne_zero 2 hRne]
  refine (hnum.div hden hden_ne).congr_deriv ?_
  simp only [sub_self, mul_zero, sub_zero]
  field_simp [hRne]
  ring

theorem Zq142 {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀ =
      1 / (s₀ - ρ) - starRingEnd ℂ (s₀ - ρ) / (R : ℂ) ^ 2 := by
  rw [(Zq36 hR).deriv, Zq62 hR]
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hsub : s₀ - ρ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hsub' : ρ - s₀ ≠ 0 := sub_ne_zero.mpr hne
  have hneg : starRingEnd ℂ (ρ - s₀) = -starRingEnd ℂ (s₀ - ρ) := by
    rw [← map_neg]; congr 1; ring
  rw [hneg]
  field_simp [hRne, hsub, hsub']
  ring

theorem Zq13 {s₀ ρ : ℂ} {R : ℝ} (hR : 0 < R) (hne : ρ ≠ s₀) :
    (deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀).re =
      (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2) := by
  rw [Zq142 hR hne, Complex.sub_re, one_div, Complex.inv_re,
    Complex.normSq_eq_norm_sq]
  have hR2 : ((R : ℂ) ^ 2) = ((R ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hR2, Complex.div_ofReal_re, Complex.conj_re]
  ring

lemma Zq22 {s₀ ρ : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ρ ≠ s₀) (hρR : ‖ρ - s₀‖ < R) (hre : ρ.re ≤ s₀.re) :
    0 ≤ (deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀).re := by
  rw [Zq13 hR hne]
  have hpos : 0 < ‖s₀ - ρ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hnorm_lt : ‖s₀ - ρ‖ < R := by rwa [norm_sub_rev]
  have h1 : 1 / R ^ 2 ≤ 1 / ‖s₀ - ρ‖ ^ 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ (sq_pos_of_pos hpos) (pow_le_pow_left₀ hpos.le hnorm_lt.le 2)
  exact mul_nonneg (by simp [hre]) (sub_nonneg.mpr h1)

theorem Zq147 {g : ℂ → ℂ} {s₀ : ℂ} {R r M₀ : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hM₀ : ∀ z ∈ Metric.sphere s₀ R, ‖g z‖ ≤ M₀) :
    ∃ (L : List ℂ) (h : ℂ → ℂ),
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
      (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
      (∀ z ∈ Metric.closedBall s₀ R,
        g z = h z * (L.map (fun ρ => Zq0 s₀ R ρ z)).prod) ∧
      (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
  have hR : 0 < R := lt_trans hr hrR
  set q : ℝ := R / r with hq_def
  have hq1 : 1 < q := (one_lt_div hr).mpr hrR
  have hg0_pos : 0 < ‖g s₀‖ := norm_pos_iff.mpr hg0

  obtain ⟨N, hN⟩ : ∃ N : ℕ, M₀ < ‖g s₀‖ * q ^ N := by
    have hev := (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually
      (Filter.eventually_gt_atTop (M₀ / ‖g s₀‖))
    obtain ⟨N, hN⟩ := hev.exists
    exact ⟨N, by have := (div_lt_iff₀ hg0_pos).mp hN; linarith⟩
  have hfr_sub : frontier (Metric.ball s₀ R) ⊆ Metric.sphere s₀ R := by
    intro z hz
    rw [Metric.mem_sphere]
    have hcl : z ∈ Metric.closedBall s₀ R := by
      rw [← closure_ball s₀ hR.ne']
      exact hz.1
    have hnot : z ∉ Metric.ball s₀ R := by
      rw [← interior_eq_iff_isOpen.mpr Metric.isOpen_ball]
      exact hz.2
    rw [Metric.mem_closedBall] at hcl
    rw [Metric.mem_ball, not_lt] at hnot
    exact le_antisymm hcl hnot

  have hpeel : ∀ (n : ℕ) (f : ℂ → ℂ),
      AnalyticOnNhd ℂ f (Metric.closedBall s₀ R) →
      f s₀ ≠ 0 →
      (∀ z ∈ Metric.sphere s₀ R, ‖f z‖ ≤ M₀) →
      M₀ < ‖f s₀‖ * q ^ n →
      ∃ (L : List ℂ) (h : ℂ → ℂ),
        (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀) ∧
        AnalyticOnNhd ℂ h (Metric.closedBall s₀ R) ∧
        (∀ z ∈ Metric.closedBall s₀ r, h z ≠ 0) ∧
        (∀ z ∈ Metric.closedBall s₀ R,
          f z = h z * (L.map (fun ρ => Zq0 s₀ R ρ z)).prod) ∧
        (∀ z ∈ Metric.closedBall s₀ R, ‖h z‖ ≤ M₀) := by
    intro n
    induction n with
    | zero =>
      intro f hf _ hfM hlt
      simp only [pow_zero, mul_one] at hlt

      have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
        refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
        rw [closure_ball s₀ hR.ne']
        exact hf.continuousOn
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
        (fun z hz => hfM z (hfr_sub hz))
        (by rw [closure_ball s₀ hR.ne']; exact Metric.mem_closedBall_self hR.le)
      linarith
    | succ k ih =>
      intro f hf hf0 hfM hlt
      by_cases hnz : ∀ z ∈ Metric.closedBall s₀ r, f z ≠ 0
      ·
        have hdc : DiffContOnCl ℂ f (Metric.ball s₀ R) := by
          refine ⟨(hf.mono Metric.ball_subset_closedBall).differentiableOn, ?_⟩
          rw [closure_ball s₀ hR.ne']
          exact hf.continuousOn
        have hmax : ∀ z ∈ Metric.closedBall s₀ R, ‖f z‖ ≤ M₀ := fun z hz =>
          Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
            (fun w hw => hfM w (hfr_sub hw))
            (by rwa [closure_ball s₀ hR.ne'])
        exact ⟨[], f, by simp, hf, hnz, fun z _ => by simp, hmax⟩
      ·
        push Not at hnz
        obtain ⟨ρ, hρ_mem, hρ_zero⟩ := hnz
        have hρ_ne : ρ ≠ s₀ := fun h => hf0 (h ▸ hρ_zero)
        have hρ_norm : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem
        have hρ_lt : ‖ρ - s₀‖ < R := lt_of_le_of_lt hρ_norm hrR
        set f₁ : ℂ → ℂ := fun z =>
          (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ)) * dslope f ρ z
        have hf₁_an : AnalyticOnNhd ℂ f₁ (Metric.closedBall s₀ R) := by

          have hopen_ex : ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall s₀ R ⊆ U ∧
              DifferentiableOn ℂ f U := by
            refine ⟨{z | AnalyticAt ℂ f z}, isOpen_analyticAt ℂ f, fun z hz => hf z hz,
              fun z hz => hz.differentiableAt.differentiableWithinAt⟩
          obtain ⟨U, hU_open, hU_sub, hfU⟩ := hopen_ex
          have hρU : U ∈ 𝓝 ρ :=
            hU_open.mem_nhds (hU_sub (Metric.closedBall_subset_closedBall hrR.le hρ_mem))
          have hdsU : DifferentiableOn ℂ (dslope f ρ) U :=
            (Complex.differentiableOn_dslope hρU).mpr hfU
          have hds_an : AnalyticOnNhd ℂ (dslope f ρ) (Metric.closedBall s₀ R) :=
            (hdsU.analyticOnNhd hU_open).mono hU_sub
          have hlin_an : AnalyticOnNhd ℂ
              (fun z : ℂ => ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ))
              (Metric.closedBall s₀ R) := by
            refine (((analyticOnNhd_const.sub
              (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))).div
              analyticOnNhd_const) fun z _ => Complex.ofReal_ne_zero.mpr hR.ne')
          exact hlin_an.mul hds_an
        have hfac : ∀ z ∈ Metric.closedBall s₀ R, f z = f₁ z * Zq0 s₀ R ρ z := by
          intro z hz
          have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
          have hden := Zq54 hR hρ_lt
            (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
          have hds_eq : (z - ρ) * dslope f ρ z = f z := by
            have := sub_smul_dslope f ρ z
            rw [hρ_zero, sub_zero, smul_eq_mul] at this
            exact this
          dsimp only [f₁, Zq0]
          calc f z = (z - ρ) * dslope f ρ z := hds_eq.symm
            _ = (((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀)) / (R : ℂ) * dslope f ρ z) *
                ((R : ℂ) * (z - ρ) / ((R : ℂ) ^ 2 - starRingEnd ℂ (ρ - s₀) * (z - s₀))) := by
                field_simp [hRne, hden]
        have hf₁0 : f₁ s₀ ≠ 0 := by
          intro h0
          have := hfac s₀ (Metric.mem_closedBall_self hR.le)
          rw [h0, zero_mul] at this
          exact hf0 this
        have hf₁M : ∀ z ∈ Metric.sphere s₀ R, ‖f₁ z‖ ≤ M₀ := by
          intro z hz
          have h1 := congrArg norm (hfac z (Metric.sphere_subset_closedBall hz))
          rw [norm_mul, Zq107 hR hρ_lt hz, mul_one] at h1
          rw [← h1]
          exact hfM z hz
        have hgrowth : ‖f s₀‖ * q ≤ ‖f₁ s₀‖ := by
          have h1 := congrArg norm (hfac s₀ (Metric.mem_closedBall_self hR.le))
          rw [norm_mul, Zq103 hR] at h1
          have hpos_ρ : 0 < ‖ρ - s₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hρ_ne)
          have hle : ‖ρ - s₀‖ / R ≤ r / R := div_le_div_of_nonneg_right hρ_norm hR.le
          have h2 : ‖f s₀‖ ≤ ‖f₁ s₀‖ * (r / R) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          rw [hq_def, mul_div_assoc', div_le_iff₀ hr]
          have h3 := mul_le_mul_of_nonneg_right h2 hR.le
          have h4 : ‖f₁ s₀‖ * (r / R) * R = ‖f₁ s₀‖ * r := by field_simp [hR.ne']
          linarith
        have hlt₁ : M₀ < ‖f₁ s₀‖ * q ^ k := by
          have hq_pow_nonneg : 0 ≤ q ^ k := pow_nonneg (by positivity) k
          calc M₀ < ‖f s₀‖ * q ^ (k + 1) := hlt
            _ = (‖f s₀‖ * q) * q ^ k := by rw [pow_succ']; ring
            _ ≤ ‖f₁ s₀‖ * q ^ k := mul_le_mul_of_nonneg_right hgrowth hq_pow_nonneg
        obtain ⟨L₁, h, hL₁, hh_an, hh_nz, hh_eq, hh_M⟩ := ih f₁ hf₁_an hf₁0 hf₁M hlt₁
        refine ⟨ρ :: L₁, h, ?_, hh_an, hh_nz, ?_, hh_M⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact ⟨hρ_mem, hρ_ne⟩
          · exact hL₁ w hw'
        · intro z hz
          rw [hfac z hz, hh_eq z hz, List.map_cons, List.prod_cons]
          ring
  obtain ⟨L, h, hL, hh_an, hh_nz, hh_eq, hh_M⟩ := hpeel N g hg hg0 hM₀ hN
  refine ⟨L, h, ?_, ?_, hh_an, hh_nz, hh_eq, hh_M⟩
  · intro ρ hρ
    obtain ⟨hρ_mem, hρ_ne⟩ := hL ρ hρ
    refine ⟨hρ_mem, hρ_ne, ?_⟩
    rw [hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)]
    have hzero_fac : Zq0 s₀ R ρ ρ = 0 := by simp [Zq0]
    have hprod_zero : (L.map (fun w => Zq0 s₀ R w ρ)).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨ρ, hρ, hzero_fac⟩)
    rw [hprod_zero, mul_zero]
  · intro ρ hρ_mem hρ_zero
    have hprod := hh_eq ρ (Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    rw [hρ_zero] at hprod
    have h0 : (L.map (fun w => Zq0 s₀ R w ρ)).prod = 0 :=
      (mul_eq_zero.mp hprod.symm).resolve_left (hh_nz ρ hρ_mem)
    obtain ⟨w, hwL, hBw⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
    have hden := Zq54 hR
      (lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL w hwL).1) hrR)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using
        Metric.closedBall_subset_closedBall hrR.le hρ_mem)
    unfold Zq0 at hBw
    have hnum : (R : ℂ) * (ρ - w) = 0 := (div_eq_zero_iff.mp hBw).resolve_right hden
    have hρw : ρ = w := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left
      (Complex.ofReal_ne_zero.mpr hR.ne'))
    exact hρw ▸ hwL

theorem Zq119 {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K :=
        ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring

  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) + (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu => hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

theorem Zq163 {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => Zq119 hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩

  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
      hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma Zq146 {s₀ : ℂ} {L : List ℂ} {F : ℂ → ℂ → ℂ} {F' : ℂ → ℂ}
    (hd : ∀ ρ ∈ L, HasDerivAt (F ρ) (F' ρ) s₀)
    (hnz : ∀ ρ ∈ L, F ρ s₀ ≠ 0) :
    HasDerivAt (fun z => (L.map (fun ρ => F ρ z)).prod)
      ((L.map (fun ρ => F ρ s₀)).prod * (L.map (fun ρ => F' ρ / F ρ s₀)).sum) s₀ := by
  induction L with
  | nil => simp [hasDerivAt_const]
  | cons a t ih =>
    have ha_d : HasDerivAt (F a) (F' a) s₀ := hd a (List.mem_cons_self ..)
    have ha_nz : F a s₀ ≠ 0 := hnz a (List.mem_cons_self ..)
    have ht_ih := ih (fun ρ hρ => hd ρ (List.mem_cons_of_mem a hρ))
      (fun ρ hρ => hnz ρ (List.mem_cons_of_mem a hρ))
    have hfun : (fun z => ((a :: t).map (fun ρ => F ρ z)).prod) =
        fun z => F a z * (t.map (fun ρ => F ρ z)).prod := by
      funext z; simp
    rw [hfun]
    refine (ha_d.fun_mul ht_ih).congr_deriv ?_
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    field_simp [ha_nz]

theorem Zq77 {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖) :
    ∃ L : List ℂ,
      (∀ ρ ∈ L, ρ ∈ Metric.closedBall s₀ r ∧ ρ ≠ s₀ ∧ g ρ = 0) ∧
      (∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ ∈ L) ∧
      (-deriv g s₀ / g s₀).re ≤
        (2 / r) * Real.log M -
          (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, h, hL, hL_cov, hh_an, hh_nz, hh_eq, hh_M⟩ :=
    Zq147 hr hrR hg hg0
      (fun z hz => hbd z (Metric.sphere_subset_closedBall hz))

  have hprod_le_one : ‖(L.map (fun ρ => Zq0 s₀ R ρ s₀)).prod‖ ≤ 1 := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, ‖ρ - s₀‖ ≤ R) →
        ‖(l.map (fun ρ => Zq0 s₀ R ρ s₀)).prod‖ ≤ 1 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.prod_cons, norm_mul]
        have ha : ‖Zq0 s₀ R a s₀‖ ≤ 1 := by
          rw [Zq103 hR]
          exact (div_le_one hR).mpr (hl a (List.mem_cons_self ..))
        have ht := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))
        nlinarith [norm_nonneg (Zq0 s₀ R a s₀),
          norm_nonneg (t.map (fun ρ => Zq0 s₀ R ρ s₀)).prod]
    refine haux L fun ρ hρ => ?_
    have h1 : ‖ρ - s₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using (hL ρ hρ).1
    exact h1.trans hrR.le
  have hh0_ge : ‖g s₀‖ ≤ ‖h s₀‖ := by
    have h1 := congrArg norm (hh_eq s₀ (Metric.mem_closedBall_self hR.le))
    rw [norm_mul] at h1
    rw [h1]
    exact mul_le_of_le_one_right (norm_nonneg _) hprod_le_one
  have hh0_ne : h s₀ ≠ 0 := hh_nz s₀ (Metric.mem_closedBall_self hr.le)
  have hh0_pos : 0 < ‖h s₀‖ := norm_pos_iff.mpr hh0_ne

  have hh_diff : DifferentiableOn ℂ h (Metric.ball s₀ r) :=
    (hh_an.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrR.le))).differentiableOn
  obtain ⟨Log, hLog0, hLog_d, hLog_exp⟩ :=
    Zq163 hr hh_diff (fun z hz => hh_nz z (Metric.ball_subset_closedBall hz))
  have hLog_diff : DifferentiableOn ℂ Log (Metric.ball s₀ r) :=
    fun z hz => (hLog_d z hz).differentiableAt.differentiableWithinAt
  have hLog_re : ∀ z ∈ Metric.ball s₀ r, (Log z).re ≤ Real.log M := by
    intro z hz
    have h1 : Real.exp (Log z).re = ‖h z / h s₀‖ := by
      rw [← Complex.norm_exp, hLog_exp z hz]
    have h2 : ‖h z / h s₀‖ ≤ M := by
      rw [norm_div, div_le_iff₀ hh0_pos]
      have hhz : ‖h z‖ ≤ M * ‖g s₀‖ :=
        hh_M z (Metric.closedBall_subset_closedBall hrR.le (Metric.ball_subset_closedBall hz))
      have hM0 : 0 ≤ M := by linarith
      exact hhz.trans (mul_le_mul_of_nonneg_left hh0_ge hM0)
    have h3 : (Log z).re = Real.log ‖h z / h s₀‖ := by
      rw [← h1, Real.log_exp]
    rw [h3]
    have hpos : 0 < ‖h z / h s₀‖ := by
      rw [norm_div]
      exact div_pos (norm_pos_iff.mpr (hh_nz z (Metric.ball_subset_closedBall hz))) hh0_pos
    exact Real.log_le_log hpos h2
  have hbc_h : ‖deriv h s₀ / h s₀‖ ≤ (2 / r) * Real.log M := by
    have h1 := Zq115 hr hLog_diff hLog_re
    rw [(hLog_d s₀ (Metric.mem_ball_self hr)).deriv, hLog0, Complex.zero_re, sub_zero] at h1
    exact h1

  have hB_nz : ∀ ρ ∈ L, Zq0 s₀ R ρ s₀ ≠ 0 := by
    intro ρ hρ
    rw [Zq62 hR]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hL ρ hρ).2.1))
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hP_d := Zq146 (s₀ := s₀) (L := L)
    (F := fun ρ z => Zq0 s₀ R ρ z)
    (F' := fun ρ => deriv (Zq0 s₀ R ρ) s₀)
    (fun ρ _ => (Zq36 hR).congr_deriv
      (Zq36 hR).deriv.symm)
    hB_nz
  have hh_at : HasDerivAt h (deriv h s₀) s₀ :=
    (hh_an s₀ (Metric.mem_closedBall_self hR.le)).differentiableAt.hasDerivAt
  have hmul_d := hh_at.fun_mul hP_d
  have hEq_nhds : g =ᶠ[𝓝 s₀] fun z => h z * (L.map (fun ρ => Zq0 s₀ R ρ z)).prod := by
    filter_upwards [Metric.closedBall_mem_nhds s₀ hR] with z hz
    exact hh_eq z hz
  have hg_d : deriv g s₀ =
      deriv h s₀ * (L.map (fun ρ => Zq0 s₀ R ρ s₀)).prod +
      h s₀ * ((L.map (fun ρ => Zq0 s₀ R ρ s₀)).prod *
        (L.map (fun ρ => deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀)).sum) := by
    rw [hEq_nhds.deriv_eq, hmul_d.deriv]
  have hP_ne : (L.map (fun ρ => Zq0 s₀ R ρ s₀)).prod ≠ 0 :=
    List.prod_ne_zero (by
      intro hmem
      obtain ⟨ρ, hρL, h0⟩ := List.mem_map.mp hmem
      exact hB_nz ρ hρL h0)
  have hlogd : deriv g s₀ / g s₀ =
      deriv h s₀ / h s₀ +
        (L.map (fun ρ => deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀)).sum := by
    rw [hg_d, hh_eq s₀ (Metric.mem_closedBall_self hR.le)]
    field_simp [hh0_ne, hP_ne]
  have hre_sum :
      ((L.map (fun ρ => deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀)).sum).re =
      (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    have hmap_re : ∀ (l : List ℂ), (∀ ρ ∈ l, ρ ≠ s₀) →
        ((l.map (fun ρ => deriv (Zq0 s₀ R ρ) s₀ / Zq0 s₀ R ρ s₀)).sum).re =
        (l.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a t ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, Complex.add_re]
        rw [Zq13 hR (hl a (List.mem_cons_self ..)),
          ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ))]
    exact hmap_re L (fun ρ hρ => (hL ρ hρ).2.1)
  have hneg_le : (-(deriv h s₀ / h s₀)).re ≤ (2 / r) * Real.log M := by
    rw [Complex.neg_re]
    have h1 := (abs_le.mp (Complex.abs_re_le_norm (deriv h s₀ / h s₀))).1
    linarith
  refine ⟨L, hL, hL_cov, ?_⟩
  have hneg_eq : -deriv g s₀ / g s₀ = -(deriv g s₀ / g s₀) := by ring
  rw [hneg_eq, hlogd, neg_add, Complex.add_re, Complex.neg_re, Complex.neg_re, hre_sum]
  rw [Complex.neg_re] at hneg_le
  linarith

theorem Zq144 {g : ℂ → ℂ} {s₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re) :
    (-deriv g s₀ / g s₀).re ≤ (2 / r) * Real.log M := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, _, hle⟩ := Zq77 hr hrR hM hg hg0 hbd
  have hsum_nonneg :
      0 ≤ (L.map (fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2))).sum := by
    refine List.sum_nonneg ?_
    intro x hx
    obtain ⟨ρ, hρL, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    rw [← Zq13 hR hρ_ne]
    exact Zq22 hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  linarith

theorem Zq143 {g : ℂ → ℂ} {s₀ ρ₀ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₀_mem : ρ₀ ∈ Metric.closedBall s₀ r) (hρ₀_zero : g ρ₀ = 0) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₀).re / R ^ 2 - (1 / (s₀ - ρ₀)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := Zq77 hr hrR hM hg hg0 hbd
  have hρ₀L : ρ₀ ∈ L := hL_cov ρ₀ hρ₀_mem hρ₀_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nonneg : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← Zq13 hR hρ_ne]
    exact Zq22 hR hρ_ne hρR (hzeros ρ hρ_mem hρ_zero)
  have hterm_le : φ ρ₀ ≤ (L.map φ).sum := by
    have haux : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₀ ∈ l → φ ρ₀ ≤ (l.map φ).sum := by
      intro l
      induction l with
      | nil => intro _ h; simp at h
      | cons a t ih =>
        intro hl hmem
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmem with rfl | ht
        · have ht_nn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun x hx => by
            obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hx
            exact hl ρ (List.mem_cons_of_mem _ hρt)
          linarith
        · have ha_nn : 0 ≤ φ a := hl a (List.mem_cons_self ..)
          have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem a hρ)) ht
          linarith
    exact haux L hφ_nonneg hρ₀L
  have hφ_eq : φ ρ₀ = (1 / (s₀ - ρ₀)).re - (s₀ - ρ₀).re / R ^ 2 := by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ₀)).re = (s₀ - ρ₀).re / ‖s₀ - ρ₀‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  linarith

def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

lemma Zq45 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

lemma Zq46 (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

lemma Zq53 {t : ℝ} (ht : 0 ≤ t) : ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Zq45 ht)]
  exact (Zq46 t).le

lemma Zq20 : Measurable fractNat :=
  measurable_id.sub (measurable_from_top.comp Nat.measurable_floor)

private lemma Zq185 (t : ℝ) :
    Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
  unfold Stage3RealAnalyticLandau.stepSum
  simp

private lemma Zq133 :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {(1 : ℂ)}) := by

  set U : Set ℂ := {s : ℂ | 0 < s.re} \ {(1 : ℂ)}
  have h2U : (2 : ℂ) ∈ U := by
    refine ⟨by norm_num, ?_⟩
    intro h; have := congrArg Complex.re h; norm_num at this
  have hseg : ∀ a b : ℂ, a ∈ U → b ∈ U →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * a + (t : ℂ) * b ∈ U) →
      JoinedIn U a b := by
    intro a b ha hb hmem
    refine ⟨{
      toFun := fun t => (1 - ((t : ℝ) : ℂ)) * a + ((t : ℝ) : ℂ) * b
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, fun t => hmem t t.2⟩
  have hjoin2 : ∀ z ∈ U, JoinedIn U z (2 : ℂ) := by
    intro z hz
    have hz_re : 0 < z.re := hz.1
    have hz_ne : z ≠ 1 := hz.2
    by_cases him : z.im = 0
    · by_cases hgt : 1 < z.re
      · refine hseg z 2 hz h2U fun t ht => ?_
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = (1 - t) * z.re + 2 * t := by
          simp [Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re by rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
        intro h1
        have h1' : ((1 - (t : ℂ)) * z + (t : ℂ) * 2).re = 1 := by
          rw [Set.mem_singleton_iff] at h1; rw [h1, Complex.one_re]
        rw [hre] at h1'
        have hnn : 0 ≤ (1 - t) * (z.re - 1) := mul_nonneg (by linarith [ht.2]) (by linarith)
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · linarith
        · nlinarith
      ·
        have hlt : z.re < 1 := lt_of_le_of_ne (le_of_not_gt hgt) fun heq =>
          hz_ne (Complex.ext heq (by simpa using him))
        have hzI : z + I ∈ U := by
          refine ⟨by simpa using hz_re, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp [him] at this
        have h2I : (2 : ℂ) + I ∈ U := by
          refine ⟨by norm_num, ?_⟩
          intro h1; have := congrArg Complex.im h1; simp at this
        have h1 : JoinedIn U z (z + I) := hseg z (z + I) hz hzI fun t ht => by
          have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re = z.re := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * (z + I)).re by rw [hre]; exact hz_re, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; linarith
        have h2 : JoinedIn U (z + I) (2 + I) := hseg (z + I) (2 + I) hzI h2I fun t ht => by
          have hre : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re = (1 - t) * z.re + 2 * t := by
            simp [Complex.mul_re]; ring
          have him' : ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).im = 1 := by
            simp [Complex.mul_im, him]
          refine ⟨show 0 < ((1 - (t : ℂ)) * (z + I) + (t : ℂ) * (2 + I)).re by
            rw [hre]; nlinarith [ht.1, ht.2], ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; norm_num at this
        have h3 : JoinedIn U (2 + I) 2 := hseg (2 + I) 2 h2I h2U fun t ht => by
          have hre : ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re = 2 := by
            simp [Complex.mul_re]; ring
          refine ⟨show 0 < ((1 - (t : ℂ)) * (2 + I) + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
          intro h1; rw [Set.mem_singleton_iff] at h1
          have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
        exact (h1.trans h2).trans h3
    ·
      set w : ℂ := (2 : ℂ) + I * (z.im : ℂ)
      have hw : w ∈ U := by
        refine ⟨by simp [w], ?_⟩
        intro h1; have := congrArg Complex.re h1; simp [w] at this
      have h1 : JoinedIn U z w := hseg z w hz hw fun t ht => by
        have hre : ((1 - (t : ℂ)) * z + (t : ℂ) * w).re = (1 - t) * z.re + 2 * t := by
          simp [w, Complex.mul_re]; ring
        have him' : ((1 - (t : ℂ)) * z + (t : ℂ) * w).im = z.im := by
          simp [w, Complex.mul_im]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * z + (t : ℂ) * w).re by
          rw [hre]; rcases eq_or_lt_of_le ht.1 with rfl | ht0 <;> nlinarith [ht.1, ht.2], ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.im h1; rw [him', Complex.one_im] at this; exact him this
      have h2 : JoinedIn U w 2 := hseg w 2 hw h2U fun t ht => by
        have hre : ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re = 2 := by
          simp [w, Complex.mul_re]; ring
        refine ⟨show 0 < ((1 - (t : ℂ)) * w + (t : ℂ) * 2).re by rw [hre]; norm_num, ?_⟩
        intro h1; rw [Set.mem_singleton_iff] at h1
        have := congrArg Complex.re h1; rw [hre, Complex.one_re] at this; norm_num at this
      exact h1.trans h2
  have hpc : IsPathConnected U := ⟨2, h2U, fun z hz => (hjoin2 z hz).symm⟩
  exact hpc.isConnected.isPreconnected

theorem Zq24 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s - 1 / (s - 1) =
      1 - s * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {(1 : ℂ)}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hLHS_an : AnalyticOnNhd ℂ (fun z : ℂ => riemannZeta z - 1 / (z - 1)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU_open
    have hz1 : z ≠ 1 := hz.2
    exact ((differentiableAt_riemannZeta hz1).sub
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id).sub (differentiableAt_const 1))
        (sub_ne_zero.mpr hz1))).differentiableWithinAt
  have hE_meas : Measurable (fun t : ℝ => -((fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Zq20).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖-((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Zq53 (zero_le_one.trans ht)
  have hRHS_an : AnalyticOnNhd ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) U := by
    have h1 := Stage3RealAnalyticLandau.Zq60 hE_meas zero_le_one hE_bd
    have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ), (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
      funext z
      have hneg : (fun t : ℝ => (-((fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
          fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by funext t; ring
      rw [hneg, integral_neg]
      ring
    rw [hEq] at h1
    exact h1.mono (fun z hz => hz.1)
  have hEq_gt1 : ∀ z : ℂ, 1 < z.re →
      riemannZeta z - 1 / (z - 1) =
        1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    intro z hz
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) z = riemannZeta z := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) z := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hz
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t := by
      intro t ht
      rw [Zq185, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := Stage3RealAnalyticLandau.Zq120 hbd_step hz hsum
    rw [hL_eq] at hmel
    rw [hmel]
    have hpt : (fun t : ℝ => (Stage3RealAnalyticLandau.stepSum (fun _ : ℕ => (1 : ℂ)) t - (t : ℂ)) *
          (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t
      rw [Zq185]
      unfold fractNat
      push_cast
      ring
    rw [hpt, integral_neg]
    ring
  have hEv : (fun z : ℂ => riemannZeta z - 1 / (z - 1)) =ᶠ[𝓝 (2 : ℂ)]
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact hEq_gt1 z hz
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, fun h => by
    have := congrArg Complex.re h; norm_num at this⟩
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an Zq133
    h2U hEv ⟨hs, hs1⟩

lemma Zq159 {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ ≤ a ^ (-s.re) / s.re := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hre : -s.re - 1 < -1 := by linarith
  have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-s.re - 1)) (Ioi a) :=
    integrableOn_Ioi_rpow_of_lt hre ha0
  have hint_val : ∫ t in Ioi a, t ^ (-s.re - 1) = a ^ (-s.re) / s.re := by
    rw [integral_Ioi_rpow_of_lt hre ha0]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1]; field_simp [hs.ne']
  calc ‖∫ t in Ioi a, ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi a, ‖((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi a, t ^ (-s.re - 1) := by
        refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi fun t ht => ?_
        · have hint_full : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) :=
            Stage3RealAnalyticLandau.Zq21
              (Complex.measurable_ofReal.comp Zq20)
              (fun u hu => by simpa [Real.rpow_zero] using Zq53 (zero_le_one.trans hu)) hs
          exact (hint_full.mono_set (Ioi_subset_Ioi ha)).norm
        · have ht0 : 0 < t := ha0.trans ht
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          have hre' : (-s - 1).re = -s.re - 1 := by simp
          rw [hre']
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq53 ht0.le)
    _ = a ^ (-s.re) / s.re := hint_val

theorem Zq76 {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta (σ : ℂ)).im = 0 ∧
    1 / (σ - 1) ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hem := Zq24 hs0 hs1
  have hreal_int : ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) =
      (((∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    exact Complex.ofRealCLM.integral_comp_comm (by
      have hre : -σ - 1 < -1 := by linarith
      refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
        ((Zq20.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (Zq45 ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le)
  have hzeta_real : riemannZeta (σ : ℂ) =
      (((1 / (σ - 1) + 1 - σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) : ℝ) : ℂ)) := by
    have h1 : riemannZeta (σ : ℂ) =
        1 / ((σ : ℂ) - 1) + 1 - (σ : ℂ) * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1) := by
      linear_combination hem
    rw [h1, hreal_int]
    push_cast; rfl
  have hint_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_nonneg (Zq45 ht0.le) (Real.rpow_nonneg ht0.le _)
  have hint_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
    have hre : -σ - 1 < -1 := by linarith
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt hre zero_lt_one
    have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
      refine hint_dom.mono' ((Zq20.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
      rw [Real.norm_of_nonneg (mul_nonneg (Zq45 ht0.le) (Real.rpow_nonneg ht0.le _))]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le
    have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
      rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
      have h1 : -σ - 1 + 1 = -σ := by ring
      rw [h1]; field_simp [(by linarith : σ ≠ 0)]
    rw [← hval]
    refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le
  rw [hzeta_real, Complex.ofReal_im, Complex.ofReal_re]
  have hσ_pos : 0 < σ := by linarith
  have hσ1_ne : σ - 1 ≠ 0 := by linarith
  have hupper : 1 / (σ - 1) + 1 = σ / (σ - 1) := by field_simp [hσ1_ne]; ring
  have hmul_le : σ * ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hint_le hσ_pos.le
    rw [mul_one_div_cancel hσ_pos.ne'] at h1
    exact h1
  refine ⟨rfl, ?_, ?_⟩
  · linarith
  · linarith [mul_nonneg hσ_pos.le hint_nn]

private lemma Zq69 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

private lemma Zq220 (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

theorem Zq100 {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re ∧
    (riemannZeta (σ : ℂ)).re ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have h1 : ‖riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    refine Zq69 (fun n => ?_) hσ t
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [ArithmeticFunction.zeta_apply, hn]
  have h2 : ‖1 / riemannZeta ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
    have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
    rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hmul
    have hinv : 1 / riemannZeta ((σ : ℂ) + I * (t : ℂ)) =
        LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
      have hne : riemannZeta ((σ : ℂ) + I * (t : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re hs.le
      rw [div_eq_iff hne, mul_comm, hmul]
    rw [hinv]
    exact Zq69 Zq220 hσ t
  exact ⟨h1, h2, (Zq76 hσ).2.2⟩

theorem Zq75 {σ : ℝ} (hσ : 1 < σ) :
    (Stage3ZeroFreeRegion.Zq4 (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
  have hs0 : 0 < (σ : ℂ).re := by simp; linarith
  have hs1 : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp Zq20
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht; simpa [Real.rpow_zero] using Zq53 (zero_le_one.trans ht)

  have hI_d := Stage3RealAnalyticLandau.Zq70 hE_meas zero_le_one hE_bd hs0
  have hEq : riemannZeta =ᶠ[𝓝 (σ : ℂ)] fun z : ℂ =>
      1 / (z - 1) + 1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {(1 : ℂ)}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs0, hs1⟩] with z hz
    linear_combination Zq24 hz.1 hz.2
  have hpole_d : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-1 / ((σ : ℂ) - 1) ^ 2) (σ : ℂ) := by
    have h1 := ((hasDerivAt_id' (σ : ℂ)).sub_const 1).inv (sub_ne_zero.mpr hs1)
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [one_div])).congr_deriv ?_
    ring
  have hzeta_d : deriv riemannZeta (σ : ℂ) =
      -1 / ((σ : ℂ) - 1) ^ 2 -
        (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)) -
        (σ : ℂ) * (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))) := by
    rw [hEq.deriv_eq]
    have h1 := (hpole_d.add_const (1 : ℂ)).fun_sub ((hasDerivAt_id' (σ : ℂ)).fun_mul hI_d)
    rw [h1.deriv]
    ring

  have hint_real1 : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
    have hre : -σ - 1 < -1 := by linarith
    refine (integrableOn_Ioi_rpow_of_lt hre zero_lt_one).mono'
      ((Zq20.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (Zq45 ht0.le) (Real.rpow_nonneg ht0.le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le
  have hreal1 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)).re =
      ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))
        (fun t : ℝ => (((fractNat t * t ^ (-σ - 1) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le, Complex.ofReal_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real1
    simpa [Complex.ofRealCLM_apply] using congrArg Complex.re hcomm
  have hint_real2 : IntegrableOn (fun t : ℝ => -(fractNat t * Real.log t * t ^ (-σ - 1))) (Ioi (1 : ℝ)) := by
    set e : ℝ := (σ - 1) / 2
    have he0 : 0 < e := by dsimp only [e]; linarith
    have hre : e - σ - 1 < -1 := by dsimp only [e]; linarith
    refine ((integrableOn_Ioi_rpow_of_lt hre zero_lt_one).const_mul e⁻¹).mono'
      (((Zq20.mul Real.measurable_log).mul (measurable_id.pow_const _)).neg.aestronglyMeasurable) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Zq45 ht0.le)
      (Real.log_nonneg ht1.le)) (Real.rpow_nonneg ht0.le _))]
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    have hcomb : t ^ e * t ^ (-σ - 1) = t ^ (e - σ - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have h1 : fractNat t * Real.log t ≤ 1 * (e⁻¹ * t ^ e) :=
      mul_le_mul (Zq46 t).le hlog (Real.log_nonneg ht1.le) zero_le_one
    calc fractNat t * Real.log t * t ^ (-σ - 1)
        ≤ (1 * (e⁻¹ * t ^ e)) * t ^ (-σ - 1) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg ht0.le _)
      _ = e⁻¹ * (t ^ e * t ^ (-σ - 1)) := by ring
      _ = e⁻¹ * t ^ (e - σ - 1) := by rw [hcomb]
  have hreal2 : (∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) *
        (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1))).re =
      -(∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
    have hpt : EqOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) *
          (-(Real.log t : ℂ) * (t : ℂ) ^ (-(σ : ℂ) - 1)))
        (fun t : ℝ => (((-(fractNat t * Real.log t * t ^ (-σ - 1)) : ℝ) : ℂ))) (Ioi (1 : ℝ)) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      dsimp only
      have hexp : -(σ : ℂ) - 1 = (((-σ - 1 : ℝ) : ℂ)) := by push_cast; ring
      rw [hexp, ← Complex.ofReal_cpow ht0.le]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt]
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint_real2
    simpa [Complex.ofRealCLM_apply, integral_neg] using congrArg Complex.re hcomm
  have hneg_deriv_re : (-deriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) ^ 2 + 1 / σ := by
    have h1 : (-deriv riemannZeta (σ : ℂ)).re =
        1 / (σ - 1) ^ 2 +
          (∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1)) -
          σ * (∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1)) := by
      rw [hzeta_d]
      have hp : (1 / ((σ : ℂ) - 1) ^ 2).re = 1 / (σ - 1) ^ 2 := by
        have hcast : ((σ : ℂ) - 1) ^ 2 = ((((σ - 1) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
        rw [hcast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [neg_sub, Complex.sub_re, Complex.re_ofReal_mul, hreal1, hreal2]
      have hp' : (-1 / ((σ : ℂ) - 1) ^ 2).re = -(1 / (σ - 1) ^ 2) := by
        rw [neg_div, Complex.neg_re, hp]
      rw [hp']
      ring
    rw [h1]
    have hint1_le : ∫ t in Ioi (1 : ℝ), fractNat t * t ^ (-σ - 1) ≤ 1 / σ := by
      have hre : -σ - 1 < -1 := by linarith
      have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt hre zero_lt_one
      have hint_f : IntegrableOn (fun t : ℝ => fractNat t * t ^ (-σ - 1)) (Ioi (1 : ℝ)) := by
        refine hint_dom.mono' ((Zq20.mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        change ‖fractNat t * t ^ (-σ - 1)‖ ≤ t ^ (-σ - 1)
        rw [Real.norm_of_nonneg (mul_nonneg (Zq45 ht0.le) (Real.rpow_nonneg ht0.le _))]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le
      have hval : ∫ t in Ioi (1 : ℝ), t ^ (-σ - 1) = 1 / σ := by
        rw [integral_Ioi_rpow_of_lt hre zero_lt_one, Real.one_rpow]
        have h2 : -σ - 1 + 1 = -σ := by ring
        rw [h2]; field_simp [(by linarith : σ ≠ 0)]
      rw [← hval]
      refine setIntegral_mono_on hint_f hint_dom measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Zq46 t).le
    have hint2_nn : 0 ≤ ∫ t in Ioi (1 : ℝ), fractNat t * Real.log t * t ^ (-σ - 1) := by
      refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      have ht1 : 1 < t := ht
      have ht0 : 0 < t := zero_lt_one.trans ht1
      exact mul_nonneg (mul_nonneg (Zq45 ht0.le) (Real.log_nonneg ht1.le))
        (Real.rpow_nonneg ht0.le _)
    nlinarith

  obtain ⟨hz_im, hz_ge, _⟩ := Zq76 hσ
  have hz_pos : 0 < (riemannZeta (σ : ℂ)).re := lt_of_lt_of_le (by positivity) hz_ge
  have hz_eq : riemannZeta (σ : ℂ) = (((riemannZeta (σ : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hz_im])
  unfold Stage3ZeroFreeRegion.Zq4
  rw [hz_eq, Complex.div_ofReal_re]
  have hσ1_pos : 0 < σ - 1 := by linarith
  have hσ_pos : 0 < σ := by linarith
  calc (-deriv riemannZeta (σ : ℂ)).re / (riemannZeta (σ : ℂ)).re
      ≤ (1 / (σ - 1) ^ 2 + 1 / σ) / (1 / (σ - 1)) := by
        refine div_le_div₀ (by positivity) hneg_deriv_re (by positivity) hz_ge
    _ = 1 / (σ - 1) + (σ - 1) / σ := by
        field_simp [hσ1_pos.ne', hσ_pos.ne']
    _ ≤ 1 / (σ - 1) + 1 := by
        have hfrac : (σ - 1) / σ ≤ 1 := (div_le_one hσ_pos).mpr (by linarith)
        linarith

end RHDirect.Stage5ZetaZeroFree
end

noncomputable section

open Complex MeasureTheory Set Filter Topology

open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace RHDirect.Stage6EffectivePNT

def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ),
      ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

def Zq90 (z : ℂ) : ℂ :=
  -deriv zetaReg z / zetaReg z

theorem Zq26 {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  unfold zetaReg
  rw [← Stage5ZetaZeroFree.Zq24 hz hz1]
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hne]
  ring

theorem Zq178 : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => -((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) :=
    (Complex.measurable_ofReal.comp Stage5ZetaZeroFree.Zq20).neg
  have hE_bd : ∀ t : ℝ, 1 ≤ t →
      ‖-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [norm_neg, Real.rpow_zero, mul_one]
    exact Stage5ZetaZeroFree.Zq53 (zero_le_one.trans ht)
  have hH_an := Stage3RealAnalyticLandau.Zq60 hE_meas zero_le_one hE_bd
  have hEq : (fun z : ℂ => 1 + z * ∫ t in Ioi (1 : ℝ),
        (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
      fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) := by
    funext z
    have hneg : (fun t : ℝ => (-((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ)) * (t : ℂ) ^ (-z - 1)) =
        fun t : ℝ => -(((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) := by
      funext t; ring
    rw [hneg, integral_neg]; ring
  rw [hEq] at hH_an
  have hH_diff : DifferentiableOn ℂ
      (fun z : ℂ => 1 - z * ∫ t in Ioi (1 : ℝ),
        ((Stage5ZetaZeroFree.fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
    hH_an.differentiableOn
  unfold zetaReg
  exact (differentiableOn_const 1).add ((differentiableOn_id.sub (differentiableOn_const 1)).mul hH_diff)

theorem Zq140 {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    Zq90 z = (-deriv riemannZeta z / riemannZeta z) - 1 / (z - 1) := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact Zq26 hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  unfold Zq90
  rw [hderiv_eq, Zq26 hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]
  ring

end RHDirect.Stage6EffectivePNT
end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

lemma Zq116 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖LSeries f ((σ : ℂ) + I * (t : ℂ))‖ ≤ (riemannZeta (σ : ℂ)).re := by
  have hsσ : 1 < (σ : ℂ).re := by simp [hσ]
  have hsum_z : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    have h1 := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ).norm
    refine h1.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply, if_neg hn, Nat.cast_one,
        norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.ofReal_re, if_neg hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have hsum_f : Summable (fun n : ℕ => ‖LSeries.term f ((σ : ℂ) + I * (t : ℂ)) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_z
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)
  have hzeta_re : (riemannZeta (σ : ℂ)).re = ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hsσ]
    unfold LSeries
    have hsumZ := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hsσ
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsumZ]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one,
        Complex.reCLM_apply]
      have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
      rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div,
        Real.rpow_neg hn0.le]
  rw [hzeta_re]
  unfold LSeries
  refine (norm_tsum_le_tsum_norm hsum_f).trans ?_
  refine hsum_f.tsum_le_tsum (fun n => ?_) hsum_z
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((σ : ℂ) + I * (t : ℂ)).re = σ by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (hf n)

lemma Zq155 (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases h : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [norm_pow, norm_neg, norm_one, one_pow]
  · simp [ArithmeticFunction.moebius, h]

lemma Zq72 {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable f s := by
  have hsumZ := (ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs).norm
  apply Summable.of_norm
  refine hsumZ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, ArithmeticFunction.zeta_apply,
      if_neg hn, Nat.cast_one, norm_div, norm_div, norm_one]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

lemma Zq111 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s * LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s = 1 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hf : LSeriesSummable (fun n : ℕ => χ n) s :=
    Zq72 (fun n => χ.norm_le_one n) hs
  have hg : LSeriesSummable (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) s :=
    Zq72 (fun n => by
      rw [norm_mul]
      exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (Zq155 n)) hs
  rw [← LSeries_convolution' hf hg]
  have hconv : LSeries.convolution (fun n : ℕ => χ n)
      (fun n : ℕ => χ n * (ArithmeticFunction.moebius n : ℂ)) =
      fun n : ℕ => if n = 1 then (1 : ℂ) else 0 := by
    funext n
    rw [LSeries.convolution_def]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hsum : ∑ p ∈ n.divisorsAntidiagonal, χ p.1 * (χ p.2 * (ArithmeticFunction.moebius p.2 : ℂ)) =
          χ n * ∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hmul : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
        have hχ : χ p.1 * χ p.2 = χ n := by
          rw [← map_mul, ← Nat.cast_mul, hmul]
        rw [← mul_assoc, hχ]
      dsimp only
      rw [hsum]
      have hmoeb : (∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.2 : ℂ)) =
          if n = 1 then (1 : ℂ) else 0 := by
        have h1 := congrArg (fun (f : ArithmeticFunction ℤ) => (f n : ℂ))
          ArithmeticFunction.coe_zeta_mul_moebius
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply,
          Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_zero,
          Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h1
        convert h1 using 1
        apply Finset.sum_congr rfl
        intro p hp
        have hp1 : p.1 ≠ 0 := by
          intro h0; exact hn (by rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, h0, zero_mul])
        simp [hp1]
      rw [hmoeb]
      split_ifs with h1
      · subst h1; simp
      · simp
  rw [hconv]
  unfold LSeries
  rw [tsum_eq_single 1]
  · simp [LSeries.term]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · simp [LSeries.term, hn0, hn]

lemma Zq205 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ))‖ ≤ σ / (σ - 1) := by
  have hs : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hmul := Zq111 χ hs
  have hne : χ.LFunction ((σ : ℂ) + I * (t : ℂ)) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hinv : 1 / χ.LFunction ((σ : ℂ) + I * (t : ℂ)) =
      LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) ((σ : ℂ) + I * (t : ℂ)) := by
    rw [div_eq_iff hne, mul_comm, hmul]
  rw [hinv]
  refine (Zq116 (fun n => ?_) hσ t).trans (Zq76 hσ).2.2
  rw [norm_mul]
  exact mul_le_one₀ (χ.norm_le_one n) (norm_nonneg _) (Zq155 n)

lemma Zq202 {z : ℂ} (hlo : 1 / 2 ≤ z.re) (hhi : z.re ≤ 2) :
    ‖zetaReg z‖ ≤ 10 * (|z.im| + 4) ^ 2 := by
  have hz0 : 0 < z.re := by linarith
  have htail := Zq159 (a := 1) le_rfl hz0
  rw [Real.one_rpow] at htail
  have htail2 : ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 2 :=
    htail.trans (by rw [div_le_iff₀ hz0]; linarith)
  have hnz : ‖z‖ ≤ |z.im| + 2 := by
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz0] at h; linarith
  have hnz1 : ‖z - 1‖ ≤ |z.im| + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im (z - 1)
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    have hre1 : |z.re - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hinner : ‖(1 : ℂ) - z * ∫ t in Ioi (1 : ℝ),
      ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 + 2 * (|z.im| + 2) := by
    calc _ ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by
          rw [norm_one, norm_mul]
      _ ≤ 1 + (|z.im| + 2) * 2 := by gcongr
      _ = 1 + 2 * (|z.im| + 2) := by ring
  unfold zetaReg
  calc _ ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
            ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + (|z.im| + 1) * (1 + 2 * (|z.im| + 2)) := by gcongr
    _ ≤ 10 * (|z.im| + 4) ^ 2 := by nlinarith [abs_nonneg z.im]

lemma Zq42 {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    χ n = 0 ∨ χ n = 1 ∨ χ n = -1 := by
  by_cases hu : IsUnit (n : ZMod N)
  · right
    have h1 : (χ (n : ZMod N)) ^ 2 = 1 := by
      have := congrArg (fun (ψ : DirichletCharacter ℂ N) => ψ (n : ZMod N)) hsq
      rw [sq, MulChar.mul_apply, MulChar.one_apply hu] at this
      simpa [sq] using this
    exact sq_eq_one_iff.mp h1
  · left; exact MulChar.map_nonunit _ hu

lemma Zq212 {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    starRingEnd ℂ (χ n) = χ n := by
  rcases Zq42 χ hsq n with h | h | h <;> simp [h]

lemma Zq95 {N : ℕ} (χ : DirichletCharacter ℂ N) (hsq : χ ^ 2 = 1) (n : ℕ) :
    -1 ≤ (χ n).re := by
  rcases Zq42 χ hsq n with h | h | h <;> simp [h]

lemma Zq215 {f : ℂ → ℂ} {s d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ s)) :
    HasDerivAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have h1 : Tendsto (fun t : ℂ => starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ •
      (f (starRingEnd ℂ s + starRingEnd ℂ t) - f (starRingEnd ℂ s)))) (𝓝[≠] 0) (𝓝 (starRingEnd ℂ d)) := by
    have hconj0 : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (Complex.continuous_conj.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h0 => ht (by simpa using congrArg (starRingEnd ℂ) h0)
    exact (Complex.continuous_conj.tendsto d).comp (hf.comp hconj0)
  refine h1.congr' (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]

lemma Zq161 {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) (s : ℂ) :
    χ.LFunction (starRingEnd ℂ s) = starRingEnd ℂ (χ.LFunction s) := by
  set F : ℂ → ℂ := fun z => starRingEnd ℂ (χ.LFunction (starRingEnd ℂ z))
  have hF_diff : Differentiable ℂ F := fun z =>
    (Zq215 (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).hasDerivAt).differentiableAt
  have hF_an : AnalyticOnNhd ℂ F Set.univ := hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hL_an : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have hev : F =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have hU : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hU] with z hz
    have hzc : 1 < (starRingEnd ℂ z).re := by simpa using hz
    dsimp only [F]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hzc, DirichletCharacter.LFunction_eq_LSeries χ hz]
    unfold LSeries
    have hsum := χ.LSeriesSummable_of_one_lt_re hzc
    have hmap := Complex.conjCLE.toContinuousLinearMap.map_tsum hsum
    change Complex.conjCLE.toContinuousLinearMap (∑' n, LSeries.term (fun m => χ m) (starRingEnd ℂ z) n) = _
    rw [hmap]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, map_div₀, Zq212 χ hsq n]
      congr 1
      have harg : ((n : ℂ)).arg ≠ Real.pi := by
        rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_ne_zero.symm
      have hcp := Complex.cpow_conj (n : ℂ) z harg
      rw [Complex.conj_natCast] at hcp
      have hcp' := congrArg (starRingEnd ℂ) hcp
      simpa using hcp'
  have hEq := hF_an.eqOn_of_preconnected_of_eventuallyEq hL_an isPreconnected_univ
    (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ s)
  have := congrArg (starRingEnd ℂ) hEq
  simpa [F] using this

lemma Zq88 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (Zq4 (σ : ℂ)).re +
        4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Zq4 ((σ : ℂ) + 2 * I * (t : ℂ))).re := by
  have hs0 : 1 < (σ : ℂ).re := by simpa using hσ
  have hs1 : 1 < ((σ : ℂ) + I * (t : ℂ)).re := by simp [hσ]
  have hs2 : 1 < ((σ : ℂ) + 2 * I * (t : ℂ)).re := by simp [hσ]
  have hterm1 : ∀ n, LSeries.term (fun m => χ m * (Λ m : ℂ)) ((σ : ℂ) + I * (t : ℂ)) n =
      LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hterm2 : ∀ n, LSeries.term (fun m => (Λ m : ℂ)) ((σ : ℂ) + 2 * I * (t : ℂ)) n =
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte]
      rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_neg]; ring
  have hsum0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have hsum1 : Summable (fun n => LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n) :=
    (χ.LSeriesSummable_twist_vonMangoldt hs1).congr hterm1
  have hsum2 : Summable (fun n => LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs2).congr hterm2
  have hcomb :
      3 * (Zq4 (σ : ℂ)).re +
          4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
          (Zq4 ((σ : ℂ) + 2 * I * (t : ℂ))).re =
      (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
          4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
          LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re := by
    have hre : 3 * (Zq4 (σ : ℂ)).re +
        4 * (Zq3 χ ((σ : ℂ) + I * (t : ℂ))).re +
        (Zq4 ((σ : ℂ) + 2 * I * (t : ℂ))).re =
        (3 * Zq4 (σ : ℂ) +
        4 * Zq3 χ ((σ : ℂ) + I * (t : ℂ)) +
        Zq4 ((σ : ℂ) + 2 * I * (t : ℂ))).re := by simp
    rw [hre, Zq25 hs0, Zq10 χ hs1,
      Zq25 hs2]
    unfold LSeries
    rw [tsum_congr hterm1, tsum_congr hterm2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hsum0.mul_left 3).tsum_add (hsum1.mul_left 4),
      ← ((hsum0.mul_left 3).add (hsum1.mul_left 4)).tsum_add hsum2]
  rw [hcomb]
  have hsumm := ((hsum0.mul_left 3).add (hsum1.mul_left 4)).add hsum2
  have heq : (∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n)).re =
      ∑' n, (3 * LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
      4 * LSeries.term (fun m => χ m * (Λ m : ℂ) * (m : ℂ) ^ (-(I * (t : ℂ)))) (σ : ℂ) n +
      LSeries.term (fun m => (Λ m : ℂ) * (m : ℂ) ^ (-(2 * I * (t : ℂ)))) (σ : ℂ) n).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hsumm
  rw [heq]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow]
    have hfact : 3 * ((Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        4 * (χ n * (Λ n : ℂ) * (n : ℂ) ^ (-(I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ)) +
        (Λ n : ℂ) * (n : ℂ) ^ (-(2 * I * (t : ℂ))) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) *
        (3 + 4 * (χ n * (n : ℂ) ^ (-(I * (t : ℂ)))) + (n : ℂ) ^ (-(2 * I * (t : ℂ)))) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    have hnorm2 : ‖(n : ℂ) ^ (-(2 * I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(2 * I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    have hnorm1 : ‖(n : ℂ) ^ (-(I * (t : ℂ)))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]
      have : (-(I * (t : ℂ))).re = 0 := by simp
      rw [this, Real.rpow_zero]
    rcases Zq42 χ hsq n with h0 | h1 | hm1
    · rw [h0, zero_mul, mul_zero, add_zero]
      have hre := (abs_le.mp (Complex.abs_re_le_norm ((n : ℂ) ^ (-(2 * I * (t : ℂ)))))).1
      simp only [Complex.add_re, Complex.re_ofNat]
      linarith
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]; rw [h1, one_mul, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, h1, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using Zq43 hzn
    · set z : ℂ := χ n * (n : ℂ) ^ (-(I * (t : ℂ)))
      have hz2 : (n : ℂ) ^ (-(2 * I * (t : ℂ))) = z ^ 2 := by
        dsimp only [z]
        rw [hm1, neg_one_mul, neg_sq, sq, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn.ne')]
        congr 1; ring
      have hzn : ‖z‖ ≤ 1 := by dsimp only [z]; rw [norm_mul, hm1, norm_neg, norm_one, hnorm1, mul_one]
      rw [hz2]
      simpa using Zq43 hzn

lemma Zq164 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hsq : χ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (Zq4 (σ : ℂ)).re + (Zq3 χ (σ : ℂ)).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsumχ : Summable (LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (Zq4 (σ : ℂ)).re + (Zq3 χ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    rw [← Complex.add_re, Zq25 hs, Zq10 χ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsumχ]
  rw [hcomb]
  have hmap := Complex.reCLM.map_tsum (hsumZ.add hsumχ)
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith [Zq95 χ hsq n]

lemma Zq223 {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] [NeZero (Nat.lcm d₁ d₂)]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hsq₁ : χ₁ ^ 2 = 1) (hsq₂ : χ₂ ^ 2 = 1) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (Zq4 (σ : ℂ)).re + (Zq3 χ₁ (σ : ℂ)).re +
        (Zq3 χ₂ (σ : ℂ)).re + (Zq3 (DirichletCharacter.mul χ₁ χ₂) (σ : ℂ)).re := by
  set ψ := DirichletCharacter.mul χ₁ χ₂
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have hsumZ : Summable (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hsum1 : Summable (LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₁.LSeriesSummable_twist_vonMangoldt hs
  have hsum2 : Summable (LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ)) :=
    χ₂.LSeriesSummable_twist_vonMangoldt hs
  have hsum3 : Summable (LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ)) :=
    ψ.LSeriesSummable_twist_vonMangoldt hs
  have hcomb : (Zq4 (σ : ℂ)).re + (Zq3 χ₁ (σ : ℂ)).re +
      (Zq3 χ₂ (σ : ℂ)).re + (Zq3 ψ (σ : ℂ)).re =
      (∑' n, (LSeries.term (fun m => (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₁ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => χ₂ m * (Λ m : ℂ)) (σ : ℂ) n +
        LSeries.term (fun m => ψ m * (Λ m : ℂ)) (σ : ℂ) n)).re := by
    have hre : (Zq4 (σ : ℂ)).re + (Zq3 χ₁ (σ : ℂ)).re +
        (Zq3 χ₂ (σ : ℂ)).re + (Zq3 ψ (σ : ℂ)).re =
        (Zq4 (σ : ℂ) + Zq3 χ₁ (σ : ℂ) +
        Zq3 χ₂ (σ : ℂ) + Zq3 ψ (σ : ℂ)).re := by simp
    rw [hre, Zq25 hs, Zq10 χ₁ hs,
      Zq10 χ₂ hs, Zq10 ψ hs]
    unfold LSeries
    rw [← hsumZ.tsum_add hsum1, ← (hsumZ.add hsum1).tsum_add hsum2,
      ← ((hsumZ.add hsum1).add hsum2).tsum_add hsum3]
  rw [hcomb]
  have hsumm := ((hsumZ.add hsum1).add hsum2).add hsum3
  have hmap := Complex.reCLM.map_tsum hsumm
  rw [← Complex.reCLM_apply, hmap]
  refine tsum_nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnR.le]
    simp only [LSeries.term, hn.ne', ↓reduceIte, hcpow, Complex.reCLM_apply]
    have hfact : (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₁ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        χ₂ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) +
        ψ n * (Λ n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
        (((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ)) * (1 + χ₁ n + χ₂ n + ψ n) := by
      push_cast; ring
    rw [hfact, Complex.re_ofReal_mul]
    refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg hnR.le σ)) ?_
    by_cases hcop : Nat.Coprime n (Nat.lcm d₁ d₂)
    · have hu : IsUnit (n : ZMod (Nat.lcm d₁ d₂)) := (ZMod.isUnit_iff_coprime n _).mpr hcop
      obtain ⟨u, hu'⟩ := hu
      have hψ_eq : ψ (n : ZMod (Nat.lcm d₁ d₂)) = χ₁ (n : ZMod d₁) * χ₂ (n : ZMod d₂) := by
        dsimp only [ψ, DirichletCharacter.mul]
        rw [← hu', MulChar.mul_apply,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (Nat.dvd_lcm_left d₁ d₂) u,
          DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (Nat.dvd_lcm_right d₁ d₂) u,
          hu', ZMod.cast_natCast (Nat.dvd_lcm_left d₁ d₂), ZMod.cast_natCast (Nat.dvd_lcm_right d₁ d₂)]
      rw [hψ_eq]
      rcases Zq42 χ₁ hsq₁ n with h1 | h1 | h1 <;>
        rcases Zq42 χ₂ hsq₂ n with h2 | h2 | h2 <;>
        (simp [h1, h2]; try norm_num)
    · have hnu : ¬ IsUnit (n : ZMod (Nat.lcm d₁ d₂)) :=
        fun hu => hcop ((ZMod.isUnit_iff_coprime n _).mp hu)
      rw [MulChar.map_nonunit ψ hnu, add_zero]
      have hnotboth : ¬ Nat.Coprime n d₁ ∨ ¬ Nat.Coprime n d₂ := by
        by_contra hboth
        push Not at hboth
        exact hcop ((hboth.1.mul_right hboth.2).coprime_dvd_right (Nat.lcm_dvd_mul d₁ d₂))
      rcases hnotboth with hnc1 | hnc2
      · have hnu1 : ¬ IsUnit (n : ZMod d₁) := fun hu => hnc1 ((ZMod.isUnit_iff_coprime n d₁).mp hu)
        rw [MulChar.map_nonunit χ₁ hnu1]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [Zq95 χ₂ hsq₂ n]
      · have hnu2 : ¬ IsUnit (n : ZMod d₂) := fun hu => hnc2 ((ZMod.isUnit_iff_coprime n d₂).mp hu)
        rw [MulChar.map_nonunit χ₂ hnu2]
        simp only [add_zero, Complex.add_re, Complex.one_re]
        linarith [Zq95 χ₁ hsq₁ n]

lemma Zq123 {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    (χ₁ : DirichletCharacter ℂ d₁) (χ₂ : DirichletCharacter ℂ d₂)
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive) (hsq₁ : χ₁ ^ 2 = 1) (hne : d₁ ≠ d₂) :
    DirichletCharacter.mul χ₁ χ₂ ≠ 1 := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  intro h1
  set ψ₁ := DirichletCharacter.changeLevel (Nat.dvd_lcm_left d₁ d₂) χ₁
  set ψ₂ := DirichletCharacter.changeLevel (Nat.dvd_lcm_right d₁ d₂) χ₂
  have hψ₁_sq : ψ₁ ^ 2 = 1 := by
    dsimp only [ψ₁]
    rw [← map_pow, hsq₁, map_one]
  have hmul : ψ₁ * ψ₂ = 1 := h1
  have heq : ψ₁ = ψ₂ := by
    calc ψ₁ = ψ₁ * 1 := (mul_one _).symm
      _ = ψ₁ * (ψ₁ * ψ₂) := by rw [hmul]
      _ = ψ₁ ^ 2 * ψ₂ := by rw [sq, mul_assoc]
      _ = ψ₂ := by rw [hψ₁_sq, one_mul]
  have hc1 : ψ₁.conductor = d₁ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₁]
  have hc2 : ψ₂.conductor = d₂ := by
    rw [DirichletCharacter.conductor_changeLevel, hp₂]
  exact hne (by rw [← hc1, heq, hc2])

lemma Zq131 {g : ℂ → ℂ} {s₀ ρ₁ ρ₂ : ℂ} {R r M : ℝ}
    (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall s₀ R))
    (hg0 : g s₀ ≠ 0)
    (hbd : ∀ z ∈ Metric.closedBall s₀ R, ‖g z‖ ≤ M * ‖g s₀‖)
    (hzeros : ∀ ρ ∈ Metric.closedBall s₀ r, g ρ = 0 → ρ.re ≤ s₀.re)
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall s₀ r) (hρ₁_zero : g ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall s₀ r) (hρ₂_zero : g ρ₂ = 0)
    (hρ_ne : ρ₁ ≠ ρ₂) :
    (-deriv g s₀ / g s₀).re ≤
      (2 / r) * Real.log M + (s₀ - ρ₁).re / R ^ 2 + (s₀ - ρ₂).re / R ^ 2 -
        (1 / (s₀ - ρ₁)).re - (1 / (s₀ - ρ₂)).re := by
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨L, hL, hL_cov, hle⟩ := Zq77 hr hrR hM hg hg0 hbd
  have h1L : ρ₁ ∈ L := hL_cov ρ₁ hρ₁_mem hρ₁_zero
  have h2L : ρ₂ ∈ L := hL_cov ρ₂ hρ₂_mem hρ₂_zero
  set φ : ℂ → ℝ := fun ρ => (s₀ - ρ).re * (1 / ‖s₀ - ρ‖ ^ 2 - 1 / R ^ 2)
  have hφ_nn : ∀ ρ ∈ L, 0 ≤ φ ρ := by
    intro ρ hρL
    obtain ⟨hρ_mem, hρ_ne0, hρ_zero⟩ := hL ρ hρL
    have hρR : ‖ρ - s₀‖ < R := lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hρ_mem) hrR
    dsimp only [φ]
    rw [← Zq13 hR hρ_ne0]
    exact Zq22 hR hρ_ne0 hρR (hzeros ρ hρ_mem hρ_zero)
  have hsum_one : ∀ (l : List ℂ) (a : ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → a ∈ l → φ a ≤ (l.map φ).sum := by
    intro l a
    induction l with
    | nil => intro _ h; simp at h
    | cons x t ih =>
      intro hl hmem
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | ht
      · have htnn : 0 ≤ (t.map φ).sum := List.sum_nonneg fun y hy => by
          obtain ⟨ρ, hρt, rfl⟩ := List.mem_map.mp hy
          exact hl ρ (List.mem_cons_of_mem _ hρt)
        linarith
      · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
        have hih := ih (fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)) ht
        linarith
  have hsum_two : ∀ (l : List ℂ), (∀ ρ ∈ l, 0 ≤ φ ρ) → ρ₁ ∈ l → ρ₂ ∈ l →
      φ ρ₁ + φ ρ₂ ≤ (l.map φ).sum := by
    intro l
    induction l with
    | nil => intro _ h1 _; simp at h1
    | cons x t ih =>
      intro hl h1 h2
      simp only [List.map_cons, List.sum_cons]
      have hlt : ∀ ρ ∈ t, 0 ≤ φ ρ := fun ρ hρ => hl ρ (List.mem_cons_of_mem x hρ)
      rcases List.mem_cons.mp h1 with rfl | h1t
      · rcases List.mem_cons.mp h2 with heq | h2t
        · exact absurd heq.symm hρ_ne
        · linarith [hsum_one t ρ₂ hlt h2t]
      · rcases List.mem_cons.mp h2 with rfl | h2t
        · linarith [hsum_one t ρ₁ hlt h1t]
        · have hxnn : 0 ≤ φ x := hl x (List.mem_cons_self ..)
          linarith [ih hlt h1t h2t]
  have hpair := hsum_two L hφ_nn h1L h2L
  have hφ_eq : ∀ ρ : ℂ, φ ρ = (1 / (s₀ - ρ)).re - (s₀ - ρ).re / R ^ 2 := fun ρ => by
    dsimp only [φ]
    have hre1 : (1 / (s₀ - ρ)).re = (s₀ - ρ).re / ‖s₀ - ρ‖ ^ 2 := by
      rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
    rw [hre1]
    ring
  rw [hφ_eq ρ₁, hφ_eq ρ₂] at hpair
  linarith

end LandauPage

end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

lemma Zq199 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Lm δ W τ t : ℝ} (hLm : 0 < Lm) (hLm1 : Lm ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hW : 1 ≤ W) (ht : |t| ≤ τ)
    (hL : ∀ z : ℂ, 1 - Lm ≤ z.re → ‖χ.LFunction z‖ ≤ (‖z‖ + 2) * W) :
    1 ≤ (τ + 4) * W * (2 / δ) ∧
      AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) (Lm / 2)) ∧
      χ.LFunction (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) ≠ 0 ∧
      (∀ z ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) (Lm / 2),
        ‖χ.LFunction z‖ ≤ (τ + 4) * W * (2 / δ) *
          ‖χ.LFunction (((1 + δ : ℝ) : ℂ) + I * (t : ℂ))‖) ∧
      (∀ ρ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) (Lm / 4),
        χ.LFunction ρ = 0 → ρ.re ≤ (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)).re) := by
  have hτ : 0 ≤ τ := (abs_nonneg t).trans ht
  set σ : ℝ := 1 + δ with hσdef
  set s₀ : ℂ := (σ : ℂ) + I * (t : ℂ) with hs₀def
  have hs₀_re : s₀.re = σ := by simp [s₀]
  have hs₀_im : s₀.im = t := by simp [s₀]
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hs₀_nz : χ.LFunction s₀ ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) (by rw [hs₀_re]; linarith)
  have hAn : AnalyticOnNhd ℂ χ.LFunction (Metric.closedBall s₀ (Lm / 2)) :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (Set.subset_univ _)
  have h2δ : 1 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hM1 : 1 ≤ (τ + 4) * W * (2 / δ) := by
    have h1 : 1 ≤ (τ + 4) * W := by nlinarith
    nlinarith
  refine ⟨hM1, hAn, hs₀_nz, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₀)).trans hz)).1
    rw [Complex.sub_re, hs₀_re] at hre
    have hzre : 1 - Lm ≤ z.re := by simp only [σ] at hre; linarith
    have hzn : ‖z‖ ≤ ‖s₀‖ + Lm / 2 := by
      have h := norm_add_le (z - s₀) s₀
      rw [sub_add_cancel] at h
      linarith
    have hs₀n : ‖s₀‖ ≤ σ + |t| := by
      have h := Complex.norm_le_abs_re_add_abs_im s₀
      rw [hs₀_re, hs₀_im, abs_of_pos (by linarith)] at h
      exact h
    have hLz : ‖χ.LFunction z‖ ≤ (τ + 4) * W := by
      refine (hL z hzre).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      simp only [σ] at hs₀n
      linarith
    have hinv : ‖1 / χ.LFunction s₀‖ ≤ σ / (σ - 1) := Zq205 χ hσ1 t
    have hσ2 : σ / (σ - 1) ≤ 2 / δ := by
      have : σ - 1 = δ := by simp only [σ]; ring
      rw [this]
      exact div_le_div_of_nonneg_right (by simp only [σ]; linarith) hδ.le
    have hpos : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_nz
    rw [norm_div, norm_one] at hinv
    have h1 : 1 ≤ 2 / δ * ‖χ.LFunction s₀‖ := (div_le_iff₀ hpos).mp (hinv.trans hσ2)
    have hnn : 0 ≤ (τ + 4) * W := by
      have : 0 ≤ W := by linarith
      positivity
    calc ‖χ.LFunction z‖ ≤ (τ + 4) * W := hLz
      _ = (τ + 4) * W * 1 := (mul_one _).symm
      _ ≤ (τ + 4) * W * (2 / δ * ‖χ.LFunction s₀‖) := by gcongr
      _ = _ := by ring
  · intro ρ _ hρ0
    by_contra hgt
    push Not at hgt
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ)
      (by rw [hs₀_re] at hgt; linarith) hρ0

lemma lp_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Lm δ W τ t : ℝ} (hLm : 0 < Lm) (hLm1 : Lm ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hW : 1 ≤ W) (ht : |t| ≤ τ)
    (hL : ∀ z : ℂ, 1 - Lm ≤ z.re → ‖χ.LFunction z‖ ≤ (‖z‖ + 2) * W) :
    (Zq3 χ (((1 + δ : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      (8 / Lm) * Real.log ((τ + 4) * W * (2 / δ)) := by
  obtain ⟨hM, hAn, hnz, hbd, hzeros⟩ := Zq199 χ hχ hLm hLm1 hδ hδ1 hW ht hL
  have hland := Zq144 (r := Lm / 4) (R := Lm / 2)
    (by positivity) (by linarith) hM hAn hnz hbd hzeros
  have h8 : 2 / (Lm / 4) = 8 / Lm := by field_simp; norm_num
  rw [h8] at hland
  unfold Zq3
  exact hland

lemma Zq105 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Lm δ W τ t : ℝ} (hLm : 0 < Lm) (hLm1 : Lm ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hW : 1 ≤ W) (ht : |t| ≤ τ)
    (hL : ∀ z : ℂ, 1 - Lm ≤ z.re → ‖χ.LFunction z‖ ≤ (‖z‖ + 2) * W) {ρ : ℂ}
    (hρ_mem : ρ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) (Lm / 4))
    (hρ_zero : χ.LFunction ρ = 0) :
    (Zq3 χ (((1 + δ : ℝ) : ℂ) + I * (t : ℂ))).re ≤
      (8 / Lm) * Real.log ((τ + 4) * W * (2 / δ)) + 1 / Lm -
        (1 / ((((1 + δ : ℝ) : ℂ) + I * (t : ℂ)) - ρ)).re := by
  obtain ⟨hM, hAn, hnz, hbd, hzeros⟩ := Zq199 χ hχ hLm hLm1 hδ hδ1 hW ht hL
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) + I * (t : ℂ) with hs₀
  have hland := Zq143 (r := Lm / 4) (R := Lm / 2)
    (by positivity) (by linarith) hM hAn hnz hbd hzeros hρ_mem hρ_zero
  have herr : (s₀ - ρ).re / (Lm / 2) ^ 2 ≤ 1 / Lm := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ - s₀)).trans hρ_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [div_le_div_iff₀ (by positivity) hLm]
    nlinarith
  unfold Zq3
  have h8 : 2 / (Lm / 4) = 8 / Lm := by field_simp; norm_num
  rw [h8] at hland
  linarith

lemma Zq232 {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {Lm δ W τ : ℝ} (hLm : 0 < Lm) (hLm1 : Lm ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hW : 1 ≤ W) (hτ : 0 ≤ τ)
    (hL : ∀ z : ℂ, 1 - Lm ≤ z.re → ‖χ.LFunction z‖ ≤ (‖z‖ + 2) * W) {ρ₁ ρ₂ : ℂ}
    (hρ₁_mem : ρ₁ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ)) (Lm / 4))
    (hρ₁_zero : χ.LFunction ρ₁ = 0)
    (hρ₂_mem : ρ₂ ∈ Metric.closedBall (((1 + δ : ℝ) : ℂ)) (Lm / 4))
    (hρ₂_zero : χ.LFunction ρ₂ = 0) (hρ_ne : ρ₁ ≠ ρ₂) :
    (Zq3 χ ((1 + δ : ℝ) : ℂ)).re ≤
      (8 / Lm) * Real.log ((τ + 4) * W * (2 / δ)) + 2 / Lm -
        (1 / (((1 + δ : ℝ) : ℂ) - ρ₁)).re - (1 / (((1 + δ : ℝ) : ℂ) - ρ₂)).re := by
  obtain ⟨hM, hAn, hnz, hbd, hzeros⟩ :=
    Zq199 χ hχ hLm hLm1 hδ hδ1 hW (t := 0) (by simpa using hτ) hL
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at hAn hnz hbd hzeros
  set s₀ : ℂ := ((1 + δ : ℝ) : ℂ) with hs₀
  have hland := Zq131 (r := Lm / 4) (R := Lm / 2)
    (by positivity) (by linarith) hM hAn hnz hbd hzeros hρ₁_mem hρ₁_zero hρ₂_mem hρ₂_zero hρ_ne
  have herr : ∀ ρ : ℂ, ρ ∈ Metric.closedBall s₀ (Lm / 4) → (s₀ - ρ).re / (Lm / 2) ^ 2 ≤ 1 / Lm := by
    intro ρ hρ_mem
    rw [Metric.mem_closedBall, dist_eq_norm] at hρ_mem
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (ρ - s₀)).trans hρ_mem)).1
    rw [Complex.sub_re] at hre ⊢
    rw [div_le_div_iff₀ (by positivity) hLm]
    nlinarith
  have e1 := herr ρ₁ hρ₁_mem
  have e2 := herr ρ₂ hρ₂_mem
  unfold Zq3
  have h8 : 2 / (Lm / 4) = 8 / Lm := by field_simp; norm_num
  rw [h8] at hland
  have h2 : 2 / Lm = 1 / Lm + 1 / Lm := by ring
  linarith

lemma Zq299 {δ τ γ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hγ : |2 * γ| ≤ τ) :
    (Zq4 (((1 + δ : ℝ) : ℂ) + 2 * I * (γ : ℂ))).re ≤
      8 * Real.log (20 * (τ + 5) ^ 2 / δ ^ 2) + δ / (δ ^ 2 + 4 * γ ^ 2) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hγ
  set σ : ℝ := 1 + δ with hσdef
  set s₂ : ℂ := (σ : ℂ) + 2 * I * (γ : ℂ) with hs₂def
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hσ2 : σ ≤ 5 / 4 := by simp only [σ]; linarith
  have hs₂_re : s₂.re = σ := by simp [s₂]
  have hs₂_im : s₂.im = 2 * γ := by simp [s₂]
  have hs₂_ne1 : s₂ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₂_re, Complex.one_re] at this; linarith
  have hs₂_nz_zeta : riemannZeta s₂ ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [hs₂_re]; linarith)
  have hs₂_nz : zetaReg s₂ ≠ 0 := by
    rw [Zq26 (by rw [hs₂_re]; linarith) hs₂_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs₂_ne1) hs₂_nz_zeta
  have hAn : AnalyticOnNhd ℂ zetaReg (Metric.closedBall s₂ (1 / 2)) := by
    refine (Zq178.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)).1
    rw [Complex.sub_re, hs₂_re] at hre
    change 0 < z.re; linarith
  set M : ℝ := 20 * (τ + 5) ^ 2 / δ ^ 2 with hMdef
  have hM_ge1 : 1 ≤ M := by
    rw [hMdef, le_div_iff₀ (by positivity)]
    nlinarith
  have hbd : ∀ z ∈ Metric.closedBall s₂ (1 / 2), ‖zetaReg z‖ ≤ M * ‖zetaReg s₂‖ := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre_diff := abs_le.mp ((Complex.abs_re_le_norm (z - s₂)).trans hz)
    have him_diff := abs_le.mp ((Complex.abs_im_le_norm (z - s₂)).trans hz)
    rw [Complex.sub_re, hs₂_re] at hre_diff
    rw [Complex.sub_im, hs₂_im] at him_diff
    have hz_strip := Zq202 (by linarith : 1 / 2 ≤ z.re) (by linarith : z.re ≤ 2)
    have hzim : |z.im| + 4 ≤ τ + 5 := by
      have htri : |z.im| ≤ |2 * γ| + |z.im - 2 * γ| := by
        simpa [add_sub_cancel] using abs_add_le (2 * γ) (z.im - 2 * γ)
      linarith [abs_le.mpr him_diff]
    have hz_top : ‖zetaReg z‖ ≤ 10 * (τ + 5) ^ 2 := by
      have hsq : (|z.im| + 4) ^ 2 ≤ (τ + 5) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hzim 2
      linarith
    have hs₂_eq : s₂ = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by
      dsimp only [s₂]; push_cast; ring
    have hσδ : σ - 1 = δ := by simp only [σ]; ring
    have hinv_zeta : ‖1 / riemannZeta s₂‖ ≤ 2 / δ := by
      rw [hs₂_eq]
      have h := Zq100 hσ1 (2 * γ)
      rw [hσδ] at h
      exact (h.2.1.trans h.2.2).trans (div_le_div_of_nonneg_right (by linarith) hδ.le)
    have hsub_ge : δ ≤ ‖s₂ - 1‖ := by
      have h := Complex.abs_re_le_norm (s₂ - 1)
      rw [Complex.sub_re, hs₂_re, Complex.one_re, hσδ, abs_of_pos hδ] at h
      exact h
    have hinv_sub : ‖1 / (s₂ - 1)‖ ≤ 1 / δ := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hδ hsub_ge
    have hinv_reg : ‖1 / zetaReg s₂‖ ≤ 2 / δ ^ 2 := by
      rw [Zq26 (by rw [hs₂_re]; linarith) hs₂_ne1,
        show (1 : ℂ) / ((s₂ - 1) * riemannZeta s₂) = (1 / (s₂ - 1)) * (1 / riemannZeta s₂) by
          rw [div_mul_div_comm, one_mul],
        norm_mul]
      calc ‖1 / (s₂ - 1)‖ * ‖1 / riemannZeta s₂‖
          ≤ (1 / δ) * (2 / δ) := mul_le_mul hinv_sub hinv_zeta (norm_nonneg _) (by positivity)
        _ = 2 / δ ^ 2 := by ring
    have hprod_le : 10 * (τ + 5) ^ 2 * (2 / δ ^ 2) ≤ M := by
      rw [hMdef]; apply le_of_eq; ring
    have hdiv : ‖zetaReg z‖ / ‖zetaReg s₂‖ ≤ M := by
      rw [← norm_div, show zetaReg z / zetaReg s₂ = zetaReg z * (1 / zetaReg s₂) by ring, norm_mul]
      exact (mul_le_mul hz_top hinv_reg (norm_nonneg _) (by positivity)).trans hprod_le
    exact (div_le_iff₀ (norm_pos_iff.mpr hs₂_nz)).mp hdiv
  have hzeros : ∀ ρ ∈ Metric.closedBall s₂ (1 / 4), zetaReg ρ = 0 → ρ.re ≤ s₂.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    have hρ1 : 1 < ρ.re := by rw [hs₂_re] at hgt; linarith
    have hρne : ρ ≠ 1 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    rw [Zq26 (by linarith) hρne] at hρ0
    exact mul_ne_zero (sub_ne_zero.mpr hρne) (riemannZeta_ne_zero_of_one_le_re hρ1.le) hρ0
  have hland := Zq144 (r := 1 / 4) (R := 1 / 2)
    (by norm_num) (by norm_num) hM_ge1 hAn hs₂_nz hbd hzeros
  have h8 : (2 : ℝ) / (1 / 4) = 8 := by norm_num
  rw [h8] at hland
  have hrel := Zq140 (by rw [hs₂_re]; linarith) hs₂_ne1 hs₂_nz_zeta
  have hpole_re : (1 / (s₂ - 1)).re = δ / (δ ^ 2 + 4 * γ ^ 2) := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply]
    have hre1 : (s₂ - 1).re = δ := by
      rw [Complex.sub_re, hs₂_re, Complex.one_re]; simp only [σ]; ring
    have him1 : (s₂ - 1).im = 2 * γ := by rw [Complex.sub_im, hs₂_im, Complex.one_im, sub_zero]
    rw [hre1, him1]; ring
  have hzeta_re : (Zq4 s₂).re = (Zq90 s₂).re + (1 / (s₂ - 1)).re := by
    unfold Zq4
    have h1 := congrArg Complex.re hrel
    rw [Complex.sub_re] at h1
    linarith
  rw [hzeta_re, hpole_re]
  unfold Zq90
  linarith

end LandauPage

end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

def LBound (P' : ℕ → Prop) (Lm ℓ : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], P' d → ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ∀ z : ℂ, 1 - Lm ≤ z.re →
    ‖χ.LFunction z‖ ≤ (‖z‖ + 2) * Real.exp (2 * Lm * ℓ)

def Budget (Lm ℓ τ δ : ℝ) : Prop :=
  5 * ((8 / Lm) * Real.log ((τ + 4) * Real.exp (2 * Lm * ℓ) * (2 / δ))) + 4 / Lm +
    8 * Real.log (20 * (τ + 5) ^ 2 / δ ^ 2) + 3 < 1 / (4 * δ)

def Params (Lm ℓ τ δ : ℝ) : Prop :=
  0 < Lm ∧ Lm ≤ 1 / 2 ∧ 0 ≤ ℓ ∧ 0 < δ ∧ δ ≤ Lm / 8 ∧ 0 ≤ τ

lemma Zq195 {Lm ℓ τ δ : ℝ} (hp : Params Lm ℓ τ δ) :
    0 ≤ (8 / Lm) * Real.log ((τ + 4) * Real.exp (2 * Lm * ℓ) * (2 / δ)) ∧
      0 ≤ 8 * Real.log (20 * (τ + 5) ^ 2 / δ ^ 2) := by
  obtain ⟨hLm, hLm1, hℓ, hδ, hδL, hτ⟩ := hp
  have hδ1 : δ ≤ 1 / 16 := by linarith
  have h2δ : 1 ≤ 2 / δ := by rw [le_div_iff₀ hδ]; linarith
  have hW : 1 ≤ Real.exp (2 * Lm * ℓ) := Real.one_le_exp (by positivity)
  constructor
  · refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
    have h1 : 1 ≤ (τ + 4) * Real.exp (2 * Lm * ℓ) := by nlinarith
    nlinarith
  · refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith

lemma Zq250 {d : ℕ} [NeZero d] {P' : ℕ → Prop} {Lm ℓ τ δ : ℝ}
    (hp : Params Lm ℓ τ δ) (hL : LBound P' Lm ℓ) (hbud : Budget Lm ℓ τ δ) (hd : P' d)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 ≠ 1)
    {s : ℂ} (hre : 1 - δ / 15 ≤ s.re) (him : 2 * |s.im| ≤ τ) :
    χ.LFunction s ≠ 0 := by
  have hnn := Zq195 hp
  obtain ⟨hLm, hLm1, hℓ, hδ, hδL, hτ⟩ := hp
  unfold Budget at hbud
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  have hW : 1 ≤ Real.exp (2 * Lm * ℓ) := Real.one_le_exp (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by linarith
  set σ : ℝ := 1 + δ with hσdef
  set γ := s.im with hγdef
  set β := s.re with hβdef
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hσβ_pos : 0 < σ - β := by simp only [σ]; linarith
  have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by simp only [σ]; linarith
  have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (Lm / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hb0 : (Zq4 (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := Zq75 hσ1
    have hsub : σ - 1 = δ := by simp only [σ]; ring
    rwa [hsub] at h
  have hγτ : |γ| ≤ τ := by linarith [abs_nonneg γ]
  have h2γτ : |2 * γ| ≤ τ := by rw [abs_mul, abs_of_pos two_pos]; exact him
  have hb1 := Zq105 χ hχ hLm hLm1 hδ hδ4 hW hγτ (hL d hd χ hχ) hs_mem hz
  have hb2 := lp_bound (χ ^ 2) hsq hLm hLm1 hδ hδ4 hW h2γτ (hL d hd (χ ^ 2) hsq)
  rw [← hσdef] at hb1 hb2
  have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
    have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
      Complex.ext (by simp [β]) (by simp [γ])
    rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre_inv] at hb1
  have h341 := Zq78 χ hσ1 γ
  have h2eq : (σ : ℂ) + 2 * I * (γ : ℂ) = (σ : ℂ) + I * ((2 * γ : ℝ) : ℂ) := by push_cast; ring
  rw [h2eq] at h341
  have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
    rw [div_le_div_iff₀ (by positivity) hσβ_pos]; nlinarith
  have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
  have h3eq : 3 * (1 / δ) + (1 / δ) / 4 = 13 / (4 * δ) := by field_simp; ring
  have hq : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  have h4Lm : 4 / Lm = 4 * (1 / Lm) := by ring
  have hcomb : 4 / (σ - β) < 13 / (4 * δ) := by
    rw [hq] at hbud
    linarith [hnn.1, hnn.2]
  have : 15 / (4 * δ) < 13 / (4 * δ) := lt_of_le_of_lt h4ge hcomb
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

lemma Zq118 {d : ℕ} [NeZero d] {P' : ℕ → Prop} {Lm ℓ τ δ : ℝ}
    (hp : Params Lm ℓ τ δ) (hL : LBound P' Lm ℓ) (hbud : Budget Lm ℓ τ δ) (hd : P' d)
    (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1)
    {s : ℂ} (hre : 1 - δ / 15 ≤ s.re) (him : 2 * |s.im| ≤ τ) (him0 : s.im ≠ 0) :
    χ.LFunction s ≠ 0 := by
  have hnn := Zq195 hp
  obtain ⟨hLm, hLm1, hℓ, hδ, hδL, hτ⟩ := hp
  unfold Budget at hbud
  intro hz
  have hlt1 : s.re < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hge hz
  have hW : 1 ≤ Real.exp (2 * Lm * ℓ) := Real.one_le_exp (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by linarith
  set σ : ℝ := 1 + δ with hσdef
  set γ := s.im with hγdef
  set β := s.re with hβdef
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hσβ_pos : 0 < σ - β := by simp only [σ]; linarith
  have hσβ_le : σ - β ≤ (16 / 15 : ℝ) * δ := by simp only [σ]; linarith
  have hb0 : (Zq4 (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := Zq75 hσ1
    have hsub : σ - 1 = δ := by simp only [σ]; ring
    rwa [hsub] at h
  have hγτ : |γ| ≤ τ := by linarith [abs_nonneg γ]
  have h2γτ : |2 * γ| ≤ τ := by rw [abs_mul, abs_of_pos two_pos]; exact him
  have hq : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  rw [hq] at hbud
  by_cases hγ_big : δ / 2 < |γ|
  · have hs_mem : s ∈ Metric.closedBall ((σ : ℂ) + I * (γ : ℂ)) (Lm / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : s - ((σ : ℂ) + I * (γ : ℂ)) = (((β - σ : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hb1 := Zq105 χ hχ hLm hLm1 hδ hδ4 hW hγτ (hL d hd χ hχ) hs_mem hz
    have hre_inv : (1 / (((σ : ℂ) + I * (γ : ℂ)) - s)).re = 1 / (σ - β) := by
      have hdiff : ((σ : ℂ) + I * (γ : ℂ)) - s = (((σ - β : ℝ) : ℂ)) :=
        Complex.ext (by simp [β]) (by simp [γ])
      rw [hdiff, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    have hb2 := Zq299 hδ hδ4 h2γτ
    rw [← hσdef] at hb1 hb2
    rw [hre_inv] at hb1
    have h4Lm : 4 / Lm = 4 * (1 / Lm) := by ring
    have hpole_le : δ / (δ ^ 2 + 4 * γ ^ 2) ≤ 1 / (2 * δ) := by
      have hγsq : δ ^ 2 < 4 * γ ^ 2 := by
        have h1 : (δ / 2) ^ 2 < |γ| ^ 2 := by nlinarith
        rw [sq_abs] at h1; linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h341 := Zq88 χ hsq hσ1 γ
    have h4ge : 15 / (4 * δ) ≤ 4 / (σ - β) := by
      rw [div_le_div_iff₀ (by positivity) hσβ_pos]; nlinarith
    have h4eq : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    have hsum : 3 * (1 / δ) + 1 / (2 * δ) + (1 / δ) / 4 = 15 / (4 * δ) := by field_simp; ring
    have hcomb : 4 / (σ - β) < 15 / (4 * δ) := by
      change (Zq4 ((σ : ℂ) + 2 * I * (γ : ℂ))).re ≤ _ at hb2
      linarith [hnn.1, hnn.2]
    linarith
  · push Not at hγ_big
    have hconj_zero : χ.LFunction (starRingEnd ℂ s) = 0 := by
      rw [Zq161 χ hχ hsq s, hz, map_zero]
    have hne_conj : s ≠ starRingEnd ℂ s := by
      intro heq
      have := congrArg Complex.im heq
      simp only [Complex.conj_im] at this
      exact him0 (by linarith)
    have hdist_s : ‖s - (σ : ℂ)‖ ≤ Lm / 4 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [abs_of_neg (by linarith)]
      linarith
    have hs_mem : s ∈ Metric.closedBall (σ : ℂ) (Lm / 4) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist_s
    have hsc_mem : starRingEnd ℂ s ∈ Metric.closedBall (σ : ℂ) (Lm / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : starRingEnd ℂ s - (σ : ℂ) = starRingEnd ℂ (s - (σ : ℂ)) := by simp
      rw [this, Complex.norm_conj]; exact hdist_s
    have hb2z := Zq232 χ hχ hLm hLm1 hδ hδ4 hW hτ (hL d hd χ hχ)
      hs_mem hz hsc_mem hconj_zero hne_conj
    rw [← hσdef] at hb2z
    have hone := Zq164 χ hsq hσ1
    have hre1 : (1 / ((σ : ℂ) - s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - s).im = -γ := by simp [γ]
      rw [h1, h2]; ring
    have hre2 : (1 / ((σ : ℂ) - starRingEnd ℂ s)).re = (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      have h1 : ((σ : ℂ) - starRingEnd ℂ s).re = σ - β := by simp [β]
      have h2 : ((σ : ℂ) - starRingEnd ℂ s).im = γ := by simp [γ]
      rw [h1, h2]; ring
    rw [hre1, hre2] at hb2z
    have hub : 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) < 5 / (4 * δ) := by
      have h2eq : (σ - β) / ((σ - β) ^ 2 + γ ^ 2) + (σ - β) / ((σ - β) ^ 2 + γ ^ 2) =
          2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by ring
      have hsum : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by field_simp; ring
      have hLm' : 0 < 1 / Lm := by positivity
      have h2Lm : 4 / Lm = 4 * (1 / Lm) := by ring
      have h2Lm' : 2 / Lm = 2 * (1 / Lm) := by ring
      linarith [hnn.1, hnn.2]
    have hx_lo : δ ≤ σ - β := by simp only [σ]; linarith
    have hγsq : γ ^ 2 ≤ (1 / 4 : ℝ) * δ ^ 2 := by
      have h1 : |γ| ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith [abs_nonneg γ]
      rw [sq_abs] at h1; linarith
    have hden_pos : 0 < (σ - β) ^ 2 + γ ^ 2 := by positivity
    have hden_le : (σ - β) ^ 2 + γ ^ 2 ≤ (1249 / 900 : ℝ) * δ ^ 2 := by
      have h1 : (σ - β) ^ 2 ≤ ((16 / 15 : ℝ) * δ) ^ 2 := pow_le_pow_left₀ hσβ_pos.le hσβ_le 2
      linarith [show ((16 / 15 : ℝ) * δ) ^ 2 + (1 / 4 : ℝ) * δ ^ 2 = (1249 / 900 : ℝ) * δ ^ 2 by ring]
    have hlb : 5 / (4 * δ) ≤ 2 * (σ - β) / ((σ - β) ^ 2 + γ ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      have h3 := mul_le_mul_of_nonneg_left hx_lo hδ.le
      have h4 : δ ^ 2 = δ * δ := sq δ
      linarith
    linarith

lemma Zq319 {d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂] {P' : ℕ → Prop} {Lm ℓ τ δ : ℝ}
    (hp : Params Lm ℓ τ δ) (hL : LBound P' Lm ℓ) (hbud : Budget Lm ℓ τ δ)
    (hd₁ : P' d₁) (hd₂ : P' d₂) (hlcm : P' (Nat.lcm d₁ d₂)) (hne : d₁ ≠ d₂)
    (χ₁ : DirichletCharacter ℂ d₁) (hp₁ : χ₁.IsPrimitive) (hχ₁ : χ₁ ≠ 1) (hsq₁ : χ₁ ^ 2 = 1)
    (χ₂ : DirichletCharacter ℂ d₂) (hp₂ : χ₂.IsPrimitive) (hχ₂ : χ₂ ≠ 1) (hsq₂ : χ₂ ^ 2 = 1)
    {β₁ β₂ : ℝ}
    (hβ₁ : 1 - δ / 15 ≤ β₁) (hz₁ : χ₁.LFunction (β₁ : ℂ) = 0)
    (hβ₂ : 1 - δ / 15 ≤ β₂) (hz₂ : χ₂.LFunction (β₂ : ℂ) = 0) :
    False := by
  have : NeZero (Nat.lcm d₁ d₂) := ⟨Nat.lcm_ne_zero (NeZero.ne d₁) (NeZero.ne d₂)⟩
  have hnn := Zq195 hp
  obtain ⟨hLm, hLm1, hℓ, hδ, hδL, hτ⟩ := hp
  unfold Budget at hbud
  have hβ₁_lt : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₁ (.inl hχ₁) (by simpa using hge) hz₁
  have hβ₂_lt : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₂ (.inl hχ₂) (by simpa using hge) hz₂
  have hW : 1 ≤ Real.exp (2 * Lm * ℓ) := Real.one_le_exp (by positivity)
  have hδ4 : δ ≤ 1 / 4 := by linarith
  set σ : ℝ := 1 + δ with hσdef
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hmem₁ : (β₁ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (Lm / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₁ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₁ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by simp only [σ]; linarith)]
    simp only [σ]; linarith
  have hmem₂ : (β₂ : ℂ) ∈ Metric.closedBall ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) (Lm / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : (β₂ : ℂ) - ((σ : ℂ) + I * ((0 : ℝ) : ℂ)) = (((β₂ - σ : ℝ) : ℂ)) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by simp only [σ]; linarith)]
    simp only [σ]; linarith
  have hb0 : (Zq4 (σ : ℂ)).re ≤ 1 / δ + 1 := by
    have h := Zq75 hσ1
    have hsub : σ - 1 = δ := by simp only [σ]; ring
    rwa [hsub] at h
  have h0τ : |(0 : ℝ)| ≤ τ := by simpa using hτ
  have hb1 := Zq105 χ₁ hχ₁ hLm hLm1 hδ hδ4 hW h0τ (hL d₁ hd₁ χ₁ hχ₁) hmem₁ hz₁
  have hb2 := Zq105 χ₂ hχ₂ hLm hLm1 hδ hδ4 hW h0τ (hL d₂ hd₂ χ₂ hχ₂) hmem₂ hz₂
  have hmul_ne1 : DirichletCharacter.mul χ₁ χ₂ ≠ 1 :=
    Zq123 χ₁ χ₂ hp₁ hp₂ hsq₁ hne
  have hb12 := lp_bound (DirichletCharacter.mul χ₁ χ₂) hmul_ne1 hLm hLm1 hδ hδ4 hW h0τ
    (hL _ hlcm _ hmul_ne1)
  have hsimp0 : (σ : ℂ) + I * ((0 : ℝ) : ℂ) = (σ : ℂ) := by simp
  rw [← hσdef] at hb1 hb2 hb12
  rw [hsimp0] at hb1 hb2 hb12
  have hre1 : (1 / ((σ : ℂ) - (β₁ : ℂ))).re = 1 / (σ - β₁) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  have hre2 : (1 / ((σ : ℂ) - (β₂ : ℂ))).re = 1 / (σ - β₂) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at hb1
  rw [hre2] at hb2
  have hfour := Zq223 χ₁ χ₂ hsq₁ hsq₂ hσ1
  have hq : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  rw [hq] at hbud
  have hLm' : 0 < 1 / Lm := by positivity
  have h2Lm : 4 / Lm = 4 * (1 / Lm) := by ring
  have hub : 1 / (σ - β₁) + 1 / (σ - β₂) < 5 / (4 * δ) := by
    have hsum : 1 / δ + (1 / δ) / 4 = 5 / (4 * δ) := by field_simp; ring
    linarith [hnn.1, hnn.2]
  have hlb1 : 15 / (16 * δ) ≤ 1 / (σ - β₁) := by
    rw [div_le_div_iff₀ (by positivity) (by simp only [σ]; linarith)]
    simp only [σ]; linarith
  have hlb2 : 15 / (16 * δ) ≤ 1 / (σ - β₂) := by
    rw [div_le_div_iff₀ (by positivity) (by simp only [σ]; linarith)]
    simp only [σ]; linarith
  have : 15 / (8 * δ) < 5 / (4 * δ) := by
    have : 15 / (16 * δ) + 15 / (16 * δ) = 15 / (8 * δ) := by field_simp; ring
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at this
  linarith

end LandauPage

end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter
open RHDirect.Stage3ZeroFreeRegion RHDirect.Stage5ZetaZeroFree RHDirect.Stage6EffectivePNT
open scoped ArithmeticFunction.vonMangoldt BigOperators

lemma Zq166 {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) [NeZero χ.conductor]
    (hχ : χ ≠ 1) (hsq : χ ^ 2 = 1) {β : ℝ} (hβ : 0 < β) (hz : χ.LFunction (β : ℂ) = 0) :
    χ.primitiveCharacter ≠ 1 ∧ χ.primitiveCharacter ^ 2 = 1 ∧
      χ.primitiveCharacter.LFunction (β : ℂ) = 0 := by
  have hcd : χ.conductor ∣ d := DirichletCharacter.conductor_dvd_level χ
  have hch : DirichletCharacter.changeLevel hcd χ.primitiveCharacter = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  have h1 : χ.primitiveCharacter ≠ 1 := fun h => hχ (by rw [← hch, h, map_one])
  have h2 : χ.primitiveCharacter ^ 2 = 1 := by
    rw [← DirichletCharacter.changeLevel_eq_one_iff hcd, map_pow, hch, hsq]
  refine ⟨h1, h2, ?_⟩
  have hf := DirichletCharacter.LFunction_changeLevel hcd χ.primitiveCharacter
    (s := (β : ℂ)) (.inl h1)
  rw [hch, hz] at hf
  have hprod : ∏ p ∈ d.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-(β : ℂ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    have hnorm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-(β : ℂ))‖ < 1 := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hpp.pos]
      have h3 : (p : ℝ) ^ (-(β : ℂ)).re < 1 := by
        rw [Complex.neg_re, Complex.ofReal_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
      have h4 := χ.primitiveCharacter.norm_le_one p
      have h5 : 0 ≤ (p : ℝ) ^ (-(β : ℂ)).re := by positivity
      nlinarith
    intro h0
    have : χ.primitiveCharacter p * (p : ℂ) ^ (-(β : ℂ)) = 1 := by
      linear_combination -h0
    rw [this, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  rcases mul_eq_zero.mp hf.symm with h | h
  · exact h
  · exact absurd h hprod

theorem Zq254 {P P' : ℕ → Prop} {Lm ℓ τ δ : ℝ}
    (hp : Params Lm ℓ τ δ) (hL : LBound P' Lm ℓ) (hbud : Budget Lm ℓ τ δ)
    (hdiv : ∀ d e : ℕ, P d → e ∣ d → P e) (hPP : ∀ d, P d → P' d)
    (hlcm : ∀ d₁ d₂, P d₁ → P d₂ → P' (Nat.lcm d₁ d₂)) :
    ∃ p₀ : ℕ, ∀ (d : ℕ) [NeZero d], P d → (p₀.Prime → ¬ p₀ ∣ d) →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ∀ s : ℂ, 1 - δ / 15 ≤ s.re → 2 * |s.im| ≤ τ →
        χ.LFunction s ≠ 0 := by
  have hp' := hp
  obtain ⟨hLm, hLm1, hℓ, hδ, hδL, hτ⟩ := hp'
  have hδpos : 0 < 1 - δ / 15 := by linarith
  by_cases hex : ∃ (d₀ : ℕ) (_ : NeZero d₀), P d₀ ∧ ∃ χ₀ : DirichletCharacter ℂ d₀,
      χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧ ∃ β₀ : ℝ, 1 - δ / 15 ≤ β₀ ∧ χ₀.LFunction (β₀ : ℂ) = 0
  · obtain ⟨d₀, hd₀nz, hPd₀, χ₀, hχ₀, hsq₀, β₀, hβ₀, hz₀⟩ := hex
    have hc₀ : NeZero χ₀.conductor := ⟨DirichletCharacter.conductor_ne_zero χ₀⟩
    obtain ⟨hp1, hp2, hp3⟩ := Zq166 χ₀ hχ₀ hsq₀ (by linarith) hz₀
    have hPd₀' : P χ₀.conductor := hdiv _ _ hPd₀ (DirichletCharacter.conductor_dvd_level χ₀)
    have hd₀'_ne1 : χ₀.conductor ≠ 1 := fun h =>
      hχ₀ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ₀)).mpr h)
    refine ⟨χ₀.conductor.minFac, ?_⟩
    intro d _ hPd hcop χ hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        have hc : NeZero χ.conductor := ⟨DirichletCharacter.conductor_ne_zero χ⟩
        obtain ⟨q1, q2, q3⟩ := Zq166 χ hχ hsq (by linarith) hz
        have hPd' : P χ.conductor := hdiv _ _ hPd (DirichletCharacter.conductor_dvd_level χ)
        have hne : χ.conductor ≠ χ₀.conductor := by
          intro h
          have hmf : χ₀.conductor.minFac ∣ d := by
            have hcdd : χ₀.conductor ∣ d := by
              rw [← h]; exact DirichletCharacter.conductor_dvd_level χ
            exact (Nat.minFac_dvd χ₀.conductor).trans hcdd
          exact hcop (Nat.minFac_prime hd₀'_ne1) hmf
        exact (Zq319 hp hL hbud (hPP _ hPd') (hPP _ hPd₀') (hlcm _ _ hPd' hPd₀') hne
          χ.primitiveCharacter (DirichletCharacter.primitiveCharacter_isPrimitive χ) q1 q2
          χ₀.primitiveCharacter (DirichletCharacter.primitiveCharacter_isPrimitive χ₀) hp1 hp2
          hre q3 hβ₀ hp3).elim
      · exact Zq118 hp hL hbud (hPP d hPd) χ hχ hsq hre him him0 hz
    · exact Zq250 hp hL hbud (hPP d hPd) χ hχ hsq hre him hz
  · refine ⟨1, ?_⟩
    intro d _ hPd _ χ hχ s hre him hz
    by_cases hsq : χ ^ 2 = 1
    · by_cases him0 : s.im = 0
      · have hs_eq : s = (s.re : ℂ) := Complex.ext rfl (by simpa using him0)
        rw [hs_eq] at hz
        exact hex ⟨d, inferInstance, hPd, χ, hχ, hsq, s.re, hre, hz⟩
      · exact Zq118 hp hL hbud (hPP d hPd) χ hχ hsq hre him him0 hz
    · exact Zq250 hp hL hbud (hPP d hPd) χ hχ hsq hre him hz

end LandauPage

end

noncomputable section

namespace LandauPage

open Complex Real Filter MeasureTheory Metric Set Topology DirichletCharacter

def Aconst (c : ℝ) : ℝ :=
  40 * (Real.log 6 + Real.log 16000) + 8 * Real.log (20 * 49 * 64000000) + 560 * (c + 1) + 7

lemma Zq287 {c y : ℝ} (hc : 0 ≤ c) (hy : 3 ≤ y) (hz2 : 2 ≤ y ^ (1 / 10 : ℝ))
    (hz7 : Aconst c / 40 < (y ^ (1 / 10 : ℝ)) ^ 7) :
    Params (y ^ (-(1 / 10 : ℝ))) (20 * y / Real.log y) (2 * y ^ c)
        (1 / (400 * (20 * y / Real.log y))) ∧
    Budget (y ^ (-(1 / 10 : ℝ))) (20 * y / Real.log y) (2 * y ^ c)
        (1 / (400 * (20 * y / Real.log y))) := by
  have hy0 : 0 < y := by linarith
  set z : ℝ := y ^ (1 / 10 : ℝ) with hzdef
  set w : ℝ := Real.log y with hwdef
  have hw1 : 1 ≤ w := by
    have h1 : Real.exp 1 ≤ y := Real.exp_one_lt_three.le.trans hy
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hw0 : 0 < w := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hyz : y = z ^ 10 := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; norm_num
  have hLm : y ^ (-(1 / 10 : ℝ)) = z⁻¹ := Real.rpow_neg hy0.le _
  have hwz : w ≤ 10 * z := by
    have := Real.log_le_rpow_div hy0.le (show (0 : ℝ) < 1 / 10 by norm_num)
    rw [hwdef]
    have h2 : y ^ (1 / 10 : ℝ) / (1 / 10) = 10 * z := by rw [hzdef]; ring
    linarith
  set ℓ : ℝ := 20 * y / w with hℓdef
  have hℓpos : 0 < ℓ := by positivity
  have hℓlow : 2 * z ^ 9 ≤ ℓ := by
    rw [hℓdef, le_div_iff₀ hw0]
    have h9 : 0 < z ^ 9 := by positivity
    have : 2 * z ^ 9 * w ≤ 2 * z ^ 9 * (10 * z) := by gcongr
    have h10 : z ^ 10 = z ^ 9 * z := by ring
    nlinarith
  have hℓup : ℓ ≤ 20 * y := by
    rw [hℓdef]; exact div_le_self (by positivity) hw1
  have hz9 : z ≤ z ^ 9 := by
    calc z = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ 9 := pow_le_pow_right₀ hz1 (by norm_num)
  have hδdef : 0 < 1 / (400 * ℓ) := by positivity
  set δ : ℝ := 1 / (400 * ℓ) with hδ
  have hu1 : 1 ≤ y ^ c := Real.one_le_rpow (by linarith) hc
  set u : ℝ := y ^ c with hudef
  have hlogu : Real.log u = c * w := by rw [hudef, Real.log_rpow hy0]
  refine ⟨⟨?_, ?_, hℓpos.le, hδdef, ?_, by positivity⟩, ?_⟩
  · rw [hLm]; positivity
  · rw [hLm]
    rw [inv_le_comm₀ hz0 (by norm_num)]; linarith
  · rw [hLm, hδ]
    have h1 : 8 * z ≤ 400 * ℓ := by nlinarith
    calc 1 / (400 * ℓ) ≤ 1 / (8 * z) := one_div_le_one_div_of_le (by positivity) h1
      _ = z⁻¹ / 8 := by field_simp
  · unfold Budget
    rw [hLm]
    have h2δ : 2 / δ = 800 * ℓ := by rw [hδ]; field_simp; norm_num
    have h4δ : 1 / (4 * δ) = 100 * ℓ := by rw [hδ]; field_simp; norm_num
    have h1δ : 20 * (2 * u + 5) ^ 2 / δ ^ 2 = 20 * (2 * u + 5) ^ 2 * (400 * ℓ) ^ 2 := by
      rw [hδ]; field_simp
    have h8z : 8 / z⁻¹ = 8 * z := by rw [div_inv_eq_mul]
    have h4z : 4 / z⁻¹ = 4 * z := by rw [div_inv_eq_mul]
    have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0.ne'
    have hτ4 : 0 < 2 * u + 4 := by linarith
    have hlogM : Real.log ((2 * u + 4) * Real.exp (2 * z⁻¹ * ℓ) * (2 / δ)) =
        Real.log (2 * u + 4) + 2 * z⁻¹ * ℓ + Real.log (800 * ℓ) := by
      rw [h2δ, Real.log_mul (by positivity) (by positivity), Real.log_mul hτ4.ne' (by positivity),
        Real.log_exp]
    have hA : Real.log (2 * u + 4) ≤ Real.log 6 + c * w := by
      have : 2 * u + 4 ≤ 6 * u := by linarith
      calc Real.log (2 * u + 4) ≤ Real.log (6 * u) := Real.log_le_log hτ4 this
        _ = Real.log 6 + c * w := by rw [Real.log_mul (by norm_num) (by positivity), hlogu]
    have hB : Real.log (800 * ℓ) ≤ Real.log 16000 + w := by
      have : 800 * ℓ ≤ 16000 * y := by linarith
      calc Real.log (800 * ℓ) ≤ Real.log (16000 * y) := Real.log_le_log (by positivity) this
        _ = Real.log 16000 + w := by rw [Real.log_mul (by norm_num) hy0.ne']
    have hC : Real.log (20 * (2 * u + 5) ^ 2 * (400 * ℓ) ^ 2) ≤
        Real.log (20 * 49 * 64000000) + 2 * (c * w) + 2 * w := by
      have h1 : 2 * u + 5 ≤ 7 * u := by linarith
      have h2 : 400 * ℓ ≤ 8000 * y := by linarith
      have h3 : (2 * u + 5) ^ 2 ≤ (7 * u) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have h4 : (400 * ℓ) ^ 2 ≤ (8000 * y) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have h5 : 20 * (2 * u + 5) ^ 2 * (400 * ℓ) ^ 2 ≤
          (20 * 49 * 64000000) * u ^ 2 * y ^ 2 := by
        calc 20 * (2 * u + 5) ^ 2 * (400 * ℓ) ^ 2
            ≤ 20 * (7 * u) ^ 2 * (8000 * y) ^ 2 := by gcongr
          _ = (20 * 49 * 64000000) * u ^ 2 * y ^ 2 := by ring
      calc _ ≤ Real.log ((20 * 49 * 64000000) * u ^ 2 * y ^ 2) :=
            Real.log_le_log (by positivity) h5
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlogu]
          push_cast; ring
    rw [hlogM, h1δ, h4δ, h8z, h4z]
    have k1 : 0 ≤ Real.log 6 + Real.log 16000 :=
      add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have k3 : 0 ≤ Real.log (20 * 49 * 64000000 : ℝ) := Real.log_nonneg (by norm_num)
    have hexp : 8 * z * (2 * z⁻¹ * ℓ) = 16 * ℓ := by
      calc 8 * z * (2 * z⁻¹ * ℓ) = 16 * (z * z⁻¹) * ℓ := by ring
        _ = 16 * ℓ := by rw [hzz]; ring
    have hA' : 8 * z * Real.log (2 * u + 4) ≤ 8 * z * (Real.log 6 + c * w) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hB' : 8 * z * Real.log (800 * ℓ) ≤ 8 * z * (Real.log 16000 + w) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have hz2' : z ≤ z ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hz0.le hz1
    have hz2'' : 1 ≤ z ^ 2 := one_le_pow₀ hz1
    have hcw : c * w ≤ c * (10 * z) := mul_le_mul_of_nonneg_left hwz hc
    have hS : 40 * z * (Real.log 6 + c * w) + 40 * z * (Real.log 16000 + w) + 4 * z +
        8 * (Real.log (20 * 49 * 64000000) + 2 * (c * w) + 2 * w) + 3 ≤ Aconst c * z ^ 2 := by
      unfold Aconst
      have e1 : 40 * z * (Real.log 6 + c * w) ≤ 40 * z * (Real.log 6 + c * (10 * z)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e1' : 40 * z * (Real.log 16000 + w) ≤ 40 * z * (Real.log 16000 + 10 * z) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e3 : 40 * (Real.log 6 + Real.log 16000) * z ≤
          40 * (Real.log 6 + Real.log 16000) * z ^ 2 :=
        mul_le_mul_of_nonneg_left hz2' (by positivity)
      have e4 : 8 * Real.log (20 * 49 * 64000000) ≤ 8 * Real.log (20 * 49 * 64000000) * z ^ 2 :=
        le_mul_of_one_le_right (by positivity) hz2''
      have e7 : 160 * (c + 1) * z ≤ 160 * (c + 1) * z ^ 2 :=
        mul_le_mul_of_nonneg_left hz2' (by linarith)
      have e8 : 4 * z ≤ 4 * z ^ 2 := by linarith
      have e9 : 3 ≤ 3 * z ^ 2 := by linarith
      have e10 : 40 * z * (c * (10 * z)) + 40 * z * (10 * z) = 400 * (c + 1) * z ^ 2 := by ring
      have e11' : (c + 1) * w ≤ (c + 1) * (10 * z) :=
        mul_le_mul_of_nonneg_left hwz (by linarith)
      have e11 : 8 * (2 * (c * w) + 2 * w) ≤ 160 * (c + 1) * z := by linarith
      linarith
    have hAz : Aconst c * z ^ 2 < 40 * z ^ 9 := by
      have h7 : Aconst c / 40 * z ^ 2 < z ^ 7 * z ^ 2 :=
        mul_lt_mul_of_pos_right hz7 (by positivity)
      have : z ^ 7 * z ^ 2 = z ^ 9 := by ring
      linarith
    have hid : 5 * (8 * z * (Real.log (2 * u + 4) + 2 * z⁻¹ * ℓ + Real.log (800 * ℓ))) =
        5 * (8 * z * Real.log (2 * u + 4)) + 5 * (8 * z * Real.log (800 * ℓ)) + 80 * ℓ := by
      have : 8 * z * (Real.log (2 * u + 4) + 2 * z⁻¹ * ℓ + Real.log (800 * ℓ)) =
          8 * z * Real.log (2 * u + 4) + 8 * z * (2 * z⁻¹ * ℓ) + 8 * z * Real.log (800 * ℓ) := by ring
      rw [this, hexp]; ring
    rw [hid]
    have hC' := hC
    linarith

end LandauPage

end

open Polynomial



namespace LandauPage

def Psm (Q : ℕ) (B : ℝ) (d : ℕ) : Prop :=
  d ≤ Q ∧ Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B

def Psm2 (Q : ℕ) (B : ℝ) (d : ℕ) : Prop :=
  d ≤ Q ^ 2 ∧ Squarefree d ∧
    ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log ((Q ^ 2 : ℕ) : ℝ) ^ B

lemma Zq264 {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0)]
  intro p
  rw [Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

lemma psm_div (Q : ℕ) (B : ℝ) : ∀ d e : ℕ, Psm Q B d → e ∣ d → Psm Q B e := by
  intro d e ⟨h1, h2, h3⟩ he
  exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero h2.ne_zero) he).trans h1,
    h2.squarefree_of_dvd he, fun p hp hpe => h3 p hp (hpe.trans he)⟩

lemma Zq235 (Q : ℕ) (hQ : 1 ≤ Q) :
    Real.log (Q : ℝ) ≤ Real.log ((Q ^ 2 : ℕ) : ℝ) := by
  apply Real.log_le_log (by exact_mod_cast hQ)
  exact_mod_cast Nat.le_self_pow (by norm_num) Q

lemma psm_PP (Q : ℕ) (B : ℝ) (hQ : 1 ≤ Q) (hB : 0 ≤ B) : ∀ d, Psm Q B d → Psm2 Q B d := by
  intro d ⟨h1, h2, h3⟩
  refine ⟨h1.trans (Nat.le_self_pow (by norm_num) Q), h2, fun p hp hpd => ?_⟩
  exact (h3 p hp hpd).trans
    (Real.rpow_le_rpow (Real.log_natCast_nonneg Q) (Zq235 Q hQ) hB)

lemma psm_lcm (Q : ℕ) (B : ℝ) (hQ : 1 ≤ Q) (hB : 0 ≤ B) :
    ∀ d₁ d₂, Psm Q B d₁ → Psm Q B d₂ → Psm2 Q B (Nat.lcm d₁ d₂) := by
  intro d₁ d₂ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
  refine ⟨?_, Zq264 h2 h2', fun p hp hpd => ?_⟩
  · have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd_mul d₁ d₂
    calc Nat.lcm d₁ d₂ ≤ d₁ * d₂ :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero h2.ne_zero)
            (Nat.pos_of_ne_zero h2'.ne_zero)) hdvd
      _ ≤ Q * Q := Nat.mul_le_mul h1 h1'
      _ = Q ^ 2 := (sq Q).symm
  · have hmul : p ∣ d₁ * d₂ := hpd.trans (Nat.lcm_dvd_mul d₁ d₂)
    have hmono := Real.rpow_le_rpow (Real.log_natCast_nonneg Q) (Zq235 Q hQ) hB
    rcases (Nat.Prime.dvd_mul hp).mp hmul with h | h
    · exact (h3 p hp h).trans hmono
    · exact (h3' p hp h).trans hmono

end LandauPage

open Filter

theorem Zq288 (B C : ℝ) (hB : 1 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, LStrip (Q ^ 2) B →
      ∃ p₀ : ℕ, ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
        (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
        ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ∀ s : ℂ,
          1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
          χ.LFunction s ≠ 0 := by
  refine ⟨1 / 240000, by norm_num, ?_⟩
  have hev : ∀ᶠ y : ℝ in atTop, 3 ≤ y ∧ 2 ≤ y ^ (1 / 10 : ℝ) ∧
      LandauPage.Aconst |C| / 40 < (y ^ (1 / 10 : ℝ)) ^ 7 := by
    have h1 := eventually_ge_atTop (3 : ℝ)
    have hr : Tendsto (fun y : ℝ => y ^ (1 / 10 : ℝ)) atTop atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 : ∀ᶠ y : ℝ in atTop, 2 ≤ y ^ (1 / 10 : ℝ) := hr.eventually_ge_atTop 2
    have h3 : ∀ᶠ y : ℝ in atTop, LandauPage.Aconst |C| / 40 < (y ^ (1 / 10 : ℝ)) ^ 7 :=
      ((tendsto_pow_atTop (by norm_num : (7 : ℕ) ≠ 0)).comp hr).eventually_gt_atTop _
    filter_upwards [h1, h2, h3] with y a b c using ⟨a, b, c⟩
  have htend : Tendsto (fun Q : ℕ => Real.log ((Q ^ 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  have hev' : ∀ᶠ Q : ℕ in atTop, 3 ≤ Real.log ((Q ^ 2 : ℕ) : ℝ) ∧
      2 ≤ Real.log ((Q ^ 2 : ℕ) : ℝ) ^ (1 / 10 : ℝ) ∧
      LandauPage.Aconst |C| / 40 < (Real.log ((Q ^ 2 : ℕ) : ℝ) ^ (1 / 10 : ℝ)) ^ 7 :=
    htend.eventually hev
  filter_upwards [hev'] with Q hQ hLS
  obtain ⟨hy3, hz2, hz7⟩ := hQ
  have hQ1 : 1 ≤ Q := by
    by_contra h
    have : Q = 0 := by omega
    subst this
    norm_num at hy3
  have hyQ : Real.log ((Q ^ 2 : ℕ) : ℝ) = 2 * Real.log Q := by
    push_cast; rw [Real.log_pow]; norm_num
  obtain ⟨hpar, hbud⟩ := LandauPage.Zq287 (abs_nonneg C) hy3 hz2 hz7
  have hL : LandauPage.LBound (LandauPage.Psm2 Q B)
      (Real.log ((Q ^ 2 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)))
      (20 * Real.log ((Q ^ 2 : ℕ) : ℝ) / Real.log (Real.log ((Q ^ 2 : ℕ) : ℝ))) := by
    intro d _ hd χ hχ z hz
    exact hLS d hd.1 hd.2.1 hd.2.2 χ hχ z hz
  obtain ⟨p₀, hp₀⟩ := LandauPage.Zq254 hpar hL hbud (LandauPage.psm_div Q B)
    (LandauPage.psm_PP Q B hQ1 (by linarith)) (LandauPage.psm_lcm Q B hQ1 (by linarith))
  refine ⟨p₀, ?_⟩
  intro d _ hdQ hsqf hsm hp₀d χ hχ s hre him
  set y : ℝ := Real.log ((Q ^ 2 : ℕ) : ℝ) with hy
  set x : ℝ := Real.log Q with hx
  have hx15 : 3 / 2 ≤ x := by rw [hx]; linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith

  have hwidth : 1 - (1 / 240000 * Real.log x / x) ≥ 1 - (1 / (400 * (20 * y / Real.log y))) / 15 := by
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    have hlogx : Real.log x ≤ Real.log y := by
      rw [hyQ]; exact Real.log_le_log hx0 (by linarith)
    have hδ15 : (1 / (400 * (20 * y / Real.log y))) / 15 = Real.log y / (120000 * y) := by
      field_simp; ring
    rw [hδ15]
    have : 1 / 240000 * Real.log x / x ≤ Real.log y / (120000 * y) := by
      rw [div_le_div_iff₀ hx0 (by positivity)]
      have h1 : 1 / 240000 * Real.log x * (120000 * y) = Real.log x * x := by rw [hyQ]; ring
      have h2 := mul_le_mul_of_nonneg_right hlogx hx0.le
      linarith
    linarith
  have him' : 2 * |s.im| ≤ 2 * y ^ |C| := by
    have h1 : x ^ C ≤ x ^ |C| := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self C)
    have h2 : x ^ |C| ≤ y ^ |C| :=
      Real.rpow_le_rpow hx0.le (by rw [hyQ]; linarith) (abs_nonneg C)
    linarith
  exact hp₀ d ⟨hdQ, hsqf, hsm⟩ hp₀d χ hχ s (by linarith) him'
end
section
open Complex Filter Topology Set Metric MeasureTheory
open scoped Interval

noncomputable section

namespace OMAHoheisel

abbrev Z : ℂ → ℂ := DirichletCharacter.LFunctionTrivChar₁ 1

theorem Z_diff : Differentiable ℂ Z := DirichletCharacter.differentiable_LFunctionTrivChar₁ 1

theorem Z_eq {s : ℂ} (hs : s ≠ 1) : Z s = (s - 1) * riemannZeta s := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs,
    DirichletCharacter.LFunctionTrivChar]

theorem Z_one : Z 1 = 1 := by
  simp [Z, DirichletCharacter.LFunctionTrivChar₁]

def mult (ρ : ℂ) : ℕ := analyticOrderNatAt Z ρ

theorem Zq251 {s : ℂ} : Z s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  by_cases hs : s = 1
  · subst hs; simp
  · rw [Z_eq hs]; simp [hs, sub_eq_zero]

theorem Zq121 {s : ℂ} (h : Z s = 0) : s.re < 1 := by
  by_contra h1
  push Not at h1
  exact riemannZeta_ne_zero_of_one_le_re h1 (Zq251.1 h).2

theorem Zq226 (u : ℂ) : analyticOrderAt Z u ≠ ⊤ := by
  have h1 : analyticOrderAt Z 1 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero).2 (Or.inr (by rw [Z_one]; exact one_ne_zero))]
    exact ENat.zero_ne_top
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected
    (fun z _ => Z_diff.analyticAt z) isPreconnected_univ (mem_univ 1) (mem_univ u) h1

theorem Zq286 {K : Set ℂ} (hK : IsCompact K) : {s : ℂ | Z s = 0 ∧ s ∈ K}.Finite := by
  apply (hK.inter_riemannZetaZeros_finite).subset
  intro s hs
  exact ⟨hs.2, (Zq251.1 hs.1).2⟩

theorem mult_pos {u : ℂ} (h : Z u = 0) : 0 < mult u := by
  unfold mult
  have h1 : analyticOrderAt Z u ≠ 0 := analyticOrderAt_ne_zero.2 ⟨Z_diff.analyticAt u, h⟩
  have h2 := Zq226 u
  rw [← Nat.cast_analyticOrderNatAt h2] at h1
  exact Nat.pos_of_ne_zero (by exact_mod_cast h1)

theorem div_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) (n : ℕ)
    (hn : analyticOrderAt f a = n) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g a ≠ 0 ∧ ∀ s, f s = (s - a) ^ n * g s := by
  obtain ⟨h, hh, hha, hev⟩ := ((hf.analyticAt a).analyticOrderAt_eq_natCast).1 hn
  refine ⟨fun s => if s = a then h a else f s / (s - a) ^ n, ?_, by simpa using hha, ?_⟩
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 a] h := by
        filter_upwards [hev] with w hw
        by_cases hwa : w = a
        · simp [hwa]
        · simp only [hwa, if_false]
          rw [hw, smul_eq_mul]
          have : (w - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hwa)
          field_simp
      exact (hh.differentiableAt).congr_of_eventuallyEq this
    · have : (fun s => if s = a then h a else f s / (s - a) ^ n) =ᶠ[𝓝 s]
          (fun s => f s / (s - a) ^ n) := by
        filter_upwards [isOpen_ne.mem_nhds hs] with w hw
        simp [hw]
      apply DifferentiableAt.congr_of_eventuallyEq _ this
      exact (hf s).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.2 hs))
  · intro s
    by_cases hs : s = a
    · rw [hs]
      have := hev.self_of_nhds
      simpa using this
    · simp only [hs, if_false]
      have : (s - a) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hs)
      field_simp

theorem Zq285 {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a u : ℂ} (hua : u ≠ a) (n : ℕ) :
    analyticOrderAt (fun s => (s - a) ^ n * g s) u = analyticOrderAt g u := by
  have h1 : AnalyticAt ℂ (fun s : ℂ => (s - a) ^ n) u := by fun_prop
  have h2 := analyticOrderAt_mul h1 (hg.analyticAt u)
  have h3 : analyticOrderAt (fun s : ℂ => (s - a) ^ n) u = 0 :=
    analyticOrderAt_eq_zero.2 (Or.inr (pow_ne_zero _ (sub_ne_zero.2 hua)))
  rw [h3, zero_add] at h2
  exact h2

theorem factor (F : Finset ℂ) : ∀ f : ℂ → ℂ, Differentiable ℂ f →
    (∀ u ∈ F, analyticOrderAt f u ≠ ⊤) →
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ u ∈ F, g u ≠ 0) ∧
      ∀ s, f s = (∏ u ∈ F, (s - u) ^ analyticOrderNatAt f u) * g s := by
  induction F using Finset.induction_on with
  | empty => intro f hf _; exact ⟨f, hf, by simp, by simp⟩
  | insert a F haF ih =>
    intro f hf hfin
    have ha := hfin a (Finset.mem_insert_self a F)
    obtain ⟨g1, hg1, hg1a, hfg1⟩ := div_zero hf a (analyticOrderNatAt f a)
      (Nat.cast_analyticOrderNatAt ha).symm
    have hord : ∀ u ∈ F, analyticOrderAt g1 u = analyticOrderAt f u := by
      intro u hu
      have hua : u ≠ a := fun h => haF (h ▸ hu)
      have : f = fun s => (s - a) ^ analyticOrderNatAt f a * g1 s := funext hfg1
      rw [this, Zq285 hg1 hua]
    obtain ⟨g, hg, hgF, hg1g⟩ := ih g1 hg1 (fun u hu => by
      rw [hord u hu]; exact hfin u (Finset.mem_insert_of_mem hu))
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · intro h0
        apply hg1a
        rw [hg1g, h0, mul_zero]
      · exact hgF u hu
    · intro s
      rw [hfg1, hg1g, Finset.prod_insert haF]
      have : ∀ u ∈ F, analyticOrderNatAt g1 u = analyticOrderNatAt f u := by
        intro u hu; unfold analyticOrderNatAt; rw [hord u hu]
      rw [Finset.prod_congr rfl (fun u hu => by rw [this u hu])]
      ring

def En (n : ℕ) (s : ℂ) : ℂ :=
  (s - 1) * (n : ℂ) ^ (-s) + ((n : ℂ) + 1) ^ (1 - s) - (n : ℂ) ^ (1 - s)

theorem Zq241 (n : ℕ) (hn : 0 < n) : Differentiable ℂ (En n) := by
  have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  intro s
  unfold En
  apply DifferentiableAt.sub
  · apply DifferentiableAt.add
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_id.neg).const_cpow (Or.inl h1))
    · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h2)
  · exact ((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl h1)

theorem En_bound (n : ℕ) (hn : 0 < n) (s : ℂ) (hs : 0 < s.re) :
    ‖En n s‖ ≤ ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs1 : s = 1
  · subst hs1; simp [En]
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
  have h1s : (1 - s) ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
  have hns : -s ≠ 0 := neg_ne_zero.2 hs0

  set f' : ℝ → ℂ := fun u => (1 - s) * (u : ℂ) ^ (-s) with hf'
  have hderf : ∀ u : ℝ, 0 < u → HasDerivAt (fun y : ℝ => (y : ℂ) ^ (1 - s)) (f' u) u := by
    intro u hu
    have := hasDerivAt_ofReal_cpow_const hu.ne' h1s
    simpa [hf', sub_sub, add_comm] using this
  have hderf' : ∀ u : ℝ, 0 < u →
      HasDerivAt f' ((1 - s) * (-s * (u : ℂ) ^ (-s - 1))) u := by
    intro u hu
    exact (hasDerivAt_ofReal_cpow_const hu.ne' hns).const_mul (1 - s)
  have hbd2 : ∀ u ∈ Ico (n : ℝ) (n + 1), ‖(1 - s) * (-s * (u : ℂ) ^ (-s - 1))‖ ≤
      ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    intro u hu
    have hu0 : 0 < u := hn0.trans_le hu.1
    rw [norm_mul, norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hu0, norm_sub_rev]
    have : u ^ (-s - 1).re ≤ (n : ℝ) ^ (-s.re - 1) := by
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos hn0 hu.1 (by linarith)
    rw [mul_assoc]
    gcongr

  set K := ‖s - 1‖ * ‖s‖ * (n : ℝ) ^ (-s.re - 1) with hK
  have step1 : ∀ u ∈ Icc (n : ℝ) (n + 1), ‖f' u - f' n‖ ≤ K * (u - n) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment' _ hbd2
    intro u hu
    exact (hderf' u (hn0.trans_le hu.1)).hasDerivWithinAt

  have step2 := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun u : ℝ => (u : ℂ) ^ (1 - s) - f' n * u) (f' := fun u => f' u - f' n) (C := K)
    (a := n) (b := n + 1) (fun u hu => by
      have h := (hderf u (hn0.trans_le hu.1)).sub ((hasDerivAt_id u).ofReal_comp.const_mul (f' n))
      convert h.hasDerivWithinAt using 1
      · funext y; simp
      · simp)
    (fun u hu => (step1 u (Ico_subset_Icc_self hu)).trans (by
      have : u - n ≤ 1 := by linarith [hu.2]
      have hK0 : 0 ≤ K := by positivity
      nlinarith [hu.1]))
    (n + 1) ⟨by linarith, le_refl _⟩
  have e : En n s = ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - f' n * (((n : ℝ) + 1 : ℝ) : ℂ)) -
      ((((n : ℝ)) : ℂ) ^ (1 - s) - f' n * ((n : ℝ) : ℂ)) := by
    simp only [En, hf']
    push_cast
    ring
  rw [e]
  simpa using step2

theorem Zq112 {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 hp)
  simpa using h

def Sser (s : ℂ) : ℂ := ∑' n : ℕ, En (n + 1) s

theorem Zq280 (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have := En_bound (n + 1) (Nat.succ_pos n) s hs
  simpa using this

theorem Zq274 (s : ℂ) (hs : 0 < s.re) : Summable (fun n : ℕ => ‖En (n + 1) s‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => Zq280 n s hs)
    ((Zq112 (by linarith : -s.re - 1 < -1)).mul_left _)

theorem Zq312 (s : ℂ) (N : ℕ) : ∑ n ∈ Finset.range N, En (n + 1) s =
    (s - 1) * ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s) + ((N : ℂ) + 1) ^ (1 - s) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    simp only [En]
    push_cast
    ring

theorem Sser_eq (s : ℂ) (hs : 1 < s.re) : Sser s = (s - 1) * riemannZeta s - 1 := by
  have hsum := (Zq274 s (by linarith)).of_norm.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-s)) atTop
      (𝓝 (riemannZeta s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hs' : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
      simpa using this
    have := hs'.hasSum.tendsto_sum_nat
    simpa [cpow_neg, one_div] using this
  have h3 : Tendsto (fun N : ℕ => ((N : ℂ) + 1) ^ (1 - s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : (fun N : ℕ => ‖((N : ℂ) + 1) ^ (1 - s)‖) = fun N : ℕ => ((N : ℝ) + 1) ^ (1 - s.re) := by
      funext N
      have : ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [this, norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp
    rw [this]
    have := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine this.congr (fun N => ?_)
    simp only [Function.comp]
    ring_nf
  have h4 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, En (n + 1) s) atTop
      (𝓝 ((s - 1) * riemannZeta s + 0 - 1)) := by
    simp_rw [Zq312]
    exact ((h2.const_mul _).add h3).sub_const 1
  rw [Sser]
  rw [tendsto_nhds_unique hsum h4]
  ring

theorem Zq325 {a K : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ Sser ({s : ℂ | a < s.re} ∩ ball 0 K) := by
  have hU : IsOpen ({s : ℂ | a < s.re} ∩ ball 0 K) :=
    (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  refine differentiableOn_tsum_of_summable_norm
    ((Zq112 (by linarith : -a - 1 < -1)).mul_left ((K + 1) * K))
    (fun n => (Zq241 (n + 1) (Nat.succ_pos n)).differentiableOn) hU ?_
  intro n w hw
  have hw1 : a < w.re := hw.1
  have hw2 : ‖w‖ < K := by simpa using hw.2
  refine (Zq280 n w (by linarith)).trans ?_
  have h1 : ‖w - 1‖ ≤ K + 1 := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ K + 1 := by simp; linarith
  have h2 : ((n : ℝ) + 1) ^ (-w.re - 1) ≤ ((n : ℝ) + 1) ^ (-a - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by linarith)
  have h3 : 0 ≤ ((n : ℝ) + 1) ^ (-w.re - 1) := by positivity
  calc ‖w - 1‖ * ‖w‖ * ((n : ℝ) + 1) ^ (-w.re - 1) ≤ (K + 1) * K * ((n : ℝ) + 1) ^ (-a - 1) := by
        have hK : 0 < K := lt_of_le_of_lt (norm_nonneg w) hw2
        gcongr

theorem Zq321 {s : ℂ} (hs : 0 < s.re) : Z s = 1 + Sser s := by
  set a := min (s.re / 2) 1
  set K := ‖s‖ + 3
  have ha : 0 < a := lt_min (by positivity) one_pos
  have ha1 : a ≤ 1 := min_le_right _ _
  have has : a < s.re := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set V := {s : ℂ | a < s.re} ∩ ball 0 K
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_re).inter isOpen_ball
  have hVc : IsPreconnected V :=
    ((convex_halfSpace_re_gt a).inter (convex_ball 0 K)).isPreconnected
  have h2V : (2 : ℂ) ∈ V := by
    refine ⟨?_, ?_⟩
    · show a < (2 : ℂ).re
      simp only [re_ofNat]
      linarith
    · simp [K]; linarith [norm_nonneg s]
  have hsV : s ∈ V := ⟨has, by simp [K]⟩
  have hf : AnalyticOnNhd ℂ Z V := fun z _ => Z_diff.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => 1 + Sser s) V :=
    ((differentiableOn_const 1).add (Zq325 ha)).analyticOnNhd hV
  have heq : Z =ᶠ[𝓝 (2 : ℂ)] (fun s => 1 + Sser s) := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [this] with w hw
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [Z_eq hw1, Sser_eq w hw]; ring
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hVc h2V heq hsV

theorem Z_bound : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 20 ≤ s.re → ‖Z s‖ ≤ C * (‖s‖ + 1) ^ 2 := by
  set C0 := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(21 / 20 : ℝ))
  have hC0 : 0 ≤ C0 := tsum_nonneg fun n => by positivity
  refine ⟨C0 + 1, by linarith, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  rw [Zq321 hs0, Sser]
  have hsum := Zq274 s hs0
  have hb : ∑' n : ℕ, ‖En (n + 1) s‖ ≤ ‖s - 1‖ * ‖s‖ * C0 := by
    rw [← tsum_mul_left]
    refine hsum.tsum_le_tsum (fun n => (Zq280 n s hs0).trans ?_)
      ((Zq112 (by norm_num)).mul_left _)
    gcongr
    · linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · linarith
  have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 := by simp
  calc ‖1 + ∑' n : ℕ, En (n + 1) s‖ ≤ 1 + ‖s - 1‖ * ‖s‖ * C0 := by
        refine (norm_add_le _ _).trans ?_
        simp only [norm_one]
        gcongr
        exact (norm_tsum_le_tsum_norm hsum).trans hb
    _ ≤ (C0 + 1) * (‖s‖ + 1) ^ 2 := by
        have : ‖s - 1‖ * ‖s‖ ≤ (‖s‖ + 1) ^ 2 := by nlinarith [norm_nonneg s, norm_nonneg (s - 1)]
        nlinarith [norm_nonneg s]

theorem Zq339 : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, 6 / 5 ≤ s.re → c ≤ ‖riemannZeta s‖ := by

  have hsum : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖) := by
    have h := (ArithmeticFunction.LSeriesSummable_moebius_iff (s := (6 / 5 : ℂ))).2 (by norm_num)
    exact h.norm
  set C1 := ∑' n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖
  have hC1 : 0 ≤ C1 := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 / (C1 + 1), by positivity, fun s hs => ?_⟩
  have hs1 : 1 < s.re := by linarith
  have hprod := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1] at hprod
  have hle : ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ ≤ C1 := by
    have hb : ∀ n, ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖ ≤
        ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (6 / 5 : ℂ) n‖ := fun n =>
      LSeries.norm_term_le_of_re_le_re _ (by simpa using hs) n
    have hs' : Summable (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) s n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hsum
    exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hb hsum)
  have h1 : 1 = ‖riemannZeta s‖ * ‖LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s‖ := by
    rw [← norm_mul, hprod]; simp
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (riemannZeta s), norm_nonneg (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s)]

def ctr (t : ℝ) : ℂ := 6 / 5 + t * I

def zball (c : ℂ) : Finset ℂ := (Zq286 (isCompact_closedBall c (11 / 20))).toFinset

theorem Zq165 {c u : ℂ} : u ∈ zball c ↔ Z u = 0 ∧ u ∈ closedBall c (11 / 20) := by
  simp [zball]

theorem ctr_re (t : ℝ) : (ctr t).re = 6 / 5 := by simp [ctr]
theorem Zq313 (t : ℝ) : ‖ctr t‖ ≤ |t| + 6 / 5 := by
  unfold ctr
  calc ‖(6 / 5 : ℂ) + t * I‖ ≤ ‖(6 / 5 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
    _ = |t| + 6 / 5 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num; ring

theorem Zq268 {g : ℂ → ℂ} (hg : Differentiable ℂ g) (F : Finset ℂ) (m : ℂ → ℕ)
    {s : ℂ} (hsF : ∀ u ∈ F, s ≠ u) (hgs : g s ≠ 0) :
    logDeriv (fun z => (∏ u ∈ F, (z - u) ^ m u) * g z) s =
      ∑ u ∈ F, (m u : ℂ) / (s - u) + deriv g s / g s := by
  have hP : (∏ u ∈ F, (s - u) ^ m u) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))
  rw [logDeriv_mul s hP hgs (by fun_prop) (hg s)]
  rw [logDeriv_prod (f := fun u z => (z - u) ^ m u) (x := s)
    (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (hsF u hu))) (fun u _ => by fun_prop)]
  rw [logDeriv_apply g s]
  congr 1
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
  have : deriv (fun z : ℂ => z - u) s = 1 := by simp
  rw [this]
  field_simp

theorem bc_at {h : ℂ → ℂ} {c : ℂ} {R Λ : ℝ} (hR : 0 < R) (hΛ : 0 < Λ)
    (hd : DifferentiableOn ℂ h (ball c R)) (hre : ∀ w ∈ ball c R, (h w).re ≤ Λ) (h0 : h c = 0)
    {w : ℂ} (hw : w ∈ ball c R) : ‖h w‖ ≤ 2 * Λ * ‖w - c‖ / (R - ‖w - c‖) := by
  have hmaps : ∀ z ∈ ball (0 : ℂ) R, c + z ∈ ball c R := by
    intro z hz; simpa [dist_eq_norm] using hz
  have hd' : DifferentiableOn ℂ (fun z => h (c + z)) (ball 0 R) :=
    hd.comp (by fun_prop) hmaps
  have := Complex.borelCaratheodory_zero (f := fun z => h (c + z)) (z := w - c) hΛ hd'
    (fun z hz => hre _ (hmaps z hz)) hR (by simpa [dist_eq_norm] using hw) (by simpa using h0)
  simpa using this

theorem Zq314 {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c : ℂ} {R : ℝ}
    (hne : ∀ w ∈ ball c R, g w ≠ 0) (hc : c ∈ ball c R) :
    ∃ h : ℂ → ℂ, h c = 0 ∧ (∀ w ∈ ball c R, HasDerivAt h (deriv g w / g w) w) ∧
      ∀ w ∈ ball c R, g w = g c * Complex.exp (h w) := by
  have hdg : Differentiable ℂ (deriv g) := fun w => ((hg.analyticAt w).deriv).differentiableAt
  have hdiff : DifferentiableOn ℂ (fun w => deriv g w / g w) (ball c R) :=
    fun w hw => ((hdg w).div (hg w) (hne w hw)).differentiableWithinAt
  obtain ⟨H, hH0, hH⟩ := (hdiff.isExactOn_ball).with_val_at c 0
  refine ⟨H, hH0, hH, ?_⟩
  have hφd : ∀ w ∈ ball c R, HasDerivAt (fun w => g w * Complex.exp (-H w)) 0 w := by
    intro w hw
    have h1 := (hg w).hasDerivAt
    have h2 := ((hH w hw).neg).cexp
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have := hne w hw
    field_simp
    ring
  intro w hw
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected
    (f := fun w => g w * Complex.exp (-H w))
    (fun z hz => (hφd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hφd z hz).deriv) hw hc
  simp only [hH0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add]
  simp

theorem Zq262 (A0 : ℝ) (t : ℝ) (CZ m0 : ℝ) (hCZ : 0 < CZ) (hm0 : 0 < m0)
    (hA0 : |Real.log (CZ / m0)| ≤ A0) :
    Real.log (CZ * (|t| + 4) ^ 2 / m0) ≤ (A0 + 4) * Real.log (|t| + 3) := by
  have ht : 0 ≤ |t| := abs_nonneg t
  have hL : 1 ≤ Real.log (|t| + 3) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have h1 : Real.log (CZ * (|t| + 4) ^ 2 / m0) = Real.log (CZ / m0) + 2 * Real.log (|t| + 4) := by
    rw [show CZ * (|t| + 4) ^ 2 / m0 = CZ / m0 * (|t| + 4) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h2 : Real.log (|t| + 4) ≤ 2 * Real.log (|t| + 3) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((|t| + 3) ^ (2 : ℝ)) = (|t| + 3) * (|t| + 3) by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add (by positivity)]; simp]
    nlinarith
  have h3 : Real.log (CZ / m0) ≤ A0 := (le_abs_self _).trans hA0
  have hA0' : 0 ≤ A0 := (abs_nonneg _).trans hA0
  nlinarith

theorem landau : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    (∑ u ∈ zball (ctr t), (mult u : ℝ)) ≤ C * Real.log (|t| + 3) ∧
    ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤
        C * Real.log (|t| + 3) := by
  obtain ⟨CZ, hCZ, hZb⟩ := Z_bound
  obtain ⟨cz, hcz, hzl⟩ := Zq339
  set m0 := cz / 5 with hm0def
  have hm0 : 0 < m0 := by positivity
  set A0 := |Real.log (CZ / m0)|
  have hl12 : 0 < Real.log (12 / 11) := Real.log_pos (by norm_num)
  refine ⟨(A0 + 5) * (1680 + 1 / Real.log (12 / 11)), by positivity, fun t => ?_⟩
  set c := ctr t with hc
  set F := zball c with hF
  set L := Real.log (|t| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg t]
  set M := CZ * (|t| + 4) ^ 2 with hMdef
  have hM0 : 0 < M := by positivity
  set Λ := Real.log (M / m0) with hΛdef
  have hΛ : Λ ≤ (A0 + 4) * L := Zq262 A0 t CZ m0 hCZ hm0 le_rfl
  obtain ⟨g, hg, hgF, hZg⟩ := factor F Z Z_diff (fun u _ => Zq226 u)
  set n := ∑ u ∈ F, mult u with hn
  have hmult : ∀ u, analyticOrderNatAt Z u = mult u := fun u => rfl
  simp only [hmult] at hZg

  have hZbd : ∀ z ∈ closedBall c (23 / 20), ‖Z z‖ ≤ M := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : 1 / 20 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc, ctr_re] at this
      have := neg_abs_le (z.re - 6 / 5); linarith
    refine (hZb z hre).trans ?_
    have hz' : ‖z‖ ≤ |t| + 47 / 20 := by
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
        _ ≤ 23 / 20 + (|t| + 6 / 5) := add_le_add hz (Zq313 t)
        _ = |t| + 47 / 20 := by ring
    have : (‖z‖ + 1) ^ 2 ≤ (|t| + 4) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [hMdef]; exact mul_le_mul_of_nonneg_left this hCZ.le

  have hZc : m0 ≤ ‖Z c‖ := by
    have hc1 : c ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hc, ctr_re] at this; norm_num at this
    rw [Z_eq hc1, norm_mul]
    have h1 : 1 / 5 ≤ ‖c - 1‖ := by
      have := Complex.abs_re_le_norm (c - 1)
      rw [sub_re, hc, ctr_re] at this; norm_num at this ⊢; linarith
    have h2 := hzl c (by rw [hc, ctr_re])
    rw [hm0def]
    calc cz / 5 = 1 / 5 * cz := by ring
      _ ≤ ‖c - 1‖ * ‖riemannZeta c‖ := by gcongr

  have hPsph : ∀ z ∈ sphere c (23 / 20), (3 / 5 : ℝ) ^ n ≤ ‖∏ u ∈ F, (z - u) ^ mult u‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (by norm_num)
    have hu' := (Zq165.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    have := norm_sub_norm_le (z - c) (u - c)
    rw [show z - c - (u - c) = z - u by ring] at this
    linarith
  have hPc : ‖∏ u ∈ F, (c - u) ^ mult u‖ ≤ (11 / 20 : ℝ) ^ n := by
    rw [norm_prod, hn, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod (fun _ _ => by positivity)
    intro u hu
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hu' := (Zq165.1 hu).2
    rw [mem_closedBall, dist_eq_norm] at hu'
    rw [norm_sub_rev]; exact hu'

  have hgsph : ∀ z ∈ frontier (ball c (23 / 20)), ‖g z‖ ≤ M / (3 / 5) ^ n := by
    intro z hz
    rw [frontier_ball c (by norm_num)] at hz
    have h1 := hPsph z hz
    have h2 := hZbd z (sphere_subset_closedBall hz)
    rw [hZg z, norm_mul] at h2
    rw [le_div_iff₀ (by positivity)]
    calc ‖g z‖ * (3 / 5) ^ n ≤ ‖g z‖ * ‖∏ u ∈ F, (z - u) ^ mult u‖ := by gcongr
      _ = ‖∏ u ∈ F, (z - u) ^ mult u‖ * ‖g z‖ := by ring
      _ ≤ M := h2
  have hgball : ∀ w ∈ closedBall c (23 / 20), ‖g w‖ ≤ M / (3 / 5) ^ n := by
    intro w hw
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hg.diffContOnCl hgsph
    rwa [closure_ball c (by norm_num)]
  have hgc : m0 / (11 / 20) ^ n ≤ ‖g c‖ := by
    rw [div_le_iff₀ (by positivity)]
    calc m0 ≤ ‖Z c‖ := hZc
      _ = ‖∏ u ∈ F, (c - u) ^ mult u‖ * ‖g c‖ := by rw [hZg c, norm_mul]
      _ ≤ (11 / 20) ^ n * ‖g c‖ := by gcongr
      _ = ‖g c‖ * (11 / 20) ^ n := by ring

  have hcount : (n : ℝ) * Real.log (12 / 11) ≤ Λ := by
    have h1 := hgball c (mem_closedBall_self (by norm_num))
    have h2 : m0 / (11 / 20) ^ n ≤ M / (3 / 5) ^ n := hgc.trans h1
    have h3 : (12 / 11 : ℝ) ^ n ≤ M / m0 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
      rw [le_div_iff₀ hm0]
      have e : (12 / 11 : ℝ) ^ n * (11 / 20) ^ n = (3 / 5) ^ n := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 11 / 20) n]
    have := Real.log_le_log (by positivity) h3
    rw [Real.log_pow] at this
    exact this
  have hΛ0 : 0 ≤ Λ := le_trans (by positivity) hcount
  refine ⟨?_, ?_⟩
  ·
    have : (n : ℝ) ≤ Λ / Real.log (12 / 11) := by rw [le_div_iff₀ hl12]; exact hcount
    have hsum : (∑ u ∈ F, (mult u : ℝ)) = n := by rw [hn]; push_cast; rfl
    rw [hsum]
    calc (n : ℝ) ≤ Λ / Real.log (12 / 11) := this
      _ ≤ (A0 + 4) * L / Real.log (12 / 11) := by gcongr
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          rw [div_le_iff₀ hl12]
          have : 0 ≤ (A0 + 5) * 1680 * L * Real.log (12 / 11) := by positivity
          have e : (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L * Real.log (12 / 11) =
              (A0 + 5) * 1680 * L * Real.log (12 / 11) + (A0 + 5) * L := by field_simp
          rw [e]; nlinarith
  · intro s hs hZs

    have hgne : ∀ w ∈ ball c (11 / 20), g w ≠ 0 := by
      intro w hw hgw
      by_cases hwF : w ∈ F
      · exact hgF w hwF hgw
      · apply hwF
        rw [hF, Zq165]
        refine ⟨by rw [hZg w, hgw, mul_zero], ball_subset_closedBall hw⟩
    obtain ⟨h, hh0, hhd, hhg⟩ := Zq314 hg hgne (mem_ball_self (by norm_num))

    have hre : ∀ w ∈ ball c (11 / 20), (h w).re ≤ Λ + 1 := by
      intro w hw
      have h1 := hgball w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
      have h2 : ‖g w‖ = ‖g c‖ * Real.exp (h w).re := by
        rw [hhg w hw, norm_mul, Complex.norm_exp]
      have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (by positivity) hgc
      have h3 : Real.exp (h w).re ≤ M / m0 := by
        have h4 : ‖g c‖ * Real.exp (h w).re ≤ M / (3 / 5) ^ n := h2 ▸ h1
        have h5 : M / (3 / 5) ^ n ≤ (M / m0) * ‖g c‖ := by
          have h7 : M / (3 / 5) ^ n ≤ M / (11 / 20) ^ n :=
            div_le_div_of_nonneg_left hM0.le (by positivity)
              (pow_le_pow_left₀ (by norm_num) (by norm_num) n)
          have h6 : (M / m0) * (m0 / (11 / 20) ^ n) ≤ (M / m0) * ‖g c‖ := by gcongr
          have e : (M / m0) * (m0 / (11 / 20) ^ n) = M / (11 / 20) ^ n := by field_simp
          rw [e] at h6
          exact h7.trans h6
        have := h4.trans h5
        nlinarith
      have := (Real.le_log_iff_exp_le (by positivity)).2 h3
      linarith
    have hdiffh : DifferentiableOn ℂ h (ball c (11 / 20)) :=
      fun w hw => (hhd w hw).differentiableAt.differentiableWithinAt

    have hsball : s ∈ ball c (11 / 20) := by
      rw [mem_ball, dist_eq_norm]; linarith
    have hsub : closedBall s (1 / 40) ⊆ ball c (11 / 20) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm]
      calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
        _ < 11 / 20 := by linarith
    have hcauchy : ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      · exact DifferentiableOn.diffContOnCl
          (hdiffh.mono (closure_ball s (by norm_num : (1 / 40 : ℝ) ≠ 0) ▸ hsub))
      · intro z hz
        have hz' : z ∈ ball c (11 / 20) := hsub (sphere_subset_closedBall hz)
        have hzc : ‖z - c‖ ≤ 21 / 40 := by
          rw [mem_sphere, dist_eq_norm] at hz
          calc ‖z - c‖ ≤ ‖z - s‖ + ‖s - c‖ := by simpa using norm_add_le (z - s) (s - c)
            _ ≤ 21 / 40 := by linarith
        have hbc := bc_at (by norm_num) (by linarith) hdiffh hre hh0 hz'
        refine hbc.trans ?_
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg (z - c)]
    have hderiv : deriv h s = deriv g s / g s := (hhd s hsball).deriv
    have hsF : ∀ u ∈ F, s ≠ u := by
      intro u hu hsu
      exact hZs (hsu ▸ (Zq165.1 hu).1)
    have hlog : deriv Z s / Z s = ∑ u ∈ F, (mult u : ℂ) / (s - u) + deriv g s / g s := by
      have hfun : Z = fun z => (∏ u ∈ F, (z - u) ^ mult u) * g z := funext hZg
      rw [← logDeriv_apply, hfun]
      exact Zq268 hg F mult hsF (hgne s hsball)
    rw [hlog, add_sub_cancel_left, ← hderiv]
    calc ‖deriv h s‖ ≤ 42 * (Λ + 1) / (1 / 40) := hcauchy
      _ = 1680 * (Λ + 1) := by ring
      _ ≤ (A0 + 5) * (1680 + 1 / Real.log (12 / 11)) * L := by
          have hA0 : 0 ≤ A0 := abs_nonneg _
          have h1 : Λ + 1 ≤ (A0 + 5) * L := by nlinarith
          have h2 : 0 ≤ (A0 + 5) * (1 / Real.log (12 / 11)) * L := by positivity
          nlinarith

def Lf (s : ℂ) : ℂ := -deriv Z s / Z s + 1 / (s - 1)

theorem Zq263 : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
  funext s; simp [DirichletCharacter.LFunctionTrivChar]

theorem deriv_Z {s : ℂ} (hs : s ≠ 1) :
    deriv Z s = (s - 1) * deriv riemannZeta s + riemannZeta s := by
  have := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  rw [Zq263] at this
  exact this

theorem Zq200 {s : ℂ} (hs : 1 < s.re) :
    Lf s = LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have hs1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, Lf, deriv_Z hs1,
    Z_eq hs1]
  field_simp
  ring

theorem Zq233 {w : ℂ} (hw : ‖w‖ = 1) : 0 ≤ (3 + 4 * w + w ^ 2).re := by
  have h : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this; nlinarith
  have : (3 + 4 * w + w ^ 2).re = 2 * (1 + w.re) ^ 2 := by
    simp only [add_re, mul_re, pow_two]; norm_num; nlinarith
  rw [this]; positivity

theorem Zq275 {σ γ : ℝ} (hσ : 1 < σ) :
    0 ≤ (3 * Lf σ + 4 * Lf (σ + γ * I) + Lf (σ + 2 * γ * I)).re := by
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  have hre1 : 1 < ((σ : ℂ)).re := by simpa using hσ
  have hre2 : 1 < ((σ : ℂ) + γ * I).re := by simpa using hσ
  have hre3 : 1 < ((σ : ℂ) + 2 * γ * I).re := by simpa using hσ
  rw [Zq200 hre1, Zq200 hre2, Zq200 hre3]
  have h1 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre1).LSeriesHasSum
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre2).LSeriesHasSum
  have h3 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hre3).LSeriesHasSum
  have hsum := Complex.hasSum_re (((h1.mul_left 3).add (h2.mul_left 4)).add h3)
  refine hsum.nonneg fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [LSeries.term, hn.ne', if_false]
  set w : ℂ := (n : ℂ) ^ (-(γ * I)) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_natCast_cpow_of_pos hn]; simp
  have hp : ∀ k : ℕ, (n : ℂ) ^ ((σ : ℂ) + k * γ * I) = (n : ℂ) ^ (σ : ℂ) * (w ^ k)⁻¹ := by
    intro k
    rw [cpow_add _ _ hn0, hw, ← cpow_nat_mul,
      show (k : ℂ) * -((γ : ℂ) * I) = -(k * γ * I) by ring, cpow_neg, inv_inv]
  have e1 := hp 1
  have e2 := hp 2
  simp only [Nat.cast_one, one_mul, pow_one, Nat.cast_ofNat] at e1 e2
  rw [e1, e2]
  have hnσ : (n : ℂ) ^ (σ : ℂ) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← ofReal_natCast, ofReal_cpow (by positivity)]
  rw [hnσ]
  have hw0 : w ≠ 0 := by intro h; rw [h] at hwn; simp at hwn
  have hpos : 0 < (n : ℝ) ^ σ := by positivity
  have key : 3 * ((f n) / ((n : ℝ) ^ σ : ℝ)) + 4 * ((f n) / (((n : ℝ) ^ σ : ℝ) * w⁻¹)) +
      (f n) / (((n : ℝ) ^ σ : ℝ) * (w ^ 2)⁻¹) =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) * (3 + 4 * w + w ^ 2) := by
    simp only [f]
    push_cast
    field_simp
  simp only [f] at key
  rw [key, re_ofReal_mul]
  exact mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hpos.le)
    (Zq233 hwn)

theorem Zq296 : ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℂ, Z ρ = 0 → |ρ.im| ≤ 1 → ρ.re ≤ 1 - η := by
  set K : Set ℂ := (fun y : ℝ => (1 : ℂ) + y * I) '' Icc (-1) 1
  have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
  have hU : IsOpen {s : ℂ | Z s ≠ 0} := isOpen_ne_fun Z_diff.continuous continuous_const
  have hKU : K ⊆ {s : ℂ | Z s ≠ 0} := by
    rintro _ ⟨y, -, rfl⟩ h
    have := Zq121 h
    simp at this
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ / 2, by positivity, fun ρ hρ him => ?_⟩
  by_contra hlt
  push Not at hlt
  have hρ1 := Zq121 hρ
  have hmem : ρ ∈ Metric.thickening δ K := by
    rw [Metric.mem_thickening_iff]
    refine ⟨1 + ρ.im * I, ⟨ρ.im, ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩,
      rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have : ρ - (1 + ρ.im * I) = ((ρ.re - 1 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  exact hδK hmem hρ

theorem Zq198 {m : ℝ} {z : ℂ} (hm : 0 ≤ m) (hz : 0 ≤ z.re) : 0 ≤ ((m : ℂ) / z).re := by
  rw [div_eq_mul_inv, re_ofReal_mul, inv_re]
  exact mul_nonneg hm (div_nonneg hz (normSq_nonneg _))

theorem Lf_upper {C : ℝ} (hland : ∀ t : ℝ, ∀ s : ℂ, ‖s - ctr t‖ ≤ 1 / 2 → Z s ≠ 0 →
      ‖deriv Z s / Z s - ∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)‖ ≤ C * Real.log (|t| + 3))
    {t σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 11 / 10) :
    (Lf (σ + t * I)).re ≤ C * Real.log (|t| + 3)
      - (∑ u ∈ zball (ctr t), (mult u : ℂ) / ((σ + t * I : ℂ) - u)).re
      + (1 / ((σ + t * I : ℂ) - 1)).re := by
  set s : ℂ := σ + t * I
  have hs : ‖s - ctr t‖ ≤ 1 / 2 := by
    have : s - ctr t = ((σ - 6 / 5 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [s, ctr]
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hZs : Z s ≠ 0 := fun h => by
    have := Zq121 h; simp [s] at this; linarith
  have h := hland t s hs hZs
  have h2 := (Complex.abs_re_le_norm _).trans h
  rw [sub_re] at h2
  have h3 := neg_abs_le ((deriv Z s / Z s).re - (∑ u ∈ zball (ctr t), (mult u : ℂ) / (s - u)).re)
  unfold Lf
  rw [add_re, neg_div, neg_re]
  linarith

theorem Zq353 {F : Finset ℂ} {s ρ : ℂ} (hρ : ρ ∈ F) (hre : ∀ u ∈ F, u.re ≤ s.re) :
    (((mult ρ : ℝ) : ℂ) / (s - ρ)).re ≤ (∑ u ∈ F, (mult u : ℂ) / (s - u)).re := by
  rw [re_sum]
  have := Finset.single_le_sum (f := fun u => ((mult u : ℂ) / (s - u)).re)
    (fun u hu => by
      have := Zq198 (m := (mult u : ℝ)) (z := s - u) (Nat.cast_nonneg _)
        (by rw [sub_re]; linarith [hre u hu])
      simpa using this) hρ
  simpa using this

set_option maxHeartbeats 1000000 in
theorem Zq327 : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, Z ρ = 0 →
    ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨C, hC, hland⟩ := landau
  obtain ⟨η0, hη0, hlow⟩ := Zq296
  set K := 3 * C * Real.log 3 + 6 * C + 5 with hK
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hK5 : 5 ≤ K := by
    have : 0 ≤ 3 * C * Real.log 3 + 6 * C := by positivity
    linarith
  refine ⟨min (7 / (200 * K)) (min (7 / 20) η0), by positivity, fun ρ hρ => ?_⟩
  set β := ρ.re
  set γ := ρ.im
  set L := Real.log (|γ| + 3) with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith [abs_nonneg γ]
  have hβ1 : β < 1 := Zq121 hρ
  have hcL : ∀ c' : ℝ, 0 ≤ c' → c' / L ≤ c' := fun c' hc' => div_le_self hc' hL
  have hmin1 := min_le_left (7 / (200 * K)) (min (7 / 20) η0)
  have hmin2 := (min_le_right (7 / (200 * K)) (min (7 / 20) η0)).trans (min_le_left _ _)
  have hmin3 := (min_le_right (7 / (200 * K)) (min (7 / 20) η0)).trans (min_le_right _ _)
  set c := min (7 / (200 * K)) (min (7 / 20) η0)
  have hc0 : 0 ≤ c := by positivity
  have hcLc : c / L ≤ c := hcL c hc0
  by_cases hsmall : β < 13 / 20
  · linarith
  by_cases hlow' : |γ| ≤ 1
  · have := hlow ρ hρ hlow'; linarith
  push Not at hsmall hlow'

  set δ := 1 / (8 * K * L) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 40 := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set σ := 1 + δ
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 11 / 10 := by linarith
  have h341 := Zq275 (σ := σ) (γ := γ) hσ1

  have b0 : (Lf ((σ : ℂ) + (0 : ℝ) * I)).re ≤ C * Real.log 3 + 1 / δ := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := 0) hσ1 hσ2
    have hsum : 0 ≤ (∑ u ∈ zball (ctr 0), (mult u : ℂ) / (((σ : ℂ) + (0 : ℝ) * I) - u)).re := by
      rw [re_sum]
      refine Finset.sum_nonneg fun u hu => Zq198 (Nat.cast_nonneg _) ?_
      have := Zq121 (Zq165.1 hu).1
      simp; linarith
    have hpole : (1 / (((σ : ℂ) + (0 : ℝ) * I) - 1)).re = 1 / δ := by
      have : ((σ : ℂ) + (0 : ℝ) * I) - 1 = ((δ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [σ]
      rw [this]; simp
    simp only [abs_zero, zero_add] at h
    linarith

  have b1 : (Lf ((σ : ℂ) + γ * I)).re ≤ C * L - 1 / (σ - β) + 1 := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := γ) hσ1 hσ2
    have hρF : ρ ∈ zball (ctr γ) := by
      rw [Zq165]
      refine ⟨hρ, ?_⟩
      rw [mem_closedBall, dist_eq_norm]
      have : ρ - ctr γ = ((β - 6 / 5 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ctr, β, γ]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hge := Zq353 (s := (σ : ℂ) + γ * I) hρF (fun u hu => by
      have := Zq121 (Zq165.1 hu).1
      simp; linarith)
    have hval : (((mult ρ : ℝ) : ℂ) / (((σ : ℂ) + γ * I) - ρ)).re = mult ρ / (σ - β) := by
      have : ((σ : ℂ) + γ * I) - ρ = ((σ - β : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [β, γ]
      rw [this, ← ofReal_div, ofReal_re]
    have hm1 : (1 : ℝ) ≤ mult ρ := by exact_mod_cast mult_pos hρ
    have hσβ : 0 < σ - β := by linarith
    have hm : 1 / (σ - β) ≤ mult ρ / (σ - β) := by gcongr
    have hpole : (1 / (((σ : ℂ) + γ * I) - 1)).re ≤ 1 := by
      have : ((σ : ℂ) + γ * I) - 1 = δ + γ * I := by simp [σ]; ring
      rw [this, one_div, inv_re, normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      rw [div_le_one (by nlinarith)]
      have : 1 ≤ γ * γ := by nlinarith [abs_mul_abs_self γ]
      nlinarith
    push_cast at hge hval
    linarith

  have b2 : (Lf ((σ : ℂ) + 2 * γ * I)).re ≤ 2 * C * L + 1 := by
    have h := Lf_upper (fun t s hs hz => hland t |>.2 s hs hz) (t := 2 * γ) hσ1 hσ2
    have hsum : 0 ≤ (∑ u ∈ zball (ctr (2 * γ)), (mult u : ℂ) /
        (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - u)).re := by
      rw [re_sum]
      refine Finset.sum_nonneg fun u hu => Zq198 (Nat.cast_nonneg _) ?_
      have := Zq121 (Zq165.1 hu).1
      simp; linarith
    have hpole : (1 / (((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1)).re ≤ 1 := by
      have : ((σ : ℂ) + ((2 * γ : ℝ) : ℂ) * I) - 1 = δ + ((2 * γ : ℝ) : ℂ) * I := by
        simp [σ]; ring
      rw [this, one_div, inv_re, normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      rw [div_le_one (by nlinarith)]
      have : 1 ≤ γ * γ := by nlinarith [abs_mul_abs_self γ]
      nlinarith
    have hlog : Real.log (|2 * γ| + 3) ≤ 2 * L := by
      rw [hLdef, ← Real.log_rpow (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [show ((|γ| + 3) ^ (2 : ℝ)) = (|γ| + 3) * (|γ| + 3) by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add (by positivity)]; simp]
      rw [abs_mul]; norm_num; nlinarith [abs_nonneg γ]
    have : (((2 * γ : ℝ) : ℂ)) = 2 * (γ : ℂ) := by push_cast; ring
    rw [this] at h hsum hpole
    have hC2 := mul_le_mul_of_nonneg_left hlog hC.le
    linarith

  have hcomb : 0 ≤ 3 * (C * Real.log 3 + 1 / δ) + 4 * (C * L - 1 / (σ - β) + 1) +
      (2 * C * L + 1) := by
    have e : (3 * Lf σ + 4 * Lf (σ + γ * I) + Lf (σ + 2 * γ * I)).re =
        3 * (Lf ((σ : ℂ) + (0 : ℝ) * I)).re + 4 * (Lf ((σ : ℂ) + γ * I)).re +
          (Lf ((σ : ℂ) + 2 * γ * I)).re := by
      simp
    linarith
  have hσβ : 0 < σ - β := by linarith
  have h4 : 4 / (σ - β) ≤ 25 * K * L := by
    have e1 : 1 / δ = 8 * K * L := by rw [hδ]; field_simp
    have e2 : 4 * (1 / (σ - β)) = 4 / (σ - β) := by ring
    have : 3 * (C * Real.log 3) + 4 * (C * L) + 4 + 2 * C * L + 1 ≤ K * L := by
      have hh := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 3 * C * Real.log 3)
      rw [hK]; nlinarith
    linarith
  have h5 : 4 / (25 * K * L) ≤ σ - β := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hσβ] at h4
    linarith
  have h6 : c / L ≤ 7 / (200 * K * L) := by
    rw [show 7 / (200 * K * L) = 7 / (200 * K) / L by field_simp]
    gcongr
  have h7 : σ = 1 + 1 / (8 * K * L) := rfl
  have h8 : 4 / (25 * K * L) - 1 / (8 * K * L) = 7 / (200 * K * L) := by field_simp; ring
  linarith

end OMAHoheisel

theorem W3c_zeta : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
    1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0 := by
  obtain ⟨c, hc, hz⟩ := OMAHoheisel.Zq327
  refine ⟨c / 2, by positivity, fun s hs hre hzeta => ?_⟩
  have hZ : OMAHoheisel.Z s = 0 := OMAHoheisel.Zq251.2 ⟨hs, hzeta⟩
  have h1 := hz s hZ
  have hL : 0 < Real.log (|s.im| + 3) :=
    Real.log_pos (by linarith [abs_nonneg s.im])
  have : c / 2 / Real.log (|s.im| + 3) < c / Real.log (|s.im| + 3) := by
    rw [div_lt_div_iff_of_pos_right hL]; linarith
  linarith
end
end
section
lemma Zq257 (c₁ c₃ C : ℝ) (h1 : 0 < c₁) (h3 : 0 < c₃) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 ≤ x ∧ c₁ * Real.log x / x < 1 ∧
      c₁ * Real.log x / x ≤ c₃ / Real.log (x ^ C + 3) := by
  set C' : ℝ := max C 1 with hC'
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hK : 0 < Real.log 4 + C' := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound
    (show 0 < c₃ / (c₁ * (Real.log 4 + C')) by positivity)
  have hlo1 := (Real.isLittleO_pow_log_id_atTop (n := 1)).bound (show 0 < 1 / (c₁ + 1) by positivity)
  filter_upwards [hlo, hlo1, Filter.eventually_ge_atTop (Real.exp 1)] with x hx hx1 hxe
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hx1' : 1 ≤ x := by
    have := Real.add_one_le_exp (1:ℝ); linarith
  have hlog1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hxe
  have hlog0 : 0 < Real.log x := by linarith
  refine ⟨hxe, ?_, ?_⟩
  · simp only [pow_one, Real.norm_eq_abs, id] at hx1
    rw [abs_of_pos hlog0, abs_of_pos hx0] at hx1
    rw [div_lt_one hx0]
    have : (c₁ + 1) * Real.log x ≤ x := by
      have := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ c₁ + 1 by linarith)
      have e : (c₁ + 1) * (1 / (c₁ + 1) * x) = x := by field_simp
      linarith
    nlinarith
  · simp only [Real.norm_eq_abs, id] at hx
    rw [abs_of_nonneg (by positivity), abs_of_pos hx0] at hx
    have hpos : 1 ≤ x ^ C' := Real.one_le_rpow hx1' (by linarith)
    have hle : x ^ C ≤ x ^ C' := Real.rpow_le_rpow_of_exponent_le hx1' (le_max_left _ _)
    have hxC : 0 < x ^ C := Real.rpow_pos_of_pos hx0 _
    have hlogpos : 0 < Real.log (x ^ C + 3) := Real.log_pos (by linarith)
    have hub : Real.log (x ^ C + 3) ≤ (Real.log 4 + C') * Real.log x := by
      have h1 : x ^ C + 3 ≤ 4 * x ^ C' := by linarith
      calc Real.log (x ^ C + 3) ≤ Real.log (4 * x ^ C') :=
            Real.log_le_log (by linarith) h1
        _ = Real.log 4 + C' * Real.log x := by
            rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hx0]
        _ ≤ (Real.log 4 + C') * Real.log x := by
            have : 0 < Real.log 4 := Real.log_pos (by norm_num)
            nlinarith
    rw [div_le_div_iff₀ hx0 hlogpos]
    have h2 : c₁ * Real.log x * Real.log (x ^ C + 3) ≤
        c₁ * (Real.log 4 + C') * Real.log x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hub (show 0 ≤ c₁ * Real.log x by positivity)
      nlinarith
    have h3' : c₁ * (Real.log 4 + C') * Real.log x ^ 2 ≤ c₃ * x := by
      have := mul_le_mul_of_nonneg_left hx (show 0 ≤ c₁ * (Real.log 4 + C') by positivity)
      have e : c₁ * (Real.log 4 + C') * (c₃ / (c₁ * (Real.log 4 + C')) * x) = c₃ * x := by
        field_simp
      linarith
    linarith

theorem Zq331
    (hW2 : ∀ B : ℝ, 1 ≤ B → ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ B) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ M N : ℕ, N ≤ q →
        Real.exp (20 * Real.log q / Real.log (Real.log q)) ≤ N →
        ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
          (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(Real.log q / Real.log N)) / 200))
    (h3a : ∀ B : ℝ, 1 ≤ B →
      (∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → Squarefree q →
      (∀ p : ℕ, p.Prime → p ∣ q → (p : ℝ) ≤ Real.log q ^ (B + 1)) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ M N : ℕ, N ≤ q →
        Real.exp (20 * Real.log q / Real.log (Real.log q)) ≤ N →
        ‖∑ n ∈ Finset.Ioc M (M + N), χ (n : ZMod q)‖ ≤
          (N : ℝ) ^ (1 - (4 : ℝ) ^ (-(Real.log q / Real.log N)) / 200)) →
      ∀ᶠ Q : ℕ in Filter.atTop, LStrip Q B)
    (h3b : ∀ B C : ℝ, 1 ≤ B →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, LStrip (Q ^ 2) B →
        ∃ p₀ : ℕ, ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
          (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
          ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 → ∀ s : ℂ,
            1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
            χ.LFunction s ≠ 0)
    (h3c : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, s ≠ 1 →
      1 - c / Real.log (|s.im| + 3) ≤ s.re → riemannZeta s ≠ 0) :
    ∀ B C : ℝ, 1 ≤ B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
      ∀ χ : DirichletCharacter ℂ d, ∀ s : ℂ, s ≠ 1 →
        1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
        χ.LFunction s ≠ 0 := by
  intro B C hB
  obtain ⟨c₁, hc₁, hb⟩ := h3b B C hB
  obtain ⟨c₃, hc₃, hz⟩ := h3c
  refine ⟨c₁, hc₁, ?_⟩
  have hQ1 : ∀ᶠ Q : ℕ in Filter.atTop, LStrip Q B :=
    h3a B hB (hW2 (B + 1) (by linarith))
  have hQ2 : ∀ᶠ Q : ℕ in Filter.atTop, LStrip (Q ^ 2) B :=
    (Filter.tendsto_pow_atTop (n := 2) (by norm_num)).eventually hQ1
  have hx : ∀ᶠ Q : ℕ in Filter.atTop, Real.exp 1 ≤ Real.log Q ∧
      c₁ * Real.log (Real.log Q) / Real.log Q < 1 ∧
      c₁ * Real.log (Real.log Q) / Real.log Q ≤ c₃ / Real.log (Real.log Q ^ C + 3) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (Zq257 c₁ c₃ C hc₁ hc₃)
  filter_upwards [hb, hQ2, hx] with Q hbQ hL hxQ
  obtain ⟨he, hlt, hle⟩ := hxQ
  obtain ⟨p₀, hp⟩ := hbQ hL
  refine ⟨p₀, fun d _ hd hsq hsm hp0 χ s hs1 hre him => ?_⟩
  by_cases hχ : χ = 1
  · subst hχ
    have hre0 : 0 < s.re := by linarith
    have hprod : (∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-s))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun p hpp => ?_
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hpp).two_le
      intro h0
      have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.1 h0).symm
      have hn := congrArg norm h1
      rw [Complex.norm_natCast_cpow_of_pos (by omega)] at hn
      simp only [Complex.neg_re, norm_one] at hn
      have : (p : ℝ) ^ (-s.re) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp2) (by linarith)
      linarith
    have hzeta : riemannZeta s ≠ 0 := by
      refine hz s hs1 ?_
      have hlog3 : 0 < Real.log (|s.im| + 3) :=
        Real.log_pos (by linarith [abs_nonneg s.im])
      have hmono : Real.log (|s.im| + 3) ≤ Real.log (Real.log Q ^ C + 3) :=
        Real.log_le_log (by linarith [abs_nonneg s.im]) (by linarith)
      have h4 : c₃ / Real.log (Real.log Q ^ C + 3) ≤ c₃ / Real.log (|s.im| + 3) :=
        div_le_div_of_nonneg_left hc₃.le hlog3 hmono
      linarith
    intro h
    apply mul_ne_zero hprod hzeta
    rw [← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
    exact h
  · exact hp d hd hsq hsm hp0 χ hχ s hre him
end

theorem P1_solution : ∀ B C : ℝ, 1 ≤ B → ∃ c : ℝ, 0 < c ∧ ∀ᶠ Q : ℕ in Filter.atTop, ∃ p₀ : ℕ,
    ∀ (d : ℕ) [NeZero d], d ≤ Q → Squarefree d →
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) ≤ Real.log Q ^ B) → (p₀.Prime → ¬ p₀ ∣ d) →
      ∀ χ : DirichletCharacter ℂ d, ∀ s : ℂ, s ≠ 1 →
        1 - c * Real.log (Real.log Q) / Real.log Q ≤ s.re → |s.im| ≤ Real.log Q ^ C →
        χ.LFunction s ≠ 0 :=
  Zq331 (W2_of_W1 W1_holds) Zq349 Zq288 W3c_zeta

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R3_H1_R1_H1_R1.H1 := P1_solution
