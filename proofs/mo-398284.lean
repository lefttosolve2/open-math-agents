import OMAStatements.S_mo_398284
import Mathlib

namespace OMA.X_mo_398284
open Polynomial

abbrev QA := QuaternionAlgebra ℚ (-2) 1 (-1)

def tr (x : QA) : ℚ := 2 * x.re + x.imI
def nr (x : QA) : ℚ :=
  x.re ^ 2 + x.re * x.imI + 2 * x.imI ^ 2 + x.imJ ^ 2 + x.imJ * x.imK + 2 * x.imK ^ 2

theorem quad (x : QA) : x * x - tr x • x + algebraMap ℚ QA (nr x) = 0 := by
  ext <;> simp [tr, nr, QuaternionAlgebra.algebraMap_eq] <;> ring

theorem aeval_quad (x : QA) :
    aeval x (X ^ 2 - C (tr x) * X + C (nr x)) = 0 := by
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  rw [← Algebra.smul_def, sq]
  exact quad x

theorem rat_int (r : ℚ) (h : IsIntegral ℤ (algebraMap ℚ QA r)) : ∃ z : ℤ, r = z := by
  have h2 : IsIntegral ℤ r := by
    have hinj : Function.Injective ((Algebra.ofId ℚ QA).restrictScalars ℤ) :=
      (algebraMap ℚ QA).injective
    exact (isIntegral_algHom_iff _ hinj).mp h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  exact ⟨z, by rw [← hz]; simp⟩

theorem int_tr_nr (x : QA) (hx : IsIntegral ℤ x) :
    (∃ z : ℤ, tr x = z) ∧ (∃ z : ℤ, nr x = z) := by
  by_cases hr : x ∈ Set.range (algebraMap ℚ QA)
  · obtain ⟨r, rfl⟩ := hr
    obtain ⟨z, hz⟩ := rat_int r hx
    refine ⟨⟨2 * z, ?_⟩, ⟨z ^ 2, ?_⟩⟩
    · simp [tr, QuaternionAlgebra.algebraMap_eq, hz]
    · simp [nr, QuaternionAlgebra.algebraMap_eq, hz]
  · obtain ⟨f, hfm, hf⟩ := hx
    set q : ℚ[X] := X ^ 2 - C (tr x) * X + C (nr x) with hq
    have hqm : q.Monic := by
      rw [hq]
      have : (X ^ 2 - C (tr x) * X + C (nr x) : ℚ[X]) = X ^ 2 + (C (-tr x) * X + C (nr x)) := by
        rw [C_neg]; ring
      rw [this]
      apply Monic.add_of_left (monic_X_pow 2)
      calc degree (C (-tr x) * X + C (nr x)) ≤ 1 := by
            apply (degree_add_le _ _).trans
            apply max_le
            · exact (degree_C_mul_X_le _)
            · exact (degree_C_le).trans (by norm_num)
        _ < degree (X ^ 2 : ℚ[X]) := by rw [degree_X_pow]; norm_num
    have hqdeg : q.natDegree = 2 := by
      rw [hq]; compute_degree!
    set fQ : ℚ[X] := f.map (algebraMap ℤ ℚ) with hfQ
    have hfx : aeval x fQ = 0 := by
      rw [hfQ, aeval_map_algebraMap]
      exact hf
    have hdvd : q ∣ fQ := by
      set r := fQ %ₘ q with hrdef
      have hrdeg : r.degree < 2 := by
        have := degree_modByMonic_lt fQ hqm
        rwa [degree_eq_natDegree hqm.ne_zero, hqdeg] at this
      have hrx : aeval x r = 0 := by
        have h1 := modByMonic_add_div fQ q
        have h2 : aeval x fQ = aeval x r + aeval x q * aeval x (fQ /ₘ q) := by
          conv_lhs => rw [← h1]
          rw [map_add, map_mul]
        rw [hfx, aeval_quad, zero_mul, add_zero] at h2
        exact h2.symm
      have hr1 : r.natDegree ≤ 1 := by
        rcases eq_or_ne r 0 with h | h
        · rw [h]; simp
        · rw [degree_eq_natDegree h] at hrdeg
          have : (r.natDegree : WithBot ℕ) < 2 := hrdeg
          have : r.natDegree < 2 := by exact_mod_cast this
          omega
      have hform := eq_X_add_C_of_natDegree_le_one hr1
      rw [hform] at hrx
      simp only [map_add, map_mul, aeval_C, aeval_X] at hrx
      have hc1 : r.coeff 1 = 0 := by
        by_contra hne
        apply hr
        refine ⟨-(r.coeff 0) / r.coeff 1, ?_⟩
        have e : algebraMap ℚ QA (r.coeff 1) * x = -algebraMap ℚ QA (r.coeff 0) :=
          eq_neg_of_add_eq_zero_left hrx
        have e2 : x = algebraMap ℚ QA (r.coeff 1)⁻¹ * (-algebraMap ℚ QA (r.coeff 0)) := by
          rw [← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
        rw [e2, ← map_neg, ← map_mul]
        congr 1; field_simp
      rw [hc1, map_zero, zero_mul, zero_add] at hrx
      have hc0 : r.coeff 0 = 0 := (algebraMap ℚ QA).injective (by rw [hrx, map_zero])
      have : r = 0 := by rw [hform, hc1, hc0]; simp
      exact (modByMonic_eq_zero_iff_dvd hqm).mp this
    obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (K := ℚ) hfm hdvd
    rw [hqm.leadingCoeff, C_1, mul_one] at hg
    have c1 := congrArg (fun p => Polynomial.coeff p 1) hg
    have c0 := congrArg (fun p => Polynomial.coeff p 0) hg
    simp only [coeff_map, hq] at c1 c0
    refine ⟨⟨-(g.coeff 1), ?_⟩, ⟨g.coeff 0, ?_⟩⟩
    · have : (X ^ 2 - C (tr x) * X + C (nr x) : ℚ[X]).coeff 1 = -tr x := by
        simp [coeff_X, coeff_C]
      rw [this] at c1
      have c1' : ((g.coeff 1 : ℤ) : ℚ) = -tr x := c1
      push_cast; linarith
    · have : (X ^ 2 - C (tr x) * X + C (nr x) : ℚ[X]).coeff 0 = nr x := by
        simp [coeff_X, coeff_C]
      rw [this] at c0
      have c0' : ((g.coeff 0 : ℤ) : ℚ) = nr x := c0
      exact c0'.symm


abbrev QZ := QuaternionAlgebra ℤ (-2) 1 (-1)

def ι (y : QZ) : QA := ⟨y.re, y.imI, y.imJ, y.imK⟩

theorem ι_inj : Function.Injective ι := by
  intro y z h
  have h1 := congrArg QuaternionAlgebra.re h
  have h2 := congrArg QuaternionAlgebra.imI h
  have h3 := congrArg QuaternionAlgebra.imJ h
  have h4 := congrArg QuaternionAlgebra.imK h
  simp only [ι, Int.cast_inj] at h1 h2 h3 h4
  ext <;> assumption

theorem ι_mul (y z : QZ) : ι (y * z) = ι y * ι z := by
  ext <;> simp [ι] <;> push_cast <;> ring

theorem ι_add (y z : QZ) : ι (y + z) = ι y + ι z := by
  ext <;> simp [ι]

theorem ι_one : ι 1 = 1 := by ext <;> simp [ι]
theorem ι_zero : ι 0 = 0 := by ext <;> simp [ι]

theorem ι_intCast (r : ℤ) : ι (r : QZ) = (r : QA) := by
  ext <;> simp [ι]

def O : Subalgebra ℤ QA where
  carrier := Set.range ι
  mul_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y * z, ι_mul y z⟩
  one_mem' := ⟨1, ι_one⟩
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
    exact ⟨y + z, ι_add y z⟩
  zero_mem' := ⟨0, ι_zero⟩
  algebraMap_mem' r := ⟨(r : QZ), by rw [ι_intCast]; simp⟩

theorem mem_O (x : QA) : x ∈ O ↔ ∃ y, ι y = x := Iff.rfl

noncomputable def κf (x : O) : QZ := Classical.choose x.2

theorem κ_spec (x : O) : ι (κf x) = x := Classical.choose_spec x.2

noncomputable def κ : O →+* QZ where
  toFun := κf
  map_one' := ι_inj (by rw [κ_spec, ι_one]; rfl)
  map_mul' x y := ι_inj (by rw [κ_spec, ι_mul, κ_spec, κ_spec]; rfl)
  map_zero' := ι_inj (by rw [κ_spec, ι_zero]; rfl)
  map_add' x y := ι_inj (by rw [κ_spec, ι_add, κ_spec, κ_spec]; rfl)

theorem κ_ι (y : QZ) (h : ι y ∈ O) : κ ⟨ι y, h⟩ = y := ι_inj (κ_spec _)

def nrZ (y : QZ) : ℤ :=
  y.re ^ 2 + y.re * y.imI + 2 * y.imI ^ 2 + y.imJ ^ 2 + y.imJ * y.imK + 2 * y.imK ^ 2

theorem nrZ_mul (y z : QZ) : nrZ (y * z) = nrZ y * nrZ z := by
  simp [nrZ]; ring

theorem nrZ_nonneg (y : QZ) : 0 ≤ nrZ y := by
  simp only [nrZ]; nlinarith [sq_nonneg (2 * y.re + y.imI), sq_nonneg (2 * y.imJ + y.imK),
    sq_nonneg y.imI, sq_nonneg y.imK]

theorem unit_shape (y z : QZ) (h : y * z = 1) : y.imI = 0 ∧ y.imK = 0 := by
  have h1 : nrZ y * nrZ z = 1 := by rw [← nrZ_mul, h]; simp [nrZ]
  have hy := nrZ_nonneg y
  have hz := nrZ_nonneg z
  have hn : nrZ y = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h
    · exact h
    · omega
  simp only [nrZ] at hn
  constructor
  · nlinarith [sq_nonneg (2 * y.re + y.imI), sq_nonneg (2 * y.imJ + y.imK),
      sq_nonneg y.imI, sq_nonneg y.imK]
  · nlinarith [sq_nonneg (2 * y.re + y.imI), sq_nonneg (2 * y.imJ + y.imK),
      sq_nonneg y.imI, sq_nonneg y.imK]


section Split
variable (p : ℕ) [hp : Fact p.Prime] (s : ZMod p)

abbrev Mt := Matrix (Fin 2) (Fin 2) (ZMod p)

def Em : Mt p := !![1 / 2, 1 / 2; -7 / 2, 1 / 2]
def Jm : Mt p := !![s, 0; 0, -s]

theorem two_ne (h7 : 7 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  omega

theorem seven_ne (h7 : 7 < p) : (7 : ZMod p) ≠ 0 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff 7 p).mp (by exact_mod_cast h)
  have := Nat.le_of_dvd (by norm_num) this
  omega

noncomputable def MB (h7 : 7 < p) (hs : s * s = -1) :
    QuaternionAlgebra.Basis (Mt p) (-2 : ℤ) 1 (-1) where
  i := Em p
  i_mul_i := by
    have h2 := two_ne p h7
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;>
      simp [Em, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  j := Jm p s
  j_mul_j := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;>
      simp [Jm, Matrix.mul_apply, Fin.sum_univ_two, hs]
  k := Em p * Jm p s
  i_mul_j := rfl
  j_mul_i := by
    have h2 := two_ne p h7
    ext a b
    simp only [Matrix.sub_apply, Matrix.smul_apply]
    fin_cases a <;> fin_cases b <;>
      simp [Em, Jm, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

theorem lift_apply (h7 : 7 < p) (hs : s * s = -1) (y : QZ) :
    (MB p s h7 hs).liftHom y = !![(y.re : ZMod p) + y.imI / 2 + y.imJ * s + y.imK * s / 2,
        y.imI / 2 - y.imK * s / 2;
        -(7 * y.imI / 2) - 7 * y.imK * s / 2,
        (y.re : ZMod p) + y.imI / 2 - y.imJ * s - y.imK * s / 2] := by
  have h2 := two_ne p h7
  ext a b
  simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
    Matrix.add_apply, Matrix.smul_apply, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;>
    simp [MB, Em, Jm, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

end Split


theorem z7 : ∀ u w : ZMod 7, u ^ 2 + w ^ 2 = 0 → u = 0 ∧ w = 0 := by decide

theorem coords (x : QA) (t1 t2 t3 t4 n : ℤ)
    (e1 : tr x = t1) (e2 : tr (x * ⟨0, 1, 0, 0⟩) = t2) (e3 : tr (x * ⟨0, 0, 1, 0⟩) = t3)
    (e4 : tr (x * ⟨0, 0, 0, 1⟩) = t4) (en : nr x = n) : ∃ y : QZ, ι y = x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [tr, nr, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul] at e1 e2 e3 e4 en
  set u : ℤ := 3 * t1 + t2
  set w : ℤ := -4 * t3 + t4
  have hu : (u : ℚ) = 7 * a := by simp only [u]; push_cast; linarith
  have hw : (w : ℚ) = 7 * c := by simp only [w]; push_cast; linarith
  have hb : b = t1 - 2 * a := by linarith
  have hd : d = -t3 - 2 * c := by linarith
  have key : (7 * n : ℚ) = (u : ℚ) ^ 2 + (w : ℚ) ^ 2 +
      7 * (- t1 * u + 2 * t1 ^ 2 + t3 * w + 2 * t3 ^ 2) := by
    rw [hu, hw, ← en, hb, hd]; ring
  have keyZ : 7 * n = u ^ 2 + w ^ 2 + 7 * (- t1 * u + 2 * t1 ^ 2 + t3 * w + 2 * t3 ^ 2) := by
    exact_mod_cast key
  have hmod : ((u : ZMod 7)) ^ 2 + ((w : ZMod 7)) ^ 2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod 7)) keyZ
    push_cast at this
    have h7 : (7 : ZMod 7) = 0 := rfl
    rw [h7, zero_mul, zero_mul, add_zero] at this
    exact this.symm
  obtain ⟨hu0, hw0⟩ := z7 _ _ hmod
  obtain ⟨u', hu'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd u 7).mp hu0
  obtain ⟨w', hw'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w 7).mp hw0
  have ha : a = u' := by
    have : (u : ℚ) = 7 * u' := by rw [hu']; push_cast; ring
    linarith
  have hc : c = w' := by
    have : (w : ℚ) = 7 * w' := by rw [hw']; push_cast; ring
    linarith
  refine ⟨⟨u', t1 - 2 * u', w', -t3 - 2 * w'⟩, ?_⟩
  ext <;> simp [ι]
  · exact ha.symm
  · rw [hb, ha]
  · exact hc.symm
  · rw [hd, hc]

theorem nr_pos (x : QA) (hx : x ≠ 0) : 0 < nr x := by
  simp only [nr]
  by_contra hle
  push Not at hle
  have hq : 0 ≤ (2 * x.re + x.imI) ^ 2 := sq_nonneg _
  have hq2 : 0 ≤ (2 * x.imJ + x.imK) ^ 2 := sq_nonneg _
  have hq3 : 0 ≤ x.imI ^ 2 := sq_nonneg _
  have hq4 : 0 ≤ x.imK ^ 2 := sq_nonneg _
  have h1' : x.imI ^ 2 = 0 := by nlinarith
  have h2' : x.imK ^ 2 = 0 := by nlinarith
  have h1 : x.imI = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1'
  have h2 : x.imK = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2'
  rw [h1, h2] at hle
  have h3 : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ]
  have h4 : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imJ]
  exact hx (by ext <;> simp [h1, h2, h3, h4])

theorem isUnit_QA (x : QA) (hx : x ≠ 0) : IsUnit x := by
  have hn := (nr_pos x hx).ne'
  refine ⟨⟨x, (nr x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm]
    have : x * star x = algebraMap ℚ QA (nr x) := by
      ext <;> simp [nr, QuaternionAlgebra.algebraMap_eq] <;> ring
    rw [this, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]
  · rw [smul_mul_assoc]
    have : star x * x = algebraMap ℚ QA (nr x) := by
      ext <;> simp [nr, QuaternionAlgebra.algebraMap_eq] <;> ring
    rw [this, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hn, map_one]

theorem center_QA (a : QA) (h : ∀ x : QA, Commute a x) : ∃ q : ℚ, a = algebraMap ℚ QA q := by
  have h1 := (h ⟨0, 1, 0, 0⟩).eq
  have h2 := (h ⟨0, 0, 1, 0⟩).eq
  have e1 := congrArg QuaternionAlgebra.imJ h1
  have e2 := congrArg QuaternionAlgebra.imK h1
  have e3 := congrArg QuaternionAlgebra.imI h2
  have e4 := congrArg QuaternionAlgebra.imK h2
  simp at e1 e2 e3 e4
  refine ⟨a.re, ?_⟩
  ext <;> simp [QuaternionAlgebra.algebraMap_eq] <;> linarith


def ιL : QZ →ₗ[ℤ] QA where
  toFun := ι
  map_add' := ι_add
  map_smul' n y := by ext <;> simp [ι]

theorem O_fg : (Subalgebra.toSubmodule O).FG := by
  have : Subalgebra.toSubmodule O = LinearMap.range ιL := by
    ext x; simp only [Subalgebra.mem_toSubmodule, LinearMap.mem_range]; rfl
  rw [this]
  exact Module.Finite.iff_fg.mp inferInstance

theorem basis_mem (y : QZ) : ι y ∈ O := ⟨y, rfl⟩

theorem decomp (x : QA) : x = x.re • ι 1 + x.imI • ι ⟨0, 1, 0, 0⟩ + x.imJ • ι ⟨0, 0, 1, 0⟩ +
    x.imK • ι ⟨0, 0, 0, 1⟩ := by
  ext <;> simp [ι]

theorem O_span : Submodule.span ℚ (O : Set QA) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;>
    exact Submodule.smul_mem _ _ (Submodule.subset_span (basis_mem _))

theorem tr_int (O' : Subalgebra ℤ QA) (hfg : (Subalgebra.toSubmodule O').FG) (x : QA)
    (hx : x ∈ O') : (∃ z : ℤ, tr x = z) ∧ (∃ z : ℤ, nr x = z) :=
  int_tr_nr x (IsIntegral.of_mem_of_fg O' hfg x hx)

theorem O_max (O' : Subalgebra ℤ QA) (hfg : (Subalgebra.toSubmodule O').FG) (hle : O ≤ O') :
    O' ≤ O := by
  intro x hx
  have m1 : x * ι ⟨0, 1, 0, 0⟩ ∈ O' := O'.mul_mem hx (hle (basis_mem _))
  have m2 : x * ι ⟨0, 0, 1, 0⟩ ∈ O' := O'.mul_mem hx (hle (basis_mem _))
  have m3 : x * ι ⟨0, 0, 0, 1⟩ ∈ O' := O'.mul_mem hx (hle (basis_mem _))
  obtain ⟨⟨t1, e1⟩, ⟨n, en⟩⟩ := tr_int O' hfg x hx
  obtain ⟨⟨t2, e2⟩, -⟩ := tr_int O' hfg _ m1
  obtain ⟨⟨t3, e3⟩, -⟩ := tr_int O' hfg _ m2
  obtain ⟨⟨t4, e4⟩, -⟩ := tr_int O' hfg _ m3
  have i1 : ι ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ := by ext <;> simp [ι]
  have i2 : ι ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ := by ext <;> simp [ι]
  have i3 : ι ⟨0, 0, 0, 1⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp [ι]
  rw [i1] at e2; rw [i2] at e3; rw [i3] at e4
  exact coords x t1 t2 t3 t4 n e1 e2 e3 e4 en


section Rho
variable (p : ℕ) [hp : Fact p.Prime] (s : ZMod p) (h7 : 7 < p) (hs : s * s = -1)

noncomputable def ρ : O →+* Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (MB p s h7 hs).liftHom.toRingHom.comp κ

include hs in
theorem s_ne : s ≠ 0 := by
  intro h; rw [h, mul_zero] at hs
  have : (1 : ZMod p) = 0 := by linear_combination hs
  exact one_ne_zero this

theorem ρ_ι (y : QZ) : ρ p s h7 hs ⟨ι y, basis_mem y⟩ = (MB p s h7 hs).liftHom y := by
  simp only [ρ, RingHom.comp_apply, κ_ι]
  rfl

theorem ρ_surj : Function.Surjective (ρ p s h7 hs) := by
  intro M
  have h2 := two_ne p h7
  have h7' := seven_ne p h7
  have hs0 := s_ne p s hs
  set b' : ZMod p := M 0 1 - M 1 0 / 7
  set d' : ZMod p := (-(M 1 0) / 7 - M 0 1) / s
  set a' : ZMod p := (M 0 0 + M 1 1) / 2 - b' / 2
  set c' : ZMod p := (M 0 0 - M 1 1) / (2 * s) - d' / 2
  let y : QZ := ⟨(a'.val : ℤ), (b'.val : ℤ), (c'.val : ℤ), (d'.val : ℤ)⟩
  refine ⟨⟨ι y, basis_mem y⟩, ?_⟩
  rw [ρ_ι, lift_apply]
  have ca : (((a'.val : ℤ)) : ZMod p) = a' := by simp
  have cb : (((b'.val : ℤ)) : ZMod p) = b' := by simp
  have cc : (((c'.val : ℤ)) : ZMod p) = c' := by simp
  have cd : (((d'.val : ℤ)) : ZMod p) = d' := by simp
  simp only [y, ca, cb, cc, cd]
  ext i j; fin_cases i <;> fin_cases j <;> simp [a', b', c', d'] <;> field_simp <;> ring

theorem ρ_ker (x : O) : ρ p s h7 hs x = 0 ↔ ∃ z : O, x = (p : O) * z := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := x.2
    have hxe : x = ⟨ι y, basis_mem y⟩ := Subtype.ext hy.symm
    rw [hxe, ρ_ι, lift_apply] at hx
    have h2 := two_ne p h7
    have h7' := seven_ne p h7
    have hs0 := s_ne p s hs
    have m00 := congrFun (congrFun hx 0) 0
    have m01 := congrFun (congrFun hx 0) 1
    have m10 := congrFun (congrFun hx 1) 0
    have m11 := congrFun (congrFun hx 1) 1
    simp at m00 m01 m10 m11
    set A0 : ZMod p := (y.re : ZMod p)
    set B : ZMod p := (y.imI : ZMod p)
    set C : ZMod p := (y.imJ : ZMod p)
    set D : ZMod p := (y.imK : ZMod p)
    have e1 : B - D * s = 0 := by field_simp at m01; linear_combination m01
    have e2 : 7 * (B + D * s) = 0 := by field_simp at m10; linear_combination -m10
    have e2' : B + D * s = 0 := (mul_eq_zero.mp e2).resolve_left h7'
    have hB2 : 2 * B = 0 := by linear_combination e1 + e2'
    have hB : B = 0 := (mul_eq_zero.mp hB2).resolve_left h2
    have hDs : D * s = 0 := by linear_combination e2' - hB
    have hD : D = 0 := (mul_eq_zero.mp hDs).resolve_right hs0
    have e3 : A0 + C * s = 0 := by
      rw [hB, hD] at m00; simpa using m00
    have e4 : A0 - C * s = 0 := by
      rw [hB, hD] at m11; simpa using m11
    have hA2 : 2 * A0 = 0 := by linear_combination e3 + e4
    have hA : A0 = 0 := (mul_eq_zero.mp hA2).resolve_left h2
    have hCs : C * s = 0 := by linear_combination e3 - hA
    have hC : C = 0 := (mul_eq_zero.mp hCs).resolve_right hs0
    obtain ⟨r1, hr1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.re p).mp hA
    obtain ⟨r2, hr2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.imI p).mp hB
    obtain ⟨r3, hr3⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.imJ p).mp hC
    obtain ⟨r4, hr4⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y.imK p).mp hD
    refine ⟨⟨ι ⟨r1, r2, r3, r4⟩, basis_mem _⟩, ?_⟩
    rw [hxe]
    apply Subtype.ext
    push_cast
    ext <;> simp [ι, hr1, hr2, hr3, hr4]
  · rintro ⟨z, rfl⟩
    rw [map_mul, map_natCast]
    have : ((p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0 := by
      ext i j
      simp [Matrix.natCast_apply]
    rw [this, zero_mul]

theorem ρ_unit (u : Oˣ) : ρ p s h7 hs (u : O) 1 0 = 0 := by
  have hu := κ.map_mul (u : O) (↑u⁻¹ : O)
  rw [Units.mul_inv, κ.map_one] at hu
  obtain ⟨hI, hK⟩ := unit_shape _ _ hu.symm
  simp only [ρ, RingHom.comp_apply]
  change ((MB p s h7 hs).liftHom (κ (u : O))) 1 0 = 0
  rw [lift_apply, hI, hK]
  simp

end Rho

end OMA.X_mo_398284

open OMA.X_mo_398284 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398284.main) := by
  intro h
  letI : DivisionRing QA := DivisionRing.ofIsUnitOrEqZero (fun x => by
    by_cases hx : x = 0
    · exact Or.inr hx
    · exact Or.inl (isUnit_QA x hx))
  haveI : IsSimpleRing QA := inferInstance
  have hmax : OMA.S_mo_398284.IsMaxOrder O := by
    refine ⟨⟨Module.Finite.iff_fg.mpr O_fg, O_span⟩, fun O' hO' hle => ?_⟩
    exact le_antisymm (O_max O' (Module.Finite.iff_fg.mp hO'.1) hle) hle
  obtain ⟨N, hN⟩ := h 2 le_rfl QA center_QA (by rw [QuaternionAlgebra.finrank_eq_four]; norm_num) O hmax
  obtain ⟨p, hp, hNp, hmod⟩ := Nat.exists_prime_gt_modEq_one (max N 7) (by norm_num : (4:ℕ) ≠ 0)
  haveI := Fact.mk hp
  have hN' : N < p := lt_of_le_of_lt (le_max_left _ _) hNp
  have h7 : 7 < p := lt_of_le_of_lt (le_max_right _ _) hNp
  have hp4 : p % 4 ≠ 3 := by
    have := hmod
    unfold Nat.ModEq at this
    rw [this]; norm_num
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr hp4
  have hs' : s * s = -1 := hs.symm
  obtain ⟨u, i, j, hji, hne⟩ := hN p hp hN' (ρ p s h7 hs') ⟨ρ_surj p s h7 hs', ρ_ker p s h7 hs'⟩
  have hi : i = 1 := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h0 | h1
    · exfalso; rw [h0] at hji; exact absurd hji (Fin.not_lt_zero _)
    · exact h1
  have hj : j = 0 := by
    rw [hi] at hji
    omega
  rw [hi, hj] at hne
  exact hne (ρ_unit p s h7 hs' u)
