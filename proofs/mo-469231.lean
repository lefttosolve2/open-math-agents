import OMAStatements.S_mo_469231
import Mathlib

-- Problem: mo-469231
-- Upstream: https://mathoverflow.net/questions/469231
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_469231
open OMA.S_mo_469231
open Polynomial
noncomputable section

theorem frob_of_right {A : Type*} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A]
    (lam : A →ₗ[ℚ] ℚ) (h : ∀ v : A, (∀ u : A, lam (u * v) = 0) → v = 0) :
    IsFrobeniusAlg A := by
  let f : A →ₗ[ℚ] (A →ₗ[ℚ] ℚ) := (LinearMap.mul ℚ A).compr₂ lam
  have hf (u v : A) : f u v = lam (u * v) := rfl
  have hi : Function.Injective f.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply h v
    intro u
    have hc := LinearMap.congr_fun hv u
    exact hc
  have hs : Function.Surjective f.flip :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℚ) (V := A)).symm).1 hi
  have hi' : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ hne
    obtain ⟨v, hv⟩ := hs g
    have hh := LinearMap.congr_fun hv u
    change f u v = g u at hh
    rw [hu, LinearMap.zero_apply, hg] at hh
    norm_num at hh
  have hs' : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℚ) (V := A)).symm).1 hi'
  exact ⟨lam, LinearEquiv.ofBijective f ⟨hi', hs'⟩, hf⟩

abbrev Trunc (m : ℕ) := AdjoinRoot ((X : ℚ[X]) ^ m)
def t (m : ℕ) : Trunc m := AdjoinRoot.root _
theorem t_pow (m : ℕ) : t m ^ m = 0 := by
  simpa [t] using (AdjoinRoot.eval₂_root ((X : ℚ[X]) ^ m))

def tb (m : ℕ) : Module.Basis (Fin m) ℚ (Trunc m) :=
  (AdjoinRoot.powerBasis' (monic_X.pow m : ((X : ℚ[X]) ^ m).Monic)).basis.reindex
    (finCongr (by simp))
theorem tb_apply (m : ℕ) (i : Fin m) : tb m i = t m ^ (i : ℕ) := by
  rw [tb, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

def xx (m : ℕ) : Module.End (Trunc m) (Trunc m × Trunc m) where
  toFun p := (0, p.1)
  map_add' := by intros; simp
  map_smul' := by intros; simp

def zz (m : ℕ) : Module.End (Trunc m) (Trunc m × Trunc m) where
  toFun p := (p.1 + t m * p.2, -p.2)
  map_add' := by
    intros
    apply Prod.ext <;> simp
    all_goals ring
  map_smul' := by
    intros
    apply Prod.ext <;> simp
    all_goals ring

def Z (m : ℕ) : Module.End (Trunc m) (Trunc m × Trunc m) := t m • zz m
def Y (m : ℕ) := Z m - xx m
theorem xx_sq (m : ℕ) : xx m ^ 2 = 0 := by
  apply LinearMap.ext
  intro p
  apply Prod.ext <;> simp [pow_two, xx, Module.End.mul_apply]
theorem Y_sq (m : ℕ) : Y m ^ 2 = 0 := by
  apply LinearMap.ext
  intro p
  apply Prod.ext <;> simp [pow_two, Y, Z, zz, xx, Module.End.mul_apply]
  all_goals ring
theorem Z_pow (m : ℕ) : Z m ^ m = 0 := by
  rw [Z, _root_.smul_pow, t_pow, zero_smul]

def rep (m : ℕ) : DihedralAlg m →ₐ[ℚ] Module.End (Trunc m) (Trunc m × Trunc m) :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fun i : Fin 2 => if i = 0 then xx m else Y m), by
    intro a b h
    cases h with
    | x_sq => simp [xx_sq]
    | y_sq => simp [Y_sq]
    | sum_pow => simp [Y, Z_pow]⟩

def ev (m : ℕ) : DihedralAlg m →ₗ[ℚ] Trunc m × Trunc m :=
  (LinearMap.applyₗ' (R := Trunc m) ℚ (1, 0)).comp (rep m).toLinearMap

def dx (m : ℕ) : DihedralAlg m := RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ 0)
def dy (m : ℕ) : DihedralAlg m := RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ 1)
def dz (m : ℕ) : DihedralAlg m := dx m + dy m

theorem dx_sq (m : ℕ) : dx m * dx m = 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (DihedralRel.x_sq (m := m))
  simpa [dx, pow_two] using h
theorem dy_sq (m : ℕ) : dy m * dy m = 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (DihedralRel.y_sq (m := m))
  simpa [dy, pow_two] using h
theorem dz_pow (m : ℕ) : dz m ^ m = 0 := by
  have h := RingQuot.mkAlgHom_rel ℚ (DihedralRel.sum_pow (m := m))
  simpa [dz, dx, dy] using h
theorem dz_dx (m : ℕ) : dz m * dx m = dz m ^ 2 - dx m * dz m := by
  simp only [dz, pow_two, add_mul, mul_add, dx_sq, dy_sq]
  abel

theorem rep_dx (m : ℕ) : rep m (dx m) = xx m := by simp [rep, dx]
theorem rep_dz (m : ℕ) : rep m (dz m) = Z m := by simp [rep, dz, dx, dy, Y]
theorem ev_mul (m : ℕ) (a b : DihedralAlg m) :
    ev m (a * b) = rep m a (ev m b) := by
  change rep m (a * b) (1, 0) = _
  rw [map_mul]
  rfl


theorem span_of_gen {r : FreeAlgebra ℚ (Fin 2) → FreeAlgebra ℚ (Fin 2) → Prop}
    (S : Submodule ℚ (RingQuot r)) (h1 : (1 : RingQuot r) ∈ S)
    (hgen : ∀ i : Fin 2, ∀ b ∈ S, RingQuot.mkAlgHom ℚ r (FreeAlgebra.ι ℚ i) * b ∈ S) :
    S = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ r a
  suffices hh : ∀ b ∈ S, RingQuot.mkAlgHom ℚ r a * b ∈ S by
    simpa using hh 1 h1
  induction a using FreeAlgebra.induction with
  | grade0 c =>
    intro b hb
    simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using S.smul_mem c hb
  | grade1 i => exact hgen i
  | mul a b ha hb =>
    intro c hc
    rw [map_mul, mul_assoc]
    exact ha _ (hb _ hc)
  | add a b ha hb =>
    intro c hc
    rw [map_add, add_mul]
    exact S.add_mem (ha _ hc) (hb _ hc)

def db (m : ℕ) : Fin m ⊕ Fin m → DihedralAlg m
  | .inl i => dz m ^ (i : ℕ)
  | .inr i => dx m * dz m ^ (i : ℕ)

theorem db_span (m : ℕ) (_hm : 1 ≤ m) :
    Submodule.span ℚ (Set.range (db m)) = ⊤ := by
  let S := Submodule.span ℚ (Set.range (db m))
  have hz (j : ℕ) : dz m ^ j ∈ S := by
    by_cases hj : j < m
    · exact Submodule.subset_span ⟨Sum.inl ⟨j, hj⟩, rfl⟩
    · have hzero : dz m ^ j = 0 := pow_eq_zero_of_le (by omega) (dz_pow m)
      rw [hzero]
      exact S.zero_mem
  have hxz (j : ℕ) : dx m * dz m ^ j ∈ S := by
    by_cases hj : j < m
    · exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
    · have hzero : dz m ^ j = 0 := pow_eq_zero_of_le (by omega) (dz_pow m)
      rw [hzero, mul_zero]
      exact S.zero_mem
  have hx (a : DihedralAlg m) (ha : a ∈ S) : dx m * a ∈ S := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      cases i with
      | inl i => exact hxz i
      | inr i =>
        change dx m * (dx m * dz m ^ (i : ℕ)) ∈ S
        rw [← mul_assoc, dx_sq, zero_mul]
        exact S.zero_mem
    | zero => simp
    | add a b ha hb h₁ h₂ => simpa [mul_add] using S.add_mem h₁ h₂
    | smul c a ha h => simpa [mul_smul_comm] using S.smul_mem c h
  have hzl (a : DihedralAlg m) (ha : a ∈ S) : dz m * a ∈ S := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      cases i with
      | inl i =>
        change dz m * dz m ^ (i : ℕ) ∈ S
        rw [← pow_succ']
        exact hz _
      | inr i =>
        change dz m * (dx m * dz m ^ (i : ℕ)) ∈ S
        rw [← mul_assoc, dz_dx, sub_mul, ← pow_add, mul_assoc, ← pow_succ']
        exact S.sub_mem (hz _) (hxz _)
    | zero => simp
    | add a b ha hb h₁ h₂ => simpa [mul_add] using S.add_mem h₁ h₂
    | smul c a ha h => simpa [mul_smul_comm] using S.smul_mem c h
  apply span_of_gen S (by simpa using hz 0)
  intro i b hb
  fin_cases i
  · exact hx b hb
  · change dy m * b ∈ S
    have hh : dy m = dz m - dx m := by simp [dz]
    rw [hh, sub_mul]
    exact S.sub_mem (hzl b hb) (hx b hb)

theorem ev_dz_pow (m j : ℕ) : ev m (dz m ^ j) = (t m ^ j, 0) := by
  induction j with
  | zero => simp [ev]
  | succ j ih =>
    rw [pow_succ', ev_mul, rep_dz, ih, pow_succ']
    simp [Z, zz]

theorem ev_db (m : ℕ) : ev m ∘ db m = (tb m).prod (tb m) := by
  funext i
  cases i with
  | inl i =>
    apply Prod.ext
    · simp [db, ev_dz_pow, tb_apply]
    · simp [db, ev_dz_pow]
  | inr i =>
    apply Prod.ext
    · simp [db, ev_mul, rep_dx, xx, ev_dz_pow]
    · simp [db, ev_mul, rep_dx, xx, ev_dz_pow, tb_apply]

def dBasis (m : ℕ) (hm : 1 ≤ m) : Module.Basis (Fin m ⊕ Fin m) ℚ (DihedralAlg m) :=
  Module.Basis.mk (LinearIndependent.of_comp (ev m) (by rw [ev_db]; exact ((tb m).prod (tb m)).linearIndependent))
    (db_span m hm).ge

theorem dBasis_apply (m : ℕ) (hm : 1 ≤ m) : ⇑(dBasis m hm) = db m := by
  simp [dBasis]

theorem ev_inj (m : ℕ) (hm : 1 ≤ m) : Function.Injective (ev m) := by
  let e := (dBasis m hm).repr.trans ((tb m).prod (tb m)).repr.symm
  have he : (e : DihedralAlg m →ₗ[ℚ] Trunc m × Trunc m) = ev m := by
    apply (dBasis m hm).ext
    intro i
    have hh := congrFun (ev_db m) i
    change ((tb m).prod (tb m)).repr.symm ((dBasis m hm).repr ((dBasis m hm) i)) = _
    rw [Module.Basis.repr_self, Module.Basis.repr_symm_single]
    simpa [dBasis_apply] using hh.symm
  rw [← he]
  exact e.injective


def lastIdx (m : ℕ) (hm : 1 ≤ m) : Fin m := ⟨m - 1, by omega⟩

theorem t_shift (m : ℕ) (hm : 1 ≤ m) (i : Fin m) (p : Trunc m) :
    (tb m).coord (lastIdx m hm) (t m ^ (m - 1 - (i : ℕ)) * p) = (tb m).coord i p := by
  let f : Trunc m →ₗ[ℚ] ℚ := ((tb m).coord (lastIdx m hm)).comp
    (LinearMap.mul ℚ (Trunc m) (t m ^ (m - 1 - (i : ℕ))))
  have hf : f = (tb m).coord i := by
    apply (tb m).ext
    intro j
    change (tb m).coord (lastIdx m hm) (t m ^ (m - 1 - (i : ℕ)) * tb m j) =
      (tb m).coord i (tb m j)
    rw [tb_apply m j, ← pow_add]
    by_cases hj : m - 1 - (i : ℕ) + (j : ℕ) < m
    · let l : Fin m := ⟨m - 1 - (i : ℕ) + (j : ℕ), hj⟩
      change (tb m).coord (lastIdx m hm) (t m ^ (l : ℕ)) =
        (tb m).coord i (t m ^ (j : ℕ))
      rw [← tb_apply m l, ← tb_apply m j]
      have hh : l = lastIdx m hm ↔ j = i := by
        simp only [Fin.ext_iff, l, lastIdx]
        omega
      simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, hh]
    · rw [pow_eq_zero_of_le (by omega) (t_pow m), map_zero, ← tb_apply m j]
      have hji : j ≠ i := by
        intro he
        subst j
        omega
      simp [Module.Basis.coord_apply, hji]
  exact LinearMap.congr_fun hf p

theorem ev_dz_mul_snd (m j : ℕ) (v : DihedralAlg m) :
    (ev m (dz m ^ j * v)).2 = (-t m) ^ j * (ev m v).2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, ev_mul, rep_dz, pow_succ', mul_assoc, ← ih]
    simp [Z, zz]

theorem ev_dz_mul_of_snd_zero (m j : ℕ) (v : DihedralAlg m)
    (hv : (ev m v).2 = 0) :
    ev m (dz m ^ j * v) = (t m ^ j * (ev m v).1, 0) := by
  induction j with
  | zero =>
    apply Prod.ext <;> simp [hv]
  | succ j ih =>
    rw [pow_succ', mul_assoc, ev_mul, rep_dz, ih, pow_succ', mul_assoc]
    simp [Z, zz]

def dlam (m : ℕ) (hm : 1 ≤ m) : DihedralAlg m →ₗ[ℚ] ℚ :=
  ((tb m).coord (lastIdx m hm)).comp ((LinearMap.snd ℚ (Trunc m) (Trunc m)).comp (ev m))

theorem dihedral (m : ℕ) (hm : 1 ≤ m) :
    Nonempty (Module.Basis (Fin (2 * m)) ℚ (DihedralAlg m)) ∧ IsFrobeniusAlg (DihedralAlg m) := by
  classical
  have : FiniteDimensional ℚ (DihedralAlg m) := Module.Finite.of_basis (dBasis m hm)
  constructor
  · exact ⟨(dBasis m hm).reindex (finSumFinEquiv.trans (finCongr (by omega)))⟩
  · apply frob_of_right (dlam m hm)
    intro v hv
    have hq : (ev m v).2 = 0 := by
      apply (tb m).repr.injective
      ext i
      let j := m - 1 - (i : ℕ)
      have h := hv (dz m ^ j)
      change (tb m).coord (lastIdx m hm) (ev m (dz m ^ j * v)).2 = 0 at h
      rw [ev_dz_mul_snd, neg_pow, mul_assoc] at h
      by_cases hj : Even j
      · rw [hj.neg_one_pow, one_mul, t_shift] at h
        simpa [Module.Basis.coord_apply] using h
      · have hj' : Odd j := Nat.not_even_iff_odd.mp hj
        rw [hj'.neg_one_pow, neg_one_mul, map_neg, neg_eq_zero, t_shift] at h
        simpa [Module.Basis.coord_apply] using h
    have hp : (ev m v).1 = 0 := by
      apply (tb m).repr.injective
      ext i
      have h := hv (dx m * dz m ^ (m - 1 - (i : ℕ)))
      change (tb m).coord (lastIdx m hm) (ev m ((dx m * dz m ^ (m - 1 - (i : ℕ))) * v)).2 = 0 at h
      rw [mul_assoc, ev_mul, rep_dx, ev_dz_mul_of_snd_zero m _ v hq] at h
      change (tb m).coord (lastIdx m hm) (t m ^ (m - 1 - (i : ℕ)) * (ev m v).1) = 0 at h
      rw [t_shift] at h
      simpa [Module.Basis.coord_apply] using h
    apply ev_inj m hm
    rw [map_zero]
    exact Prod.ext hp hq


open MvPolynomial

abbrev AI {k : ℕ} (n : Fin k → ℕ) : Ideal (MvPolynomial (Fin k) ℚ) :=
  Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ n i)
abbrev AT {k : ℕ} (n : Fin k → ℕ) := ∀ i : Fin k, Fin (n i)
def ae {k : ℕ} {n : Fin k → ℕ} (a : AT n) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i : ℕ))

theorem ae_apply {k : ℕ} {n : Fin k → ℕ} (a : AT n) (i : Fin k) :
    ae a i = (a i : ℕ) := by
  simp [ae]

theorem ae_inj {k : ℕ} {n : Fin k → ℕ} : Function.Injective (ae (n := n)) := by
  intro a b h
  funext i
  apply Fin.ext
  simpa [ae_apply] using congrArg (fun f : Fin k →₀ ℕ => f i) h

theorem ae_range {k : ℕ} {n : Fin k → ℕ} (e : Fin k →₀ ℕ)
    (h : ∀ i, e i < n i) : ∃ a : AT n, ae a = e := by
  refine ⟨fun i => ⟨e i, h i⟩, ?_⟩
  ext i
  simp [ae_apply]

theorem ai_mem {k : ℕ} (n : Fin k → ℕ) (p : MvPolynomial (Fin k) ℚ) :
    p ∈ AI n ↔ ∀ e ∈ p.support, ∃ i, n i ≤ e i := by
  have hs : (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin k) ℚ) ^ n i) =
      (fun s => MvPolynomial.monomial s (1 : ℚ)) '' (Set.range fun i => Finsupp.single i (n i)) := by
    simp only [MvPolynomial.X_pow_eq_monomial]
    exact Set.range_comp' (fun s : Fin k →₀ ℕ => MvPolynomial.monomial s (1 : ℚ)) (fun i => Finsupp.single i (n i))
  rw [AI, hs, MvPolynomial.mem_ideal_span_monomial_image]
  simp [Finsupp.single_le_iff]

def aCoord {k : ℕ} {n : Fin k → ℕ} (a : AT n) : AbelianAlg n →ₗ[ℚ] ℚ :=
  ((AI n).restrictScalars ℚ).liftQ (MvPolynomial.lcoeff ℚ (ae a)) (by
    intro p hp
    change p ∈ AI n at hp
    change MvPolynomial.coeff (ae a) p = 0
    by_contra h
    obtain ⟨i, hi⟩ := (ai_mem n p).1 hp (ae a) (MvPolynomial.mem_support_iff.2 h)
    rw [ae_apply] at hi
    exact (Nat.not_le_of_lt (a i).isLt) hi)

theorem aCoord_mk {k : ℕ} {n : Fin k → ℕ} (a : AT n) (p : MvPolynomial (Fin k) ℚ) :
    aCoord a (Ideal.Quotient.mk (AI n) p) = MvPolynomial.coeff (ae a) p := rfl

def aMap {k : ℕ} (n : Fin k → ℕ) : AbelianAlg n →ₗ[ℚ] (AT n → ℚ) :=
  LinearMap.pi (fun a => aCoord a)

theorem aMap_inj {k : ℕ} (n : Fin k → ℕ) : Function.Injective (aMap n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  apply Ideal.Quotient.eq_zero_iff_mem.2
  rw [ai_mem]
  intro e he
  by_contra h
  push Not at h
  obtain ⟨a, ha⟩ := ae_range e h
  have hc := congrFun hv a
  change aCoord a (Ideal.Quotient.mk (AI n) p) = 0 at hc
  rw [aCoord_mk, ha] at hc
  exact (MvPolynomial.mem_support_iff.1 he) hc

def aMono {k : ℕ} {n : Fin k → ℕ} (a : AT n) : AbelianAlg n :=
  Ideal.Quotient.mk (AI n) (MvPolynomial.monomial (ae a) 1)

theorem aMap_mono {k : ℕ} {n : Fin k → ℕ} (a b : AT n) :
    aMap n (aMono a) b = if a = b then 1 else 0 := by
  classical
  change aCoord b (Ideal.Quotient.mk (AI n) (MvPolynomial.monomial (ae a) 1)) = _
  rw [aCoord_mk, MvPolynomial.coeff_monomial]
  simp [ae_inj.eq_iff]

theorem aMap_surj {k : ℕ} (n : Fin k → ℕ) : Function.Surjective (aMap n) := by
  classical
  intro f
  refine ⟨∑ a : AT n, f a • aMono a, ?_⟩
  funext b
  simp [map_sum, aMap_mono]

def aBasis {k : ℕ} (n : Fin k → ℕ) : Module.Basis (AT n) ℚ (AbelianAlg n) :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (aMap n) ⟨aMap_inj n, aMap_surj n⟩)

def atop {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) : AT n :=
  fun i => ⟨n i - 1, by have := hn i; omega⟩

def acomp {k : ℕ} {n : Fin k → ℕ} (a : AT n) : AT n :=
  fun i => ⟨n i - 1 - (a i : ℕ), by have := (a i).isLt; omega⟩

theorem ae_comp {k : ℕ} {n : Fin k → ℕ} (hn : ∀ i, 1 ≤ n i) (a : AT n) :
    ae (acomp a) + ae a = ae (atop n hn) := by
  ext i
  simp only [Finsupp.add_apply, ae_apply, acomp, atop]
  have := (a i).isLt
  omega

theorem abelian (k : ℕ) (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) :
    Nonempty (Module.Basis (AT n) ℚ (AbelianAlg n)) ∧ IsFrobeniusAlg (AbelianAlg n) := by
  classical
  have : FiniteDimensional ℚ (AbelianAlg n) := Module.Finite.of_basis (aBasis n)
  refine ⟨⟨aBasis n⟩, frob_of_right (aCoord (atop n hn)) ?_⟩
  intro v hv
  apply aMap_inj n
  rw [map_zero]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  funext a
  change aCoord a (Ideal.Quotient.mk (AI n) p) = 0
  rw [aCoord_mk]
  have h := hv (aMono (acomp a))
  rw [aMono, ← map_mul, aCoord_mk, ← ae_comp hn a, MvPolynomial.coeff_monomial_mul, one_mul] at h
  exact h


abbrev RA := RedundantV4Alg
abbrev RModel := TrivSqZeroExt ℚ (ℚ × ℚ)
def rx : RA := RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ 0)
def ry : RA := RingQuot.mkAlgHom ℚ _ (FreeAlgebra.ι ℚ 1)

theorem rx_sq : rx * rx = 0 := by
  simpa [rx, pow_two] using RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.x_sq
theorem ry_sq : ry * ry = 0 := by
  simpa [ry, pow_two] using RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.y_sq
theorem rcomm : rx * ry = ry * rx := by
  simpa [rx, ry] using RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.comm
theorem rx_ry : rx * ry = 0 := by
  have h : (rx + ry) ^ 2 = 0 := by
    simpa [rx, ry] using RingQuot.mkAlgHom_rel ℚ RedundantV4Rel.sum_sq
  have hh : (2 : ℚ) • (rx * ry) = 0 := by
    simpa [pow_two, add_mul, mul_add, rx_sq, ry_sq, ← rcomm, two_smul] using h
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
theorem ry_rx : ry * rx = 0 := rcomm.symm.trans rx_ry

def rrep : RA →ₐ[ℚ] RModel :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (fun i : Fin 2 =>
    TrivSqZeroExt.inr (if i = 0 then (1, 0) else (0, 1))), by
    intro a b h
    cases h with
    | x_sq => simp [pow_two]
    | y_sq => simp [pow_two]
    | sum_sq => simp [pow_two, add_mul, mul_add]
    | comm => simp⟩

theorem rrep_x : rrep rx = TrivSqZeroExt.inr (1, 0) := by simp [rx, rrep]
theorem rrep_y : rrep ry = TrivSqZeroExt.inr (0, 1) := by simp [ry, rrep]

def rmap : RA →ₗ[ℚ] (Fin 3 → ℚ) :=
  LinearMap.pi ![(TrivSqZeroExt.fstHom ℚ ℚ (ℚ × ℚ)).toLinearMap.comp rrep.toLinearMap,
    (LinearMap.fst ℚ ℚ ℚ).comp ((TrivSqZeroExt.sndHom ℚ (ℚ × ℚ)).comp rrep.toLinearMap),
    (LinearMap.snd ℚ ℚ ℚ).comp ((TrivSqZeroExt.sndHom ℚ (ℚ × ℚ)).comp rrep.toLinearMap)]

def rb : Fin 3 → RA := ![1, rx, ry]

theorem rmap_rb : rmap ∘ rb = Pi.basisFun ℚ (Fin 3) := by
  funext i j
  rw [Pi.basisFun_apply]
  fin_cases i <;> fin_cases j <;> simp [rmap, rb, rrep_x, rrep_y]

theorem rb_span : Submodule.span ℚ (Set.range rb) = ⊤ := by
  let S := Submodule.span ℚ (Set.range rb)
  have h1 : (1 : RA) ∈ S := Submodule.subset_span ⟨0, rfl⟩
  have hx : rx ∈ S := Submodule.subset_span ⟨1, rfl⟩
  have hy : ry ∈ S := Submodule.subset_span ⟨2, rfl⟩
  have hxl (b : RA) (hb : b ∈ S) : rx * b ∈ S := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      fin_cases i <;> simp [rb, rx_sq, rx_ry, hx]
    | zero => simp
    | add a b ha hb h₁ h₂ => simpa [mul_add] using S.add_mem h₁ h₂
    | smul c a ha h => simpa [mul_smul_comm] using S.smul_mem c h
  have hyl (b : RA) (hb : b ∈ S) : ry * b ∈ S := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i, rfl⟩ := hb
      fin_cases i <;> simp [rb, ry_sq, ry_rx, hy]
    | zero => simp
    | add a b ha hb h₁ h₂ => simpa [mul_add] using S.add_mem h₁ h₂
    | smul c a ha h => simpa [mul_smul_comm] using S.smul_mem c h
  apply span_of_gen S h1
  intro i b hb
  fin_cases i
  · exact hxl b hb
  · exact hyl b hb

def rBasis : Module.Basis (Fin 3) ℚ RA :=
  Module.Basis.mk (LinearIndependent.of_comp rmap (by rw [rmap_rb]; exact (Pi.basisFun ℚ _).linearIndependent))
    rb_span.ge

theorem r_degen (lam : RA →ₗ[ℚ] ℚ) :
    ∃ v : RA, v ≠ 0 ∧ ∀ u : RA, lam (u * v) = 0 := by
  have h : ∃ v : RA, v ≠ 0 ∧ lam v = 0 ∧ rx * v = 0 ∧ ry * v = 0 := by
    by_cases hx : lam rx = 0
    · refine ⟨rx, ?_, hx, rx_sq, ry_rx⟩
      intro he
      have hh := congrArg (fun v => rrep v) he
      rw [rrep_x, map_zero] at hh
      have hh' := congrArg (fun v : RModel => v.snd.1) hh
      norm_num at hh'
    · refine ⟨lam ry • rx - lam rx • ry, ?_, ?_, ?_, ?_⟩
      · intro he
        have hh := congrArg (fun v => rrep v) he
        simp only [map_sub, map_smul, rrep_x, rrep_y, map_zero] at hh
        have hh' := congrArg (fun v : RModel => v.snd.2) hh
        simp at hh'
        exact hx hh'
      · simp; ring
      · simp [mul_sub, rx_sq, rx_ry]
      · simp [mul_sub, ry_sq, ry_rx]
  obtain ⟨v, hv, hl, hx, hy⟩ := h
  refine ⟨v, hv, ?_⟩
  intro u
  have hu : u ∈ Submodule.span ℚ (Set.range rb) := by rw [rb_span]; trivial
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    fin_cases i <;> simp [rb, hl, hx, hy]
  | zero => simp
  | add a b ha hb h₁ h₂ => simp [add_mul, h₁, h₂]
  | smul c a ha h => simp [h]

theorem r_not_frob : ¬ IsFrobeniusAlg RA := by
  rintro ⟨lam, Phi, hPhi⟩
  obtain ⟨v, hv, h⟩ := r_degen lam
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  obtain ⟨u, hu⟩ := Phi.surjective g
  have hh := h u
  rw [← hPhi, hu, hg] at hh
  norm_num at hh

end
end OMA.Aux_mo_469231

theorem OMA.solution : type_of% @OMA.S_mo_469231.main := by
  exact ⟨OMA.Aux_mo_469231.dihedral, OMA.Aux_mo_469231.abelian,
    ⟨⟨OMA.Aux_mo_469231.rBasis⟩, OMA.Aux_mo_469231.r_not_frob, OMA.Aux_mo_469231.r_degen⟩⟩
