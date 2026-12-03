import OMAStatements.S_mo_425350

/-!
The polynomial valuation and residue construction is adapted from the
repository proof by @sjortiz for SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two.R1.H2.
Here modulus zero gives integral Milnor K₂, with no torsion relation.
-/

open Polynomial
open OMA.S_mo_425350

namespace OMA.P_mo_425350

section
variable {F : Type*} [Field F] {p : ℕ}
private lemma sym_mul_left (a b c : Fˣ) :
    sym F p (a * b) c = sym F p a c + sym F p b c := by
  have hmem : FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_left a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a * b, c) - FreeAbelianGroup.of (a, c) - FreeAbelianGroup.of (b, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p (a * b) c - sym F p a c - sym F p b c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_mul_right (a b c : Fˣ) :
    sym F p a (b * c) = sym F p a b + sym F p a c := by
  have hmem : FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c) ∈
      K2Rel F p := AddSubgroup.subset_closure (K2Gen.mul_right a b c)
  have h0 : (QuotientAddGroup.mk (s := K2Rel F p)
      (FreeAbelianGroup.of (a, b * c) - FreeAbelianGroup.of (a, b) - FreeAbelianGroup.of (a, c))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  change sym F p a (b * c) - sym F p a b - sym F p a c = 0 at h0
  exact sub_eq_zero.mp (by rw [sub_add_eq_sub_sub]; exact h0)

private lemma sym_nsmul_p (a b : Fˣ) : p • sym F p a b = 0 := by
  have hmem : p • FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.tors a b)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private lemma sym_steinberg (a b : Fˣ) (h : (a : F) + (b : F) = 1) :
    sym F p a b = 0 := by
  have hmem : FreeAbelianGroup.of (a, b) ∈ K2Rel F p :=
    AddSubgroup.subset_closure (K2Gen.steinberg a b h)
  exact (QuotientAddGroup.eq_zero_iff _).mpr hmem

private noncomputable def K2.lift {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A)
    (hmul_l : ∀ a b c : Fˣ, φ (a * b) c = φ a c + φ b c)
    (hmul_r : ∀ a b c : Fˣ, φ a (b * c) = φ a b + φ a c)
    (htors : ∀ a b : Fˣ, p • φ a b = 0)
    (hstein : ∀ a b : Fˣ, (a : F) + (b : F) = 1 → φ a b = 0) :
    K2 F p →+ A :=
  QuotientAddGroup.lift (K2Rel F p) (FreeAbelianGroup.lift fun ab => φ ab.1 ab.2) (by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun y _ => FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) y = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro y hy
      cases hy with
      | mul_left a b c => simp [hmul_l]
      | mul_right a b c => simp [hmul_r]
      | tors a b => rw [map_nsmul, FreeAbelianGroup.lift_apply_of, htors]
      | steinberg a b h => simp [hstein a b h]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro x _ hx; simp [hx])

@[simp]
private lemma K2.lift_sym {A : Type*} [AddCommGroup A]
    (φ : Fˣ → Fˣ → A) (hmul_l hmul_r htors hstein) (a b : Fˣ) :
    K2.lift (F := F) (p := p) φ hmul_l hmul_r htors hstein (sym F p a b) = φ a b := by
  change FreeAbelianGroup.lift (fun ab => φ ab.1 ab.2) (FreeAbelianGroup.of (a, b)) = φ a b
  exact FreeAbelianGroup.lift_apply_of _ _

 

 
private def ModP (G : Type*) [CommGroup G] (p : ℕ) : Type _ :=
  Additive G ⧸ (nsmulAddMonoidHom p : Additive G →+ Additive G).range

private instance instAddCommGroupModP (G : Type*) [CommGroup G] (p : ℕ) :
    AddCommGroup (ModP G p) :=
  QuotientAddGroup.Quotient.addCommGroup _

private def mkModP {G : Type*} [CommGroup G] (p : ℕ) (u : G) : ModP G p :=
  QuotientAddGroup.mk (Additive.ofMul u)

private lemma mkModP_mul {G : Type*} [CommGroup G] (u v : G) :
    mkModP p (u * v) = mkModP p u + mkModP p v := rfl

private lemma mkModP_one {G : Type*} [CommGroup G] : mkModP (G := G) p 1 = 0 := rfl

private lemma mkModP_inv {G : Type*} [CommGroup G] (u : G) :
    mkModP p u⁻¹ = -mkModP p u := rfl

private lemma mkModP_nsmul_p {G : Type*} [CommGroup G] (u : G) :
    p • mkModP p u = 0 := by
  change QuotientAddGroup.mk (p • Additive.ofMul u) = (0 : Additive G ⧸ _)
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨Additive.ofMul u, rfl⟩

private lemma mkModP_pow_p {G : Type*} [CommGroup G] (u : G) :
    mkModP p (u ^ p) = 0 := by
  have : mkModP p (u ^ p) = p • mkModP p u := by
    change QuotientAddGroup.mk (Additive.ofMul (u ^ p)) =
      (QuotientAddGroup.mk (p • Additive.ofMul u) : Additive G ⧸ _)
    simp [ofMul_pow]
  rw [this, mkModP_nsmul_p]

private lemma mkModP_eq_zero_iff {G : Type*} [CommGroup G] (u : G) :
    mkModP p u = 0 ↔ ∃ w : G, w ^ p = u := by
  change (QuotientAddGroup.mk (Additive.ofMul u) : Additive G ⧸ _) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Additive.toMul w, ?_⟩
    apply Additive.ofMul.injective
    simpa [ofMul_pow] using hw
  · rintro ⟨w, rfl⟩
    exact ⟨Additive.ofMul w, by simp [ofMul_pow]⟩

 
private noncomputable def polyValUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]), f ≠ 0 → f.natDegree ≤ n → ℕ × F[X]
  | 0, f, _, _ => (0, f)
  | n + 1, f, hf, hdeg =>
    open scoped Classical in
    if hdvd : P ∣ f then
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      let res := polyValUnit P hPm hPi n (f /ₘ P) hq_ne hq_deg
      (res.1 + 1, res.2)
    else
      (0, f)

private lemma polyValUnit_spec (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ∀ (n : ℕ) (f : F[X]) (hf : f ≠ 0) (hdeg : f.natDegree ≤ n),
      let r := polyValUnit P hPm hPi n f hf hdeg
      f = P ^ r.1 * r.2 ∧ ¬ P ∣ r.2 := by
  intro n
  induction n with
  | zero =>
    intro f hf hdeg
    simp only [polyValUnit]
    refine ⟨by simp, ?_⟩
    intro hdvd
    have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
    have := Polynomial.natDegree_le_of_dvd hdvd hf
    omega
  | succ n ih =>
    intro f hf hdeg
    unfold polyValUnit
    split_ifs with hdvd
    · have hq_eq : P * (f /ₘ P) = f := by
        have hr : f %ₘ P = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
        have hdiv := Polynomial.modByMonic_add_div f P
        rw [hr, zero_add] at hdiv; exact hdiv
      have hq_ne : f /ₘ P ≠ 0 := fun h0 => hf (by rw [← hq_eq, h0, mul_zero])
      have hPdeg : 1 ≤ P.natDegree := hPi.natDegree_pos
      have hq_deg : (f /ₘ P).natDegree ≤ n := by
        have h1 : f.natDegree = P.natDegree + (f /ₘ P).natDegree := by
          conv_lhs => rw [← hq_eq]
          exact Polynomial.natDegree_mul hPi.ne_zero hq_ne
        omega
      have ⟨h1, h2⟩ := ih (f /ₘ P) hq_ne hq_deg
      refine ⟨?_, h2⟩
      rw [pow_succ', mul_assoc, ← h1, hq_eq]
    · exact ⟨by simp, hdvd⟩

private noncomputable def ordP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : ℕ :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).1

private noncomputable def unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) : F[X] :=
  (polyValUnit P hPm hPi f.natDegree f hf le_rfl).2

private lemma eq_pow_ordP_mul_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    f = P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).1

private lemma not_dvd_unitP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    ¬ P ∣ unitP P hPm hPi f hf :=
  (polyValUnit_spec P hPm hPi f.natDegree f hf le_rfl).2

private lemma unitP_ne_zero (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    unitP P hPm hPi f hf ≠ 0 :=
  fun h0 => not_dvd_unitP P hPm hPi f hf (h0 ▸ dvd_zero P)

private lemma ordP_unitP_unique (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f u : F[X]} (hf : f ≠ 0) {v : ℕ} (heq : f = P ^ v * u) (hndvd : ¬ P ∣ u) :
    v = ordP P hPm hPi f hf ∧ u = unitP P hPm hPi f hf := by
  have hspec := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have hndvd' := not_dvd_unitP P hPm hPi f hf
  set v' := ordP P hPm hPi f hf
  set u' := unitP P hPm hPi f hf
  have hrel : P ^ v * u = P ^ v' * u' := heq.symm.trans hspec
  have hv : v = v' := by
    rcases lt_trichotomy v v' with hlt | heq_v | hgt
    · exfalso; apply hndvd
      have h1 : P ^ v * u = P ^ v * (P ^ (v' - v) * u') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact hrel
      have h2 : u = P ^ (v' - v) * u' := mul_left_cancel₀ (pow_ne_zero v hPi.ne_zero) h1
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u'
    · exact heq_v
    · exfalso; apply hndvd'
      have h1 : P ^ v' * (P ^ (v - v') * u) = P ^ v' * u' := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact hrel
      have h2 : u' = P ^ (v - v') * u := (mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) h1).symm
      rw [h2]
      exact dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) u
  subst hv
  exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero v' hPi.ne_zero) hrel⟩

private lemma ordP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    ordP P hPm hPi (f * g) (mul_ne_zero hf hg) = ordP P hPm hPi f hf + ordP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).1.symm

private lemma unitP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    unitP P hPm hPi (f * g) (mul_ne_zero hf hg) = unitP P hPm hPi f hf * unitP P hPm hPi g hg := by
  have h1 := eq_pow_ordP_mul_unitP P hPm hPi f hf
  have h2 := eq_pow_ordP_mul_unitP P hPm hPi g hg
  have hmul : f * g = P ^ (ordP P hPm hPi f hf + ordP P hPm hPi g hg) *
      (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := by
    rw [pow_add]; calc f * g = (P ^ ordP P hPm hPi f hf * unitP P hPm hPi f hf) *
          (P ^ ordP P hPm hPi g hg * unitP P hPm hPi g hg) := by rw [← h1, ← h2]
      _ = _ := by ring
  have hndvd : ¬ P ∣ (unitP P hPm hPi f hf * unitP P hPm hPi g hg) := fun h =>
    (hPi.prime.dvd_mul.mp h).elim (not_dvd_unitP P hPm hPi f hf) (not_dvd_unitP P hPm hPi g hg)
  exact (ordP_unitP_unique P hPm hPi (mul_ne_zero hf hg) hmul hndvd).2.symm

 
private noncomputable def valP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u : (RatFunc F)ˣ) : ℤ :=
  (ordP P hPm hPi (RatFunc.num u.1) (RatFunc.num_ne_zero u.ne_zero) : ℤ) -
  (ordP P hPm hPi (RatFunc.denom u.1) (RatFunc.denom_ne_zero u.1) : ℤ)

private lemma valP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    valP P hPm hPi (Units.mk0 _ h) = (ordP P hPm hPi f hf : ℤ) - (ordP P hPm hPi g hg : ℤ) := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num u.1 * g = f * RatFunc.denom u.1 := by
    have h1 := RatFunc.num_div_denom u.1
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom u.1) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom u.1) := by
      simp only [map_mul]; field_simp at h2; linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  open scoped Classical in
  have hord := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then ordP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num u.1 * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom u.1 ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero u.1)
  rw [dif_pos hne1, dif_pos hne2] at hord
  rw [ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      ordP_mul P hPm hPi hf (RatFunc.denom_ne_zero u.1)] at hord
  unfold valP
  omega

private lemma valP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (u v : (RatFunc F)ˣ) :
    valP P hPm hPi (u * v) = valP P hPm hPi u + valP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom u.1, ← RatFunc.num_div_denom v.1, div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num u.1 * RatFunc.num v.1) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom u.1 * RatFunc.denom v.1) ≠ 0 := hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, valP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)) hne,
      ordP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero),
      ordP_mul P hPm hPi (RatFunc.denom_ne_zero u.1) (RatFunc.denom_ne_zero v.1)]
  unfold valP; push_cast; ring

 
private lemma isUnit_adjoinRoot_mk (P : F[X]) (hPi : Irreducible P) {u : F[X]} (hnd : ¬ P ∣ u) :
    IsUnit (AdjoinRoot.mk P u) := by
  have hcop : IsCoprime P u := (hPi.isCoprime_or_dvd u).resolve_right hnd
  obtain ⟨a, b, hab⟩ := hcop
  rw [isUnit_iff_exists_inv]
  refine ⟨AdjoinRoot.mk P b, ?_⟩
  have h := congrArg (AdjoinRoot.mk P) hab
  simp only [map_add, map_mul, map_one, AdjoinRoot.mk_self, mul_zero, zero_add] at h
  rw [mul_comm]; exact h

 
private noncomputable def resP (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u : (RatFunc F)ˣ) : (AdjoinRoot P)ˣ :=
  (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit *
  ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit)⁻¹

private lemma resP_div (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : ((algebraMap F[X] (RatFunc F) f) / (algebraMap F[X] (RatFunc F) g)) ≠ 0) :
    resP P hPm hPi (Units.mk0 _ h) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit *
      ((isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit)⁻¹ := by
  set u := Units.mk0 _ h
  have hEq : RatFunc.num (u : RatFunc F) * g = f * RatFunc.denom (u : RatFunc F) := by
    have h1 := RatFunc.num_div_denom (u : RatFunc F)
    have h2 : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g := rfl
    rw [← h1] at h2
    have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
    have hdu : algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F)) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have halg : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * g) =
        algebraMap F[X] (RatFunc F) (f * RatFunc.denom (u : RatFunc F)) := by
      simp only [map_mul]; field_simp at h2; linear_combination h2
    exact (IsFractionRing.injective F[X] (RatFunc F)) halg
  open scoped Classical in
  have hunit := congrArg (fun q : F[X] =>
    if hq : q ≠ 0 then unitP P hPm hPi q hq else 0) hEq
  have hne1 : RatFunc.num (u : RatFunc F) * g ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) hg
  have hne2 : f * RatFunc.denom (u : RatFunc F) ≠ 0 := mul_ne_zero hf (RatFunc.denom_ne_zero (u : RatFunc F))
  rw [dif_pos hne1, dif_pos hne2] at hunit
  rw [unitP_mul P hPm hPi (RatFunc.num_ne_zero u.ne_zero) hg,
      unitP_mul P hPm hPi hf (RatFunc.denom_ne_zero (u : RatFunc F))] at hunit
  have hmk := congrArg (AdjoinRoot.mk P) hunit
  simp only [map_mul] at hmk
  set un := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.num (u : RatFunc F)) (RatFunc.num_ne_zero u.ne_zero))).unit
  set ud := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi (RatFunc.denom (u : RatFunc F)) (RatFunc.denom_ne_zero (u : RatFunc F)))).unit
  set uf := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit
  set ug := (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi g hg)).unit
  have heq_u : un * ug = uf * ud := by
    ext; simpa [un, ud, uf, ug] using hmk
  show un * ud⁻¹ = uf * ug⁻¹
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_comm ug⁻¹ ud, ← mul_assoc, ← mul_inv_eq_iff_eq_mul,
    inv_inv, ← heq_u]

private lemma resP_mul (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (u v : (RatFunc F)ˣ) :
    resP P hPm hPi (u * v) = resP P hPm hPi u * resP P hPm hPi v := by
  have hmul : ((u * v : (RatFunc F)ˣ) : RatFunc F) =
      algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) := by
    simp only [Units.val_mul, map_mul]
    conv_lhs => rw [← RatFunc.num_div_denom (u : RatFunc F), ← RatFunc.num_div_denom (v : RatFunc F), div_mul_div_comm]
  have hne : algebraMap F[X] (RatFunc F) (RatFunc.num (u : RatFunc F) * RatFunc.num (v : RatFunc F)) /
      algebraMap F[X] (RatFunc F) (RatFunc.denom (u : RatFunc F) * RatFunc.denom (v : RatFunc F)) ≠ 0 :=
    hmul ▸ (u * v).ne_zero
  have heq : u * v = Units.mk0 _ hne := Units.ext hmul
  rw [heq, resP_div P hPm hPi (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero))
      (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))) hne]
  have hnum : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.num_ne_zero u.ne_zero) (RatFunc.num_ne_zero v.ne_zero)))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero u.ne_zero))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.num_ne_zero v.ne_zero))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  have hden : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (mul_ne_zero (RatFunc.denom_ne_zero (u : RatFunc F)) (RatFunc.denom_ne_zero (v : RatFunc F))))).unit =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (u : RatFunc F)))).unit *
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi _ (RatFunc.denom_ne_zero (v : RatFunc F)))).unit := by
    ext; simp only [Units.val_mul, IsUnit.unit_spec]; rw [unitP_mul, map_mul]
  rw [hnum, hden]; unfold resP; rw [mul_inv, mul_mul_mul_comm]

 
private noncomputable def tameSymbol (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) :
    K2 (RatFunc F) p →+ ModP (AdjoinRoot P)ˣ p :=
  K2.lift (fun u v => valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
                      valP P hPm hPi v • mkModP p (resP P hPm hPi u))
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v w => by
      rw [valP_mul, resP_mul, mkModP_mul, add_zsmul, zsmul_add]; abel)
    (fun u v => by
      rw [nsmul_sub, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul, natCast_zsmul,
          mkModP_nsmul_p, zsmul_zero, ← natCast_zsmul, ← mul_zsmul, mul_comm (p : ℤ), mul_zsmul,
          natCast_zsmul, mkModP_nsmul_p, zsmul_zero, sub_self])
    (fun u v huv => by
      set f := RatFunc.num (u : RatFunc F)
      set g := RatFunc.denom (u : RatFunc F)
      have hf : f ≠ 0 := RatFunc.num_ne_zero u.ne_zero
      have hg : g ≠ 0 := RatFunc.denom_ne_zero (u : RatFunc F)
      have hu_eq : (u : RatFunc F) = algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g :=
        (RatFunc.num_div_denom (u : RatFunc F)).symm
      have hv_eq : (v : RatFunc F) = algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g := by
        have hdg : algebraMap F[X] (RatFunc F) g ≠ 0 := RatFunc.algebraMap_ne_zero hg
        have hv1 : (v : RatFunc F) = 1 - (u : RatFunc F) := eq_sub_of_add_eq' huv
        rw [hv1, hu_eq, map_sub]; field_simp
      have hgf : g - f ≠ 0 := by
        intro h0; rw [h0, map_zero, zero_div] at hv_eq; exact v.ne_zero hv_eq
      have hu_ne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) g ≠ 0 := hu_eq ▸ u.ne_zero
      have hv_ne : algebraMap F[X] (RatFunc F) (g - f) / algebraMap F[X] (RatFunc F) g ≠ 0 := hv_eq ▸ v.ne_zero
      have hu_mk : u = Units.mk0 _ hu_ne := Units.ext hu_eq
      have hv_mk : v = Units.mk0 _ hv_ne := Units.ext hv_eq
      set ef := ordP P hPm hPi f hf
      set eg := ordP P hPm hPi g hg
      set uf := unitP P hPm hPi f hf
      set ug := unitP P hPm hPi g hg
      have hfeq : f = P ^ ef * uf := eq_pow_ordP_mul_unitP P hPm hPi f hf
      have hgeq : g = P ^ eg * ug := eq_pow_ordP_mul_unitP P hPm hPi g hg
      have hnd_f : ¬ P ∣ uf := not_dvd_unitP P hPm hPi f hf
      have hnd_g : ¬ P ∣ ug := not_dvd_unitP P hPm hPi g hg
      have hvu : valP P hPm hPi u = (ef : ℤ) - (eg : ℤ) := by rw [hu_mk]; exact valP_div P hPm hPi hf hg hu_ne
      have hru : resP P hPm hPi u =
          (isUnit_adjoinRoot_mk P hPi hnd_f).unit * ((isUnit_adjoinRoot_mk P hPi hnd_g).unit)⁻¹ := by
        rw [hu_mk]; exact resP_div P hPm hPi hf hg hu_ne
      rcases lt_trichotomy ef eg with hlt | heq | hgt
      · 
        have hsub_eq : g - f = P ^ ef * (P ^ (eg - ef) * ug - uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (P ^ (eg - ef) * ug - uf) := by
          intro h
          have h1 : P ∣ P ^ (eg - ef) * ug := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) ug
          exact hnd_f (by simpa using dvd_sub h1 h)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv : valP P hPm hPi v = (ef : ℤ) - (eg : ℤ) := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov]
        have hrv : resP P hPm hPi v = -resP P hPm hPi u := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, hru, ← neg_mul]
          congr 1
          ext
          simp only [IsUnit.unit_spec, Units.val_neg]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, zero_sub]
        have hneg_mod : mkModP p (-resP P hPm hPi u) = mkModP p (resP P hPm hPi u) := by
          obtain ⟨w, hw⟩ := hneg
          have hw' : (Units.map (AdjoinRoot.of P).toMonoidHom w) ^ p = (-1 : (AdjoinRoot P)ˣ) := by
            ext; change ((AdjoinRoot.of P) (w : F)) ^ p = -1
            rw [← map_pow]
            have : (w : F) ^ p = -1 := by simpa using congrArg Units.val hw
            rw [this, map_neg, map_one]
          rw [show -resP P hPm hPi u = (-1) * resP P hPm hPi u by simp, mkModP_mul, ← hw', mkModP_pow_p, zero_add]
        rw [hvu, hvv, hrv, hneg_mod, sub_self]
      · 
        have hvu0 : valP P hPm hPi u = 0 := by rw [hvu, heq, sub_self]
        rw [hvu0, zero_zsmul, zero_sub]
        have hsub_eq : g - f = P ^ eg * (ug - uf) := by rw [mul_sub, ← hgeq, ← heq, ← hfeq]
        by_cases hdvd : P ∣ (ug - uf)
        · have hru1 : resP P hPm hPi u = 1 := by
            rw [hru, mul_inv_eq_one]
            ext
            simp only [IsUnit.unit_spec]
            have h0 : AdjoinRoot.mk P (ug - uf) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
            rw [map_sub, sub_eq_zero] at h0
            exact h0.symm
          rw [hru1, mkModP_one, zsmul_zero, neg_zero]
        · have ⟨hov, _⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hdvd
          have hvv0 : valP P hPm hPi v = 0 := by
            rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
          rw [hvv0, zero_zsmul, neg_zero]
      · 
        have hsub_eq : g - f = P ^ eg * (ug - P ^ (ef - eg) * uf) := by
          rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hgeq, ← hfeq]
        have hnd_sub : ¬ P ∣ (ug - P ^ (ef - eg) * uf) := by
          intro h
          have h1 : P ∣ P ^ (ef - eg) * uf := dvd_mul_of_dvd_left (dvd_pow_self P (by omega)) uf
          exact hnd_g (by simpa using dvd_add h h1)
        have ⟨hov, huv_p⟩ := ordP_unitP_unique P hPm hPi hgf hsub_eq hnd_sub
        have hvv0 : valP P hPm hPi v = 0 := by
          rw [hv_mk, valP_div P hPm hPi hgf hg hv_ne, ← hov, sub_self]
        have hrv1 : resP P hPm hPi v = 1 := by
          rw [hv_mk, resP_div P hPm hPi hgf hg hv_ne, mul_inv_eq_one]
          ext
          simp only [IsUnit.unit_spec]
          rw [← huv_p, map_sub, map_mul, map_pow, AdjoinRoot.mk_self, zero_pow (by omega), zero_mul, sub_zero]
        rw [hvv0, hrv1, mkModP_one, zsmul_zero, zero_zsmul, sub_self])

end

section
variable {F : Type*} [Field F]
 
private noncomputable def genericPolyUnit (f : F[X]) (hf : f ≠ 0) : (RatFunc F)ˣ :=
  Units.mk0 (algebraMap F[X] (RatFunc F) f) (RatFunc.algebraMap_ne_zero hf)

private lemma genericPolyUnit_val (f : F[X]) (hf : f ≠ 0) :
    (genericPolyUnit f hf : RatFunc F) = algebraMap F[X] (RatFunc F) f := rfl

private lemma genericPolyUnit_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    genericPolyUnit (f * g) (mul_ne_zero hf hg) = genericPolyUnit f hf * genericPolyUnit g hg := by
  ext; simp [genericPolyUnit, map_mul]

private lemma genericPolyUnit_one : genericPolyUnit (1 : F[X]) one_ne_zero = 1 := by
  ext; simp [genericPolyUnit]

private lemma genericPolyUnit_C (c : Fˣ) :
    genericPolyUnit (Polynomial.C (c : F)) (Polynomial.C_ne_zero.mpr c.ne_zero) =
      Units.map (RatFunc.C : F →+* RatFunc F).toMonoidHom c := by
  ext; simp [genericPolyUnit, RatFunc.algebraMap_C]

private lemma ordP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    ordP P hPm hPi 1 one_ne_zero = 0 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.1.symm

private lemma unitP_one (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    unitP P hPm hPi 1 one_ne_zero = 1 := by
  have h := ordP_unitP_unique P hPm hPi (one_ne_zero (α := F[X])) (v := 0) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  exact h.2.symm

private lemma valP_genericPolyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    valP P hPm hPi (genericPolyUnit f hf) = (ordP P hPm hPi f hf : ℤ) := by
  have h1 : (genericPolyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [genericPolyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (genericPolyUnit f hf).ne_zero
  have heq : genericPolyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, valP_div P hPm hPi hf one_ne_zero hne, ordP_one P hPm hPi, Nat.cast_zero, sub_zero]

private lemma resP_genericPolyUnit (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (f : F[X]) (hf : f ≠ 0) :
    resP P hPm hPi (genericPolyUnit f hf) =
      (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi f hf)).unit := by
  have h1 : (genericPolyUnit f hf : RatFunc F) =
      algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 := by
    simp [genericPolyUnit]
  have hne : algebraMap F[X] (RatFunc F) f / algebraMap F[X] (RatFunc F) 1 ≠ 0 :=
    h1 ▸ (genericPolyUnit f hf).ne_zero
  have heq : genericPolyUnit f hf = Units.mk0 _ hne := Units.ext h1
  rw [heq, resP_div P hPm hPi hf one_ne_zero hne]
  have h1u : (isUnit_adjoinRoot_mk P hPi (not_dvd_unitP P hPm hPi 1 one_ne_zero)).unit = 1 := by
    ext; simp [unitP_one]
  rw [h1u, inv_one, mul_one]

private lemma valP_genericPolyUnit_self (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    valP P hPm hPi (genericPolyUnit P hPi.ne_zero) = 1 := by
  rw [valP_genericPolyUnit]
  have h := ordP_unitP_unique P hPm hPi hPi.ne_zero (v := 1) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  rw [← h.1]; rfl

private lemma resP_genericPolyUnit_self (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) :
    resP P hPm hPi (genericPolyUnit P hPi.ne_zero) = 1 := by
  rw [resP_genericPolyUnit]
  have h := ordP_unitP_unique P hPm hPi hPi.ne_zero (v := 1) (u := 1) (by simp)
    (fun hd => hPi.not_isUnit (isUnit_of_dvd_one hd))
  ext; simp [← h.2]

end

section
variable {F : Type*} [Field F] {p : ℕ}
private lemma sym_one_left (b : Fˣ) : sym F p 1 b = 0 := by
  have h := sym_mul_left (F := F) (p := p) 1 1 b
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_one_right (a : Fˣ) : sym F p a 1 = 0 := by
  have h := sym_mul_right (F := F) (p := p) a 1 1
  rw [one_mul] at h
  exact left_eq_add.mp h

private lemma sym_inv_left (a b : Fˣ) : sym F p a⁻¹ b = -sym F p a b := by
  have h := sym_mul_left (F := F) (p := p) a a⁻¹ b
  rw [mul_inv_cancel, sym_one_left] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_inv_right (a b : Fˣ) : sym F p a b⁻¹ = -sym F p a b := by
  have h := sym_mul_right (F := F) (p := p) a b b⁻¹
  rw [mul_inv_cancel, sym_one_right] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma sym_pow_left (a b : Fˣ) (n : ℕ) : sym F p (a ^ n) b = n • sym F p a b := by
  induction n with
  | zero => simp [sym_one_left]
  | succ n ih => rw [pow_succ, sym_mul_left, ih, succ_nsmul]

private lemma sym_pow_right (a b : Fˣ) (n : ℕ) : sym F p a (b ^ n) = n • sym F p a b := by
  induction n with
  | zero => simp [sym_one_right]
  | succ n ih => rw [pow_succ, sym_mul_right, ih, succ_nsmul]

private lemma sym_zpow_left (a b : Fˣ) (n : ℤ) : sym F p (a ^ n) b = n • sym F p a b := by
  cases n with
  | ofNat n => simpa using sym_pow_left a b n
  | negSucc n =>
    rw [zpow_negSucc, sym_inv_left, sym_pow_left, negSucc_zsmul]

private lemma sym_zpow_right (a b : Fˣ) (n : ℤ) : sym F p a (b ^ n) = n • sym F p a b := by
  cases n with
  | ofNat n => simpa using sym_pow_right a b n
  | negSucc n =>
    rw [zpow_negSucc, sym_inv_right, sym_pow_right, negSucc_zsmul]

end

section
variable {F : Type*} [Field F] {p : ℕ}
private lemma tameSymbol_sym (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P)
    (hneg : ∃ u : Fˣ, u ^ p = -1) (u v : (RatFunc F)ˣ) :
    tameSymbol (p := p) P hPm hPi hneg (sym (RatFunc F) p u v) =
      valP P hPm hPi u • mkModP p (resP P hPm hPi v) -
      valP P hPm hPi v • mkModP p (resP P hPm hPi u) :=
  K2.lift_sym _ _ _ _ _ u v
end

private lemma removed_degree : removed.natDegree = 2 := by
  unfold removed
  compute_degree <;> simp

private lemma removed_monic : removed.Monic := by
  unfold removed
  monicity <;> norm_num

private lemma removed_irred : Irreducible removed := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [removed_degree])
  intro a
  change (X ^ 2 + X + 1 : Base[X]).eval a ≠ 0
  rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one]
  fin_cases a <;> decide

private lemma not_dvd_one_of_irred {Q : Base[X]} (hQ : Irreducible Q) : ¬ Q ∣ 1 :=
  fun h => hQ.not_isUnit (isUnit_of_dvd_one h)

private lemma eq_of_monic_irred_dvd {Q P : Base[X]} (hQ : Q.Monic) (hP : P.Monic)
    (hQi : Irreducible Q) (hPi : Irreducible P) (h : Q ∣ P) : Q = P := by
  obtain ⟨c, hc⟩ := h
  exact Polynomial.eq_of_monic_of_associated hQ hP
    ⟨(hPi.isUnit_or_isUnit hc |>.resolve_left hQi.not_isUnit).unit, hc.symm⟩

private lemma unit_at_of_polynomial {Q P : Base[X]} (hQi : Irreducible Q)
    (hP0 : P ≠ 0) (h : ¬ Q ∣ P) : LocalUnit Q (polyUnit P hP0) := by
  exact ⟨P, 1, h, not_dvd_one_of_irred hQi, by simp [polyUnit]⟩

private lemma local_generator {P : Base[X]} {u v : Functionsˣ}
    (hu : LocalUnit P u) (hv : LocalUnit P v) :
    sym Functions 0 u v ∈ localSymbols P :=
  AddSubgroup.subset_closure ⟨u, v, hu, hv, rfl⟩

private lemma x_not_dvd_added : ¬ (X : Base[X]) ∣ (X + 1) := by
  rw [Polynomial.X_dvd_iff]
  simp

private lemma unit_sum_steinberg :
    ((polyUnit X X_ne_zero * polyUnit (X + 1) (by
      intro h
      exact x_not_dvd_added (h ▸ dvd_zero _)) : Functionsˣ) : Functions) +
      ((polyUnit removed removed_irred.ne_zero : Functionsˣ) : Functions) = 1 := by
  change algebraMap Base[X] Functions X * algebraMap Base[X] Functions (X + 1) +
    algebraMap Base[X] Functions removed = 1
  rw [← map_mul, ← map_add, ← map_one (algebraMap Base[X] Functions)]
  apply congrArg (algebraMap Base[X] Functions)
  have h : (1 + 1 : Base[X]) = 0 := by
    have hz := congrArg (Polynomial.C (R := Base)) (show (1 + 1 : Base) = 0 by decide)
    simpa only [map_add, map_one, map_zero] using hz
  unfold removed
  calc
    X * (X + 1) + (X ^ 2 + X + 1) =
        (1 + 1) * (X ^ 2 + X) + 1 := by ring
    _ = 1 := by rw [h, zero_mul, zero_add]

private lemma zero_mod_class_neg_one : ∃ u : Baseˣ, u ^ (0 : ℕ) = -1 := by
  refine ⟨1, ?_⟩
  apply Units.ext
  decide

private lemma unit_part_regular {P Q : Base[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hQ : Q ≠ 0) (h : ¬ P ∣ Q) : unitP P hPm hPi Q hQ = Q := by
  have hh := ordP_unitP_unique P hPm hPi hQ (v := 0) (u := Q) (by simp) h
  exact hh.2.symm

private lemma removed_not_dvd_x : ¬ removed ∣ (X : Base[X]) := by
  intro hd
  have h := Polynomial.natDegree_le_of_dvd hd (X_ne_zero : (X : Base[X]) ≠ 0)
  simp [removed_degree] at h

private lemma root_ne_one : AdjoinRoot.mk removed (X : Base[X]) ≠ 1 := by
  intro h
  have hdiv : removed ∣ (X - 1 : Base[X]) := AdjoinRoot.mk_eq_zero.mp (by simp [h])
  have hne : (X - 1 : Base[X]) ≠ 0 := by
    intro heq
    have hcoeff := congrArg (fun x : Base[X] => x.coeff 1) heq
    simpa [Polynomial.coeff_sub, Polynomial.coeff_one] using hcoeff
  have hd := Polynomial.natDegree_le_of_dvd hdiv hne
  have hdeg : (X - 1 : Base[X]).natDegree ≤ 1 := by
    exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  rw [removed_degree] at hd
  omega

private theorem answer : type_of% @OMA.S_mo_425350.main := by
  classical
  let f := polyUnit removed removed_irred.ne_zero
  let x := polyUnit X X_ne_zero
  let plus := polyUnit (X + 1) (by
    intro h
    exact x_not_dvd_added (h ▸ dvd_zero _))
  let z := sym Functions 0 x f
  refine ⟨removed_irred, z, ?_, ?_⟩
  · intro P hPm hPi hne
    have hfP : LocalUnit P f :=
      unit_at_of_polynomial hPi removed_irred.ne_zero fun hd =>
        hne (eq_of_monic_irred_dvd hPm removed_monic hPi removed_irred hd)
    by_cases hPX : P = X
    · subst P
      have hplus : LocalUnit X plus := unit_at_of_polynomial Polynomial.irreducible_X _ x_not_dvd_added
      have hzero : sym Functions 0 (x * plus) f = 0 := sym_steinberg _ _ unit_sum_steinberg
      rw [sym_mul_left] at hzero
      have heq : z = -sym Functions 0 plus f := eq_neg_iff_add_eq_zero.mpr hzero
      rw [heq]
      exact (localSymbols X).neg_mem (local_generator hplus hfP)
    · have hxP : LocalUnit P x :=
        unit_at_of_polynomial hPi X_ne_zero fun hd =>
          hPX (eq_of_monic_irred_dvd hPm Polynomial.monic_X hPi Polynomial.irreducible_X hd)
      exact local_generator hxP hfP
  · let T := tameSymbol (p := 0) removed removed_monic removed_irred zero_mod_class_neg_one
    have hff : T (sym Functions 0 f f) = 0 := by
      exact (tameSymbol_sym (p := 0) removed removed_monic removed_irred
        zero_mod_class_neg_one f f).trans (sub_self _)
    have bound : globalSymbols f ≤ T.ker := by
      rw [globalSymbols, AddSubgroup.closure_le]
      rintro y ⟨i, j, rfl⟩
      change T (sym Functions 0 (f ^ i) (f ^ j)) = 0
      rw [sym_zpow_left, sym_zpow_right, map_zsmul, map_zsmul, hff, smul_zero, smul_zero]
    intro hz
    have ht : T z = 0 := bound hz
    have hv : valP removed removed_monic removed_irred f = 1 :=
      valP_genericPolyUnit_self _ _ _
    have hr : resP removed removed_monic removed_irred f = 1 :=
      resP_genericPolyUnit_self _ _ _
    have ht' := tameSymbol_sym (p := 0) removed removed_monic removed_irred
      zero_mod_class_neg_one x f
    change T z = _ at ht'
    rw [hv, hr, mkModP_one, zsmul_zero, one_zsmul, zero_sub, ht, eq_comm, neg_eq_zero] at ht'
    obtain ⟨w, hw⟩ := (mkModP_eq_zero_iff (p := 0) _).mp ht'
    have hres : resP removed removed_monic removed_irred x = 1 := by simpa using hw.symm
    change resP removed removed_monic removed_irred (genericPolyUnit X X_ne_zero) = 1 at hres
    rw [resP_genericPolyUnit] at hres
    have hval := congrArg Units.val hres
    simp only [IsUnit.unit_spec, Units.val_one,
      unit_part_regular removed_monic removed_irred X_ne_zero removed_not_dvd_x] at hval
    exact root_ne_one hval

end OMA.P_mo_425350

theorem OMA.solution : type_of% @OMA.S_mo_425350.main := OMA.P_mo_425350.answer
