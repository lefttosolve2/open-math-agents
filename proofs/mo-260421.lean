import OMAStatements.S_mo_260421

/-!
# Proof of mo-260421: Line bundles of characteristic 0 on abelian varieties

We prove the Frobenius elementary divisor theorem for the nondegenerate integer-valued
alternating form `E = Im H` on `Λ`, characterize characteristic-0 symmetric semi-characters
via mod-2 radical vanishing and positive Gauss sum / Arf invariant `0` (using explicit
unimodular Frobenius basis transformations), and prove that among the `2^(2g)` two-torsion
twists `L ⊗ M_k`, exactly `2^r * (2^r + 1) / 2` have characteristic `0` with respect to
some decomposition of `Λ` for `H`, where `r` is the number of odd elementary divisors of `E`.
-/

namespace MO260421Proof

open OMA.S_mo_260421

/-! ### Part 1: Sign arithmetic in `ZMod 2` and `ℂ` -/

private def signOf (u : ZMod 2) : ℂ :=
  if u = 0 then 1 else -1

private def signInt (u : ZMod 2) : ℤ :=
  if u = 0 then 1 else -1

private lemma zmod2_eq (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · left; rfl
  · right; rfl

private lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

private lemma signOf_zero : signOf 0 = 1 := by
  simp [signOf]

private lemma signOf_one : signOf 1 = -1 := by
  simp [signOf]

private lemma signOf_add (u v : ZMod 2) : signOf (u + v) = signOf u * signOf v := by
  rcases zmod2_eq u with rfl | rfl <;> rcases zmod2_eq v with rfl | rfl <;>
    simp [signOf, zmod2_one_add_one]

private lemma signOf_injective : Function.Injective signOf := by
  intro u v h
  rcases zmod2_eq u with rfl | rfl <;> rcases zmod2_eq v with rfl | rfl
  · rfl
  · simp [signOf] at h; norm_num at h
  · simp [signOf] at h; norm_num at h
  · rfl

private lemma signOf_eq_one_iff (u : ZMod 2) : signOf u = 1 ↔ u = 0 := by
  rcases zmod2_eq u with rfl | rfl
  · simp [signOf]
  · simp [signOf]; norm_num

private lemma signOf_eq_neg_one_iff (u : ZMod 2) : signOf u = -1 ↔ u = 1 := by
  rcases zmod2_eq u with rfl | rfl
  · simp [signOf]; norm_num
  · simp [signOf]

private lemma signInt_add (u v : ZMod 2) : signInt (u + v) = signInt u * signInt v := by
  rcases zmod2_eq u with rfl | rfl <;> rcases zmod2_eq v with rfl | rfl <;>
    simp [signInt, zmod2_one_add_one]

private lemma signInt_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signInt (∑ i ∈ s, f i) = ∏ i ∈ s, signInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signInt]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, signInt_add, ih]

private lemma exp_I_pi_int (k : ℤ) :
    Complex.exp (Complex.I * Real.pi * (k : ℝ)) = signOf (k : ZMod 2) := by
  have hcast : (k : ZMod 2) = 0 ↔ Even k := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
    norm_num
  by_cases he : Even k
  · have hz : (k : ZMod 2) = 0 := hcast.mpr he
    rw [hz, signOf_zero]
    rcases he with ⟨m, rfl⟩
    have hEq : Complex.I * ↑Real.pi * (((m + m : ℤ) : ℝ) : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      ring
    rw [hEq, Complex.exp_int_mul_two_pi_mul_I]
  · have hne : (k : ZMod 2) ≠ 0 := mt hcast.mp he
    have ho : (k : ZMod 2) = 1 := by
      rcases zmod2_eq (k : ZMod 2) with h | h
      · exact absurd h hne
      · exact h
    rw [ho, signOf_one]
    have hodd : Odd k := Int.not_even_iff_odd.mp he
    rcases hodd with ⟨m, rfl⟩
    have hEq : Complex.I * ↑Real.pi * (((2 * m + 1 : ℤ) : ℝ) : ℂ) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) + ↑Real.pi * Complex.I := by
      push_cast
      ring
    rw [hEq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma zmod2_natCast_eq_one_iff (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  have h0 : (n : ZMod 2) = 0 ↔ Even n := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  constructor
  · intro h1
    exact Nat.not_even_iff_odd.mp (fun he => by
      rw [h0.mpr he] at h1; exact zmod2_one_ne_zero h1.symm)
  · intro ho
    have hne : (n : ZMod 2) ≠ 0 := mt h0.mp (Nat.not_even_iff_odd.mpr ho)
    rcases zmod2_eq (n : ZMod 2) with h | h
    · exact absurd h hne
    · exact h

private lemma zmod2_natCast_eq_zero_iff (n : ℕ) : (n : ZMod 2) = 0 ↔ ¬ Odd n := by
  rw [ZMod.natCast_eq_zero_iff, ← even_iff_two_dvd, Nat.not_odd_iff_even]

/-! ### Part 2: Integer-valued alternating form `E = Im H` and lattice `ℤ`-basis -/

private lemma im_H_add_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (u v w : V) :
    (H (u + v) w).im = (H u w).im + (H v w).im := by
  simp

private lemma im_H_add_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (u v w : V) :
    (H u (v + w)).im = (H u v).im + (H u w).im := by
  simp

private lemma im_H_smul_left {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (r : ℝ) (v w : V) :
    (H (r • v) w).im = r * (H v w).im := by
  have hr : r • v = (r : ℂ) • v := (algebraMap_smul ℂ r v).symm
  rw [hr, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.mul_im]
  simp

private lemma im_H_smul_right {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (r : ℝ) (v w : V) :
    (H v (r • w)).im = r * (H v w).im := by
  have hr : r • w = (r : ℂ) • w := (algebraMap_smul ℂ r w).symm
  rw [hr, map_smulₛₗ, Complex.conj_ofReal, smul_eq_mul, Complex.mul_im]
  simp

private lemma im_H_skew {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitian H) (v w : V) :
    (H w v).im = -(H v w).im := by
  rw [hH v w, Complex.conj_im]

private lemma im_H_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitian H) (v : V) :
    (H v v).im = 0 := by
  have h := im_H_skew H hH v v
  linarith

private noncomputable def latticeBasisZ {V : Type*} [AddCommGroup V] [Module ℝ V]
    {g : ℕ} {Λ : AddSubgroup V} (hLat : IsLattice g Λ) :
    Module.Basis (Fin (2 * g)) ℤ Λ := by
  let b := hLat.choose
  have hb : Λ = AddSubgroup.closure (Set.range b) := hLat.choose_spec
  have hmem : ∀ i : Fin (2 * g), b i ∈ Λ := fun i => by
    rw [hb]
    exact AddSubgroup.subset_closure ⟨i, rfl⟩
  let φ : (Fin (2 * g) → ℤ) →ₗ[ℤ] Λ :=
    { toFun := fun c => ∑ i : Fin (2 * g), c i • (⟨b i, hmem i⟩ : Λ)
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_zsmul] }
  have hφ_val : ∀ c : Fin (2 * g) → ℤ, (φ c).1 = ∑ i : Fin (2 * g), (c i : ℝ) • b i := by
    intro c
    change (∑ i : Fin (2 * g), c i • (⟨b i, hmem i⟩ : Λ)).1 = _
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c i • b i) = (c i : ℝ) • b i
    exact (Int.cast_smul_eq_zsmul ℝ (c i) (b i)).symm
  have hInj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ i : Fin (2 * g), (c i : ℝ) • b i = 0 := by
      rw [← hφ_val c, hc]
      rfl
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i => (c i : ℝ)) h0
    ext i
    exact_mod_cast hlin i
  have hSurj : Function.Surjective φ := by
    intro x
    have hx : x.1 ∈ AddSubgroup.closure (Set.range b) := hb ▸ x.2
    have hle : AddSubgroup.closure (Set.range b) ≤
        AddSubgroup.map (AddSubgroup.subtype Λ) (φ.toAddMonoidHom.range) := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨b i, hmem i⟩, ⟨fun j => if j = i then (1 : ℤ) else 0, ?_⟩, rfl⟩
      change ∑ j : Fin (2 * g), (if j = i then (1 : ℤ) else 0) • (⟨b j, hmem j⟩ : Λ) =
        ⟨b i, hmem i⟩
      simp
    rcases hle hx with ⟨y, ⟨c, hc⟩, hy⟩
    refine ⟨c, ?_⟩
    apply Subtype.ext
    rw [show φ c = y from hc]
    exact hy
  exact Module.Basis.ofEquivFun (LinearEquiv.ofBijective φ ⟨hInj, hSurj⟩).symm

private noncomputable def intForm {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (hInt : IsIntegralIm H Λ) :
    Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ :=
  let raw : Λ → Λ → ℤ := fun x y => (hInt x.1 x.2 y.1 y.2).choose
  have hraw : ∀ x y : Λ, (raw x y : ℝ) = (H x.1 y.1).im :=
    fun x y => (hInt x.1 x.2 y.1 y.2).choose_spec.symm
  have haddR : ∀ x y z : Λ, raw x (y + z) = raw x y + raw x z := by
    intro x y z
    exact_mod_cast (by rw [hraw, hraw, hraw]; exact im_H_add_right H x.1 y.1 z.1 :
      (raw x (y + z) : ℝ) = (raw x y : ℝ) + (raw x z : ℝ))
  have hsmulR : ∀ (r : ℤ) (x y : Λ), raw x (r • y) = r * raw x y := by
    intro r x y
    have h1 : (r • y).1 = (r : ℝ) • y.1 := by
      change r • y.1 = (r : ℝ) • y.1
      exact (Int.cast_smul_eq_zsmul ℝ r y.1).symm
    exact_mod_cast (by rw [hraw, hraw, h1]; exact im_H_smul_right H (r : ℝ) x.1 y.1 :
      (raw x (r • y) : ℝ) = (r : ℝ) * (raw x y : ℝ))
  have haddL : ∀ x y z : Λ, raw (x + y) z = raw x z + raw y z := by
    intro x y z
    exact_mod_cast (by rw [hraw, hraw, hraw]; exact im_H_add_left H x.1 y.1 z.1 :
      (raw (x + y) z : ℝ) = (raw x z : ℝ) + (raw y z : ℝ))
  have hsmulL : ∀ (r : ℤ) (x y : Λ), raw (r • x) y = r * raw x y := by
    intro r x y
    have h1 : (r • x).1 = (r : ℝ) • x.1 := by
      change r • x.1 = (r : ℝ) • x.1
      exact (Int.cast_smul_eq_zsmul ℝ r x.1).symm
    exact_mod_cast (by rw [hraw, hraw, h1]; exact im_H_smul_left H (r : ℝ) x.1 y.1 :
      (raw (r • x) y : ℝ) = (r : ℝ) * (raw x y : ℝ))
  { toFun := fun x =>
      { toFun := fun y => raw x y
        map_add' := fun y z => haddR x y z
        map_smul' := fun r y => hsmulR r x y }
    map_add' := fun x y => by ext z; exact haddL x y z
    map_smul' := fun r x => by ext z; exact hsmulL r x z }

private lemma intForm_cast {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V) (hInt : IsIntegralIm H Λ) (x y : Λ) :
    (intForm H Λ hInt x y : ℝ) = (H x.1 y.1).im :=
  (hInt x.1 x.2 y.1 y.2).choose_spec.symm

private lemma intForm_self {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ) (x : Λ) :
    intForm H Λ hInt x x = 0 := by
  exact_mod_cast (by rw [intForm_cast]; exact im_H_self H hH x.1 :
    (intForm H Λ hInt x x : ℝ) = 0)

private lemma intForm_skew {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (Λ : AddSubgroup V)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ) (x y : Λ) :
    intForm H Λ hInt y x = -intForm H Λ hInt x y := by
  exact_mod_cast (by rw [intForm_cast, intForm_cast]; exact im_H_skew H hH x.1 y.1 :
    (intForm H Λ hInt y x : ℝ) = -(intForm H Λ hInt x y : ℝ))

private lemma intForm_nondegenerate {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (hLat : IsLattice g Λ)
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hNd : IsNondegenerate H) (hInt : IsIntegralIm H Λ)
    (x : Λ) (hx : ∀ y : Λ, intForm H Λ hInt x y = 0) : x = 0 := by
  rcases hLat with ⟨b, hb⟩
  have him_b : ∀ i : Fin (2 * g), (H x.1 (b i)).im = 0 := by
    intro i
    have hmem : b i ∈ Λ := by
      rw [hb]
      exact AddSubgroup.subset_closure ⟨i, rfl⟩
    have h0 := hx ⟨b i, hmem⟩
    rw [← intForm_cast H Λ hInt x ⟨b i, hmem⟩, h0]
    simp
  have him_all : ∀ w : V, (H x.1 w).im = 0 := by
    intro w
    have hw : w = ∑ i : Fin (2 * g), b.repr w i • b i := (b.sum_repr w).symm
    rw [hw, map_sum, Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [im_H_smul_right H (b.repr w i) x.1 (b i), him_b i, mul_zero]
  have hH_all : ∀ w : V, H x.1 w = 0 := by
    intro w
    apply Complex.ext
    · have h1 := him_all ((-Complex.I) • w)
      rw [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_eq_mul, Complex.mul_im] at h1
      simpa using h1
    · exact him_all w
  exact Subtype.ext (hNd x.1 hH_all)

/-! ### Part 3: Frobenius Normal Form for Alternating Forms over `ℤ` -/

private lemma frobenius_normal_form :
    ∀ (n : ℕ) (M : Type*) [AddCommGroup M],
      Module.Basis (Fin (2 * n)) ℤ M →
      ∀ (E : M →ₗ[ℤ] M →ₗ[ℤ] ℤ),
      (∀ x : M, E x x = 0) →
      (∀ x : M, (∀ y : M, E x y = 0) → x = 0) →
      ∃ (d : Fin n → ℕ) (b : Module.Basis (Fin n ⊕ Fin n) ℤ M),
        (∀ i, 0 < d i) ∧
        (∀ i j, i ≤ j → d i ∣ d j) ∧
        (∀ i j, E (b (Sum.inl i)) (b (Sum.inl j)) = 0) ∧
        (∀ i j, E (b (Sum.inr i)) (b (Sum.inr j)) = 0) ∧
        (∀ i j, E (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (d i : ℤ) else 0) := by
  intro n
  induction n with
  | zero =>
    intro M _ bM E _ _
    let e0 : M ≃ₗ[ℤ] ((Fin 0 ⊕ Fin 0) → ℤ) :=
      bM.equivFun.trans
        (LinearEquiv.funCongrLeft ℤ ℤ
          { toFun := fun s => s.elim Fin.elim0 Fin.elim0
            invFun := Fin.elim0
            left_inv := fun s => s.elim Fin.elim0 Fin.elim0
            right_inv := fun i => Fin.elim0 i })
    exact ⟨Fin.elim0, Module.Basis.ofEquivFun e0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro M _ bM E hAlt hNd
    have hSkew : ∀ x y : M, E y x = -E x y := by
      intro x y
      have h := hAlt (x + y)
      simp only [map_add, LinearMap.add_apply, hAlt x, hAlt y, zero_add, add_zero] at h
      linarith
    have hPosExists : ∃ k : ℕ, 0 < k ∧ ∃ u v : M, E u v = (k : ℤ) := by
      have h0ne : bM ⟨0, by omega⟩ ≠ 0 := bM.ne_zero _
      have hy : ∃ y : M, E (bM ⟨0, by omega⟩) y ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0ne (hNd _ hall)
      rcases hy with ⟨y, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(-E (bM ⟨0, by omega⟩) y).toNat, by omega, bM ⟨0, by omega⟩, -y, ?_⟩
        rw [map_neg]
        omega
      · refine ⟨(E (bM ⟨0, by omega⟩) y).toNat, by omega, bM ⟨0, by omega⟩, y, ?_⟩
        omega
    classical
    let d₀ : ℕ := Nat.find hPosExists
    have hd₀_spec := Nat.find_spec hPosExists
    have hd₀_pos : 0 < d₀ := hd₀_spec.1
    rcases hd₀_spec.2 with ⟨u, v, huv⟩
    have hd₀_min : ∀ x y : M, 0 < E x y → (d₀ : ℤ) ≤ E x y := by
      intro x y hxy
      have hlt : ¬ (E x y).toNat < d₀ := by
        intro h
        have := Nat.find_min hPosExists h
        exact this ⟨by omega, x, y, by omega⟩
      omega
    have hd₀_dvd_u : ∀ w : M, (d₀ : ℤ) ∣ E u w := by
      intro w
      let q : ℤ := E u w / (d₀ : ℤ)
      let r : ℤ := E u w % (d₀ : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
      have hrlt : r < (d₀ : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      have hE : E u (w - q • v) = r := by
        rw [map_sub, map_smul, smul_eq_mul, huv]
        have := Int.mul_ediv_add_emod (E u w) (d₀ : ℤ)
        linarith
      have hr_zero : r = 0 := by
        by_contra hne
        have hpos : 0 < E u (w - q • v) := by omega
        have := hd₀_min u (w - q • v) hpos
        omega
      exact Int.dvd_of_emod_eq_zero hr_zero
    have hd₀_dvd_v : ∀ w : M, (d₀ : ℤ) ∣ E w v := by
      intro w
      let q : ℤ := E w v / (d₀ : ℤ)
      let r : ℤ := E w v % (d₀ : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
      have hrlt : r < (d₀ : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      have hE : E (w - q • u) v = r := by
        rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, huv]
        have := Int.mul_ediv_add_emod (E w v) (d₀ : ℤ)
        linarith
      have hr_zero : r = 0 := by
        by_contra hne
        have hpos : 0 < E (w - q • u) v := by omega
        have := hd₀_min (w - q • u) v hpos
        omega
      exact Int.dvd_of_emod_eq_zero hr_zero
    let N : Submodule ℤ M :=
      { carrier := {w : M | E u w = 0 ∧ E w v = 0}
        add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        zero_mem' := ⟨by simp, by simp⟩
        smul_mem' := fun r {x} hx => ⟨by simp [hx.1], by simp [hx.2]⟩ }
    have hdecomp_mem : ∀ w : M,
        w - (E w v / (d₀ : ℤ)) • u - (E u w / (d₀ : ℤ)) • v ∈ N := by
      intro w
      have h1 : (E u w / (d₀ : ℤ)) * (d₀ : ℤ) = E u w := by
        rw [mul_comm]
        exact Int.mul_ediv_cancel' (hd₀_dvd_u w)
      have h2 : (E w v / (d₀ : ℤ)) * (d₀ : ℤ) = E w v := by
        rw [mul_comm]
        exact Int.mul_ediv_cancel' (hd₀_dvd_v w)
      refine ⟨?_, ?_⟩
      · simp only [map_sub, map_smul, smul_eq_mul, hAlt u, huv, mul_zero, sub_zero]
        linarith
      · simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hAlt v, huv, mul_zero, sub_zero]
        linarith
    let eSplit : ((ℤ × ℤ) × N) ≃ₗ[ℤ] M :=
      { toFun := fun p => p.1.1 • u + p.1.2 • v + p.2.1
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_zsmul]
          abel
        map_smul' := fun r p => by
          simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
            RingHom.id_apply, smul_eq_mul, smul_add, smul_smul]
        invFun := fun w => ((E w v / (d₀ : ℤ), E u w / (d₀ : ℤ)),
          ⟨w - (E w v / (d₀ : ℤ)) • u - (E u w / (d₀ : ℤ)) • v, hdecomp_mem w⟩)
        left_inv := fun ⟨⟨a, b⟩, ⟨w, hw⟩⟩ => by
          have h1 : E (a • u + b • v + w) v = a * (d₀ : ℤ) := by
            rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
              map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
              smul_eq_mul, smul_eq_mul, hAlt v, huv, hw.2]
            ring
          have h2 : E u (a • u + b • v + w) = b * (d₀ : ℤ) := by
            rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
              hAlt u, huv, hw.1]
            ring
          have ha : E (a • u + b • v + w) v / (d₀ : ℤ) = a := by
            rw [h1, Int.mul_ediv_cancel _ (by positivity)]
          have hb : E u (a • u + b • v + w) / (d₀ : ℤ) = b := by
            rw [h2, Int.mul_ediv_cancel _ (by positivity)]
          apply Prod.ext
          · exact Prod.ext ha hb
          · apply Subtype.ext
            simp only [ha, hb]
            abel
        right_inv := fun w => by
          dsimp
          abel }
    obtain ⟨k, bN⟩ := Submodule.basisOfPid bM N
    let bPair : Module.Basis (Fin 2) ℤ (ℤ × ℤ) :=
      Module.Basis.ofEquivFun
        { toFun := fun p i => if i = 0 then p.1 else p.2
          invFun := fun f => (f 0, f 1)
          map_add' := fun p q => by ext i; fin_cases i <;> rfl
          map_smul' := fun r p => by ext i; fin_cases i <;> rfl
          left_inv := fun ⟨a, b⟩ => rfl
          right_inv := fun f => by ext i; fin_cases i <;> rfl }
    let bM' : Module.Basis (Fin 2 ⊕ Fin k) ℤ M := (bPair.prod bN).map eSplit
    have hk : k = 2 * n := by
      have hcard := Fintype.card_eq.mpr ⟨bM.indexEquiv bM'⟩
      simp only [Fintype.card_fin, Fintype.card_sum] at hcard
      omega
    subst hk
    let EN : N →ₗ[ℤ] N →ₗ[ℤ] ℤ :=
      { toFun := fun x =>
          { toFun := fun y => E x.1 y.1
            map_add' := fun y z => by simp
            map_smul' := fun r y => by simp }
        map_add' := fun x y => by ext z; simp
        map_smul' := fun r x => by ext z; simp }
    have hAltN : ∀ x : N, EN x x = 0 := fun x => hAlt x.1
    have hNdN : ∀ x : N, (∀ y : N, EN x y = 0) → x = 0 := by
      intro x hx
      apply Subtype.ext
      apply hNd x.1
      intro w
      have hw : w = eSplit (eSplit.symm w) := (eSplit.apply_symm_apply w).symm
      rw [hw]
      rcases eSplit.symm w with ⟨⟨a, b⟩, y⟩
      change E x.1 (a • u + b • v + y.1) = 0
      simp only [map_add, map_smul, smul_eq_mul]
      have hxu : E x.1 u = 0 := by rw [hSkew u x.1, x.2.1, neg_zero]
      have hxv : E x.1 v = 0 := x.2.2
      have hxy : E x.1 y.1 = 0 := hx y
      rw [hxu, hxv, hxy]
      ring
    have hd₀_dvd_N : ∀ x y : N, (d₀ : ℤ) ∣ E x.1 y.1 := by
      intro x y
      let q : ℤ := E x.1 y.1 / (d₀ : ℤ)
      let r : ℤ := E x.1 y.1 % (d₀ : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (by positivity)
      have hrlt : r < (d₀ : ℤ) := Int.emod_lt_of_pos _ (by positivity)
      have hE : E (u + x.1) (y.1 - q • v) = r := by
        simp only [map_add, LinearMap.add_apply, map_sub, map_smul, smul_eq_mul,
          y.2.1, huv, x.2.2]
        have := Int.mul_ediv_add_emod (E x.1 y.1) (d₀ : ℤ)
        linarith
      have hr_zero : r = 0 := by
        by_contra hne
        have hpos : 0 < E (u + x.1) (y.1 - q • v) := by omega
        have := hd₀_min (u + x.1) (y.1 - q • v) hpos
        omega
      exact Int.dvd_of_emod_eq_zero hr_zero
    rcases ih N bN EN hAltN hNdN with ⟨d', b', hd'_pos, hd'_dvd, hll', hrr', hlr'⟩
    let d : Fin (n + 1) → ℕ := Fin.cons d₀ d'
    let idxEquiv : (Fin 2 ⊕ (Fin n ⊕ Fin n)) ≃ (Fin (n + 1) ⊕ Fin (n + 1)) :=
      { toFun := fun s => match s with
          | Sum.inl ⟨0, _⟩ => Sum.inl 0
          | Sum.inl ⟨1, _⟩ => Sum.inr 0
          | Sum.inr (Sum.inl i) => Sum.inl i.succ
          | Sum.inr (Sum.inr i) => Sum.inr i.succ
        invFun := fun s => match s with
          | Sum.inl i => Fin.cases (Sum.inl 0) (fun j => Sum.inr (Sum.inl j)) i
          | Sum.inr i => Fin.cases (Sum.inl 1) (fun j => Sum.inr (Sum.inr j)) i
        left_inv := fun s => by
          rcases s with i | (j | j)
          · fin_cases i <;> rfl
          · rfl
          · rfl
        right_inv := fun s => by
          rcases s with i | i
          · refine Fin.cases rfl (fun j => rfl) i
          · refine Fin.cases rfl (fun j => rfl) i }
    let b : Module.Basis (Fin (n + 1) ⊕ Fin (n + 1)) ℤ M :=
      ((bPair.prod b').map eSplit).reindex idxEquiv
    have hbPair0 : bPair 0 = (1, 0) := by
      apply bPair.equivFun.injective
      ext i; fin_cases i <;> simp [bPair]
    have hbPair1 : bPair 1 = (0, 1) := by
      apply bPair.equivFun.injective
      ext i; fin_cases i <;> simp [bPair]
    have hb_inl0 : b (Sum.inl 0) = u := by
      simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, idxEquiv,
        Equiv.coe_fn_symm_mk, Fin.cases_zero, Module.Basis.prod_apply, LinearMap.coe_inl,
        Sum.elim_inl, Function.comp_apply, hbPair0]
      change (1 : ℤ) • u + (0 : ℤ) • v + (0 : M) = u
      simp
    have hb_inr0 : b (Sum.inr 0) = v := by
      simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, idxEquiv,
        Equiv.coe_fn_symm_mk, Fin.cases_zero, Module.Basis.prod_apply, LinearMap.coe_inl,
        Sum.elim_inl, Function.comp_apply, hbPair1]
      change (0 : ℤ) • u + (1 : ℤ) • v + (0 : M) = v
      simp
    have hb_inlS : ∀ i : Fin n, b (Sum.inl i.succ) = (b' (Sum.inl i)).1 := by
      intro i
      simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, idxEquiv,
        Equiv.coe_fn_symm_mk, Fin.cases_succ, Module.Basis.prod_apply, LinearMap.coe_inr]
      change (0 : ℤ) • u + (0 : ℤ) • v + (b' (Sum.inl i)).1 = _
      simp
    have hb_inrS : ∀ i : Fin n, b (Sum.inr i.succ) = (b' (Sum.inr i)).1 := by
      intro i
      simp only [b, Module.Basis.reindex_apply, Module.Basis.map_apply, idxEquiv,
        Equiv.coe_fn_symm_mk, Fin.cases_succ, Module.Basis.prod_apply, LinearMap.coe_inr]
      change (0 : ℤ) • u + (0 : ℤ) • v + (b' (Sum.inr i)).1 = _
      simp
    refine ⟨d, b, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact Fin.cases hd₀_pos hd'_pos i
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases (fun _ => dvd_refl d₀) (fun j' _ => ?_) j
        change d₀ ∣ d' j'
        have h := hd₀_dvd_N (b' (Sum.inl j')) (b' (Sum.inr j'))
        have hEq : E (b' (Sum.inl j')).1 (b' (Sum.inr j')).1 = (d' j' : ℤ) := by
          have h0 := hlr' j' j'
          simp only [↓reduceIte] at h0
          exact h0
        rw [hEq] at h
        exact Int.ofNat_dvd.mp h
      · refine Fin.cases (fun h => absurd h (not_le.mpr (Fin.succ_pos i'))) (fun j' h => ?_) j
        exact hd'_dvd i' j' (Fin.succ_le_succ_iff.mp h)
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hb_inl0]; exact hAlt u
      · rw [hb_inl0, hb_inlS]; exact (b' (Sum.inl j')).2.1
      · rw [hb_inlS, hb_inl0, hSkew u]; rw [(b' (Sum.inl i')).2.1, neg_zero]
      · rw [hb_inlS, hb_inlS]; exact hll' i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hb_inr0]; exact hAlt v
      · rw [hb_inr0, hb_inrS, hSkew]; rw [(b' (Sum.inr j')).2.2, neg_zero]
      · rw [hb_inrS, hb_inr0]; exact (b' (Sum.inr i')).2.2
      · rw [hb_inrS, hb_inrS]; exact hrr' i' j'
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hb_inl0, hb_inr0, if_pos rfl, huv]
        rfl
      · rw [hb_inl0, hb_inrS, if_neg (Fin.succ_ne_zero _).symm]
        exact (b' (Sum.inr j')).2.1
      · rw [hb_inlS, hb_inr0, if_neg (Fin.succ_ne_zero _)]
        exact (b' (Sum.inl i')).2.2
      · simp only [hb_inlS, hb_inrS, Fin.succ_inj, d, Fin.cons_succ]
        exact hlr' i' j'

/-! ### Part 4: Mod-2 Quadratic Refinements & Finite Gauss Sum -/

private lemma twoSub_mem_iff {V : Type*} [AddCommGroup V] {Λ : AddSubgroup V} (x : Λ) :
    x ∈ twoSub Λ ↔ ∃ y : Λ, x = y + y := by
  simp only [twoSub, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
    AddMonoidHom.add_apply, AddMonoidHom.id_apply, eq_comm]

private lemma twoSub_mem_basis_iff {V : Type*} [AddCommGroup V] {Λ : AddSubgroup V} {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (x : Λ) :
    x ∈ twoSub Λ ↔ ∀ s : Fin g ⊕ Fin g, (b.repr x s : ZMod 2) = 0 := by
  rw [twoSub_mem_iff]
  constructor
  · rintro ⟨y, rfl⟩ s
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add]
    exact CharTwo.add_self_eq_zero _
  · intro h
    have hev : ∀ s, ∃ k : ℤ, b.repr x s = k + k := by
      intro s
      have hd : (2 : ℤ) ∣ b.repr x s := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h s)
      rcases hd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    let y : Λ := ∑ s : Fin g ⊕ Fin g, (hev s).choose • b s
    refine ⟨y, ?_⟩
    apply b.repr.injective
    ext s
    have hy : b.repr y s = (hev s).choose := by
      simp only [y, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_add, Finsupp.coe_add, Pi.add_apply, hy]
    exact (hev s).choose_spec

private noncomputable def mod2Equiv {V : Type*} [AddCommGroup V] {Λ : AddSubgroup V} {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) :
    (Λ ⧸ twoSub Λ) ≃+ (Fin g → ZMod 2 × ZMod 2) := by
  let f : Λ →+ (Fin g → ZMod 2 × ZMod 2) :=
    { toFun := fun x i => ((b.repr x (Sum.inl i) : ZMod 2), (b.repr x (Sum.inr i) : ZMod 2))
      map_zero' := by ext i <;> simp
      map_add' := fun x y => by ext i <;> simp }
  have hker : f.ker = twoSub Λ := by
    ext x
    rw [AddMonoidHom.mem_ker, twoSub_mem_basis_iff b]
    constructor
    · intro hx s
      have h := congr_fun hx
      rcases s with i | i
      · exact congr_arg Prod.fst (h i)
      · exact congr_arg Prod.snd (h i)
    · intro hx
      ext i
      · exact hx (Sum.inl i)
      · exact hx (Sum.inr i)
  have hsurj : Function.Surjective f := by
    intro p
    let x : Λ := ∑ i : Fin g, (p i).1.val • b (Sum.inl i) +
      ∑ i : Fin g, (p i).2.val • b (Sum.inr i)
    refine ⟨x, ?_⟩
    ext i
    · have hr : b.repr x (Sum.inl i) = ((p i).1.val : ℤ) := by
        simp only [x, map_add, map_sum, map_nsmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, b.repr_self, Finsupp.single_apply,
          Sum.inr_ne_inl, Sum.inl.injEq, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, add_zero]
      change (b.repr x (Sum.inl i) : ZMod 2) = (p i).1
      rw [hr, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hr : b.repr x (Sum.inr i) = ((p i).2.val : ℤ) := by
        simp only [x, map_add, map_sum, map_nsmul, Finsupp.add_apply, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, nsmul_eq_mul, b.repr_self, Finsupp.single_apply,
          Sum.inl_ne_inr, Sum.inr.injEq, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, Finset.sum_const_zero, zero_add]
      change (b.repr x (Sum.inr i) : ZMod 2) = (p i).2
      rw [hr, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj)

private lemma mod2Equiv_mk {V : Type*} [AddCommGroup V] {Λ : AddSubgroup V} {g : ℕ}
    (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (x : Λ) (i : Fin g) :
    mod2Equiv b (x : Λ ⧸ twoSub Λ) i =
      ((b.repr x (Sum.inl i) : ZMod 2), (b.repr x (Sum.inr i) : ZMod 2)) := rfl

private lemma intForm_frob_formula {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)
    (x y : Λ) :
    intForm H Λ hInt x y =
      ∑ i : Fin g, (d i : ℤ) *
        (b.repr x (Sum.inl i) * b.repr y (Sum.inr i) -
         b.repr x (Sum.inr i) * b.repr y (Sum.inl i)) := by
  let E := intForm H Λ hInt
  have hEll : ∀ i j, E (b (Sum.inl i)) (b (Sum.inl j)) = 0 := fun i j => by
    exact_mod_cast (by rw [intForm_cast]; exact hll i j :
      (E (b (Sum.inl i)) (b (Sum.inl j)) : ℝ) = 0)
  have hErr : ∀ i j, E (b (Sum.inr i)) (b (Sum.inr j)) = 0 := fun i j => by
    exact_mod_cast (by rw [intForm_cast]; exact hrr i j :
      (E (b (Sum.inr i)) (b (Sum.inr j)) : ℝ) = 0)
  have hElr : ∀ i j, E (b (Sum.inl i)) (b (Sum.inr j)) = if i = j then (d i : ℤ) else 0 := by
    intro i j
    split_ifs with h
    · have hR : (E (b (Sum.inl i)) (b (Sum.inr j)) : ℝ) = ((d i : ℤ) : ℝ) := by
        rw [intForm_cast, hlr i j, if_pos h, Int.cast_natCast]
      exact_mod_cast hR
    · exact_mod_cast (by rw [intForm_cast, hlr i j, if_neg h] :
        (E (b (Sum.inl i)) (b (Sum.inr j)) : ℝ) = 0)
  have hErl : ∀ i j, E (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then -(d i : ℤ) else 0 := by
    intro i j
    rw [intForm_skew H Λ hH hInt, hElr j i]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, Ne.symm h]
  have hx : x = ∑ s : Fin g ⊕ Fin g, b.repr x s • b s := (b.sum_repr x).symm
  have hy : y = ∑ t : Fin g ⊕ Fin g, b.repr y t • b t := (b.sum_repr y).symm
  change E x y = _
  conv_lhs => rw [hx, map_sum, LinearMap.sum_apply, Fintype.sum_sum_type]
  have hL : (∑ i : Fin g, (E (b.repr x (Sum.inl i) • b (Sum.inl i))) y) =
      ∑ i : Fin g, (d i : ℤ) * (b.repr x (Sum.inl i) * b.repr y (Sum.inr i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hy]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, Fintype.sum_sum_type]
    simp only [map_smul, smul_eq_mul, hEll, hElr, mul_zero, Finset.sum_const_zero, zero_add,
      mul_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hR : (∑ i : Fin g, (E (b.repr x (Sum.inr i) • b (Sum.inr i))) y) =
      ∑ i : Fin g, -((d i : ℤ) * (b.repr x (Sum.inr i) * b.repr y (Sum.inl i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [hy]
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, Fintype.sum_sum_type]
    simp only [map_smul, smul_eq_mul, hErr, hErl, mul_zero, Finset.sum_const_zero, add_zero,
      mul_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma isMod2Radical_iff_frob {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)
    (x : Λ) :
    IsMod2Radical H Λ x ↔
      ∀ i : Fin g, Odd (d i) →
        (b.repr x (Sum.inl i) : ZMod 2) = 0 ∧ (b.repr x (Sum.inr i) : ZMod 2) = 0 := by
  have hrad : IsMod2Radical H Λ x ↔ ∀ y : Λ, (intForm H Λ hInt x y : ZMod 2) = 0 := by
    constructor
    · intro h y
      rcases h y with ⟨k, hk⟩
      have hEqR : (intForm H Λ hInt x y : ℝ) = ((2 * k : ℤ) : ℝ) := by
        rw [intForm_cast, hk]
        push_cast
        rfl
      have hEq : intForm H Λ hInt x y = 2 * k := by exact_mod_cast hEqR
      rw [hEq, Int.cast_mul]
      have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
    · intro h y
      have hd : (2 : ℤ) ∣ intForm H Λ hInt x y :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (h y)
      rcases hd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [← intForm_cast H Λ hInt x y, hk]
      push_cast
      rfl
  rw [hrad]
  constructor
  · intro h i hi
    have h1 := h (b (Sum.inr i))
    have h2 := h (b (Sum.inl i))
    rw [intForm_frob_formula H hH hInt d b hll hrr hlr] at h1 h2
    simp only [b.repr_self, Finsupp.single_eq_of_ne (Sum.inl_ne_inr),
      Finsupp.single_eq_of_ne (Sum.inr_ne_inl), mul_zero, sub_zero, zero_sub] at h1 h2
    have h1' : ((d i : ℤ) * b.repr x (Sum.inl i) : ZMod 2) = 0 := by
      convert h1 using 2
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have h2' : (-(d i : ℤ) * b.repr x (Sum.inr i) : ZMod 2) = 0 := by
      convert h2 using 2
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji.symm]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    have hdi : (d i : ZMod 2) = 1 := (zmod2_natCast_eq_one_iff (d i)).mpr hi
    simp only [Int.cast_natCast, hdi, one_mul, neg_mul, neg_eq_zero] at h1' h2'
    exact ⟨h1', h2'⟩
  · intro h y
    rw [intForm_frob_formula H hH hInt d b hll hrr hlr, Int.cast_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : Odd (d i)
    · rcases h i hi with ⟨h1, h2⟩
      simp [h1, h2]
    · have hdi : (d i : ZMod 2) = 0 := (zmod2_natCast_eq_zero_iff (d i)).mpr hi
      simp [hdi]

private lemma card_mod2RadicalCosets {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0) :
    Nat.card (mod2RadicalCosets H Λ) =
      2 ^ (2 * (g - (Finset.univ.filter (fun i => Odd (d i))).card)) := by
  classical
  let e := mod2Equiv b
  let S : Set (Fin g → ZMod 2 × ZMod 2) :=
    {p | ∀ i : Fin g, Odd (d i) → p i = (0, 0)}
  have hmem : ∀ q : Λ ⧸ twoSub Λ, q ∈ mod2RadicalCosets H Λ ↔ e q ∈ S := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro h i hi
      have hx := (isMod2Radical_iff_frob H hH hInt d b hll hrr hlr x).mp (h x rfl) i hi
      exact Prod.ext hx.1 hx.2
    · intro h y hy
      rw [isMod2Radical_iff_frob H hH hInt d b hll hrr hlr y]
      intro i hi
      have heq : e (y : Λ ⧸ twoSub Λ) i = e (x : Λ ⧸ twoSub Λ) i := by rw [hy]
      have h0 : e (y : Λ ⧸ twoSub Λ) i = (0, 0) := heq.trans (h i hi)
      exact ⟨congr_arg Prod.fst h0, congr_arg Prod.snd h0⟩
  have eSub : (mod2RadicalCosets H Λ : Type _) ≃ S :=
    Equiv.subtypeEquiv e.toEquiv hmem
  let Ieven := {i : Fin g // ¬ Odd (d i)}
  let eEven : S ≃ (Ieven → ZMod 2 × ZMod 2) :=
    { toFun := fun p i => p.1 i.1
      invFun := fun f =>
        ⟨fun i => if hi : Odd (d i) then (0, 0) else f ⟨i, hi⟩,
         fun i hi => by simp [hi]⟩
      left_inv := fun ⟨p, hp⟩ => by
        apply Subtype.ext
        ext i
        · by_cases hi : Odd (d i)
          · simp [hi, hp i hi]
          · simp [hi]
        · by_cases hi : Odd (d i)
          · simp [hi, hp i hi]
          · simp [hi]
      right_inv := fun f => by
        ext ⟨i, hi⟩ <;> simp [hi] }
  rw [Nat.card_congr (eSub.trans eEven), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_prod, ZMod.card]
  have hcardEven : Fintype.card Ieven =
      g - (Finset.univ.filter (fun i => Odd (d i))).card := by
    rw [Fintype.card_subtype]
    have hsum := card_filter_add_not Finset.univ (fun i : Fin g => Odd (d i))
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  rw [hcardEven]
  calc (2 * 2) ^ (g - (Finset.univ.filter (fun i => Odd (d i))).card)
      = (2 ^ 2) ^ (g - (Finset.univ.filter (fun i => Odd (d i))).card) := by norm_num
    _ = 2 ^ (2 * (g - (Finset.univ.filter (fun i => Odd (d i))).card)) := by rw [← pow_mul]

/-! ### Part 5: Quadratic Refinement `q_χ` of a Symmetric Semi-Character -/

private noncomputable def quadOf {V : Type*} [AddCommGroup V] (Λ : AddSubgroup V)
    (χ : Λ → ℂ) (x : Λ) : ZMod 2 :=
  if χ x = 1 then 0 else 1

private lemma symm_chi_eq_signOf {V : Type*} [AddCommGroup V] [Module ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V} {χ : Λ → ℂ}
    (hχ : IsSymmetricSemiCharacter H Λ χ) (x : Λ) :
    χ x = signOf (quadOf Λ χ x) := by
  rcases hχ.2 x with h1 | h2
  · simp [quadOf, signOf, h1]
  · simp [quadOf, signOf, h2]

private lemma quadOf_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V} (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) (x y : Λ) :
    quadOf Λ χ (x + y) = quadOf Λ χ x + quadOf Λ χ y + (intForm H Λ hInt x y : ZMod 2) := by
  apply signOf_injective
  rw [← symm_chi_eq_signOf hχ (x + y), signOf_add, signOf_add,
    ← symm_chi_eq_signOf hχ x, ← symm_chi_eq_signOf hχ y,
    ← exp_I_pi_int, intForm_cast]
  exact hχ.1.2 x y

private lemma quadOf_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V} (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) :
    quadOf Λ χ 0 = 0 := by
  have h := quadOf_add hInt hχ 0 0
  simp only [add_zero, map_zero, Int.cast_zero] at h
  have h2 := congr_arg (fun u => u + quadOf Λ χ 0) h
  simpa [CharTwo.add_self_eq_zero] using h2.symm

private lemma quadOf_zsmul {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V}
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) (k : ℤ) (x : Λ) :
    quadOf Λ χ (k • x) = (k : ZMod 2) * quadOf Λ χ x := by
  have hneg : ∀ z : Λ, quadOf Λ χ (-z) = quadOf Λ χ z := by
    intro z
    have h := quadOf_add hInt hχ z (-z)
    rw [add_neg_cancel, quadOf_zero hInt hχ, map_neg, intForm_self H Λ hH hInt z, neg_zero,
      Int.cast_zero, add_zero] at h
    have h2 := congr_arg (fun u => u + quadOf Λ χ (-z)) h
    simpa [add_assoc, CharTwo.add_self_eq_zero] using h2
  have hnat : ∀ n : ℕ, quadOf Λ χ (n • x) = (n : ZMod 2) * quadOf Λ χ x := by
    intro n
    induction n with
    | zero => simp [quadOf_zero hInt hχ]
    | succ n ih =>
      rw [succ_nsmul, quadOf_add hInt hχ, ih, map_nsmul, LinearMap.smul_apply,
        intForm_self H Λ hH hInt x, smul_zero, Int.cast_zero, add_zero, Nat.cast_succ, add_mul,
        one_mul]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using hnat n
  · rw [neg_zsmul, hneg, Int.cast_neg, CharTwo.neg_eq]
    simpa using hnat n

private lemma quadOf_add_twoSub {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V}
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) (x y : Λ) (hy : y ∈ twoSub Λ) :
    quadOf Λ χ (x + y) = quadOf Λ χ x := by
  rcases (twoSub_mem_iff y).mp hy with ⟨z, rfl⟩
  rw [quadOf_add hInt hχ, map_add, Int.cast_add, CharTwo.add_self_eq_zero, add_zero]
  have hzz : quadOf Λ χ (z + z) = 0 := by
    have : z + z = (2 : ℤ) • z := (two_zsmul z).symm
    rw [this, quadOf_zsmul hH hInt hχ 2 z]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  rw [hzz, add_zero]

private lemma chi_eq_of_mk_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V}
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) {x y : Λ}
    (hxy : (x : Λ ⧸ twoSub Λ) = (y : Λ ⧸ twoSub Λ)) : χ x = χ y := by
  have hdiff : x - y ∈ twoSub Λ := by
    have h := QuotientAddGroup.eq.mp hxy
    have : x - y = -(-x + y) := by abel
    rw [this]
    exact (twoSub Λ).neg_mem h
  rw [symm_chi_eq_signOf hχ x, symm_chi_eq_signOf hχ y]
  have hx : x = y + (x - y) := by abel
  rw [hx, quadOf_add_twoSub hH hInt hχ y (x - y) hdiff]

private lemma quadOf_sum_isotropic {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} {Λ : AddSubgroup V}
    (hInt : IsIntegralIm H Λ)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ)
    {ι : Type*} (s : Finset ι) (f : ι → Λ)
    (hiso : ∀ i ∈ s, ∀ j ∈ s, intForm H Λ hInt (f i) (f j) = 0) :
    quadOf Λ χ (∑ i ∈ s, f i) = ∑ i ∈ s, quadOf Λ χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadOf_zero hInt hχ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadOf_add hInt hχ]
    have hE : intForm H Λ hInt (f a) (∑ i ∈ s, f i) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun i hi => hiso a (Finset.mem_insert_self _ _) i
        (Finset.mem_insert_of_mem hi)
    rw [hE, Int.cast_zero, add_zero, ih]
    intro i hi j hj
    exact hiso i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)

private def frobQuad {g : ℕ} (a c : Fin g → ZMod 2) (d : Fin g → ℕ)
    (p : Fin g → ZMod 2 × ZMod 2) : ZMod 2 :=
  ∑ i : Fin g, (a i * (p i).1 + c i * (p i).2 + (d i : ZMod 2) * (p i).1 * (p i).2)

private lemma quadOf_frob_formula {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) (x : Λ) :
    quadOf Λ χ x =
      frobQuad (fun i => quadOf Λ χ (b (Sum.inl i)))
        (fun i => quadOf Λ χ (b (Sum.inr i))) d (mod2Equiv b (x : Λ ⧸ twoSub Λ)) := by
  let x₁ : Λ := ∑ i : Fin g, b.repr x (Sum.inl i) • b (Sum.inl i)
  let x₂ : Λ := ∑ i : Fin g, b.repr x (Sum.inr i) • b (Sum.inr i)
  have hx : x = x₁ + x₂ := by
    have h := (b.sum_repr x).symm
    rwa [Fintype.sum_sum_type] at h
  have hq1 : quadOf Λ χ x₁ =
      ∑ i : Fin g, quadOf Λ χ (b (Sum.inl i)) * (b.repr x (Sum.inl i) : ZMod 2) := by
    rw [quadOf_sum_isotropic hInt hχ]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [quadOf_zsmul hH hInt hχ, mul_comm]
    · intro i _ j _
      simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      have h0 : intForm H Λ hInt (b (Sum.inl i)) (b (Sum.inl j)) = 0 := by
        exact_mod_cast (by rw [intForm_cast]; exact hll i j :
          (intForm H Λ hInt (b (Sum.inl i)) (b (Sum.inl j)) : ℝ) = 0)
      simp [h0]
  have hq2 : quadOf Λ χ x₂ =
      ∑ i : Fin g, quadOf Λ χ (b (Sum.inr i)) * (b.repr x (Sum.inr i) : ZMod 2) := by
    rw [quadOf_sum_isotropic hInt hχ]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [quadOf_zsmul hH hInt hχ, mul_comm]
    · intro i _ j _
      simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      have h0 : intForm H Λ hInt (b (Sum.inr i)) (b (Sum.inr j)) = 0 := by
        exact_mod_cast (by rw [intForm_cast]; exact hrr i j :
          (intForm H Λ hInt (b (Sum.inr i)) (b (Sum.inr j)) : ℝ) = 0)
      simp [h0]
  have hE12 : intForm H Λ hInt x₁ x₂ =
      ∑ i : Fin g, (d i : ℤ) * b.repr x (Sum.inl i) * b.repr x (Sum.inr i) := by
    rw [intForm_frob_formula H hH hInt d b hll hrr hlr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr1 : b.repr x₁ (Sum.inl i) = b.repr x (Sum.inl i) := by
      simp only [x₁, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_apply, Sum.inl.injEq, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hr2 : b.repr x₁ (Sum.inr i) = 0 := by
      simp only [x₁, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_apply, Sum.inl_ne_inr, ↓reduceIte, mul_zero,
        Finset.sum_const_zero]
    have hr3 : b.repr x₂ (Sum.inr i) = b.repr x (Sum.inr i) := by
      simp only [x₂, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        smul_eq_mul, b.repr_self, Finsupp.single_apply, Sum.inr.injEq, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hr1, hr2, hr3]
    ring
  conv_lhs => rw [hx]
  rw [quadOf_add hInt hχ, hq1, hq2, hE12, Int.cast_sum, frobQuad,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mod2Equiv_mk, Int.cast_mul, Int.cast_natCast]

private lemma single_coord_gauss_sum (a c : ZMod 2) (d : ℕ) :
    (∑ u : ZMod 2 × ZMod 2, signInt (a * u.1 + c * u.2 + (d : ZMod 2) * u.1 * u.2)) =
      if Odd d then (if a * c = 0 then (2 : ℤ) else -2)
      else (if a = 0 ∧ c = 0 then (4 : ℤ) else 0) := by
  by_cases hd : Odd d
  · have hdz : (d : ZMod 2) = 1 := (zmod2_natCast_eq_one_iff d).mpr hd
    rw [if_pos hd, hdz]
    fin_cases a <;> fin_cases c <;> decide
  · have hdz : (d : ZMod 2) = 0 := (zmod2_natCast_eq_zero_iff d).mpr hd
    rw [if_neg hd, hdz]
    fin_cases a <;> fin_cases c <;> decide

private lemma frobQuad_gauss_sum {g : ℕ} (a c : Fin g → ZMod 2) (d : Fin g → ℕ) :
    let r := (Finset.univ.filter (fun i => Odd (d i))).card
    let arf := ∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a i * c i
    (∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p)) =
      if ∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0 then
        signInt arf * (2 : ℤ) ^ (2 * g - r)
      else 0 := by
  classical
  dsimp only
  have hfact :
      (∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p)) =
      ∏ i : Fin g, ∑ u : ZMod 2 × ZMod 2,
        signInt (a i * u.1 + c i * u.2 + (d i : ZMod 2) * u.1 * u.2) := by
    have h1 : ∀ p : Fin g → ZMod 2 × ZMod 2,
        signInt (frobQuad a c d p) =
          ∏ i : Fin g, signInt (a i * (p i).1 + c i * (p i).2 +
            (d i : ZMod 2) * (p i).1 * (p i).2) :=
      fun p => signInt_sum Finset.univ _
    simp_rw [h1]
    exact (Fintype.prod_sum (fun (i : Fin g) (u : ZMod 2 × ZMod 2) =>
      signInt (a i * u.1 + c i * u.2 + (d i : ZMod 2) * u.1 * u.2))).symm
  rw [hfact]
  simp_rw [single_coord_gauss_sum]
  by_cases hrad : ∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0
  · rw [if_pos hrad]
    let Sodd := Finset.univ.filter (fun i : Fin g => Odd (d i))
    let Seven := Finset.univ.filter (fun i : Fin g => ¬ Odd (d i))
    have hsplit : (∏ i : Fin g,
        if Odd (d i) then (if a i * c i = 0 then (2 : ℤ) else -2)
        else (if a i = 0 ∧ c i = 0 then (4 : ℤ) else 0)) =
        (∏ i ∈ Sodd, (if a i * c i = 0 then (2 : ℤ) else -2)) *
        (∏ i ∈ Seven, (4 : ℤ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin g => Odd (d i))]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        simp [(Finset.mem_filter.mp hi).2]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hni := (Finset.mem_filter.mp hi).2
        simp [hni, hrad i hni]
    rw [hsplit]
    have hodd_prod :
        (∏ i ∈ Sodd, (if a i * c i = 0 then (2 : ℤ) else -2)) =
          signInt (∑ i ∈ Sodd, a i * c i) * (2 : ℤ) ^ Sodd.card := by
      rw [signInt_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : a i * c i = 0 <;> simp [signInt, h]
    rw [hodd_prod, Finset.prod_const]
    have hcard_sum : Sodd.card + Seven.card = g := by
      simpa [Sodd, Seven] using card_filter_add_not Finset.univ (fun i : Fin g => Odd (d i))
    have hpow : (2 : ℤ) ^ Sodd.card * (4 : ℤ) ^ Seven.card = (2 : ℤ) ^ (2 * g - Sodd.card) := by
      have h4 : (4 : ℤ) ^ Seven.card = (2 : ℤ) ^ (2 * Seven.card) := by
        rw [pow_mul]
        norm_num
      rw [h4, ← pow_add]
      congr 1
      omega
    rw [mul_assoc, hpow]
  · rw [if_neg hrad]
    push Not at hrad
    rcases hrad with ⟨i, hni, hbad⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hnot : ¬ (a i = 0 ∧ c i = 0) := by
      intro ⟨h1, h2⟩
      exact hbad h1 h2
    simp [hni, hnot]

private lemma coset_counts_frob {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) :
    let a := fun i => quadOf Λ χ (b (Sum.inl i))
    let c := fun i => quadOf Λ χ (b (Sum.inr i))
    (evenCosetCount Λ χ : ℤ) + (oddCosetCount Λ χ : ℤ) = (2 : ℤ) ^ (2 * g) ∧
    (evenCosetCount Λ χ : ℤ) - (oddCosetCount Λ χ : ℤ) =
      ∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p) := by
  classical
  dsimp only
  let a := fun i => quadOf Λ χ (b (Sum.inl i))
  let c := fun i => quadOf Λ χ (b (Sum.inr i))
  let e := mod2Equiv b
  have heven_iff : ∀ q : Λ ⧸ twoSub Λ,
      (∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = 1) ↔ frobQuad a c d (e q) = 0 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro h
      have h1 := h x rfl
      have hq : quadOf Λ χ x = 0 := by simp [quadOf, h1]
      rwa [quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x] at hq
    · intro h y hy
      rw [chi_eq_of_mk_eq hH hInt hχ hy, symm_chi_eq_signOf hχ x,
        quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x, h, signOf_zero]
  have hodd_iff : ∀ q : Λ ⧸ twoSub Λ,
      (∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = -1) ↔ frobQuad a c d (e q) = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    constructor
    · intro h
      have h1 := h x rfl
      have hq : quadOf Λ χ x = 1 := by
        simp only [quadOf, h1]
        have : (-1 : ℂ) ≠ 1 := by norm_num
        simp [this]
      rwa [quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x] at hq
    · intro h y hy
      rw [chi_eq_of_mk_eq hH hInt hχ hy, symm_chi_eq_signOf hχ x,
        quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x, h, signOf_one]
  have heven : evenCosetCount Λ χ =
      (Finset.univ.filter (fun p : Fin g → ZMod 2 × ZMod 2 => frobQuad a c d p = 0)).card := by
    let eqv : {q : Λ ⧸ twoSub Λ // ∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = 1} ≃
        {p : Fin g → ZMod 2 × ZMod 2 // frobQuad a c d p = 0} :=
      Equiv.subtypeEquiv e.toEquiv heven_iff
    rw [evenCosetCount, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hodd : oddCosetCount Λ χ =
      (Finset.univ.filter (fun p : Fin g → ZMod 2 × ZMod 2 => frobQuad a c d p = 1)).card := by
    let eqv : {q : Λ ⧸ twoSub Λ // ∀ x : Λ, (x : Λ ⧸ twoSub Λ) = q → χ x = -1} ≃
        {p : Fin g → ZMod 2 × ZMod 2 // frobQuad a c d p = 1} :=
      Equiv.subtypeEquiv e.toEquiv hodd_iff
    rw [oddCosetCount, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hne0_eq1 : ∀ u : ZMod 2, u ≠ 0 ↔ u = 1 := fun u => by
    rcases zmod2_eq u with rfl | rfl <;> decide
  have hpart := card_filter_add_not Finset.univ
    (fun p : Fin g → ZMod 2 × ZMod 2 => frobQuad a c d p = 0)
  have hcard_univ : (Finset.univ : Finset (Fin g → ZMod 2 × ZMod 2)).card = 2 ^ (2 * g) := by
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    calc (2 * 2) ^ g = (2 ^ 2) ^ g := by norm_num
      _ = 2 ^ (2 * g) := by rw [← pow_mul]
  have hodd' : (Finset.univ.filter (fun p : Fin g → ZMod 2 × ZMod 2 => frobQuad a c d p = 1)) =
      Finset.univ.filter (fun p : Fin g → ZMod 2 × ZMod 2 => ¬ frobQuad a c d p = 0) := by
    ext p
    simp [hne0_eq1]
  constructor
  · rw [heven, hodd, hodd']
    exact_mod_cast (hpart.trans hcard_univ)
  · rw [heven, hodd, hodd']
    have hsum :
        (∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p)) =
        (∑ p ∈ Finset.univ.filter (fun p => frobQuad a c d p = 0), (1 : ℤ)) +
        (∑ p ∈ Finset.univ.filter (fun p => ¬ frobQuad a c d p = 0), (-1 : ℤ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => frobQuad a c d p = 0)]
      congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp [signInt, (Finset.mem_filter.mp hp).2]
      · refine Finset.sum_congr rfl fun p hp => ?_
        simp [signInt, (Finset.mem_filter.mp hp).2]
    rw [hsum, Finset.sum_const, Finset.sum_const]
    simp
    ring

/-! ### Part 6: Necessity (`HasCharZero → oddCosetCount < evenCosetCount`) -/

private lemma sum_sign_hom_nonneg {A : Type*} [AddCommGroup A] [Fintype A]
    (f : A → ZMod 2) (hf : ∀ x y, f (x + y) = f x + f y) :
    0 ≤ ∑ x : A, signInt (f x) := by
  by_cases hall : ∀ x : A, f x = 0
  · simp [hall, signInt]
  · push Not at hall
    rcases hall with ⟨b, hb⟩
    have hb1 : f b = 1 := by
      rcases zmod2_eq (f b) with h | h
      · exact absurd h hb
      · exact h
    have hshift : (∑ x : A, signInt (f x)) = ∑ x : A, signInt (f (x + b)) :=
      (Fintype.sum_equiv (Equiv.addRight b) _ _ (fun _ => rfl)).symm
    have hneg : (∑ x : A, signInt (f (x + b))) = -(∑ x : A, signInt (f x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hf x b, hb1, signInt_add]
      simp [signInt]
    linarith

private lemma hasCharZero_imp_pos_gauss {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ)
    (hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0)
    (hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0)
    (hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
      if i = j then (d i : ℝ) else 0)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) (hcz : HasCharZero H Λ χ) :
    oddCosetCount Λ χ < evenCosetCount Λ χ := by
  classical
  rcases hcz with ⟨Λ₁, Λ₂, ⟨hCompl, _, _⟩, hchi0⟩
  have hfinQ : Finite (Λ ⧸ twoSub Λ) := Finite.of_equiv _ (mod2Equiv b).symm.toEquiv
  let _ : Fintype (Λ ⧸ twoSub Λ) := Fintype.ofFinite _
  -- Decompose `Λ ≃+ Λ₁ × Λ₂` via `IsCompl Λ₁ Λ₂`
  let addMap : Λ₁ × Λ₂ →+ Λ :=
    { toFun := fun p => p.1.1 + p.2.1
      map_zero' := by simp
      map_add' := fun p q => by simp; abel }
  have hAddInj : Function.Injective addMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ h
    change x₁ + x₂ = 0 at h
    have hx12 : x₁ = -x₂ := eq_neg_of_add_eq_zero_left h
    have hmem : x₁ ∈ Λ₁ ⊓ Λ₂ := ⟨hx₁, hx12 ▸ Λ₂.neg_mem hx₂⟩
    rw [hCompl.inf_eq_bot, AddSubgroup.mem_bot] at hmem
    have hx₂0 : x₂ = 0 := by rw [hmem] at h; simpa using h
    exact Prod.ext (Subtype.ext hmem) (Subtype.ext hx₂0)
  have hAddSurj : Function.Surjective addMap := by
    intro x
    have hx : x ∈ Λ₁ ⊔ Λ₂ := by rw [hCompl.sup_eq_top]; trivial
    rcases AddSubgroup.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
    exact ⟨(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hsum⟩
  let eSplit : Λ₁ × Λ₂ ≃+ Λ := AddEquiv.ofBijective addMap ⟨hAddInj, hAddSurj⟩
  let two₁ : AddSubgroup Λ₁ := AddSubgroup.map (AddMonoidHom.id Λ₁ + AddMonoidHom.id Λ₁) ⊤
  let two₂ : AddSubgroup Λ₂ := AddSubgroup.map (AddMonoidHom.id Λ₂ + AddMonoidHom.id Λ₂) ⊤
  let proj : Λ →+ (Λ₁ ⧸ two₁) × (Λ₂ ⧸ two₂) :=
    { toFun := fun x => ((eSplit.symm x).1, (eSplit.symm x).2)
      map_zero' := by simp
      map_add' := fun x y => by simp [map_add] }
  have hproj_ker : proj.ker = twoSub Λ := by
    ext x
    rw [AddMonoidHom.mem_ker, twoSub_mem_iff]
    constructor
    · intro h
      have h1 : (eSplit.symm x).1 ∈ two₁ :=
        (QuotientAddGroup.eq_zero_iff _).mp (congr_arg Prod.fst h)
      have h2 : (eSplit.symm x).2 ∈ two₂ :=
        (QuotientAddGroup.eq_zero_iff _).mp (congr_arg Prod.snd h)
      simp only [two₁, two₂, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
        AddMonoidHom.add_apply, AddMonoidHom.id_apply] at h1 h2
      rcases h1 with ⟨y₁, hy₁⟩
      rcases h2 with ⟨y₂, hy₂⟩
      refine ⟨eSplit (y₁, y₂), ?_⟩
      have : eSplit.symm x = (y₁, y₂) + (y₁, y₂) := Prod.ext hy₁.symm hy₂.symm
      rw [← eSplit.apply_symm_apply x, this, map_add]
    · rintro ⟨y, rfl⟩
      change ((((eSplit.symm (y + y)).1 : Λ₁) : Λ₁ ⧸ two₁),
        (((eSplit.symm (y + y)).2 : Λ₂) : Λ₂ ⧸ two₂)) = (0, 0)
      rw [map_add]
      apply Prod.ext
      · rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨(eSplit.symm y).1, trivial, rfl⟩
      · rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨(eSplit.symm y).2, trivial, rfl⟩
  have hproj_surj : Function.Surjective proj := by
    rintro ⟨q₁, q₂⟩
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    refine ⟨eSplit (x₁, x₂), ?_⟩
    simp [proj]
  let eQ : (Λ ⧸ twoSub Λ) ≃+ (Λ₁ ⧸ two₁) × (Λ₂ ⧸ two₂) :=
    (QuotientAddGroup.quotientAddEquivOfEq hproj_ker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective proj hproj_surj)
  have hfinProd : Finite ((Λ₁ ⧸ two₁) × (Λ₂ ⧸ two₂)) := Finite.of_equiv _ eQ.toEquiv
  have hfin1 : Finite (Λ₁ ⧸ two₁) := Finite.of_injective (fun a => (a, (0 : Λ₂ ⧸ two₂)))
    (fun _ _ h => congr_arg Prod.fst h)
  have hfin2 : Finite (Λ₂ ⧸ two₂) := Finite.of_injective (fun b => ((0 : Λ₁ ⧸ two₁), b))
    (fun _ _ h => congr_arg Prod.snd h)
  let _ : Fintype (Λ₁ ⧸ two₁) := Fintype.ofFinite _
  let _ : Fintype (Λ₂ ⧸ two₂) := Fintype.ofFinite _
  -- Evaluate `quadOf Λ χ (x₁ + x₂) = (intForm x₁ x₂ : ZMod 2)`
  have hq0 : ∀ (x₁ : Λ₁) (x₂ : Λ₂),
      quadOf Λ χ (x₁.1 + x₂.1) = (intForm H Λ hInt x₁.1 x₂.1 : ZMod 2) := by
    intro x₁ x₂
    apply signOf_injective
    rw [← symm_chi_eq_signOf hχ, hchi0 x₁ x₂, ← intForm_cast H Λ hInt x₁.1 x₂.1, exp_I_pi_int]
  -- Define the mod-2 pairing `B : (Λ₁/2Λ₁) → (Λ₂/2Λ₂) → ZMod 2`
  let B : (Λ₁ ⧸ two₁) → (Λ₂ ⧸ two₂) → ZMod 2 :=
    fun q₁ q₂ => (intForm H Λ hInt q₁.out.1 q₂.out.1 : ZMod 2)
  have hB_mk : ∀ (x₁ : Λ₁) (x₂ : Λ₂),
      B (x₁ : Λ₁ ⧸ two₁) (x₂ : Λ₂ ⧸ two₂) = (intForm H Λ hInt x₁.1 x₂.1 : ZMod 2) := by
    intro x₁ x₂
    have h1 : (QuotientAddGroup.mk x₁ : Λ₁ ⧸ two₁).out - x₁ ∈ two₁ := by
      have h : ((QuotientAddGroup.mk x₁ : Λ₁ ⧸ two₁).out : Λ₁ ⧸ two₁) = (x₁ : Λ₁ ⧸ two₁) :=
        QuotientAddGroup.out_eq' _
      have hm := QuotientAddGroup.eq.mp h
      have hsub : (QuotientAddGroup.mk x₁ : Λ₁ ⧸ two₁).out - x₁ =
          -(-(QuotientAddGroup.mk x₁ : Λ₁ ⧸ two₁).out + x₁) := by abel
      rw [hsub]
      exact two₁.neg_mem hm
    have h2 : (QuotientAddGroup.mk x₂ : Λ₂ ⧸ two₂).out - x₂ ∈ two₂ := by
      have h : ((QuotientAddGroup.mk x₂ : Λ₂ ⧸ two₂).out : Λ₂ ⧸ two₂) = (x₂ : Λ₂ ⧸ two₂) :=
        QuotientAddGroup.out_eq' _
      have hm := QuotientAddGroup.eq.mp h
      have hsub : (QuotientAddGroup.mk x₂ : Λ₂ ⧸ two₂).out - x₂ =
          -(-(QuotientAddGroup.mk x₂ : Λ₂ ⧸ two₂).out + x₂) := by abel
      rw [hsub]
      exact two₂.neg_mem hm
    simp only [two₁, two₂, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and,
      AddMonoidHom.add_apply, AddMonoidHom.id_apply] at h1 h2
    rcases h1 with ⟨y₁, hy₁⟩
    rcases h2 with ⟨y₂, hy₂⟩
    have hx₁ : ((x₁ : Λ₁ ⧸ two₁).out : Λ₁) = x₁ + (y₁ + y₁) := by
      have := eq_add_of_sub_eq hy₁.symm; simpa [add_comm] using this
    have hx₂ : ((x₂ : Λ₂ ⧸ two₂).out : Λ₂) = x₂ + (y₂ + y₂) := by
      have := eq_add_of_sub_eq hy₂.symm; simpa [add_comm] using this
    change (intForm H Λ hInt _ _ : ZMod 2) = _
    rw [hx₁, hx₂]
    simp only [AddSubgroup.coe_add, map_add, LinearMap.add_apply, Int.cast_add,
      CharTwo.add_self_eq_zero, add_zero]
  have hB_add : ∀ q₁ q₂ q₂', B q₁ (q₂ + q₂') = B q₁ q₂ + B q₁ q₂' := by
    intro q₁ q₂ q₂'
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    obtain ⟨x₂', rfl⟩ := QuotientAddGroup.mk_surjective q₂'
    rw [← QuotientAddGroup.mk_add, hB_mk, hB_mk, hB_mk]
    simp
  have hB_zero : ∀ q₂, B 0 q₂ = 0 := by
    intro q₂
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    change B ((0 : Λ₁) : Λ₁ ⧸ two₁) (x₂ : Λ₂ ⧸ two₂) = 0
    rw [hB_mk]
    simp
  -- Compare the Gauss sum `G` across `eQ` and `mod2Equiv b`
  let a := fun i => quadOf Λ χ (b (Sum.inl i))
  let c := fun i => quadOf Λ χ (b (Sum.inr i))
  have hG_eq :
      (∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p)) =
      ∑ p : (Λ₁ ⧸ two₁) × (Λ₂ ⧸ two₂), signInt (B p.1 p.2) := by
    let eqv := ((mod2Equiv b).symm.trans eQ).toEquiv
    refine Fintype.sum_equiv eqv _ _ fun p => ?_
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective ((mod2Equiv b).symm p)
    have hp : p = mod2Equiv b (x : Λ ⧸ twoSub Λ) := by
      rw [hx, AddEquiv.apply_symm_apply]
    have hq_lhs : frobQuad a c d p = quadOf Λ χ x := by
      rw [hp, ← quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x]
    have hx_split : x = (eSplit.symm x).1.1 + (eSplit.symm x).2.1 :=
      (eSplit.apply_symm_apply x).symm
    have heQ_apply : eqv p =
        (((eSplit.symm x).1 : Λ₁ ⧸ two₁), ((eSplit.symm x).2 : Λ₂ ⧸ two₂)) := by
      change eQ ((mod2Equiv b).symm p) = _
      rw [← hx]
      rfl
    rw [hq_lhs, heQ_apply, hB_mk]
    conv_lhs => rw [hx_split, hq0]
  have hG_pos : 0 < ∑ p : (Λ₁ ⧸ two₁) × (Λ₂ ⧸ two₂), signInt (B p.1 p.2) := by
    rw [Fintype.sum_prod_type]
    have hnonneg : ∀ q₁ : Λ₁ ⧸ two₁, 0 ≤ ∑ q₂ : Λ₂ ⧸ two₂, signInt (B q₁ q₂) :=
      fun q₁ => sum_sign_hom_nonneg (B q₁) (hB_add q₁)
    have h0pos : 0 < ∑ q₂ : Λ₂ ⧸ two₂, signInt (B 0 q₂) := by
      simp only [hB_zero, signInt, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Nat.cast_pos]
      exact Fintype.card_pos_iff.mpr ⟨0⟩
    have hle : (∑ q₂ : Λ₂ ⧸ two₂, signInt (B 0 q₂)) ≤
        ∑ q₁ : Λ₁ ⧸ two₁, ∑ q₂ : Λ₂ ⧸ two₂, signInt (B q₁ q₂) :=
      Finset.single_le_sum (fun q₁ _ => hnonneg q₁) (Finset.mem_univ 0)
    linarith
  have hsub := (coset_counts_frob H hH hInt d b hll hrr hlr hχ).2
  rw [hG_eq] at hsub
  omega

/-! ### Part 7: Sufficiency via Explicit Unimodular Frobenius Basis Transformations -/

private structure FrobBasis {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (g : ℕ) (Λ : AddSubgroup V) (d : Fin g → ℕ) where
  b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ
  hll : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inl j)).1).im = 0
  hrr : ∀ i j, (H (b (Sum.inr i)).1 (b (Sum.inr j)).1).im = 0
  hlr : ∀ i j, (H (b (Sum.inl i)).1 (b (Sum.inr j)).1).im =
    if i = j then (d i : ℝ) else 0

private lemma frobBasis_all_zero_charZero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (fb : FrobBasis H g Λ d)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ)
    (h0 : ∀ i : Fin g, quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧
      quadOf Λ χ (fb.b (Sum.inr i)) = 0) :
    HasCharZero H Λ χ := by
  let S₁ : Submodule ℤ Λ := Submodule.span ℤ (Set.range (fun i : Fin g => fb.b (Sum.inl i)))
  let S₂ : Submodule ℤ Λ := Submodule.span ℤ (Set.range (fun i : Fin g => fb.b (Sum.inr i)))
  let Λ₁ : AddSubgroup Λ := S₁.toAddSubgroup
  let Λ₂ : AddSubgroup Λ := S₂.toAddSubgroup
  have hmem₁ : ∀ x : Λ, x ∈ Λ₁ ↔ ∀ i : Fin g, fb.b.repr x (Sum.inr i) = 0 := by
    intro x
    constructor
    · intro hx
      change x ∈ S₁ at hx
      refine Submodule.span_induction
        (p := fun y _ => ∀ i, fb.b.repr y (Sum.inr i) = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩ i
        simp [fb.b.repr_self]
      · intro i; simp
      · intro y z _ _ hy hz i; simp [hy i, hz i]
      · intro r y _ hy i; simp [hy i]
    · intro h
      have hx : x = ∑ i : Fin g, fb.b.repr x (Sum.inl i) • fb.b (Sum.inl i) := by
        have hsum := (fb.b.sum_repr x).symm
        rw [Fintype.sum_sum_type] at hsum
        have hzero : (∑ i : Fin g, fb.b.repr x (Sum.inr i) • fb.b (Sum.inr i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]
        simpa [hzero] using hsum
      change x ∈ S₁
      rw [hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmem₂ : ∀ x : Λ, x ∈ Λ₂ ↔ ∀ i : Fin g, fb.b.repr x (Sum.inl i) = 0 := by
    intro x
    constructor
    · intro hx
      change x ∈ S₂ at hx
      refine Submodule.span_induction
        (p := fun y _ => ∀ i, fb.b.repr y (Sum.inl i) = 0) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩ i
        simp [fb.b.repr_self]
      · intro i; simp
      · intro y z _ _ hy hz i; simp [hy i, hz i]
      · intro r y _ hy i; simp [hy i]
    · intro h
      have hx : x = ∑ i : Fin g, fb.b.repr x (Sum.inr i) • fb.b (Sum.inr i) := by
        have hsum := (fb.b.sum_repr x).symm
        rw [Fintype.sum_sum_type] at hsum
        have hzero : (∑ i : Fin g, fb.b.repr x (Sum.inl i) • fb.b (Sum.inl i)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul]
        simpa [hzero] using hsum
      change x ∈ S₂
      rw [hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨Λ₁, Λ₂, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [disjoint_iff, AddSubgroup.eq_bot_iff_forall]
    intro x hx
    have h1 := (hmem₁ x).mp hx.1
    have h2 := (hmem₂ x).mp hx.2
    apply fb.b.repr.injective
    ext s
    rcases s with i | i
    · simpa using h2 i
    · simpa using h1 i
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let x₁ : Λ := ∑ i : Fin g, fb.b.repr x (Sum.inl i) • fb.b (Sum.inl i)
    let x₂ : Λ := ∑ i : Fin g, fb.b.repr x (Sum.inr i) • fb.b (Sum.inr i)
    have hx₁ : x₁ ∈ Λ₁ := (hmem₁ x₁).mpr fun i => by simp [x₁, map_sum, fb.b.repr_self]
    have hx₂ : x₂ ∈ Λ₂ := (hmem₂ x₂).mpr fun i => by simp [x₂, map_sum, fb.b.repr_self]
    have hsum : x₁ + x₂ = x := by
      have h := fb.b.sum_repr x
      rwa [Fintype.sum_sum_type] at h
    exact AddSubgroup.mem_sup.mpr ⟨x₁, hx₁, x₂, hx₂, hsum⟩
  · intro x hx y hy
    rw [← intForm_cast H Λ hInt x y, intForm_frob_formula H hH hInt d fb.b fb.hll fb.hrr fb.hlr]
    have hx' := (hmem₁ x).mp hx
    have hy' := (hmem₁ y).mp hy
    simp [hx', hy']
  · intro x hx y hy
    rw [← intForm_cast H Λ hInt x y, intForm_frob_formula H hH hInt d fb.b fb.hll fb.hrr fb.hlr]
    have hx' := (hmem₂ x).mp hx
    have hy' := (hmem₂ y).mp hy
    simp [hx', hy']
  · intro x₁ x₂
    rw [symm_chi_eq_signOf hχ, quadOf_frob_formula H hH hInt d fb.b fb.hll fb.hrr fb.hlr hχ,
      ← intForm_cast H Λ hInt x₁.1 x₂.1, exp_I_pi_int,
      intForm_frob_formula H hH hInt d fb.b fb.hll fb.hrr fb.hlr]
    congr 1
    have h1 := (hmem₁ x₁.1).mp x₁.2
    have h2 := (hmem₂ x₂.1).mp x₂.2
    simp only [frobQuad, mod2Equiv_mk, map_add, Finsupp.coe_add, Pi.add_apply, h1, h2,
      add_zero, zero_add, mul_zero, sub_zero, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(h0 i).1, (h0 i).2]
    ring

/-- Move 1 on a single index `i`: `e_i ↦ e_i + f_i`, `f_i ↦ f_i`. -/
private noncomputable def frobMove1 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (d : Fin g → ℕ) (fb : FrobBasis H g Λ d) (k : Fin g) :
    FrobBasis H g Λ d := by
  let T : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => if i = k then fb.b (Sum.inl k) + fb.b (Sum.inr k) else fb.b (Sum.inl i)
      | Sum.inr i => fb.b (Sum.inr i)
  let Tinv : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => if i = k then fb.b (Sum.inl k) - fb.b (Sum.inr k) else fb.b (Sum.inl i)
      | Sum.inr i => fb.b (Sum.inr i)
  have hLT : Tinv.comp T = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · by_cases hi : i = k
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_add]
        abel
      · simp [T, Tinv, hi]
    · simp [T, Tinv]
  have hRT : T.comp Tinv = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · by_cases hi : i = k
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_sub]
        abel
      · simp [T, Tinv, hi]
    · simp [T, Tinv]
  let eT : Λ ≃ₗ[ℤ] Λ := LinearEquiv.ofLinearMap T Tinv hRT hLT
  let b' := fb.b.map eT
  have hbL : ∀ i, b' (Sum.inl i) =
      if i = k then fb.b (Sum.inl k) + fb.b (Sum.inr k) else fb.b (Sum.inl i) := by
    intro i; change T (fb.b (Sum.inl i)) = _; simp [T]
  have hbR : ∀ i, b' (Sum.inr i) = fb.b (Sum.inr i) := by
    intro i; change T (fb.b (Sum.inr i)) = _; simp [T]
  refine ⟨b', ?_, ?_, ?_⟩
  · intro i j
    rw [hbL i, hbL j]
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [if_pos hi, if_pos hj]
      simp only [AddSubgroup.coe_add, im_H_add_left, im_H_add_right,
        fb.hll, fb.hrr, fb.hlr, im_H_skew H hH (fb.b (Sum.inl k)).1 (fb.b (Sum.inr k)).1]
      ring
    · rw [if_pos hi, if_neg hj]
      simp only [AddSubgroup.coe_add, im_H_add_left, fb.hll,
        im_H_skew H hH (fb.b (Sum.inl j)).1 (fb.b (Sum.inr k)).1, fb.hlr, hj, ↓reduceIte]
      ring
    · rw [if_neg hi, if_pos hj]
      simp only [AddSubgroup.coe_add, im_H_add_right, fb.hll, fb.hlr, hi, ↓reduceIte]
      ring
    · rw [if_neg hi, if_neg hj]
      exact fb.hll i j
  · intro i j
    rw [hbR i, hbR j]
    exact fb.hrr i j
  · intro i j
    rw [hbL i, hbR j]
    by_cases hi : i = k
    · subst hi
      simp only [↓reduceIte, AddSubgroup.coe_add, im_H_add_left, fb.hlr, fb.hrr, add_zero]
    · simp [hi, fb.hlr]

/-- Move 2 on a single index `i`: `e_i ↦ e_i`, `f_i ↦ f_i + e_i`. -/
private noncomputable def frobMove2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (d : Fin g → ℕ) (fb : FrobBasis H g Λ d) (k : Fin g) :
    FrobBasis H g Λ d := by
  let T : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => fb.b (Sum.inl i)
      | Sum.inr i => if i = k then fb.b (Sum.inr k) + fb.b (Sum.inl k) else fb.b (Sum.inr i)
  let Tinv : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => fb.b (Sum.inl i)
      | Sum.inr i => if i = k then fb.b (Sum.inr k) - fb.b (Sum.inl k) else fb.b (Sum.inr i)
  have hLT : Tinv.comp T = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · simp [T, Tinv]
    · by_cases hi : i = k
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_add]
        abel
      · simp [T, Tinv, hi]
  have hRT : T.comp Tinv = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · simp [T, Tinv]
    · by_cases hi : i = k
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_sub]
        abel
      · simp [T, Tinv, hi]
  let eT : Λ ≃ₗ[ℤ] Λ := LinearEquiv.ofLinearMap T Tinv hRT hLT
  let b' := fb.b.map eT
  have hbL : ∀ i, b' (Sum.inl i) = fb.b (Sum.inl i) := by
    intro i; change T (fb.b (Sum.inl i)) = _; simp [T]
  have hbR : ∀ i, b' (Sum.inr i) =
      if i = k then fb.b (Sum.inr k) + fb.b (Sum.inl k) else fb.b (Sum.inr i) := by
    intro i; change T (fb.b (Sum.inr i)) = _; simp [T]
  refine ⟨b', ?_, ?_, ?_⟩
  · intro i j
    rw [hbL i, hbL j]
    exact fb.hll i j
  · intro i j
    rw [hbR i, hbR j]
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [if_pos hi, if_pos hj]
      simp only [AddSubgroup.coe_add, im_H_add_left, im_H_add_right,
        fb.hll, fb.hrr, fb.hlr, im_H_skew H hH (fb.b (Sum.inl k)).1 (fb.b (Sum.inr k)).1]
      ring
    · rw [if_pos hi, if_neg hj]
      simp only [AddSubgroup.coe_add, im_H_add_left, fb.hrr, fb.hlr, Ne.symm hj, ↓reduceIte]
      ring
    · rw [if_neg hi, if_pos hj]
      simp only [AddSubgroup.coe_add, im_H_add_right, fb.hrr,
        im_H_skew H hH (fb.b (Sum.inl k)).1 (fb.b (Sum.inr i)).1, fb.hlr, Ne.symm hi, ↓reduceIte]
      ring
    · rw [if_neg hi, if_neg hj]
      exact fb.hrr i j
  · intro i j
    rw [hbL i, hbR j]
    by_cases hj : j = k
    · subst hj
      simp only [↓reduceIte, AddSubgroup.coe_add, im_H_add_right, fb.hlr, fb.hll, add_zero]
    · simp [hj, fb.hlr]

/-- Pair move on `k₁ < k₂` with `d k₂ = d k₁ * m`: `e_{k₁} ↦ e_{k₁} + e_{k₂}`,
`f_{k₂} ↦ f_{k₂} - m • f_{k₁}`. -/
private noncomputable def frobPairMove {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (d : Fin g → ℕ) (fb : FrobBasis H g Λ d)
    (k₁ k₂ : Fin g) (hne : k₁ ≠ k₂) (m : ℕ) (hm : d k₂ = d k₁ * m) :
    FrobBasis H g Λ d := by
  let T : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => if i = k₁ then fb.b (Sum.inl k₁) + fb.b (Sum.inl k₂) else fb.b (Sum.inl i)
      | Sum.inr i => if i = k₂ then fb.b (Sum.inr k₂) - (m : ℤ) • fb.b (Sum.inr k₁)
                     else fb.b (Sum.inr i)
  let Tinv : Λ →ₗ[ℤ] Λ :=
    fb.b.constr ℤ fun s => match s with
      | Sum.inl i => if i = k₁ then fb.b (Sum.inl k₁) - fb.b (Sum.inl k₂) else fb.b (Sum.inl i)
      | Sum.inr i => if i = k₂ then fb.b (Sum.inr k₂) + (m : ℤ) • fb.b (Sum.inr k₁)
                     else fb.b (Sum.inr i)
  have hLT : Tinv.comp T = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · by_cases hi : i = k₁
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_add, Ne.symm hne]
        abel
      · simp [T, Tinv, hi]
    · by_cases hi : i = k₂
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_sub, map_smul, hne]
        abel
      · simp [T, Tinv, hi]
  have hRT : T.comp Tinv = LinearMap.id := by
    apply fb.b.ext
    rintro (i | i)
    · by_cases hi : i = k₁
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_sub, Ne.symm hne]
        abel
      · simp [T, Tinv, hi]
    · by_cases hi : i = k₂
      · subst hi
        simp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv, Module.Basis.constr_basis,
          ↓reduceIte, map_add, map_smul, hne]
        abel
      · simp [T, Tinv, hi]
  let eT : Λ ≃ₗ[ℤ] Λ := LinearEquiv.ofLinearMap T Tinv hRT hLT
  let b' := fb.b.map eT
  have hbL : ∀ i, b' (Sum.inl i) =
      if i = k₁ then fb.b (Sum.inl k₁) + fb.b (Sum.inl k₂) else fb.b (Sum.inl i) := by
    intro i; change T (fb.b (Sum.inl i)) = _; simp [T]
  have hbR : ∀ i, b' (Sum.inr i) =
      if i = k₂ then fb.b (Sum.inr k₂) - (m : ℤ) • fb.b (Sum.inr k₁)
      else fb.b (Sum.inr i) := by
    intro i; change T (fb.b (Sum.inr i)) = _; simp [T]
  have hsub_r : ∀ (v : V) (x y : Λ),
      (H v (x - (m : ℤ) • y).1).im = (H v x.1).im - (m : ℝ) * (H v y.1).im := by
    intro v x y
    have hcoe : (x - (m : ℤ) • y).1 = x.1 + (-(m : ℝ)) • y.1 := by
      change x.1 - (m : ℤ) • y.1 = x.1 + (-(m : ℝ)) • y.1
      rw [sub_eq_add_neg, ← Int.cast_smul_eq_zsmul ℝ (m : ℤ) y.1, neg_smul]
      simp
    rw [hcoe, im_H_add_right, im_H_smul_right]
    ring
  have hsub_l : ∀ (x y : Λ) (w : V),
      (H (x - (m : ℤ) • y).1 w).im = (H x.1 w).im - (m : ℝ) * (H y.1 w).im := by
    intro x y w
    have hcoe : (x - (m : ℤ) • y).1 = x.1 + (-(m : ℝ)) • y.1 := by
      change x.1 - (m : ℤ) • y.1 = x.1 + (-(m : ℝ)) • y.1
      rw [sub_eq_add_neg, ← Int.cast_smul_eq_zsmul ℝ (m : ℤ) y.1, neg_smul]
      simp
    rw [hcoe, im_H_add_left, im_H_smul_left]
    ring
  refine ⟨b', ?_, ?_, ?_⟩
  · intro i j
    rw [hbL i, hbL j]
    by_cases hi : i = k₁ <;> by_cases hj : j = k₁
    · simp [hi, hj, fb.hll]
    · simp [hi, hj, fb.hll]
    · simp [hi, hj, fb.hll]
    · simp [hi, hj, fb.hll]
  · intro i j
    rw [hbR i, hbR j]
    by_cases hi : i = k₂ <;> by_cases hj : j = k₂
    · rw [if_pos hi, if_pos hj, hsub_l, hsub_r, hsub_r, fb.hrr, fb.hrr, fb.hrr, fb.hrr]; ring
    · rw [if_pos hi, if_neg hj, hsub_l, fb.hrr, fb.hrr]; ring
    · rw [if_neg hi, if_pos hj, hsub_r, fb.hrr, fb.hrr]; ring
    · rw [if_neg hi, if_neg hj]; exact fb.hrr i j
  · intro i j
    rw [hbL i, hbR j]
    by_cases hi : i = k₁ <;> by_cases hj : j = k₂
    · rw [if_pos hi, if_pos hj, hi, hj, if_neg hne]
      simp only [AddSubgroup.coe_add, im_H_add_left, hsub_r, fb.hlr, hne, Ne.symm hne, ↓reduceIte]
      have hmR : (d k₂ : ℝ) = (d k₁ : ℝ) * (m : ℝ) := by exact_mod_cast hm
      linarith
    · rw [if_pos hi, if_neg hj, hi]
      simp only [AddSubgroup.coe_add, im_H_add_left, fb.hlr]
      have hne2 : k₂ ≠ j := fun h => hj h.symm
      simp [hne2]
    · rw [if_neg hi, if_pos hj, hj]
      simp only [hsub_r, fb.hlr, hi, ↓reduceIte, mul_zero, sub_zero]
    · simp [hi, hj, fb.hlr]

private lemma frobMove1_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (d : Fin g → ℕ) (fb : FrobBasis H g Λ d) (k : Fin g) :
    (∀ i, (frobMove1 H hH d fb k).b (Sum.inl i) =
      if i = k then fb.b (Sum.inl k) + fb.b (Sum.inr k) else fb.b (Sum.inl i)) ∧
    (∀ i, (frobMove1 H hH d fb k).b (Sum.inr i) = fb.b (Sum.inr i)) := by
  constructor <;> intro i <;> simp [frobMove1]

private lemma frobMove2_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (d : Fin g → ℕ) (fb : FrobBasis H g Λ d) (k : Fin g) :
    (∀ i, (frobMove2 H hH d fb k).b (Sum.inl i) = fb.b (Sum.inl i)) ∧
    (∀ i, (frobMove2 H hH d fb k).b (Sum.inr i) =
      if i = k then fb.b (Sum.inr k) + fb.b (Sum.inl k) else fb.b (Sum.inr i)) := by
  constructor <;> intro i <;> simp [frobMove2]

private lemma frobPairMove_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (d : Fin g → ℕ) (fb : FrobBasis H g Λ d)
    (k₁ k₂ : Fin g) (hne : k₁ ≠ k₂) (m : ℕ) (hm : d k₂ = d k₁ * m) :
    (∀ i, (frobPairMove H d fb k₁ k₂ hne m hm).b (Sum.inl i) =
      if i = k₁ then fb.b (Sum.inl k₁) + fb.b (Sum.inl k₂) else fb.b (Sum.inl i)) ∧
    (∀ i, (frobPairMove H d fb k₁ k₂ hne m hm).b (Sum.inr i) =
      if i = k₂ then fb.b (Sum.inr k₂) - (m : ℤ) • fb.b (Sum.inr k₁)
      else fb.b (Sum.inr i)) := by
  constructor <;> intro i <;> simp [frobPairMove]

private lemma arf_zero_imp_hasCharZero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {g : ℕ} {Λ : AddSubgroup V} (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)
    (hH : IsHermitian H) (hInt : IsIntegralIm H Λ)
    (d : Fin g → ℕ) (hd_dvd : ∀ i j, i ≤ j → d i ∣ d j)
    {χ : Λ → ℂ} (hχ : IsSymmetricSemiCharacter H Λ χ) :
    ∀ (fb : FrobBasis H g Λ d),
      (∀ i, ¬ Odd (d i) → quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧
        quadOf Λ χ (fb.b (Sum.inr i)) = 0) →
      (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
        quadOf Λ χ (fb.b (Sum.inl i)) * quadOf Λ χ (fb.b (Sum.inr i))) = 0 →
      HasCharZero H Λ χ := by
  classical
  -- Step 1: Eliminate all `(1, 0)` and `(0, 1)` coordinates one by one
  have hClean : ∀ (n : ℕ) (fb : FrobBasis H g Λ d),
      (Finset.univ.filter (fun i => Odd (d i) ∧
        ((quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 0) ∨
         (quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 1)))).card = n →
      (∀ i, ¬ Odd (d i) → quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧
        quadOf Λ χ (fb.b (Sum.inr i)) = 0) →
      (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
        quadOf Λ χ (fb.b (Sum.inl i)) * quadOf Λ χ (fb.b (Sum.inr i))) = 0 →
      ∃ fb' : FrobBasis H g Λ d,
        (∀ i, (quadOf Λ χ (fb'.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb'.b (Sum.inr i)) = 0) ∨
          (Odd (d i) ∧ quadOf Λ χ (fb'.b (Sum.inl i)) = 1 ∧
            quadOf Λ χ (fb'.b (Sum.inr i)) = 1)) ∧
        (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
          quadOf Λ χ (fb'.b (Sum.inl i)) * quadOf Λ χ (fb'.b (Sum.inr i))) = 0 := by
    intro n
    induction n with
    | zero =>
      intro fb hcard hrad harf
      refine ⟨fb, ?_, harf⟩
      intro i
      by_cases hi : Odd (d i)
      · have hnot : i ∉ Finset.univ.filter (fun j => Odd (d j) ∧
            ((quadOf Λ χ (fb.b (Sum.inl j)) = 1 ∧ quadOf Λ χ (fb.b (Sum.inr j)) = 0) ∨
             (quadOf Λ χ (fb.b (Sum.inl j)) = 0 ∧ quadOf Λ χ (fb.b (Sum.inr j)) = 1))) := by
          rw [Finset.card_eq_zero.mp hcard]; simp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi] at hnot
        generalize ha : quadOf Λ χ (fb.b (Sum.inl i)) = u at hnot ⊢
        generalize hc : quadOf Λ χ (fb.b (Sum.inr i)) = v at hnot ⊢
        fin_cases u <;> fin_cases v
        · exact Or.inl ⟨rfl, rfl⟩
        · exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
        · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
        · exact Or.inr ⟨hi, rfl, rfl⟩
      · exact Or.inl (hrad i hi)
    | succ n ih =>
      intro fb hcard hrad harf
      have hne : (Finset.univ.filter (fun i => Odd (d i) ∧
          ((quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 0) ∨
           (quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 1)))).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hne with ⟨k, hk⟩
      have hk' := (Finset.mem_filter.mp hk).2
      have hdk : (intForm H Λ hInt (fb.b (Sum.inl k)) (fb.b (Sum.inr k)) : ZMod 2) = 1 := by
        have hER : (intForm H Λ hInt (fb.b (Sum.inl k)) (fb.b (Sum.inr k)) : ℝ) =
            ((d k : ℤ) : ℝ) := by
          rw [intForm_cast, fb.hlr k k, if_pos rfl, Int.cast_natCast]
        have hE : intForm H Λ hInt (fb.b (Sum.inl k)) (fb.b (Sum.inr k)) = (d k : ℤ) := by
          exact_mod_cast hER
        rw [hE, Int.cast_natCast]
        exact (zmod2_natCast_eq_one_iff (d k)).mpr hk'.1
      rcases hk'.2 with ⟨h1, h0⟩ | ⟨h0, h1⟩
      · let fb1 := frobMove1 H hH d fb k
        have hM := frobMove1_apply H hH d fb k
        have hqL : ∀ i, quadOf Λ χ (fb1.b (Sum.inl i)) =
            if i = k then 0 else quadOf Λ χ (fb.b (Sum.inl i)) := by
          intro i
          rw [hM.1 i]
          split_ifs with hi
          · subst hi
            rw [quadOf_add hInt hχ, h1, h0, hdk]
            decide
          · rfl
        have hqR : ∀ i, quadOf Λ χ (fb1.b (Sum.inr i)) = quadOf Λ χ (fb.b (Sum.inr i)) := by
          intro i; rw [hM.2 i]
        apply ih fb1
        · have hsub : (Finset.univ.filter (fun i => Odd (d i) ∧
              ((quadOf Λ χ (fb1.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb1.b (Sum.inr i)) = 0) ∨
               (quadOf Λ χ (fb1.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb1.b (Sum.inr i)) = 1)))) =
            (Finset.univ.filter (fun i => Odd (d i) ∧
              ((quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 0) ∨
               (quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧
                quadOf Λ χ (fb.b (Sum.inr i)) = 1)))).erase k := by
            ext i
            by_cases hi : i = k
            · subst hi; simp [hqL, hqR, h0]
            · simp [hi, hqL, hqR]
          rw [hsub, Finset.card_erase_of_mem hk, hcard]
          omega
        · intro i hni
          have hik : i ≠ k := fun h => hni (h ▸ hk'.1)
          rw [hqL i, if_neg hik, hqR i]
          exact hrad i hni
        · rw [← harf]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i = k
          · subst hi; simp [hqL, hqR, h0]
          · simp [hqL, hqR, hi]
      · let fb1 := frobMove2 H hH d fb k
        have hM := frobMove2_apply H hH d fb k
        have hqL : ∀ i, quadOf Λ χ (fb1.b (Sum.inl i)) = quadOf Λ χ (fb.b (Sum.inl i)) := by
          intro i; rw [hM.1 i]
        have hqR : ∀ i, quadOf Λ χ (fb1.b (Sum.inr i)) =
            if i = k then 0 else quadOf Λ χ (fb.b (Sum.inr i)) := by
          intro i
          rw [hM.2 i]
          split_ifs with hi
          · subst hi
            rw [quadOf_add hInt hχ, intForm_skew H Λ hH hInt, Int.cast_neg, CharTwo.neg_eq,
              h1, h0, hdk]
            decide
          · rfl
        apply ih fb1
        · have hsub : (Finset.univ.filter (fun i => Odd (d i) ∧
              ((quadOf Λ χ (fb1.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb1.b (Sum.inr i)) = 0) ∨
               (quadOf Λ χ (fb1.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb1.b (Sum.inr i)) = 1)))) =
            (Finset.univ.filter (fun i => Odd (d i) ∧
              ((quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 0) ∨
               (quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧
                quadOf Λ χ (fb.b (Sum.inr i)) = 1)))).erase k := by
            ext i
            by_cases hi : i = k
            · subst hi; simp [hqL, hqR, h0]
            · simp [hi, hqL, hqR]
          rw [hsub, Finset.card_erase_of_mem hk, hcard]
          omega
        · intro i hni
          have hik : i ≠ k := fun h => hni (h ▸ hk'.1)
          rw [hqL i, hqR i, if_neg hik]
          exact hrad i hni
        · rw [← harf]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i = k
          · subst hi; simp [hqL, hqR, h0]
          · simp [hqL, hqR, hi]
  -- Step 2: Cancel `(1, 1)` pairs two at a time
  have hPairs : ∀ (m : ℕ) (fb : FrobBasis H g Λ d),
      (Finset.univ.filter (fun i => quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧
        quadOf Λ χ (fb.b (Sum.inr i)) = 1)).card = 2 * m →
      (∀ i, (quadOf Λ χ (fb.b (Sum.inl i)) = 0 ∧ quadOf Λ χ (fb.b (Sum.inr i)) = 0) ∨
        (Odd (d i) ∧ quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧
          quadOf Λ χ (fb.b (Sum.inr i)) = 1)) →
      HasCharZero H Λ χ := by
    intro m
    induction m with
    | zero =>
      intro fb hcard hall
      apply frobBasis_all_zero_charZero H hH hInt d fb hχ
      intro i
      rcases hall i with h0 | ⟨_, h1, h2⟩
      · exact h0
      · exfalso
        have hmem : i ∈ Finset.univ.filter (fun j => quadOf Λ χ (fb.b (Sum.inl j)) = 1 ∧
            quadOf Λ χ (fb.b (Sum.inr j)) = 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩
        have hempty : Finset.univ.filter (fun j => quadOf Λ χ (fb.b (Sum.inl j)) = 1 ∧
            quadOf Λ χ (fb.b (Sum.inr j)) = 1) = ∅ :=
          Finset.card_eq_zero.mp (by simpa using hcard)
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
    | succ m ih =>
      intro fb hcard hall
      let S := Finset.univ.filter (fun i => quadOf Λ χ (fb.b (Sum.inl i)) = 1 ∧
        quadOf Λ χ (fb.b (Sum.inr i)) = 1)
      have hcardS : S.card = 2 * m + 2 := hcard
      have h1lt : 1 < S.card := by omega
      rcases Finset.one_lt_card.mp h1lt with ⟨u, hu, v, hv, huv⟩
      let k₁ := min u v
      let k₂ := max u v
      have hk₁_mem : k₁ ∈ S := by
        rcases le_total u v with h | h <;> simp [k₁, h, hu, hv]
      have hk₂_mem : k₂ ∈ S := by
        rcases le_total u v with h | h <;> simp [k₂, h, hu, hv]
      have hk_le : k₁ ≤ k₂ := min_le_max
      have hk_ne : k₁ ≠ k₂ := by
        intro heq
        rcases le_total u v with h | h
        · exact huv (by simpa [k₁, k₂, min_eq_left h, max_eq_right h] using heq)
        · exact huv (by simpa [k₁, k₂, min_eq_right h, max_eq_left h] using heq.symm)
      have hk₁_spec : Odd (d k₁) ∧ quadOf Λ χ (fb.b (Sum.inl k₁)) = 1 ∧
          quadOf Λ χ (fb.b (Sum.inr k₁)) = 1 := by
        rcases hall k₁ with ⟨h0, _⟩ | h
        · exfalso
          have h1 := (Finset.mem_filter.mp hk₁_mem).2.1
          rw [h0] at h1; exact zero_ne_one h1
        · exact h
      have hk₂_spec : Odd (d k₂) ∧ quadOf Λ χ (fb.b (Sum.inl k₂)) = 1 ∧
          quadOf Λ χ (fb.b (Sum.inr k₂)) = 1 := by
        rcases hall k₂ with ⟨h0, _⟩ | h
        · exfalso
          have h1 := (Finset.mem_filter.mp hk₂_mem).2.1
          rw [h0] at h1; exact zero_ne_one h1
        · exact h
      rcases hd_dvd k₁ k₂ hk_le with ⟨q, hq⟩
      have hq_odd : Odd q := by
        rcases Nat.even_or_odd q with hqev | hqod
        · exfalso
          have : Even (d k₂) := hq ▸ hqev.mul_left (d k₁)
          exact (Nat.not_even_iff_odd.mpr hk₂_spec.1) this
        · exact hqod
      -- Apply PairMove, then Move2 on k₁, then Move1 on k₂
      let fb1 := frobPairMove H d fb k₁ k₂ hk_ne q hq
      have hP := frobPairMove_apply H d fb k₁ k₂ hk_ne q hq
      have hq1L : ∀ i, quadOf Λ χ (fb1.b (Sum.inl i)) =
          if i = k₁ then 0 else quadOf Λ χ (fb.b (Sum.inl i)) := by
        intro i
        rw [hP.1 i]
        by_cases hi : i = k₁
        · rw [if_pos hi, if_pos hi]
          have hE0 : intForm H Λ hInt (fb.b (Sum.inl k₁)) (fb.b (Sum.inl k₂)) = 0 := by
            exact_mod_cast (by rw [intForm_cast]; exact fb.hll k₁ k₂ :
              (intForm H Λ hInt (fb.b (Sum.inl k₁)) (fb.b (Sum.inl k₂)) : ℝ) = 0)
          rw [quadOf_add hInt hχ, hk₁_spec.2.1, hk₂_spec.2.1, hE0]
          decide
        · rw [if_neg hi, if_neg hi]
      have hq1R : ∀ i, quadOf Λ χ (fb1.b (Sum.inr i)) =
          if i = k₂ then 0 else quadOf Λ χ (fb.b (Sum.inr i)) := by
        intro i
        rw [hP.2 i]
        by_cases hi : i = k₂
        · rw [if_pos hi, if_pos hi]
          have hsub : fb.b (Sum.inr k₂) - (q : ℤ) • fb.b (Sum.inr k₁) =
              fb.b (Sum.inr k₂) + (-(q : ℤ)) • fb.b (Sum.inr k₁) := by
            rw [sub_eq_add_neg, neg_zsmul]
          have hE0 : intForm H Λ hInt (fb.b (Sum.inr k₂)) ((-(q : ℤ)) • fb.b (Sum.inr k₁)) = 0 := by
            rw [map_zsmul]
            have h0 : intForm H Λ hInt (fb.b (Sum.inr k₂)) (fb.b (Sum.inr k₁)) = 0 := by
              exact_mod_cast (by rw [intForm_cast]; exact fb.hrr k₂ k₁ :
                (intForm H Λ hInt (fb.b (Sum.inr k₂)) (fb.b (Sum.inr k₁)) : ℝ) = 0)
            simp [h0]
          rw [hsub, quadOf_add hInt hχ, quadOf_zsmul hH hInt hχ, hk₂_spec.2.2, hk₁_spec.2.2, hE0,
            Int.cast_neg, CharTwo.neg_eq, Int.cast_natCast,
            (zmod2_natCast_eq_one_iff q).mpr hq_odd]
          decide
        · rw [if_neg hi, if_neg hi]
      let fb2 := frobMove2 H hH d fb1 k₁
      have hM2 := frobMove2_apply H hH d fb1 k₁
      have hdk₁ : (intForm H Λ hInt (fb1.b (Sum.inl k₁)) (fb1.b (Sum.inr k₁)) : ZMod 2) = 1 := by
        have hER : (intForm H Λ hInt (fb1.b (Sum.inl k₁)) (fb1.b (Sum.inr k₁)) : ℝ) =
            ((d k₁ : ℤ) : ℝ) := by
          rw [intForm_cast, fb1.hlr k₁ k₁, if_pos rfl, Int.cast_natCast]
        have hE : intForm H Λ hInt (fb1.b (Sum.inl k₁)) (fb1.b (Sum.inr k₁)) = (d k₁ : ℤ) := by
          exact_mod_cast hER
        rw [hE, Int.cast_natCast]
        exact (zmod2_natCast_eq_one_iff (d k₁)).mpr hk₁_spec.1
      have hq2L : ∀ i, quadOf Λ χ (fb2.b (Sum.inl i)) =
          if i = k₁ then 0 else quadOf Λ χ (fb.b (Sum.inl i)) := by
        intro i; rw [hM2.1 i, hq1L i]
      have hq2R : ∀ i, quadOf Λ χ (fb2.b (Sum.inr i)) =
          if i = k₁ ∨ i = k₂ then 0 else quadOf Λ χ (fb.b (Sum.inr i)) := by
        intro i
        rw [hM2.2 i]
        by_cases hi1 : i = k₁
        · rw [if_pos hi1, if_pos (Or.inl hi1)]
          rw [quadOf_add hInt hχ, intForm_skew H Λ hH hInt, Int.cast_neg, CharTwo.neg_eq,
            hq1R k₁, if_neg hk_ne, hq1L k₁, if_pos rfl, hk₁_spec.2.2, hdk₁]
          decide
        · simp only [hi1, ↓reduceIte, false_or, hq1R i]
      let fb3 := frobMove1 H hH d fb2 k₂
      have hM1 := frobMove1_apply H hH d fb2 k₂
      have hdk₂ : (intForm H Λ hInt (fb2.b (Sum.inl k₂)) (fb2.b (Sum.inr k₂)) : ZMod 2) = 1 := by
        have hER : (intForm H Λ hInt (fb2.b (Sum.inl k₂)) (fb2.b (Sum.inr k₂)) : ℝ) =
            ((d k₂ : ℤ) : ℝ) := by
          rw [intForm_cast, fb2.hlr k₂ k₂, if_pos rfl, Int.cast_natCast]
        have hE : intForm H Λ hInt (fb2.b (Sum.inl k₂)) (fb2.b (Sum.inr k₂)) = (d k₂ : ℤ) := by
          exact_mod_cast hER
        rw [hE, Int.cast_natCast]
        exact (zmod2_natCast_eq_one_iff (d k₂)).mpr hk₂_spec.1
      have hq3L : ∀ i, quadOf Λ χ (fb3.b (Sum.inl i)) =
          if i = k₁ ∨ i = k₂ then 0 else quadOf Λ χ (fb.b (Sum.inl i)) := by
        intro i
        rw [hM1.1 i]
        by_cases hi2 : i = k₂
        · rw [if_pos hi2, if_pos (Or.inr hi2)]
          rw [quadOf_add hInt hχ, hq2L k₂, if_neg (Ne.symm hk_ne), hq2R k₂, if_pos (Or.inr rfl),
            hk₂_spec.2.1, hdk₂]
          decide
        · simp only [hi2, ↓reduceIte, or_false, hq2L i]
      have hq3R : ∀ i, quadOf Λ χ (fb3.b (Sum.inr i)) =
          if i = k₁ ∨ i = k₂ then 0 else quadOf Λ χ (fb.b (Sum.inr i)) := by
        intro i; rw [hM1.2 i, hq2R i]
      apply ih fb3
      · have hS3 : Finset.univ.filter (fun i => quadOf Λ χ (fb3.b (Sum.inl i)) = 1 ∧
            quadOf Λ χ (fb3.b (Sum.inr i)) = 1) = (S.erase k₁).erase k₂ := by
          ext i
          by_cases hi1 : i = k₁
          · subst hi1; simp [hq3L, hq3R]
          · by_cases hi2 : i = k₂
            · subst hi2; simp [hq3L, hq3R]
            · simp [S, hi1, hi2, hq3L, hq3R]
        rw [hS3, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hk_ne, hk₂_mem⟩),
          Finset.card_erase_of_mem hk₁_mem, hcardS]
        omega
      · intro i
        by_cases hi : i = k₁ ∨ i = k₂
        · left; simp [hq3L i, hq3R i, hi]
        · simp only [hq3L i, hq3R i, if_neg hi]
          exact hall i
  -- Combine Step 1 and Step 2
  intro fb hrad harf
  rcases hClean _ fb rfl hrad harf with ⟨fb', hall', harf'⟩
  let S := Finset.univ.filter (fun i => quadOf Λ χ (fb'.b (Sum.inl i)) = 1 ∧
    quadOf Λ χ (fb'.b (Sum.inr i)) = 1)
  have hS_even : Even S.card := by
    have hsum_eq : (S.card : ZMod 2) =
        ∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
          quadOf Λ χ (fb'.b (Sum.inl i)) * quadOf Λ χ (fb'.b (Sum.inr i)) := by
      have hS_sub : S ⊆ Finset.univ.filter (fun i => Odd (d i)) := by
        intro i hi
        have h1 := (Finset.mem_filter.mp hi).2
        rcases hall' i with ⟨h0, _⟩ | ⟨hod, _, _⟩
        · rw [h0] at h1; exact absurd h1.1 zero_ne_one
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hod⟩
      rw [← Finset.sum_subset hS_sub]
      · have hS1 : (∑ i ∈ S, quadOf Λ χ (fb'.b (Sum.inl i)) * quadOf Λ χ (fb'.b (Sum.inr i))) =
            ∑ _i ∈ S, (1 : ZMod 2) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h12 := (Finset.mem_filter.mp hi).2
          rw [h12.1, h12.2, mul_one]
        rw [hS1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · intro i hi hni
        rcases hall' i with ⟨h0, _⟩ | ⟨_, h1, h2⟩
        · simp [h0]
        · exfalso; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1, h2⟩)
    rw [harf'] at hsum_eq
    exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff S.card 2).mp hsum_eq)
  rcases hS_even with ⟨m, hm⟩
  have hS_eq : S.card = 2 * m := by omega
  exact hPairs m fb' hS_eq hall'

/-! ### Part 8: Counting Even Quadratic Forms & Two-Torsion Twists -/

private lemma card_arf_zero_pairs (r : ℕ) :
    2 * (Finset.univ.filter (fun p : Fin r → ZMod 2 × ZMod 2 =>
      (∑ i : Fin r, (p i).1 * (p i).2) = 0)).card = 2 ^ r * (2 ^ r + 1) := by
  classical
  induction r with
  | zero =>
    have h : (Finset.univ.filter (fun p : Fin 0 → ZMod 2 × ZMod 2 =>
        (∑ i : Fin 0, (p i).1 * (p i).2) = 0)).card = 1 := by
      simp
    rw [h]
    norm_num
  | succ r ih =>
    let E0 := Finset.univ.filter (fun p : Fin r → ZMod 2 × ZMod 2 =>
      (∑ i : Fin r, (p i).1 * (p i).2) = 0)
    let O0 := Finset.univ.filter (fun p : Fin r → ZMod 2 × ZMod 2 =>
      (∑ i : Fin r, (p i).1 * (p i).2) = 1)
    let E1 := Finset.univ.filter (fun p : Fin (r + 1) → ZMod 2 × ZMod 2 =>
      (∑ i : Fin (r + 1), (p i).1 * (p i).2) = 0)
    let split : (Fin (r + 1) → ZMod 2 × ZMod 2) ≃
        (ZMod 2 × ZMod 2) × (Fin r → ZMod 2 × ZMod 2) :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun p => by
          ext i
          · refine Fin.cases rfl (fun j => rfl) i
          · refine Fin.cases rfl (fun j => rfl) i
        right_inv := fun ⟨u, p⟩ => by
          apply Prod.ext
          · rfl
          · ext i <;> rfl }
    let U0 : Finset (ZMod 2 × ZMod 2) := Finset.univ.filter (fun u => u.1 * u.2 = 0)
    let U1 : Finset (ZMod 2 × ZMod 2) := Finset.univ.filter (fun u => u.1 * u.2 = 1)
    have hU0 : U0.card = 3 := by decide
    have hU1 : U1.card = 1 := by decide
    have hE1 : E1.card = (U0 ×ˢ E0 ∪ U1 ×ˢ O0).card := by
      refine Finset.card_bij (fun p _ => split p) ?_ ?_ ?_
      · intro p hp
        have hsum := (Finset.mem_filter.mp hp).2
        rw [Fin.sum_univ_succ] at hsum
        generalize hu : (p 0).1 * (p 0).2 = x at hsum
        generalize hv : (∑ i : Fin r, (p i.succ).1 * (p i.succ).2) = y at hsum
        fin_cases x <;> fin_cases y
        · exact Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
        · exact absurd hsum (by decide)
        · exact absurd hsum (by decide)
        · exact Finset.mem_union_right _ (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩)
      · intro p₁ _ p₂ _ h; exact split.injective h
      · intro q hq
        refine ⟨split.symm q, ?_, split.apply_symm_apply q⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_succ]
        change q.1.1 * q.1.2 + ∑ i : Fin r, (q.2 i).1 * (q.2 i).2 = 0
        rcases Finset.mem_union.mp hq with h | h
        · rcases Finset.mem_product.mp h with ⟨hq1, hq2⟩
          rw [(Finset.mem_filter.mp hq1).2, (Finset.mem_filter.mp hq2).2]
          decide
        · rcases Finset.mem_product.mp h with ⟨hq1, hq2⟩
          rw [(Finset.mem_filter.mp hq1).2, (Finset.mem_filter.mp hq2).2]
          decide
    have hdisj : Disjoint (U0 ×ˢ E0) (U1 ×ˢ O0) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have a := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have b := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      rw [a] at b; exact zero_ne_one b
    have hEO : E0.card + O0.card = 4 ^ r := by
      have hne0 : ∀ u : ZMod 2, u ≠ 0 ↔ u = 1 := fun u => by
        rcases zmod2_eq u with rfl | rfl <;> decide
      have hO0 : O0 = Finset.univ.filter (fun p : Fin r → ZMod 2 × ZMod 2 =>
          ¬ (∑ i : Fin r, (p i).1 * (p i).2) = 0) := by
        ext p; simp [O0, hne0]
      rw [hO0, card_filter_add_not]
      simp
    rw [hE1, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
      hU0, hU1]
    have hrec : E1.card = 2 * E0.card + 4 ^ r := by
      rw [hE1, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
        hU0, hU1]
      omega
    have h4 : (4 : ℕ) ^ r = 2 ^ r * 2 ^ r := by
      calc (4 : ℕ) ^ r = (2 * 2) ^ r := by norm_num
        _ = 2 ^ r * 2 ^ r := mul_pow 2 2 r
    have h2 : 2 * E1.card = 4 * E0.card + 2 * (2 ^ r * 2 ^ r) := by
      rw [hrec, h4]; ring
    have hih : 2 * E0.card = 2 ^ r * (2 ^ r + 1) := ih
    calc 2 * (3 * E0.card + 1 * O0.card)
        = 2 * (2 * E0.card + 4 ^ r) := by omega
      _ = 2 * (2 * E0.card) + 2 * (2 ^ r * 2 ^ r) := by rw [h4]; ring
      _ = 2 * (2 ^ r * (2 ^ r + 1)) + 2 * (2 ^ r * 2 ^ r) := by rw [hih]
      _ = 2 ^ (r + 1) * (2 ^ (r + 1) + 1) := by rw [pow_succ]; ring

private noncomputable def twoTorsionEquiv {V : Type*} [AddCommGroup V]
    {g : ℕ} {Λ : AddSubgroup V} (b : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) :
    TwoTorsionChar Λ ≃ (Fin g → ZMod 2 × ZMod 2) :=
  { toFun := fun ψ i => (quadOf Λ ψ.1 (b (Sum.inl i)), quadOf Λ ψ.1 (b (Sum.inr i)))
    invFun := fun t =>
      ⟨fun x => signOf (∑ i : Fin g,
          ((t i).1 * (b.repr x (Sum.inl i) : ZMod 2) +
           (t i).2 * (b.repr x (Sum.inr i) : ZMod 2))),
       ⟨fun x y => by
          dsimp only
          rw [← signOf_add]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_add, Finsupp.add_apply, Int.cast_add]
          ring,
        fun x => by
          rcases zmod2_eq (∑ i : Fin g,
              ((t i).1 * (b.repr x (Sum.inl i) : ZMod 2) +
               (t i).2 * (b.repr x (Sum.inr i) : ZMod 2))) with h | h <;>
            simp [h, signOf]⟩⟩
    left_inv := fun ⟨ψ, hmul, hpm⟩ => by
      apply Subtype.ext
      funext x
      have hψ_sign : ∀ y, ψ y = signOf (quadOf Λ ψ y) := fun y => by
        rcases hpm y with h1 | h2
        · simp [quadOf, signOf, h1]
        · simp [quadOf, signOf, h2]
      have hq_add : ∀ y z, quadOf Λ ψ (y + z) = quadOf Λ ψ y + quadOf Λ ψ z := fun y z => by
        apply signOf_injective
        rw [← hψ_sign, signOf_add, ← hψ_sign, ← hψ_sign, hmul y z]
      have hq_zero : quadOf Λ ψ 0 = 0 := by
        have h := hq_add 0 0
        rw [add_zero] at h
        have h2 := congr_arg (fun u => u + quadOf Λ ψ 0) h
        simpa [CharTwo.add_self_eq_zero] using h2.symm
      have hq_neg : ∀ y, quadOf Λ ψ (-y) = quadOf Λ ψ y := fun y => by
        have h := hq_add y (-y)
        rw [add_neg_cancel, hq_zero] at h
        have h2 := congr_arg (fun u => u + quadOf Λ ψ (-y)) h
        simpa [add_assoc, CharTwo.add_self_eq_zero] using h2
      have hq_zsmul : ∀ (k : ℤ) (y : Λ), quadOf Λ ψ (k • y) = (k : ZMod 2) * quadOf Λ ψ y := by
        intro k y
        have hnat : ∀ n : ℕ, quadOf Λ ψ (n • y) = (n : ZMod 2) * quadOf Λ ψ y := by
          intro n
          induction n with
          | zero => simp [hq_zero]
          | succ n ih =>
            rw [succ_nsmul, hq_add, ih, Nat.cast_succ, add_mul, one_mul]
        rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
        · simpa using hnat n
        · rw [neg_zsmul, hq_neg, Int.cast_neg, CharTwo.neg_eq]
          simpa using hnat n
      have hq_sum : ∀ (s : Finset (Fin g)) (f : Fin g → Λ),
          quadOf Λ ψ (∑ i ∈ s, f i) = ∑ i ∈ s, quadOf Λ ψ (f i) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp [hq_zero]
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hq_add, ih]
      dsimp only
      rw [hψ_sign x]
      congr 1
      conv_rhs => rw [← b.sum_repr x]
      rw [Fintype.sum_sum_type, hq_add, hq_sum, hq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq_zsmul, hq_zsmul, mul_comm (quadOf Λ ψ _), mul_comm (quadOf Λ ψ _)]
    right_inv := fun t => by
      ext i
      · have hsum : (∑ j : Fin g,
            ((t j).1 * (b.repr (b (Sum.inl i)) (Sum.inl j) : ZMod 2) +
             (t j).2 * (b.repr (b (Sum.inl i)) (Sum.inr j) : ZMod 2))) = (t i).1 := by
          rw [Finset.sum_eq_single i]
          · simp [b.repr_self]
          · intro j _ hji
            simp [b.repr_self, hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change quadOf Λ _ (b (Sum.inl i)) = (t i).1
        simp only [quadOf, hsum]
        rcases zmod2_eq (t i).1 with h | h
        · simp [h, signOf]
        · simp [h, signOf]; norm_num
      · have hsum : (∑ j : Fin g,
            ((t j).1 * (b.repr (b (Sum.inr i)) (Sum.inl j) : ZMod 2) +
             (t j).2 * (b.repr (b (Sum.inr i)) (Sum.inr j) : ZMod 2))) = (t i).2 := by
          rw [Finset.sum_eq_single i]
          · simp [b.repr_self]
          · intro j _ hji
            simp [b.repr_self, hji.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change quadOf Λ _ (b (Sum.inr i)) = (t i).2
        simp only [quadOf, hsum]
        rcases zmod2_eq (t i).2 with h | h
        · simp [h, signOf]
        · simp [h, signOf]; norm_num }

/-! ### Part 9: Main Theorem Assembly -/

theorem main_proof :
    ∀ (g : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      [FiniteDimensional ℂ V],
      Module.finrank ℂ V = g →
      ∀ (Λ : AddSubgroup V), IsLattice g Λ →
      ∀ (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ),
        IsHermitian H → IsNondegenerate H → IsIntegralIm H Λ →
        (∃ d : Fin g → ℕ, HasElementaryDivisors H g Λ d) ∧
        ∀ (d : Fin g → ℕ), HasElementaryDivisors H g Λ d →
          let r := (Finset.univ.filter (fun i => Odd (d i))).card
          Nat.card (mod2RadicalCosets H Λ) = 2 ^ (2 * (g - r)) ∧
          ∀ (χ : Λ → ℂ), IsSymmetricSemiCharacter H Λ χ →
            (HasCharZero H Λ χ ↔ oddCosetCount Λ χ < evenCosetCount Λ χ) ∧
            (HasCharZero H Λ χ ↔
              (∀ x : Λ, IsMod2Radical H Λ x → χ x = 1) ∧
              2 * evenCosetCount Λ χ = 2 ^ (2 * g) + 2 ^ (2 * g - r)) ∧
            Nat.card (TwoTorsionChar Λ) = 2 ^ (2 * g) ∧
            Nat.card {ψ : TwoTorsionChar Λ // HasCharZero H Λ (fun x => χ x * ψ.1 x)} =
              2 ^ r * (2 ^ r + 1) / 2 := by
  classical
  intro g V _ _ _ _ _ _ Λ hLat H hH hNd hInt
  constructor
  · -- Existence of Frobenius elementary divisors
    let bZ := latticeBasisZ hLat
    let E := intForm H Λ hInt
    rcases frobenius_normal_form g Λ bZ E (intForm_self H Λ hH hInt)
      (intForm_nondegenerate hLat H hNd hInt) with ⟨d, b, hd_pos, hd_dvd, hll, hrr, hlr⟩
    refine ⟨d, hd_pos, hd_dvd, b, ?_, ?_, ?_⟩
    · intro i j; rw [← intForm_cast H Λ hInt, hll i j]; simp
    · intro i j; rw [← intForm_cast H Λ hInt, hrr i j]; simp
    · intro i j
      rw [← intForm_cast H Λ hInt, hlr i j]
      split_ifs <;> simp
  · -- Characterization and exact count for any Frobenius basis
    rintro d ⟨hd_pos, hd_dvd, b, hll, hrr, hlr⟩
    dsimp only
    let r := (Finset.univ.filter (fun i => Odd (d i))).card
    let fb : FrobBasis H g Λ d := ⟨b, hll, hrr, hlr⟩
    refine ⟨card_mod2RadicalCosets H hH hInt d b hll hrr hlr, ?_⟩
    intro χ hχ
    let a := fun i => quadOf Λ χ (b (Sum.inl i))
    let c := fun i => quadOf Λ χ (b (Sum.inr i))
    let arf := ∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a i * c i
    have hrad_iff : (∀ x : Λ, IsMod2Radical H Λ x → χ x = 1) ↔
        (∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0) := by
      constructor
      · intro h i hni
        have hiL : IsMod2Radical H Λ (b (Sum.inl i)) := by
          rw [isMod2Radical_iff_frob H hH hInt d b hll hrr hlr]
          intro j hj
          have hji : j ≠ i := fun heq => hni (heq ▸ hj)
          simp [b.repr_self, Finsupp.single_eq_of_ne (Sum.inl_injective.ne hji)]
        have hiR : IsMod2Radical H Λ (b (Sum.inr i)) := by
          rw [isMod2Radical_iff_frob H hH hInt d b hll hrr hlr]
          intro j hj
          have hji : j ≠ i := fun heq => hni (heq ▸ hj)
          simp [b.repr_self, Finsupp.single_eq_of_ne (Sum.inr_injective.ne hji)]
        exact ⟨by simp [a, quadOf, h _ hiL], by simp [c, quadOf, h _ hiR]⟩
      · intro h x hx
        have hx' := (isMod2Radical_iff_frob H hH hInt d b hll hrr hlr x).mp hx
        rw [symm_chi_eq_signOf hχ x, quadOf_frob_formula H hH hInt d b hll hrr hlr hχ x]
        have h0 : frobQuad a c d (mod2Equiv b (x : Λ ⧸ twoSub Λ)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : Odd (d i)
          · rcases hx' i hi with ⟨h1, h2⟩
            simp [mod2Equiv_mk, h1, h2]
          · rcases h i hi with ⟨h1, h2⟩
            have hdi : (d i : ZMod 2) = 0 := (zmod2_natCast_eq_zero_iff (d i)).mpr hi
            simp [h1, h2, hdi]
        rw [h0, signOf_zero]
    have hcounts := coset_counts_frob H hH hInt d b hll hrr hlr hχ
    have hgauss : (∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a c d p)) =
        if ∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0 then
          signInt arf * (2 : ℤ) ^ (2 * g - r)
        else 0 := frobQuad_gauss_sum a c d
    have hG_pos_iff :
        oddCosetCount Λ χ < evenCosetCount Λ χ ↔
          (∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0) ∧ arf = 0 := by
      have hlt : oddCosetCount Λ χ < evenCosetCount Λ χ ↔
          0 < (evenCosetCount Λ χ : ℤ) - (oddCosetCount Λ χ : ℤ) := by omega
      rw [hlt, hcounts.2, hgauss]
      by_cases hr : ∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0
      · rw [if_pos hr]
        have hpow : (0 : ℤ) < (2 : ℤ) ^ (2 * g - r) := by positivity
        constructor
        · intro hpos
          refine ⟨hr, ?_⟩
          by_contra hne
          have h1 : arf = 1 := by
            rcases zmod2_eq arf with h | h
            · exact absurd h hne
            · exact h
          rw [h1] at hpos
          simp only [signInt, one_ne_zero, ↓reduceIte, neg_mul, one_mul] at hpos
          linarith
        · rintro ⟨_, h0⟩
          rw [h0]
          simp [signInt, hpow]
      · rw [if_neg hr]
        simp only [lt_self_iff_false, false_iff, not_and]
        intro h; exact absurd h hr
    have hcz_iff : HasCharZero H Λ χ ↔
        (∀ i : Fin g, ¬ Odd (d i) → a i = 0 ∧ c i = 0) ∧ arf = 0 := by
      constructor
      · intro hcz
        exact hG_pos_iff.mp (hasCharZero_imp_pos_gauss H hH hInt d b hll hrr hlr hχ hcz)
      · rintro ⟨hr, harf⟩
        exact arf_zero_imp_hasCharZero H hH hInt d hd_dvd hχ fb hr harf
    have hQ1a : HasCharZero H Λ χ ↔ oddCosetCount Λ χ < evenCosetCount Λ χ :=
      hcz_iff.trans hG_pos_iff.symm
    have hQ1b : HasCharZero H Λ χ ↔
        (∀ x : Λ, IsMod2Radical H Λ x → χ x = 1) ∧
        2 * evenCosetCount Λ χ = 2 ^ (2 * g) + 2 ^ (2 * g - r) := by
      rw [hcz_iff, hrad_iff]
      constructor
      · rintro ⟨hr, harf⟩
        refine ⟨hr, ?_⟩
        have hsum := hcounts.1
        have hdiff := hcounts.2
        rw [hgauss, if_pos hr, harf] at hdiff
        simp only [signInt, ↓reduceIte, one_mul] at hdiff
        have h2 : 2 * (evenCosetCount Λ χ : ℤ) =
            (2 : ℤ) ^ (2 * g) + (2 : ℤ) ^ (2 * g - r) := by linarith
        exact_mod_cast h2
      · rintro ⟨hr, heq⟩
        refine ⟨hr, ?_⟩
        have hsum := hcounts.1
        have hdiff := hcounts.2
        rw [hgauss, if_pos hr] at hdiff
        have h2 : 2 * (evenCosetCount Λ χ : ℤ) =
            (2 : ℤ) ^ (2 * g) + (2 : ℤ) ^ (2 * g - r) := by exact_mod_cast heq
        have hpow : (0 : ℤ) < (2 : ℤ) ^ (2 * g - r) := by positivity
        by_contra hne
        have h1 : arf = 1 := by
          rcases zmod2_eq arf with h | h
          · exact absurd h hne
          · exact h
        rw [h1] at hdiff
        simp only [signInt, one_ne_zero, ↓reduceIte, neg_mul, one_mul] at hdiff
        linarith
    have hCardTT : Nat.card (TwoTorsionChar Λ) = 2 ^ (2 * g) := by
      rw [Nat.card_congr (twoTorsionEquiv b), Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_prod, ZMod.card, Fintype.card_fin]
      calc (2 * 2) ^ g = (2 ^ 2) ^ g := by norm_num
        _ = 2 ^ (2 * g) := by rw [← pow_mul]
    have hTwist : ∀ ψ : TwoTorsionChar Λ,
        IsSymmetricSemiCharacter H Λ (fun x => χ x * ψ.1 x) := by
      intro ψ
      refine ⟨⟨fun x => ?_, fun x y => ?_⟩, fun x => ?_⟩
      · rw [norm_mul, hχ.1.1 x]
        rcases ψ.2.2 x with h | h <;> simp [h]
      · dsimp only
        rw [hχ.1.2 x y, ψ.2.1 x y]
        ring
      · rcases hχ.2 x with h | h <;> rcases ψ.2.2 x with k | k <;> simp [h, k]
    have hTwist_quad : ∀ (ψ : TwoTorsionChar Λ) (x : Λ),
        quadOf Λ (fun y => χ y * ψ.1 y) x = quadOf Λ χ x + quadOf Λ ψ.1 x := by
      intro ψ x
      apply signOf_injective
      rw [← symm_chi_eq_signOf (hTwist ψ) x, signOf_add, ← symm_chi_eq_signOf hχ x]
      congr 1
      rcases ψ.2.2 x with h1 | h2
      · simp [quadOf, signOf, h1]
      · simp [quadOf, signOf, h2]
    have hTwist_cz : ∀ ψ : TwoTorsionChar Λ,
        HasCharZero H Λ (fun x => χ x * ψ.1 x) ↔
          (∀ i : Fin g, ¬ Odd (d i) →
            a i + (twoTorsionEquiv b ψ i).1 = 0 ∧ c i + (twoTorsionEquiv b ψ i).2 = 0) ∧
          (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
            (a i + (twoTorsionEquiv b ψ i).1) * (c i + (twoTorsionEquiv b ψ i).2)) = 0 := by
      intro ψ
      have hψ := hTwist ψ
      let a' := fun i => quadOf Λ (fun x => χ x * ψ.1 x) (b (Sum.inl i))
      let c' := fun i => quadOf Λ (fun x => χ x * ψ.1 x) (b (Sum.inr i))
      have ha' : ∀ i, a' i = a i + (twoTorsionEquiv b ψ i).1 := fun i => hTwist_quad ψ _
      have hc' : ∀ i, c' i = c i + (twoTorsionEquiv b ψ i).2 := fun i => hTwist_quad ψ _
      constructor
      · intro hcz
        have hlt := hasCharZero_imp_pos_gauss H hH hInt d b hll hrr hlr hψ hcz
        have hsub : (evenCosetCount Λ (fun x => χ x * ψ.1 x) : ℤ) -
            (oddCosetCount Λ (fun x => χ x * ψ.1 x) : ℤ) =
            ∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a' c' d p) :=
          (coset_counts_frob H hH hInt d b hll hrr hlr hψ).2
        have hga := frobQuad_gauss_sum a' c' d
        have hpos : 0 < ∑ p : Fin g → ZMod 2 × ZMod 2, signInt (frobQuad a' c' d p) := by omega
        rw [hga] at hpos
        by_cases hr : ∀ i : Fin g, ¬ Odd (d i) → a' i = 0 ∧ c' i = 0
        · rw [if_pos hr] at hpos
          have hpow : (0 : ℤ) < (2 : ℤ) ^ (2 * g - r) := by positivity
          have harf0 : (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a' i * c' i) = 0 := by
            by_contra hne
            have h1 : (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a' i * c' i) = 1 := by
              rcases zmod2_eq (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a' i * c' i)
                with h | h
              · exact absurd h hne
              · exact h
            rw [h1] at hpos
            simp only [signInt, one_ne_zero, ↓reduceIte, neg_mul, one_mul] at hpos
            linarith
          exact ⟨fun i hni => by simpa [ha' i, hc' i] using hr i hni,
            by simpa [ha', hc'] using harf0⟩
        · rw [if_neg hr] at hpos; omega
      · rintro ⟨hr, harf⟩
        have hr' : ∀ i : Fin g, ¬ Odd (d i) → a' i = 0 ∧ c' i = 0 := fun i hni => by
          rw [ha' i, hc' i]; exact hr i hni
        have harf' : (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), a' i * c' i) = 0 := by
          simpa [ha', hc'] using harf
        exact arf_zero_imp_hasCharZero H hH hInt d hd_dvd hψ fb hr' harf'
    -- Shift `t ↦ (a + t.1, c + t.2)` and restrict to `Iodd ≃ Fin r`
    let shift : (Fin g → ZMod 2 × ZMod 2) ≃ (Fin g → ZMod 2 × ZMod 2) :=
      { toFun := fun t i => (a i + (t i).1, c i + (t i).2)
        invFun := fun p i => (a i + (p i).1, c i + (p i).2)
        left_inv := fun t => by
          ext i <;> simp [← add_assoc, CharTwo.add_self_eq_zero]
        right_inv := fun p => by
          ext i <;> simp [← add_assoc, CharTwo.add_self_eq_zero] }
    let eShift : TwoTorsionChar Λ ≃ (Fin g → ZMod 2 × ZMod 2) :=
      (twoTorsionEquiv b).trans shift
    have hShift_iff : ∀ ψ : TwoTorsionChar Λ,
        HasCharZero H Λ (fun x => χ x * ψ.1 x) ↔
          (∀ i : Fin g, ¬ Odd (d i) → eShift ψ i = (0, 0)) ∧
          (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
            (eShift ψ i).1 * (eShift ψ i).2) = 0 := by
      intro ψ
      rw [hTwist_cz ψ]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hni => Prod.ext (h1 i hni).1 (h1 i hni).2, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hni => ⟨congr_arg Prod.fst (h1 i hni), congr_arg Prod.snd (h1 i hni)⟩, h2⟩
    let Iodd := {i : Fin g // Odd (d i)}
    have hcardIodd : Fintype.card Iodd = r := Fintype.card_subtype _
    let eIdx : Iodd ≃ Fin r := Fintype.equivFinOfCardEq hcardIodd
    let eRestrict :
        {p : Fin g → ZMod 2 × ZMod 2 //
          (∀ i : Fin g, ¬ Odd (d i) → p i = (0, 0)) ∧
          (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), (p i).1 * (p i).2) = 0} ≃
        {q : Fin r → ZMod 2 × ZMod 2 // (∑ j : Fin r, (q j).1 * (q j).2) = 0} :=
      { toFun := fun ⟨p, _, hp2⟩ =>
          ⟨fun j => p (eIdx.symm j).1, by
            have h1 : (∑ j : Fin r, (p (eIdx.symm j).1).1 * (p (eIdx.symm j).1).2) =
                ∑ i : Iodd, (p i.1).1 * (p i.1).2 :=
              (Fintype.sum_equiv eIdx _ _ fun i => by simp).symm
            have h2 : (∑ i : Iodd, (p i.1).1 * (p i.1).2) =
                ∑ i ∈ Finset.univ.filter (fun i => Odd (d i)), (p i).1 * (p i).2 :=
              (Finset.sum_subtype (Finset.univ.filter (fun i => Odd (d i)))
                (p := fun i => Odd (d i)) (fun i => by simp)
                (fun i => (p i).1 * (p i).2)).symm
            rw [h1, h2, hp2]⟩
        invFun := fun ⟨q, hq⟩ =>
          ⟨fun i => if hi : Odd (d i) then q (eIdx ⟨i, hi⟩) else (0, 0),
           ⟨fun i hni => by simp [hni], by
            have h1 : (∑ i ∈ Finset.univ.filter (fun i => Odd (d i)),
                ((if hi : Odd (d i) then q (eIdx ⟨i, hi⟩) else (0, 0)).1 *
                 (if hi : Odd (d i) then q (eIdx ⟨i, hi⟩) else (0, 0)).2)) =
                ∑ i : Iodd, (q (eIdx i)).1 * (q (eIdx i)).2 := by
              rw [Finset.sum_subtype (Finset.univ.filter (fun i => Odd (d i)))
                (p := fun i => Odd (d i)) (fun i => by simp)]
              refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp [hi]
            have h2 : (∑ i : Iodd, (q (eIdx i)).1 * (q (eIdx i)).2) =
                ∑ j : Fin r, (q j).1 * (q j).2 :=
              Fintype.sum_equiv eIdx _ _ fun _ => rfl
            rw [h1, h2, hq]⟩⟩
        left_inv := fun ⟨p, hp1, _⟩ => by
          apply Subtype.ext
          ext i
          · by_cases hi : Odd (d i)
            · simp [hi]
            · simp [hi, hp1 i hi]
          · by_cases hi : Odd (d i)
            · simp [hi]
            · simp [hi, hp1 i hi]
        right_inv := fun ⟨q, _⟩ => by
          apply Subtype.ext
          ext j <;> simp [(eIdx.symm j).2] }
    have hCardQ2 :
        Nat.card {ψ : TwoTorsionChar Λ // HasCharZero H Λ (fun x => χ x * ψ.1 x)} =
          2 ^ r * (2 ^ r + 1) / 2 := by
      rw [Nat.card_congr ((Equiv.subtypeEquiv eShift hShift_iff).trans eRestrict),
        Nat.card_eq_fintype_card, Fintype.card_subtype]
      have h2 := card_arf_zero_pairs r
      omega
    exact ⟨hQ1a, hQ1b, hCardTT, hCardQ2⟩

end MO260421Proof

theorem OMA.solution : type_of% @OMA.S_mo_260421.main :=
  MO260421Proof.main_proof
