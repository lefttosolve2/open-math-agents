import OMAStatements.S_arxiv_2608_11372

open OMA.S_arxiv_2608_11372

open Polynomial IntermediateField

namespace Landscape
noncomputable section

private theorem powRoot {z : ℂ} {n : ℕ} (hz : IsPrimitiveRoot z n) (hn : n ≠ 0) :
    ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hn

private theorem inv_eq_conj {z : ℂ} (hz : ‖z‖ = 1) :
    z⁻¹ = starRingEnd ℂ z := by
  simp [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]

private def rootPair (z : ℂ) : ℂ := z + z⁻¹

private theorem rootPair_real {z : ℂ} (hz : ‖z‖ = 1) :
    rootPair z = ((2 * z.re : ℝ) : ℂ) := by
  rw [rootPair, inv_eq_conj hz]
  apply Complex.ext <;> simp <;> ring

private theorem rootPair_lt_two {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    2 * z.re < 2 := by
  have hle : z.re ≤ 1 := hz ▸ Complex.re_le_norm z
  have hn := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, hz] at hn
  by_contra! h
  have he : z.re = 1 := by linarith
  have hi : z.im = 0 := by rw [he] at hn; nlinarith
  apply hz1
  exact Complex.ext (by simpa using he) (by simpa using hi)

private def pairValue (x : ℂ) : ℂ := (x + 2) / (2 - x)^3

private theorem pairValue_inj {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hz1 : z ≠ 1) (hw1 : w ≠ 1) (h : pairValue (rootPair z) = pairValue (rootPair w)) :
    rootPair z = rootPair w := by
  rw [rootPair_real hz, rootPair_real hw] at h ⊢
  unfold pairValue at h
  norm_cast at h ⊢
  have zlt := rootPair_lt_two hz hz1
  have wlt := rootPair_lt_two hw hw1
  have hzre : -1 ≤ z.re := by
    have h := Complex.abs_re_le_norm z
    rw [hz, abs_le] at h
    exact h.1
  have hwre : -1 ≤ w.re := by
    have h := Complex.abs_re_le_norm w
    rw [hw, abs_le] at h
    exact h.1
  have mono : ∀ x y : ℝ, -2 ≤ x → x < y → y < 2 →
      (x + 2) / (2 - x)^3 < (y + 2) / (2 - y)^3 := by
    intro x y hx hxy hy
    have hx' : 0 < 2-x := by linarith
    have hy' : 0 < 2-y := by linarith
    have hab : (2-y)^3 ≤ (2-x)^3 := by
      apply pow_le_pow_left₀ hy'.le
      linarith
    apply (div_lt_div_iff₀ (pow_pos hx' 3) (pow_pos hy' 3)).2
    calc
      (x+2)*(2-y)^3 ≤ (x+2)*(2-x)^3 := mul_le_mul_of_nonneg_left hab (by linarith)
      _ < (y+2)*(2-x)^3 := mul_lt_mul_of_pos_right (by linarith) (pow_pos hx' 3)
  rcases lt_trichotomy (2*z.re) (2*w.re) with hl | he | hg
  · exact ((mono _ _ (by linarith) hl wlt).ne h).elim
  · exact he
  · exact ((mono _ _ (by linarith) hg zlt).ne h.symm).elim

private theorem root_integral {z : ℂ} {n : ℕ} (hn : n ≠ 0) (h : z^n = 1) :
    IsIntegral ℚ z := by
  exact ⟨X^n - C 1, monic_X_pow_sub_C (1 : ℚ) hn, by simp [h]⟩

private theorem cyclo_adjoin {z : ℂ} {n : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n) :
    IsCyclotomicExtension {n} ℚ ℚ⟮z⟯ := by
  change IsCyclotomicExtension {n} ℚ (ℚ⟮z⟯ : IntermediateField ℚ ℂ).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (root_integral (NeZero.ne n) hz.pow_eq_one).isAlgebraic]
  exact hz.adjoin_isCyclotomicExtension ℚ

private theorem gcd_degree {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : IsPrimitiveRoot z n) :
    Module.finrank ℚ ℚ⟮z⟯ = n.totient := by
  letI : NeZero n := ⟨hn⟩
  letI : IsCyclotomicExtension {n} ℚ ℚ⟮z⟯ := cyclo_adjoin hz
  exact IsCyclotomicExtension.finrank _ (cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))

private theorem degree_adjoin_in {K : IntermediateField ℚ ℂ} (x : K) :
    Module.finrank ℚ ℚ⟮x.val⟯ = Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) := by
  letI : Algebra ℚ K := K.algebra'
  rw [← IntermediateField.lift_adjoin_simple ℚ K x]
  exact (liftAlgEquiv _).toLinearEquiv.finrank_eq.symm

private theorem simple_in_top (z : ℂ) :
    IntermediateField.adjoin ℚ ({AdjoinSimple.gen ℚ z} : Set ℚ⟮z⟯) = ⊤ := by
  let K := ℚ⟮z⟯
  letI : Algebra ℚ K := K.algebra'
  change IntermediateField.adjoin ℚ ({AdjoinSimple.gen ℚ z} : Set K) = ⊤
  apply IntermediateField.lift_injective K
  rw [IntermediateField.lift_adjoin_simple]
  exact (IntermediateField.lift_top ℚ K).symm

private theorem quad_degree {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] {x : L} (hx : K⟮x⟯ = ⊤) (a b : K)
    (hroot : x^2 - algebraMap K L a * x + algebraMap K L b = 0) :
    Module.finrank K L ≤ 2 := by
  let p : K[X] := X^2 - C a * X + C b
  have hp : p.natDegree = 2 := by
    have hlt : (C a * X).degree < (X^2 : K[X]).degree := by
      have hle : (C a * X : K[X]).degree ≤ (1 : WithBot ℕ) := by
        calc
          _ ≤ (C a).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (by simp)
          _ = 1 := zero_add _
      rw [degree_pow, degree_X]
      exact hle.trans_lt (by norm_num)
    have hc : (C b).degree < (X^2 - C a * X : K[X]).degree := by
      rw [degree_sub_eq_left_of_degree_lt hlt]
      rw [degree_pow, degree_X]
      exact (degree_C_le : (C b : K[X]).degree ≤ 0).trans_lt (by norm_num)
    have hdeg : p.degree = (2 : WithBot ℕ) := by
      dsimp [p]
      rw [degree_add_eq_left_of_degree_lt hc, degree_sub_eq_left_of_degree_lt hlt,
        degree_pow, degree_X]
      norm_num
    exact natDegree_eq_of_degree_eq_some hdeg
  have hnz : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  have hpd : minpoly K x ∣ p := minpoly.dvd _ _ (by simpa [p] using hroot)
  have hfin := IntermediateField.adjoin.finrank (IsIntegral.of_finite K x)
  rw [hx] at hfin
  have hbound := natDegree_le_of_dvd hpd hnz
  have he := (IntermediateField.topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).toLinearEquiv.finrank_eq
  rw [← he, hfin, hp] at *
  exact hbound

private def realSubfield : IntermediateField ℚ ℂ :=
  ((IsScalarTower.toAlgHom ℚ ℝ ℂ) : ℝ →ₐ[ℚ] ℂ).fieldRange

private theorem not_real_root {z : ℂ} {n : ℕ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) :
    z ∉ realSubfield := by
  intro h
  obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.mp h
  change (x : ℂ) = z at hx
  have nz := powRoot hz (by omega)
  rw [← hx, Complex.norm_real, Real.norm_eq_abs] at nz
  have ha : x^2 = 1 := by
    rcases abs_cases x with ⟨hh, _⟩ | ⟨hh, _⟩ <;> rw [hh] at nz <;> nlinarith
  have hp : z^2 = 1 := by rw [← hx, ← Complex.ofReal_pow, ha, Complex.ofReal_one]
  exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) (hz.dvd_of_pow_eq_one 2 hp))

private theorem pair_adjoin {z : ℂ} {n : ℕ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) :
    ℚ⟮pairValue (rootPair z)⟯ = ℚ⟮rootPair z⟯ := by
  let K := ℚ⟮z⟯
  letI : Algebra ℚ K := K.algebra'
  letI : NeZero n := ⟨by omega⟩
  letI : IsCyclotomicExtension {n} ℚ K := cyclo_adjoin hz
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (root_integral (by omega) hz.pow_eq_one)
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  let u : K := AdjoinSimple.gen ℚ z
  let x : K := u + u⁻¹
  let y : K := (x+2)/(2-x)^3
  have hy : y ∈ ℚ⟮x⟯ := by
    have hx := mem_adjoin_simple_self ℚ x
    exact div_mem (add_mem hx (by norm_num)) (pow_mem (sub_mem (by norm_num) hx) _)
  have hx : x ∈ ℚ⟮y⟯ := by
    rw [← IsGalois.fixedField_fixingSubgroup (ℚ⟮y⟯)]
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have he := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ y
      (mem_adjoin_simple_self ℚ y)
    have hu : IsPrimitiveRoot u n :=
      (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hz
    have hu' : IsPrimitiveRoot (K.val (σ u)) n :=
      (hu.map_of_injective σ.injective).map_of_injective K.val.injective
    have ht : pairValue (rootPair (K.val (σ u))) = pairValue (rootPair z) := by
      have h := congrArg K.val he
      have hσ2 : σ (2 : K) = 2 := by
        rw [show (2 : K) = 1+1 by norm_num, map_add, map_one]
      have hK2 : K.val (2 : K) = 2 := by
        rw [show (2 : K) = 1+1 by norm_num, map_add, map_one]
        norm_num
      norm_num [y, x, u, pairValue, rootPair, map_div₀, map_pow, map_inv₀,
        hσ2, hK2] at h ⊢
      exact h
    have heq := pairValue_inj (powRoot hu' (NeZero.ne n)) (powRoot hz (NeZero.ne n))
      (hu'.ne_one (by omega)) (hz.ne_one (by omega)) ht
    apply K.val.injective
    simpa [x, u, rootPair, map_inv₀] using heq
  have hxy : ℚ⟮y⟯ = ℚ⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.mpr hy) (adjoin_simple_le_iff.mpr hx)
  have hh := congrArg (IntermediateField.lift (F := K)) hxy
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_adjoin_simple] at hh
  exact hh

private theorem pair_degree {z : ℂ} {n : ℕ} (hn : 2 < n) (hz : IsPrimitiveRoot z n) :
    2 * Module.finrank ℚ ℚ⟮rootPair z⟯ = n.totient := by
  let K := ℚ⟮z⟯
  letI : Algebra ℚ K := K.algebra'
  letI : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (root_integral (by omega) hz.pow_eq_one)
  let u : K := AdjoinSimple.gen ℚ z
  let x : K := u + u⁻¹
  let E := ℚ⟮x⟯
  letI : Algebra ℚ E := E.algebra'
  letI : FiniteDimensional E K := FiniteDimensional.right ℚ E K
  have hu : u ≠ 0 := by
    intro h
    have h' : z = 0 := congrArg K.val h
    have hp := hz.pow_eq_one
    rw [h', zero_pow (by omega : n ≠ 0)] at hp
    exact zero_ne_one hp
  have hprim : (IntermediateField.adjoin E ({u} : Set K)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ (simple_in_top z)
  let a : E := AdjoinSimple.gen ℚ x
  have hroot : u^2 - algebraMap E K a * u + algebraMap E K 1 = 0 := by
    change u^2 - (u+u⁻¹)*u + 1 = 0
    rw [add_mul, inv_mul_cancel₀ hu]
    ring
  have hle : Module.finrank E K ≤ 2 := quad_degree hprim a 1 hroot
  have huE : u ∉ E := by
    intro he
    have hm := (IntermediateField.mem_lift u).mpr he
    have hEq : IntermediateField.lift E = ℚ⟮rootPair z⟯ :=
      IntermediateField.lift_adjoin_simple ℚ K x
    rw [hEq] at hm
    have hsub : ℚ⟮rootPair z⟯ ≤ realSubfield := by
      apply adjoin_simple_le_iff.mpr
      rw [rootPair_real (powRoot hz (by omega))]
      exact AlgHom.mem_fieldRange.mpr ⟨2*z.re, rfl⟩
    exact not_real_root hn hz (hsub hm)
  have heq : Module.finrank E K = 2 := by
    have hp : 0 < Module.finrank E K := Module.finrank_pos
    by_contra hnot
    have he : Module.finrank E K = 1 := by omega
    have ht : E = ⊤ := IntermediateField.eq_of_le_of_finrank_eq' le_top
      (he.trans IntermediateField.finrank_top.symm)
    exact huE (ht ▸ IntermediateField.mem_top)
  have hmul := Module.finrank_mul_finrank ℚ E K
  have hE : Module.finrank ℚ E = Module.finrank ℚ ℚ⟮rootPair z⟯ :=
    (degree_adjoin_in x).symm
  have hK : Module.finrank ℚ K = n.totient := gcd_degree (by omega) hz
  rw [hE, heq, hK] at hmul
  rwa [Nat.mul_comm] at hmul

private theorem cyclo_contains {z a : ℂ} {M m : ℕ} [NeZero M] (hz : IsPrimitiveRoot z M)
    (hm : m ∣ M) (ha : a^m = 1) : a ∈ ℚ⟮z⟯ := by
  have hM : a^M = 1 := by
    obtain ⟨t, rfl⟩ := hm
    rw [pow_mul, ha, one_pow]
  obtain ⟨i, _, hi⟩ := hz.eq_pow_of_pow_eq_one hM
  rw [← hi]
  exact pow_mem (mem_adjoin_simple_self ℚ z) _

private theorem prime_sqrt {K : Type*} [Field K] [CharZero K] {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) {z j : K} (hz : IsPrimitiveRoot z p) (hj : j^2 = -1) :
    ∃ v : K, v^2 = p := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let χ := quadraticChar (ZMod p)
  let χK := χ.ringHomComp (Int.castRingHom K)
  let ψ := AddChar.zmodChar p hz.pow_eq_one
  have hchar : ringChar (ZMod p) ≠ 2 := (ZMod.ringChar_zmod_n p).substr hp2
  have hχK : χK ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := K))).2 (quadraticChar_ne_one hchar)
  have hg := gaussSum_sq hχK ((quadraticChar_isQuadratic _).comp _)
    (AddChar.zmodChar_primitive_of_primitive_root p hz)
  change gaussSum χK ψ ^ 2 = χK (-1) * ↑(Fintype.card (ZMod p)) at hg
  rw [ZMod.card] at hg
  have hclass := quadraticChar_dichotomy (F := ZMod p) (neg_ne_zero.mpr one_ne_zero)
  rcases hclass with h | h
  · use gaussSum χK ψ
    simpa [χK, χ, MulChar.ringHomComp_apply, h] using hg
  · use j * gaussSum χK ψ
    have h' : gaussSum χK ψ ^ 2 = -(p : K) := by
      simpa [χK, χ, MulChar.ringHomComp_apply, h] using hg
    rw [mul_pow, hj, h']
    ring

private theorem odd_sqrt_in_cyclo {N : ℕ} (hN : 0 < N) (hodd : Odd N) {z : ℂ}
    (hz : IsPrimitiveRoot z (4*N)) : ∃ t ∈ ℚ⟮z⟯, t^2 = (N : ℂ) := by
  let K := ℚ⟮z⟯
  letI : NeZero (4*N) := ⟨by omega⟩
  have hI : Complex.I ∈ K :=
    cyclo_contains hz (dvd_mul_right 4 N) Complex.isPrimitiveRoot_I.pow_eq_one
  let j : K := ⟨Complex.I, hI⟩
  have hj : j^2 = -1 := K.val.injective (by simpa [j] using Complex.I_sq)
  have haux : ∀ a : ℕ, a ∣ N → ∃ u : K, u^2 = a := by
    intro a
    induction a using Nat.recOnMul with
    | zero => simp [hN.ne']
    | one => intro _; exact ⟨1, by simp⟩
    | prime p hp =>
      intro hd
      have hp2 : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ hd)
      let r := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / p)
      have hr : IsPrimitiveRoot r p := Complex.isPrimitiveRoot_exp p hp.ne_zero
      have hrK : r ∈ K := cyclo_contains hz (dvd_mul_of_dvd_right hd 4) hr.pow_eq_one
      let rK : K := ⟨r, hrK⟩
      have hrK' : IsPrimitiveRoot rK p :=
        (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hr
      exact prime_sqrt hp hp2 hrK' hj
    | mul a b ha hb =>
      intro hd
      obtain ⟨u, hu⟩ := ha ((dvd_mul_right a b).trans hd)
      obtain ⟨v, hv⟩ := hb ((dvd_mul_left b a).trans hd)
      exact ⟨u*v, by simp [mul_pow, hu, hv, Nat.cast_mul]⟩
  obtain ⟨t, ht⟩ := haux N dvd_rfl
  exact ⟨t.val, t.property, by simpa using congrArg K.val ht⟩

private theorem primitive_eighth {x : ℂ} (hx : x^4 = -1) : IsPrimitiveRoot x 8 := by
  have h8 : x^8 = 1 := by rw [show (8 : ℕ) = 4*2 by decide, pow_mul, hx]; norm_num
  have hd := orderOf_dvd_of_pow_eq_one h8
  have hnot : ¬ orderOf x ∣ 4 := by
    intro h
    have he : x^4 = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    rw [hx] at he
    norm_num at he
  have he : orderOf x = 8 := by
    have hlet : orderOf x ≤ 8 := Nat.le_of_dvd (by decide) hd
    have hfin : ∀ k : Fin 9, k.val ∣ 8 → ¬ k.val ∣ 4 → k.val = 8 := by decide
    exact hfin ⟨orderOf x, by omega⟩ hd hnot
  exact he ▸ IsPrimitiveRoot.orderOf x

private theorem no_sqrt_two_in_odd_cyclo {N : ℕ} (hN : 0 < N) (hodd : Odd N) {z : ℂ}
    (hz : IsPrimitiveRoot z (4*N)) {s : ℂ} (hs : s^2 = 2) : s ∉ ℚ⟮z⟯ := by
  intro hsm
  let K := ℚ⟮z⟯
  letI : NeZero (4*N) := ⟨by omega⟩
  letI : FiniteDimensional ℚ K :=
    IntermediateField.adjoin.finiteDimensional (root_integral (by omega) hz.pow_eq_one)
  have hI : Complex.I ∈ K :=
    cyclo_contains hz (dvd_mul_right 4 N) Complex.isPrimitiveRoot_I.pow_eq_one
  let ξ := (1+Complex.I)/s
  have hξ : ξ ∈ K := div_mem (add_mem (by simp) hI) hsm
  have hξ2 : ξ^2 = Complex.I := by
    rw [div_pow, hs]
    have hh : (1+Complex.I)^2 = 2 * Complex.I := by
      calc
        _ = 1 + 2*Complex.I + Complex.I^2 := by ring
        _ = _ := by rw [Complex.I_sq]; ring
    rw [hh]
    ring
  have hξ4 : ξ^4 = -1 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hξ2, Complex.I_sq]
  have hzK : IsPrimitiveRoot (AdjoinSimple.gen ℚ z) (4*N) :=
    (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp hz
  have hξK : IsPrimitiveRoot (⟨ξ, hξ⟩ : K) 8 :=
    (IsPrimitiveRoot.map_iff_of_injective (f := K.val) K.val.injective).mp (primitive_eighth hξ4)
  have hbound := hzK.lcm_totient_le_finrank hξK
    (cyclotomic.irreducible_rat (Nat.lcm_pos (by omega) (by decide)))
  have hco : N.Coprime 2 := Nat.coprime_two_right.mpr hodd
  have hlcm : (4*N).lcm 8 = 8*N := by
    calc
      _ = Nat.lcm (4*N) (4*2) := rfl
      _ = 4 * (N.lcm 2) := Nat.lcm_mul_left _ _ _
      _ = _ := by rw [hco.lcm_eq_mul]; omega
  have heven : Even (4*N) := ⟨2*N, by omega⟩
  rw [hlcm, show 8*N = 2*(4*N) by omega, Nat.totient_two_mul_of_even heven,
    gcd_degree (by omega) hz] at hbound
  have hφ := Nat.totient_pos.mpr (show 0 < 4*N by omega)
  omega

private theorem adjoin_quad {a : ℂ} (ha : IsIntegral ℚ a) :
    (a ∈ ℚ⟮a^2⟯ ∧ Module.finrank ℚ ℚ⟮a⟯ = Module.finrank ℚ ℚ⟮a^2⟯) ∨
      Module.finrank ℚ ℚ⟮a⟯ = 2 * Module.finrank ℚ ℚ⟮a^2⟯ := by
  let K := ℚ⟮a⟯
  letI : Algebra ℚ K := K.algebra'
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional ha
  let u : K := AdjoinSimple.gen ℚ a
  let E := ℚ⟮u^2⟯
  letI : Algebra ℚ E := E.algebra'
  letI : FiniteDimensional E K := FiniteDimensional.right ℚ E K
  have hprim : (IntermediateField.adjoin E ({u} : Set K)) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ (simple_in_top a)
  have hE : Module.finrank ℚ E = Module.finrank ℚ ℚ⟮a^2⟯ :=
    (degree_adjoin_in (u^2)).symm
  by_cases mem : u ∈ E
  · have htop : E = ⊤ := by
      have hle : (ℚ⟮u⟯ : IntermediateField ℚ K) ≤ E := adjoin_simple_le_iff.mpr mem
      have htop : (ℚ⟮u⟯ : IntermediateField ℚ K) = ⊤ := simple_in_top a
      exact le_antisymm le_top (htop ▸ hle)
    have hmem := (IntermediateField.mem_lift u).mpr mem
    rw [show IntermediateField.lift E = ℚ⟮a^2⟯ from
      IntermediateField.lift_adjoin_simple ℚ K (u^2)] at hmem
    refine Or.inl ⟨hmem, ?_⟩
    rw [← hE, htop]
    exact (IntermediateField.topEquiv : (⊤ : IntermediateField ℚ K) ≃ₐ[ℚ] K).toLinearEquiv.finrank_eq.symm
  · let b : E := AdjoinSimple.gen ℚ (u^2)
    have hroot : u^2 - algebraMap E K 0 * u + algebraMap E K (-b) = 0 := by
      simp [b, AdjoinSimple.gen]
    have hle := quad_degree hprim 0 (-b) hroot
    have hp : 0 < Module.finrank E K := Module.finrank_pos
    have htwo : Module.finrank E K = 2 := by
      by_contra hn
      have h1 : Module.finrank E K = 1 := by omega
      have ht := IntermediateField.eq_of_le_of_finrank_eq' (E := ⊤) le_top
        (h1.trans IntermediateField.finrank_top.symm)
      exact mem (ht ▸ IntermediateField.mem_top)
    right
    have hmul := Module.finrank_mul_finrank ℚ E K
    rw [hE, htwo, Nat.mul_comm] at hmul
    exact hmul.symm

private theorem adjoin_rational_mul {a : ℂ} (b : ℚ) (hb : b ≠ 0) :
    ℚ⟮(b : ℂ) * a⟯ = ℚ⟮a⟯ := by
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact mul_mem (IntermediateField.algebraMap_mem _ b) (mem_adjoin_simple_self ℚ a)
  · have h : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    have eq : a = ((b⁻¹ : ℚ) : ℂ) * ((b : ℂ) * a) := by
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]
    have hmul := mul_mem (IntermediateField.algebraMap_mem (ℚ⟮(b : ℂ) * a⟯) b⁻¹)
      (mem_adjoin_simple_self ℚ ((b : ℂ) * a))
    exact Eq.mp (congrArg (fun x : ℂ => x ∈ ℚ⟮(b : ℂ) * a⟯) eq.symm) hmul

private theorem square_formula {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (Complex.I * (Real.sqrt (2 / (N : ℝ)) : ℂ) * z * (z+1) / (1-z)^3)^2 =
      ((2 / (N : ℚ) : ℚ) : ℂ) * pairValue (rootPair z) := by
  have hr : (Real.sqrt (2 / (N : ℝ)) : ℂ)^2 = ((2 / (N : ℚ) : ℚ) : ℂ) := by
    push_cast
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have h₁ : (z+1)^2 = z*(rootPair z + 2) := by
    unfold rootPair
    field_simp
    ring
  have h₂ : (1-z)^2 = -z*(2-rootPair z) := by
    unfold rootPair
    field_simp
    ring
  have hden : 2-rootPair z ≠ 0 := fun h => hd (by
    have := h₂
    rw [h, mul_zero, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)] at this
    exact this)
  rw [div_pow, mul_pow, mul_pow, mul_pow, Complex.I_sq, hr, h₁, ← pow_mul,
    show (3 : ℕ)*2 = 2*3 by decide, pow_mul, h₂]
  dsimp [pairValue]
  field_simp [hz0, hden]

private theorem mode_primitive {N k : ℕ} (hk : Odd k) (hk0 : 0 < k) (hkN : k < N) :
    IsPrimitiveRoot (modeRoot N k) (2 * (N / N.gcd k)) := by
  let d := N.gcd k
  let m := N/d
  let u := k/d
  have hN : 0 < N := by omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hN
  have hm : m*d = N := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hu : u*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hm0 : 0 < m := by
    by_contra! h
    have he : m = 0 := Nat.eq_zero_of_le_zero h
    exact hN.ne' (by simpa [he] using hm.symm)
  have huodd : Odd u := hk.of_dvd_nat ⟨d, hu.symm⟩
  have hcop : u.Coprime m := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hp := Complex.isPrimitiveRoot_exp_of_coprime u (2*m) (by omega)
    (huodd.coprime_two_right.mul_right hcop)
  convert hp using 1
  unfold modeRoot
  push_cast
  have hmc : (m : ℂ) * d = N := by exact_mod_cast hm
  have huc : (u : ℂ) * d = k := by exact_mod_cast hu
  rw [← hmc, ← huc]
  congr 1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
  field_simp

private theorem odd_case_excludes_square {N m : ℕ} (hN : 0 < N) (hNodd : Odd N)
    (hmN : m ∣ N) {z : ℂ} (hz : IsPrimitiveRoot z (2*m)) (hm : 1 < m)
    {c : ℂ} (hc : c = Complex.I * (Real.sqrt (2 / (N : ℝ)) : ℂ) * z * (z+1) / (1-z)^3)
    (hfield : ℚ⟮c^2⟯ = ℚ⟮rootPair z⟯) :
    c ∉ ℚ⟮c^2⟯ := by
  intro hmem
  let a := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (4*N : ℕ))
  have ha : IsPrimitiveRoot a (4*N) := Complex.isPrimitiveRoot_exp _ (by omega)
  letI : NeZero (4*N) := ⟨by omega⟩
  let K := ℚ⟮a⟯
  have hzK : z ∈ K := by
    apply cyclo_contains ha _ hz.pow_eq_one
    obtain ⟨j, hj⟩ := hmN
    rw [hj]
    exact ⟨2*j, by ring⟩
  have hI : Complex.I ∈ K :=
    cyclo_contains ha (dvd_mul_right 4 N) Complex.isPrimitiveRoot_I.pow_eq_one
  have hw : rootPair z ∈ K := add_mem hzK (inv_mem hzK)
  have hcK : c ∈ K := by
    rw [hfield] at hmem
    exact adjoin_simple_le_iff.mpr hw hmem
  let b := Complex.I * z * (z+1) / (1-z)^3
  have hbK : b ∈ K := div_mem (mul_mem (mul_mem hI hzK) (add_mem hzK (by simp)))
    (pow_mem (sub_mem (by simp) hzK) _)
  have hzn : z ≠ 0 := by
    intro he
    have hh := hz.pow_eq_one
    rw [he, zero_pow (by omega : 2*m ≠ 0)] at hh
    exact zero_ne_one hh
  have hzneg : z ≠ -1 := by
    intro he
    have h := hz.dvd_of_pow_eq_one 2 (by rw [he]; norm_num)
    have := Nat.le_of_dvd (by decide) h
    omega
  have hz1 := hz.ne_one (by omega)
  have hb0 : b ≠ 0 := by
    dsimp [b]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hzn) (by
        intro h
        exact hzneg (eq_neg_of_add_eq_zero_left h)))
      (pow_ne_zero _ (sub_ne_zero.mpr hz1.symm))
  let s : ℂ := Real.sqrt (2 / (N : ℝ))
  have hc' : c = s*b := by
    dsimp [s, b]
    rw [hc]
    ring
  have hb := div_mem hcK hbK
  rw [hc', mul_div_cancel_right₀ _ hb0] at hb
  obtain ⟨t, htK, ht⟩ := odd_sqrt_in_cyclo hN hNodd ha
  have hst : (s*t)^2 = 2 := by
    have hs : s^2 = (2 : ℂ) / (N : ℂ) := by
      dsimp [s]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      rfl
    rw [mul_pow, hs, ht]
    have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  exact no_sqrt_two_in_odd_cyclo hN hNodd ha hst (mul_mem hb htK)

private theorem dichotomy : type_of% @OMA.S_arxiv_2608_11372.main := by
  intro N k hN hk hk1 hkN hd
  let d := N.gcd k
  let m := N/d
  let z := modeRoot N k
  let c := coefficient N k
  change Module.finrank ℚ ℚ⟮c⟯ = m.totient ∨
    Module.finrank ℚ ℚ⟮c⟯ = 2*m.totient
  have hN' : 0 < N := by omega
  have hk' : 0 < k := by omega
  have hdm : m*d = N := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  let u := k/d
  have hdu : u*d = k := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hu : 0 < u := by
    by_contra! h
    have he : u = 0 := Nat.eq_zero_of_le_zero h
    exact hk'.ne' (by simpa [he] using hdu.symm)
  have hm : 1 < m := by
    have hlt : u*d < m*d := by rw [hdu, hdm]; exact hkN
    have h := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hz : IsPrimitiveRoot z (2*m) := mode_primitive hk hk' hkN
  have hz0 : z ≠ 0 := by
    intro he
    have hh := hz.pow_eq_one
    rw [he, zero_pow (by omega : 2*m ≠ 0)] at hh
    exact zero_ne_one hh
  have hc : c = Complex.I * (Real.sqrt (2 / (N : ℝ)) : ℂ) * z * (z+1) / (1-z)^3 := by
    simp [c, coefficient, hk, z]
  have hfield : ℚ⟮c^2⟯ = ℚ⟮rootPair z⟯ := by
    rw [hc, square_formula hN' hz0 (hz.ne_one (by omega)),
      adjoin_rational_mul _ (by positivity), pair_adjoin (by omega) hz]
  have hsq := pair_degree (by omega) hz
  rw [← hfield] at hsq
  let K := ℚ⟮z⟯
  letI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional
    (root_integral (by omega) hz.pow_eq_one)
  have hsK : c^2 ∈ K := by
    have hw : rootPair z ∈ K :=
      add_mem (mem_adjoin_simple_self ℚ z) (inv_mem (mem_adjoin_simple_self ℚ z))
    have hp : ℚ⟮c^2⟯ ≤ K := hfield ▸ adjoin_simple_le_iff.mpr hw
    exact hp (mem_adjoin_simple_self ℚ _)
  have hcInt : IsIntegral ℚ c :=
    IsIntegral.of_pow (show 0 < (2 : ℕ) by decide)
      ((IsIntegral.of_finite ℚ (⟨c^2, hsK⟩ : K)).map K.val)
  have hcases := adjoin_quad hcInt
  rcases Nat.even_or_odd m with hme | hmo
  · rw [Nat.totient_two_mul_of_even hme] at hsq
    have e : Module.finrank ℚ ℚ⟮c^2⟯ = m.totient := by omega
    rcases hcases with h | h
    · exact Or.inl (h.2.trans e)
    · exact Or.inr (by rw [h, e])
  · rw [Nat.totient_two_mul_of_odd hmo] at hsq
    have hdodd : Odd d := hk.of_dvd_nat (Nat.gcd_dvd_right _ _)
    have hNodd : Odd N := hdm ▸ hmo.mul hdodd
    have hno := odd_case_excludes_square hN' hNodd ⟨d, hdm.symm⟩ hz hm hc hfield
    rcases hcases with h | h
    · exact (hno h.1).elim
    · exact Or.inl (h.trans hsq)

end

end Landscape

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11372.main := Landscape.dichotomy
