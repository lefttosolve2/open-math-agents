import OMAStatements.S_mo_424378
import Mathlib

open OMA.S_mo_424378
open scoped BigOperators

namespace TorusExtension
noncomputable section

private def unitEquiv (F : Type) [Field F] : UnitsF F ≃ Fˣ where
  toFun x := Units.mk0 x.1 x.2
  invFun x := ⟨x, Units.ne_zero x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

local instance unitGroup (F : Type) [Field F] : CommGroup (UnitsF F) :=
  (unitEquiv F).commGroup

local instance torusGroup (F : Type) [Field F] (r : ℕ) : CommGroup (TorusPt F r) :=
  inferInstanceAs (CommGroup (Fin r → UnitsF F))

private theorem unit_one {F : Type} [Field F] : (1 : UnitsF F) = uOne := rfl
private theorem unit_mul {F : Type} [Field F] (a b : UnitsF F) : a * b = uMul a b := rfl
private theorem unit_inv {F : Type} [Field F] (a : UnitsF F) : a⁻¹ = uInv a := rfl

private theorem unit_nat {F : Type} [Field F] (a : UnitsF F) (n : ℕ) :
    uPowNat a n = a ^ n := by
  induction n with
  | zero => rw [uPowNat, pow_zero, unit_one]
  | succ n ih => rw [uPowNat, ih, ← unit_mul, pow_succ']

private theorem unit_int {F : Type} [Field F] (a : UnitsF F) (n : ℤ) :
    uPow a n = a ^ n := by
  cases n with
  | ofNat n => rw [uPow, unit_nat, Int.ofNat_eq_natCast, zpow_natCast]
  | negSucc n => rw [uPow, ← unit_inv, unit_nat, zpow_negSucc]

private theorem unit_prod {F : Type} [Field F] {n : ℕ} (a : Fin n → UnitsF F) :
    prodUnits a = ∏ i, a i := by
  induction n with
  | zero => simp [prodUnits, unit_one]
  | succ n ih => rw [prodUnits, ← unit_mul, ih, Fin.prod_univ_succ]; rfl

private theorem torus_prod {F : Type} [Field F] {r n : ℕ} (a : Fin n → TorusPt F r) :
    prodTorus a = ∏ i, a i := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [prodTorus, ih]
    exact (Fin.prod_univ_succ a).symm

private theorem int_sum {n : ℕ} (a : Fin n → ℤ) : sumInt a = ∑ i, a i := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt, ih, Fin.sum_univ_succ]; rfl

private def Target {A : Type} (_ : AbGroup A) := A
private def Domain {G : Type} (_ : GrpStruct G) := G

local instance targetGroup {A : Type} (ab : AbGroup A) : CommGroup (Target ab) where
  one := ab.one
  mul := ab.mul
  inv := ab.inv
  mul_assoc := ab.mul_assoc
  one_mul := ab.one_mul
  mul_one a := (ab.mul_comm a ab.one).trans (ab.one_mul a)
  inv_mul_cancel a := (ab.mul_comm (ab.inv a) a).trans (ab.mul_inv a)
  mul_comm := ab.mul_comm

local instance domainGroup {G : Type} (grp : GrpStruct G) : Group (Domain grp) where
  one := grp.one
  mul := grp.mul
  inv := grp.inv
  mul_assoc := grp.mul_assoc
  one_mul := grp.one_mul
  mul_one := grp.mul_one
  inv_mul_cancel := grp.inv_mul

private def torusHom {F : Type} [Field F] {r : ℕ} {A : Type} {ab : AbGroup A}
    (θ : TorusChar F r ab) : TorusPt F r →* Target ab :=
  { toFun := θ.toFun, map_one' := θ.map_one, map_mul' := θ.map_mul }

private def groupHom {G A : Type} {grp : GrpStruct G} {ab : AbGroup A}
    (χ : GroupChar grp ab) : Domain grp →* Target ab :=
  { toFun := χ.toFun, map_one' := χ.map_one, map_mul' := χ.map_mul }

private def unitsHom {F A : Type} [Field F] {ab : AbGroup A} (θ : UnitsF F → A)
    (h1 : θ uOne = ab.one) (hm : ∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v)) :
    UnitsF F →* Target ab := { toFun := θ, map_one' := h1, map_mul' := hm }

private def evalHom {F : Type} [Field F] {r : ℕ} (α : Fin r → ℤ) :
    TorusPt F r →* UnitsF F where
  toFun := evalChar α
  map_one' := by
    change evalChar α (fun _ => 1) = 1
    simp [evalChar, unit_prod, unit_int]
  map_mul' s t := by
    change evalChar α (fun i => s i * t i) = evalChar α s * evalChar α t
    simp [evalChar, unit_prod, unit_int, mul_zpow, Finset.prod_mul_distrib]

private theorem eval_pair {F : Type} [Field F] {r : ℕ} (α lam : Fin r → ℤ) (u : UnitsF F) :
    evalChar α (evalCochar lam u) = u ^ pairing α lam := by
  simp only [evalChar, evalCochar, unit_prod, unit_int, ← zpow_mul, pairing, int_sum, mul_comm]
  let a := fun i => α i * lam i
  classical
  have aux (s : Finset (Fin r)) : (∏ i ∈ s, u ^ a i) = u ^ (∑ i ∈ s, a i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]
  exact aux Finset.univ

private def fieldEquiv {F : Type} {q : ℕ} (b : FinBij F q) : F ≃ Fin q :=
  ⟨b.toFun, b.invFun, b.left_inv, b.right_inv⟩

private theorem fieldCard {F : Type} {q : ℕ} [Fintype F] (b : FinBij F q) :
    Fintype.card F = q :=
  (Fintype.card_congr (fieldEquiv b)).trans (Fintype.card_fin q)

private theorem unit_card_pow {F : Type} [Field F] [DecidableEq F] {q : ℕ}
    (b : FinBij F q) (u : UnitsF F) : u ^ (q - 1) = 1 := by
  let : Fintype F := Fintype.ofEquiv (Fin q) (fieldEquiv b).symm
  have hc : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, fieldCard b]
  let e : UnitsF F ≃* Fˣ := ⟨unitEquiv F, fun _ _ => Units.ext rfl⟩
  apply e.injective
  rw [map_pow, map_one, ← hc]
  exact pow_card_eq_one

private theorem power_surj {F : Type} [Field F] [DecidableEq F] {q d : ℕ}
    (b : FinBij F q) (hd : Nat.Coprime d (q - 1)) (u : UnitsF F) :
    ∃ v : UnitsF F, v ^ d = u := by
  have h := Nat.gcd_eq_gcd_ab d (q - 1)
  rw [hd.gcd_eq_one] at h
  refine ⟨u ^ Nat.gcdA d (q - 1), ?_⟩
  calc
    _ = u ^ ((d : ℤ) * Nat.gcdA d (q - 1)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm]
    _ = u ^ ((d : ℤ) * Nat.gcdA d (q - 1)) *
        u ^ (((q - 1 : ℕ) : ℤ) * Nat.gcdB d (q - 1)) := by
      have hz : u ^ (((q - 1 : ℕ) : ℤ) * Nat.gcdB d (q - 1)) = 1 := by
        rw [zpow_mul, zpow_natCast, unit_card_pow b, one_zpow]
      rw [hz, mul_one]
    _ = u := by rw [← zpow_add, ← h, Int.natCast_one, zpow_one]

private theorem connected_coprime {r n p f : ℕ} (rd : SplitRootDatum r n)
    (hp : 2 ≤ p) (hf : 1 ≤ f) (h : HasConnectedCentre rd p) :
    AllRootsCoprime rd (p ^ f) := by
  intro j
  obtain ⟨m, lam, he⟩ := h j
  refine ⟨p ^ m, lam, Nat.Coprime.pow_left _ ?_, he⟩
  have hn : 1 ≤ p ^ f := Nat.one_le_pow _ _ (by omega)
  have hc : Nat.Coprime (p ^ f) (p ^ f - 1) := by
    apply (Nat.coprime_self_sub_right hn).2
    exact Nat.coprime_one_right _
  exact (Nat.coprime_pow_left_iff (by omega : 0 < f) p (p ^ f - 1)).mp hc

private theorem coroot_trivial {F : Type} [Field F] [DecidableEq F] {q r n : ℕ}
    (b : FinBij F q) (rd : SplitRootDatum r n) (hc : AllRootsCoprime rd q)
    {A : Type} {ab : AbGroup A} (θ : TorusChar F r ab) (hw : IsWeylInvariant rd θ) :
    ∀ t, InCorootTorus rd t → θ.toFun t = ab.one := by
  let h := torusHom θ
  have hz (j : Fin n) (u : UnitsF F) : h (evalCochar (rd.simpleCoroot j) u) = 1 := by
    obtain ⟨d, lam, hd, he⟩ := hc j
    obtain ⟨v, hv⟩ := power_surj b hd u⁻¹
    let t := evalCochar lam v
    have hh : uInv (evalChar (rd.simpleRoot j) t) = u := by
      rw [← unit_inv, eval_pair, he, Int.ofNat_eq_natCast, zpow_natCast, hv, inv_inv]
    have hi := hw j t
    change h (t * evalCochar (rd.simpleCoroot j)
      (uInv (evalChar (rd.simpleRoot j) t))) = h t at hi
    rw [map_mul, hh] at hi
    exact mul_left_cancel (hi.trans (mul_one (h t)).symm)
  rintro t ⟨u, rfl⟩
  change h _ = 1
  rw [torus_prod, map_prod]
  simp [hz]

private theorem extend {F : Type} [Field F] {r n : ℕ} {rd : SplitRootDatum r n}
    {G A : Type} {ab : AbGroup A} (srg : SplitReductiveGroup F r n rd G)
    (θ : TorusChar F r ab) (hz : ∀ t, InCorootTorus rd t → θ.toFun t = ab.one) :
    ∃ χ : GroupChar srg.grp ab, Extends srg θ χ ∧ ∀ s, srg.Gsc s → χ.toFun s = ab.one := by
  let N : Subgroup (Domain srg.grp) :=
    { carrier := srg.Gsc, one_mem' := srg.Gsc_one, mul_mem' := srg.Gsc_mul _ _,
      inv_mem' := srg.Gsc_inv _ }
  let : N.Normal := ⟨fun x hx g => srg.Gsc_normal g x hx⟩
  let i : TorusPt F r →* Domain srg.grp :=
    { toFun := srg.ιT, map_one' := srg.ιT_one, map_mul' := srg.ιT_mul }
  let Q := QuotientGroup.mk' N
  let π := Q.comp i
  have hsur : Function.Surjective π := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨t, s, hs, hg⟩ := srg.bruhat_factor g
    let s' : Domain srg.grp := s
    have hg' : g = i t * s' := hg
    have hs' : Q s' = 1 := (QuotientGroup.eq_one_iff (N := N) s').2 hs
    refine ⟨t, ?_⟩
    change Q (i t) = Q g
    rw [hg', map_mul, hs', mul_one]
  let h := torusHom θ
  have hk : π.ker ≤ h.ker := by
    intro t ht
    exact hz t ((srg.torus_inter_Gsc t).1 ((QuotientGroup.eq_one_iff (i t)).1 ht))
  let e := QuotientGroup.quotientKerEquivOfSurjective π hsur
  let c := (QuotientGroup.lift π.ker h hk).comp (e.symm.toMonoidHom.comp Q)
  refine ⟨⟨c, c.map_one, c.map_mul⟩, ?_, ?_⟩
  · intro t
    change (QuotientGroup.lift π.ker h hk) (e.symm (π t)) = h t
    have he : e (QuotientGroup.mk' π.ker t) = π t := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  · intro s hs
    change c s = 1
    have he : Q s = 1 := (QuotientGroup.eq_one_iff (N := N) s).2 hs
    change (QuotientGroup.lift π.ker h hk) (e.symm (Q s)) = 1
    rw [he, map_one, map_one]

private theorem restrict_invariant {F : Type} [Field F] {r n : ℕ} {rd : SplitRootDatum r n}
    {G A : Type} {ab : AbGroup A} (srg : SplitReductiveGroup F r n rd G)
    (χ : GroupChar srg.grp ab) (h1 : χ.toFun (srg.ιT tOne) = ab.one)
    (hm : ∀ s t, χ.toFun (srg.ιT (tMul s t)) =
      ab.mul (χ.toFun (srg.ιT s)) (χ.toFun (srg.ιT t))) :
    IsWeylInvariant rd (⟨fun t => χ.toFun (srg.ιT t), h1, hm⟩ : TorusChar F r ab) := by
  intro j t
  obtain ⟨g, hg⟩ := srg.weyl_lift j
  let c := groupHom χ
  change c (srg.ιT (weylRefl rd j t)) = c (srg.ιT t)
  let g' : Domain srg.grp := g
  let x : Domain srg.grp := srg.ιT t
  have he : g' * x * g'⁻¹ = srg.ιT (weylRefl rd j t) := hg t
  rw [← he, map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

private theorem unique_extension {F : Type} [Field F] {r n : ℕ} {rd : SplitRootDatum r n}
    {G A : Type} {ab : AbGroup A} (srg : SplitReductiveGroup F r n rd G)
    (hz : ∀ (χ : GroupChar srg.grp ab) s, srg.Gsc s → χ.toFun s = ab.one)
    (θ : TorusChar F r ab) (χ₁ χ₂ : GroupChar srg.grp ab)
    (h₁ : Extends srg θ χ₁) (h₂ : Extends srg θ χ₂) (g : G) :
    χ₁.toFun g = χ₂.toFun g := by
  obtain ⟨t, s, hs, rfl⟩ := srg.bruhat_factor g
  rw [χ₁.map_mul, χ₂.map_mul, h₁ t, h₂ t, hz χ₁ s hs, hz χ₂ s hs]

private def unitValue {F : Type} [Field F] : UnitsF F →* F where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem odd_two_ne_zero {F : Type} [Field F] {q : ℕ}
    (b : FinBij F q) (ho : q % 2 = 1) : (2 : F) ≠ 0 := by
  let : Fintype F := Fintype.ofEquiv (Fin q) (fieldEquiv b).symm
  intro h
  have hc : ringChar F = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two (by exact_mod_cast h)
  have he := (FiniteField.even_card_iff_char_two (F := F)).mp hc
  rw [fieldCard b] at he
  omega

private theorem quadratic {F : Type} [Field F] [DecidableEq F] {q : ℕ}
    (b : FinBij F q) (hq : 3 ≤ q) (ho : q % 2 = 1) :
    ∃ ε : UnitsF F →* Target signAbGroup, ∃ u, ε u = true := by
  let : Fintype F := Fintype.ofEquiv (Fin q) (fieldEquiv b).symm
  let m := (q - 1) / 2
  have hm : 2 * m = q - 1 := by dsimp [m]; omega
  have h2 := odd_two_ne_zero b ho
  have hn : (-1 : F) ≠ 1 := by
    intro he
    apply h2
    linear_combination -he
  let a (u : UnitsF F) : F := unitValue (u ^ m)
  have ha (u : UnitsF F) : a u = 1 ∨ a u = -1 := by
    have hs : (a u)^2 = 1 := by
      dsimp [a]
      rw [← map_pow, ← pow_mul, mul_comm m 2, hm, unit_card_pow b, map_one]
    have hz : (a u - 1) * (a u + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by linear_combination h)
  let ε₀ (u : UnitsF F) : Bool := decide (a u ≠ 1)
  have hε : ∀ u v, ε₀ (u * v) = xor (ε₀ u) (ε₀ v) := by
    intro u v
    have he : a (u * v) = a u * a v := by simp [a, mul_pow]
    rcases ha u with hu | hu <;> rcases ha v with hv | hv <;>
      simp [ε₀, he, hu, hv, hn]
  let ε : UnitsF F →* Target signAbGroup :=
    { toFun := ε₀, map_one' := by change ε₀ 1 = false; simp [ε₀, a],
      map_mul' := hε }
  have hc : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, fieldCard b]
  obtain ⟨v, hv⟩ := exists_pow_ne_one_of_isCyclic (G := Fˣ)
    (k := m) (by omega) (by rw [Nat.card_eq_fintype_card, hc]; omega)
  let e : UnitsF F ≃* Fˣ := ⟨unitEquiv F, fun _ _ => Units.ext rfl⟩
  refine ⟨ε, e.symm v, ?_⟩
  change decide (a (e.symm v) ≠ 1) = true
  apply decide_eq_true
  intro h
  apply hv
  apply Units.ext
  have he : v ^ m = e (e.symm v ^ m) := by rw [map_pow, e.apply_symm_apply]
  rw [he]
  exact h

private theorem sign_square (a : Target signAbGroup) : a ^ (2 : ℤ) = 1 := by
  cases a <;> rfl

private theorem sign_even {M : Type} [Group M] (ε : M →* Target signAbGroup)
    (u : M) (k : ℤ) (hk : (2 : ℤ) ∣ k) : ε (u ^ k) = 1 := by
  obtain ⟨l, rfl⟩ := hk
  rw [map_zpow, zpow_mul, sign_square, one_zpow]

private theorem obstruction {F : Type} [Field F] [DecidableEq F] {q r n : ℕ}
    (b : FinBij F q) (hq : 3 ≤ q) (ho : q % 2 = 1) {rd : SplitRootDatum r n}
    {G : Type} (srg : SplitReductiveGroup F r n rd G)
    (j0 : Fin n) (η : Fin r → ℤ)
    (hr : ∀ lam, (2 : ℤ) ∣ pairing (rd.simpleRoot j0) lam)
    (hη : pairing η (rd.simpleCoroot j0) = 1)
    (hk : ∀ k, k ≠ j0 → (2 : ℤ) ∣ pairing η (rd.simpleCoroot k))
    (hz : ∀ (χ : GroupChar srg.grp signAbGroup) s, srg.Gsc s → χ.toFun s = false) :
    ∃ θ : TorusChar F r signAbGroup, IsWeylInvariant rd θ ∧
      ¬ ∃ χ : GroupChar srg.grp signAbGroup, Extends srg θ χ := by
  obtain ⟨ε, u, hu⟩ := quadratic b hq ho
  let c := ε.comp (evalHom η)
  let θ : TorusChar F r signAbGroup := ⟨c, c.map_one, c.map_mul⟩
  have he (j : Fin n) (v : UnitsF F) :
      c (evalCochar (rd.simpleCoroot j) v) = ε (v ^ pairing η (rd.simpleCoroot j)) :=
    congrArg ε (eval_pair η (rd.simpleCoroot j) v)
  refine ⟨θ, ?_, ?_⟩
  · intro j t
    let v := uInv (evalChar (rd.simpleRoot j) t)
    change c (t * evalCochar (rd.simpleCoroot j) v) = c t
    rw [map_mul, he]
    suffices ε (v ^ pairing η (rd.simpleCoroot j)) = 1 by rw [this, mul_one]
    by_cases hj : j = j0
    · subst j
      rw [hη, zpow_one]
      have hd (i : Fin r) : (2 : ℤ) ∣ rd.simpleRoot j0 i := by
        classical
        have h := hr (fun k => if k = i then 1 else 0)
        simpa [pairing, int_sum, mul_ite] using h
      let w : UnitsF F := ∏ i, t i ^ (rd.simpleRoot j0 i / 2)
      have hw : w ^ (2 : ℤ) = evalChar (rd.simpleRoot j0) t := by
        rw [← Finset.prod_zpow]
        simp only [evalChar, unit_prod, unit_int]
        congr 1
        funext i
        rw [← zpow_mul, Int.ediv_mul_cancel (hd i)]
      change ε (uInv (evalChar (rd.simpleRoot j0) t)) = 1
      rw [← hw, ← unit_inv, map_inv, sign_even ε w 2 (dvd_refl _), inv_one]
    · exact sign_even ε v _ (hk j hj)
  · rintro ⟨χ, hχ⟩
    let t := evalCochar (rd.simpleCoroot j0) u
    have ht : InCorootTorus rd t := by
      refine ⟨fun j => if j = j0 then u else 1, ?_⟩
      rw [torus_prod]
      classical
      rw [Finset.prod_eq_single j0]
      · simp [t]
      · intro j _ hj
        simp only [if_neg hj]
        funext i
        change uPow (1 : UnitsF F) (rd.simpleCoroot j i) = 1
        simp [unit_int]
      · simp
    have hfalse := hz χ (srg.ιT t) ((srg.torus_inter_Gsc t).2 ht)
    rw [hχ t] at hfalse
    change c t = false at hfalse
    rw [he, hη, zpow_one, hu] at hfalse
    contradiction

private def upper {F : Type} [Field F] (a : F) : SL2 F :=
  ⟨⟨1, a, 0, 1⟩, by simp [det2]⟩

private def lower {F : Type} [Field F] (a : F) : SL2 F :=
  ⟨⟨1, 0, a, 1⟩, by simp [det2]⟩

private theorem sl2_sign_diag {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (χ : GroupChar (sl2Grp F) signAbGroup) (u : UnitsF F) :
    χ.toFun (sl2Diag u) = false := by
  have hU (a : F) : χ.toFun (upper a) = false := by
    have he : (sl2Grp F).mul (upper (a / 2)) (upper (a / 2)) = upper a := by
      apply Subtype.ext
      simp only [sl2Grp, sl2Mul, mat2Mul, upper]
      congr 1 <;> simp [← two_mul]
      field_simp
    rw [← he, χ.map_mul]
    exact Bool.xor_self _
  have hL (a : F) : χ.toFun (lower a) = false := by
    have he : (sl2Grp F).mul (lower (a / 2)) (lower (a / 2)) = lower a := by
      apply Subtype.ext
      simp only [sl2Grp, sl2Mul, mat2Mul, lower]
      congr 1 <;> simp [← two_mul]
      field_simp
    rw [← he, χ.map_mul]
    exact Bool.xor_self _
  let a := u.1
  have ha : a ≠ 0 := u.2
  let m := (sl2Grp F).mul
  have he : m (m (m (upper (a - 1)) (lower 1)) (upper (a⁻¹ - 1))) (lower (-a)) =
      sl2Diag u := by
    apply Subtype.ext
    change (sl2Mul (sl2Mul (sl2Mul (upper (a - 1)) (lower 1))
      (upper (a⁻¹ - 1))) (lower (-a))).1 = (sl2Diag u).1
    change _ = Mat2.mk a 0 0 a⁻¹
    simp only [sl2Mul, mat2Mul, upper, lower]
    congr 1 <;> field_simp <;> ring
  change (sl2Grp F).mul ((sl2Grp F).mul ((sl2Grp F).mul (upper (a - 1))
    (lower 1)) (upper (a⁻¹ - 1))) (lower (-a)) = _ at he
  rw [← he, χ.map_mul, χ.map_mul, χ.map_mul, hU, hL, hU, hL]
  rfl

private theorem sl2_odd {F : Type} [Field F] [DecidableEq F] {q : ℕ}
    (b : FinBij F q) (hq : 3 ≤ q) (ho : q % 2 = 1) :
    ∃ θ : UnitsF F → Bool, θ uOne = false ∧
      (∀ u v, θ (uMul u v) = xor (θ u) (θ v)) ∧
      (∀ u, θ (uInv u) = θ u) ∧ (∃ u, θ u = true) ∧
      ¬ ∃ χ : GroupChar (sl2Grp F) signAbGroup, ∀ u, χ.toFun (sl2Diag u) = θ u := by
  obtain ⟨ε, u, hu⟩ := quadratic b hq ho
  refine ⟨ε, ε.map_one, ε.map_mul, ε.map_inv, ⟨u, hu⟩, ?_⟩
  rintro ⟨χ, hχ⟩
  have h := (hχ u).symm.trans (sl2_sign_diag (odd_two_ne_zero b ho) χ u)
  rw [hu] at h
  contradiction

private theorem invariant_square {F A : Type} [Field F] {ab : AbGroup A}
    (c : UnitsF F →* Target ab) (hi : ∀ u, c (uInv u) = c u) (u : UnitsF F) :
    c (u ^ (2 : ℕ)) = 1 := by
  have h : (c u)⁻¹ = c u := (map_inv c u).symm.trans (hi u)
  calc
    c (u ^ (2 : ℕ)) = c u * c u := by rw [pow_two, map_mul]
    _ = (c u)⁻¹ * c u := congrArg (fun x => x * c u) h.symm
    _ = 1 := inv_mul_cancel _

private theorem sl2_even {F : Type} [Field F] [DecidableEq F] {q : ℕ}
    (b : FinBij F q) (hq : 2 ≤ q) (he : q % 2 = 0)
    {A : Type} (ab : AbGroup A) (θ : UnitsF F → A)
    (h1 : θ uOne = ab.one) (hm : ∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v))
    (hi : ∀ u, θ (uInv u) = θ u) :
    (∀ u, θ u = ab.one) ∧ ∃ χ : GroupChar (sl2Grp F) ab,
      ∀ u, χ.toFun (sl2Diag u) = θ u := by
  let c := unitsHom θ h1 hm
  have hp : Nat.Coprime 2 (q - 1) := Nat.coprime_two_left.mpr ⟨(q - 1) / 2, by omega⟩
  have ht (u : UnitsF F) : θ u = ab.one := by
    obtain ⟨v, hv⟩ := power_surj b hp u
    change c u = 1
    rw [← hv, invariant_square c hi]
  exact ⟨ht, ⟨⟨fun _ => ab.one, rfl, fun _ _ => (ab.one_mul _).symm⟩,
    fun u => (ht u).symm⟩⟩

private def glDet {F : Type} [Field F] : GL2 F → UnitsF F :=
  fun x => ⟨det2 x.1, x.2⟩

private theorem pgl_extend {F A : Type} [Field F] (ab : AbGroup A) (θ : UnitsF F → A)
    (h1 : θ uOne = ab.one) (hm : ∀ u v, θ (uMul u v) = ab.mul (θ u) (θ v))
    (hi : ∀ u, θ (uInv u) = θ u) :
    ∃ χ : GroupChar (pgl2Grp F) ab, ∀ u, χ.toFun (pgl2Diag u) = θ u := by
  let c := unitsHom θ h1 hm
  let f : PGL2 F → Target ab := Quotient.lift (fun x => c (glDet x)) (by
    intro x y ⟨a, ha, hb, hc, hd⟩
    have hy : glDet y = a ^ (2 : ℕ) * glDet x := by
      rw [pow_two]
      apply Subtype.ext
      change det2 y.1 = a.1 * a.1 * det2 x.1
      simp only [det2, ha, hb, hc, hd]
      ring
    rw [hy, map_mul, invariant_square c hi, one_mul])
  refine ⟨⟨f, ?_, ?_⟩, ?_⟩
  · have h : glDet (gl2One : GL2 F) = 1 := by
      apply Subtype.ext
      simp [glDet, det2, gl2One, mat2One, unit_one, uOne]
    change c (glDet gl2One) = 1
    rw [h, map_one]
  · intro x y
    refine Quotient.inductionOn₂ x y (fun a b => ?_)
    have h : glDet (gl2Mul a b) = glDet a * glDet b := by
      apply Subtype.ext
      change det2 (mat2Mul a.1 b.1) = det2 a.1 * det2 b.1
      simp only [det2, mat2Mul]
      ring
    change c (glDet (gl2Mul a b)) = c (glDet a) * c (glDet b)
    rw [h, map_mul]
  · intro u
    have h : glDet (gl2Diag1 u) = u := by
      apply Subtype.ext
      simp [glDet, gl2Diag1, det2]
    change c (glDet (gl2Diag1 u)) = c u
    rw [h]

private def torusDet {F : Type} [Field F] {n : ℕ} : TorusPt F n →* UnitsF F where
  toFun := prodUnits
  map_one' := by
    change prodUnits (fun _ : Fin n => 1) = 1
    simp [unit_prod]
  map_mul' s t := by
    change prodUnits (fun i => s i * t i) = prodUnits s * prodUnits t
    rw [unit_prod (fun i => s i * t i), unit_prod s, unit_prod t]
    exact Finset.prod_mul_distrib (f := fun i => s i) (g := fun i => t i)

private def entry {F : Type} [Field F] {n : ℕ} (i : Fin n) (a : UnitsF F)
    (j : Fin n) : UnitsF F := if j = i then a else 1

private def basisHom {F : Type} [Field F] {n : ℕ} (i : Fin n) :
    UnitsF F →* TorusPt F n where
  toFun a := entry i a
  map_one' := by
    funext j
    change entry i (1 : UnitsF F) j = 1
    simp [entry]
  map_mul' a b := by
    funext j
    change entry i (a * b) j = entry i a j * entry i b j
    by_cases h : j = i <;> simp [entry, h]

private theorem basis_det {F : Type} [Field F] {n : ℕ} (i : Fin n) (u : UnitsF F) :
    torusDet (basisHom i u) = u := by
  change prodUnits (entry i u) = u
  rw [unit_prod, Finset.prod_eq_single i]
  · simp [entry]
  · intro j _ hj
    simp [entry, hj]
  · simp

private theorem torus_decomp {F : Type} [Field F] {n : ℕ} (t : TorusPt F n) :
    ∏ i, basisHom i (t i) = t := by
  funext j
  change (∏ i, entry i (t i) : Fin n → UnitsF F) j = t j
  rw [Finset.prod_apply, Finset.prod_eq_single j]
  · exact if_pos rfl
  · intro i _ hi
    simp [entry, Ne.symm hi]
  · simp

private theorem swap_basis {F : Type} [Field F] {n : ℕ} (i j : Fin n) (u : UnitsF F) :
    swapCoord i j (basisHom j u) = basisHom i u := by
  by_cases h : i = j
  · subst j
    funext k
    simp [swapCoord]
    split <;> simp_all
  · funext k
    change swapCoord i j (entry j u) k = entry i u k
    by_cases hk : k = i
    · subst k
      simp [swapCoord, entry]
    · by_cases hk' : k = j
      · subst k
        simp [swapCoord, entry, h, Ne.symm h]
      · simp [swapCoord, entry, hk, hk']

private theorem gl_extend {F : Type} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {G : Type} (grp : GrpStruct G) (detG : G → UnitsF F)
    (h1 : detG grp.one = uOne) (hm : ∀ x y, detG (grp.mul x y) = uMul (detG x) (detG y))
    (diagG : TorusPt F n → G) (hd : ∀ t, detG (diagG t) = prodUnits t)
    {A : Type} {ab : AbGroup A} (θ : TorusChar F n ab)
    (hs : ∀ i j t, θ.toFun (swapCoord i j t) = θ.toFun t) :
    ∃ χ : GroupChar grp ab, ∀ t, χ.toFun (diagG t) = θ.toFun t := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let h := torusHom θ
  let c := h.comp (basisHom i₀)
  let d : Domain grp →* UnitsF F :=
    { toFun := detG, map_one' := h1, map_mul' := hm }
  let χ := c.comp d
  refine ⟨⟨χ, χ.map_one, χ.map_mul⟩, ?_⟩
  intro t
  change c (detG (diagG t)) = h t
  rw [hd, unit_prod t, map_prod c (fun i => t i) Finset.univ]
  conv_rhs => rw [← torus_decomp t, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change h (basisHom i₀ (t i)) = h (basisHom i (t i))
  rw [← swap_basis i₀ i]
  exact hs i₀ i _

private theorem third_index {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  let s := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [hij.symm]
  have hc : s.card = n - 1 - 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hk
  exact ⟨k, hk.2, hk.1⟩

private theorem sl_trivial {F : Type} [Field F] {n : ℕ} (hn : 3 ≤ n)
    {A : Type} (ab : AbGroup A)
    (θ : {t : TorusPt F n // prodUnits t = uOne} → A)
    (hm : ∀ s t h1 h2 h3, θ ⟨tMul s t, h3⟩ = ab.mul (θ ⟨s, h1⟩) (θ ⟨t, h2⟩))
    (hs : ∀ (i j : Fin n) (t : TorusPt F n) (ht : prodUnits t = uOne)
      (hswap : prodUnits (swapCoord i j t) = uOne),
      θ ⟨swapCoord i j t, hswap⟩ = θ ⟨t, ht⟩) :
    ∀ t, θ t = ab.one := by
  let K := (torusDet (F := F) (n := n)).ker
  have hone : (θ (1 : K) : Target ab) = (1 : Target ab) := by
    let a : Target ab := θ (1 : K)
    have h0 : prodUnits (tOne : TorusPt F n) = uOne := (torusDet (F := F) (n := n)).map_one
    have hmul : tMul tOne tOne = (tOne : TorusPt F n) := one_mul (1 : TorusPt F n)
    have h00 : prodUnits (tMul tOne tOne : TorusPt F n) = uOne := by rw [hmul]; exact h0
    have hx : (⟨tMul tOne tOne, h00⟩ : K) = 1 := Subtype.ext hmul
    have he := hm tOne tOne h0 h0 h00
    change (θ (⟨tMul tOne tOne, h00⟩ : K) : Target ab) = a * a at he
    rw [hx] at he
    exact (mul_left_cancel ((mul_one a).trans he)).symm
  let h : K →* Target ab :=
    { toFun := θ, map_one' := hone, map_mul' := fun s t => hm s.1 t.1 s.2 t.2 _ }
  let e (i j : Fin n) (u : UnitsF F) : K :=
    ⟨basisHom i u / basisHom j u, by
      change torusDet (basisHom i u / basisHom j u) = 1
      rw [map_div, basis_det, basis_det, div_self']⟩
  have he (i j : Fin n) (u : UnitsF F) : h (e i j u) = 1 := by
    by_cases hij : i = j
    · subst j
      have hh : e i i u = 1 := Subtype.ext (div_self' _)
      rw [hh, map_one]
    obtain ⟨k, hki, hkj⟩ := third_index hn hij
    have swap : swapCoord i j (e j k u).1 = (e i k u).1 := by
      funext l
      change swapCoord i j (fun p => entry j u p / entry k u p) l =
        entry i u l / entry k u l
      by_cases hli : l = i
      · subst l
        simp [swapCoord, entry, Ne.symm hki, Ne.symm hkj]
      · by_cases hlj : l = j
        · subst l
          simp [swapCoord, entry, hij, Ne.symm hij, Ne.symm hki, Ne.symm hkj]
        · simp [swapCoord, entry, hli, hlj]
    have hswap : prodUnits (swapCoord i j (e j k u).1) = uOne := by
      rw [swap]
      exact (e i k u).2
    have hs' : h (e i k u) = h (e j k u) := by
      have hh := hs i j (e j k u).1 (e j k u).2 hswap
      have hz : (⟨swapCoord i j (e j k u).1, hswap⟩ : K) = e i k u := Subtype.ext swap
      change h (⟨swapCoord i j (e j k u).1, hswap⟩ : K) = h (e j k u) at hh
      rwa [hz] at hh
    have hh : e i j u * e j k u = e i k u := by
      apply Subtype.ext
      change (basisHom i u / basisHom j u) * (basisHom j u / basisHom k u) =
        basisHom i u / basisHom k u
      exact div_mul_div_cancel _ _ _
    have hhh := congrArg h hh
    rw [map_mul, hs'] at hhh
    exact mul_right_cancel (hhh.trans (one_mul _).symm)
  intro t
  let j : Fin n := ⟨0, by omega⟩
  let t' : K := t
  have hd : (∏ i, t'.1 i) = 1 := (unit_prod t'.1).symm.trans t'.2
  have hprod : ∏ i, e i j (t'.1 i) = t' := by
    apply Subtype.ext
    have hval : (↑(∏ i, e i j (t'.1 i)) : TorusPt F n) =
        ∏ i, (basisHom i (t'.1 i) / basisHom j (t'.1 i)) :=
      map_prod K.subtype _ _
    rw [hval, Finset.prod_div_distrib, torus_decomp]
    have hh := map_prod (basisHom j) (fun i => t'.1 i) Finset.univ
    rw [← hh, hd, map_one, div_one]
  change h t' = 1
  rw [← hprod, map_prod]
  simp [he]

end
end TorusExtension

open TorusExtension

theorem OMA.solution : type_of% @OMA.S_mo_424378.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro F _ _ q p f b hp hf hq r n rd G srg hc A ab
    refine ⟨?_, ?_, unique_extension srg⟩
    · intro θ hw
      subst q
      have hz := coroot_trivial b rd (connected_coprime rd hp hf hc) θ hw
      exact ⟨hz, extend srg θ hz⟩
    · intro χ
      exact restrict_invariant srg χ _ _
  · intro F _ _ q b _ r n rd G srg hc A ab θ hw
    obtain ⟨χ, he, _⟩ := extend srg θ (coroot_trivial b rd hc θ hw)
    exact ⟨χ, he⟩
  · intro F _ _ q b hq ho r n rd G srg j η hr hη hk hz
    exact obstruction b hq ho srg j η hr hη hk hz
  · intro F _ _ q b hq ho
    exact sl2_odd b hq ho
  · intro F _ _ q b hq he A ab
    exact sl2_even b hq he ab
  · intro F _ A ab
    exact pgl_extend ab
  · intro F _ n hn G grp detG h1 hm diagG hd A ab
    exact gl_extend hn grp detG h1 hm diagG hd
  · intro F _ n hn A ab
    exact sl_trivial hn ab
