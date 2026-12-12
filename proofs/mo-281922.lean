import OMAStatements.S_mo_281922

namespace OMA.P_mo_281922

open OMA.S_mo_281922

/-! ### Part 1: Explicit 3-adic discrete valuation on Rat -/

private def padic3Nat (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 3 = 0 then 1 + padic3Nat (n / 3)
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

private lemma padic3Nat_mul_three (n : Nat) (hn : n ≠ 0) :
    padic3Nat (3 * n) = 1 + padic3Nat n := by
  conv_lhs => unfold padic3Nat
  have hne : 3 * n ≠ 0 := by omega
  have hmod : (3 * n) % 3 = 0 := by omega
  have hdiv : (3 * n) / 3 = n := by omega
  simp [hne, hmod, hdiv]

private lemma padic3Nat_eq_zero_of_mod_ne (n : Nat) (h : n % 3 ≠ 0) :
    padic3Nat n = 0 := by
  conv_lhs => unfold padic3Nat
  have hne : n ≠ 0 := by omega
  simp [hne, h]

private lemma padic3Nat_mul : ∀ (s a b : Nat), a + b <= s -> a ≠ 0 -> b ≠ 0 ->
    padic3Nat (a * b) = padic3Nat a + padic3Nat b := by
  intro s
  induction s with
  | zero => intro a b h ha; omega
  | succ k ih =>
    intro a b hab ha hb
    by_cases ha3 : a % 3 = 0
    · have ha' : a = 3 * (a / 3) := by omega
      have ha'ne : a / 3 ≠ 0 := by omega
      conv_lhs => rw [ha', Nat.mul_assoc]
      rw [padic3Nat_mul_three (a / 3 * b) (Nat.mul_ne_zero ha'ne hb)]
      rw [ih (a / 3) b (by omega) ha'ne hb]
      conv_rhs => rw [ha']
      rw [padic3Nat_mul_three (a / 3) ha'ne]
      omega
    · by_cases hb3 : b % 3 = 0
      · have hb' : b = 3 * (b / 3) := by omega
        have hb'ne : b / 3 ≠ 0 := by omega
        have hcomm : a * (3 * (b / 3)) = 3 * (a * (b / 3)) := by ring
        conv_lhs => rw [hb', hcomm]
        rw [padic3Nat_mul_three (a * (b / 3)) (Nat.mul_ne_zero ha hb'ne)]
        rw [ih a (b / 3) (by omega) ha hb'ne]
        conv_rhs => rw [hb']
        rw [padic3Nat_mul_three (b / 3) hb'ne]
        omega
      · have hab3 : (a * b) % 3 ≠ 0 := by
          have ha1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
          have hb1 : b % 3 = 1 ∨ b % 3 = 2 := by omega
          rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
            simp [Nat.mul_mod, h1, h2]
        rw [padic3Nat_eq_zero_of_mod_ne (a * b) hab3,
          padic3Nat_eq_zero_of_mod_ne a ha3,
          padic3Nat_eq_zero_of_mod_ne b hb3]

private lemma padic3Nat_int_add_ge : ∀ (k : Nat) (x y : Int),
    x ≠ 0 -> y ≠ 0 -> x + y ≠ 0 ->
    k <= padic3Nat x.natAbs -> k <= padic3Nat y.natAbs ->
    k <= padic3Nat (x + y).natAbs := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _; exact Nat.zero_le _
  | succ m ih =>
    intro x y hx hy hxy hxk hyk
    have hxmod : x.natAbs % 3 = 0 := by
      by_contra h
      have h0 := padic3Nat_eq_zero_of_mod_ne x.natAbs h
      omega
    have hymod : y.natAbs % 3 = 0 := by
      by_contra h
      have h0 := padic3Nat_eq_zero_of_mod_ne y.natAbs h
      omega
    have hx3 : x = 3 * (x / 3) := by omega
    have hy3 : y = 3 * (y / 3) := by omega
    have hxdne : x / 3 ≠ 0 := by omega
    have hydne : y / 3 ≠ 0 := by omega
    have hsumne : x / 3 + y / 3 ≠ 0 := by omega
    have hxn : x.natAbs = 3 * (x / 3).natAbs := by omega
    have hyn : y.natAbs = 3 * (y / 3).natAbs := by omega
    have hsum3 : (x + y).natAbs = 3 * (x / 3 + y / 3).natAbs := by omega
    rw [hxn, padic3Nat_mul_three _ (Int.natAbs_ne_zero.mpr hxdne)] at hxk
    rw [hyn, padic3Nat_mul_three _ (Int.natAbs_ne_zero.mpr hydne)] at hyk
    rw [hsum3, padic3Nat_mul_three _ (Int.natAbs_ne_zero.mpr hsumne)]
    have hrec := ih (x / 3) (y / 3) hxdne hydne hsumne (by omega) (by omega)
    omega

private def val3Rat (q : Rat) : Int :=
  (padic3Nat q.num.natAbs : Int) - (padic3Nat q.den : Int)

private lemma val3Rat_eq_of_div (q : Rat) (a : Int) (b : Nat) (hb : b ≠ 0) (hq : q ≠ 0)
    (heq : q = (a : Rat) / (b : Rat)) :
    val3Rat q = (padic3Nat a.natAbs : Int) - (padic3Nat b : Int) := by
  have hqnum : q.num ≠ 0 := by
    intro h
    have hq0 : q = 0 := by
      rw [← Rat.num_div_den q, h]
      simp
    exact hq hq0
  have hqden : q.den ≠ 0 := q.den_nz
  have hbnz : (b : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hqdnz : (q.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hqden
  have hrat : (q.num : Rat) * (b : Rat) = (a : Rat) * (q.den : Rat) := by
    have h1 : (q.num : Rat) / (q.den : Rat) = (a : Rat) / (b : Rat) := by
      rw [Rat.num_div_den q, heq]
    exact (div_eq_div_iff hqdnz hbnz).mp h1
  have hint : q.num * (b : Int) = a * (q.den : Int) := by
    exact_mod_cast hrat
  have ha : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul] at hint
    have hbnzi : (b : Int) ≠ 0 := Int.ofNat_ne_zero.mpr hb
    exact hqnum ((mul_eq_zero.mp hint).resolve_right hbnzi)
  have hnat : q.num.natAbs * b = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using h
  have hp1 := padic3Nat_mul (q.num.natAbs + b) q.num.natAbs b (Nat.le_refl _)
    (Int.natAbs_ne_zero.mpr hqnum) hb
  have hp2 := padic3Nat_mul (a.natAbs + q.den) a.natAbs q.den (Nat.le_refl _)
    (Int.natAbs_ne_zero.mpr ha) hqden
  rw [hnat] at hp1
  unfold val3Rat
  omega

private def ratDiscreteVal3 : DiscreteVal Rat where
  val := val3Rat
  pi := 3
  pi_ne_zero := by norm_num
  val_pi := by
    unfold val3Rat
    have hnum : (3 : Rat).num.natAbs = 3 := rfl
    have hden : (3 : Rat).den = 1 := rfl
    have hp1 : padic3Nat 1 = 0 := padic3Nat_eq_zero_of_mod_ne 1 (by omega)
    have hp3 : padic3Nat 3 = 1 := by
      rw [show (3 : Nat) = 3 * 1 from rfl, padic3Nat_mul_three 1 (by omega), hp1]
    rw [hnum, hden, hp3, hp1]
    rfl
  val_one := by
    unfold val3Rat
    have hnum : (1 : Rat).num.natAbs = 1 := rfl
    have hden : (1 : Rat).den = 1 := rfl
    have hp1 : padic3Nat 1 = 0 := padic3Nat_eq_zero_of_mod_ne 1 (by omega)
    rw [hnum, hden, hp1]
    rfl
  val_neg := by
    intro q
    unfold val3Rat
    simp [Rat.neg_num, Rat.neg_den]
  val_mul := by
    intro x y hx hy
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    have heq : x * y = ((x.num * y.num : Int) : Rat) / ((x.den * y.den : Nat) : Rat) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      push_cast
      ring
    rw [val3Rat_eq_of_div (x * y) (x.num * y.num) (x.den * y.den)
      (Nat.mul_ne_zero x.den_nz y.den_nz) hxy heq]
    have hxnum : x.num ≠ 0 := fun h => hx (by rw [← Rat.num_div_den x, h]; simp)
    have hynum : y.num ≠ 0 := fun h => hy (by rw [← Rat.num_div_den y, h]; simp)
    rw [Int.natAbs_mul,
      padic3Nat_mul (x.num.natAbs + y.num.natAbs) _ _ (Nat.le_refl _)
        (Int.natAbs_ne_zero.mpr hxnum) (Int.natAbs_ne_zero.mpr hynum),
      padic3Nat_mul (x.den + y.den) _ _ (Nat.le_refl _) x.den_nz y.den_nz]
    unfold val3Rat
    omega
  val_add_ge := by
    intro x y hx hy hxy
    have hxnum : x.num ≠ 0 := fun h => hx (by rw [← Rat.num_div_den x, h]; simp)
    have hynum : y.num ≠ 0 := fun h => hy (by rw [← Rat.num_div_den y, h]; simp)
    have heq : x + y =
        ((x.num * (y.den : Int) + y.num * (x.den : Int) : Int) : Rat) /
          ((x.den * y.den : Nat) : Rat) := by
      conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
      have hxd : (x.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      have hyd : (y.den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      push_cast
      rw [div_add_div _ _ hxd hyd]
      ring
    rw [val3Rat_eq_of_div (x + y) (x.num * (y.den : Int) + y.num * (x.den : Int))
      (x.den * y.den) (Nat.mul_ne_zero x.den_nz y.den_nz) hxy heq]
    have hnum1 : x.num * (y.den : Int) ≠ 0 :=
      mul_ne_zero hxnum (Int.ofNat_ne_zero.mpr y.den_nz)
    have hnum2 : y.num * (x.den : Int) ≠ 0 :=
      mul_ne_zero hynum (Int.ofNat_ne_zero.mpr x.den_nz)
    have hsumne : x.num * (y.den : Int) + y.num * (x.den : Int) ≠ 0 := by
      intro h0
      rw [h0] at heq
      simp at heq
      exact hxy heq
    let k := min (padic3Nat (x.num * (y.den : Int)).natAbs)
      (padic3Nat (y.num * (x.den : Int)).natAbs)
    have hge := padic3Nat_int_add_ge k _ _ hnum1 hnum2 hsumne (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hp1 : padic3Nat (x.num * (y.den : Int)).natAbs = padic3Nat x.num.natAbs + padic3Nat y.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact padic3Nat_mul _ _ _ (Nat.le_refl _) (Int.natAbs_ne_zero.mpr hxnum) y.den_nz
    have hp2 : padic3Nat (y.num * (x.den : Int)).natAbs = padic3Nat y.num.natAbs + padic3Nat x.den := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact padic3Nat_mul _ _ _ (Nat.le_refl _) (Int.natAbs_ne_zero.mpr hynum) x.den_nz
    have hpden : padic3Nat (x.den * y.den) = padic3Nat x.den + padic3Nat y.den :=
      padic3Nat_mul _ _ _ (Nat.le_refl _) x.den_nz y.den_nz
    unfold val3Rat
    omega

/-! ### Part 2: General DiscreteVal helper lemmas -/

private lemma val_pow {K : Type} [Field K] (v : DiscreteVal K) (x : K) (hx : x ≠ 0) :
    ∀ n : Nat, v.val (x ^ n) = (n : Int) * v.val x := by
  intro n
  induction n with
  | zero => simp [v.val_one]
  | succ m ih =>
    rw [pow_succ, v.val_mul (x ^ m) x (pow_ne_zero m hx) hx, ih]
    push_cast
    ring

private lemma val_inv {K : Type} [Field K] (v : DiscreteVal K) (x : K) (hx : x ≠ 0) :
    v.val x⁻¹ = -v.val x := by
  have h := v.val_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v.val_one] at h
  omega

private lemma val_add_eq_min {K : Type} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : v.val x ≠ v.val y) :
    x + y ≠ 0 ∧ v.val (x + y) = min (v.val x) (v.val y) := by
  have hsum : x + y ≠ 0 := by
    intro h0
    have hxy : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [hxy, v.val_neg] at hne
    exact hne rfl
  refine ⟨hsum, ?_⟩
  have hge := v.val_add_ge x y hx hy hsum
  by_cases hlt : v.val x < v.val y
  · have h1 := v.val_add_ge (x + y) (-y) hsum (neg_ne_zero.mpr hy) (by simpa using hx)
    rw [add_neg_cancel_right, v.val_neg] at h1
    omega
  · have h1 := v.val_add_ge (x + y) (-x) hsum (neg_ne_zero.mpr hx) (by
      have : x + y + -x = y := by ring
      rw [this]; exact hy)
    have h2 : x + y + -x = y := by ring
    rw [h2, v.val_neg] at h1
    omega

private lemma inDVR_zero {K : Type} [Field K] (v : DiscreteVal K) : InDVR v 0 :=
  Or.inl rfl

private lemma inDVR_one {K : Type} [Field K] (v : DiscreteVal K) : InDVR v 1 :=
  Or.inr (by rw [v.val_one])

private lemma inDVR_pi {K : Type} [Field K] (v : DiscreteVal K) : InDVR v v.pi :=
  Or.inr (by rw [v.val_pi]; omega)

private lemma inDVR_add {K : Type} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x + y) := by
  rcases hx with rfl | hx
  · rw [zero_add]; exact hy
  · rcases hy with rfl | hy
    · rw [add_zero]; exact Or.inr hx
    · by_cases h0 : x + y = 0
      · exact Or.inl h0
      · by_cases hx0 : x = 0
        · rw [hx0, zero_add]; exact Or.inr hy
        · by_cases hy0 : y = 0
          · rw [hy0, add_zero]; exact Or.inr hx
          · have hge := v.val_add_ge x y hx0 hy0 h0
            exact Or.inr (by omega)

private lemma inDVR_mul {K : Type} [Field K] (v : DiscreteVal K) {x y : K}
    (hx : InDVR v x) (hy : InDVR v y) : InDVR v (x * y) := by
  rcases hx with rfl | hx
  · simp [inDVR_zero]
  · rcases hy with rfl | hy
    · simp [inDVR_zero]
    · by_cases hx0 : x = 0
      · rw [hx0, zero_mul]; exact inDVR_zero v
      · by_cases hy0 : y = 0
        · rw [hy0, mul_zero]; exact inDVR_zero v
        · exact Or.inr (by rw [v.val_mul x y hx0 hy0]; omega)

/-! ### Part 3: QuadExt field structure -/

private lemma quadNorm_ne_zero {K0 : Type} [Field K0] (v0 : DiscreteVal K0)
    (x : QuadExt K0) (hx : x ≠ (0, 0)) : quadNorm v0.pi x ≠ 0 := by
  intro h0
  unfold quadNorm at h0
  have heq : x.1 * x.1 = v0.pi * x.2 * x.2 := sub_eq_zero.mp h0
  by_cases hb : x.2 = 0
  · rw [hb, mul_zero] at heq
    have ha : x.1 = 0 := mul_self_eq_zero.mp heq
    exact hx (Prod.ext ha hb)
  · have hpi_b : v0.pi * x.2 * x.2 ≠ 0 := mul_ne_zero (mul_ne_zero v0.pi_ne_zero hb) hb
    have ha : x.1 ≠ 0 := by
      intro ha0
      rw [ha0, zero_mul] at heq
      exact hpi_b heq.symm
    have hval := congrArg v0.val heq
    rw [v0.val_mul x.1 x.1 ha ha,
      v0.val_mul (v0.pi * x.2) x.2 (mul_ne_zero v0.pi_ne_zero hb) hb,
      v0.val_mul v0.pi x.2 v0.pi_ne_zero hb, v0.val_pi] at hval
    omega

private lemma quadMul_quadInv {K0 : Type} [Field K0] (v0 : DiscreteVal K0)
    (x : QuadExt K0) (hx : x ≠ (0, 0)) :
    quadMul v0.pi x (quadInv v0.pi x) = (1, 0) := by
  have hnorm : quadNorm v0.pi x ≠ 0 := quadNorm_ne_zero v0 x hx
  apply Prod.ext
  · change x.1 * (x.1 / quadNorm v0.pi x) + v0.pi * x.2 * (-x.2 / quadNorm v0.pi x) = 1
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    have h : x.1 * x.1 + v0.pi * x.2 * -x.2 = quadNorm v0.pi x := by
      unfold quadNorm; ring
    rw [h, div_self hnorm]
  · change x.1 * (-x.2 / quadNorm v0.pi x) + x.2 * (x.1 / quadNorm v0.pi x) = 0
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    have h : x.1 * -x.2 + x.2 * x.1 = 0 := by ring
    rw [h, zero_div]

/-! ### Part 4: Idempotent dichotomy for CounterexampleHom -/

private lemma hom_idempotent {K0 K : Type} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) :
    psi.toFun (1, 0) 0 = 0 ∨ psi.toFun (1, 0) 0 = 1 := by
  have hmul := psi.map_mul (1, 0) (1, 0) 0 0 (inDVR_zero v0) (inDVR_zero v0)
  have h1 : quadMul v0.pi (1, 0) (1, 0) = (1, 0) := by simp [quadMul]
  rw [h1, mul_zero] at hmul
  have hfac : psi.toFun (1, 0) 0 * (psi.toFun (1, 0) 0 - 1) = 0 := by
    calc
      psi.toFun (1, 0) 0 * (psi.toFun (1, 0) 0 - 1)
        = psi.toFun (1, 0) 0 * psi.toFun (1, 0) 0 - psi.toFun (1, 0) 0 := by ring
      _ = psi.toFun (1, 0) 0 - psi.toFun (1, 0) 0 := by rw [← hmul]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hfac with h0 | h1'
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1')

private lemma hom_eq_iota_of_e_zero {K0 K : Type} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) (he : psi.toFun (1, 0) 0 = 0) :
    (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
    LiftsToDVR psi := by
  have hleft : ∀ a : QuadExt K0, psi.toFun a 0 = 0 := by
    intro a
    have hmul := psi.map_mul a (1, 0) 0 0 (inDVR_zero v0) (inDVR_zero v0)
    have ha1 : quadMul v0.pi a (1, 0) = a := by
      rcases a with ⟨a1, a2⟩
      simp [quadMul]
    rw [ha1, mul_zero, he, mul_zero] at hmul
    exact hmul
  have heq : ∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r := by
    intro a r hr
    have hsplit : ∀ b : QuadExt K0, psi.toFun b r = psi.toFun (0, 0) r := by
      intro b
      have hadd := psi.map_add b (0, 0) 0 r (inDVR_zero v0) hr
      have hb0 : quadAdd b (0, 0) = b := by
        rcases b with ⟨b1, b2⟩
        simp [quadAdd]
      rw [hb0, zero_add, hleft b, zero_add] at hadd
      exact hadd
    rw [hsplit a, ← hsplit (quadEmbed r), psi.compat_base r hr]
  refine ⟨heq, ?_⟩
  intro a r hr
  rw [heq a r hr]
  exact iota.maps_to_dvr r hr

private lemma hom_on_A_of_e_one {K0 K : Type} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) (he : psi.toFun (1, 0) 0 = 1) :
    (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = psi.toFun a 0) ∧
    (∀ r : K0, InDVR v0 r -> psi.toFun (quadEmbed r) 0 = iota.toFun r) := by
  have h01 : psi.toFun (0, 0) 1 = 0 := by
    have hadd := psi.map_add (1, 0) (0, 0) 0 1 (inDVR_zero v0) (inDVR_one v0)
    have h1 : quadAdd (1, 0) (0, 0) = ((1, 0) : QuadExt K0) := by simp [quadAdd]
    rw [h1, zero_add, psi.map_one, he] at hadd
    have h' : (1 : K) + 0 = 1 + psi.toFun (0, 0) 1 := by rw [add_zero]; exact hadd
    exact (add_left_cancel h').symm
  have h0r : ∀ r : K0, InDVR v0 r -> psi.toFun (0, 0) r = 0 := by
    intro r hr
    have hmul := psi.map_mul (0, 0) (0, 0) 1 r (inDVR_one v0) hr
    have h0 : quadMul v0.pi (0, 0) (0, 0) = ((0, 0) : QuadExt K0) := by simp [quadMul]
    rw [h0, one_mul, h01, zero_mul] at hmul
    exact hmul
  have hdrop : ∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = psi.toFun a 0 := by
    intro a r hr
    have hadd := psi.map_add a (0, 0) 0 r (inDVR_zero v0) hr
    have ha0 : quadAdd a (0, 0) = a := by
      rcases a with ⟨a1, a2⟩
      simp [quadAdd]
    rw [ha0, zero_add, h0r r hr, add_zero] at hadd
    exact hadd
  refine ⟨hdrop, ?_⟩
  intro r hr
  rw [← hdrop (quadEmbed r) r hr, psi.compat_base r hr]

private lemma hom_e_one_pi_ne_zero {K0 K : Type} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) (he : psi.toFun (1, 0) 0 = 1) :
    iota.toFun v0.pi ≠ 0 := by
  intro hpi0
  have hcompat := (hom_on_A_of_e_one psi he).2 v0.pi (inDVR_pi v0)
  have hmul := psi.map_mul (quadEmbed v0.pi) (quadEmbed v0.pi⁻¹) 0 0 (inDVR_zero v0) (inDVR_zero v0)
  have hprod : quadMul v0.pi (quadEmbed v0.pi) (quadEmbed v0.pi⁻¹) = (1, 0) := by
    apply Prod.ext
    · change v0.pi * v0.pi⁻¹ + v0.pi * 0 * 0 = 1
      simp [mul_inv_cancel₀ v0.pi_ne_zero]
    · change v0.pi * 0 + 0 * v0.pi⁻¹ = 0
      ring
  rw [hprod, mul_zero, he, hcompat, hpi0, zero_mul] at hmul
  exact one_ne_zero hmul

private lemma hom_e_one_t_sq {K0 K : Type} [Field K0] [Field K]
    {v0 : DiscreteVal K0} {vR : DiscreteVal K} {iota : DVRMorphism v0 vR}
    (psi : CounterexampleHom v0 vR iota) (he : psi.toFun (1, 0) 0 = 1) :
    psi.toFun quadT 0 * psi.toFun quadT 0 = iota.toFun v0.pi := by
  have hcompat := (hom_on_A_of_e_one psi he).2 v0.pi (inDVR_pi v0)
  have hmul := psi.map_mul quadT quadT 0 0 (inDVR_zero v0) (inDVR_zero v0)
  have htsq : quadMul v0.pi quadT quadT = quadEmbed v0.pi := by
    simp [quadMul, quadT, quadEmbed]
  rw [htsq, mul_zero, hcompat] at hmul
  exact hmul.symm

private lemma generic_fiber_lifts {K0 K : Type} [Field K0] [Field K]
    (v0 : DiscreteVal K0) (vR : DiscreteVal K)
    (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota)
    (hpi_ne : iota.toFun v0.pi ≠ 0) (hpi_val : vR.val (iota.toFun v0.pi) = 0) :
    LiftsToDVR psi := by
  rcases hom_idempotent psi with he0 | he1
  · exact (hom_eq_iota_of_e_zero psi he0).2
  · have ⟨hdrop, hcompat⟩ := hom_on_A_of_e_one psi he1
    have htsq := hom_e_one_t_sq psi he1
    have ht_ne : psi.toFun quadT 0 ≠ 0 := by
      intro ht0
      rw [ht0, zero_mul] at htsq
      exact hpi_ne htsq.symm
    have ht_dvr : InDVR vR (psi.toFun quadT 0) := by
      have hv := congrArg vR.val htsq
      rw [vR.val_mul _ _ ht_ne ht_ne, hpi_val] at hv
      exact Or.inr (by omega)
    have hpow_embed : ∀ m : Nat,
        psi.toFun (quadEmbed (v0.pi ^ m)) 0 = (iota.toFun v0.pi) ^ m := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero, pow_zero]
        exact he1
      | succ k ih =>
        rw [pow_succ, pow_succ]
        have hmul := psi.map_mul (quadEmbed (v0.pi ^ k)) (quadEmbed v0.pi) 0 0
          (inDVR_zero v0) (inDVR_zero v0)
        have heq : quadMul v0.pi (quadEmbed (v0.pi ^ k)) (quadEmbed v0.pi) =
            quadEmbed (v0.pi ^ k * v0.pi) := by
          simp [quadMul, quadEmbed]
        rw [heq, mul_zero, ih, hcompat v0.pi (inDVR_pi v0)] at hmul
        exact hmul
    have hembed_dvr : ∀ x : K0, InDVR vR (psi.toFun (quadEmbed x) 0) := by
      intro x
      by_cases hx : InDVR v0 x
      · rw [hcompat x hx]
        exact iota.maps_to_dvr x hx
      · have hx0 : x ≠ 0 := fun h => hx (Or.inl h)
        have hneg : v0.val x < 0 := by
          by_contra hge
          exact hx (Or.inr (by omega))
        let m : Nat := (-v0.val x).toNat
        have hm : (m : Int) = -v0.val x := by omega
        have hr_dvr : InDVR v0 (x * v0.pi ^ m) := by
          have hv : v0.val (x * v0.pi ^ m) = 0 := by
            rw [v0.val_mul x (v0.pi ^ m) hx0 (pow_ne_zero m v0.pi_ne_zero),
              val_pow v0 v0.pi v0.pi_ne_zero m, v0.val_pi, hm]
            omega
          exact Or.inr (by omega)
        have hmul := psi.map_mul (quadEmbed x) (quadEmbed (v0.pi ^ m)) 0 0
          (inDVR_zero v0) (inDVR_zero v0)
        have heq : quadMul v0.pi (quadEmbed x) (quadEmbed (v0.pi ^ m)) =
            quadEmbed (x * v0.pi ^ m) := by
          simp [quadMul, quadEmbed]
        rw [heq, mul_zero, hpow_embed m, hcompat (x * v0.pi ^ m) hr_dvr] at hmul
        have hr_in_R : InDVR vR (iota.toFun (x * v0.pi ^ m)) := iota.maps_to_dvr _ hr_dvr
        by_cases hpx : psi.toFun (quadEmbed x) 0 = 0
        · exact Or.inl hpx
        · have hpim_ne : (iota.toFun v0.pi) ^ m ≠ 0 := pow_ne_zero m hpi_ne
          have hprod_ne : iota.toFun (x * v0.pi ^ m) ≠ 0 := by
            rw [hmul]; exact mul_ne_zero hpx hpim_ne
          rcases hr_in_R with h0 | hval_ge
          · exact absurd h0 hprod_ne
          · rw [hmul, vR.val_mul _ _ hpx hpim_ne, val_pow vR _ hpi_ne m, hpi_val] at hval_ge
            exact Or.inr (by omega)
    intro a r hr
    rw [hdrop a r hr]
    have hdecomp : a = quadAdd (quadEmbed a.1) (quadMul v0.pi (quadEmbed a.2) quadT) := by
      rcases a with ⟨a1, a2⟩
      simp [quadAdd, quadMul, quadEmbed, quadT]
    rw [hdecomp]
    have h1 := psi.map_add (quadEmbed a.1) (quadMul v0.pi (quadEmbed a.2) quadT) 0 0
      (inDVR_zero v0) (inDVR_zero v0)
    have h2 := psi.map_mul (quadEmbed a.2) quadT 0 0 (inDVR_zero v0) (inDVR_zero v0)
    rw [add_zero] at h1
    rw [mul_zero] at h2
    rw [h1, h2]
    exact inDVR_add vR (hembed_dvr a.1) (inDVR_mul vR (hembed_dvr a.2) ht_dvr)

/-! ### Part 5: Ramified valuation ramVal on QuadExt K0 -/

private lemma ramVal_eq_cases {K0 : Type} [Field K0] (v0 : DiscreteVal K0)
    (x : QuadExt K0) (hx : x ≠ (0, 0)) :
    (x.1 ≠ 0 -> ramVal v0 x <= 2 * v0.val x.1) ∧
    (x.2 ≠ 0 -> ramVal v0 x <= 2 * v0.val x.2 + 1) ∧
    ((x.1 = 0 -> ramVal v0 x = 2 * v0.val x.2 + 1) ∧
     (x.2 = 0 -> ramVal v0 x = 2 * v0.val x.1) ∧
     (x.1 ≠ 0 -> x.2 ≠ 0 -> ramVal v0 x = min (2 * v0.val x.1) (2 * v0.val x.2 + 1))) := by
  by_cases ha : x.1 = 0
  · have hb : x.2 ≠ 0 := fun h => hx (Prod.ext ha h)
    have hval : ramVal v0 x = 2 * v0.val x.2 + 1 := by
      unfold ramVal quadNorm
      rw [ha, zero_mul, zero_sub, v0.val_neg,
        v0.val_mul (v0.pi * x.2) x.2 (mul_ne_zero v0.pi_ne_zero hb) hb,
        v0.val_mul v0.pi x.2 v0.pi_ne_zero hb, v0.val_pi]
      omega
    refine ⟨fun h => absurd ha h, fun _ => by omega, fun _ => hval, fun h => absurd h hb,
      fun h => absurd ha h⟩
  · by_cases hb : x.2 = 0
    · have hval : ramVal v0 x = 2 * v0.val x.1 := by
        unfold ramVal quadNorm
        rw [hb, mul_zero, sub_zero, v0.val_mul x.1 x.1 ha ha]
        omega
      refine ⟨fun _ => by omega, fun h => absurd hb h, fun h => absurd h ha, fun _ => hval,
        fun _ h => absurd hb h⟩
    · have ht1 : x.1 * x.1 ≠ 0 := mul_ne_zero ha ha
      have ht2 : -(v0.pi * x.2 * x.2) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero v0.pi_ne_zero hb) hb)
      have hv1 : v0.val (x.1 * x.1) = 2 * v0.val x.1 := by
        rw [v0.val_mul x.1 x.1 ha ha]; omega
      have hv2 : v0.val (-(v0.pi * x.2 * x.2)) = 2 * v0.val x.2 + 1 := by
        rw [v0.val_neg,
          v0.val_mul (v0.pi * x.2) x.2 (mul_ne_zero v0.pi_ne_zero hb) hb,
          v0.val_mul v0.pi x.2 v0.pi_ne_zero hb, v0.val_pi]
        omega
      have hne : v0.val (x.1 * x.1) ≠ v0.val (-(v0.pi * x.2 * x.2)) := by omega
      have hmin := (val_add_eq_min v0 ht1 ht2 hne).2
      have hval : ramVal v0 x = min (2 * v0.val x.1) (2 * v0.val x.2 + 1) := by
        unfold ramVal quadNorm
        rw [sub_eq_add_neg, hmin, hv1, hv2]
      refine ⟨fun _ => by omega, fun _ => by omega, fun h => absurd h ha, fun h => absurd h hb,
        fun _ _ => hval⟩

private lemma ramVal_add_ge {K0 : Type} [Field K0] (v0 : DiscreteVal K0)
    (x y : QuadExt K0) (hx : x ≠ (0, 0)) (hy : y ≠ (0, 0)) (hxy : quadAdd x y ≠ (0, 0)) :
    min (ramVal v0 x) (ramVal v0 y) <= ramVal v0 (quadAdd x y) := by
  have hxc := ramVal_eq_cases v0 x hx
  have hyc := ramVal_eq_cases v0 y hy
  have hxyc := ramVal_eq_cases v0 (quadAdd x y) hxy
  have h1 : x.1 + y.1 ≠ 0 -> min (ramVal v0 x) (ramVal v0 y) <= 2 * v0.val (x.1 + y.1) := by
    intro hsum
    by_cases hx1 : x.1 = 0
    · have hy1 : y.1 ≠ 0 := by rw [hx1, zero_add] at hsum; exact hsum
      have hle := hyc.1 hy1
      rw [hx1, zero_add]; omega
    · by_cases hy1 : y.1 = 0
      · have hle := hxc.1 hx1
        rw [hy1, add_zero]; omega
      · have hge := v0.val_add_ge x.1 y.1 hx1 hy1 hsum
        have hlex := hxc.1 hx1
        have hley := hyc.1 hy1
        omega
  have h2 : x.2 + y.2 ≠ 0 -> min (ramVal v0 x) (ramVal v0 y) <= 2 * v0.val (x.2 + y.2) + 1 := by
    intro hsum
    by_cases hx2 : x.2 = 0
    · have hy2 : y.2 ≠ 0 := by rw [hx2, zero_add] at hsum; exact hsum
      have hle := hyc.2.1 hy2
      rw [hx2, zero_add]; omega
    · by_cases hy2 : y.2 = 0
      · have hle := hxc.2.1 hx2
        rw [hy2, add_zero]; omega
      · have hge := v0.val_add_ge x.2 y.2 hx2 hy2 hsum
        have hlex := hxc.2.1 hx2
        have hley := hyc.2.1 hy2
        omega
  by_cases ha : (quadAdd x y).1 = 0
  · rw [hxyc.2.2.1 ha]
    have hb : (quadAdd x y).2 ≠ 0 := fun h => hxy (Prod.ext ha h)
    exact h2 hb
  · by_cases hb : (quadAdd x y).2 = 0
    · rw [hxyc.2.2.2.1 hb]
      exact h1 ha
    · rw [hxyc.2.2.2.2 ha hb]
      have ha' := h1 ha
      have hb' := h2 hb
      dsimp only [quadAdd] at *
      omega

private theorem main_proof :
    (∃ v : DiscreteVal Rat, v.pi = 3) ∧
    (∀ (K0 : Type) [Field K0] (v0 : DiscreteVal K0),
      (quadMul v0.pi quadT quadT = quadEmbed v0.pi) ∧
      (∀ x : QuadExt K0, x ≠ (0, 0) ->
        quadNorm v0.pi x ≠ 0 ∧ quadMul v0.pi x (quadInv v0.pi x) = (1, 0))) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 0 ->
      LiftsToDVR psi) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi = 0 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi) ∧
    (∀ (K0 K : Type) [Field K0] [Field K] (v0 : DiscreteVal K0) (vR : DiscreteVal K)
      (iota : DVRMorphism v0 vR) (psi : CounterexampleHom v0 vR iota),
      iota.toFun v0.pi ≠ 0 -> vR.val (iota.toFun v0.pi) = 1 ->
      (∀ (a : QuadExt K0) (r : K0), InDVR v0 r -> psi.toFun a r = iota.toFun r) ∧
      LiftsToDVR psi) ∧
    (∀ (K0 : Type) [Field K0] (v0 : DiscreteVal K0),
      ramVal v0 quadT = 1 ∧
      ramVal v0 (quadEmbed v0.pi) = 2 ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) ->
        ramVal v0 (quadMul v0.pi x y) = ramVal v0 x + ramVal v0 y) ∧
      (∀ x y : QuadExt K0, x ≠ (0, 0) -> y ≠ (0, 0) -> quadAdd x y ≠ (0, 0) ->
        min (ramVal v0 x) (ramVal v0 y) <= ramVal v0 (quadAdd x y)) ∧
      ramVal v0 (quadEmbed v0.pi⁻¹) = -2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ratDiscreteVal3, rfl⟩
  · intro K0 _ v0
    refine ⟨by simp [quadMul, quadT, quadEmbed], ?_⟩
    intro x hx
    exact ⟨quadNorm_ne_zero v0 x hx, quadMul_quadInv v0 x hx⟩
  · intro K0 K _ _ v0 vR iota psi hpi_ne hpi_val
    exact generic_fiber_lifts v0 vR iota psi hpi_ne hpi_val
  · intro K0 K _ _ v0 vR iota psi hpi0
    rcases hom_idempotent psi with he0 | he1
    · exact hom_eq_iota_of_e_zero psi he0
    · exact absurd hpi0 (hom_e_one_pi_ne_zero psi he1)
  · intro K0 K _ _ v0 vR iota psi hpi_ne hpi_val
    rcases hom_idempotent psi with he0 | he1
    · exact hom_eq_iota_of_e_zero psi he0
    · have htsq := hom_e_one_t_sq psi he1
      have ht_ne : psi.toFun quadT 0 ≠ 0 := by
        intro ht0
        rw [ht0, zero_mul] at htsq
        exact hpi_ne htsq.symm
      have hv := congrArg vR.val htsq
      rw [vR.val_mul _ _ ht_ne ht_ne, hpi_val] at hv
      omega
  · intro K0 _ v0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold ramVal quadNorm quadT
      simp [v0.val_neg, v0.val_pi]
    · unfold ramVal quadNorm quadEmbed
      simp [v0.val_mul v0.pi v0.pi v0.pi_ne_zero v0.pi_ne_zero, v0.val_pi]
    · intro x y hx hy
      unfold ramVal
      have hnm : quadNorm v0.pi (quadMul v0.pi x y) = quadNorm v0.pi x * quadNorm v0.pi y := by
        unfold quadNorm quadMul
        ring
      rw [hnm]
      exact v0.val_mul _ _ (quadNorm_ne_zero v0 x hx) (quadNorm_ne_zero v0 y hy)
    · exact ramVal_add_ge v0
    · unfold ramVal quadNorm quadEmbed
      have hinv := val_inv v0 v0.pi v0.pi_ne_zero
      rw [v0.val_pi] at hinv
      simp [v0.val_mul v0.pi⁻¹ v0.pi⁻¹ (inv_ne_zero v0.pi_ne_zero) (inv_ne_zero v0.pi_ne_zero),
        hinv]

end OMA.P_mo_281922

theorem OMA.solution : type_of% @OMA.S_mo_281922.main :=
  OMA.P_mo_281922.main_proof
