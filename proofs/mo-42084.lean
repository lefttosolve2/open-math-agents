import OMAStatements.S_mo_42084

/-!
Both assertions are from Jeff Norden's MathOverflow question 42084.
Holloway and Shattuck established the first assertion in Theorem 3.9 of
“Commuting pairs of functions on a finite set” (PU.M.A. 24, 2013).
The proof here uses the cyclic-action and linear-system argument from the scout plan.
The centralizer argument uses the scout plan's decomposition by cycle length.
-/

namespace OMA.Mo42084

private def Pairs (X : Type) := {fg : (X → X) × (X → X) // Function.Commute fg.1 fg.2}

private instance (X : Type) [Finite X] : Finite (Pairs X) :=
  inferInstanceAs (Finite {fg : (X → X) × (X → X) // Function.Commute fg.1 fg.2})

private def relabel (e : X ≃ Y) (fg : Pairs X) : Pairs Y :=
  ⟨(fun y => e (fg.1.1 (e.symm y)), fun y => e (fg.1.2 (e.symm y))), by
    intro y
    simpa using congrArg e (fg.2 (e.symm y))⟩

private def relabelEquiv (e : X ≃ Y) : Pairs X ≃ Pairs Y where
  toFun := relabel e
  invFun := relabel e.symm
  left_inv fg := Subtype.ext (by ext x <;> simp [relabel])
  right_inv fg := Subtype.ext (by ext x <;> simp [relabel])

private def shift (p : ℕ) (X : Type) (x : X × ZMod p) : X × ZMod p :=
  (x.1, x.2 + 1)

private def EquivariantPairs (X : Type) (r : X → X) :=
  {fg : Pairs X // Function.Commute fg.1.1 r ∧ Function.Commute fg.1.2 r}

private theorem shift_normal_form {p : ℕ} [NeZero p] (f : X × ZMod p → X × ZMod p)
    (hf : Function.Commute f (shift p X)) (i : X) (t : ZMod p) :
    f (i, t) = ((f (i, 0)).1, t + (f (i, 0)).2) := by
  rw [← ZMod.natCast_zmod_val t]
  induction t.val with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    change f (shift p X (i, (k : ZMod p))) = _
    rw [hf (i, (k : ZMod p)), shift, ih]
    exact Prod.ext rfl (by dsimp; ac_rfl)

/-- The linear obstruction to commuting for the two shift functions over fixed base maps. -/
private def shiftMap {p : ℕ} [Fact p.Prime] (F G : X → X) :
    ((X → ZMod p) × (X → ZMod p)) →ₗ[ZMod p] (X → ZMod p) where
  toFun a i := a.2 i + a.1 (G i) - (a.1 i + a.2 (F i))
  map_add' a b := by ext i; simp; ring
  map_smul' c a := by ext i; simp [mul_add, mul_sub]

private theorem shift_kernel_dvd [Fintype X] {p : ℕ} [Fact p.Prime] (F G : X → X) :
    p ^ Fintype.card X ∣ Nat.card (shiftMap F G : _ →ₗ[ZMod p] _).ker := by
  classical
  let _ := Fintype.ofFinite (shiftMap (p := p) F G).ker
  have h := (shiftMap (p := p) F G).finrank_range_add_finrank_ker
  have h₁ := Submodule.finrank_le (shiftMap (p := p) F G).range
  rw [Module.finrank_prod] at h
  simp only [Module.finrank_pi] at h h₁
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := (shiftMap (p := p) F G).ker), ZMod.card]
  exact pow_dvd_pow p (by omega)

private def fromShifts {p : ℕ} [Fact p.Prime] (fg : Pairs X)
    (a : (shiftMap (p := p) fg.1.1 fg.1.2).ker) :
    EquivariantPairs (X × ZMod p) (shift p X) := by
  have ha i : a.1.2 i + a.1.1 (fg.1.2 i) = a.1.1 i + a.1.2 (fg.1.1 i) :=
    sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp a.2) i)
  let f : X × ZMod p → X × ZMod p := fun (i, t) => (fg.1.1 i, t + a.1.1 i)
  let g : X × ZMod p → X × ZMod p := fun (i, t) => (fg.1.2 i, t + a.1.2 i)
  refine ⟨⟨(f, g), ?_⟩, ?_, ?_⟩
  · rintro ⟨i, t⟩
    exact Prod.ext (fg.2 i) (by dsimp [f, g]; rw [add_assoc, add_assoc, ha])
  · rintro ⟨i, t⟩
    exact Prod.ext rfl (by dsimp [f, shift]; ac_rfl)
  · rintro ⟨i, t⟩
    exact Prod.ext rfl (by dsimp [g, shift]; ac_rfl)

private def toShifts {p : ℕ} [Fact p.Prime]
    (fg : EquivariantPairs (X × ZMod p) (shift p X)) :
    Σ FG : Pairs X, (shiftMap (p := p) FG.1.1 FG.1.2).ker := by
  let F : X → X := fun i => (fg.1.1.1 (i, 0)).1
  let G : X → X := fun i => (fg.1.1.2 (i, 0)).1
  let u : X → ZMod p := fun i => (fg.1.1.1 (i, 0)).2
  let v : X → ZMod p := fun i => (fg.1.1.2 (i, 0)).2
  have hf (i : X) (t : ZMod p) : fg.1.1.1 (i,t) = (F i, t + u i) :=
    shift_normal_form _ fg.2.1 i t
  have hg (i : X) (t : ZMod p) : fg.1.1.2 (i,t) = (G i, t + v i) :=
    shift_normal_form _ fg.2.2 i t
  have h (i : X) : (F (G i), v i + u (G i)) = (G (F i), u i + v (F i)) := by
    have hh := fg.1.2 (i, 0)
    change fg.1.1.1 (fg.1.1.2 (i,0)) = fg.1.1.2 (fg.1.1.1 (i,0)) at hh
    rw [hg, hf, hf, hg, zero_add, zero_add] at hh
    exact hh
  have hComm : Function.Commute F G := by
    intro i
    have hi := congrArg (fun z : X × ZMod p => z.1) (h i)
    exact hi
  refine ⟨⟨(F,G), hComm⟩, ⟨(u,v), ?_⟩⟩
  apply LinearMap.mem_ker.mpr
  funext i
  exact sub_eq_zero.mpr (congrArg Prod.snd (h i))

private def liftEquiv {p : ℕ} [Fact p.Prime] :
    EquivariantPairs (X × ZMod p) (shift p X) ≃
      Σ FG : Pairs X, (shiftMap (p := p) FG.1.1 FG.1.2).ker where
  toFun := toShifts
  invFun z := fromShifts z.1 z.2
  left_inv fg := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · funext ⟨i, t⟩
      exact (shift_normal_form _ fg.2.1 i t).symm
    · funext ⟨i, t⟩
      exact (shift_normal_form _ fg.2.2 i t).symm
  right_inv := by
    rintro ⟨⟨⟨F,G⟩, h⟩, ⟨⟨u,v⟩, ha⟩⟩
    have he : (toShifts (fromShifts ⟨(F,G),h⟩ ⟨(u,v),ha⟩)).1 = ⟨(F,G),h⟩ := rfl
    refine Sigma.ext he ?_
    cases he
    apply heq_of_eq
    apply Subtype.ext
    ext i <;> simp [toShifts, fromShifts]

private theorem fixed_count_dvd (X : Type) [Fintype X] {p : ℕ} [Fact p.Prime] :
    p ^ Fintype.card X ∣ Nat.card (EquivariantPairs (X × ZMod p) (shift p X)) := by
  classical
  let _ := Fintype.ofFinite (Pairs X)
  let _ (fg : Pairs X) := Fintype.ofFinite (shiftMap (p := p) fg.1.1 fg.1.2).ker
  rw [Nat.card_congr (liftEquiv (X := X) (p := p)), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  exact Finset.dvd_sum fun fg _ => by
    simpa only [Nat.card_eq_fintype_card] using shift_kernel_dvd (p := p) fg.1.1 fg.1.2

open MulAction

private theorem subgroup_eq_power_roots {G : Type} [Group G] [Finite G] [IsCyclic G]
    (S : Subgroup G) (x : G) (hx : x ^ Nat.card S = 1) : x ∈ S := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite S
  have hsub : (S : Set G).toFinset ⊆ (Finset.univ.filter fun y : G => y ^ Nat.card S = 1) := by
    intro y hy
    have hyS : y ∈ S := by simpa using hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact congrArg (fun z : S => (z : G)) (pow_card_eq_one' (x := (⟨y,hyS⟩ : S)))
  have hcard : (S : Set G).toFinset.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Set.toFinset_card]
    rfl
  have hset := Finset.eq_of_subset_of_card_le hsub
    ((IsCyclic.card_pow_eq_one_le (α := G) (n := Nat.card S) Nat.card_pos).trans_eq hcard.symm)
  have hx' : x ∈ (Finset.univ.filter fun y : G => y ^ Nat.card S = 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  rw [← hset] at hx'
  simpa using hx'

/-- Every orbit outside the fixed set of the order-p element has full size. -/
private theorem nonfixed_card_dvd {G X : Type} [CommGroup G] [Finite G] [IsCyclic G]
    [Finite X] [MulAction G X] {p a : ℕ} (hp : p.Prime) (hG : Nat.card G = p^a)
    (r : G) (hr : orderOf r = p) :
    p^a ∣ Nat.card {x : X // r • x ≠ x} := by
  classical
  let Y := {x : X // r • x ≠ x}
  let _ : MulAction G Y :=
    { smul := fun g x => ⟨g • x.1, fun hg => x.2 <| by
        apply (MulAction.injective g)
        simpa only [smul_smul, mul_comm g r] using hg⟩
      one_smul := fun x => Subtype.ext (one_smul G x.1)
      mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }
  have hstab (y : Y) : stabilizer G y = ⊥ := by
    let S := stabilizer G y
    have hS : Nat.card S ∣ p^a := hG ▸ Subgroup.card_subgroup_dvd_card S
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp hS
    cases b with
    | zero =>
      exact S.eq_bot_iff_card.mpr (by simpa using hb)
    | succ b =>
      have hr' : r ^ Nat.card S = 1 := by
        apply orderOf_dvd_iff_pow_eq_one.mp
        rw [hr, hb, pow_succ]
        exact dvd_mul_left p _
      exact False.elim (y.2 (congrArg Subtype.val (subgroup_eq_power_roots S r hr' : r • y = y)))
  let e := MulAction.selfEquivSigmaOrbitsQuotientStabilizer G Y
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel G Y))
  let _ (o : Quotient (MulAction.orbitRel G Y)) := Fintype.ofFinite (G ⧸ stabilizer G o.out)
  change p ^ a ∣ Nat.card Y
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  apply Finset.dvd_sum
  intro o _
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index, hstab o.out, Subgroup.index_bot, hG]

private def leftPerm {G : Type} [Group G] (g : G) (X : Type) : Equiv.Perm (G × X) :=
  (Equiv.mulLeft g).prodCongr (Equiv.refl X)

private instance {G X : Type} [Group G] : MulAction G (Pairs (G × X)) where
  smul g := relabel (leftPerm g X)
  one_smul fg := by
    change relabel (leftPerm 1 X) fg = fg
    apply Subtype.ext
    apply Prod.ext <;> funext ⟨x,y⟩ <;> simp [relabel, leftPerm, Equiv.mulLeft, Prod.map]
  mul_smul g h fg := by
    change relabel (leftPerm (g*h) X) fg = relabel (leftPerm g X) (relabel (leftPerm h X) fg)
    apply Subtype.ext
    apply Prod.ext <;> funext ⟨x,y⟩ <;> simp [relabel, leftPerm, Equiv.mulLeft, Prod.map, mul_assoc]

private theorem relabel_fixed_iff (e : Equiv.Perm X) (fg : Pairs X) :
    relabel e fg = fg ↔ Function.Commute fg.1.1 e ∧ Function.Commute fg.1.2 e := by
  constructor
  · intro h
    constructor <;> intro x
    · have h' := congrFun (congrArg (fun a : Pairs X => a.1.1) h) (e x)
      simpa [relabel] using h'.symm
    · have h' := congrFun (congrArg (fun a : Pairs X => a.1.2) h) (e x)
      simpa [relabel] using h'.symm
  · rintro ⟨h₁,h₂⟩
    apply Subtype.ext
    apply Prod.ext
    · funext x
      simpa [relabel] using (h₁ (e.symm x)).symm
    · funext x
      simpa [relabel] using (h₂ (e.symm x)).symm

private def equivariantCongr (e : X ≃ Y) {r : X → X} {s : Y → Y}
    (h : ∀ x, e (r x) = s (e x)) :
    EquivariantPairs X r ≃ EquivariantPairs Y s := by
  have eqv (f : X → X) : Function.Commute f r ↔
      Function.Commute (fun y => e (f (e.symm y))) s := by
    constructor
    · intro hf y
      obtain ⟨x, rfl⟩ := e.surjective y
      simpa only [← h, Equiv.symm_apply_apply] using congrArg e (hf x)
    · intro hf x
      apply e.injective
      simpa only [← h, Equiv.symm_apply_apply] using hf (e x)
  exact (relabelEquiv e).subtypeEquiv fun fg => and_congr (eqv fg.1.1) (eqv fg.1.2)

private theorem fixed_add_nonfixed {G X : Type} [Group G] [MulAction G X] [Finite X] (r : G) :
    Nat.card {x : X // r • x = x} + Nat.card {x : X // r • x ≠ x} = Nat.card X := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl fun x : X => r • x = x)

private noncomputable def quotientPhase {G : Type} [CommGroup G] [Finite G] {r : G} {p : ℕ}
    (hr : orderOf r = p) :
    Multiplicative (ZMod p) ≃* Subgroup.zpowers r :=
  zmodMulEquivOfGenerator (g := ⟨r, Subgroup.mem_zpowers r⟩)
    (by
      intro g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩)
    (by rw [Nat.card_zpowers, hr])

private noncomputable def cosetsEquiv {G : Type} [Group G] (H : Subgroup G) :
    (G ⧸ H) × H ≃ G where
  toFun z := z.1.out * z.2
  invFun g := (g, ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g,
    QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ H))⟩)
  left_inv := by
    rintro ⟨q,h⟩
    have he : ((q.out * (h : G) : G) : G ⧸ H) = q := by
      have hh : ((q.out : G) : G ⧸ H) = (q.out * (h : G) : G) :=
        QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using h.property)
      exact hh.symm.trans (Quotient.out_eq' q)
    apply Prod.ext he
    apply Subtype.ext
    change (Quotient.out ((q.out * (h : G) : G) : G ⧸ H))⁻¹ * (q.out * h) = h
    rw [he, inv_mul_cancel_left]
  right_inv g := by
    change (Quotient.out (g : G ⧸ H)) * ((Quotient.out (g : G ⧸ H))⁻¹ * g) = g
    simp

private noncomputable def phaseEquiv {G X : Type} [CommGroup G] [Finite G]
    {r : G} {p : ℕ} (hr : orderOf r = p) :
    ((G ⧸ Subgroup.zpowers r) × X) × ZMod p ≃ G × X :=
  (Equiv.prodAssoc (G ⧸ Subgroup.zpowers r) X (ZMod p)).trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm X (ZMod p))).trans
      ((Equiv.prodAssoc (G ⧸ Subgroup.zpowers r) (ZMod p) X).symm.trans
        (Equiv.prodCongr
          ((Equiv.prodCongr (Equiv.refl _) (quotientPhase hr).toEquiv).trans
            (cosetsEquiv (Subgroup.zpowers r))) (Equiv.refl X))))

private theorem phaseEquiv_apply {G X : Type} [CommGroup G] [Finite G]
    {r : G} {p : ℕ} (hr : orderOf r = p) (q : G ⧸ Subgroup.zpowers r) (x : X) (t : ZMod p) :
    phaseEquiv hr ((q,x),t) =
      (q.out * (quotientPhase hr (Multiplicative.ofAdd t) : G), x) := by
  rfl

private theorem phaseEquiv_shift {G X : Type} [CommGroup G] [Finite G]
    {r : G} {p : ℕ} (hr : orderOf r = p)
    (z : ((G ⧸ Subgroup.zpowers r) × X) × ZMod p) :
    phaseEquiv hr (shift p _ z) = leftPerm r X (phaseEquiv hr z) := by
  rcases z with ⟨⟨q,x⟩,t⟩
  rw [shift, phaseEquiv_apply, phaseEquiv_apply]
  have h1 : quotientPhase hr (Multiplicative.ofAdd 1) = ⟨r, Subgroup.mem_zpowers r⟩ := by
    unfold quotientPhase
    exact zmodMulEquivOfGenerator_apply_ofAdd_one _ _
  have ht : Multiplicative.ofAdd (t + 1) =
      Multiplicative.ofAdd t * Multiplicative.ofAdd (1 : ZMod p) := rfl
  rw [ht, map_mul, h1]
  change (q.out * ((quotientPhase hr (Multiplicative.ofAdd t) : G) * r), x) =
    (r * (q.out * (quotientPhase hr (Multiplicative.ofAdd t) : G)), x)
  exact Prod.ext (by ac_rfl) rfl

private theorem rotation_count_dvd {G X : Type} [CommGroup G] [Finite G] [IsCyclic G]
    [Finite X] [Nonempty X] {p a : ℕ} [Fact p.Prime] (hG : Nat.card G = p^(a+1)) :
    p^(a+1) ∣ Nat.card (Pairs (G × X)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨r,hr⟩ := exists_prime_orderOf_dvd_card' (G := G) p (by rw [hG, pow_succ]; exact dvd_mul_left _ _)
  let B := (G ⧸ Subgroup.zpowers r) × X
  let _ := Fintype.ofFinite B
  have hB : Nat.card B * p = Nat.card G * Nat.card X := by
    calc
      Nat.card B * p = Nat.card (B × ZMod p) := by
        rw [Nat.card_prod B (ZMod p), Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]
      _ = Nat.card (G × X) := Nat.card_congr (phaseEquiv (X := X) hr)
      _ = _ := Nat.card_prod G X
  have hB' : Nat.card B = p^a * Nat.card X := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    simpa only [hG, pow_succ, mul_right_comm] using hB
  have ha : a < p^a := by
    have hh := Nat.factorization_lt p (pow_ne_zero a hp.ne_zero)
    simpa only [hp.factorization_pow, Finsupp.single_eq_same] using hh
  have hm : a+1 ≤ Fintype.card B := by
    rw [← Nat.card_eq_fintype_card, hB']
    exact (Nat.succ_le_of_lt ha).trans (Nat.le_mul_of_pos_right _ Nat.card_pos)
  have hfix : p^(a+1) ∣ Nat.card {fg : Pairs (G × X) // r • fg = fg} := by
    let e₁ : {fg : Pairs (G × X) // r • fg = fg} ≃ EquivariantPairs (G × X) (leftPerm r X) :=
      (Equiv.refl _).subtypeEquiv (relabel_fixed_iff (leftPerm r X))
    let e₂ := equivariantCongr (phaseEquiv (X := X) hr) (phaseEquiv_shift hr)
    rw [Nat.card_congr (e₁.trans e₂.symm)]
    exact (pow_dvd_pow p hm).trans (fixed_count_dvd B)
  rw [← fixed_add_nonfixed (X := Pairs (G × X)) r]
  exact Nat.dvd_add hfix (nonfixed_card_dvd hp hG r hr)

private theorem cp_dvd (n : ℕ) (hn : 0 < n) : n ∣ OMA.S_mo_42084.cp n := by
  classical
  let e : {fg : (Fin n → Fin n) × (Fin n → Fin n) // fg.1 ∘ fg.2 = fg.2 ∘ fg.1} ≃ Pairs (Fin n) :=
    (Equiv.refl _).subtypeEquiv (fun fg => funext_iff)
  have hc : OMA.S_mo_42084.cp n = Nat.card (Pairs (Fin n)) :=
    (Nat.card_eq_fintype_card.trans rfl).symm.trans (Nat.card_congr e)
  rw [hc, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p b hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  cases b with
  | zero => simp
  | succ a =>
    obtain ⟨k,hk⟩ := hd
    let G := Multiplicative (ZMod (p^(a+1)))
    let _ : NeZero (p^(a+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have hG : Nat.card G = p^(a+1) := by
      change Nat.card (ZMod (p^(a+1))) = _
      rw [Nat.card_eq_fintype_card, ZMod.card]
    have hCard : Fintype.card (G × Fin k) = Fintype.card (Fin n) := by
      rw [← Nat.card_eq_fintype_card, Nat.card_prod, hG, Nat.card_fin, Fintype.card_fin, hk]
    have hk' : 0 < k := by
      by_contra! h
      interval_cases k
      simp_all
    let _ : Nonempty (Fin k) := ⟨⟨0,hk'⟩⟩
    let e' := Fintype.equivOfCardEq hCard
    rw [← Nat.card_congr (relabelEquiv e')]
    exact rotation_count_dvd hG

open Finset
open scoped Nat

private def block (j t : ℕ) : ℕ := (j*t+1).ascFactorial (j-1)

/-- Product of the positive integers through j*m that are not multiples of j. -/
private def residual (j m : ℕ) : ℕ := ∏ t ∈ range m, block j t

private def cyc (j m : ℕ) : ℕ := j^m * m !

private theorem block_pos (j t : ℕ) : 0 < block j t := by
  unfold block
  rw [Nat.ascFactorial_eq_prod_range]
  exact Finset.prod_pos (fun i _ => by omega)

private theorem residual_pos (j m : ℕ) : 0 < residual j m :=
  Finset.prod_pos fun t _ => block_pos j t

private theorem cyc_pos {j : ℕ} (hj : 0 < j) (m : ℕ) : 0 < cyc j m :=
  Nat.mul_pos (pow_pos hj _) (Nat.factorial_pos _)

private theorem factorial_split {j : ℕ} (hj : 0 < j) (m : ℕ) :
    (j*m)! = cyc j m * residual j m := by
  induction m with
  | zero => simp [cyc, residual]
  | succ m ih =>
    have hb : (j*m+1).ascFactorial j = (j*(m+1)) * block j m := by
      have he : (j-1).succ = j := by omega
      have hh := Nat.ascFactorial_succ (n := j*m+1) (k := j-1)
      rw [he] at hh
      unfold block
      rw [hh, Nat.mul_succ]
      congr 1
      omega
    calc
      (j*(m+1))! = (j*m)! * (j*m+1).ascFactorial j := by
        rw [Nat.factorial_mul_ascFactorial, Nat.mul_succ]
      _ = cyc j (m+1) * residual j (m+1) := by
        rw [ih, hb]
        unfold cyc residual
        rw [prod_range_succ, pow_succ, Nat.factorial_succ]
        ring

private theorem factor_in_residual {j m x : ℕ} (hj : 0 < j) (hx : 0 < x)
    (hxm : x ≤ j*m) (hn : ¬j ∣ x) : x ∣ residual j m := by
  let t := (x-1) / j
  let i := (x-1) % j
  have ht : t < m := (Nat.div_lt_iff_lt_mul hj).mpr (by rw [Nat.mul_comm]; omega)
  have hi : i < j := Nat.mod_lt _ hj
  have hxi : j*t + i + 1 = x := by
    have h := Nat.div_add_mod (x-1) j
    change j*t + i = x-1 at h
    omega
  have hi' : i < j-1 := by
    by_contra! h
    apply hn
    use t+1
    rw [Nat.mul_succ]
    omega
  have hh : (j*t+1+i) ∣ block j t := by
    unfold block
    rw [Nat.ascFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem _ (mem_range.mpr hi')
  have hx' : x = j*t+1+i := by omega
  rw [← hx'] at hh
  exact
    (hh.trans (Finset.dvd_prod_of_mem (block j) (mem_range.mpr ht)))

private theorem factor_pair_of_composite {j : ℕ} (hj : 2 ≤ j) (hn : ¬j.Prime)
    (h4 : j ≠ 4) :
    ∃ x y : ℕ, 0 < x ∧ x < j ∧ 0 < y ∧ y < j ∧ x ≠ y ∧ j ∣ x*y := by
  obtain ⟨x,y,hx,hy,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq hj).mp hn
  have hx2 : 2 ≤ x := by
    by_contra! h
    interval_cases x <;> simp_all
  have hy2 : 2 ≤ y := by
    by_contra! h
    interval_cases y <;> simp_all
  by_cases h : x = y
  · subst y
    have hx' : 3 ≤ x := by
      by_contra! hh
      have : x = 2 := by omega
      exact h4 (by simp [this])
    refine ⟨x,2*x, by omega, by nlinarith, by omega, by nlinarith, by omega, ?_⟩
    use 2
    ring
  · exact ⟨x,y,by omega, by nlinarith, by omega, by nlinarith, h, dvd_rfl⟩

private theorem composite_pow_dvd_residual {j m : ℕ} (hj : 2 ≤ j) (hn : ¬j.Prime)
    (h4 : j ≠ 4) : j^m ∣ residual j m := by
  obtain ⟨x,y,hxp,hx,hyp,hy,hxy,hd⟩ := factor_pair_of_composite hj hn h4
  have hblock (t : ℕ) : j ∣ block j t := by
    have hxy' : x-1 ≠ y-1 := by omega
    have hs : ({x-1,y-1} : Finset ℕ) ⊆ range (j-1) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rw [mem_range]
      rcases hi with rfl | rfl <;> omega
    have hh := Finset.prod_dvd_prod_of_subset (f := fun i => j*t+1+i) _ _ hs
    rw [Finset.prod_pair hxy'] at hh
    have he₁ : j*t+1+(x-1) = j*t+x := by omega
    have he₂ : j*t+1+(y-1) = j*t+y := by omega
    rw [he₁, he₂] at hh
    have hD : j ∣ (j*t+x)*(j*t+y) := by
      obtain ⟨b,hb⟩ := hd
      use j*t*t + t*y + x*t + b
      calc
        (j*t+x)*(j*t+y) = j*(j*t*t + t*y + x*t) + x*y := by ring
        _ = _ := by rw [hb]; ring
    exact hD.trans (by simpa only [block, Nat.ascFactorial_eq_prod_range] using hh)
  unfold residual
  have hprod := Finset.prod_dvd_prod_of_dvd (s := range m) (f := fun _ => j)
    (g := block j) (fun t _ => hblock t)
  simpa using hprod

/-- The factors outside the multiples of j usually supply the full p-part of j*m. -/
private theorem good_residual {p j m : ℕ} (hp : p.Prime) (hj : 2 ≤ j) (hm : 0 < m)
    (hjp : j ≠ p) (h4 : p = 2 → j ≠ 4) :
    (j*m).factorization p ≤ (residual j m).factorization p := by
  have hj0 : j ≠ 0 := by omega
  have hm0 := hm.ne'
  have hw0 := Nat.mul_ne_zero hj0 hm0
  by_cases hpd : p ∣ j
  · have hnp : ¬j.Prime := by
      intro h
      exact hjp (((Nat.dvd_prime h).mp hpd).resolve_left hp.ne_one).symm
    have h4' : j ≠ 4 := by
      intro he
      rw [he, show 4 = 2 * 2 by decide] at hpd
      have hp2 := (hp.dvd_mul.mp hpd).elim id id
      exact h4 (((Nat.dvd_prime Nat.prime_two).mp hp2).resolve_left hp.ne_one) he
    have hd := composite_pow_dvd_residual (m := m) hj hnp h4'
    have hle := Nat.factorization_le_factorization_of_dvd_right (a := p) hd
      (pow_ne_zero _ hj0) (residual_pos j m).ne'
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hle
    rw [Nat.factorization_mul hj0 hm0, Finsupp.add_apply]
    have hv := hp.factorization_pos_of_dvd hj0 hpd
    have hm' := Nat.factorization_lt p hm0
    calc
      j.factorization p + m.factorization p ≤ j.factorization p + (m-1) := by omega
      _ ≤ j.factorization p + (m-1) * j.factorization p := by
        gcongr
        exact Nat.le_mul_of_pos_right _ hv
      _ = m * j.factorization p := by
        calc
          j.factorization p + (m-1) * j.factorization p =
              ((m-1)+1) * j.factorization p := by ring
          _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)]
      _ ≤ _ := hle
  · apply (hp.pow_dvd_iff_le_factorization (residual_pos j m).ne').mp
    have hd : p^(j*m).factorization p ∣ j*m :=
      (hp.pow_dvd_iff_le_factorization hw0).mpr le_rfl
    apply factor_in_residual (by omega) (pow_pos hp.pos _) (Nat.le_of_dvd (Nat.pos_of_ne_zero hw0) hd)
    intro h
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).mp h
    cases b with
    | zero => simp at hb; omega
    | succ b =>
      apply hpd
      rw [hb, pow_succ]
      exact dvd_mul_left _ _

private theorem valuation_factorial {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (n !).factorization p = n.factorization p + ((n-1) !).factorization p := by
  have he : n ! = n * (n-1) ! := by
    have h := Nat.factorial_succ (n-1)
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  rw [he, Nat.factorization_mul hn.ne' (Nat.factorial_ne_zero _), Finsupp.add_apply]

private theorem cyc_valuation_small {p j m : ℕ} (hp : p.Prime) (hj : 2 ≤ j) (hm : 0 < m)
    (hjp : j ≠ p) (h4 : p = 2 → j ≠ 4) :
    (cyc j m).factorization p ≤ ((j*m-1) !).factorization p := by
  have hj' : 0 < j := by omega
  have he := congrArg (fun k : ℕ => k.factorization p) (factorial_split hj' m)
  change ((j*m) !).factorization p = (cyc j m * residual j m).factorization p at he
  rw [valuation_factorial (Nat.mul_pos hj' hm),
    Nat.factorization_mul (cyc_pos hj' m).ne' (residual_pos j m).ne', Finsupp.add_apply] at he
  have h := good_residual hp hj hm hjp h4
  omega

private theorem cyc_four_valuation {m : ℕ} (hm : 0 < m) :
    (cyc 4 m).factorization 2 + 1 ≤ ((4*m) !).factorization 2 := by
  have hres : 2 ∣ residual 4 m :=
    factor_in_residual (by decide) (by decide) (by omega) (by decide)
  have hval := Nat.prime_two.factorization_pos_of_dvd (residual_pos 4 m).ne' hres
  rw [factorial_split (by decide : 0 < 4), Nat.factorization_mul
    (cyc_pos (by decide : 0 < 4) m).ne' (residual_pos 4 m).ne', Finsupp.add_apply]
  omega

private theorem multiset_sum_count (s : Multiset ℕ) :
    (∑ j ∈ s.toFinset, j * s.count j) = s.sum := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simpa [mul_comm] using (Finset.sum_list_map_count l fun i => i).symm

private theorem multiset_prod_count (s : Multiset ℕ) :
    s.prod = ∏ j ∈ s.toFinset, j ^ s.count j := by
  induction s using Quotient.inductionOn with
  | _ l =>
    simpa using Finset.prod_list_map_count l (fun i => i)

private theorem centralizer_mul_form {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ = (n - σ.cycleType.sum) ! *
      ∏ j ∈ σ.cycleType.toFinset, cyc j (σ.cycleType.count j) := by
  classical
  have h : OMA.S_mo_42084.centralizerCard σ =
      Nat.card (Subgroup.centralizer ({σ} : Set (Equiv.Perm (Fin n)))) := by
    unfold OMA.S_mo_42084.centralizerCard
    rw [← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    exact (Equiv.refl _).subtypeEquiv (fun τ => Subgroup.mem_centralizer_singleton_iff.symm)
  rw [h, Equiv.Perm.nat_card_centralizer, Fintype.card_fin, multiset_prod_count, mul_assoc,
    ← Finset.prod_mul_distrib]
  rfl

private theorem prod_cyc_dvd {s : Finset ℕ} (m : ℕ → ℕ) (h : ∀ j ∈ s, 0 < j) :
    (∏ j ∈ s, cyc j (m j)) ∣ (∑ j ∈ s, j*m j) ! := by
  have hprod : (∏ j ∈ s, cyc j (m j)) ∣ (∏ j ∈ s, (j*m j) !) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro j hj
    rw [factorial_split (h j hj)]
    exact dvd_mul_right _ _
  exact hprod.trans (Nat.prod_factorial_dvd_factorial_sum s (fun j => j*m j))

private theorem centralizer_rest_dvd {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (hj : j ∈ σ.cycleType.toFinset) :
    (n - σ.cycleType.sum) ! *
      (∏ k ∈ σ.cycleType.toFinset.erase j, cyc k (σ.cycleType.count k)) ∣
      (n-j*σ.cycleType.count j) ! := by
  let S := σ.cycleType.toFinset
  let m := σ.cycleType.count
  have hsum := Finset.add_sum_erase S (fun j => j*m j) hj
  rw [show (∑ k ∈ S, k*m k) = σ.cycleType.sum from multiset_sum_count _] at hsum
  have hle := σ.sum_cycleType_le
  rw [Fintype.card_fin] at hle
  have hd := prod_cyc_dvd (s := S.erase j) m (fun k hk =>
    σ.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hk)) |>.le
      |> Nat.lt_of_lt_of_le Nat.zero_lt_one)
  have h := Nat.factorial_mul_factorial_dvd_factorial_add (n-σ.cycleType.sum)
    (∑ k ∈ S.erase j, k*m k)
  have he : n - σ.cycleType.sum + (∑ k ∈ S.erase j, k * m k) = n - j*m j := by omega
  rw [he] at h
  exact (Nat.mul_dvd_mul_left _ hd).trans h

private theorem centralizer_factorial_dvd {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    OMA.S_mo_42084.centralizerCard σ ∣ n ! := by
  have hle : σ.cycleType.sum ≤ n := by
    simpa using σ.sum_cycleType_le
  have hp := prod_cyc_dvd σ.cycleType.count (s := σ.cycleType.toFinset)
    (fun k hk => Nat.zero_lt_of_lt (σ.one_lt_of_mem_cycleType (Multiset.mem_toFinset.mp hk)))
  rw [multiset_sum_count] at hp
  rw [centralizer_mul_form]
  apply (Nat.mul_dvd_mul_left _ hp).trans
  simpa only [Nat.sub_add_cancel hle] using
    Nat.factorial_mul_factorial_dvd_factorial_add (n - σ.cycleType.sum) σ.cycleType.sum

/-- Isolate the factor for one nontrivial cycle length and account for the remaining letters. -/
private theorem split_centralizer {n j : ℕ} (σ : Equiv.Perm (Fin n))
    (hj : j ∈ σ.cycleType) (hcpos : 0 < OMA.S_mo_42084.centralizerCard σ) :
    ∃ r : ℕ, r ≠ 0 ∧ r ∣ (n-j*σ.cycleType.count j) ! ∧
      OMA.S_mo_42084.centralizerCard σ = cyc j (σ.cycleType.count j) * r ∧
      j*σ.cycleType.count j ≤ n := by
  let r := (n - σ.cycleType.sum) ! *
    (∏ k ∈ σ.cycleType.toFinset.erase j, cyc k (σ.cycleType.count k))
  have hjm := Multiset.mem_toFinset.mpr hj
  have hc : OMA.S_mo_42084.centralizerCard σ = cyc j (σ.cycleType.count j) * r := by
    rw [centralizer_mul_form, ← Finset.mul_prod_erase _ _ hjm]
    dsimp [r]
    ring
  have hr : r ≠ 0 := by
    intro h0
    simp [h0] at hc
    exact hcpos.ne' hc
  refine ⟨r, hr, centralizer_rest_dvd σ hjm, hc, ?_⟩
  have hh := Finset.single_le_sum (f := fun i => i * σ.cycleType.count i)
    (fun i _ => Nat.zero_le _) hjm
  rw [multiset_sum_count] at hh
  exact hh.trans (by simpa using σ.sum_cycleType_le)

private theorem centralizer_conclusion {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hnot : ¬ OMA.S_mo_42084.centralizerCard σ ∣ (n-1) !) :
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ k ∈ σ.cycleType, k = p) ∨
    (4 ∣ n ∧ ∀ k ∈ σ.cycleType, k = 2 ∨ k = 4) := by
  let c := OMA.S_mo_42084.centralizerCard σ
  have cpos : 0 < c := Nat.pos_of_ne_zero fun h0 => by
    have hd := centralizer_factorial_dvd σ
    change c ∣ n ! at hd
    rw [h0] at hd
    exact Nat.factorial_ne_zero _ (Nat.zero_dvd.mp hd)
  have hb : ¬ ∀ p : ℕ, p.Prime → c.factorization p ≤ ((n-1) !).factorization p :=
    fun h => hnot ((Nat.factorization_prime_le_iff_dvd cpos.ne' (Nat.factorial_ne_zero _)).mp h)
  push Not at hb
  obtain ⟨p,hp,hbad⟩ := hb
  have hbound := Nat.factorization_le_factorization_of_dvd_right (a := p)
    (centralizer_factorial_dvd σ) cpos.ne' (Nat.factorial_ne_zero _)
  change c.factorization p ≤ (n !).factorization p at hbound
  rw [valuation_factorial hn] at hbound
  have hpn : p ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h, zero_add] at hbound
    omega
  have hlen : ∀ j ∈ σ.cycleType, j = p ∨ (p = 2 ∧ j = 4) := by
    intro j hj
    by_contra! h
    let m := σ.cycleType.count j
    let w := j * m
    have hm : 0 < m := Multiset.count_pos.mpr hj
    have hj2 := σ.two_le_of_mem_cycleType hj
    have hw : 0 < w := Nat.mul_pos (by omega) hm
    obtain ⟨r, hr, hrdvd, hc, hwn⟩ := split_centralizer σ hj cpos
    change w ≤ n at hwn
    change c = cyc j m * r at hc
    rw [hc, Nat.factorization_mul (cyc_pos (by omega) m).ne' hr, Finsupp.add_apply] at hbad
    have hv := cyc_valuation_small hp hj2 hm h.1 h.2
    change (cyc j m).factorization p ≤ ((w-1) !).factorization p at hv
    have he : w - 1 + (n-w) = n-1 := by omega
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add (w-1) (n-w)
    rw [he] at hd
    have hb := Nat.factorization_le_factorization_of_dvd_right (a := p) hd
      (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply] at hb
    have hv' := Nat.factorization_le_factorization_of_dvd_right (a := p) hrdvd
      hr (Nat.factorial_ne_zero _)
    change r.factorization p ≤ ((n-w) !).factorization p at hv'
    omega
  by_cases hall : ∀ k ∈ σ.cycleType, k = p
  · exact Or.inl ⟨p,hp,hpn,hall⟩
  · push Not at hall
    obtain ⟨j,hj,hneq⟩ := hall
    obtain ⟨hp2,rfl⟩ := (hlen j hj).resolve_left hneq
    subst p
    refine Or.inr ⟨?_, fun k hk => (hlen k hk).imp_right And.right⟩
    let m := σ.cycleType.count 4
    let w := 4 * m
    have hm : 0 < m := Multiset.count_pos.mpr hj
    obtain ⟨r, hr, hrdvd, hc, hwn⟩ := split_centralizer σ hj cpos
    change w ≤ n at hwn
    change c = cyc 4 m * r at hc
    rw [hc, Nat.factorization_mul (cyc_pos (by decide : 0 < 4) m).ne' hr, Finsupp.add_apply] at hbad
    have hv := cyc_four_valuation hm
    change (cyc 4 m).factorization 2 + 1 ≤ (w !).factorization 2 at hv
    have hd := Nat.factorial_mul_factorial_dvd_factorial hwn
    have hb := Nat.factorization_le_factorization_of_dvd_right (a := 2) hd
      (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _)
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      valuation_factorial hn] at hb
    have hv' := Nat.factorization_le_factorization_of_dvd_right (a := 2) hrdvd
      hr (Nat.factorial_ne_zero _)
    change r.factorization 2 ≤ ((n-w) !).factorization 2 at hv'
    have h2 : 2 ≤ n.factorization 2 := by omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr h2

end OMA.Mo42084

theorem OMA.solution : type_of% @OMA.S_mo_42084.main :=
  ⟨OMA.Mo42084.cp_dvd, @OMA.Mo42084.centralizer_conclusion⟩
