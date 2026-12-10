import OMAStatements.S_mo_431492

namespace MO431492

abbrev K := ZMod 2
abbrev Base := K × K
abbrev Coeff := K × K × K
abbrev q0 := Multiplicative Base

def cross (x y : Base) : Coeff := (x.1 * y.1, x.2 * y.2, x.1 * y.2)

lemma q1 (x : Base) : cross 0 x = 0 := by simp [cross]
lemma q2 (x : Base) : cross x 0 = 0 := by simp [cross]

lemma q3 (x y z : Base) :
    cross x y + cross (x + y) z = cross y z + cross x (y + z) := by
  apply Prod.ext
  · simp only [cross, Prod.fst_add]
    ring
  · apply Prod.ext <;> simp only [cross, Prod.fst_add, Prod.snd_add] <;> ring

structure q4 where
  base : Base
  extra : Coeff

lemma q4.extensional {x y : q4}
    (hb : x.base = y.base) (he : x.extra = y.extra) : x = y := by
  cases x
  cases y
  congr

instance : One q4 := ⟨⟨0, 0⟩⟩
instance : Mul q4 :=
  ⟨fun x y => ⟨x.base + y.base, x.extra + y.extra + cross x.base y.base⟩⟩
instance : Inv q4 :=
  ⟨fun x => ⟨-x.base, -x.extra - cross (-x.base) x.base⟩⟩

instance : Group q4 := Group.ofLeftAxioms
  (by
    intro x y z
    apply q4.extensional
    · exact add_assoc x.base y.base z.base
    · change (x.extra + y.extra + cross x.base y.base) + z.extra +
        cross (x.base + y.base) z.base =
        x.extra + (y.extra + z.extra + cross y.base z.base) +
          cross x.base (y.base + z.base)
      rw [show (x.extra + y.extra + cross x.base y.base) + z.extra +
          cross (x.base + y.base) z.base =
          x.extra + (y.extra + z.extra) +
            (cross x.base y.base + cross (x.base + y.base) z.base) by abel,
        q3]
      abel)
  (by
    intro x
    apply q4.extensional
    · exact zero_add x.base
    · change 0 + x.extra + cross 0 x.base = x.extra
      rw [q1, zero_add, add_zero])
  (by
    intro x
    apply q4.extensional
    · exact neg_add_cancel x.base
    · change -x.extra - cross (-x.base) x.base + x.extra +
        cross (-x.base) x.base = 0
      abel)

def q5 : q4 →* q0 where
  toFun x := Multiplicative.ofAdd x.base
  map_one' := rfl
  map_mul' _ _ := rfl

lemma q6 : (1 : q4).extra = 0 := rfl

lemma q7 (x y : q4) :
    (x * y).extra = x.extra + y.extra + cross x.base y.base := rfl

def q8 (a b : Coeff) : K :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

lemma q9 (a x y : Coeff) :
    q8 a (x + y) = q8 a x + q8 a y := by
  simp only [q8, Prod.fst_add, Prod.snd_add]
  ring

lemma qa (a b x : Coeff) :
    q8 (a - b) x = q8 a x - q8 b x := by
  simp only [q8, Prod.fst_sub, Prod.snd_sub]
  ring

def qb (a : Coeff) (x y : q0) : K :=
  q8 a (cross x.toAdd y.toAdd)

lemma qc (a : Coeff) (x : q0) : qb a 1 x = 0 := by
  change q8 a (cross 0 x.toAdd) = 0
  simp [q1, q8]

lemma qd (a : Coeff) (x : q0) : qb a x 1 = 0 := by
  change q8 a (cross x.toAdd 0) = 0
  simp [q2, q8]

lemma qe {n : ℕ} {R : Set (FreeGroup (Fin n))}
    (e : PresentedGroup R ≃* q0) (a : Coeff) (c : FreeGroup (Fin n) → K)
    (h1 : c 1 = 0)
    (hm : ∀ x y, c (x * y) = c x + c y +
      qb a (e (PresentedGroup.mk R x)) (e (PresentedGroup.mk R y)))
    (hR : ∀ x ∈ R, c x = 0) (x : FreeGroup (Fin n))
    (hx : e (PresentedGroup.mk R x) = 1) : c x = 0 := by
  let q : FreeGroup (Fin n) →* q0 := e.toMonoidHom.comp (PresentedGroup.mk R)
  change ∀ x y, c (x * y) = c x + c y + qb a (q x) (q y) at hm
  let N : Subgroup (FreeGroup (Fin n)) :=
    { carrier := {w | q w = 1 ∧ c w = 0}
      one_mem' := ⟨map_one q, h1⟩
      mul_mem' := by
        rintro u v ⟨hu, hcu⟩ ⟨hv, hcv⟩
        change q (u * v) = 1 ∧ c (u * v) = 0
        exact ⟨by simp [hu, hv], by simp [hm, hu, hcu, hcv, qc]⟩
      inv_mem' := by
        rintro u ⟨hu, hcu⟩
        change q u⁻¹ = 1 ∧ c u⁻¹ = 0
        refine ⟨by simp [hu], ?_⟩
        have hh := hm u u⁻¹
        simpa [h1, hu, hcu, qc] using hh.symm }
  let : N.Normal := ⟨by
    rintro u ⟨hu, hcu⟩ v
    change q (v * u * v⁻¹) = 1 ∧ c (v * u * v⁻¹) = 0
    refine ⟨by simp [hu], ?_⟩
    have hh := hm v v⁻¹
    rw [mul_inv_cancel, h1] at hh
    simpa only [hm (v * u) v⁻¹, hm v u, map_mul, hu, mul_one, hcu, add_zero,
      qd] using hh.symm⟩
  have hle : Subgroup.normalClosure R ≤ N := Subgroup.normalClosure_le_normal (by
    intro r hr
    change e (PresentedGroup.mk R r) = 1 ∧ c r = 0
    exact ⟨by rw [PresentedGroup.one_of_mem hr, map_one], hR r hr⟩)
  have hp : PresentedGroup.mk R x = 1 := e.injective (hx.trans e.map_one.symm)
  have hmem : x ∈ Subgroup.normalClosure R := (QuotientGroup.eq_one_iff x).mp hp
  exact (hle hmem).2

def first : q0 := Multiplicative.ofAdd (1, 0)
def qf : q0 := Multiplicative.ofAdd (0, 1)

lemma qg : first * first = 1 := by decide
lemma qh : qf * qf = 1 := by decide

lemma qi : ∀ g : q0, g = 1 ∨ g = first ∨ g = qf ∨ g = first * qf := by
  decide

lemma detect {F : Type} [Group F] (q : F →* q0)
    (a : Coeff) (c : F → K)
    (hm : ∀ x y, c (x * y) = c x + c y + qb a (q x) (q y))
    (hk : ∀ x, q x = 1 → c x = 0)
    (u v : F) (hu : q u = first) (hv : q v = qf)
    (hcu : c u = 0) (hcv : c v = 0) : a = 0 ∧ ∀ x, c x = 0 := by
  have hconst (x y : F) (hxy : q x = q y) : c x = c y := by
    have hd : q (x⁻¹ * y) = 1 := by simp [hxy]
    have hh := hm x (x⁻¹ * y)
    simpa [hd, hk _ hd, qd] using hh.symm
  have hA : a.1 = 0 := by
    have hs : q (u * u) = 1 := by rw [map_mul, hu, qg]
    have hh := hm u u
    rw [hk _ hs, hcu, hu] at hh
    simpa [qb, first, cross, q8] using hh.symm
  have hB : a.2.1 = 0 := by
    have hs : q (v * v) = 1 := by rw [map_mul, hv, qh]
    have hh := hm v v
    rw [hk _ hs, hcv, hv] at hh
    simpa [qb, qf, cross, q8] using hh.symm
  have hC : a.2.2 = 0 := by
    have he := hconst (u * v) (v * u) (by simp [mul_comm])
    simp only [hm, hcu, hcv, zero_add, hu, hv] at he
    simpa [qb, first, qf, cross, q8] using he
  have ha : a = 0 := Prod.ext hA (Prod.ext hB hC)
  have huv : c (u * v) = 0 := by simp [hm, ha, q8, qb, hcu, hcv]
  refine ⟨ha, fun x => ?_⟩
  rcases qi (q x) with h | h | h | h
  · exact hk x h
  · exact (hconst x u (h.trans hu.symm)).trans hcu
  · exact (hconst x v (h.trans hv.symm)).trans hcv
  · exact (hconst x (u * v) (by simpa [map_mul, hu, hv] using h)).trans huv

open scoped BigOperators

def qj (n : ℕ) : FreeGroup (Fin n) →* Multiplicative (Fin n → K) :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (Pi.single i (1 : K)))

def qk {n : ℕ} (q : FreeGroup (Fin n) →* q0) :
    FreeGroup (Fin n) →* q4 :=
  FreeGroup.lift (fun i => ⟨(q (FreeGroup.of i)).toAdd, 0⟩)

lemma ql {n : ℕ} (q : FreeGroup (Fin n) →* q0) (x : FreeGroup (Fin n)) :
    (qk q x).base = (q x).toAdd := by
  have he : q5.comp (qk q) = q := by
    apply FreeGroup.ext_hom
    intro i
    change q5 (qk q (FreeGroup.of i)) = _
    rw [qk, FreeGroup.lift_apply_of]
    rfl
  exact congrArg (fun f : FreeGroup (Fin n) →* q0 => (f x).toAdd) he

def qm {n : ℕ} (q : FreeGroup (Fin n) →* q0) (a : (Fin n → K) × Coeff)
    (x : FreeGroup (Fin n)) : K :=
  (∑ i, a.1 i * (qj n x).toAdd i) + q8 a.2 (qk q x).extra

lemma qn {n : ℕ} (q : FreeGroup (Fin n) →* q0) (a : (Fin n → K) × Coeff) :
    qm q a 1 = 0 := by
  simp [qm, q6, q8]

lemma qo {n : ℕ} (q : FreeGroup (Fin n) →* q0) (a : (Fin n → K) × Coeff)
    (x y : FreeGroup (Fin n)) :
    qm q a (x * y) = qm q a x + qm q a y + qb a.2 (q x) (q y) := by
  unfold qm
  rw [map_mul (qj n), map_mul (qk q), q7, q9,
    q9, ql, ql]
  change (∑ i, a.1 i * ((qj n x).toAdd i + (qj n y).toAdd i)) +
    _ = _
  simp only [mul_add, Finset.sum_add_distrib]
  unfold qb
  abel

lemma qp {n : ℕ} (q : FreeGroup (Fin n) →* q0)
    (a b : (Fin n → K) × Coeff) (x : FreeGroup (Fin n)) :
    qm q (a - b) x = qm q a x - qm q b x := by
  simp only [qm, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    qa]
  abel

lemma qq {n : ℕ} (q : FreeGroup (Fin n) →* q0) (a : (Fin n → K) × Coeff)
    (i : Fin n) : qm q a (FreeGroup.of i) = a.1 i := by
  classical
  simp only [qm, qj, qk, FreeGroup.lift_apply_of]
  change (∑ j, a.1 j * (Pi.single i (1 : K) : Fin n → K) j) + q8 a.2 0 = _
  rw [show q8 a.2 0 = 0 by simp [q8], add_zero, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

end MO431492

open MO431492 in
theorem OMA.solution : type_of% @OMA.S_mo_431492.main := by
  classical
  refine ⟨q0, inferInstance, inferInstance, ?_⟩
  intro n R hR ⟨e⟩
  let q : FreeGroup (Fin n) →* q0 := e.toMonoidHom.comp (PresentedGroup.mk R)
  have hq : Function.Surjective q := e.surjective.comp (PresentedGroup.mk_surjective R)
  obtain ⟨u, hu⟩ := hq first
  obtain ⟨v, hv⟩ := hq qf

  let evaluations (a : (Fin n → K) × Coeff) : (R → K) × K × K :=
    (fun r => qm q a r.val, qm q a u, qm q a v)
  have hinj : Function.Injective evaluations := by
    intro a b hab
    let d := a - b
    have hd (x : FreeGroup (Fin n)) (hx : qm q a x = qm q b x) :
        qm q d x = 0 := by
      change qm q (a - b) x = 0
      rw [qp, hx, sub_self]
    have hr (x : FreeGroup (Fin n)) (hx : x ∈ R) : qm q d x = 0 :=
      hd x (congrFun (congrArg Prod.fst hab) ⟨x, hx⟩)
    have hdu : qm q d u = 0 := hd u (congrArg (fun z => z.2.1) hab)
    have hdv : qm q d v = 0 := hd v (congrArg (fun z => z.2.2) hab)
    obtain ⟨hc, hz⟩ := detect q d.2 (qm q d) (qo q d)
      (qe e d.2 (qm q d) (qn q d) (qo q d) hr)
      u v hu hv hdu hdv
    have hd0 : d = 0 := by
      apply Prod.ext
      · funext i
        change d.1 i = 0
        simpa only [qq] using hz (FreeGroup.of i)
      · exact hc
    exact sub_eq_zero.mp hd0
  let : Fintype R := hR.fintype
  have hcard := Fintype.card_le_of_injective evaluations hinj
  have hcardR : Fintype.card R = R.ncard :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq R)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, hcardR] at hcard
  have hpow : (2 : ℕ) ^ (n + 3) ≤ 2 ^ (R.ncard + 2) := by
    simpa only [pow_add, show (2 : ℕ) ^ 3 = 2 * (2 * 2) by rfl,
      show (2 : ℕ) ^ 2 = 2 * 2 by rfl] using hcard
  have h := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp hpow
  omega
