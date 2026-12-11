import OMAStatements.S_mo_120434

namespace OMA.Mo120434Proof

open OMA.S_mo_120434
open Function
open scoped Function

private def step (M : FrobMod) : M.carrier →+ M.carrier :=
  M.frob - AddMonoidHom.id _

private def iterMap (M : FrobMod) : ℕ → M.carrier →+ M.carrier
  | 0 => AddMonoidHom.id _
  | n + 1 => M.frob.comp (iterMap M n)

private theorem iterMap_apply (M : FrobMod) (n : ℕ) (x : M.carrier) :
    iterMap M n x = (M.frob^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change M.frob (iterMap M n x) = _
    rw [ih]

private def normMap (M : FrobMod) : ℕ → M.carrier →+ M.carrier
  | 0 => 0
  | n + 1 => normMap M n + iterMap M n

private theorem normMap_apply (M : FrobMod) (n : ℕ) (x : M.carrier) :
    normMap M n x = frobNorm M n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change normMap M n x + iterMap M n x = frobNorm M n x + _
    rw [ih, iterMap_apply]

private theorem iter_mul_fixed {α : Type*} {f : α → α} {x : α} {p : ℕ}
    (h : (f^[p]) x = x) (q : ℕ) : (f^[p * q]) x = x := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Nat.mul_succ, iterate_add_apply, h, ih]

private theorem norm_append (M : FrobMod) (p n : ℕ) (x : M.carrier) :
    frobNorm M (p + n) x = frobNorm M p x + frobNorm M n ((M.frob^[p]) x) := by
  induction n with
  | zero => simp [frobNorm]
  | succ n ih =>
    change frobNorm M (p + n) x + (M.frob^[p + n]) x =
      frobNorm M p x + (frobNorm M n ((M.frob^[p]) x) + (M.frob^[n]) ((M.frob^[p]) x))
    rw [ih, Nat.add_comm p n, iterate_add_apply, add_assoc]

private theorem norm_mul {M : FrobMod} {x : M.carrier} {p : ℕ}
    (h : (M.frob^[p]) x = x) (q : ℕ) :
    frobNorm M (p * q) x = q • frobNorm M p x := by
  induction q with
  | zero => simp [frobNorm]
  | succ q ih => rw [Nat.mul_succ, norm_append, iter_mul_fixed h q, ih, succ_nsmul]

private theorem norm_step (M : FrobMod) (n : ℕ) (x : M.carrier) :
    frobNorm M n (step M x) = (M.frob^[n]) x - x := by
  induction n with
  | zero => simp [frobNorm]
  | succ n ih =>
    change frobNorm M n (step M x) + (M.frob^[n]) (step M x) = _
    rw [ih, show step M x = M.frob x - x from rfl]
    simp only [← iterMap_apply, map_sub]
    simp only [iterMap_apply]
    rw [← iterate_succ_apply, sub_add_sub_cancel']

private theorem step_iter (M : FrobMod) (n : ℕ) (x : M.carrier) :
    step M ((M.frob^[n]) x) = (M.frob^[n]) (step M x) := by
  change M.frob ((M.frob^[n]) x) - (M.frob^[n]) x =
    (M.frob^[n]) (M.frob x - x)
  simp only [← iterMap_apply, map_sub]
  simp only [iterMap_apply]
  rw [← iterate_succ_apply' (f := M.frob) n x, iterate_succ_apply]

private theorem step_norm (M : FrobMod) (n : ℕ) (x : M.carrier) :
    step M (frobNorm M n x) = (M.frob^[n]) x - x := by
  induction n with
  | zero => simp [frobNorm]
  | succ n ih =>
    change step M (frobNorm M n x + (M.frob^[n]) x) = _
    rw [map_add, ih, show step M ((M.frob^[n]) x) =
      M.frob ((M.frob^[n]) x) - (M.frob^[n]) x from rfl,
      sub_add_sub_cancel', iterate_succ_apply']

private theorem norm_natural {M N : FrobMod} (f : FrobHom M N)
    (n : ℕ) (x : M.carrier) :
    f.toAddHom (frobNorm M n x) = frobNorm N n (f.toAddHom x) := by
  have iter : ∀ k : ℕ, f.toAddHom ((M.frob^[k]) x) = (N.frob^[k]) (f.toAddHom x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply', f.comm_frob, ih]
  induction n with
  | zero => exact map_zero _
  | succ n ih =>
    change f.toAddHom (frobNorm M n x + (M.frob^[n]) x) =
      frobNorm N n (f.toAddHom x) + (N.frob^[n]) (f.toAddHom x)
    rw [map_add, ih, iter]

private theorem step_natural {M N : FrobMod} (f : FrobHom M N) (x : M.carrier) :
    f.toAddHom (step M x) = step N (f.toAddHom x) := by
  change f.toAddHom (M.frob x - x) = N.frob (f.toAddHom x) - f.toAddHom x
  rw [map_sub, f.comm_frob]

private theorem cocycle_of_norm {M : FrobMod} {x : M.carrier} {n : ℕ}
    (hn : 0 < n) (h : frobNorm M n x = 0) : ∃ k : ℕ, 0 < k ∧
      (M.frob^[k]) x = x ∧ frobNorm M k x = 0 :=
  ⟨n, hn, sub_eq_zero.mp (by rw [← step_norm, h, map_zero]), h⟩

private abbrev q (M : FrobMod) (x : M.carrier) : Coinvar M :=
  Quotient.mk (coinvarSetoid M) x

private abbrev cls (M : FrobMod) (x : ContZ1 M) : ContH1 M :=
  Quotient.mk (contH1Setoid M) x

private theorem q_eq {M : FrobMod} {x y : M.carrier} :
    q M x = q M y ↔ ∃ z, x - y = step M z :=
  ⟨Quotient.exact, @Quotient.sound _ (coinvarSetoid M) x y⟩

private theorem cls_eq {M : FrobMod} {x y : ContZ1 M} :
    cls M x = cls M y ↔ ∃ z, x.1 - y.1 = step M z :=
  ⟨Quotient.exact, @Quotient.sound _ (contH1Setoid M) x y⟩

private theorem cls_zero {M : FrobMod} {x : ContZ1 M} :
    cls M x = contH1Zero M ↔ ∃ z, x.1 = step M z := by
  let z : ContZ1 M := ⟨0, cocycle_of_norm Nat.one_pos (add_zero 0)⟩
  change cls M x = cls M z ↔ _
  exact cls_eq.trans (by change (∃ w, x.1 - 0 = step M w) ↔ _; simp only [sub_zero])

private def coinMap (M : FrobMod) : M.carrier →+ Coinvar M where
  toFun := q M
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem coin_torsion_step {M : FrobMod} {x : M.carrier} {n : ℕ}
    (h : n • q M x = 0) : ∃ z, n • x = step M z := by
  change n • coinMap M x = coinMap M 0 at h
  rw [← map_nsmul] at h
  change q M (n • x) = q M 0 at h
  simpa only [sub_zero] using q_eq.mp h

private theorem eval_bijective (M : FrobMod) : Bijective (contH1ToCoinvarTors M) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact cls_eq.mpr (q_eq.mp (congrArg Subtype.val h))
  · intro a
    rcases a with ⟨a, ha⟩
    revert ha
    refine Quotient.inductionOn a ?_
    intro x hx
    rcases hx with ⟨n, hn, hx⟩
    rcases coin_torsion_step hx with ⟨z, hz⟩
    rcases M.discrete x with ⟨p, hp, hpx⟩
    rcases M.discrete z with ⟨r, hr, hrz⟩
    have hfix := iter_mul_fixed hpx r
    have hzero : n • frobNorm M (p * r) x = 0 := by
      rw [← normMap_apply, ← map_nsmul, hz, normMap_apply, norm_step,
        Nat.mul_comm p r, iter_mul_fixed hrz p, sub_self]
    have hnorm : frobNorm M (p * r * n) x = 0 := (norm_mul hfix n).trans hzero
    refine ⟨cls M ⟨x, cocycle_of_norm (Nat.mul_pos (Nat.mul_pos hp hr) hn) hnorm⟩, ?_⟩
    exact Subtype.ext rfl

private theorem step_zero {M : FrobMod} {x : M.carrier} :
    step M x = 0 ↔ M.frob x = x :=
  sub_eq_zero

private def mapCycle {M N : FrobMod} (f : FrobHom M N) (x : ContZ1 M) : ContZ1 N :=
  ⟨f.toAddHom x.1, by
    obtain ⟨n, hn, _, h⟩ := x.2
    exact cocycle_of_norm hn (by rw [← norm_natural, h, map_zero])⟩

private theorem cls_map {M N : FrobMod} (f : FrobHom M N) (x : ContZ1 M) :
    contH1Map f (cls M x) = cls N (mapCycle f x) := rfl

private theorem map_zero_class {M N : FrobMod} (f : FrobHom M N) :
    contH1Map f (contH1Zero M) = contH1Zero N := by
  let z : ContZ1 M := ⟨0, cocycle_of_norm Nat.one_pos (add_zero 0)⟩
  change contH1Map f (cls M z) = _
  rw [cls_map, cls_zero]
  exact ⟨0, (map_zero f.toAddHom).trans (map_zero (step N)).symm⟩

private theorem fixed_torsion {M : FrobMod} (ht : IsTorsionCoinvar M)
    {x : M.carrier} (hx : M.frob x = x) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  obtain ⟨n, hn, hq⟩ := ht (q M x)
  obtain ⟨z, hz⟩ := coin_torsion_step hq
  obtain ⟨r, hr, hzr⟩ := M.discrete z
  have he : n • frobNorm M r x = 0 := by
    rw [← normMap_apply, ← map_nsmul, hz, normMap_apply, norm_step, hzr, sub_self]
  have hnorm : frobNorm M r x = r • x := by
    have h := norm_mul (p := 1) (show (M.frob^[1]) x = x from hx) r
    simpa [frobNorm] using h
  rw [hnorm, smul_smul] at he
  exact ⟨n * r, Nat.mul_pos hn hr, he⟩

private theorem exact_sequence {A B C : FrobMod} (i : FrobHom A B) (p : FrobHom B C)
    (h : ShortExactFrob i p) :
    ∃ δ : FrobH0 C → ContH1 A,
      Injective (frobH0Map i) ∧
      (∀ y : FrobH0 B, (frobH0Map p y).1 = 0 ↔ ∃ x : FrobH0 A, frobH0Map i x = y) ∧
      (∀ z : FrobH0 C, δ z = contH1Zero A ↔ ∃ y : FrobH0 B, frobH0Map p y = z) ∧
      (∀ a : ContH1 A, contH1Map i a = contH1Zero B ↔ ∃ z : FrobH0 C, δ z = a) ∧
      (∀ b : ContH1 B, contH1Map p b = contH1Zero C ↔ ∃ a : ContH1 A, contH1Map i a = b) ∧
      (IsTorsionCoinvar A → Surjective (contH1Map p)) := by
  classical
  have hpi (x : A.carrier) : p.toAddHom (i.toAddHom x) = 0 :=
    (h.exact _).mpr ⟨x, rfl⟩
  let lift (z : C.carrier) : B.carrier := Classical.choose (h.surj z)
  have hl (z : C.carrier) : p.toAddHom (lift z) = z := Classical.choose_spec (h.surj z)
  have cycle_lift (b : B.carrier) (hb : p.toAddHom b = 0) {n : ℕ}
      (hn : 0 < n) (hnorm : frobNorm B n b = 0) :
      ∃ a : ContZ1 A, i.toAddHom a.1 = b := by
    obtain ⟨a, ha⟩ := (h.exact b).mp hb
    refine ⟨⟨a, cocycle_of_norm hn ?_⟩, ha⟩
    apply h.inj
    rw [norm_natural, ha, hnorm, map_zero]
  have connect (z : FrobH0 C) : ∃ a : ContZ1 A, i.toAddHom a.1 = step B (lift z.1) := by
    obtain ⟨n, hn, hz⟩ := B.discrete (lift z.1)
    refine cycle_lift _ ?_ hn ?_
    · rw [step_natural, hl, step_zero]
      exact z.2
    · rw [norm_step, hz, sub_self]
  let d (z : FrobH0 C) : ContZ1 A := Classical.choose (connect z)
  have hd (z : FrobH0 C) : i.toAddHom (d z).1 = step B (lift z.1) :=
    Classical.choose_spec (connect z)
  refine ⟨fun z => cls A (d z), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y he
    exact Subtype.ext (h.inj (congrArg Subtype.val he))
  · intro y
    change p.toAddHom y.1 = 0 ↔ _
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (h.exact y.1).mp hy
      refine ⟨⟨x, h.inj ?_⟩, Subtype.ext hx⟩
      rw [i.comm_frob, hx]
      exact y.2
    · rintro ⟨x, hx⟩
      have hv : i.toAddHom x.1 = y.1 := congrArg Subtype.val hx
      rw [← hv, hpi]
  · intro z
    rw [cls_zero]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨⟨lift z.1 - i.toAddHom x, step_zero.mp ?_⟩, Subtype.ext ?_⟩
      · rw [map_sub, ← step_natural, ← hx, hd, sub_self]
      · change p.toAddHom (lift z.1 - i.toAddHom x) = z.1
        rw [map_sub, hpi, hl, sub_zero]
    · rintro ⟨y, hy⟩
      have hv : p.toAddHom y.1 = z.1 := congrArg Subtype.val hy
      obtain ⟨x, hx⟩ := (h.exact (lift z.1 - y.1)).mp (by rw [map_sub, hl, hv, sub_self])
      refine ⟨x, h.inj ?_⟩
      rw [hd, step_natural, hx, map_sub, step_zero.mpr y.2, sub_zero]
  · intro a
    refine Quotient.inductionOn a ?_
    intro a
    rw [cls_map, cls_zero]
    change (∃ y, i.toAddHom a.1 = step B y) ↔ ∃ z, cls A (d z) = cls A a
    constructor
    · rintro ⟨y, hy⟩
      let z : FrobH0 C := ⟨p.toAddHom y, step_zero.mp (by rw [← step_natural, ← hy, hpi])⟩
      obtain ⟨x, hx⟩ := (h.exact (lift z.1 - y)).mp (by
        rw [map_sub, hl]
        exact sub_self _)
      refine ⟨z, cls_eq.mpr ⟨x, h.inj ?_⟩⟩
      rw [map_sub, hd, hy, step_natural, hx, map_sub]
    · rintro ⟨z, hz⟩
      obtain ⟨x, hx⟩ := cls_eq.mp hz
      refine ⟨lift z.1 - i.toAddHom x, ?_⟩
      rw [map_sub, ← step_natural, ← hd, ← map_sub i.toAddHom, ← hx, sub_sub_cancel]
  · intro b
    refine Quotient.inductionOn b ?_
    intro b
    rw [cls_map, cls_zero]
    change (∃ z, p.toAddHom b.1 = step C z) ↔ _
    constructor
    · rintro ⟨z, hz⟩
      let y := lift z
      obtain ⟨n, hn, hbn, hb0⟩ := b.2
      obtain ⟨r, hr, hyr⟩ := B.discrete y
      have hnorm : frobNorm B (n * r) (b.1 - step B y) = 0 := by
        rw [← normMap_apply, map_sub, normMap_apply, normMap_apply, norm_mul hbn,
          hb0, smul_zero, norm_step, Nat.mul_comm n r, iter_mul_fixed hyr, sub_self, sub_zero]
      obtain ⟨a, ha⟩ := cycle_lift _ (by rw [map_sub, hz, step_natural, hl, sub_self])
        (Nat.mul_pos hn hr) hnorm
      refine ⟨cls A a, ?_⟩
      rw [cls_map]
      exact cls_eq.mpr ⟨-y, by
        change i.toAddHom a.1 - b.1 = step B (-y)
        rw [ha, map_neg, sub_sub_cancel_left]⟩
    · rintro ⟨a, ha⟩
      revert ha
      refine Quotient.inductionOn a ?_
      intro a ha
      rw [cls_map] at ha
      obtain ⟨y, hy⟩ := cls_eq.mp ha
      have hy' := congrArg p.toAddHom hy
      change p.toAddHom (i.toAddHom a.1 - b.1) = p.toAddHom (step B y) at hy'
      rw [map_sub, hpi, zero_sub, step_natural] at hy'
      exact ⟨-p.toAddHom y, by rw [map_neg, ← hy', neg_neg]⟩
  · intro ht c
    refine Quotient.inductionOn c ?_
    intro c
    let y := lift c.1
    obtain ⟨n, hn, hcn, hc0⟩ := c.2
    obtain ⟨r, hr, hyr⟩ := B.discrete y
    have hy : (B.frob^[r * n]) y = y := iter_mul_fixed hyr n
    obtain ⟨a, ha⟩ := (h.exact (frobNorm B (r * n) y)).mp (by
      rw [norm_natural, hl, Nat.mul_comm r n, norm_mul hcn, hc0, smul_zero])
    have hafix : A.frob a = a := step_zero.mp (h.inj (by
      rw [step_natural, ha, step_norm, hy, sub_self, map_zero]))
    obtain ⟨k, hk, ha0⟩ := fixed_torsion ht hafix
    have hy0 : frobNorm B (r * n * k) y = 0 := by
      rw [norm_mul hy, ← ha, ← map_nsmul, ha0, map_zero]
    let b : ContZ1 B := ⟨y, cocycle_of_norm (Nat.mul_pos (Nat.mul_pos hr hn) hk) hy0⟩
    refine ⟨cls B b, ?_⟩
    rw [cls_map]
    exact congrArg (cls C) (Subtype.ext (hl c.1))

private theorem list_period {I : Type*} (M : I → FrobMod)
    (x : ∀ v, (M v).carrier) (S : List I) :
    ∃ n : ℕ, 0 < n ∧ ∀ v ∈ S, ((M v).frob^[n]) (x v) = x v := by
  induction S with
  | nil => exact ⟨1, Nat.one_pos, by simp⟩
  | cons u S ih =>
    obtain ⟨p, hp, hu⟩ := (M u).discrete (x u)
    obtain ⟨n, hn, hS⟩ := ih
    refine ⟨p * n, Nat.mul_pos hp hn, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact iter_mul_fixed hu n
    · rw [Nat.mul_comm]
      exact iter_mul_fixed (hS v hv) p

private theorem integral_iter {M : FrobMod} (U : IntegralSub M)
    {x : M.carrier} (hx : U.mem x) (n : ℕ) : U.mem ((M.frob^[n]) x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate_succ_apply']; exact U.frob_mem ih

private theorem period_of_diff (M : FrobMod) (y : M.carrier) (n E : ℕ)
    (hf : M.frob ((M.frob^[n]) y - y) = (M.frob^[n]) y - y)
    (he : E • ((M.frob^[n]) y - y) = 0) :
    (M.frob^[n * E]) y = y := by
  let d := (M.frob^[n]) y - y
  have hd : (M.frob^[n]) d = d := by
    simpa only [Nat.one_mul] using
      iter_mul_fixed (p := 1) (show (M.frob^[1]) d = d from hf) n
  have hy : (M.frob^[n]) y = y + d :=
    (sub_add_cancel _ _).symm.trans (add_comm d y)
  have h (k : ℕ) : ((M.frob^[n])^[k]) y = y + k • d := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, ← iterMap_apply, map_add, map_nsmul,
        iterMap_apply, iterMap_apply, hy, hd, succ_nsmul, add_assoc, add_comm d]
  rw [iterate_mul, h, show E • d = 0 from he, add_zero]

private theorem restricted_bijective {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (hLang : ∀ v, HasLangSurj (U v))
    (E : ℕ) (hE : 0 < E)
    (hkill : ∀ v w, (U v).mem w → (M v).frob w = w → E • w = 0) :
    Bijective (restrictedCoinvarProj M U hLang) := by
  classical
  let R := RestrictedProd M U
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y he
    change q R x = q R y
    let w : R.carrier := x - y
    obtain ⟨S, hS⟩ := w.2.1
    obtain ⟨n, hn, hw⟩ := w.2.2
    have hl (v : I) : ∃ t, step (M v) t = w.1 v ∧ (v ∉ S → (U v).mem t) := by
      by_cases hv : v ∈ S
      · have hvq : q (M v) (x.1 v) = q (M v) (y.1 v) :=
          congrFun (congrArg Subtype.val he) v
        obtain ⟨t, ht⟩ := q_eq.mp hvq
        have hxy : w.1 v = x.1 v - y.1 v := by
          rw [show w = x - y from rfl, sub_eq_add_neg]
          exact (sub_eq_add_neg _ _).symm
        exact ⟨t, ht.symm.trans hxy.symm, fun h => (h hv).elim⟩
      · obtain ⟨t, ht, ht'⟩ := hLang v (w.1 v) (hS v hv)
        exact ⟨t, ht', fun _ => ht⟩
    choose t ht hti using hl
    have hp (v : I) (hv : v ∉ S) : ((M v).frob^[n * E]) (t v) = t v := by
      have hf : (M v).frob (((M v).frob^[n]) (t v) - t v) =
          ((M v).frob^[n]) (t v) - t v := by
        apply step_zero.mp
        rw [map_sub, step_iter, ht, hw, sub_self]
      have hi : (U v).mem (((M v).frob^[n]) (t v) - t v) := by
        rw [sub_eq_add_neg]
        exact (U v).add_mem (integral_iter (U v) (hti v hv) n) ((U v).neg_mem (hti v hv))
      exact period_of_diff (M v) (t v) n E hf (hkill v _ hi hf)
    obtain ⟨p, hp0, hpt⟩ := list_period M t S
    let z : R.carrier := ⟨t, ⟨S, hti⟩, ⟨n * E * p, Nat.mul_pos (Nat.mul_pos hn hE) hp0, by
      intro v
      by_cases hv : v ∈ S
      · rw [Nat.mul_comm]
        exact iter_mul_fixed (hpt v hv) (n * E)
      · exact iter_mul_fixed (hp v hv) p⟩⟩
    refine q_eq.mpr ⟨z, Subtype.ext (funext fun v => ?_)⟩
    change w.1 v = (step R z).1 v
    rw [← ht v]
    change step (M v) (t v) = (R.frob z - z).1 v
    rw [sub_eq_add_neg]
    exact sub_eq_add_neg _ _
  · intro a
    obtain ⟨S, hS⟩ := a.2
    have hr (v : I) : ∃ x : (M v).carrier, q (M v) x = a.1 v ∧ (v ∉ S → x = 0) := by
      by_cases hv : v ∈ S
      · obtain ⟨x, hx⟩ := Quotient.exists_rep (a.1 v)
        exact ⟨x, hx, fun h => (h hv).elim⟩
      · exact ⟨0, (hS v hv).symm, fun _ => rfl⟩
    choose x hx hx0 using hr
    obtain ⟨n, hn, hxn⟩ := list_period M x S
    let b : R.carrier := ⟨x, ⟨S, fun v hv => by rw [hx0 v hv]; exact (U v).zero_mem⟩,
      ⟨n, hn, by
        intro v
        by_cases hv : v ∈ S
        · exact hxn v hv
        · rw [hx0 v hv, ← iterMap_apply, map_zero]⟩⟩
    refine ⟨q R b, Subtype.ext (funext fun v => ?_)⟩
    exact hx v

private theorem restricted_vanish {I : Type*} (M : I → FrobMod)
    (U : ∀ v, IntegralSub (M v)) (hLang : ∀ v, HasLangSurj (U v))
    (hinj : Injective (restrictedCoinvarProj M U hLang))
    (hv : ∀ v c, c = contH1Zero (M v)) :
    ∀ c : ContH1 (RestrictedProd M U), c = contH1Zero (RestrictedProd M U) := by
  let R := RestrictedProd M U
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  have he : q R x.1 = q R 0 := by
    apply hinj
    apply Subtype.ext
    funext v
    let ev : FrobHom R (M v) :=
      { toAddHom :=
          { toFun := fun y => y.1 v
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        comm_frob := fun _ => rfl }
    obtain ⟨y, hy⟩ := cls_zero.mp (hv v (cls (M v) (mapCycle ev x)))
    change q (M v) (x.1.1 v) = q (M v) 0
    exact q_eq.mpr ⟨y, (sub_zero _).trans hy⟩
  exact cls_zero.mpr (by simpa only [sub_zero] using q_eq.mp he)

private theorem constant_example (m : ℕ) (hm : 2 ≤ m) :
    ShortExactFrob (diagZModHom m) (diffZModHom m) ∧
    ∃ c : ContH1 (constZModFrob m), c ≠ contH1Zero (constZModFrob m) := by
  constructor
  · constructor
    · intro a b h
      exact congrArg Prod.fst h
    · intro y
      change y.2 - y.1 = 0 ↔ ∃ x : ZMod m, (x, x) = y
      constructor
      · intro h
        exact ⟨y.1, Prod.ext rfl (sub_eq_zero.mp h).symm⟩
      · rintro ⟨x, rfl⟩
        exact sub_self x
    · intro x
      exact ⟨(0, x), sub_zero x⟩
  · let M := constZModFrob m
    let : Fact (1 < m) := ⟨by omega⟩
    let x : M.carrier := (1 : ZMod m)
    have hnorm : frobNorm M m x = 0 := by
      have h := norm_mul (p := 1) (show (M.frob^[1]) x = x from rfl) m
      have h1 : frobNorm M 1 x = x := zero_add x
      rw [Nat.one_mul, h1] at h
      change frobNorm M m x = _ at h ⊢
      rw [h]
      change m • (1 : ZMod m) = 0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    refine ⟨cls M ⟨x, cocycle_of_norm (by omega) hnorm⟩, ?_⟩
    intro h
    obtain ⟨z, hz⟩ := cls_zero.mp h
    change (1 : ZMod m) = z - z at hz
    exact (one_ne_zero : (1 : ZMod m) ≠ 0) (hz.trans (sub_self (z : ZMod m)))

end OMA.Mo120434Proof

open OMA.S_mo_120434 OMA.Mo120434Proof in
theorem OMA.solution : type_of% @OMA.S_mo_120434.main := by
  refine ⟨eval_bijective, ?_, ?_, constant_example⟩
  · intro A B C i p h
    exact exact_sequence i p h
  · intro I M U hLang hE
    obtain ⟨E, hE, hkill⟩ := hE
    have hb := restricted_bijective M U hLang E hE hkill
    refine ⟨hb, ?_⟩
    intro A C i p h ht hv c
    obtain ⟨δ, _, _, _, _, _, hs⟩ := exact_sequence i p h
    obtain ⟨x, rfl⟩ := hs ht c
    rw [restricted_vanish M U hLang hb.1 hv x, map_zero_class]
