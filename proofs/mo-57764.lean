import OMAStatements.S_mo_57764
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

open OMA.S_mo_57764

namespace OMA.P_mo_57764

abbrev asRing {A : Type} (R : RingData A) : Ring A :=
  letI : Add A := ⟨R.add⟩
  letI : Mul A := ⟨R.mul⟩
  letI : Neg A := ⟨R.neg⟩
  letI : Zero A := ⟨R.zero⟩
  letI : One A := ⟨R.one⟩
  Ring.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => (R.add_comm _ _).trans (R.add_neg a)) R.mul_assoc R.one_mul
    R.mul_one R.left_distrib R.right_distrib

abbrev asAddGroup {A T : Type} {R : RingData A} (S : TensorSqData R T) : AddCommGroup T :=
  letI : Add T := ⟨S.add⟩
  letI : Neg T := ⟨S.neg⟩
  letI : Zero T := ⟨S.zero⟩
  { AddGroup.ofLeftAxioms S.add_assoc S.zero_add
      (fun a => (S.add_comm _ _).trans (S.add_neg a)) with
    add_comm := S.add_comm }

variable {A G : Type} {R : RingData A} {I : A → Prop} {H : Grp G}

theorem powIdeal (hI : TwoSidedIdeal R I) (n : Nat) :
    TwoSidedIdeal R (IdealPow R I n) := by
  letI := asRing R
  cases n with
  | zero =>
    exact ⟨.zero_deg _, fun {_ _} _ _ => .zero_deg _, fun {_} _ => .zero_deg _,
      fun _ {_} _ => .zero_deg _, fun {_} _ _ => .zero_deg _⟩
  | succ n =>
    refine ⟨.zero_mem _, IdealPow.add, IdealPow.neg, ?_, ?_⟩
    · suffices ∀ {k x}, IdealPow R I k x → ∀ a, IdealPow R I k (a * x) from
        fun a {_} hx => this hx a
      intro k x hx a
      induction hx with
      | zero_deg => exact .zero_deg _
      | zero_mem k =>
        change IdealPow R I (k + 1) (a * 0)
        rw [mul_zero]
        exact .zero_mem k
      | prod hx hy _ => exact mul_assoc a _ _ ▸ IdealPow.prod (hI.mul_left a hx) hy
      | @add k u v _ _ hu hv =>
        change IdealPow R I (k + 1) (a * (u + v))
        rw [mul_add]
        exact .add hu hv
      | @neg k u _ hu =>
        change IdealPow R I (k + 1) (a * -u)
        rw [mul_neg]
        exact .neg hu
    · suffices ∀ {k x}, IdealPow R I k x → ∀ a, IdealPow R I k (x * a) from
        fun {_} a hx => this hx a
      intro k x hx a
      induction hx with
      | zero_deg => exact .zero_deg _
      | zero_mem k =>
        change IdealPow R I (k + 1) ((0 : A) * a)
        rw [zero_mul]
        exact .zero_mem k
      | prod hx _ hy => exact (mul_assoc _ _ a).symm ▸ IdealPow.prod hx hy
      | @add k u v _ _ hu hv =>
        change IdealPow R I (k + 1) ((u + v) * a)
        rw [add_mul]
        exact .add hu hv
      | @neg k u _ hu =>
        change IdealPow R I (k + 1) (-u * a)
        rw [neg_mul]
        exact .neg hu

theorem powDown (hI : TwoSidedIdeal R I) {n x} (hx : IdealPow R I n x) :
    IdealPow R I (n - 1) x := by
  induction hx with
  | zero_deg => exact .zero_deg _
  | zero_mem => exact (powIdeal hI _).zero_mem
  | @prod n x y hx _ hy =>
    cases n with
    | zero => exact .zero_deg _
    | succ n => exact .prod hx hy
  | add _ _ hu hv => exact (powIdeal hI _).add_mem hu hv
  | neg _ hu => exact (powIdeal hI _).neg_mem hu

theorem powMul (hI : TwoSidedIdeal R I) {m n x y}
    (hx : IdealPow R I m x) (hy : IdealPow R I n y) :
    IdealPow R I (m + n) (R.mul x y) := by
  letI := asRing R
  change IdealPow R I (m + n) (x * y)
  induction hx with
  | zero_deg =>
    rw [Nat.zero_add]
    exact (powIdeal hI n).mul_left _ hy
  | zero_mem k =>
    change IdealPow R I (k + 1 + n) ((0 : A) * y)
    rw [zero_mul]
    exact (powIdeal hI _).zero_mem
  | @prod k u v hu _ hp =>
    change IdealPow R I (k.succ + n) ((u * v) * y)
    rw [Nat.succ_add, mul_assoc]
    exact .prod hu hp
  | @add k u v _ _ hu hv =>
    change IdealPow R I (k + 1 + n) ((u + v) * y)
    rw [add_mul]
    exact (powIdeal hI _).add_mem hu hv
  | @neg k u _ hu =>
    change IdealPow R I (k + 1 + n) (-u * y)
    rw [neg_mul]
    exact (powIdeal hI _).neg_mem hu

theorem powSub (hI : TwoSidedIdeal R I) {n x y}
    (hx : IdealPow R I n x) (hy : IdealPow R I n y) : IdealPow R I n (rsub R x y) :=
  (powIdeal hI n).add_mem hx ((powIdeal hI n).neg_mem hy)

theorem tensorEq {T : Type} (S : TensorSqData R T) (g : A) :
    let b := rsub R g R.one
    S.add (S.tmul g g) (S.neg (S.tmul R.one R.one)) =
      S.add (S.add (S.tmul b R.one) (S.tmul R.one b)) (S.tmul b b) := by
  letI := asRing R
  letI := asAddGroup S
  let b : A := g - 1
  change S.tmul g g - S.tmul (1 : A) 1 =
    (S.tmul b 1 + S.tmul 1 b) + S.tmul b b
  have hg : b + 1 = g := sub_add_cancel g 1
  calc
    _ = S.tmul (b + 1) (b + 1) - S.tmul (1 : A) 1 := by rw [hg]
    _ = _ := by
      have left (x y z : A) : S.tmul (x + y) z = S.tmul x z + S.tmul y z :=
        S.tmul_add_left x y z
      have right (x y z : A) : S.tmul x (y + z) = S.tmul x y + S.tmul x z :=
        S.tmul_add_right x y z
      simp only [left, right]
      abel

theorem dimOne (f : AugGroupMap H R I) (g : G) : DimSubgroup f 1 g := by
  have hp := IdealPow.prod (f.aug_mem g) (IdealPow.zero_deg (R := R) (I := I) R.one)
  rwa [R.mul_one] at hp

theorem diffMul (f : AugGroupMap H R I) (g h : G) :
    rsub R (f.toFun (H.mul g h)) R.one =
      R.add (R.add (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one))
        (R.mul (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one)) := by
  letI := asRing R
  rw [f.map_mul]
  change f.toFun g * f.toFun h - 1 =
    (f.toFun g - 1) + (f.toFun h - 1) + (f.toFun g - 1) * (f.toFun h - 1)
  noncomm_ring

theorem dimMul (hI : TwoSidedIdeal R I) (f : AugGroupMap H R I) {n g h}
    (hg : DimSubgroup f n g) (hh : DimSubgroup f n h) : DimSubgroup f n (H.mul g h) := by
  unfold DimSubgroup at *
  rw [diffMul]
  exact (powIdeal hI n).add_mem ((powIdeal hI n).add_mem hg hh)
    ((powIdeal hI n).mul_right _ hg)

theorem dimUnit (hI : TwoSidedIdeal R I) (f : AugGroupMap H R I) (n : Nat) :
    DimSubgroup f n H.one := by
  letI := asRing R
  unfold DimSubgroup
  rw [f.map_one]
  change IdealPow R I n ((1 : A) - 1)
  rw [sub_self]
  exact (powIdeal hI n).zero_mem

theorem invLeft (f : AugGroupMap H R I) (g : G) :
    R.mul (f.toFun (H.inv g)) (f.toFun g) = R.one := by
  rw [← f.map_mul, H.inv_mul, f.map_one]

theorem dimInv (hI : TwoSidedIdeal R I) (f : AugGroupMap H R I) {n g}
    (hg : DimSubgroup f n g) : DimSubgroup f n (H.inv g) := by
  letI := asRing R
  have h : f.toFun (H.inv g) * f.toFun g = 1 := invLeft f g
  have eq : f.toFun (H.inv g) - 1 = -(f.toFun (H.inv g) * (f.toFun g - 1)) := by
    rw [mul_sub, h, mul_one, neg_sub]
  change IdealPow R I n (f.toFun (H.inv g) - 1)
  rw [eq]
  exact (powIdeal hI n).neg_mem ((powIdeal hI n).mul_left _ hg)

theorem commEq (f : AugGroupMap H R I) (g h : G) :
    rsub R (f.toFun (grpComm H g h)) R.one =
      R.mul (ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one))
        (f.toFun (H.mul (H.inv g) (H.inv h))) := by
  letI := asRing R
  have hg : f.toFun g * f.toFun (H.inv g) = (1 : A) := by
    change R.mul _ _ = R.one
    rw [← f.map_mul, H.mul_inv, f.map_one]
  have hh : f.toFun h * f.toFun (H.inv h) = (1 : A) := by
    change R.mul _ _ = R.one
    rw [← f.map_mul, H.mul_inv, f.map_one]
  unfold grpComm
  simp only [f.map_mul]
  unfold ringComm rsub
  change (_ * _ * _ * _ - (1 : A)) =
    ((f.toFun g - 1) * (f.toFun h - 1) - (f.toFun h - 1) * (f.toFun g - 1)) * (_ * _)
  have hc : (f.toFun g - 1) * (f.toFun h - 1) - (f.toFun h - 1) * (f.toFun g - 1) =
      f.toFun g * f.toFun h - f.toFun h * f.toFun g := by noncomm_ring
  rw [hc, sub_mul, ← mul_assoc (f.toFun h * f.toFun g), mul_assoc (f.toFun h), hg,
    mul_one, hh, mul_assoc (f.toFun g * f.toFun h)]

theorem commMem (hI : TwoSidedIdeal R I) (f : AugGroupMap H R I) {m n g h}
    (hg : DimSubgroup f m g) (hh : DimSubgroup f n h) :
    IdealPow R I (m + n) (ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one)) :=
  powSub hI (powMul hI hg hh) (Nat.add_comm n m ▸ powMul hI hh hg)

theorem lowerDim (hI : TwoSidedIdeal R I) (f : AugGroupMap H R I) {n g}
    (hg : LowerCentral H n g) : 1 ≤ n → DimSubgroup f n g := by
  induction hg with
  | deg_one g => exact fun _ => dimOne f g
  | one_mem n => exact fun _ => dimUnit hI f _
  | @comm n g h _ ih =>
    intro _
    cases n with
    | zero => exact dimOne f _
    | succ n =>
      unfold DimSubgroup
      rw [commEq]
      apply (powIdeal hI _).mul_right
      simpa only [Nat.one_add] using (commMem hI f (dimOne f g) (ih (by omega)))
  | mul _ _ ihg ihh => exact fun hn => dimMul hI f (ihg hn) (ihh hn)
  | inv _ ih => exact fun hn => dimInv hI f (ih hn)

theorem heisComm (g h : Heis) :
    grpComm heisGrp g h = ⟨0, 0, g.a * h.b - h.a * g.b⟩ := by
  cases g
  cases h
  dsimp [grpComm, heisGrp]
  congr 1 <;> ring

theorem heisLower {n g} (h : LowerCentral heisGrp n g) :
    (2 ≤ n → g.a = 0 ∧ g.b = 0) ∧ (3 ≤ n → g = heisGrp.one) := by
  induction h with
  | deg_one => exact ⟨fun h => by omega, fun h => by omega⟩
  | one_mem => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | comm _ ih =>
    rw [heisComm]
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hn => by
      obtain ⟨ha, hb⟩ := ih.1 (by omega)
      simp [ha, hb, heisGrp]⟩
  | mul _ _ ihg ihh =>
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨ha, hb⟩ := ihg.1 hn
      obtain ⟨hc, hd⟩ := ihh.1 hn
      simp [heisGrp, ha, hb, hc, hd]
    · rw [ihg.2 hn, ihh.2 hn, heisGrp.one_mul]
  | inv _ ih =>
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · obtain ⟨ha, hb⟩ := ih.1 hn
      simp [heisGrp, ha, hb]
    · rw [ih.2 hn]
      rfl

end OMA.P_mo_57764

open OMA.P_mo_57764

theorem OMA.solution : type_of% @OMA.S_mo_57764.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I hI
    letI := asRing R
    refine ⟨powIdeal hI, fun _ _ h => powDown hI h, fun _ _ _ _ => powMul hI,
      (fun _ => tensorEq), ?_⟩
    intro G H f g h
    rw [diffMul]
    change IdealPow R I 2
      (((f.toFun g - 1) + (f.toFun h - 1) + (f.toFun g - 1) * (f.toFun h - 1)) -
        ((f.toFun g - 1) + (f.toFun h - 1)))
    rw [add_comm (_ + _) (_ * _), add_sub_cancel_right]
    exact powMul hI (dimOne f g) (dimOne f h)
  · intro G A H R I hI f
    letI := asRing R
    refine ⟨commEq f, fun _ _ hn h => lowerDim hI f h hn, ?_⟩
    intro m n g h hg hh
    rw [commEq]
    let c := ringComm R (rsub R (f.toFun g) R.one) (rsub R (f.toFun h) R.one)
    change IdealPow R I (m + n + 1) (c * f.toFun (H.mul (H.inv g) (H.inv h)) - c)
    have eq (a : A) : c * a - c = c * (a - 1) := by rw [mul_sub, mul_one]
    rw [eq]
    exact powMul hI (commMem hI f hg hh) (dimOne f _)
  · intro G A H R I hI f half hhalf
    letI := asRing R
    have invol : ∀ x, H.mul x x = H.one → ∀ m, 1 ≤ m → DimSubgroup f m x := by
      intro x hx m hm
      clear hm
      let b : A := f.toFun x - 1
      have hs : f.toFun x * f.toFun x = (1 : A) := by
        change R.mul _ _ = R.one
        rw [← f.map_mul, hx, f.map_one]
      have hh : half * (1 + 1) = (1 : A) := hhalf
      have eq : b = -(half * (b * b)) := by
        have hbb : b * b = -((1 + 1) * b) := by
          dsimp [b]
          simp only [mul_sub, sub_mul, one_mul, mul_one, hs, add_mul]
          abel
        rw [hbb, mul_neg, neg_neg, ← mul_assoc, hh, one_mul]
      change IdealPow R I m b
      induction m with
      | zero => exact .zero_deg _
      | succ m ih =>
        rw [eq]
        exact (powIdeal hI _).neg_mem ((powIdeal hI _).mul_left _ (powMul hI ih (dimOne f x)))
    refine ⟨invol, ?_⟩
    intro g hg
    induction hg with
    | one => exact dimUnit hI f _
    | invol hx => exact invol _ hx 2 (by decide)
    | mul _ _ hu hv => exact dimMul hI f hu hv
  · have hxy : grpComm heisGrp heisX heisY = heisZ := by rfl
    refine ⟨hxy, ?_, hxy ▸ LowerCentral.comm (LowerCentral.deg_one heisY), ?_⟩
    · intro h
      have hc : (1 : Int) = 0 := congrArg Heis.c h
      omega
    · exact fun _ h => (heisLower h).2 (by decide)
