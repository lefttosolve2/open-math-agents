import OMAStatements.S_mo_57764
import Mathlib

namespace OMA.P_mo_57764

open OMA.S_mo_57764

section
variable {A : Type} (R : RingData A)

def nsmR : ℕ → A → A
  | 0, _ => R.zero
  | n + 1, x => R.add (nsmR n x) x

def zsmR : ℤ → A → A
  | Int.ofNat n, x => nsmR R n x
  | Int.negSucc n, x => R.neg (nsmR R (n + 1) x)

theorem add_zero' (a : A) : R.add a R.zero = a := by rw [R.add_comm]; exact R.zero_add a

theorem cancel' (x : A) (h : R.add x x = x) : x = R.zero :=
  calc x = R.add x R.zero := (add_zero' R x).symm
    _ = R.add x (R.add x (R.neg x)) := by rw [R.add_neg]
    _ = R.add (R.add x x) (R.neg x) := by rw [R.add_assoc]
    _ = R.add x (R.neg x) := by rw [h]
    _ = R.zero := R.add_neg x

def toRing : Ring A where
  add := R.add
  zero := R.zero
  neg := R.neg
  mul := R.mul
  one := R.one
  sub a b := R.add a (R.neg b)
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := add_zero' R
  add_comm := R.add_comm
  neg_add_cancel a := by
    show R.add (R.neg a) a = R.zero
    rw [R.add_comm]; exact R.add_neg a
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmR R
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmR R
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  mul_assoc := R.mul_assoc
  one_mul := R.one_mul
  mul_one := R.mul_one
  left_distrib := R.left_distrib
  right_distrib := R.right_distrib
  zero_mul a := by
    show R.mul R.zero a = R.zero
    exact cancel' R _ (by rw [← R.right_distrib, R.zero_add])
  mul_zero a := by
    show R.mul a R.zero = R.zero
    exact cancel' R _ (by rw [← R.left_distrib, R.zero_add])

variable (I : A → Prop)

theorem pz : ∀ n, IdealPow R I n R.zero
  | 0 => .zero_deg _
  | n + 1 => .zero_mem n

theorem padd : ∀ n (u v : A), IdealPow R I n u → IdealPow R I n v → IdealPow R I n (R.add u v)
  | 0, _, _, _, _ => .zero_deg _
  | _ + 1, _, _, hu, hv => .add hu hv

theorem pneg : ∀ n (u : A), IdealPow R I n u → IdealPow R I n (R.neg u)
  | 0, _, _ => .zero_deg _
  | _ + 1, _, hu => .neg hu

theorem pleft (hI : TwoSidedIdeal R I) (n : ℕ) (a x : A) (h : IdealPow R I n x) :
    IdealPow R I n (R.mul a x) := by
  let _ := toRing R
  induction h with
  | zero_deg b => exact .zero_deg _
  | zero_mem k =>
    rw [show R.mul a R.zero = R.zero from mul_zero a]; exact .zero_mem k
  | prod hx hy ih =>
    rw [← R.mul_assoc]; exact .prod (hI.mul_left a hx) hy
  | add hu hv ihu ihv => rw [R.left_distrib]; exact .add ihu ihv
  | neg hu ih =>
    rename_i u
    rw [show R.mul a (R.neg u) = R.neg (R.mul a u) from mul_neg a u]; exact .neg ih

theorem pright (n : ℕ) (b x : A) (h : IdealPow R I n x) :
    IdealPow R I n (R.mul x b) := by
  let _ := toRing R
  induction h with
  | zero_deg c => exact .zero_deg _
  | zero_mem k =>
    rw [show R.mul R.zero b = R.zero from zero_mul b]; exact .zero_mem k
  | prod hx hy ih => rw [R.mul_assoc]; exact .prod hx ih
  | add hu hv ihu ihv => rw [R.right_distrib]; exact .add ihu ihv
  | neg hu ih =>
    rename_i u
    rw [show R.mul (R.neg u) b = R.neg (R.mul u b) from neg_mul u b]; exact .neg ih

theorem pdesc (hI : TwoSidedIdeal R I) (k : ℕ) (x : A) (h : IdealPow R I k x) :
    ∀ n, k = n + 1 → IdealPow R I n x := by
  induction h with
  | zero_deg c => intro n hn; omega
  | zero_mem k => intro n _; exact pz R I n
  | prod hx hy ih =>
    rename_i k' x' y'
    intro n hn
    have : k' = n := by omega
    subst this
    exact pleft R I hI k' x' y' hy
  | add hu hv ihu ihv =>
    intro n hn
    exact padd R I n _ _ (ihu n hn) (ihv n hn)
  | neg hu ih =>
    intro n hn
    exact pneg R I n _ (ih n hn)

theorem pdescN (hI : TwoSidedIdeal R I) (n : ℕ) :
    ∀ k (x : A), IdealPow R I (n + k) x → IdealPow R I n x
  | 0, _, h => h
  | k + 1, x, h => pdescN hI n k x (pdesc R I hI _ x h (n + k) (by omega))

theorem pmul (hI : TwoSidedIdeal R I) (m n : ℕ) (x y : A) (hx : IdealPow R I m x)
    (hy : IdealPow R I n y) : IdealPow R I (m + n) (R.mul x y) := by
  let _ := toRing R
  induction hx with
  | zero_deg c => rw [Nat.zero_add]; exact pleft R I hI n c y hy
  | zero_mem k =>
    rw [show R.mul R.zero y = R.zero from zero_mul y]; exact pz R I _
  | prod hx1 hx2 ih =>
    rename_i k x1 x2
    rw [R.mul_assoc, show k + 1 + n = (k + n) + 1 by omega]
    exact .prod hx1 ih
  | add hu hv ihu ihv =>
    rw [R.right_distrib]; exact padd R I _ _ _ ihu ihv
  | neg hu ih =>
    rename_i k u
    rw [show R.mul (R.neg u) y = R.neg (R.mul u y) from neg_mul u y]
    exact pneg R I _ _ ih

theorem pI (x : A) (hx : I x) : IdealPow R I 1 x := by
  have := IdealPow.prod (R := R) (I := I) (n := 0) hx (.zero_deg R.one)
  rwa [R.mul_one] at this

end

section
variable {A T : Type} {R : RingData A} (TS : TensorSqData R T)

def nsmT : ℕ → T → T
  | 0, _ => TS.zero
  | n + 1, x => TS.add (nsmT n x) x

def zsmT : ℤ → T → T
  | Int.ofNat n, x => nsmT TS n x
  | Int.negSucc n, x => TS.neg (nsmT TS (n + 1) x)

def toACG : AddCommGroup T where
  add := TS.add
  zero := TS.zero
  neg := TS.neg
  sub a b := TS.add a (TS.neg b)
  add_assoc := TS.add_assoc
  zero_add := TS.zero_add
  add_zero a := by show TS.add a TS.zero = a; rw [TS.add_comm]; exact TS.zero_add a
  add_comm := TS.add_comm
  neg_add_cancel a := by
    show TS.add (TS.neg a) a = TS.zero
    rw [TS.add_comm]; exact TS.add_neg a
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmT TS
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmT TS
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem tens (g : A) :
    let gb := rsub R g R.one
    TS.add (TS.tmul g g) (TS.neg (TS.tmul R.one R.one)) =
      TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb) := by
  let _ := toRing R
  let _ := toACG TS
  intro gb
  have ea : ∀ x y : T, TS.add x y = x + y := fun _ _ => rfl
  have en : ∀ x : T, TS.neg x = -x := fun _ => rfl
  have tl : ∀ a b c : A, TS.tmul (a + b) c = TS.tmul a c + TS.tmul b c := TS.tmul_add_left
  have tr : ∀ a b c : A, TS.tmul a (b + c) = TS.tmul a b + TS.tmul a c := TS.tmul_add_right
  have nl : ∀ a b : A, TS.tmul (-a) b = -TS.tmul a b := by
    intro a b
    have h0 : TS.tmul 0 b = 0 := by
      have := tl 0 0 b
      rw [add_zero] at this
      exact (add_eq_left.mp this.symm)
    have := tl a (-a) b
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have nr : ∀ a b : A, TS.tmul a (-b) = -TS.tmul a b := by
    intro a b
    have h0 : TS.tmul a 0 = 0 := by
      have := tr a 0 0
      rw [add_zero] at this
      exact (add_eq_left.mp this.symm)
    have := tr a b (-b)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hgb : gb = g + -1 := rfl
  have eo : R.one = 1 := rfl
  simp only [ea, en, hgb, eo, tl, tr, nl, nr]
  abel

end

end OMA.P_mo_57764

open OMA.P_mo_57764 in
/-- After equipping `RingData` with a ring structure, `I^n` closure properties follow by
induction on `IdealPow`; group-ring identities are `noncomm_ring` computations; involutions
satisfy `x̄ = -½ x̄²`, and the Heisenberg facts are direct computations. -/
theorem OMA.solution : type_of% @OMA.S_mo_57764.main := by
  open OMA.S_mo_57764 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A R I hI
    let _ := toRing R
    refine ⟨fun n => ⟨pz R I n, fun {x y} hx hy => padd R I n x y hx hy,
      fun {x} hx => pneg R I n x hx, fun a {x} hx => pleft R I hI n a x hx,
      fun {x} b hx => pright R I n b x hx⟩,
      fun n x h => pdesc R I hI (n + 1) x h n rfl,
      fun m n x y hx hy => pmul R I hI m n x y hx hy,
      fun T TS g => tens TS g, ?_⟩
    intro G gG ι g h
    have e : rsub R (rsub R (ι.toFun (gG.mul g h)) R.one)
        (R.add (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) =
        R.mul (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one) := by
      unfold rsub
      rw [ι.map_mul]
      change ι.toFun g * ι.toFun h + -1 + -((ι.toFun g + -1) + (ι.toFun h + -1)) =
        (ι.toFun g + -1) * (ι.toFun h + -1)
      noncomm_ring
    rw [e]
    exact pmul R I hI 1 1 _ _ (pI R I _ (ι.aug_mem g)) (pI R I _ (ι.aug_mem h))
  · intro G A gG R I hI ι
    let _ := toRing R
    have hinv : ∀ g, R.mul (ι.toFun g) (ι.toFun (gG.inv g)) = R.one := fun g => by
      rw [← ι.map_mul, gG.mul_inv, ι.map_one]
    have h2a : ∀ g h : G, rsub R (ι.toFun (grpComm gG g h)) R.one =
        R.mul (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
          (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) := by
      intro g h
      unfold grpComm ringComm rsub
      simp only [ι.map_mul]
      have h1 : ι.toFun g * ι.toFun (gG.inv g) = 1 := hinv g
      have h2 : ι.toFun h * ι.toFun (gG.inv h) = 1 := hinv h
      change ι.toFun g * ι.toFun h * ι.toFun (gG.inv g) * ι.toFun (gG.inv h) + -1 =
        ((ι.toFun g + -1) * (ι.toFun h + -1) + -((ι.toFun h + -1) * (ι.toFun g + -1))) *
          (ι.toFun (gG.inv g) * ι.toFun (gG.inv h))
      have e : ((ι.toFun g + -1) * (ι.toFun h + -1) + -((ι.toFun h + -1) * (ι.toFun g + -1))) *
          (ι.toFun (gG.inv g) * ι.toFun (gG.inv h)) =
          ι.toFun g * ι.toFun h * ι.toFun (gG.inv g) * ι.toFun (gG.inv h) -
            ι.toFun h * (ι.toFun g * ι.toFun (gG.inv g)) * ι.toFun (gG.inv h) := by noncomm_ring
      rw [e, h1, mul_one, h2]
      noncomm_ring
    have hb : ∀ n g, LowerCentral gG n g → DimSubgroup ι n g := by
      intro n g h
      induction h with
      | deg_one g => exact pI R I _ (ι.aug_mem g)
      | one_mem n =>
        unfold DimSubgroup rsub; rw [ι.map_one, R.add_neg]; exact pz R I _
      | comm hh ih =>
        rename_i n g' h'
        unfold DimSubgroup at ih ⊢
        rw [h2a]
        apply pright
        unfold ringComm rsub
        apply padd
        · have := pmul R I hI 1 n _ _ (pI R I _ (ι.aug_mem g')) ih
          rwa [Nat.add_comm] at this
        · apply pneg; exact pmul R I hI n 1 _ _ ih (pI R I _ (ι.aug_mem g'))
      | mul hu hv ihu ihv =>
        rename_i n u v
        unfold DimSubgroup at ihu ihv ⊢
        have e : rsub R (ι.toFun (gG.mul u v)) R.one =
            R.add (R.add (R.mul (rsub R (ι.toFun u) R.one) (rsub R (ι.toFun v) R.one))
              (rsub R (ι.toFun u) R.one)) (rsub R (ι.toFun v) R.one) := by
          unfold rsub; rw [ι.map_mul]
          change ι.toFun u * ι.toFun v + -1 =
            ((ι.toFun u + -1) * (ι.toFun v + -1) + (ι.toFun u + -1)) + (ι.toFun v + -1)
          noncomm_ring
        rw [e]
        refine padd R I _ _ _ (padd R I _ _ _ ?_ ihu) ihv
        exact pdescN R I hI (n + 1) (n + 1) _ (pmul R I hI _ _ _ _ ihu ihv)
      | inv hu ihu =>
        rename_i n u
        unfold DimSubgroup at ihu ⊢
        have e : rsub R (ι.toFun (gG.inv u)) R.one =
            R.neg (R.mul (rsub R (ι.toFun u) R.one) (ι.toFun (gG.inv u))) := by
          unfold rsub
          have h1 : ι.toFun u * ι.toFun (gG.inv u) = 1 := hinv u
          change ι.toFun (gG.inv u) + -1 = -((ι.toFun u + -1) * ι.toFun (gG.inv u))
          rw [add_mul, h1]; noncomm_ring
        rw [e]; exact pneg R I _ _ (pright R I _ _ _ ihu)
    refine ⟨h2a, fun n g _ h => hb n g h, ?_⟩
    intro m n g h hg hh
    rw [h2a]
    have e : ∀ X W : A, rsub R (R.mul X W) X = R.mul X (rsub R W R.one) := by
      intro X W; unfold rsub; change X * W + -X = X * (W + -1); noncomm_ring
    rw [e]
    refine pmul R I hI (m + n) 1 _ _ ?_ (pI R I _ (ι.aug_mem _))
    unfold ringComm rsub
    apply padd
    · exact pmul R I hI m n _ _ hg hh
    · apply pneg
      have := pmul R I hI n m _ _ hh hg
      rwa [Nat.add_comm] at this
  · intro G A gG R I hI ι half hhalf
    let _ := toRing R
    have mulD : ∀ u v : G, rsub R (ι.toFun (gG.mul u v)) R.one =
        R.add (R.add (R.mul (rsub R (ι.toFun u) R.one) (rsub R (ι.toFun v) R.one))
          (rsub R (ι.toFun u) R.one)) (rsub R (ι.toFun v) R.one) := by
      intro u v
      unfold rsub; rw [ι.map_mul]
      change ι.toFun u * ι.toFun v + -1 =
        ((ι.toFun u + -1) * (ι.toFun v + -1) + (ι.toFun u + -1)) + (ι.toFun v + -1)
      noncomm_ring
    have invol : ∀ x : G, gG.mul x x = gG.one → ∀ m : ℕ, 1 ≤ m → DimSubgroup ι m x := by
      intro x hx m hm
      unfold DimSubgroup
      have haa : ι.toFun x * ι.toFun x = 1 := by
        show R.mul (ι.toFun x) (ι.toFun x) = R.one
        rw [← ι.map_mul, hx, ι.map_one]
      have key : rsub R (ι.toFun x) R.one = R.neg (R.mul half
          (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one))) := by
        unfold rsub
        change ι.toFun x + -1 = -(half * ((ι.toFun x + -1) * (ι.toFun x + -1)))
        have hx2 : (ι.toFun x + -1) * (ι.toFun x + -1) = -((1 + 1) * (ι.toFun x + -1)) := by
          have : (ι.toFun x + -1) * (ι.toFun x + -1) =
              ι.toFun x * ι.toFun x - (1 + 1) * ι.toFun x + 1 := by noncomm_ring
          rw [this, haa]; noncomm_ring
        have hh : half * (1 + 1) = 1 := hhalf
        rw [hx2, mul_neg, neg_neg, ← mul_assoc, hh, one_mul]
      induction m, hm using Nat.le_induction with
      | base => exact pI R I _ (ι.aug_mem x)
      | succ k hk ih =>
        rw [key]
        apply pneg; apply pleft R I hI
        have := pmul R I hI 1 k _ _ (pI R I _ (ι.aug_mem x)) ih
        rwa [Nat.add_comm] at this
    refine ⟨invol, ?_⟩
    intro g hg
    induction hg with
    | one => unfold DimSubgroup rsub; rw [ι.map_one, R.add_neg]; exact pz R I 2
    | invol hx => exact invol _ hx 2 (by norm_num)
    | mul hu hv ihu ihv =>
      unfold DimSubgroup at ihu ihv ⊢
      rw [mulD]
      refine padd R I _ _ _ (padd R I _ _ _ ?_ ihu) ihv
      exact pdescN R I hI 2 2 _ (pmul R I hI _ _ _ _ ihu ihv)
  · have ab0 : ∀ n g, LowerCentral heisGrp n g → 2 ≤ n → g.a = 0 ∧ g.b = 0 := by
      intro n g h
      induction h with
      | deg_one g => intro h; omega
      | one_mem n => intro _; simp [heisGrp]
      | comm hh ih =>
        rename_i n g' h'
        intro _
        cases g'; cases h'
        simp [grpComm, heisGrp]
      | mul hu hv ihu ihv =>
        intro hn
        obtain ⟨h1, h2⟩ := ihu hn
        obtain ⟨h3, h4⟩ := ihv hn
        simp [heisGrp, h1, h2, h3, h4]
      | inv hu ihu =>
        intro hn
        obtain ⟨h1, h2⟩ := ihu hn
        simp [heisGrp, h1, h2]
    have triv : ∀ n g, LowerCentral heisGrp n g → 3 ≤ n → g = heisGrp.one := by
      intro n g h
      induction h with
      | deg_one g => intro h; omega
      | one_mem n => intro _; rfl
      | comm hh ih =>
        rename_i n g' h'
        intro hn
        obtain ⟨h1, h2⟩ := ab0 n h' hh (by omega)
        cases g'; cases h'
        simp only at h1 h2
        subst h1 h2
        simp [grpComm, heisGrp]
        ring
      | mul hu hv ihu ihv =>
        intro hn
        rw [ihu hn, ihv hn]
        simp [heisGrp]
      | inv hu ihu =>
        intro hn
        rw [ihu hn]
        simp [heisGrp]
    refine ⟨rfl, ?_, ?_, fun g h => triv 3 g h le_rfl⟩
    · intro h
      have := congrArg Heis.c h
      simp [heisZ, heisGrp] at this
    · have : grpComm heisGrp heisX heisY = heisZ := rfl
      rw [← this]
      exact .comm (.deg_one _)
