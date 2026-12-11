import OMAStatements.S_mo_403355

namespace OMA.P_mo_403355

open OMA.S_mo_403355

/-! ### Section 1: Abelian group, degree transport, and `ZGradedRing` helpers -/

lemma ab_add_neg_cancel (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

lemma ab_add_left_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

lemma ab_neg_unique (A : AbGroup) {a b : A.Carrier} (h : A.add a b = A.zero) :
    b = A.neg a := by
  apply ab_add_left_cancel A (a := a)
  rw [h, ab_add_neg_cancel]

lemma ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  symm
  apply ab_neg_unique A
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc (A.neg a),
      ab_add_neg_cancel, A.add_zero, ab_add_neg_cancel]

lemma castPart_trans (R : ZGradedRing) {m n p : Int} (h1 : m = n) (h2 : n = p)
    (x : (R.part m).Carrier) :
    castPart R h2 (castPart R h1 x) = castPart R (h1.trans h2) x := by
  cases h1; cases h2; rfl

lemma castPart_add (R : ZGradedRing) {m n : Int} (h : m = n) (x y : (R.part m).Carrier) :
    castPart R h ((R.part m).add x y) = (R.part n).add (castPart R h x) (castPart R h y) := by
  cases h; rfl

lemma castPart_zero (R : ZGradedRing) {m n : Int} (h : m = n) :
    castPart R h (R.part m).zero = (R.part n).zero := by
  cases h; rfl

lemma castPart_neg (R : ZGradedRing) {m n : Int} (h : m = n) (x : (R.part m).Carrier) :
    castPart R h ((R.part m).neg x) = (R.part n).neg (castPart R h x) := by
  cases h; rfl

lemma castPart_mul_left (R : ZGradedRing) {m n l : Int} (h : m = n)
    (x : (R.part m).Carrier) (y : (R.part l).Carrier) :
    R.mul (castPart R h x) y = castPart R (congrArg (· + l) h) (R.mul x y) := by
  cases h; rfl

lemma castPart_mul_right (R : ZGradedRing) {k m n : Int} (h : m = n)
    (x : (R.part k).Carrier) (y : (R.part m).Carrier) :
    R.mul x (castPart R h y) = castPart R (congrArg (k + ·) h) (R.mul x y) := by
  cases h; rfl

lemma castPart_mul_assoc (R : ZGradedRing) {k l m : Int}
    (a : (R.part k).Carrier) (b : (R.part l).Carrier) (c : (R.part m).Carrier) :
    castPart R (Int.add_assoc k l m) (R.mul (R.mul a b) c) = R.mul a (R.mul b c) :=
  R.mul_assoc a b c

lemma castPart_sigma (R : Tau1SLaxSymMonFunctor) {m n : Int} (h : m = n)
    (x : (R.toRing.part m).Carrier) :
    (R.sigma n).toFun (castPart R.toRing h x) = castPart R.toRing h ((R.sigma m).toFun x) := by
  cases h; rfl

lemma ring_zero_mul (R : ZGradedRing) {k l : Int} (b : (R.part l).Carrier) :
    R.mul (R.part k).zero b = (R.part (k + l)).zero := by
  apply ab_add_left_cancel (R.part (k + l)) (a := R.mul (R.part k).zero b)
  rw [← R.add_mul, (R.part k).add_zero, (R.part (k + l)).add_zero]

lemma ring_mul_zero (R : ZGradedRing) {k l : Int} (a : (R.part k).Carrier) :
    R.mul a (R.part l).zero = (R.part (k + l)).zero := by
  apply ab_add_left_cancel (R.part (k + l)) (a := R.mul a (R.part l).zero)
  rw [← R.mul_add, (R.part l).add_zero, (R.part (k + l)).add_zero]

lemma ring_neg_mul (R : ZGradedRing) {k l : Int} (a : (R.part k).Carrier) (b : (R.part l).Carrier) :
    R.mul ((R.part k).neg a) b = (R.part (k + l)).neg (R.mul a b) := by
  apply ab_neg_unique (R.part (k + l))
  rw [← R.add_mul, ab_add_neg_cancel, ring_zero_mul]

lemma ring_mul_neg (R : ZGradedRing) {k l : Int} (a : (R.part k).Carrier) (b : (R.part l).Carrier) :
    R.mul a ((R.part l).neg b) = (R.part (k + l)).neg (R.mul a b) := by
  apply ab_neg_unique (R.part (k + l))
  rw [← R.mul_add, ab_add_neg_cancel, ring_mul_zero]

/-- Left action of degree-`0` elements on degree `k`. -/
def smul0 (R : ZGradedRing) (c : (R.part 0).Carrier) {k : Int} (a : (R.part k).Carrier) :
    (R.part k).Carrier :=
  castPart R (Int.zero_add k) (R.mul c a)

/-- Right action of degree-`0` elements on degree `k`. -/
def rsmul0 (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) (c : (R.part 0).Carrier) :
    (R.part k).Carrier :=
  castPart R (Int.add_zero k) (R.mul a c)

/-- Multiplication in degree `0`. -/
def mul0 (R : ZGradedRing) (c d : (R.part 0).Carrier) : (R.part 0).Carrier :=
  castPart R (Int.add_zero 0) (R.mul c d)

lemma smul0_one (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) :
    smul0 R R.one a = a := R.one_mul a

lemma rsmul0_one (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) :
    rsmul0 R a R.one = a := R.mul_one a

lemma smul0_zero_left (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) :
    smul0 R (R.part 0).zero a = (R.part k).zero := by
  unfold smul0; rw [ring_zero_mul, castPart_zero]

lemma smul0_zero_right (R : ZGradedRing) (c : (R.part 0).Carrier) (k : Int) :
    smul0 R c (R.part k).zero = (R.part k).zero := by
  unfold smul0; rw [ring_mul_zero, castPart_zero]

lemma smul0_add (R : ZGradedRing) (c : (R.part 0).Carrier) {k : Int} (a b : (R.part k).Carrier) :
    smul0 R c ((R.part k).add a b) = (R.part k).add (smul0 R c a) (smul0 R c b) := by
  unfold smul0; rw [R.mul_add, castPart_add]

lemma add_smul0 (R : ZGradedRing) (c d : (R.part 0).Carrier) {k : Int} (a : (R.part k).Carrier) :
    smul0 R ((R.part 0).add c d) a = (R.part k).add (smul0 R c a) (smul0 R d a) := by
  unfold smul0; rw [R.add_mul, castPart_add]

lemma rsmul0_add (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) (c d : (R.part 0).Carrier) :
    rsmul0 R a ((R.part 0).add c d) = (R.part k).add (rsmul0 R a c) (rsmul0 R a d) := by
  unfold rsmul0; rw [R.mul_add, castPart_add]

lemma add_rsmul0 (R : ZGradedRing) {k : Int} (a b : (R.part k).Carrier) (c : (R.part 0).Carrier) :
    rsmul0 R ((R.part k).add a b) c = (R.part k).add (rsmul0 R a c) (rsmul0 R b c) := by
  unfold rsmul0; rw [R.add_mul, castPart_add]

lemma neg_smul0 (R : ZGradedRing) (c : (R.part 0).Carrier) {k : Int} (a : (R.part k).Carrier) :
    smul0 R ((R.part 0).neg c) a = (R.part k).neg (smul0 R c a) := by
  unfold smul0; rw [ring_neg_mul, castPart_neg]

lemma smul0_neg (R : ZGradedRing) (c : (R.part 0).Carrier) {k : Int} (a : (R.part k).Carrier) :
    smul0 R c ((R.part k).neg a) = (R.part k).neg (smul0 R c a) := by
  unfold smul0; rw [ring_mul_neg, castPart_neg]

lemma smul0_assoc (R : ZGradedRing) (c d : (R.part 0).Carrier) {k : Int} (a : (R.part k).Carrier) :
    smul0 R (mul0 R c d) a = smul0 R c (smul0 R d a) := by
  unfold smul0 mul0
  rw [castPart_mul_left, castPart_mul_right, castPart_trans, castPart_trans,
      ← castPart_mul_assoc R c d a, castPart_trans]

lemma rsmul0_assoc (R : ZGradedRing) {k : Int} (a : (R.part k).Carrier) (c d : (R.part 0).Carrier) :
    rsmul0 R (rsmul0 R a c) d = rsmul0 R a (mul0 R c d) := by
  unfold rsmul0 mul0
  rw [castPart_mul_left, castPart_mul_right, castPart_trans, castPart_trans,
      ← castPart_mul_assoc R a c d, castPart_trans]

lemma smul0_mul_left (R : ZGradedRing) (c : (R.part 0).Carrier) {k l : Int}
    (a : (R.part k).Carrier) (b : (R.part l).Carrier) :
    R.mul (smul0 R c a) b = smul0 R c (R.mul a b) := by
  unfold smul0
  rw [castPart_mul_left, ← castPart_mul_assoc R c a b, castPart_trans]

lemma rsmul0_mul_right (R : ZGradedRing) (c : (R.part 0).Carrier) {k l : Int}
    (a : (R.part k).Carrier) (b : (R.part l).Carrier) :
    R.mul a (rsmul0 R b c) = rsmul0 R (R.mul a b) c := by
  unfold rsmul0
  rw [castPart_mul_right, ← castPart_mul_assoc R a b c, castPart_trans]

lemma smul0_mul0_eq (R : ZGradedRing) (c d : (R.part 0).Carrier) :
    smul0 R c d = mul0 R c d := rfl

/-! ### Section 2: Part 1 — Central Involution Characterization -/

lemma tau1S_sigma_eq_left (R : Tau1SLaxSymMonFunctor) (k : Int) (a : (R.toRing.part k).Carrier) :
    (R.sigma k).toFun a = smul0 R.toRing ((R.sigma 0).toFun R.toRing.one) a := by
  unfold smul0
  rw [← R.sigma_mul_left, ← castPart_sigma]
  exact congrArg (R.sigma k).toFun (smul0_one R.toRing a).symm

lemma tau1S_sigma_eq_right (R : Tau1SLaxSymMonFunctor) (k : Int) (a : (R.toRing.part k).Carrier) :
    (R.sigma k).toFun a = rsmul0 R.toRing a ((R.sigma 0).toFun R.toRing.one) := by
  unfold rsmul0
  rw [← R.sigma_mul_right, ← castPart_sigma]
  exact congrArg (R.sigma k).toFun (rsmul0_one R.toRing a).symm

lemma part1_characterization (R : Tau1SLaxSymMonFunctor) :
    let ε := (R.sigma 0).toFun R.toRing.one
    castPart R.toRing (Int.add_zero 0) (R.toRing.mul ε ε) = R.toRing.one ∧
    (∀ (k : Int) (a : (R.toRing.part k).Carrier),
      (R.sigma k).toFun a = castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) ∧
      castPart R.toRing (Int.zero_add k) (R.toRing.mul ε a) =
        castPart R.toRing (Int.add_zero k) (R.toRing.mul a ε)) ∧
    (∀ {k l : Int} (a : (R.toRing.part k).Carrier) (b : (R.toRing.part l).Carrier),
      castPart R.toRing (Int.add_comm l k) (R.toRing.mul b a) =
        if oddProd k l then
          castPart R.toRing (Int.zero_add (k + l)) (R.toRing.mul ε (R.toRing.mul a b))
        else R.toRing.mul a b) := by
  intro ε
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (R.sigma 0).toFun ε = castPart R.toRing (Int.zero_add 0) (R.toRing.mul ε ε) :=
      tau1S_sigma_eq_left R 0 ε
    rw [R.sigma_invol 0 R.toRing.one] at h1
    exact h1.symm
  · intro k a
    have hL := tau1S_sigma_eq_left R k a
    have hR := tau1S_sigma_eq_right R k a
    exact ⟨hL, hL.symm.trans hR⟩
  · intro k l a b
    rw [R.symm_comm a b]
    cases oddProd k l
    · rfl
    · exact tau1S_sigma_eq_left R (k + l) (R.toRing.mul a b)

/-! ### Section 3: Part 2 — Canonical Splitting when `2` is Invertible -/

lemma half_central (R : ZGradedRing) (h : (R.part 0).Carrier)
    (hh : (R.part 0).add h h = R.one) (k : Int) (a : (R.part k).Carrier) :
    smul0 R h a = rsmul0 R a h := by
  have h2R : (R.part k).add (rsmul0 R a h) (rsmul0 R a h) = a := by
    rw [← rsmul0_add, hh, rsmul0_one]
  have h2 : smul0 R h ((R.part k).add (rsmul0 R a h) (rsmul0 R a h)) = smul0 R h a := by
    rw [h2R]
  have hr : smul0 R h ((R.part k).add (rsmul0 R a h) (rsmul0 R a h)) = rsmul0 R a h := by
    rw [smul0_add, ← add_smul0, hh, smul0_one]
  exact h2.symm.trans hr

/-- Direct summand `e · R` of a `ℤ`-graded ring for a central idempotent `e ∈ R_0`. -/
def idemSubRing (R : ZGradedRing) (e : (R.part 0).Carrier)
    (he_idem : mul0 R e e = e)
    (he_central : ∀ (k : Int) (a : (R.part k).Carrier), smul0 R e a = rsmul0 R a e) :
    ZGradedRing where
  part k :=
    { Carrier := { x : (R.part k).Carrier // smul0 R e x = x }
      zero := ⟨(R.part k).zero, smul0_zero_right R e k⟩
      add := fun x y => ⟨(R.part k).add x.1 y.1, by rw [smul0_add, x.2, y.2]⟩
      neg := fun x => ⟨(R.part k).neg x.1, by rw [smul0_neg, x.2]⟩
      add_assoc := fun x y z => Subtype.ext ((R.part k).add_assoc x.1 y.1 z.1)
      zero_add := fun x => Subtype.ext ((R.part k).zero_add x.1)
      add_zero := fun x => Subtype.ext ((R.part k).add_zero x.1)
      neg_add_cancel := fun x => Subtype.ext ((R.part k).neg_add_cancel x.1)
      add_comm := fun x y => Subtype.ext ((R.part k).add_comm x.1 y.1) }
  one := ⟨e, he_idem⟩
  mul := fun {k l} x y => ⟨R.mul x.1 y.1, by rw [← smul0_mul_left, x.2]⟩
  mul_add := fun x y z => Subtype.ext (R.mul_add x.1 y.1 z.1)
  add_mul := fun x y z => Subtype.ext (R.add_mul x.1 y.1 z.1)
  mul_assoc := fun {k l m} x y z => by
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂)
        (p : { v : (R.part n₁).Carrier // smul0 R e v = v }),
        (Eq.ndrec (motive := fun n => { v : (R.part n).Carrier // smul0 R e v = v }) p h).1 =
          castPart R h p.1 := by
      intro n₁ n₂ h p; cases h; rfl
    apply Subtype.ext
    rw [hcast]
    exact R.mul_assoc x.1 y.1 z.1
  one_mul := fun {k} x => by
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂)
        (p : { v : (R.part n₁).Carrier // smul0 R e v = v }),
        (Eq.ndrec (motive := fun n => { v : (R.part n).Carrier // smul0 R e v = v }) p h).1 =
          castPart R h p.1 := by
      intro n₁ n₂ h p; cases h; rfl
    apply Subtype.ext
    rw [hcast]
    exact x.2
  mul_one := fun {k} x => by
    have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂)
        (p : { v : (R.part n₁).Carrier // smul0 R e v = v }),
        (Eq.ndrec (motive := fun n => { v : (R.part n).Carrier // smul0 R e v = v }) p h).1 =
          castPart R h p.1 := by
      intro n₁ n₂ h p; cases h; rfl
    apply Subtype.ext
    rw [hcast]
    exact (he_central k x.1).symm.trans x.2

lemma idemSubRing_cast_val (R : ZGradedRing) (e : (R.part 0).Carrier)
    (he_idem : mul0 R e e = e)
    (he_central : ∀ (k : Int) (a : (R.part k).Carrier), smul0 R e a = rsmul0 R a e)
    {m n : Int} (h : m = n) (p : ((idemSubRing R e he_idem he_central).part m).Carrier) :
    (castPart (idemSubRing R e he_idem he_central) h p).1 = castPart R h p.1 := by
  cases h; rfl

lemma part2_splitting (R : Tau1SLaxSymMonFunctor) (hh : HasHalf R.toRing) :
    ∃ (Rplus Rminus : ZGradedRing),
      IsGradedComm Rplus ∧ IsSuperComm Rminus ∧
      Nonempty (GradedRingIso R.toRing (gradedRingProd Rplus Rminus)) := by
  rcases hh with ⟨h, h2⟩
  let R0 := R.toRing
  let ε : (R0.part 0).Carrier := (R.sigma 0).toFun R0.one
  have hchar := part1_characterization R
  have hε2 : mul0 R0 ε ε = R0.one := hchar.1
  have hε_central : ∀ (k : Int) (a : (R0.part k).Carrier), smul0 R0 ε a = rsmul0 R0 a ε :=
    fun k a => (hchar.2.1 k a).2
  have hh_central : ∀ (k : Int) (a : (R0.part k).Carrier), smul0 R0 h a = rsmul0 R0 a h :=
    half_central R0 h h2
  have hεh : mul0 R0 ε h = mul0 R0 h ε := hε_central 0 h
  let ePlus : (R0.part 0).Carrier := mul0 R0 h ((R0.part 0).add R0.one ε)
  let eMinus : (R0.part 0).Carrier := mul0 R0 h ((R0.part 0).add R0.one ((R0.part 0).neg ε))
  have hsum : (R0.part 0).add ePlus eMinus = R0.one := by
    change (R0.part 0).add (smul0 R0 h ((R0.part 0).add R0.one ε))
      (smul0 R0 h ((R0.part 0).add R0.one ((R0.part 0).neg ε))) = R0.one
    rw [← smul0_add, (R0.part 0).add_assoc, ← (R0.part 0).add_assoc ε,
        (R0.part 0).add_comm ε R0.one, (R0.part 0).add_assoc R0.one ε,
        ab_add_neg_cancel, (R0.part 0).add_zero, smul0_add]
    have hmul1 : smul0 R0 h R0.one = h := R0.mul_one h
    rw [hmul1, h2]
  have hε_ePlus : mul0 R0 ε ePlus = ePlus := by
    change smul0 R0 ε (smul0 R0 h ((R0.part 0).add R0.one ε)) =
      smul0 R0 h ((R0.part 0).add R0.one ε)
    rw [← smul0_assoc, hεh, smul0_assoc, smul0_add]
    have h1 : smul0 R0 ε R0.one = ε := R0.mul_one ε
    rw [h1, smul0_mul0_eq R0 ε ε, hε2, (R0.part 0).add_comm ε R0.one]
  have hε_eMinus : mul0 R0 ε eMinus = (R0.part 0).neg eMinus := by
    change smul0 R0 ε (smul0 R0 h ((R0.part 0).add R0.one ((R0.part 0).neg ε))) =
      (R0.part 0).neg (smul0 R0 h ((R0.part 0).add R0.one ((R0.part 0).neg ε)))
    rw [← smul0_assoc, hεh, smul0_assoc, smul0_add, smul0_neg]
    have h1 : smul0 R0 ε R0.one = ε := R0.mul_one ε
    rw [h1, smul0_mul0_eq R0 ε ε, hε2, ← smul0_neg, ab_neg_add,
        (R0.part 0).add_comm ((R0.part 0).neg R0.one)]
    have hnn : (R0.part 0).neg ((R0.part 0).neg ε) = ε :=
      (ab_neg_unique (R0.part 0) ((R0.part 0).neg_add_cancel ε)).symm
    rw [hnn]
  have horth : mul0 R0 ePlus eMinus = (R0.part 0).zero := by
    change smul0 R0 (mul0 R0 h ((R0.part 0).add R0.one ε)) eMinus = (R0.part 0).zero
    rw [smul0_assoc, add_smul0, smul0_one, smul0_mul0_eq R0 ε eMinus, hε_eMinus,
        ab_add_neg_cancel, smul0_zero_right]
  have horth' : mul0 R0 eMinus ePlus = (R0.part 0).zero := by
    change smul0 R0 (mul0 R0 h ((R0.part 0).add R0.one ((R0.part 0).neg ε))) ePlus = (R0.part 0).zero
    rw [smul0_assoc, add_smul0, smul0_one, neg_smul0, smul0_mul0_eq R0 ε ePlus, hε_ePlus,
        ab_add_neg_cancel, smul0_zero_right]
  have hePlus_idem : mul0 R0 ePlus ePlus = ePlus := by
    have h1 : (R0.part 0).add (mul0 R0 ePlus ePlus) (mul0 R0 ePlus eMinus) = ePlus := by
      rw [← smul0_mul0_eq, ← smul0_mul0_eq, ← smul0_add, hsum]
      exact R0.mul_one ePlus
    rw [horth, (R0.part 0).add_zero] at h1
    exact h1
  have heMinus_idem : mul0 R0 eMinus eMinus = eMinus := by
    have h1 : (R0.part 0).add (mul0 R0 eMinus ePlus) (mul0 R0 eMinus eMinus) = eMinus := by
      rw [← smul0_mul0_eq, ← smul0_mul0_eq, ← smul0_add, hsum]
      exact R0.mul_one eMinus
    rw [horth', (R0.part 0).zero_add] at h1
    exact h1
  have hePlus_central : ∀ (k : Int) (a : (R0.part k).Carrier), smul0 R0 ePlus a = rsmul0 R0 a ePlus := by
    intro k a
    change smul0 R0 (mul0 R0 h ((R0.part 0).add R0.one ε)) a =
      rsmul0 R0 a (mul0 R0 h ((R0.part 0).add R0.one ε))
    rw [smul0_assoc, add_smul0, smul0_one, hε_central k a, hh_central k, add_rsmul0,
        rsmul0_assoc, hεh]
    have hh1 : h = mul0 R0 h R0.one := (R0.mul_one h).symm
    have heq : mul0 R0 h ((R0.part 0).add R0.one ε) =
        (R0.part 0).add (mul0 R0 h R0.one) (mul0 R0 h ε) :=
      smul0_add R0 h R0.one ε
    rw [heq, rsmul0_add, ← hh1]
  have heMinus_central : ∀ (k : Int) (a : (R0.part k).Carrier), smul0 R0 eMinus a = rsmul0 R0 a eMinus := by
    intro k a
    apply ab_add_left_cancel (R0.part k) (a := smul0 R0 ePlus a)
    rw [← add_smul0, hsum, smul0_one, hePlus_central k a, ← rsmul0_add, hsum, rsmul0_one]
  let Rplus := idemSubRing R0 ePlus hePlus_idem hePlus_central
  let Rminus := idemSubRing R0 eMinus heMinus_idem heMinus_central
  refine ⟨Rplus, Rminus, ?_, ?_, ?_⟩
  · intro k l a b
    apply Subtype.ext
    rw [idemSubRing_cast_val]
    change castPart R0 (Int.add_comm l k) (R0.mul b.1 a.1) = R0.mul a.1 b.1
    rw [hchar.2.2 a.1 b.1]
    cases oddProd k l
    · rfl
    · change smul0 R0 ε (R0.mul a.1 b.1) = R0.mul a.1 b.1
      rw [← a.2, smul0_mul_left, ← smul0_assoc, hε_ePlus, ← smul0_mul_left, a.2]
  · intro k l a b
    apply Subtype.ext
    rw [idemSubRing_cast_val]
    have hcomm := hchar.2.2 a.1 b.1
    cases hodd : oddProd k l
    · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hcomm ⊢
      exact hcomm
    · simp only [hodd, ↓reduceIte] at hcomm ⊢
      change castPart R0 (Int.add_comm l k) (R0.mul b.1 a.1) = (R0.part (k + l)).neg (R0.mul a.1 b.1)
      rw [hcomm]
      change smul0 R0 ε (R0.mul a.1 b.1) = (R0.part (k + l)).neg (R0.mul a.1 b.1)
      rw [← a.2, smul0_mul_left, ← smul0_assoc, hε_eMinus, neg_smul0, ← smul0_mul_left, a.2]
  · refine ⟨{
      equiv := fun k =>
        { toFun := fun x =>
            (⟨smul0 R0 ePlus x, by rw [← smul0_assoc, hePlus_idem]⟩,
             ⟨smul0 R0 eMinus x, by rw [← smul0_assoc, heMinus_idem]⟩)
          invFun := fun p => (R0.part k).add p.1.1 p.2.1
          left_inv := fun x => by
            dsimp only
            rw [← add_smul0, hsum, smul0_one]
          right_inv := fun p => by
            rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
            apply Prod.ext <;> apply Subtype.ext <;> dsimp only
            · rw [smul0_add, hx, ← hy, ← smul0_assoc, horth, smul0_zero_left, (R0.part k).add_zero]
            · rw [smul0_add, ← hx, ← smul0_assoc, horth', smul0_zero_left, hy, (R0.part k).zero_add] }
      map_add := fun {k} x y => by
        apply Prod.ext <;> apply Subtype.ext <;> exact smul0_add R0 _ x y
      map_one := by
        apply Prod.ext <;> apply Subtype.ext
        · exact R0.mul_one ePlus
        · exact R0.mul_one eMinus
      map_mul := fun {k l} x y => by
        apply Prod.ext <;> apply Subtype.ext
        · change smul0 R0 ePlus (R0.mul x y) = R0.mul (smul0 R0 ePlus x) (smul0 R0 ePlus y)
          rw [smul0_mul_left, hePlus_central l y, rsmul0_mul_right, ← hePlus_central (k + l),
              ← smul0_assoc, hePlus_idem]
        · change smul0 R0 eMinus (R0.mul x y) = R0.mul (smul0 R0 eMinus x) (smul0 R0 eMinus y)
          rw [smul0_mul_left, heMinus_central l y, rsmul0_mul_right, ← heMinus_central (k + l),
              ← smul0_assoc, heMinus_idem] }⟩

/-! ### Section 4: Part 3 — Genuine Non-Splitting Example over `ℤ` -/

/-- The ring `ℤ[ε]/(ε² - 1)` represented as pairs `(a, b) : Int × Int` meaning `a + bε`. -/
def z2Add (x y : Int × Int) : Int × Int := (x.1 + y.1, x.2 + y.2)
def z2Neg (x : Int × Int) : Int × Int := (-x.1, -x.2)
def z2Mul (x y : Int × Int) : Int × Int := (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def z2One : Int × Int := (1, 0)
def z2Eps : Int × Int := (0, 1)

lemma z2Mul_comm (x y : Int × Int) : z2Mul x y = z2Mul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  apply Prod.ext <;> dsimp only [z2Mul]
  · rw [Int.mul_comm a c, Int.mul_comm b d]
  · rw [Int.mul_comm a d, Int.mul_comm b c, Int.add_comm]

lemma z2Mul_assoc (x y z : Int × Int) : z2Mul (z2Mul x y) z = z2Mul x (z2Mul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> dsimp only [z2Mul] <;>
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

lemma z2One_mul (x : Int × Int) : z2Mul z2One x = x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> dsimp only [z2Mul, z2One] <;>
    simp only [Int.one_mul, Int.zero_mul, Int.add_zero]

lemma z2Mul_one (x : Int × Int) : z2Mul x z2One = x := by
  rw [z2Mul_comm, z2One_mul]

lemma z2Mul_add (x y z : Int × Int) : z2Mul x (z2Add y z) = z2Add (z2Mul x y) (z2Mul x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  apply Prod.ext <;> dsimp only [z2Mul, z2Add] <;>
    simp only [Int.mul_add] <;> omega

lemma z2Add_mul (x y z : Int × Int) : z2Mul (z2Add x y) z = z2Add (z2Mul x z) (z2Mul y z) := by
  rw [z2Mul_comm, z2Mul_add, z2Mul_comm z x, z2Mul_comm z y]

lemma z2Eps_sq : z2Mul z2Eps z2Eps = z2One := rfl

/-- The only idempotents in `ℤ[ε]/(ε² - 1)` are `0` and `1`. -/
lemma z2_idempotent_trivial (e : Int × Int) (he : z2Mul e e = e) :
    e = (0, 0) ∨ e = z2One := by
  rcases e with ⟨a, b⟩
  have h1 : a * a + b * b = a := congrArg Prod.fst he
  have h2 : a * b + b * a = b := congrArg Prod.snd he
  have h2' : (2 * a - 1) * b = 0 := by
    have h2ab : 2 * a * b = a * b + b * a := by
      calc 2 * a * b = (a + a) * b := by rw [Int.two_mul]
        _ = a * b + a * b := Int.add_mul a a b
        _ = a * b + b * a := by rw [Int.mul_comm a b]
    rw [Int.sub_mul, Int.one_mul, h2ab, h2, Int.sub_self]
  cases Int.mul_eq_zero.mp h2' with
  | inl h2a => omega
  | inr hb =>
    subst hb
    have h1' : a * a = a := by
      have hb0 : (0 : Int) * 0 = 0 := rfl
      rw [hb0, Int.add_zero] at h1
      exact h1
    have ha : a * (a - 1) = 0 := by
      rw [Int.mul_sub, Int.mul_one, h1', Int.sub_self]
    cases Int.mul_eq_zero.mp ha with
    | inl ha0 => left; rw [ha0]
    | inr ha1 => exact Or.inr (Prod.ext (by dsimp only [z2One]; omega) rfl)

def z2AbGroup : AbGroup where
  Carrier := Int × Int
  zero := (0, 0)
  add := z2Add
  neg := z2Neg
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  neg_add_cancel := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)

def z2PairAbGroup : AbGroup where
  Carrier := (Int × Int) × (Int × Int)
  zero := ((0, 0), (0, 0))
  add := fun x y => (z2Add x.1 y.1, z2Add x.2 y.2)
  neg := fun x => (z2Neg x.1, z2Neg x.2)
  add_assoc := fun _ _ _ => Prod.ext (z2AbGroup.add_assoc _ _ _) (z2AbGroup.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (z2AbGroup.zero_add _) (z2AbGroup.zero_add _)
  add_zero := fun _ => Prod.ext (z2AbGroup.add_zero _) (z2AbGroup.add_zero _)
  neg_add_cancel := fun _ => Prod.ext (z2AbGroup.neg_add_cancel _) (z2AbGroup.neg_add_cancel _)
  add_comm := fun _ _ => Prod.ext (z2AbGroup.add_comm _ _) (z2AbGroup.add_comm _ _)

def unitAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  neg_add_cancel := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Degree-`k` component of the rank-8 non-splitting `τ_{≤1}𝕊`-graded commutative ring over `ℤ`:
    `R_0 = ℤ[ε]/(ε² - 1)`, `R_1 = R_0 x ⊕ R_0 y`, `R_2 = R_0 (xy)`, and `R_k = 0` otherwise. -/
def exPart : Int → AbGroup
  | 0 => z2AbGroup
  | 1 => z2PairAbGroup
  | 2 => z2AbGroup
  | _ => unitAbGroup

/-- Multiplication on `exPart`: `0`-degree acts by `ℤ[ε]/(ε²-1)`-scalar multiplication,
    and in degree `(1, 1)` we set `(u₁, v₁) · (u₂, v₂) = u₁ v₂ + ε v₁ u₂`. -/
def exMul : ∀ {k l : Int}, (exPart k).Carrier → (exPart l).Carrier → (exPart (k + l)).Carrier
  | 0, 0, a, b => z2Mul a b
  | 0, 1, a, b => (z2Mul a b.1, z2Mul a b.2)
  | 0, 2, a, b => z2Mul a b
  | 1, 0, a, b => (z2Mul a.1 b, z2Mul a.2 b)
  | 2, 0, a, b => z2Mul a b
  | 1, 1, a, b => z2Add (z2Mul a.1 b.2) (z2Mul z2Eps (z2Mul a.2 b.1))
  | k, l, _, _ => (exPart (k + l)).zero

lemma z2Mul_zero_left (y : Int × Int) : z2Mul (0, 0) y = (0, 0) := by
  rcases y with ⟨a, b⟩
  apply Prod.ext <;> dsimp only [z2Mul] <;> simp only [Int.zero_mul, Int.add_zero]

lemma z2Mul_zero_right (x : Int × Int) : z2Mul x (0, 0) = (0, 0) := by
  rw [z2Mul_comm, z2Mul_zero_left]

lemma exMul_zero_left {i j : Int} (y : (exPart j).Carrier) :
    exMul ((exPart i).zero) y = (exPart (i + j)).zero := by
  match i, j with
  | 0, 0 => exact z2Mul_zero_left y
  | 0, 1 => exact Prod.ext (z2Mul_zero_left y.1) (z2Mul_zero_left y.2)
  | 0, 2 => exact z2Mul_zero_left y
  | 1, 0 => exact Prod.ext (z2Mul_zero_left y) (z2Mul_zero_left y)
  | 2, 0 => exact z2Mul_zero_left y
  | 1, 1 =>
    change z2Add (z2Mul (0, 0) y.2) (z2Mul z2Eps (z2Mul (0, 0) y.1)) = (0, 0)
    rw [z2Mul_zero_left, z2Mul_zero_left, z2Mul_zero_right]; rfl
  | 0, Int.ofNat (_ + 3) => rfl
  | 0, Int.negSucc _ => rfl
  | 1, 2 => rfl
  | 1, Int.ofNat (_ + 3) => rfl
  | 1, Int.negSucc _ => rfl
  | 2, 1 => rfl
  | 2, 2 => rfl
  | 2, Int.ofNat (_ + 3) => rfl
  | 2, Int.negSucc _ => rfl
  | Int.ofNat (_ + 3), _ => rfl
  | Int.negSucc _, _ => rfl

lemma exMul_zero_right {i j : Int} (x : (exPart i).Carrier) :
    exMul x ((exPart j).zero) = (exPart (i + j)).zero := by
  match i, j with
  | 0, 0 => exact z2Mul_zero_right x
  | 0, 1 => exact Prod.ext (z2Mul_zero_right x) (z2Mul_zero_right x)
  | 0, 2 => exact z2Mul_zero_right x
  | 1, 0 => exact Prod.ext (z2Mul_zero_right x.1) (z2Mul_zero_right x.2)
  | 2, 0 => exact z2Mul_zero_right x
  | 1, 1 =>
    change z2Add (z2Mul x.1 (0, 0)) (z2Mul z2Eps (z2Mul x.2 (0, 0))) = (0, 0)
    rw [z2Mul_zero_right, z2Mul_zero_right, z2Mul_zero_right]; rfl
  | 0, Int.ofNat (_ + 3) => rfl
  | 0, Int.negSucc _ => rfl
  | 1, 2 => rfl
  | 1, Int.ofNat (_ + 3) => rfl
  | 1, Int.negSucc _ => rfl
  | 2, 1 => rfl
  | 2, 2 => rfl
  | 2, Int.ofNat (_ + 3) => rfl
  | 2, Int.negSucc _ => rfl
  | Int.ofNat (_ + 3), _ => rfl
  | Int.negSucc _, _ => rfl

def counterExRing : ZGradedRing where
  part := exPart
  one := z2One
  mul := exMul
  mul_add := fun {k l} a b c => by
    match k, l with
    | 0, 0 => exact z2Mul_add a b c
    | 0, 1 => exact Prod.ext (z2Mul_add a b.1 c.1) (z2Mul_add a b.2 c.2)
    | 0, 2 => exact z2Mul_add a b c
    | 1, 0 => exact Prod.ext (z2Mul_add a.1 b c) (z2Mul_add a.2 b c)
    | 2, 0 => exact z2Mul_add a b c
    | 1, 1 =>
      change z2Add (z2Mul a.1 (z2Add b.2 c.2)) (z2Mul z2Eps (z2Mul a.2 (z2Add b.1 c.1))) =
        z2Add (z2Add (z2Mul a.1 b.2) (z2Mul z2Eps (z2Mul a.2 b.1)))
              (z2Add (z2Mul a.1 c.2) (z2Mul z2Eps (z2Mul a.2 c.1)))
      rw [z2Mul_add, z2Mul_add, z2Mul_add]
      rcases z2Mul a.1 b.2 with ⟨p1, p2⟩
      rcases z2Mul a.1 c.2 with ⟨q1, q2⟩
      rcases z2Mul z2Eps (z2Mul a.2 b.1) with ⟨r1, r2⟩
      rcases z2Mul z2Eps (z2Mul a.2 c.1) with ⟨s1, s2⟩
      apply Prod.ext <;> dsimp only [z2Add] <;> omega
    | 0, Int.ofNat (_ + 3) => rfl
    | 0, Int.negSucc _ => rfl
    | 1, 2 => rfl
    | 1, Int.ofNat (_ + 3) => rfl
    | 1, Int.negSucc n =>
      match n with
      | 0 => exact (z2AbGroup.add_zero _).symm
      | _ + 1 => rfl
    | 2, 1 => rfl
    | 2, 2 => rfl
    | 2, Int.ofNat (_ + 3) => rfl
    | 2, Int.negSucc n =>
      match n with
      | 0 => exact (z2PairAbGroup.add_zero _).symm
      | 1 => exact (z2AbGroup.add_zero _).symm
      | _ + 2 => rfl
    | Int.ofNat (m + 3), l =>
      exact ((exPart (Int.ofNat (m + 3) + l)).add_zero _).symm
    | Int.negSucc m, l =>
      exact ((exPart (Int.negSucc m + l)).add_zero _).symm
  add_mul := fun {k l} a b c => by
    match k, l with
    | 0, 0 => exact z2Add_mul a b c
    | 0, 1 => exact Prod.ext (z2Add_mul a b c.1) (z2Add_mul a b c.2)
    | 0, 2 => exact z2Add_mul a b c
    | 1, 0 => exact Prod.ext (z2Add_mul a.1 b.1 c) (z2Add_mul a.2 b.2 c)
    | 2, 0 => exact z2Add_mul a b c
    | 1, 1 =>
      change z2Add (z2Mul (z2Add a.1 b.1) c.2) (z2Mul z2Eps (z2Mul (z2Add a.2 b.2) c.1)) =
        z2Add (z2Add (z2Mul a.1 c.2) (z2Mul z2Eps (z2Mul a.2 c.1)))
              (z2Add (z2Mul b.1 c.2) (z2Mul z2Eps (z2Mul b.2 c.1)))
      rw [z2Add_mul, z2Add_mul, z2Mul_add]
      rcases z2Mul a.1 c.2 with ⟨p1, p2⟩
      rcases z2Mul b.1 c.2 with ⟨q1, q2⟩
      rcases z2Mul z2Eps (z2Mul a.2 c.1) with ⟨r1, r2⟩
      rcases z2Mul z2Eps (z2Mul b.2 c.1) with ⟨s1, s2⟩
      apply Prod.ext <;> dsimp only [z2Add] <;> omega
    | 0, Int.ofNat (_ + 3) => rfl
    | 0, Int.negSucc _ => rfl
    | 1, 2 => rfl
    | 1, Int.ofNat (_ + 3) => rfl
    | 1, Int.negSucc n =>
      match n with
      | 0 => exact (z2AbGroup.add_zero _).symm
      | _ + 1 => rfl
    | 2, 1 => rfl
    | 2, 2 => rfl
    | 2, Int.ofNat (_ + 3) => rfl
    | 2, Int.negSucc n =>
      match n with
      | 0 => exact (z2PairAbGroup.add_zero _).symm
      | 1 => exact (z2AbGroup.add_zero _).symm
      | _ + 2 => rfl
    | Int.ofNat (m + 3), l =>
      exact ((exPart (Int.ofNat (m + 3) + l)).add_zero _).symm
    | Int.negSucc m, l =>
      exact ((exPart (Int.negSucc m + l)).add_zero _).symm
  mul_assoc := fun {k l m} a b c => by
    have hcast_zero : ∀ {n₁ n₂ : Int} (h : n₁ = n₂),
        Eq.ndrec (motive := fun n => (exPart n).Carrier) (exPart n₁).zero h = (exPart n₂).zero := by
      intro n₁ n₂ h; cases h; rfl
    match k, l, m with
    | 0, 0, 0 => exact z2Mul_assoc a b c
    | 0, 0, 1 => exact Prod.ext (z2Mul_assoc a b c.1) (z2Mul_assoc a b c.2)
    | 0, 0, 2 => exact z2Mul_assoc a b c
    | 0, 1, 0 => exact Prod.ext (z2Mul_assoc a b.1 c) (z2Mul_assoc a b.2 c)
    | 0, 2, 0 => exact z2Mul_assoc a b c
    | 1, 0, 0 => exact Prod.ext (z2Mul_assoc a.1 b c) (z2Mul_assoc a.2 b c)
    | 2, 0, 0 => exact z2Mul_assoc a b c
    | 0, 1, 1 =>
      let a' : Int × Int := a
      rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
      change z2Add (z2Mul (z2Mul a' b1) c2) (z2Mul z2Eps (z2Mul (z2Mul a' b2) c1)) =
        z2Mul a' (z2Add (z2Mul b1 c2) (z2Mul z2Eps (z2Mul b2 c1)))
      rw [z2Mul_add, z2Mul_assoc, z2Mul_assoc a' b2 c1, ← z2Mul_assoc z2Eps a',
          z2Mul_comm z2Eps a', z2Mul_assoc a' z2Eps]
    | 1, 0, 1 =>
      rcases a with ⟨a1, a2⟩; let b' : Int × Int := b; rcases c with ⟨c1, c2⟩
      change z2Add (z2Mul (z2Mul a1 b') c2) (z2Mul z2Eps (z2Mul (z2Mul a2 b') c1)) =
        z2Add (z2Mul a1 (z2Mul b' c2)) (z2Mul z2Eps (z2Mul a2 (z2Mul b' c1)))
      rw [z2Mul_assoc, z2Mul_assoc]
    | 1, 1, 0 =>
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; let c' : Int × Int := c
      change z2Mul (z2Add (z2Mul a1 b2) (z2Mul z2Eps (z2Mul a2 b1))) c' =
        z2Add (z2Mul a1 (z2Mul b2 c')) (z2Mul z2Eps (z2Mul a2 (z2Mul b1 c')))
      rw [z2Add_mul, z2Mul_assoc, z2Mul_assoc, z2Mul_assoc]
    | 0, 0, Int.ofNat (_ + 3) => rfl
    | 0, 0, Int.negSucc _ => rfl
    | 0, 1, 2 => rfl
    | 0, 1, Int.ofNat (_ + 3) => rfl
    | 0, 1, Int.negSucc n =>
      have h1 : exMul (exMul a b) c = (exPart ((0 + 1) + Int.negSucc n)).zero := rfl
      have h2 : exMul b c = (exPart (1 + Int.negSucc n)).zero := rfl
      rw [h1, h2, exMul_zero_right]; exact hcast_zero _
    | 0, 2, 1 => rfl
    | 0, 2, 2 => rfl
    | 0, 2, Int.ofNat (_ + 3) => rfl
    | 0, 2, Int.negSucc n =>
      have h1 : exMul (exMul a b) c = (exPart ((0 + 2) + Int.negSucc n)).zero := rfl
      have h2 : exMul b c = (exPart (2 + Int.negSucc n)).zero := rfl
      rw [h1, h2, exMul_zero_right]; exact hcast_zero _
    | 0, Int.ofNat (l + 3), m =>
      have h1 : exMul a b = (exPart (0 + Int.ofNat (l + 3))).zero := rfl
      have h2 : exMul b c = (exPart (Int.ofNat (l + 3) + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 0, Int.negSucc l, m =>
      have h1 : exMul a b = (exPart (0 + Int.negSucc l)).zero := rfl
      have h2 : exMul b c = (exPart (Int.negSucc l + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 1, 0, 2 => rfl
    | 1, 0, Int.ofNat (_ + 3) => rfl
    | 1, 0, Int.negSucc n =>
      have h1 : exMul (exMul a b) c = (exPart ((1 + 0) + Int.negSucc n)).zero := rfl
      have h2 : exMul b c = (exPart (0 + Int.negSucc n)).zero := rfl
      rw [h1, h2, exMul_zero_right]; exact hcast_zero (Int.add_assoc 1 0 (Int.negSucc n))
    | 1, 1, 1 => rfl
    | 1, 1, 2 => rfl
    | 1, 1, Int.ofNat (_ + 3) => rfl
    | 1, 1, Int.negSucc n =>
      have h1 : exMul (exMul a b) c = (exPart ((1 + 1) + Int.negSucc n)).zero := rfl
      have h2 : exMul b c = (exPart (1 + Int.negSucc n)).zero := rfl
      rw [h1, h2, exMul_zero_right]; exact hcast_zero _
    | 1, 2, 0 => rfl
    | 1, 2, 1 => rfl
    | 1, 2, 2 => rfl
    | 1, 2, Int.ofNat (_ + 3) => rfl
    | 1, 2, Int.negSucc n =>
      have h1 : exMul a b = (exPart (1 + 2)).zero := rfl
      have h2 : exMul b c = (exPart (2 + Int.negSucc n)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 1, Int.ofNat (l + 3), m =>
      have h1 : exMul a b = (exPart (1 + Int.ofNat (l + 3))).zero := rfl
      have h2 : exMul b c = (exPart (Int.ofNat (l + 3) + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 1, Int.negSucc l, m =>
      have h1 : exMul a b = (exPart (1 + Int.negSucc l)).zero := rfl
      have h2 : exMul b c = (exPart (Int.negSucc l + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 2, 0, 1 => rfl
    | 2, 0, 2 => rfl
    | 2, 0, Int.ofNat (_ + 3) => rfl
    | 2, 0, Int.negSucc n =>
      have h1 : exMul (exMul a b) c = (exPart ((2 + 0) + Int.negSucc n)).zero := rfl
      have h2 : exMul b c = (exPart (0 + Int.negSucc n)).zero := rfl
      rw [h1, h2, exMul_zero_right]; exact hcast_zero (Int.add_assoc 2 0 (Int.negSucc n))
    | 2, 1, 0 => rfl
    | 2, 1, 1 => rfl
    | 2, 1, 2 => rfl
    | 2, 1, Int.ofNat (_ + 3) => rfl
    | 2, 1, Int.negSucc n =>
      have h1 : exMul a b = (exPart (2 + 1)).zero := rfl
      have h2 : exMul b c = (exPart (1 + Int.negSucc n)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 2, 2, 0 => rfl
    | 2, 2, 1 => rfl
    | 2, 2, 2 => rfl
    | 2, 2, Int.ofNat (_ + 3) => rfl
    | 2, 2, Int.negSucc n =>
      have h1 : exMul a b = (exPart (2 + 2)).zero := rfl
      have h2 : exMul b c = (exPart (2 + Int.negSucc n)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 2, Int.ofNat (l + 3), m =>
      have h1 : exMul a b = (exPart (2 + Int.ofNat (l + 3))).zero := rfl
      have h2 : exMul b c = (exPart (Int.ofNat (l + 3) + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | 2, Int.negSucc l, m =>
      have h1 : exMul a b = (exPart (2 + Int.negSucc l)).zero := rfl
      have h2 : exMul b c = (exPart (Int.negSucc l + m)).zero := rfl
      rw [h1, exMul_zero_left, h2, exMul_zero_right]; exact hcast_zero _
    | Int.ofNat (k + 3), l, m =>
      have h1 : exMul a b = (exPart (Int.ofNat (k + 3) + l)).zero := rfl
      have h2 : exMul a (exMul b c) = (exPart (Int.ofNat (k + 3) + (l + m))).zero := rfl
      rw [h1, exMul_zero_left, h2]; exact hcast_zero _
    | Int.negSucc k, l, m =>
      have h1 : exMul a b = (exPart (Int.negSucc k + l)).zero := rfl
      have h2 : exMul a (exMul b c) = (exPart (Int.negSucc k + (l + m))).zero := rfl
      rw [h1, exMul_zero_left, h2]; exact hcast_zero _
  one_mul := fun {k} a => by
    match k with
    | 0 => exact z2One_mul a
    | 1 => exact Prod.ext (z2One_mul a.1) (z2One_mul a.2)
    | 2 => exact z2One_mul a
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl
  mul_one := fun {k} a => by
    match k with
    | 0 => exact z2Mul_one a
    | 1 => exact Prod.ext (z2Mul_one a.1) (z2Mul_one a.2)
    | 2 => exact z2Mul_one a
    | Int.ofNat (_ + 3) => rfl
    | Int.negSucc _ => rfl

def exEps : (counterExRing.part 0).Carrier := z2Eps

/-- The involution `σ_k` on `counterExRing` given by scalar multiplication by `ε = (0, 1)`. -/
def exSigma (k : Int) : AbHom (counterExRing.part k) (counterExRing.part k) where
  toFun := fun x => smul0 counterExRing exEps x
  map_add := fun x y => smul0_add counterExRing exEps x y

lemma exMul_zero_of_pos3_right {k : Int} {n : Nat}
    (a : (exPart k).Carrier) (b : (exPart (Int.ofNat (n + 3))).Carrier) :
    exMul a b = (exPart (k + Int.ofNat (n + 3))).zero := by
  match k with
  | 0 | 1 | 2 | Int.ofNat (_ + 3) | Int.negSucc _ => rfl

lemma exMul_zero_of_neg_right {k : Int} {n : Nat}
    (a : (exPart k).Carrier) (b : (exPart (Int.negSucc n)).Carrier) :
    exMul a b = (exPart (k + Int.negSucc n)).zero := by
  match k with
  | 0 | 1 | 2 | Int.ofNat (_ + 3) | Int.negSucc _ => rfl

def counterEx : Tau1SLaxSymMonFunctor where
  toRing := counterExRing
  sigma := exSigma
  sigma_invol := fun k a => by
    dsimp only [exSigma]
    rw [← smul0_assoc]
    have hsq : mul0 counterExRing exEps exEps = counterExRing.one := rfl
    rw [hsq, smul0_one]
  sigma_mul_left := fun {k l} a b => by
    dsimp only [exSigma]
    exact (smul0_mul_left counterExRing exEps a b).symm
  sigma_mul_right := fun {k l} a b => by
    dsimp only [exSigma]
    have hcomm : ∀ (n : Int) (x : (counterExRing.part n).Carrier),
        smul0 counterExRing exEps x = rsmul0 counterExRing x exEps := by
      intro n x
      match n with
      | 0 => exact z2Mul_comm z2Eps x
      | 1 => exact Prod.ext (z2Mul_comm z2Eps x.1) (z2Mul_comm z2Eps x.2)
      | 2 => exact z2Mul_comm z2Eps x
      | Int.ofNat (_ + 3) => rfl
      | Int.negSucc _ => rfl
    rw [hcomm (k + l), hcomm l, ← rsmul0_mul_right]
  symm_comm := fun {k l} a b => by
    have hzero_case : ∀ (hab : counterExRing.mul a b = (counterExRing.part (k + l)).zero)
        (hba : counterExRing.mul b a = (counterExRing.part (l + k)).zero),
        castPart counterExRing (Int.add_comm l k) (counterExRing.mul b a) =
          if oddProd k l then (exSigma (k + l)).toFun (counterExRing.mul a b)
          else counterExRing.mul a b := by
      intro hab hba
      rw [hba, hab, castPart_zero]
      cases oddProd k l
      · rfl
      · exact (smul0_zero_right counterExRing exEps (k + l)).symm
    match k, l with
    | 0, 0 => exact z2Mul_comm b a
    | 0, 1 => exact Prod.ext (z2Mul_comm b.1 a) (z2Mul_comm b.2 a)
    | 0, 2 => exact z2Mul_comm b a
    | 1, 0 => exact Prod.ext (z2Mul_comm b a.1) (z2Mul_comm b a.2)
    | 2, 0 => exact z2Mul_comm b a
    | 1, 1 =>
      rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
      change z2Add (z2Mul b1 a2) (z2Mul z2Eps (z2Mul b2 a1)) =
        z2Mul z2Eps (z2Add (z2Mul a1 b2) (z2Mul z2Eps (z2Mul a2 b1)))
      rw [z2Mul_add, ← z2Mul_assoc z2Eps z2Eps, z2Eps_sq, z2One_mul,
          z2Mul_comm b1 a2, z2Mul_comm b2 a1]
      exact z2AbGroup.add_comm _ _
    | 1, 2 => exact hzero_case rfl rfl
    | 2, 1 => exact hzero_case rfl rfl
    | 2, 2 => exact hzero_case rfl rfl
    | 0, Int.ofNat (_ + 3) => exact hzero_case rfl rfl
    | 0, Int.negSucc _ => exact hzero_case rfl rfl
    | 1, Int.ofNat (_ + 3) => exact hzero_case rfl rfl
    | 1, Int.negSucc _ => exact hzero_case rfl rfl
    | 2, Int.ofNat (_ + 3) => exact hzero_case rfl rfl
    | 2, Int.negSucc _ => exact hzero_case rfl rfl
    | Int.ofNat (_ + 3), _ => exact hzero_case rfl (exMul_zero_of_pos3_right b a)
    | Int.negSucc _, _ => exact hzero_case rfl (exMul_zero_of_neg_right b a)

lemma counterEx_not_gradedComm : ¬ IsGradedComm counterEx.toRing := by
  intro hcomm
  let x : (counterExRing.part 1).Carrier := (z2One, (0, 0))
  let y : (counterExRing.part 1).Carrier := ((0, 0), z2One)
  have h := hcomm x y
  have h2 : (0 : Int) = 1 := congrArg Prod.fst h
  omega

lemma counterEx_not_superComm : ¬ IsSuperComm counterEx.toRing := by
  intro hsuper
  let x : (counterExRing.part 1).Carrier := (z2One, (0, 0))
  let y : (counterExRing.part 1).Carrier := ((0, 0), z2One)
  have h := hsuper x y
  have h2 : (0 : Int) = -1 := congrArg Prod.fst h
  omega

lemma iso_map_zero {R S : ZGradedRing} (φ : GradedRingIso R S) (k : Int) :
    φ.equiv k (R.part k).zero = (S.part k).zero := by
  apply ab_add_left_cancel (S.part k) (a := φ.equiv k (R.part k).zero)
  rw [← φ.map_add, (R.part k).add_zero, (S.part k).add_zero]

lemma iso_map_neg {R S : ZGradedRing} (φ : GradedRingIso R S) {k : Int} (x : (R.part k).Carrier) :
    φ.equiv k ((R.part k).neg x) = (S.part k).neg (φ.equiv k x) := by
  apply ab_neg_unique (S.part k)
  rw [← φ.map_add, ab_add_neg_cancel, iso_map_zero]

lemma iso_castPart {R S : ZGradedRing} (φ : GradedRingIso R S) {m n : Int} (h : m = n)
    (x : (R.part m).Carrier) :
    φ.equiv n (castPart R h x) = castPart S h (φ.equiv m x) := by
  cases h; rfl

lemma trivial_ring_all_zero (R : ZGradedRing) (h10 : R.one = (R.part 0).zero)
    (k : Int) (x : (R.part k).Carrier) : x = (R.part k).zero := by
  rw [← smul0_one R x, h10, smul0_zero_left]

lemma gradedComm_of_iso {R S : ZGradedRing} (φ : GradedRingIso R S) (hS : IsGradedComm S) :
    IsGradedComm R := by
  intro k l a b
  apply (φ.equiv (k + l)).injective
  rw [iso_castPart, φ.map_mul, φ.map_mul]
  exact hS (φ.equiv k a) (φ.equiv l b)

lemma superComm_of_iso {R S : ZGradedRing} (φ : GradedRingIso R S) (hS : IsSuperComm S) :
    IsSuperComm R := by
  intro k l a b
  apply (φ.equiv (k + l)).injective
  rw [iso_castPart, φ.map_mul]
  have h := hS (φ.equiv k a) (φ.equiv l b)
  rw [h]
  cases oddProd k l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [φ.map_mul]
  · simp only [↓reduceIte]
    rw [iso_map_neg, φ.map_mul]

lemma part3_non_splitting :
    ∃ (R : Tau1SLaxSymMonFunctor),
      ¬ IsGradedComm R.toRing ∧
      ¬ IsSuperComm R.toRing ∧
      ∀ (A B : ZGradedRing), IsGradedComm A → IsSuperComm B →
        IsEmpty (GradedRingIso R.toRing (gradedRingProd A B)) := by
  refine ⟨counterEx, counterEx_not_gradedComm, counterEx_not_superComm, ?_⟩
  intro A B hA hB
  refine ⟨fun φ => ?_⟩
  let e : (counterEx.toRing.part 0).Carrier := (φ.equiv 0).symm (A.one, (B.part 0).zero)
  have hφe : φ.equiv 0 e = (A.one, (B.part 0).zero) :=
    (φ.equiv 0).apply_symm_apply (A.one, (B.part 0).zero)
  have he_idem : z2Mul e e = e := by
    apply (φ.equiv 0).injective
    have hmul : φ.equiv (0 + 0) (counterEx.toRing.mul e e) =
        (gradedRingProd A B).mul (φ.equiv 0 e) (φ.equiv 0 e) := φ.map_mul e e
    rw [hφe] at hmul
    have hA1 : A.mul A.one A.one = A.one := A.one_mul A.one
    have hB0 : B.mul (B.part 0).zero (B.part 0).zero = (B.part (0 + 0)).zero :=
      ring_zero_mul B (B.part 0).zero
    rw [hφe]
    exact hmul.trans (Prod.ext hA1 hB0)
  cases z2_idempotent_trivial e he_idem with
  | inl he0 =>
    have h0 : (A.one, (B.part 0).zero) = ((A.part 0).zero, (B.part 0).zero) := by
      rw [← hφe, he0]
      exact iso_map_zero φ 0
    have hA0 : A.one = (A.part 0).zero := congrArg Prod.fst h0
    have hprodSuper : IsSuperComm (gradedRingProd A B) := by
      intro k l x y
      apply Prod.ext
      · have h1 := trivial_ring_all_zero A hA0 (k + l) (castPart (gradedRingProd A B) (Int.add_comm l k) ((gradedRingProd A B).mul y x)).1
        have h2 := trivial_ring_all_zero A hA0 (k + l) (if oddProd k l then ((gradedRingProd A B).part (k + l)).neg ((gradedRingProd A B).mul x y) else (gradedRingProd A B).mul x y).1
        exact h1.trans h2.symm
      · have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂) (p : ((gradedRingProd A B).part n₁).Carrier),
            (castPart (gradedRingProd A B) h p).2 = castPart B h p.2 := by
          intro n₁ n₂ h p; cases h; rfl
        rw [hcast]
        have h := hB x.2 y.2
        cases hodd : oddProd k l
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact h
        · simp only [hodd, ↓reduceIte] at h ⊢
          exact h
    exact counterEx_not_superComm (superComm_of_iso φ hprodSuper)
  | inr he1 =>
    have h1 : (A.one, (B.part 0).zero) = (A.one, B.one) := by
      rw [← hφe, he1]
      exact φ.map_one
    have hB0 : B.one = (B.part 0).zero := (congrArg Prod.snd h1).symm
    have hprodComm : IsGradedComm (gradedRingProd A B) := by
      intro k l x y
      apply Prod.ext
      · have hcast : ∀ {n₁ n₂ : Int} (h : n₁ = n₂) (p : ((gradedRingProd A B).part n₁).Carrier),
            (castPart (gradedRingProd A B) h p).1 = castPart A h p.1 := by
          intro n₁ n₂ h p; cases h; rfl
        rw [hcast]
        exact hA x.1 y.1
      · have h1 := trivial_ring_all_zero B hB0 (k + l) (castPart (gradedRingProd A B) (Int.add_comm l k) ((gradedRingProd A B).mul y x)).2
        have h2 := trivial_ring_all_zero B hB0 (k + l) ((gradedRingProd A B).mul x y).2
        exact h1.trans h2.symm
    exact counterEx_not_gradedComm (gradedComm_of_iso φ hprodComm)

end OMA.P_mo_403355

theorem OMA.solution : type_of% @OMA.S_mo_403355.main :=
  ⟨OMA.P_mo_403355.part1_characterization,
   OMA.P_mo_403355.part2_splitting,
   OMA.P_mo_403355.part3_non_splitting⟩
