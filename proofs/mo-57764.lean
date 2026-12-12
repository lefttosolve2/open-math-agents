import OMAStatements.S_mo_57764

namespace OMA.S_mo_57764

section RingLemmas

variable {A : Type} (R : RingData A)

private theorem ring_add_zero (a : A) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

private theorem ring_neg_add (a : A) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg]

private theorem ring_add_cancel_left {a b c : A} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, ring_neg_add, R.zero_add, R.zero_add] at h1
  exact h1

private theorem ring_add_cancel_right {a b c : A} (h : R.add a c = R.add b c) : a = b := by
  apply ring_add_cancel_left R (a := c)
  rw [R.add_comm c a, R.add_comm c b]
  exact h

private theorem ring_neg_zero : R.neg R.zero = R.zero := by
  have h : R.add R.zero (R.neg R.zero) = R.zero := R.add_neg R.zero
  rw [R.zero_add] at h
  exact h

private theorem ring_neg_neg (a : A) : R.neg (R.neg a) = a := by
  apply ring_add_cancel_left R (a := R.neg a)
  rw [R.add_neg, ring_neg_add]

private theorem ring_neg_add_distrib (a b : A) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply ring_add_cancel_left R (a := R.add a b)
  rw [R.add_neg, R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg, ring_add_zero, R.add_neg]

private theorem ring_mul_zero (a : A) : R.mul a R.zero = R.zero := by
  apply ring_add_cancel_left R (a := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, ring_add_zero]

private theorem ring_zero_mul (a : A) : R.mul R.zero a = R.zero := by
  apply ring_add_cancel_left R (a := R.mul R.zero a)
  rw [← R.right_distrib, R.zero_add, ring_add_zero]

private theorem ring_mul_neg (a b : A) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply ring_add_cancel_left R (a := R.mul a b)
  rw [← R.left_distrib, R.add_neg, ring_mul_zero, R.add_neg]

private theorem ring_neg_mul (a b : A) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  apply ring_add_cancel_left R (a := R.mul a b)
  rw [← R.right_distrib, R.add_neg, ring_zero_mul, R.add_neg]

private theorem rsub_self (a : A) : rsub R a a = R.zero :=
  R.add_neg a

private theorem rsub_add_cancel (a b : A) : R.add (rsub R a b) b = a := by
  unfold rsub
  rw [R.add_assoc, ring_neg_add, ring_add_zero]

private theorem rsub_mul_right (a b c : A) :
    R.mul (rsub R a b) c = rsub R (R.mul a c) (R.mul b c) := by
  unfold rsub
  rw [R.right_distrib, ring_neg_mul]

private theorem mul_rsub_left (a b c : A) :
    R.mul a (rsub R b c) = rsub R (R.mul a b) (R.mul a c) := by
  unfold rsub
  rw [R.left_distrib, ring_mul_neg]

private theorem ring_add_add_add_comm (a b c d : A) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc a b (R.add c d), ← R.add_assoc b c d, R.add_comm b c,
      R.add_assoc c b d, ← R.add_assoc a c (R.add b d)]

private theorem rsub_sub_cancel (x y s : A) :
    rsub R (rsub R x s) (rsub R y s) = rsub R x y := by
  unfold rsub
  rw [ring_neg_add_distrib, ring_neg_neg, ring_add_add_add_comm, ring_neg_add, ring_add_zero]

private theorem rsub_prod_id (g h : A) :
    rsub R (rsub R (R.mul g h) R.one)
      (R.add (rsub R g R.one) (rsub R h R.one)) =
    R.mul (rsub R g R.one) (rsub R h R.one) := by
  apply ring_add_cancel_right R (c := R.add (rsub R g R.one) (rsub R h R.one))
  rw [rsub_add_cancel]
  apply ring_add_cancel_right R (c := R.one)
  rw [rsub_add_cancel]
  rw [rsub_mul_right, mul_rsub_left, R.one_mul, R.mul_one]
  unfold rsub
  have h1 :
      R.add (R.add (R.add (R.add (R.mul g h) (R.neg g)) (R.neg (R.add h (R.neg R.one))))
        (R.add (R.add g (R.neg R.one)) (R.add h (R.neg R.one)))) R.one =
      R.mul g h := by
    rw [ring_neg_add_distrib, ring_neg_neg]
    rw [ring_add_add_add_comm R (R.add (R.mul g h) (R.neg g)) (R.add (R.neg h) R.one)
          (R.add g (R.neg R.one)) (R.add h (R.neg R.one))]
    rw [ring_add_add_add_comm R (R.neg h) R.one h (R.neg R.one),
        ring_neg_add, R.add_neg, ring_add_zero, ring_add_zero]
    rw [R.add_assoc (R.add (R.mul g h) (R.neg g)) (R.add g (R.neg R.one)) R.one,
        R.add_assoc g (R.neg R.one) R.one, ring_neg_add, ring_add_zero,
        R.add_assoc (R.mul g h) (R.neg g) g, ring_neg_add, ring_add_zero]
  exact h1.symm

private theorem ringComm_shift_one (g h : A) :
    ringComm R (rsub R g R.one) (rsub R h R.one) = rsub R (R.mul g h) (R.mul h g) := by
  unfold ringComm
  rw [← rsub_prod_id R g h, ← rsub_prod_id R h g]
  rw [R.add_comm (rsub R h R.one) (rsub R g R.one)]
  rw [rsub_sub_cancel, rsub_sub_cancel]

private theorem ring_mul_sub_one_decomp (u v : A) :
    rsub R (R.mul u v) R.one = R.add (R.mul (rsub R u R.one) v) (rsub R v R.one) := by
  rw [rsub_mul_right, R.one_mul]
  unfold rsub
  rw [R.add_assoc (R.mul u v) (R.neg v), ← R.add_assoc (R.neg v) v (R.neg R.one),
      ring_neg_add, R.zero_add]

private theorem ring_inv_sub_one_decomp (u ui : A) (h : R.mul u ui = R.one) :
    rsub R ui R.one = R.neg (R.mul (rsub R u R.one) ui) := by
  rw [rsub_mul_right, h, R.one_mul]
  unfold rsub
  rw [ring_neg_add_distrib, ring_neg_neg, R.add_comm]

private theorem ring_invol_id (x : A) (hx : R.mul x x = R.one) :
    R.mul (R.add R.one R.one) (rsub R x R.one) =
      R.neg (R.mul (rsub R x R.one) (rsub R x R.one)) := by
  have h0 : rsub R (R.mul x x) R.one = R.zero := by
    rw [hx, rsub_self]
  have h1 := rsub_prod_id R x x
  rw [h0] at h1
  have h2 : R.mul (R.add R.one R.one) (rsub R x R.one) =
      R.add (rsub R x R.one) (rsub R x R.one) := by
    rw [R.right_distrib, R.one_mul]
  rw [h2]
  unfold rsub at h1
  rw [R.zero_add] at h1
  have h3 := congrArg R.neg h1
  rw [ring_neg_neg] at h3
  exact h3

end RingLemmas

section Part1

private theorem idealPow_succ_ind {A : Type} {R : RingData A} {I : A → Prop} {k : Nat}
    {P : A → Prop}
    (hzero : P R.zero)
    (hprod : ∀ {a b : A}, I a → IdealPow R I k b → P (R.mul a b))
    (hadd : ∀ {x y : A}, P x → P y → P (R.add x y))
    (hneg : ∀ {x : A}, P x → P (R.neg x))
    {x : A} (hx : IdealPow R I (k + 1) x) : P x := by
  generalize hm : k + 1 = m at hx
  induction hx with
  | zero_deg _ => cases hm
  | zero_mem _ => exact hzero
  | @prod j a b hia hjb _ =>
    injection hm with hjk
    subst hjk
    exact hprod hia hjb
  | add _ _ ih1 ih2 => exact hadd (ih1 hm) (ih2 hm)
  | neg _ ih1 => exact hneg (ih1 hm)

private theorem idealPow_twoSided {A : Type} (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) : ∀ n, TwoSidedIdeal R (IdealPow R I n) := by
  intro n
  induction n with
  | zero =>
    exact ⟨IdealPow.zero_deg R.zero,
           fun _ _ => IdealPow.zero_deg _,
           fun _ => IdealPow.zero_deg _,
           fun _ {_} _ => IdealPow.zero_deg _,
           fun {_} _ _ => IdealPow.zero_deg _⟩
  | succ k ih =>
    refine ⟨IdealPow.zero_mem k,
            fun hx hy => IdealPow.add hx hy,
            fun hx => IdealPow.neg hx, ?_, ?_⟩
    · intro a x hx
      refine idealPow_succ_ind (P := fun z => IdealPow R I (k + 1) (R.mul a z)) ?_ ?_ ?_ ?_ hx
      · rw [ring_mul_zero]; exact IdealPow.zero_mem k
      · intro u v hiu hkv
        rw [← R.mul_assoc]
        exact IdealPow.prod (hI.mul_left a hiu) hkv
      · intro u v hu hv
        rw [R.left_distrib]
        exact IdealPow.add hu hv
      · intro u hu
        rw [ring_mul_neg]
        exact IdealPow.neg hu
    · intro x b hx
      refine idealPow_succ_ind (P := fun z => IdealPow R I (k + 1) (R.mul z b)) ?_ ?_ ?_ ?_ hx
      · rw [ring_zero_mul]; exact IdealPow.zero_mem k
      · intro u v hiu hkv
        rw [R.mul_assoc]
        exact IdealPow.prod hiu (ih.mul_right b hkv)
      · intro u v hu hv
        rw [R.right_distrib]
        exact IdealPow.add hu hv
      · intro u hu
        rw [ring_neg_mul]
        exact IdealPow.neg hu

private theorem idealPow_desc {A : Type} (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) : ∀ n x, IdealPow R I (n + 1) x → IdealPow R I n x := by
  intro n x hx
  refine idealPow_succ_ind (P := IdealPow R I n) ?_ ?_ ?_ ?_ hx
  · exact (idealPow_twoSided R I hI n).zero_mem
  · intro a b _ hnb
    exact (idealPow_twoSided R I hI n).mul_left a hnb
  · intro u v hu hv
    exact (idealPow_twoSided R I hI n).add_mem hu hv
  · intro u hu
    exact (idealPow_twoSided R I hI n).neg_mem hu

private theorem idealPow_mono {A : Type} (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) : ∀ {m n : Nat} {x : A}, m ≤ n → IdealPow R I n x → IdealPow R I m x := by
  intro m n x hle hx
  have hdiff : ∀ d (k : Nat), IdealPow R I (k + d) x → IdealPow R I k x := by
    intro d
    induction d with
    | zero => intro k hk; exact hk
    | succ d ih =>
      intro k hk
      exact ih k (idealPow_desc R I hI (k + d) x hk)
  have heq : m + (n - m) = n := Nat.add_sub_of_le hle
  exact hdiff (n - m) m (heq.symm ▸ hx)

private theorem idealPow_mul {A : Type} (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) :
    ∀ m n x y, IdealPow R I m x → IdealPow R I n y → IdealPow R I (m + n) (R.mul x y) := by
  intro m
  induction m with
  | zero =>
    intro n x y _ hy
    rw [Nat.zero_add]
    exact (idealPow_twoSided R I hI n).mul_left x hy
  | succ k ih =>
    intro n x y hx hy
    have hsucc : k + 1 + n = (k + n) + 1 := by omega
    rw [hsucc]
    refine idealPow_succ_ind (P := fun z => IdealPow R I ((k + n) + 1) (R.mul z y)) ?_ ?_ ?_ ?_ hx
    · rw [ring_zero_mul]; exact IdealPow.zero_mem (k + n)
    · intro a b hia hkb
      rw [R.mul_assoc]
      exact IdealPow.prod hia (ih n b y hkb hy)
    · intro u v hu hv
      rw [R.right_distrib]
      exact IdealPow.add hu hv
    · intro u hu
      rw [ring_neg_mul]
      exact IdealPow.neg hu

private theorem tensor_primitivity {A T : Type} (R : RingData A) (TS : TensorSqData R T) (g : A) :
    let gb := rsub R g R.one
    TS.add (TS.tmul g g) (TS.neg (TS.tmul R.one R.one)) =
      TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb) := by
  dsimp only
  let gb := rsub R g R.one
  have hg : g = R.add gb R.one := (rsub_add_cancel R g R.one).symm
  have htm : TS.tmul g g =
      TS.add (TS.add (TS.tmul gb gb) (TS.tmul gb R.one))
        (TS.add (TS.tmul R.one gb) (TS.tmul R.one R.one)) := by
    conv => lhs; rw [hg]
    rw [TS.tmul_add_left, TS.tmul_add_right, TS.tmul_add_right]
  have ts_add_zero : ∀ u : T, TS.add u TS.zero = u := fun u => by rw [TS.add_comm, TS.zero_add]
  change TS.add (TS.tmul g g) (TS.neg (TS.tmul R.one R.one)) =
    TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb)
  rw [htm,
      TS.add_assoc (TS.add (TS.tmul gb gb) (TS.tmul gb R.one))
        (TS.add (TS.tmul R.one gb) (TS.tmul R.one R.one)) (TS.neg (TS.tmul R.one R.one)),
      TS.add_assoc (TS.tmul R.one gb) (TS.tmul R.one R.one) (TS.neg (TS.tmul R.one R.one)),
      TS.add_neg, ts_add_zero,
      TS.add_comm (TS.tmul gb gb) (TS.tmul gb R.one),
      TS.add_assoc (TS.tmul gb R.one) (TS.tmul gb gb) (TS.tmul R.one gb),
      TS.add_comm (TS.tmul gb gb) (TS.tmul R.one gb),
      ← TS.add_assoc]

private theorem part1_aug
    (A : Type) (R : RingData A) (I : A → Prop) (hI : TwoSidedIdeal R I) :
    (∀ n, TwoSidedIdeal R (IdealPow R I n)) ∧
    (∀ n x, IdealPow R I (n + 1) x → IdealPow R I n x) ∧
    (∀ m n x y, IdealPow R I m x → IdealPow R I n y → IdealPow R I (m + n) (R.mul x y)) ∧
    (∀ (T : Type) (TS : TensorSqData R T) (g : A),
      let gb := rsub R g R.one
      TS.add (TS.tmul g g) (TS.neg (TS.tmul R.one R.one)) =
        TS.add (TS.add (TS.tmul gb R.one) (TS.tmul R.one gb)) (TS.tmul gb gb)) ∧
    (∀ (G : Type) (gG : Grp G) (ι : AugGroupMap gG R I) (g h : G),
      IdealPow R I 2
        (rsub R (rsub R (ι.toFun (gG.mul g h)) R.one)
          (R.add (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)))) := by
  refine ⟨idealPow_twoSided R I hI, idealPow_desc R I hI, idealPow_mul R I hI,
          fun _ TS g => tensor_primitivity R TS g, ?_⟩
  intro G gG ι g h
  rw [ι.map_mul, rsub_prod_id R (ι.toFun g) (ι.toFun h)]
  have h1 : IdealPow R I 1 (rsub R (ι.toFun h) R.one) := by
    have hmul : R.mul (rsub R (ι.toFun h) R.one) R.one = rsub R (ι.toFun h) R.one := R.mul_one _
    rw [← hmul]
    exact IdealPow.prod (ι.aug_mem h) (IdealPow.zero_deg R.one)
  exact IdealPow.prod (ι.aug_mem g) h1

end Part1

section Part2And3

private theorem dimSubgroup_one {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
    (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) (n : Nat) :
    DimSubgroup ι n gG.one := by
  unfold DimSubgroup
  rw [ι.map_one, rsub_self]
  exact (idealPow_twoSided R I hI n).zero_mem

private theorem dimSubgroup_deg_one {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
    (ι : AugGroupMap gG R I) (g : G) : DimSubgroup ι 1 g := by
  unfold DimSubgroup
  have hmul : R.mul (rsub R (ι.toFun g) R.one) R.one = rsub R (ι.toFun g) R.one := R.mul_one _
  rw [← hmul]
  exact IdealPow.prod (ι.aug_mem g) (IdealPow.zero_deg R.one)

private theorem dimSubgroup_mul {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
    (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) (n : Nat) {u v : G}
    (hu : DimSubgroup ι n u) (hv : DimSubgroup ι n v) :
    DimSubgroup ι n (gG.mul u v) := by
  unfold DimSubgroup at hu hv ⊢
  rw [ι.map_mul, ring_mul_sub_one_decomp]
  exact (idealPow_twoSided R I hI n).add_mem
    ((idealPow_twoSided R I hI n).mul_right (ι.toFun v) hu) hv

private theorem dimSubgroup_inv {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
    (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) (n : Nat) {u : G}
    (hu : DimSubgroup ι n u) :
    DimSubgroup ι n (gG.inv u) := by
  unfold DimSubgroup at hu ⊢
  have hprod : R.mul (ι.toFun u) (ι.toFun (gG.inv u)) = R.one := by
    rw [← ι.map_mul, gG.mul_inv, ι.map_one]
  rw [ring_inv_sub_one_decomp R (ι.toFun u) (ι.toFun (gG.inv u)) hprod]
  exact (idealPow_twoSided R I hI n).neg_mem
    ((idealPow_twoSided R I hI n).mul_right (ι.toFun (gG.inv u)) hu)

private theorem comm_ring_identity {G A : Type} {gG : Grp G} {R : RingData A} {I : A → Prop}
    (ι : AugGroupMap gG R I) (g h : G) :
    rsub R (ι.toFun (grpComm gG g h)) R.one =
      R.mul
        (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
        (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) := by
  rw [ringComm_shift_one, rsub_mul_right]
  have hL : R.mul (R.mul (ι.toFun g) (ι.toFun h)) (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) =
      ι.toFun (grpComm gG g h) := by
    unfold grpComm
    rw [ι.map_mul, ι.map_mul, ι.map_mul, ι.map_mul, ← R.mul_assoc]
  have hR : R.mul (R.mul (ι.toFun h) (ι.toFun g)) (ι.toFun (gG.mul (gG.inv g) (gG.inv h))) =
      R.one := by
    rw [ι.map_mul, ← R.mul_assoc (R.mul (ι.toFun h) (ι.toFun g)) (ι.toFun (gG.inv g)),
        R.mul_assoc (ι.toFun h) (ι.toFun g) (ι.toFun (gG.inv g)),
        ← ι.map_mul, gG.mul_inv, ι.map_one, R.mul_one,
        ← ι.map_mul, gG.mul_inv, ι.map_one]
  rw [hL, hR]

private theorem lowerCentral_zero_false {G : Type} (gG : Grp G) (g : G) :
    ¬ LowerCentral gG 0 g := by
  intro h
  cases h

private theorem part2_quillen
    (G A : Type) (gG : Grp G) (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) :
    (∀ g h : G,
      rsub R (ι.toFun (grpComm gG g h)) R.one =
        R.mul
          (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one))
          (ι.toFun (gG.mul (gG.inv g) (gG.inv h)))) ∧
    (∀ n g, 1 ≤ n → LowerCentral gG n g → DimSubgroup ι n g) ∧
    (∀ m n (g h : G),
      DimSubgroup ι m g → DimSubgroup ι n h →
      IdealPow R I (m + n + 1)
        (rsub R (rsub R (ι.toFun (grpComm gG g h)) R.one)
          (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)))) := by
  have hrc : ∀ m n (g h : G),
      DimSubgroup ι m g → DimSubgroup ι n h →
      IdealPow R I (m + n)
        (ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)) := by
    intro m n g h hg hh
    unfold ringComm rsub
    have h1 := idealPow_mul R I hI m n _ _ hg hh
    have h2 : IdealPow R I (m + n) (R.mul (rsub R (ι.toFun h) R.one) (rsub R (ι.toFun g) R.one)) := by
      have hcomm : n + m = m + n := Nat.add_comm n m
      rw [← hcomm]
      exact idealPow_mul R I hI n m _ _ hh hg
    exact (idealPow_twoSided R I hI (m + n)).add_mem h1
      ((idealPow_twoSided R I hI (m + n)).neg_mem h2)
  refine ⟨comm_ring_identity ι, ?_, ?_⟩
  · intro n g _ hlc
    induction hlc with
    | deg_one x => exact dimSubgroup_deg_one ι x
    | one_mem k => exact dimSubgroup_one hI ι (k + 1)
    | @comm k a b hlb ih =>
      by_cases hk : k = 0
      · subst hk
        exact absurd hlb (lowerCentral_zero_false gG b)
      · have hdim_b : DimSubgroup ι k b := ih (by omega)
        have hdim_a : DimSubgroup ι 1 a := dimSubgroup_deg_one ι a
        have hcomm_mem : IdealPow R I (k + 1)
            (ringComm R (rsub R (ι.toFun a) R.one) (rsub R (ι.toFun b) R.one)) := by
          have heq : 1 + k = k + 1 := Nat.add_comm 1 k
          rw [← heq]
          exact hrc 1 k a b hdim_a hdim_b
        unfold DimSubgroup
        rw [comm_ring_identity ι a b]
        exact (idealPow_twoSided R I hI (k + 1)).mul_right _ hcomm_mem
    | @mul k u v _ _ ih1 ih2 =>
      exact dimSubgroup_mul hI ι (k + 1) (ih1 (by omega)) (ih2 (by omega))
    | @inv k u _ ih1 =>
      exact dimSubgroup_inv hI ι (k + 1) (ih1 (by omega))
  · intro m n g h hg hh
    rw [comm_ring_identity ι g h]
    let c := ringComm R (rsub R (ι.toFun g) R.one) (rsub R (ι.toFun h) R.one)
    let w := ι.toFun (gG.mul (gG.inv g) (gG.inv h))
    have hdiff : rsub R (R.mul c w) c = R.mul c (rsub R w R.one) := by
      rw [mul_rsub_left, R.mul_one]
    change IdealPow R I (m + n + 1) (rsub R (R.mul c w) c)
    rw [hdiff]
    exact idealPow_mul R I hI (m + n) 1 c (rsub R w R.one) (hrc m n g h hg hh)
      (dimSubgroup_deg_one ι (gG.mul (gG.inv g) (gG.inv h)))

private theorem part3_involutions
    (G A : Type) (gG : Grp G) (R : RingData A) (I : A → Prop)
    (hI : TwoSidedIdeal R I) (ι : AugGroupMap gG R I) (half : A)
    (hhalf : R.mul half (R.add R.one R.one) = R.one) :
    (∀ x : G, gG.mul x x = gG.one → ∀ m : Nat, 1 ≤ m → DimSubgroup ι m x) ∧
    (∀ g : G, GenByInvolutions gG g → DimSubgroup ι 2 g) := by
  have hinvol : ∀ x : G, gG.mul x x = gG.one → ∀ m : Nat, 1 ≤ m → DimSubgroup ι m x := by
    intro x hx m hm
    have hsq : R.mul (ι.toFun x) (ι.toFun x) = R.one := by
      rw [← ι.map_mul, hx, ι.map_one]
    have hstep : rsub R (ι.toFun x) R.one =
        R.mul half (R.neg (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one))) := by
      have hid := ring_invol_id R (ι.toFun x) hsq
      have h1 := congrArg (R.mul half) hid
      rw [← R.mul_assoc, hhalf, R.one_mul] at h1
      exact h1
    have hind : ∀ d, DimSubgroup ι (d + 1) x := by
      intro d
      induction d with
      | zero => exact dimSubgroup_deg_one ι x
      | succ k ih =>
        unfold DimSubgroup at ih ⊢
        rw [hstep]
        have hmul : IdealPow R I ((k + 1) + (k + 1))
            (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one)) :=
          idealPow_mul R I hI (k + 1) (k + 1) _ _ ih ih
        have hmono : IdealPow R I (k + 2)
            (R.mul (rsub R (ι.toFun x) R.one) (rsub R (ι.toFun x) R.one)) :=
          idealPow_mono R I hI (by omega) hmul
        exact (idealPow_twoSided R I hI (k + 2)).mul_left half
          ((idealPow_twoSided R I hI (k + 2)).neg_mem hmono)
    have hm_eq : (m - 1) + 1 = m := by omega
    rw [← hm_eq]
    exact hind (m - 1)
  refine ⟨hinvol, ?_⟩
  intro g hg
  induction hg with
  | one => exact dimSubgroup_one hI ι 2
  | invol hx => exact hinvol _ hx 2 (by omega)
  | mul _ _ ih1 ih2 => exact dimSubgroup_mul hI ι 2 ih1 ih2

end Part2And3

section Part4

private theorem heis_comm_formula (u v : Heis) :
    grpComm heisGrp u v = ⟨0, 0, u.a * v.b - u.b * v.a⟩ := by
  cases u with | mk ua ub uc =>
  cases v with | mk va vb vc =>
  unfold grpComm heisGrp
  dsimp
  congr 1
  · omega
  · omega
  · have hsimp : ua + va + -ua = va := by omega
    rw [hsimp, Int.mul_neg, Int.mul_neg, Int.add_mul]
    have hmul : ub * va = va * ub := Int.mul_comm ub va
    have hmul2 : ua * vb = vb * ua := Int.mul_comm ua vb
    omega

private theorem heis_lc2_ab_zero {x : Heis} (hx : LowerCentral heisGrp 2 x) :
    x.a = 0 ∧ x.b = 0 := by
  generalize hn : (2 : Nat) = n at hx
  induction hx with
  | deg_one _ => exact absurd hn (by decide)
  | one_mem _ => exact ⟨rfl, rfl⟩
  | @comm k u v _ _ =>
    rw [heis_comm_formula u v]
    exact ⟨rfl, rfl⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 hn with ⟨ha1, hb1⟩
    rcases ih2 hn with ⟨ha2, hb2⟩
    exact ⟨by change _ + _ = 0; omega, by change _ + _ = 0; omega⟩
  | inv _ ih1 =>
    rcases ih1 hn with ⟨ha1, hb1⟩
    exact ⟨by change -_ = 0; omega, by change -_ = 0; omega⟩

private theorem part4_heisenberg :
    grpComm heisGrp heisX heisY = heisZ ∧
    heisZ ≠ heisGrp.one ∧
    LowerCentral heisGrp 2 heisZ ∧
    (∀ g : Heis, LowerCentral heisGrp 3 g → g = heisGrp.one) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro h
    cases h
  · have hxy : grpComm heisGrp heisX heisY = heisZ := rfl
    rw [← hxy]
    exact LowerCentral.comm (LowerCentral.deg_one heisY)
  · intro g hg
    generalize hn : (3 : Nat) = n at hg
    induction hg with
    | deg_one _ => exact absurd hn (by decide)
    | one_mem _ => rfl
    | @comm k u v hlv _ =>
      have hk : k = 2 := by omega
      subst hk
      rcases heis_lc2_ab_zero hlv with ⟨hva, hvb⟩
      rw [heis_comm_formula u v, hva, hvb, Int.mul_zero, Int.mul_zero]
      rfl
    | mul _ _ ih1 ih2 =>
      rw [ih1 hn, ih2 hn, heisGrp.one_mul]
    | inv _ ih1 =>
      rw [ih1 hn]
      rfl

end Part4

end OMA.S_mo_57764

theorem OMA.solution : type_of% @OMA.S_mo_57764.main :=
  ⟨OMA.S_mo_57764.part1_aug,
   OMA.S_mo_57764.part2_quillen,
   OMA.S_mo_57764.part3_involutions,
   OMA.S_mo_57764.part4_heisenberg⟩
