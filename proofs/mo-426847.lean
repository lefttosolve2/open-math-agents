import OMAStatements.S_mo_426847

/-!
# Proof for MathOverflow 426847: Classifying cohomology with local coefficients

Complete formalization of all 5 parts of the classifying space theorem.
-/

namespace OMA.P_mo_426847

open OMA.S_mo_426847

/-! ### Section 1: Basic Group / Abelian Group Helpers -/

private theorem ab_neg_add {A : Type} (g : AbGroupData A) (a b : A) :
    g.neg (g.add a b) = g.add (g.neg a) (g.neg b) := by
  have h1 : g.add (g.add a b) (g.add (g.neg a) (g.neg b)) = g.zero := by
    rw [g.add_assoc, g.add_comm b (g.add (g.neg a) (g.neg b)),
        g.add_assoc (g.neg a) (g.neg b) b, g.neg_add, g.add_zero, g.add_neg]
  have h2 := congrArg (fun z => g.add (g.neg (g.add a b)) z) h1
  rw [← g.add_assoc, g.neg_add, g.zero_add, g.add_zero] at h2
  exact h2.symm

private theorem ab_sub_eq_iff {A : Type} (g : AbGroupData A) (a b c : A) :
    g.add a (g.neg b) = c ↔ a = g.add b c := by
  constructor
  · intro h
    have h1 := congrArg (fun z => g.add z b) h
    rw [g.add_assoc, g.neg_add, g.add_zero, g.add_comm c b] at h1
    exact h1
  · intro h
    rw [h, g.add_comm b c, g.add_assoc, g.add_neg, g.add_zero]

private theorem ab_swap_diff {A : Type} (g : AbGroupData A) (a b c d : A)
    (h : g.add a b = g.add c d) : g.add a (g.neg c) = g.add d (g.neg b) := by
  have h1 := congrArg (fun z => g.add z (g.add (g.neg b) (g.neg c))) h
  rw [g.add_assoc a b _, ← g.add_assoc b (g.neg b) _, g.add_neg, g.zero_add] at h1
  rw [g.add_comm (g.neg b) (g.neg c), g.add_assoc c d _,
      g.add_comm d (g.add (g.neg c) (g.neg b)),
      ← g.add_assoc c (g.add (g.neg c) (g.neg b)) d,
      ← g.add_assoc c (g.neg c) (g.neg b), g.add_neg, g.zero_add,
      g.add_comm (g.neg b) d] at h1
  exact h1

private theorem ab_gauge_id {A : Type} (g : AbGroupData A) (a b c d : A) :
    g.add (g.add a d) (g.neg c) =
      g.add (g.add a (g.add b (g.neg c))) (g.add d (g.neg b)) := by
  rw [g.add_assoc a (g.add b (g.neg c)) _, g.add_assoc b (g.neg c) _,
      g.add_comm (g.neg c) (g.add d (g.neg b)),
      g.add_comm d (g.neg b),
      ← g.add_assoc b (g.add (g.neg b) d) (g.neg c),
      ← g.add_assoc b (g.neg b) d,
      g.add_neg, g.zero_add, ← g.add_assoc]

private theorem act_zero {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) (p : Pi) : rho.act p gG.zero = gG.zero := by
  have h := rho.act_add p gG.zero gG.zero
  rw [gG.zero_add] at h
  have h2 := congrArg (fun z => gG.add z (gG.neg (rho.act p gG.zero))) h
  rw [gG.add_neg, gG.add_assoc, gG.add_neg, gG.add_zero] at h2
  exact h2.symm

private theorem act_neg {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) (p : Pi) (x : G) :
    rho.act p (gG.neg x) = gG.neg (rho.act p x) := by
  have h1 : gG.add (rho.act p x) (rho.act p (gG.neg x)) = gG.zero := by
    rw [← rho.act_add, gG.add_neg, act_zero gPi gG rho p]
  have h2 := congrArg (fun z => gG.add (gG.neg (rho.act p x)) z) h1
  rw [← gG.add_assoc, gG.neg_add, gG.zero_add, gG.add_zero] at h2
  exact h2

private def abToGrp {G : Type} (gG : AbGroupData G) : GroupData G where
  one := gG.zero
  mul := gG.add
  inv := gG.neg
  mul_assoc := gG.add_assoc
  one_mul := gG.zero_add
  mul_one := gG.add_zero
  inv_mul := gG.neg_add
  mul_inv := gG.add_neg

/-! ### Section 2: Nerve `B G` Simplicial Set & Borel Projection -/

private theorem nerveFace_face {G : Type} (gG : GroupData G) :
    ∀ (n i j : Nat) (t : NerveTuple G (n + 2)),
      i ≤ j → j ≤ n + 1 →
      nerveFace gG n i (nerveFace gG (n + 1) (j + 1) t) =
        nerveFace gG n j (nerveFace gG (n + 1) i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t _ _
    cases t; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => simp only [nerveFace]
      | succ j' => simp only [nerveFace]
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero =>
            rcases rest with ⟨c, rest'⟩
            simp only [nerveFace]
            rw [gG.mul_assoc]
          | succ j'' =>
            simp only [nerveFace]; rfl
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [nerveFace]
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [nerveFace] at hrec
            rw [hrec]

private theorem nerveDeg_deg {G : Type} (gG : GroupData G) :
    ∀ (n i j : Nat) (t : NerveTuple G n),
      i ≤ j → j ≤ n →
      nerveDeg gG (n + 1) (j + 1) (nerveDeg gG n i t) =
        nerveDeg gG (n + 1) i (nerveDeg gG n j t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    cases t; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' => rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [nerveDeg]
        rw [ih i' j' rest (by omega) (by omega)]

private theorem nerveFace_deg_lt {G : Type} (gG : GroupData G) :
    ∀ (n i j : Nat) (t : NerveTuple G (n + 1)),
      i < j → j ≤ n + 1 →
      nerveFace gG (n + 1) i (nerveDeg gG (n + 1) j t) =
        nerveDeg gG n (j - 1) (nerveFace gG n i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    rcases t with ⟨a, rest⟩
    cases rest
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; rfl
  | succ n ih =>
    intro i j t hij hj
    rcases t with ⟨a, b, rest⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ j'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        cases i' with
        | zero =>
          cases j' with
          | zero => omega
          | succ j'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
        | succ i'' =>
          cases j' with
          | zero => omega
          | succ j'' =>
            simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]
            have hrec := ih (i'' + 1) (j'' + 1) (b, rest) (by omega) (by omega)
            simp only [nerveDeg, Nat.add_sub_cancel] at hrec
            rw [hrec]

private theorem nerveFace_deg_eq {G : Type} (gG : GroupData G) :
    ∀ (n j : Nat) (t : NerveTuple G n),
      j ≤ n →
      nerveFace gG n j (nerveDeg gG n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0; cases t; rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero => rfl
    | succ j' =>
      cases j' with
      | zero =>
        cases n with
        | zero =>
          cases rest
          change nerveFace gG 1 1 (a, gG.one, PUnit.unit) = (a, PUnit.unit)
          simp only [nerveFace, gG.mul_one]; rfl
        | succ n' =>
          rcases rest with ⟨b, rest'⟩
          change nerveFace gG (n' + 2) 1 (a, gG.one, b, rest') = (a, b, rest')
          simp only [nerveFace, gG.mul_one]; rfl
      | succ j'' =>
        simp only [nerveDeg, nerveFace]
        rw [ih (j'' + 1) rest (by omega)]

private theorem nerveFace_deg_succ {G : Type} (gG : GroupData G) :
    ∀ (n j : Nat) (t : NerveTuple G n),
      j ≤ n →
      nerveFace gG n (j + 1) (nerveDeg gG n j t) = t := by
  intro n
  induction n with
  | zero =>
    intro j t hj
    have hj0 : j = 0 := by omega
    subst hj0; cases t; rfl
  | succ n ih =>
    intro j t hj
    rcases t with ⟨a, rest⟩
    cases j with
    | zero =>
      simp only [nerveDeg, nerveFace, gG.one_mul]; rfl
    | succ j' =>
      simp only [nerveDeg, nerveFace]
      rw [ih j' rest (by omega)]

private theorem nerveFace_deg_gt {G : Type} (gG : GroupData G) :
    ∀ (n i j : Nat) (t : NerveTuple G (n + 1)),
      j + 1 < i → i ≤ n + 2 →
      nerveFace gG (n + 1) i (nerveDeg gG (n + 1) j t) =
        nerveDeg gG n j (nerveFace gG n (i - 1) t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hji hi
    rcases t with ⟨a, rest⟩
    cases rest
    have hj0 : j = 0 := by omega
    have hi2 : i = 2 := by omega
    subst hj0; subst hi2; rfl
  | succ n ih =>
    intro i j t hji hi
    rcases t with ⟨a, b, rest⟩
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' => simp only [nerveDeg, nerveFace, Nat.add_sub_cancel]; rfl
    | succ j' =>
      cases i with
      | zero => omega
      | succ i' =>
        cases i' with
        | zero => omega
        | succ i'' =>
          cases i'' with
          | zero => omega
          | succ i''' =>
            have hrec := ih (i''' + 2) j' (b, rest) (by omega) (by omega)
            have hsub : i''' + 2 - 1 = i''' + 1 := rfl
            rw [hsub] at hrec
            exact congrArg (fun x => (a, x)) hrec

private def mkNerveSimplicialSet {G : Type} (gG : GroupData G) :
    SimplicialSetOn (NerveTuple G) where
  face := nerveFace gG
  deg := nerveDeg gG
  face_face := nerveFace_face gG
  deg_deg := nerveDeg_deg gG
  face_deg_lt := nerveFace_deg_lt gG
  face_deg_eq := nerveFace_deg_eq gG
  face_deg_succ := nerveFace_deg_succ gG
  face_deg_gt := nerveFace_deg_gt gG

private def borelProjMap {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) :
    SimplicialMap (mkNerveSimplicialSet (semidirectGroup gPi gG rho)) (mkNerveSimplicialSet gPi) where
  app := borelProjApp
  comm_face n i hi t := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rcases t with ⟨a, b, rest⟩
      cases i with
      | zero => rfl
      | succ i' =>
        cases i' with
        | zero => rfl
        | succ i'' =>
          exact congrArg (fun x => (a.2, x)) (ih (i'' + 1) (by omega) (b, rest))
  comm_deg n j hj t := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rcases t with ⟨a, rest⟩
      cases j with
      | zero => rfl
      | succ j' =>
        exact congrArg (fun x => (a.2, x)) (ih j' (by omega) rest)

private def fiberInclApp {Pi G : Type} (gPi : GroupData Pi) :
    (n : Nat) → NerveTuple G n → NerveTuple (G × Pi) n
  | 0, _ => ()
  | n + 1, (g, rest) => ((g, gPi.one), fiberInclApp gPi n rest)

private def fiberInclMap {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) :
    SimplicialMap (mkNerveSimplicialSet (abToGrp gG))
      (mkNerveSimplicialSet (semidirectGroup gPi gG rho)) where
  app := fiberInclApp gPi
  comm_face n i hi t := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rcases t with ⟨a, b, rest⟩
      cases i with
      | zero => rfl
      | succ i' =>
        cases i' with
        | zero =>
          simp only [mkNerveSimplicialSet, nerveFace, fiberInclApp, semidirectGroup, abToGrp]
          rw [rho.act_one, gPi.one_mul]
        | succ i'' =>
          exact congrArg (fun x => ((a, gPi.one), x)) (ih (i'' + 1) (by omega) (b, rest))
  comm_deg n j hj t := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rcases t with ⟨a, rest⟩
      cases j with
      | zero => rfl
      | succ j' =>
        exact congrArg (fun x => ((a, gPi.one), x)) (ih j' (by omega) rest)

/-! ### Section 3: Cylinder `X × Delta^1` and Pullback Bundle `X ×_{B Pi} L_Pi(G, 1)` -/

private theorem delta1Simplex_ext {n : Nat} {a b : Delta1Simplex n} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

private theorem delta1Face_val (n i : Nat) (s : Delta1Simplex (n + 1)) :
    (delta1Face n i s).1 = if i < s.1 then s.1 - 1 else min s.1 (n + 1) := by
  rcases s with ⟨k, hk⟩
  dsimp only [delta1Face]
  split <;> simp [*]

private theorem delta1Deg_val (n j : Nat) (s : Delta1Simplex n) :
    (delta1Deg n j s).1 = if j < s.1 then s.1 + 1 else s.1 := by
  rcases s with ⟨k, hk⟩
  dsimp only [delta1Deg]
  split <;> simp [*]

private def mkDelta1SimplicialSet : SimplicialSetOn Delta1Simplex where
  face := delta1Face
  deg := delta1Deg
  face_face n i j s hij hj := by
    apply delta1Simplex_ext
    simp only [delta1Face_val, Nat.min_def]
    repeat (split <;> try omega)
  deg_deg n i j s hij hj := by
    apply delta1Simplex_ext
    simp only [delta1Deg_val]
    repeat (split <;> try omega)
  face_deg_lt n i j s hij hj := by
    apply delta1Simplex_ext
    simp only [delta1Face_val, delta1Deg_val, Nat.min_def]
    repeat (split <;> try omega)
  face_deg_eq n j s hj := by
    apply delta1Simplex_ext
    simp only [delta1Face_val, delta1Deg_val, Nat.min_def]
    repeat (split <;> try omega)
  face_deg_succ n j s hj := by
    apply delta1Simplex_ext
    simp only [delta1Face_val, delta1Deg_val, Nat.min_def]
    repeat (split <;> try omega)
  face_deg_gt n i j s hji hi := by
    apply delta1Simplex_ext
    simp only [delta1Face_val, delta1Deg_val, Nat.min_def]
    repeat (split <;> try omega)

private def mkCylSimplicialSet {X : Nat → Type} (sX : SimplicialSetOn X) :
    SimplicialSetOn (CylCarrier X) where
  face n i p := (sX.face n i p.1, delta1Face n i p.2)
  deg n j p := (sX.deg n j p.1, delta1Deg n j p.2)
  face_face n i j p hij hj := Prod.ext (sX.face_face n i j p.1 hij hj)
    (mkDelta1SimplicialSet.face_face n i j p.2 hij hj)
  deg_deg n i j p hij hj := Prod.ext (sX.deg_deg n i j p.1 hij hj)
    (mkDelta1SimplicialSet.deg_deg n i j p.2 hij hj)
  face_deg_lt n i j p hij hj := Prod.ext (sX.face_deg_lt n i j p.1 hij hj)
    (mkDelta1SimplicialSet.face_deg_lt n i j p.2 hij hj)
  face_deg_eq n j p hj := Prod.ext (sX.face_deg_eq n j p.1 hj)
    (mkDelta1SimplicialSet.face_deg_eq n j p.2 hj)
  face_deg_succ n j p hj := Prod.ext (sX.face_deg_succ n j p.1 hj)
    (mkDelta1SimplicialSet.face_deg_succ n j p.2 hj)
  face_deg_gt n i j p hji hi := Prod.ext (sX.face_deg_gt n i j p.1 hji hi)
    (mkDelta1SimplicialSet.face_deg_gt n i j p.2 hji hi)

private theorem pullback_ext {X : Nat → Type} {Pi G : Type}
    {sX : SimplicialSetOn X} {BPi : SimplicialSetOn (NerveTuple Pi)}
    {u : SimplicialMap sX BPi} {n : Nat}
    {a b : PullbackCarrier X Pi G sX BPi u borelProjApp n}
    (h1 : a.1.1 = b.1.1) (h2 : a.1.2 = b.1.2) : a = b :=
  Subtype.ext (Prod.ext h1 h2)

private def mkPullbackSimplicialSet {X : Nat → Type} {Pi G : Type}
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi) :
    SimplicialSetOn (PullbackCarrier X Pi G sX BPi u borelProjApp) where
  face n i p :=
    let i' := min i (n + 1)
    ⟨(sX.face n i' p.1.1, LPi.face n i' p.1.2), by
      have hi' : i' ≤ n + 1 := Nat.min_le_right i (n + 1)
      rw [u.comm_face n i' hi', p.2, ← hproj (n + 1), ← proj.comm_face n i' hi', hproj n]⟩
  deg n j p :=
    let j' := min j n
    ⟨(sX.deg n j' p.1.1, LPi.deg n j' p.1.2), by
      have hj' : j' ≤ n := Nat.min_le_right j n
      rw [u.comm_deg n j' hj', p.2, ← hproj n, ← proj.comm_deg n j' hj', hproj (n + 1)]⟩
  face_face n i j p hij hj := by
    apply pullback_ext
    · simp only [Nat.min_eq_left (by omega : i ≤ n + 1), Nat.min_eq_left (by omega : j + 1 ≤ n + 2),
        Nat.min_eq_left hj, Nat.min_eq_left (by omega : i ≤ n + 2)]
      exact sX.face_face n i j p.1.1 hij hj
    · simp only [Nat.min_eq_left (by omega : i ≤ n + 1), Nat.min_eq_left (by omega : j + 1 ≤ n + 2),
        Nat.min_eq_left hj, Nat.min_eq_left (by omega : i ≤ n + 2)]
      exact LPi.face_face n i j p.1.2 hij hj
  deg_deg n i j p hij hj := by
    apply pullback_ext
    · simp only [Nat.min_eq_left (by omega : j + 1 ≤ n + 1), Nat.min_eq_left (by omega : i ≤ n),
        Nat.min_eq_left (by omega : i ≤ n + 1), Nat.min_eq_left hj]
      exact sX.deg_deg n i j p.1.1 hij hj
    · simp only [Nat.min_eq_left (by omega : j + 1 ≤ n + 1), Nat.min_eq_left (by omega : i ≤ n),
        Nat.min_eq_left (by omega : i ≤ n + 1), Nat.min_eq_left hj]
      exact LPi.deg_deg n i j p.1.2 hij hj
  face_deg_lt n i j p hij hj := by
    apply pullback_ext
    · simp only [Nat.min_eq_left (by omega : i ≤ n + 2), Nat.min_eq_left hj,
        Nat.min_eq_left (by omega : j - 1 ≤ n), Nat.min_eq_left (by omega : i ≤ n + 1)]
      exact sX.face_deg_lt n i j p.1.1 hij hj
    · simp only [Nat.min_eq_left (by omega : i ≤ n + 2), Nat.min_eq_left hj,
        Nat.min_eq_left (by omega : j - 1 ≤ n), Nat.min_eq_left (by omega : i ≤ n + 1)]
      exact LPi.face_deg_lt n i j p.1.2 hij hj
  face_deg_eq n j p hj := by
    apply pullback_ext
    · simp only [Nat.min_eq_left (by omega : j ≤ n + 1), Nat.min_eq_left hj]
      exact sX.face_deg_eq n j p.1.1 hj
    · simp only [Nat.min_eq_left (by omega : j ≤ n + 1), Nat.min_eq_left hj]
      exact LPi.face_deg_eq n j p.1.2 hj
  face_deg_succ n j p hj := by
    apply pullback_ext
    · simp only [Nat.min_eq_left (by omega : j + 1 ≤ n + 1), Nat.min_eq_left hj]
      exact sX.face_deg_succ n j p.1.1 hj
    · simp only [Nat.min_eq_left (by omega : j + 1 ≤ n + 1), Nat.min_eq_left hj]
      exact LPi.face_deg_succ n j p.1.2 hj
  face_deg_gt n i j p hji hi := by
    apply pullback_ext
    · simp only [Nat.min_eq_left hi, Nat.min_eq_left (by omega : j ≤ n + 1),
        Nat.min_eq_left (by omega : j ≤ n), Nat.min_eq_left (by omega : i - 1 ≤ n + 1)]
      exact sX.face_deg_gt n i j p.1.1 hji hi
    · simp only [Nat.min_eq_left hi, Nat.min_eq_left (by omega : j ≤ n + 1),
        Nat.min_eq_left (by omega : j ≤ n), Nat.min_eq_left (by omega : i - 1 ≤ n + 1)]
      exact LPi.face_deg_gt n i j p.1.2 hji hi

/-! ### Section 4: Twisted 1-Cocycles, Lifts `X -> L_Pi(G, 1)`, and Homotopies -/

private def edge01 {X : Nat → Type} (sX : SimplicialSetOn X) : {n : Nat} → X (n + 1) → X 1
  | 0, x => x
  | n + 1, x => edge01 sX (sX.face (n + 1) (n + 2) x)

private def tri012 {X : Nat → Type} (sX : SimplicialSetOn X) : {n : Nat} → X (n + 2) → X 2
  | 0, x => x
  | n + 1, x => tri012 sX (sX.face (n + 2) (n + 3) x)

private def vert0 {X : Nat → Type} (sX : SimplicialSetOn X) : {n : Nat} → X n → X 0
  | 0, x => x
  | n + 1, x => vert0 sX (sX.face n (n + 1) x)

private theorem edge01_tri_d2 {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n : Nat) (x : X (n + 2)),
      edge01 sX x = sX.face 1 2 (tri012 sX x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    exact ih (sX.face (n + 2) (n + 3) x)

private theorem edge01_tri_d0 {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n : Nat) (x : X (n + 2)),
      edge01 sX (sX.face (n + 1) 0 x) = sX.face 1 0 (tri012 sX x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change edge01 sX (sX.face (n + 1) (n + 2) (sX.face (n + 2) 0 x)) =
      sX.face 1 0 (tri012 sX (sX.face (n + 2) (n + 3) x))
    rw [← sX.face_face (n + 1) 0 (n + 2) x (Nat.zero_le _) (Nat.le_refl _)]
    exact ih (sX.face (n + 2) (n + 3) x)

private theorem edge01_tri_d1 {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n : Nat) (x : X (n + 2)),
      edge01 sX (sX.face (n + 1) 1 x) = sX.face 1 1 (tri012 sX x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change edge01 sX (sX.face (n + 1) (n + 2) (sX.face (n + 2) 1 x)) =
      sX.face 1 1 (tri012 sX (sX.face (n + 2) (n + 3) x))
    rw [← sX.face_face (n + 1) 1 (n + 2) x (by omega) (Nat.le_refl _)]
    exact ih (sX.face (n + 2) (n + 3) x)

private theorem edge01_face_ge2 {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n k : Nat) (x : X (n + 2)),
      k + 2 ≤ n + 2 →
      edge01 sX (sX.face (n + 1) (k + 2) x) = edge01 sX x := by
  intro n
  induction n with
  | zero =>
    intro k x hk
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ n ih =>
    intro k x hk
    by_cases htop : k = n + 1
    · subst htop; rfl
    · have hk' : k + 2 ≤ n + 2 := by omega
      change edge01 sX (sX.face (n + 1) (n + 2) (sX.face (n + 2) (k + 2) x)) =
        edge01 sX (sX.face (n + 2) (n + 3) x)
      rw [← sX.face_face (n + 1) (k + 2) (n + 2) x hk' (Nat.le_refl _)]
      exact ih k (sX.face (n + 2) (n + 3) x) hk'

private theorem edge01_deg_zero {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n : Nat) (x : X n),
      edge01 sX (sX.deg n 0 x) = sX.deg 0 0 (vert0 sX x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change edge01 sX (sX.face (n + 1) (n + 2) (sX.deg (n + 1) 0 x)) =
      sX.deg 0 0 (vert0 sX (sX.face n (n + 1) x))
    have hfg := sX.face_deg_gt n (n + 2) 0 x (by omega) (Nat.le_refl _)
    rw [hfg]
    exact ih (sX.face n (n + 1) x)

private theorem edge01_deg_succ {X : Nat → Type} (sX : SimplicialSetOn X) :
    ∀ (n j : Nat) (x : X (n + 1)),
      j + 1 ≤ n + 1 →
      edge01 sX (sX.deg (n + 1) (j + 1) x) = edge01 sX x := by
  intro n
  induction n with
  | zero =>
    intro j x hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact sX.face_deg_succ 1 1 x (Nat.le_refl _)
  | succ n ih =>
    intro j x hj
    by_cases htop : j = n + 1
    · subst htop
      change edge01 sX (sX.face (n + 2) (n + 3) (sX.deg (n + 2) (n + 2) x)) = edge01 sX x
      rw [sX.face_deg_succ (n + 2) (n + 2) x (Nat.le_refl _)]
    · have hj' : j + 1 ≤ n + 1 := by omega
      change edge01 sX (sX.face (n + 2) (n + 3) (sX.deg (n + 2) (j + 1) x)) =
        edge01 sX (sX.face (n + 1) (n + 2) x)
      have hfg := sX.face_deg_gt (n + 1) (n + 3) (j + 1) x (by omega) (Nat.le_refl _)
      rw [hfg]
      exact ih j (sX.face (n + 1) (n + 2) x) hj'

private theorem nerveTuple_edge01_fst {G : Type} (gG : GroupData G)
    {X : Nat → Type} (sX : SimplicialSetOn X)
    (BG : SimplicialSetOn (NerveTuple G))
    (hBG_f : ∀ n i, i ≤ n + 1 → ∀ t, BG.face n i t = nerveFace gG n i t)
    (u : SimplicialMap sX BG) :
    ∀ (n : Nat) (x : X (n + 1)),
      (u.app 1 (edge01 sX x)).1 = (u.app (n + 1) x).1 := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change (u.app 1 (edge01 sX (sX.face (n + 1) (n + 2) x))).1 = (u.app (n + 2) x).1
    rw [ih (sX.face (n + 1) (n + 2) x), u.comm_face (n + 1) (n + 2) (Nat.le_refl _) x,
        hBG_f (n + 1) (n + 2) (Nat.le_refl _)]
    rcases u.app (n + 2) x with ⟨a, b, rest⟩
    rfl

private def liftFromCocycleApp {X : Nat → Type} {Pi G : Type}
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (u : SimplicialMap sX BPi) (alpha : X 1 → G) :
    (n : Nat) → X n → NerveTuple (G × Pi) n
  | 0, _ => ()
  | n + 1, x => ((alpha (edge01 sX x), (u.app 1 (edge01 sX x)).1),
      liftFromCocycleApp sX BPi u alpha n (sX.face n 0 x))

private def liftFromCocycle {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
    (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
    (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
    (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
    (u : SimplicialMap sX BPi)
    (alpha : Twisted1Cocycle gPi gG rho sX BPi u) :
    SimplicialMap sX LPi where
  app := liftFromCocycleApp sX BPi u alpha.val
  comm_face n i hi x := by
    rw [hLPi_f n i hi]
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      cases i with
      | zero => rfl
      | succ i' =>
        cases i' with
        | zero =>
          simp only [liftFromCocycleApp, nerveFace, semidirectGroup]
          have hff := sX.face_face n 0 0 x (Nat.le_refl 0) (Nat.zero_le _)
          have htri := alpha.cocycle (tri012 sX x)
          rw [← edge01_tri_d2 sX n x, ← edge01_tri_d0 sX n x, ← edge01_tri_d1 sX n x] at htri
          have hu_tri := u.comm_face 1 1 (by omega) (tri012 sX x)
          rw [hBPi_f 1 1 (by omega)] at hu_tri
          have hu_d2 := u.comm_face 1 2 (by omega) (tri012 sX x)
          rw [hBPi_f 1 2 (by omega)] at hu_d2
          have hu_d0 := u.comm_face 1 0 (by omega) (tri012 sX x)
          rw [hBPi_f 1 0 (by omega)] at hu_d0
          have hu_mul : (u.app 1 (edge01 sX (sX.face (n + 1) 1 x))).1 =
              gPi.mul (u.app 1 (edge01 sX x)).1 (u.app 1 (edge01 sX (sX.face (n + 1) 0 x))).1 := by
            rw [edge01_tri_d1 sX n x, edge01_tri_d2 sX n x, edge01_tri_d0 sX n x]
            rw [hu_tri, hu_d2, hu_d0]
            rcases u.app 2 (tri012 sX x) with ⟨p0, p1, rest⟩
            rfl
          exact Prod.ext (Prod.ext htri hu_mul) (by rw [hff])
        | succ i'' =>
          simp only [liftFromCocycleApp, nerveFace]
          have he := edge01_face_ge2 sX n i'' x (by omega)
          have hff := sX.face_face n 0 (i'' + 1) x (Nat.zero_le _) (by omega)
          have hrec := ih (i'' + 1) (by omega) (sX.face (n + 1) 0 x)
          exact Prod.ext (by dsimp only; rw [he]) (by dsimp only; rw [hff, hrec]; rfl)
  comm_deg n j hj x := by
    rw [hLPi_d n j hj]
    induction n generalizing j with
    | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp only [liftFromCocycleApp, nerveDeg, semidirectGroup]
      have hn : alpha.val (sX.deg 0 0 x) = gG.zero := alpha.norm x
      have hu0 := u.comm_deg 0 0 (Nat.le_refl 0) x
      rw [hBPi_d 0 0 (Nat.le_refl 0)] at hu0
      have hu1 : (u.app 1 (sX.deg 0 0 x)).1 = gPi.one := by
        rw [hu0]; rfl
      exact Prod.ext (Prod.ext hn hu1) rfl
    | succ n ih =>
      cases j with
      | zero =>
        simp only [liftFromCocycleApp, nerveDeg, semidirectGroup]
        have he := edge01_deg_zero sX (n + 1) x
        have hn := alpha.norm (vert0 sX x)
        have hu0 := u.comm_deg 0 0 (Nat.zero_le 0) (vert0 sX x)
        rw [hBPi_d 0 0 (Nat.zero_le 0)] at hu0
        have hu1 : (u.app 1 (sX.deg 0 0 (vert0 sX x))).1 = gPi.one := by
          rw [hu0]; rfl
        have hfd := sX.face_deg_eq (n + 1) 0 x (Nat.zero_le _)
        exact Prod.ext (Prod.ext (by rw [he, hn]) (by rw [he, hu1])) (by rw [hfd])
      | succ j' =>
        simp only [liftFromCocycleApp, nerveDeg]
        have he := edge01_deg_succ sX n j' x (by omega)
        have hfd := sX.face_deg_lt n 0 (j' + 1) x (Nat.zero_lt_succ j') (by omega)
        have hrec := ih j' (by omega) (sX.face n 0 x)
        change sX.face (n + 1) 0 (sX.deg (n + 1) (j' + 1) x) = sX.deg n j' (sX.face n 0 x) at hfd
        exact Prod.ext (by dsimp only; rw [he]) (by dsimp only; rw [hfd]; change liftFromCocycleApp sX BPi u alpha.val (n + 1) (sX.deg n j' (sX.face n 0 x)) = _; exact hrec)

private theorem liftFromCocycle_proj {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
    (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
    (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
    (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi)
    (alpha : Twisted1Cocycle gPi gG rho sX BPi u) :
    ∀ n x, proj.app n ((liftFromCocycle gPi gG rho sX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d u alpha).app n x) = u.app n x := by
  intro n
  induction n with
  | zero => intro x; cases u.app 0 x; rfl
  | succ n ih =>
    intro x
    rw [hproj (n + 1)]
    change ((u.app 1 (edge01 sX x)).1,
        borelProjApp n ((liftFromCocycle gPi gG rho sX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d u alpha).app n (sX.face n 0 x))) =
      u.app (n + 1) x
    rw [← hproj n, ih (sX.face n 0 x), u.comm_face n 0 (Nat.zero_le _) x,
        hBPi_f n 0 (Nat.zero_le _), nerveTuple_edge01_fst gPi sX BPi hBPi_f u n x]
    cases n with
    | zero => cases (u.app 1 x).2; exact (Prod.eta (u.app 1 x)).symm
    | succ _ => exact (Prod.eta (u.app _ x)).symm

private theorem lift_eq_liftFromCocycle {X : Nat → Type} {Pi G : Type}
    (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi)
    (f : SimplicialMap sX LPi) (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
    (alpha : X 1 → G) (halpha : ∀ e : X 1, alpha e = (f.app 1 e).1.1) :
    ∀ n x, f.app n x = liftFromCocycleApp sX BPi u alpha n x := by
  intro n
  induction n with
  | zero => intro x; cases f.app 0 x; rfl
  | succ n ih =>
    intro x
    have hf_fst : (f.app (n + 1) x).1 = (alpha (edge01 sX x), (u.app 1 (edge01 sX x)).1) := by
      have h1 : (f.app 1 (edge01 sX x)).1 = (f.app (n + 1) x).1 :=
        nerveTuple_edge01_fst (semidirectGroup gPi gG rho) sX LPi hLPi_f f n x
      have hu1 : (u.app 1 (edge01 sX x)).1 = (f.app 1 (edge01 sX x)).1.2 := by
        have hpx := hf 1 (edge01 sX x)
        rw [hproj 1] at hpx
        rw [← hpx]; rfl
      rw [← h1, halpha, hu1]
    have hf_snd : (f.app (n + 1) x).2 = f.app n (sX.face n 0 x) := by
      have hc := f.comm_face n 0 (Nat.zero_le _) x
      rw [hLPi_f n 0 (Nat.zero_le _)] at hc
      cases n with
      | zero => cases (f.app 1 x).2; exact hc.symm
      | succ _ => exact hc.symm
    exact Prod.ext hf_fst (by rw [hf_snd, ih (sX.face n 0 x)]; rfl)

private def cylProjMap {X : Nat → Type} (sX : SimplicialSetOn X)
    (cylX : SimplicialSetOn (CylCarrier X))
    (hcyl_f : ∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
      cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2))
    (hcyl_d : ∀ n j, j ≤ n → ∀ p : CylCarrier X n,
      cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2))
    {Pi : Type} (BPi : SimplicialSetOn (NerveTuple Pi)) (u : SimplicialMap sX BPi) :
    SimplicialMap cylX BPi where
  app n p := u.app n p.1
  comm_face n i hi p := by
    rw [hcyl_f n i hi p]
    exact u.comm_face n i hi p.1
  comm_deg n j hj p := by
    rw [hcyl_d n j hj p]
    exact u.comm_deg n j hj p.1

/-! ### Section 5: Main Proof -/

end OMA.P_mo_426847

open OMA.S_mo_426847 OMA.P_mo_426847 in
theorem OMA.solution : type_of% @OMA.S_mo_426847.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro Pi G gPi gG rho
    refine ⟨mkNerveSimplicialSet gPi, mkNerveSimplicialSet (semidirectGroup gPi gG rho),
      mkNerveSimplicialSet (abToGrp gG), borelProjMap gPi gG rho, fiberInclMap gPi gG rho,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro ⟨g, rest⟩
        cases n with
        | zero => cases rest; rfl
        | succ _ => exact congrArg (fun x => (gPi.one, x)) (ih rest)
    · intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro ⟨g, rest⟩
        cases n with
        | zero => cases rest; rfl
        | succ _ => exact congrArg (fun x => ((g, gPi.one), x)) (ih rest)
  -- Part 2
  · intro X Pi G sX gPi gG rho BPi LPi _ _ _ _ proj hproj u
    let P := mkPullbackSimplicialSet sX BPi LPi proj hproj u
    let piP : SimplicialMap P sX := {
      app := fun _ p => p.1.1
      comm_face := fun n i hi p => by
        simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi]
      comm_deg := fun n j hj p => by
        simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj]
    }
    let cylX := mkCylSimplicialSet sX
    let cylP := mkCylSimplicialSet P
    refine ⟨P, piP, cylX, cylP, fun _ _ => rfl, ?_, ?_, ?_, ?_,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro f hf
      refine ⟨{
        app := fun n x => ⟨(x, f.app n x), (hf n x).symm.trans (hproj n (f.app n x))⟩
        comm_face := fun n i hi x => by
          apply pullback_ext
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi]
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi]
            exact f.comm_face n i hi x
        comm_deg := fun n j hj x => by
          apply pullback_ext
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj]
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj]
            exact f.comm_deg n j hj x
      }, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro sec hsec
      refine ⟨{
        app := fun n x => (sec.app n x).1.2
        comm_face := fun n i hi x => by
          have hc := congrArg (fun p => p.1.2) (sec.comm_face n i hi x)
          simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi] at hc
          exact hc
        comm_deg := fun n j hj x => by
          have hc := congrArg (fun p => p.1.2) (sec.comm_deg n j hj x)
          simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj] at hc
          exact hc
      }, fun n x => by
        rw [hproj n]
        have hx : (sec.app n x).1.1 = x := hsec n x
        have hp := (sec.app n x).2
        rw [hx] at hp
        exact hp.symm, fun _ _ => rfl⟩
    · intro f f' _ _ H hH0 hH1 hHu
      refine ⟨{
        app := fun n p => ⟨(p.1, H.app n p), (hHu n p.1 p.2).symm.trans (hproj n (H.app n p))⟩
        comm_face := fun n i hi p => by
          apply pullback_ext
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi]; rfl
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi]
            exact H.comm_face n i hi p
        comm_deg := fun n j hj p => by
          apply pullback_ext
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj]; rfl
          · simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj]
            exact H.comm_deg n j hj p
      }, fun _ _ => rfl,
        fun n x => congrArg (fun t => t) (hH0 n x),
        fun n x => congrArg (fun t => t) (hH1 n x)⟩
    · intro sec sec' Hs hHsp hHs0 hHs1
      refine ⟨{
        app := fun n p => (Hs.app n p).1.2
        comm_face := fun n i hi p => by
          have hc := congrArg (fun q => q.1.2) (Hs.comm_face n i hi p)
          simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hi] at hc
          exact hc
        comm_deg := fun n j hj p => by
          have hc := congrArg (fun q => q.1.2) (Hs.comm_deg n j hj p)
          simp only [P, mkPullbackSimplicialSet, Nat.min_eq_left hj] at hc
          exact hc
      }, fun n x => congrArg (fun q => q.1.2) (hHs0 n x),
        fun n x => congrArg (fun q => q.1.2) (hHs1 n x),
        fun n x s => by
          have hps := (Hs.app n (x, s)).2
          have hpi : (Hs.app n (x, s)).1.1 = x := hHsp n (x, s)
          rw [hproj n, ← hps, hpi]⟩
  -- Part 3
  · intro X Pi G sX gPi gG rho BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d proj hproj u
    refine ⟨?_, ?_, ?_⟩
    · intro f hf
      refine ⟨{
        val := fun e => (f.app 1 e).1.1
        norm := fun v => by
          rw [f.comm_deg 0 0 (Nat.le_refl 0) v, hLPi_d 0 0 (Nat.le_refl 0)]
          rfl
        cocycle := fun s => by
          have hc1 := f.comm_face 1 1 (by omega) s
          have hc2 := f.comm_face 1 2 (by omega) s
          have hc0 := f.comm_face 1 0 (by omega) s
          rw [hLPi_f 1 1 (by omega)] at hc1
          rw [hLPi_f 1 2 (by omega)] at hc2
          rw [hLPi_f 1 0 (by omega)] at hc0
          rcases hfs : f.app 2 s with ⟨⟨g0, p0⟩, ⟨g1, p1⟩, rest⟩
          have hp0 : (u.app 1 (sX.face 1 2 s)).1 = p0 := by
            have hu := hf 1 (sX.face 1 2 s)
            rw [hproj 1, hc2, hfs] at hu
            exact congrArg Prod.fst hu.symm
          rw [hc1, hc2, hc0, hfs, hp0]
          rfl
      }, fun _ => rfl⟩
    · intro alpha
      refine ⟨liftFromCocycle gPi gG rho sX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d u alpha,
        liftFromCocycle_proj gPi gG rho sX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d proj hproj u alpha,
        fun _ => rfl⟩
    · intro f f' hf hf' cylX hcyl_f hcyl_d
      constructor
      · intro ⟨H, hH0, hH1, hHu⟩
        refine ⟨fun v => (H.app 1 (sX.deg 0 0 v, ⟨1, by omega⟩)).1.1, ?_⟩
        intro e
        let s_lo : CylCarrier X 2 := (sX.deg 1 1 e, ⟨2, by omega⟩)
        let s_hi : CylCarrier X 2 := (sX.deg 1 0 e, ⟨1, by omega⟩)
        have h_lo_d2 : cylX.face 1 2 s_lo = cylIncl0 1 e := by
          rw [hcyl_f 1 2 (by omega) s_lo]
          apply Prod.ext
          · exact sX.face_deg_succ 1 1 e (Nat.le_refl 1)
          · apply delta1Simplex_ext; simp [s_lo, delta1Face, cylIncl0]
        have h_lo_d0 : cylX.face 1 0 s_lo = (sX.deg 0 0 (sX.face 0 0 e), ⟨1, by omega⟩) := by
          rw [hcyl_f 1 0 (by omega) s_lo]
          apply Prod.ext
          · have hfd := sX.face_deg_lt 0 0 1 e (Nat.zero_lt_succ 0) (Nat.le_refl 1)
            exact hfd
          · apply delta1Simplex_ext; simp [s_lo, delta1Face]
        have h_lo_d1 : cylX.face 1 1 s_lo = (e, ⟨1, by omega⟩) := by
          rw [hcyl_f 1 1 (by omega) s_lo]
          apply Prod.ext
          · exact sX.face_deg_eq 1 1 e (Nat.le_refl 1)
          · apply delta1Simplex_ext; simp [s_lo, delta1Face]
        have h_hi_d0 : cylX.face 1 0 s_hi = cylIncl1 1 e := by
          rw [hcyl_f 1 0 (by omega) s_hi]
          apply Prod.ext
          · exact sX.face_deg_eq 1 0 e (Nat.zero_le 1)
          · apply delta1Simplex_ext; simp [s_hi, delta1Face, cylIncl1]
        have h_hi_d1 : cylX.face 1 1 s_hi = (e, ⟨1, by omega⟩) := by
          rw [hcyl_f 1 1 (by omega) s_hi]
          apply Prod.ext
          · exact sX.face_deg_succ 1 0 e (Nat.zero_le 1)
          · apply delta1Simplex_ext; simp [s_hi, delta1Face]
        have h_hi_d2 : cylX.face 1 2 s_hi = (sX.deg 0 0 (sX.face 0 1 e), ⟨1, by omega⟩) := by
          rw [hcyl_f 1 2 (by omega) s_hi]
          apply Prod.ext
          · have hfg := sX.face_deg_gt 0 2 0 e (by omega) (Nat.le_refl 2)
            exact hfg
          · apply delta1Simplex_ext; simp [s_hi, delta1Face]
        -- Extract cocycle equations on s_lo and s_hi
        have hcoc_lo : (H.app 1 (e, ⟨1, by omega⟩)).1.1 =
            gG.add ((f.app 1 e).1.1)
              (rho.act (u.app 1 e).1 (H.app 1 (sX.deg 0 0 (sX.face 0 0 e), ⟨1, by omega⟩)).1.1) := by
          have hc1 := H.comm_face 1 1 (by omega) s_lo
          have hc2 := H.comm_face 1 2 (by omega) s_lo
          have hc0 := H.comm_face 1 0 (by omega) s_lo
          rw [hLPi_f 1 1 (by omega)] at hc1
          rw [hLPi_f 1 2 (by omega), h_lo_d2, hH0 1 e] at hc2
          rw [hLPi_f 1 0 (by omega), h_lo_d0] at hc0
          rw [h_lo_d1] at hc1
          rcases hHs : H.app 2 s_lo with ⟨⟨g0, p0⟩, ⟨g1, p1⟩, rest⟩
          rw [hHs] at hc1 hc2 hc0
          have hp0 : (u.app 1 e).1 = p0 := by
            have hu := hf 1 e
            rw [hproj 1, hc2] at hu
            exact congrArg Prod.fst hu.symm
          have h1 : (H.app 1 (e, ⟨1, by omega⟩)).1.1 = gG.add g0 (rho.act p0 g1) := by
            rw [hc1]; rfl
          have h2 : (f.app 1 e).1.1 = g0 := by rw [hc2]; rfl
          have h3 : (H.app 1 (sX.deg 0 0 (sX.face 0 0 e), ⟨1, by omega⟩)).1.1 = g1 := by
            rw [hc0]; rfl
          rw [h1, h2, h3, hp0]
        have hcoc_hi : (H.app 1 (e, ⟨1, by omega⟩)).1.1 =
            gG.add ((H.app 1 (sX.deg 0 0 (sX.face 0 1 e), ⟨1, by omega⟩)).1.1)
              ((f'.app 1 e).1.1) := by
          have hc1 := H.comm_face 1 1 (by omega) s_hi
          have hc2 := H.comm_face 1 2 (by omega) s_hi
          have hc0 := H.comm_face 1 0 (by omega) s_hi
          rw [hLPi_f 1 1 (by omega), h_hi_d1] at hc1
          rw [hLPi_f 1 2 (by omega), h_hi_d2] at hc2
          rw [hLPi_f 1 0 (by omega), h_hi_d0, hH1 1 e] at hc0
          rcases hHs : H.app 2 s_hi with ⟨⟨g0, p0⟩, ⟨g1, p1⟩, rest⟩
          rw [hHs] at hc1 hc2 hc0
          have hp0 : p0 = gPi.one := by
            have hu := hHu 1 (sX.deg 0 0 (sX.face 0 1 e)) ⟨1, by omega⟩
            rw [hproj 1, hc2] at hu
            have hu_d0 := u.comm_deg 0 0 (Nat.zero_le 0) (sX.face 0 1 e)
            rw [hBPi_d 0 0 (Nat.zero_le 0)] at hu_d0
            have hu1 : (u.app 1 (sX.deg 0 0 (sX.face 0 1 e))).1 = gPi.one := by
              rw [hu_d0]; rfl
            exact (congrArg Prod.fst hu).trans hu1
          have h1 : (H.app 1 (e, ⟨1, by omega⟩)).1.1 = gG.add g0 (rho.act p0 g1) := by
            rw [hc1]; rfl
          have h2 : (H.app 1 (sX.deg 0 0 (sX.face 0 1 e), ⟨1, by omega⟩)).1.1 = g0 := by
            rw [hc2]; rfl
          have h3 : (f'.app 1 e).1.1 = g1 := by rw [hc0]; rfl
          rw [h1, h2, h3, hp0, rho.act_one]
        have heq := hcoc_hi.symm.trans hcoc_lo
        rw [gG.add_comm ((H.app 1 (sX.deg 0 0 (sX.face 0 1 e), ⟨1, by omega⟩)).1.1) ((f'.app 1 e).1.1)] at heq
        have heq2 : gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
            gG.add (rho.act (u.app 1 e).1 (H.app 1 (sX.deg 0 0 (sX.face 0 0 e), ⟨1, by omega⟩)).1.1)
              (gG.neg (H.app 1 (sX.deg 0 0 (sX.face 0 1 e), ⟨1, by omega⟩)).1.1) := by
          exact ab_swap_diff gG _ _ _ _ heq
        exact heq2
      · intro ⟨b, hb⟩
        let uCyl := cylProjMap sX cylX hcyl_f hcyl_d BPi u
        let alphaH_val : CylCarrier X 1 → G := fun p =>
          if p.2.1 = 2 then (f.app 1 p.1).1.1
          else if p.2.1 = 0 then (f'.app 1 p.1).1.1
          else gG.add ((f.app 1 p.1).1.1) (rho.act (u.app 1 p.1).1 (b (sX.face 0 0 p.1)))
        have hf_coc : ∀ s : X 2, (f.app 1 (sX.face 1 1 s)).1.1 =
            gG.add ((f.app 1 (sX.face 1 2 s)).1.1)
              (rho.act (u.app 1 (sX.face 1 2 s)).1 ((f.app 1 (sX.face 1 0 s)).1.1)) := by
          intro s
          have hc1 := f.comm_face 1 1 (by omega) s
          have hc2 := f.comm_face 1 2 (by omega) s
          have hc0 := f.comm_face 1 0 (by omega) s
          rw [hLPi_f 1 1 (by omega)] at hc1
          rw [hLPi_f 1 2 (by omega)] at hc2
          rw [hLPi_f 1 0 (by omega)] at hc0
          rcases hfs : f.app 2 s with ⟨⟨g0, p0⟩, ⟨g1, p1⟩, rest⟩
          have hp0 : (u.app 1 (sX.face 1 2 s)).1 = p0 := by
            have hu := hf 1 (sX.face 1 2 s)
            rw [hproj 1, hc2, hfs] at hu
            exact congrArg Prod.fst hu.symm
          rw [hc1, hc2, hc0, hfs, hp0]; rfl
        have hf'_coc : ∀ s : X 2, (f'.app 1 (sX.face 1 1 s)).1.1 =
            gG.add ((f'.app 1 (sX.face 1 2 s)).1.1)
              (rho.act (u.app 1 (sX.face 1 2 s)).1 ((f'.app 1 (sX.face 1 0 s)).1.1)) := by
          intro s
          have hc1 := f'.comm_face 1 1 (by omega) s
          have hc2 := f'.comm_face 1 2 (by omega) s
          have hc0 := f'.comm_face 1 0 (by omega) s
          rw [hLPi_f 1 1 (by omega)] at hc1
          rw [hLPi_f 1 2 (by omega)] at hc2
          rw [hLPi_f 1 0 (by omega)] at hc0
          rcases hfs : f'.app 2 s with ⟨⟨g0, p0⟩, ⟨g1, p1⟩, rest⟩
          have hp0 : (u.app 1 (sX.face 1 2 s)).1 = p0 := by
            have hu := hf' 1 (sX.face 1 2 s)
            rw [hproj 1, hc2, hfs] at hu
            exact congrArg Prod.fst hu.symm
          rw [hc1, hc2, hc0, hfs, hp0]; rfl
        let alphaH : Twisted1Cocycle gPi gG rho cylX BPi uCyl := {
          val := alphaH_val
          norm := fun p => by
            rw [hcyl_d 0 0 (Nat.le_refl 0) p]
            rcases p with ⟨v, ⟨k, hk⟩⟩
            have hk_cases : k = 0 ∨ k = 1 := by omega
            rcases hk_cases with rfl | rfl
            · have hd : (delta1Deg 0 0 ⟨0, hk⟩).1 = 0 := rfl
              simp only [alphaH_val, hd]
              rw [f'.comm_deg 0 0 (Nat.le_refl 0) v, hLPi_d 0 0 (Nat.le_refl 0)]; rfl
            · have hd : (delta1Deg 0 0 ⟨1, hk⟩).1 = 2 := rfl
              simp only [alphaH_val, hd]
              rw [f.comm_deg 0 0 (Nat.le_refl 0) v, hLPi_d 0 0 (Nat.le_refl 0)]; rfl
          cocycle := fun p => by
            rw [hcyl_f 1 1 (by omega) p, hcyl_f 1 2 (by omega) p, hcyl_f 1 0 (by omega) p]
            rcases p with ⟨s, ⟨k, hk⟩⟩
            have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases hk_cases with rfl | rfl | rfl | rfl
            · -- k = 0: all faces have 0
              have hd1 : (delta1Face 1 1 ⟨0, hk⟩).1 = 0 := rfl
              have hd2 : (delta1Face 1 2 ⟨0, hk⟩).1 = 0 := rfl
              have hd0 : (delta1Face 1 0 ⟨0, hk⟩).1 = 0 := rfl
              simp [alphaH_val, hd1, hd2, hd0, uCyl, cylProjMap]
              exact hf'_coc s
            · -- k = 1: d1 -> 1, d2 -> 1, d0 -> 0
              have hd1 : (delta1Face 1 1 ⟨1, hk⟩).1 = 1 := rfl
              have hd2 : (delta1Face 1 2 ⟨1, hk⟩).1 = 1 := rfl
              have hd0 : (delta1Face 1 0 ⟨1, hk⟩).1 = 0 := rfl
              simp [alphaH_val, hd1, hd2, hd0, uCyl, cylProjMap]
              have h_alt : ∀ e : X 1,
                  gG.add ((f.app 1 e).1.1) (rho.act (u.app 1 e).1 (b (sX.face 0 0 e))) =
                    gG.add (b (sX.face 0 1 e)) ((f'.app 1 e).1.1) := by
                intro e
                have hbe := hb e
                dsimp only [twisted1Coboundary] at hbe
                have h1 := (ab_sub_eq_iff gG ((f'.app 1 e).1.1) ((f.app 1 e).1.1) _).mp hbe
                have h2 := congrArg (fun z => gG.add z (b (sX.face 0 1 e))) h1
                rw [gG.add_assoc (f.app 1 e).1.1,
                    gG.add_assoc _ (gG.neg (b (sX.face 0 1 e))) (b (sX.face 0 1 e)),
                    gG.neg_add, gG.add_zero] at h2
                rw [gG.add_comm ((f'.app 1 e).1.1) (b (sX.face 0 1 e))] at h2
                exact h2.symm
              rw [h_alt (sX.face 1 1 s), h_alt (sX.face 1 2 s)]
              have hff01 := sX.face_face 0 1 1 s (Nat.le_refl 1) (Nat.le_refl 1)
              rw [hff01, gG.add_assoc, hf'_coc s]
            · -- k = 2: d1 -> 1, d2 -> 2, d0 -> 1
              have hd1 : (delta1Face 1 1 ⟨2, hk⟩).1 = 1 := rfl
              have hd2 : (delta1Face 1 2 ⟨2, hk⟩).1 = 2 := rfl
              have hd0 : (delta1Face 1 0 ⟨2, hk⟩).1 = 1 := rfl
              simp [alphaH_val, hd1, hd2, hd0, uCyl, cylProjMap]
              have hff00 := sX.face_face 0 0 0 s (Nat.le_refl 0) (Nat.zero_le 1)
              have hu_mul : (u.app 1 (sX.face 1 1 s)).1 =
                  gPi.mul (u.app 1 (sX.face 1 2 s)).1 (u.app 1 (sX.face 1 0 s)).1 := by
                have hc1 := u.comm_face 1 1 (by omega) s
                have hc2 := u.comm_face 1 2 (by omega) s
                have hc0 := u.comm_face 1 0 (by omega) s
                rw [hBPi_f 1 1 (by omega)] at hc1
                rw [hBPi_f 1 2 (by omega)] at hc2
                rw [hBPi_f 1 0 (by omega)] at hc0
                rw [hc1, hc2, hc0]
                rcases u.app 2 s with ⟨p0, p1, rest⟩
                rfl
              rw [hff00, hu_mul, rho.act_add, rho.act_mul, ← gG.add_assoc, hf_coc s]
            · -- k = 3: all faces have 2
              have hd1 : (delta1Face 1 1 ⟨3, hk⟩).1 = 2 := rfl
              have hd2 : (delta1Face 1 2 ⟨3, hk⟩).1 = 2 := rfl
              have hd0 : (delta1Face 1 0 ⟨3, hk⟩).1 = 2 := rfl
              simp [alphaH_val, hd1, hd2, hd0, uCyl, cylProjMap]
              exact hf_coc s
        }
        let H := liftFromCocycle gPi gG rho cylX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d uCyl alphaH
        refine ⟨H, ?_, ?_, ?_⟩
        · intro n x
          have h_edge0 : ∀ (m : Nat) (y : X (m + 1)),
              edge01 cylX (cylIncl0 (m + 1) y) = cylIncl0 1 (edge01 sX y) := by
            intro m
            induction m with
            | zero => intro y; rfl
            | succ m ihm =>
              intro y
              change edge01 cylX (cylX.face (m + 1) (m + 2) (cylIncl0 (m + 2) y)) =
                cylIncl0 1 (edge01 sX (sX.face (m + 1) (m + 2) y))
              rw [hcyl_f (m + 1) (m + 2) (Nat.le_refl _)]
              dsimp only [cylIncl0]
              have hd : delta1Face (m + 1) (m + 2) ⟨m + 2 + 1, Nat.le_refl _⟩ =
                  ⟨m + 1 + 1, Nat.le_refl _⟩ := by
                apply delta1Simplex_ext; dsimp only [delta1Face]; by_cases h : m + 2 < m + 2 + 1 <;> simp [h]
              rw [hd]
              exact ihm (sX.face (m + 1) (m + 2) y)
          have h_app : ∀ (m : Nat) (y : X m),
              H.app m (cylIncl0 m y) = liftFromCocycleApp sX BPi u (fun e => (f.app 1 e).1.1) m y := by
            intro m
            induction m with
            | zero => intro y; rfl
            | succ m ihm =>
              intro y
              change ((alphaH.val (edge01 cylX (cylIncl0 (m + 1) y)),
                  (uCyl.app 1 (edge01 cylX (cylIncl0 (m + 1) y))).1),
                  H.app m (cylX.face m 0 (cylIncl0 (m + 1) y))) =
                (( (f.app 1 (edge01 sX y)).1.1, (u.app 1 (edge01 sX y)).1),
                  liftFromCocycleApp sX BPi u (fun e => (f.app 1 e).1.1) m (sX.face m 0 y))
              have he := h_edge0 m y
              have hd0 : cylX.face m 0 (cylIncl0 (m + 1) y) = cylIncl0 m (sX.face m 0 y) := by
                rw [hcyl_f m 0 (Nat.zero_le _)]
                apply Prod.ext rfl
                apply delta1Simplex_ext; rfl
              rw [he, hd0, ihm (sX.face m 0 y)]
              have ha_val : alphaH.val (edge01 sX y, ⟨1 + 1, Nat.le_refl _⟩) =
                  (f.app 1 (edge01 sX y)).1.1 := by
                change alphaH_val (edge01 sX y, ⟨1 + 1, Nat.le_refl _⟩) = _
                simp [alphaH_val]
              change ((alphaH.val (edge01 sX y, ⟨1 + 1, Nat.le_refl _⟩), _), _) = _
              rw [ha_val]; rfl
          rw [h_app n x, ← lift_eq_liftFromCocycle gPi gG rho sX BPi LPi hLPi_f proj hproj u f hf _ (fun _ => rfl) n x]
        · intro n x
          have h_edge1 : ∀ (m : Nat) (y : X (m + 1)),
              edge01 cylX (cylIncl1 (m + 1) y) = cylIncl1 1 (edge01 sX y) := by
            intro m
            induction m with
            | zero => intro y; rfl
            | succ m ihm =>
              intro y
              change edge01 cylX (cylX.face (m + 1) (m + 2) (cylIncl1 (m + 2) y)) =
                cylIncl1 1 (edge01 sX (sX.face (m + 1) (m + 2) y))
              rw [hcyl_f (m + 1) (m + 2) (Nat.le_refl _)]
              dsimp only [cylIncl1]
              have hd : delta1Face (m + 1) (m + 2) ⟨0, Nat.zero_le _⟩ =
                  ⟨0, Nat.zero_le _⟩ := by
                apply delta1Simplex_ext; dsimp only [delta1Face]; by_cases h : m + 2 < 0 <;> simp [h]
              rw [hd]
              exact ihm (sX.face (m + 1) (m + 2) y)
          have h_app : ∀ (m : Nat) (y : X m),
              H.app m (cylIncl1 m y) = liftFromCocycleApp sX BPi u (fun e => (f'.app 1 e).1.1) m y := by
            intro m
            induction m with
            | zero => intro y; rfl
            | succ m ihm =>
              intro y
              change ((alphaH.val (edge01 cylX (cylIncl1 (m + 1) y)),
                  (uCyl.app 1 (edge01 cylX (cylIncl1 (m + 1) y))).1),
                  H.app m (cylX.face m 0 (cylIncl1 (m + 1) y))) =
                (((f'.app 1 (edge01 sX y)).1.1, (u.app 1 (edge01 sX y)).1),
                  liftFromCocycleApp sX BPi u (fun e => (f'.app 1 e).1.1) m (sX.face m 0 y))
              have he := h_edge1 m y
              have hd0 : cylX.face m 0 (cylIncl1 (m + 1) y) = cylIncl1 m (sX.face m 0 y) := by
                rw [hcyl_f m 0 (Nat.zero_le _)]
                apply Prod.ext rfl
                apply delta1Simplex_ext; rfl
              rw [he, hd0, ihm (sX.face m 0 y)]
              have ha_val : alphaH.val (edge01 sX y, ⟨0, Nat.zero_le _⟩) =
                  (f'.app 1 (edge01 sX y)).1.1 := by
                change alphaH_val (edge01 sX y, ⟨0, Nat.zero_le _⟩) = _
                simp [alphaH_val]
              change ((alphaH.val (edge01 sX y, ⟨0, Nat.zero_le _⟩), _), _) = _
              rw [ha_val]; rfl
          rw [h_app n x, ← lift_eq_liftFromCocycle gPi gG rho sX BPi LPi hLPi_f proj hproj u f' hf' _ (fun _ => rfl) n x]
        · intro n x s
          exact liftFromCocycle_proj gPi gG rho cylX BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d proj hproj uCyl alphaH n (x, s)
  -- Part 4
  · intro X Pi G sX gPi gG rho BPi hBPi_f hBPi_d u alpha
    refine ⟨?_, ?_, ?_⟩
    · intro v g
      simp only [twistedBundleTransition, alpha.norm v]
      have hu0 := u.comm_deg 0 0 (Nat.le_refl 0) v
      rw [hBPi_d 0 0 (Nat.le_refl 0)] at hu0
      have hu1 : (u.app 1 (sX.deg 0 0 v)).1 = gPi.one := by rw [hu0]; rfl
      rw [hu1, rho.act_one, gG.zero_add]
    · intro s g
      simp only [twistedBundleTransition]
      have hu_mul : (u.app 1 (sX.face 1 1 s)).1 =
          gPi.mul (u.app 1 (sX.face 1 2 s)).1 (u.app 1 (sX.face 1 0 s)).1 := by
        have hc1 := u.comm_face 1 1 (by omega) s
        have hc2 := u.comm_face 1 2 (by omega) s
        have hc0 := u.comm_face 1 0 (by omega) s
        rw [hBPi_f 1 1 (by omega)] at hc1
        rw [hBPi_f 1 2 (by omega)] at hc2
        rw [hBPi_f 1 0 (by omega)] at hc0
        rw [hc1, hc2, hc0]
        rcases u.app 2 s with ⟨p0, p1, rest⟩
        rfl
      rw [rho.act_add, ← gG.add_assoc, ← alpha.cocycle s, hu_mul, rho.act_mul]
    · intro b alpha' hdiff e g
      simp only [twistedBundleTransition]
      have h1 := (ab_sub_eq_iff gG (alpha' e) (alpha.val e) _).mp (hdiff e)
      rw [h1, rho.act_add, act_neg gPi gG rho]
      exact ab_gauge_id gG _ _ _ _
  -- Part 5
  · let BZ2 := mkNerveSimplicialSet z2Grp
    let idBZ2 : SimplicialMap BZ2 BZ2 := {
      app := fun _ t => t
      comm_face := fun _ _ _ _ => rfl
      comm_deg := fun _ _ _ _ => rfl
    }
    let tc : Twisted1Cocycle z2Grp z4Ab z2NegAction BZ2 BZ2 idBZ2 := {
      val := witnessTwistedCocycle
      norm := fun _ => rfl
      cocycle := fun s => by
        rcases s with ⟨p0, p1, rest⟩
        cases rest
        cases p0 <;> cases p1 <;> decide
    }
    refine ⟨BZ2, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, idBZ2, fun _ _ => rfl, tc, fun _ => rfl, ?_⟩
    intro b
    refine ⟨(true, ()), ?_⟩
    intro h
    have hb : (1 : Fin 4) = z4Ab.add (z2NegAction.act true (b ())) (z4Ab.neg (b ())) := h
    rcases hb_val : b () with ⟨k, hk⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl <;>
      (simp [hb_val, z2NegAction, z4Ab] at hb; try cases Fin.ext_iff.mp hb)

