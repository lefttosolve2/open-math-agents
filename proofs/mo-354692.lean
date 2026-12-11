import OMAStatements.S_mo_354692

open OMA.S_mo_354692

namespace OMA.P_mo_354692

/-! ### Basic Abelian Group & Sign Helpers -/

private theorem add_right_neg (A : AbGrp) (a : A.carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [A.add_zero] at h
  exact h

private theorem neg_neg (A : AbGrp) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.add (A.neg (A.neg a)) (A.neg a)) a = a := by
    rw [A.add_left_neg, A.zero_add]
  rw [A.add_assoc, A.add_left_neg, A.add_zero] at h1
  exact h1

private theorem neg_add (A : AbGrp) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) =
      A.add (A.neg a) (A.neg b) := by
    rw [A.add_left_neg, A.zero_add]
  rw [A.add_assoc] at h1
  have h2 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a), A.add_assoc,
      add_right_neg, A.add_zero, add_right_neg]
  rw [h2, A.add_zero] at h1
  exact h1

private theorem eq_of_add_neg_eq_zero (A : AbGrp) {a b : A.carrier}
    (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h1 := congrArg (fun w => A.add w b) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h0 := f.map_add A.zero A.zero
  rw [A.add_zero] at h0
  have h1 := congrArg (B.add (B.neg (f.toFun A.zero))) h0
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at h1
  exact h1.symm

private theorem map_neg {A B : AbGrp} (f : AbHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  have h0 : B.add (f.toFun (A.neg a)) (f.toFun a) = B.zero := by
    rw [← f.map_add, A.add_left_neg, map_zero]
  have h1 := congrArg (fun w => B.add w (B.neg (f.toFun a))) h0
  rw [B.add_assoc, add_right_neg, B.add_zero, B.zero_add] at h1
  exact h1

private def sgn (A : AbGrp) (n : Nat) (x : A.carrier) : A.carrier :=
  if n % 2 = 0 then x else A.neg x

private theorem sgn_zero (A : AbGrp) (n : Nat) : sgn A n A.zero = A.zero := by
  unfold sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, neg_zero]

private theorem sgn_add (A : AbGrp) (n : Nat) (a b : A.carrier) :
    sgn A n (A.add a b) = A.add (sgn A n a) (sgn A n b) := by
  unfold sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, neg_add]

private theorem sgn_neg (A : AbGrp) (n : Nat) (a : A.carrier) :
    sgn A n (A.neg a) = A.neg (sgn A n a) := by
  unfold sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h]

private theorem sgn_succ (A : AbGrp) (n : Nat) (a : A.carrier) :
    sgn A (n + 1) a = A.neg (sgn A n a) := by
  unfold sgn
  have hmod : (n + 1) % 2 = (n % 2 + 1) % 2 := Nat.add_mod n 1 2
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [hmod, hn]
  · simp [hmod, hn, neg_neg]

private theorem sgn_sgn (A : AbGrp) (m n : Nat) (a : A.carrier) :
    sgn A m (sgn A n a) = sgn A (m + n) a := by
  unfold sgn
  have hmod : (m + n) % 2 = (m % 2 + n % 2) % 2 := Nat.add_mod m n 2
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
  simp [hmod, hm, hn, neg_neg]

private theorem sgn_mod_congr (A : AbGrp) {m n : Nat} (h : m % 2 = n % 2) (a : A.carrier) :
    sgn A m a = sgn A n a := by
  unfold sgn
  rw [h]

private theorem map_sgn {A B : AbGrp} (f : AbHom A B) (n : Nat) (a : A.carrier) :
    f.toFun (sgn A n a) = sgn B n (f.toFun a) := by
  unfold sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, map_neg]

private theorem signHom_apply {A B : AbGrp} (n : Nat) (f : AbHom A B) (x : A.carrier) :
    (signHom n f).toFun x = sgn B n (f.toFun x) := by
  unfold signHom sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, abNeg]

private theorem sgn_mul_add_right (A : AbGrp) (a b c : Nat) (x : A.carrier) :
    sgn A (a * (b + c)) x = sgn A (a * b + a * c) x := by
  rw [Nat.mul_add]

private theorem sgn_add_comm (A : AbGrp) (a b : Nat) (x : A.carrier) :
    sgn A (a + b) x = sgn A (b + a) x := by
  rw [Nat.add_comm]

/-! ### Finite Sum Helpers in an Abelian Group -/

private def grpSum (A : AbGrp) : (N : Nat) → (Nat → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (grpSum A n f) (f n)

private theorem grpSum_congr (A : AbGrp) (N : Nat) {f g : Nat → A.carrier}
    (h : ∀ j, j < N → f j = g j) : grpSum A N f = grpSum A N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show A.add (grpSum A n f) (f n) = A.add (grpSum A n g) (g n)
    rw [ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self n))), h n (Nat.lt_succ_self n)]

private theorem grpSum_zero (A : AbGrp) (N : Nat) :
    grpSum A N (fun _ => A.zero) = A.zero := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show A.add (grpSum A n (fun _ => A.zero)) A.zero = A.zero
    rw [ih, A.add_zero]

private theorem grpSum_add (A : AbGrp) (N : Nat) (f g : Nat → A.carrier) :
    grpSum A N (fun j => A.add (f j) (g j)) = A.add (grpSum A N f) (grpSum A N g) := by
  induction N with
  | zero => exact (A.add_zero A.zero).symm
  | succ n ih =>
    show A.add (grpSum A n (fun j => A.add (f j) (g j))) (A.add (f n) (g n)) =
      A.add (A.add (grpSum A n f) (f n)) (A.add (grpSum A n g) (g n))
    rw [ih, A.add_assoc, ← A.add_assoc (grpSum A n g) (f n),
      A.add_comm (grpSum A n g) (f n), A.add_assoc, ← A.add_assoc]

private theorem grpSum_neg (A : AbGrp) (N : Nat) (f : Nat → A.carrier) :
    grpSum A N (fun j => A.neg (f j)) = A.neg (grpSum A N f) := by
  induction N with
  | zero => exact (neg_zero A).symm
  | succ n ih =>
    show A.add (grpSum A n (fun j => A.neg (f j))) (A.neg (f n)) =
      A.neg (A.add (grpSum A n f) (f n))
    rw [ih, neg_add]

private theorem grpSum_sgn (A : AbGrp) (N k : Nat) (f : Nat → A.carrier) :
    grpSum A N (fun j => sgn A k (f j)) = sgn A k (grpSum A N f) := by
  unfold sgn
  by_cases h : k % 2 = 0
  · simp [h]
  · simp [h, grpSum_neg]

private theorem map_grpSum {A B : AbGrp} (φ : AbHom A B) (N : Nat) (f : Nat → A.carrier) :
    φ.toFun (grpSum A N f) = grpSum B N (fun j => φ.toFun (f j)) := by
  induction N with
  | zero => exact map_zero φ
  | succ n ih =>
    show φ.toFun (A.add (grpSum A n f) (f n)) = B.add (grpSum B n (fun j => φ.toFun (f j))) (φ.toFun (f n))
    rw [φ.map_add, ih]

private theorem grpSum_split (A : AbGrp) (m n : Nat) (f : Nat → A.carrier) :
    grpSum A (m + n) f = A.add (grpSum A m f) (grpSum A n (fun j => f (m + j))) := by
  induction n with
  | zero => exact (A.add_zero _).symm
  | succ k ih =>
    show A.add (grpSum A (m + k) f) (f (m + k)) =
      A.add (grpSum A m f) (A.add (grpSum A k (fun j => f (m + j))) (f (m + k)))
    rw [ih, A.add_assoc]

private theorem grpSum_succ_front (A : AbGrp) (n : Nat) (f : Nat → A.carrier) :
    grpSum A (n + 1) f = A.add (f 0) (grpSum A n (fun j => f (j + 1))) := by
  have h1 := grpSum_split A 1 n f
  rw [Nat.add_comm 1 n] at h1
  rw [h1]
  show A.add (A.add A.zero (f 0)) (grpSum A n (fun j => f (1 + j))) =
    A.add (f 0) (grpSum A n (fun j => f (j + 1)))
  rw [A.zero_add]
  congr 1
  exact grpSum_congr A n (fun j _ => by rw [Nat.add_comm 1 j])

private theorem grpSum_double_antisym (A : AbGrp) (N : Nat) (T : Nat → Nat → A.carrier)
    (hAnti : ∀ r s, r < N + 1 → s < r → T r s = A.neg (T s (r - 1))) :
    grpSum A (N + 1) (fun r => grpSum A N (fun s => T r s)) = A.zero := by
  induction N with
  | zero =>
    show A.add A.zero A.zero = A.zero
    exact A.add_zero A.zero
  | succ n ih =>
    show A.add
        (grpSum A (n + 1) (fun r => A.add (grpSum A n (fun s => T r s)) (T r n)))
        (grpSum A (n + 1) (fun s => T (n + 1) s)) = A.zero
    rw [grpSum_add]
    have hIH : grpSum A (n + 1) (fun r => grpSum A n (fun s => T r s)) = A.zero :=
      ih (fun r s hr hs => hAnti r s (Nat.lt_trans hr (Nat.lt_succ_self (n + 1))) hs)
    rw [hIH, A.zero_add]
    have hLast : grpSum A (n + 1) (fun s => T (n + 1) s) =
        A.neg (grpSum A (n + 1) (fun s => T s n)) := by
      rw [← grpSum_neg]
      exact grpSum_congr A (n + 1) (fun s hs => hAnti (n + 1) s (Nat.lt_succ_self (n + 1)) hs)
    rw [hLast, add_right_neg]

/-! ### Part 1: Hom-Complex Differential, Leibniz Rule, Associativity & Shift Identification -/

private theorem cast_abHom_apply {A : AbGrp} {F : Nat → AbGrp} {a b : Nat}
    (h : a = b) (f : AbHom A (F a)) (x : A.carrier) :
    (h ▸ f : AbHom A (F b)).toFun x = (h ▸ f.toFun x : (F b).carrier) := by
  cases h; rfl

private theorem cast_abHom_add {F : Nat → AbGrp} {a b : Nat}
    (h : a = b) (x y : (F a).carrier) :
    (h ▸ ((F a).add x y) : (F b).carrier) = (F b).add (h ▸ x) (h ▸ y) := by
  cases h; rfl

private theorem cast_abHom_neg {F : Nat → AbGrp} {a b : Nat}
    (h : a = b) (x : (F a).carrier) :
    (h ▸ ((F a).neg x) : (F b).carrier) = (F b).neg (h ▸ x) := by
  cases h; rfl

private theorem cast_abHom_sgn {F : Nat → AbGrp} {a b : Nat}
    (h : a = b) (k : Nat) (x : (F a).carrier) :
    (h ▸ (sgn (F a) k x) : (F b).carrier) = sgn (F b) k (h ▸ x) := by
  cases h; rfl

private theorem cast_abHom_zero {F : Nat → AbGrp} {a b : Nat} (h : a = b) :
    (h ▸ (F a).zero : (F b).carrier) = (F b).zero := by
  cases h; rfl

private theorem cast_d_apply (F : CochainComplex) {a b : Nat} (h : a = b) (x : (F.obj a).carrier) :
    ((F.d b).toFun (h ▸ x)) = (congrArg (· + 1) h ▸ (F.d a).toFun x : (F.obj (b + 1)).carrier) := by
  cases h; rfl

private theorem cast_trans {F : Nat → AbGrp} {a b c : Nat} (h1 : a = b) (h2 : b = c)
    (x : (F a).carrier) :
    (h2 ▸ (h1 ▸ x : (F b).carrier) : (F c).carrier) = ((h1.trans h2) ▸ x : (F c).carrier) := by
  cases h1; cases h2; rfl

private theorem homDiff_apply {E F : CochainComplex} {p : Nat} (f : HomCochain E F p)
    (m : Nat) (x : (E.obj m).carrier) :
    ((homDiff f).comp m).toFun x =
      (F.obj (m + (p + 1))).add
        ((F.d (m + p)).toFun ((f.comp m).toFun x))
        ((F.obj (m + (p + 1))).neg
          (sgn (F.obj (m + (p + 1))) p
            ((by rw [Nat.add_assoc, Nat.add_comm 1 p] : m + 1 + p = m + (p + 1)) ▸
              ((f.comp (m + 1)).toFun ((E.d m).toFun x)) : (F.obj (m + (p + 1))).carrier))) := by
  show (F.obj (m + (p + 1))).add ((F.d (m + p)).toFun ((f.comp m).toFun x))
      ((F.obj (m + (p + 1))).neg
        ((signHom p ((by rw [Nat.add_assoc, Nat.add_comm 1 p] : m + 1 + p = m + (p + 1)) ▸
          abComp (f.comp (m + 1)) (E.d m))).toFun x)) = _
  rw [signHom_apply, cast_abHom_apply]
  rfl

private theorem homComp_apply {E F G : CochainComplex} {p q : Nat}
    (g : HomCochain F G q) (f : HomCochain E F p) (m : Nat) (x : (E.obj m).carrier) :
    ((homComp g f).comp m).toFun x =
      (Nat.add_assoc m p q ▸ ((g.comp (m + p)).toFun ((f.comp m).toFun x)) : (G.obj (m + (p + q))).carrier) := by
  show (Nat.add_assoc m p q ▸ abComp (g.comp (m + p)) (f.comp m)).toFun x = _
  rw [cast_abHom_apply]
  rfl

private theorem homDiff_sq (E F : CochainComplex) (p : Nat) (f : HomCochain E F p) :
    HomCochainEq (homDiff (homDiff f)) (homZero E F (p + 2)) := by
  intro m x
  rw [homDiff_apply, homDiff_apply, homDiff_apply]
  let A := F.obj (m + (p + 2))
  have h1 : (F.d (m + (p + 1))).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x)) = (F.obj (m + (p + 1) + 1)).zero :=
    F.d_comp_d (m + p) ((f.comp m).toFun x)
  rw [(F.d (m + (p + 1))).map_add, h1, (F.obj (m + (p + 1) + 1)).zero_add, map_neg, map_sgn]
  have hcast1 : m + 1 + p = m + (p + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 p]
  have hcast2 : m + 1 + (p + 1) = m + (p + 2) := by rw [Nat.add_assoc, Nat.add_comm 1 (p + 1)]
  have hED : (E.d (m + 1)).toFun ((E.d m).toFun x) = (E.obj (m + 2)).zero := E.d_comp_d m x
  rw [hED, map_zero, cast_abHom_zero, sgn_zero, neg_zero, (F.obj (m + 1 + (p + 1))).add_zero]
  rw [cast_d_apply F hcast1]
  rw [sgn_succ, neg_neg]
  change A.add (A.neg (sgn A p (hcast2 ▸ ((F.d (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x))) : (F.obj (m + (p + 2))).carrier)))
      (sgn A p (hcast2 ▸ ((F.d (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x))) : (F.obj (m + (p + 2))).carrier)) = A.zero
  exact A.add_left_neg _

private theorem homDiff_comp_leibniz (E F G : CochainComplex) (p q : Nat)
    (f : HomCochain E F p) (g : HomCochain F G q) :
    HomCochainEq (homDiff (homComp g f))
      (homAdd (homComp (p := p) (q := q + 1) (homDiff g) f)
        (homSign q (Nat.add_right_comm p 1 q ▸ homComp (p := p + 1) (q := q) g (homDiff f)))) := by
  intro m x
  let A := G.obj (m + (p + q + 1))
  have hcast_pq : m + p + q = m + (p + q) := Nat.add_assoc m p q
  have hcast_pq1 : m + 1 + (p + q) = m + (p + q + 1) := by
    rw [Nat.add_assoc, Nat.add_comm 1 (p + q)]
  have hcast_p1q : m + p + (q + 1) = m + (p + (q + 1)) := Nat.add_assoc m p (q + 1)
  have hcast_m1p : m + 1 + p = m + (p + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 p]
  have hcast_m1pq : m + (p + 1) + q = m + (p + 1 + q) := Nat.add_assoc m (p + 1) q
  have hR_cast : ∀ (r : Nat) (hr : p + 1 + q = r) (u : HomCochain E G (p + 1 + q)),
      ((hr ▸ u : HomCochain E G r).comp m).toFun x =
        (congrArg (m + ·) hr ▸ ((u.comp m).toFun x) : (G.obj (m + r)).carrier) := by
    intro r hr u; cases hr; rfl
  rw [homDiff_apply, homComp_apply, homComp_apply]
  change A.add
      ((G.d (m + (p + q))).toFun (hcast_pq ▸ ((g.comp (m + p)).toFun ((f.comp m).toFun x))))
      (A.neg (sgn A (p + q)
        (hcast_pq1 ▸ (Nat.add_assoc (m + 1) p q ▸
          ((g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x)))) : (G.obj (m + (p + q + 1))).carrier))) =
    A.add
      (((homComp (p := p) (q := q + 1) (homDiff g) f).comp m).toFun x)
      ((signHom q ((Nat.add_right_comm p 1 q ▸ homComp (p := p + 1) (q := q) g (homDiff f)).comp m)).toFun x)
  rw [homComp_apply, homDiff_apply, signHom_apply, hR_cast _ (Nat.add_right_comm p 1 q),
    homComp_apply, homDiff_apply]
  rw [(g.comp (m + (p + 1))).map_add, map_neg, map_sgn, cast_abHom_add,
    cast_abHom_neg, cast_abHom_sgn, cast_abHom_add,
    cast_abHom_neg, cast_abHom_sgn, cast_abHom_add,
    cast_abHom_neg, cast_abHom_sgn]
  rw [sgn_add, sgn_neg, sgn_sgn]
  -- Now both sides are pure sums of 3 terms: T1, T2 (middle cancels!), T3!
  have hT1 : (G.d (m + (p + q))).toFun (hcast_pq ▸ ((g.comp (m + p)).toFun ((f.comp m).toFun x))) =
      (hcast_p1q ▸ ((G.d (m + p + q)).toFun ((g.comp (m + p)).toFun ((f.comp m).toFun x))) : (G.obj (m + (p + q + 1))).carrier) := by
    rw [cast_d_apply G hcast_pq]
  have hT3_inner : (hcast_pq1 ▸ (Nat.add_assoc (m + 1) p q ▸
        ((g.comp (m + 1 + p)).toFun ((f.comp (m + 1)).toFun ((E.d m).toFun x)))) : (G.obj (m + (p + q + 1))).carrier) =
      (congrArg (m + ·) (Nat.add_right_comm p 1 q) ▸
        (hcast_m1pq ▸ ((g.comp (m + (p + 1))).toFun
          (hcast_m1p ▸ ((f.comp (m + 1)).toFun ((E.d m).toFun x))))) : (G.obj (m + (p + q + 1))).carrier) := by
    have hGen : ∀ (a b : Nat) (hab : a = b) (ha : a + q = m + (p + q + 1)) (hb : b + q = m + (p + q + 1))
        (y : (F.obj a).carrier),
        (ha ▸ ((g.comp a).toFun y) : (G.obj (m + (p + q + 1))).carrier) = (hb ▸ ((g.comp b).toFun (hab ▸ y)) : (G.obj (m + (p + q + 1))).carrier) := by
      intro a b hab ha hb y
      cases hab; rfl
    rw [cast_trans, cast_trans]
    exact hGen (m + 1 + p) (m + (p + 1)) hcast_m1p _ _ ((f.comp (m + 1)).toFun ((E.d m).toFun x))
  -- Rewrite the LHS and RHS using hT1, hT2, hT3_inner
  rw [hT1, hT3_inner]
  rw [sgn_add_comm A q p]
  have hT2' : (hcast_p1q ▸
      ((by rw [Nat.add_assoc, Nat.add_comm 1 q] : m + p + 1 + q = m + p + (q + 1)) ▸
        ((g.comp (m + p + 1)).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x)))) : (G.obj (m + (p + q + 1))).carrier) =
      (congrArg (m + ·) (Nat.add_right_comm p 1 q) ▸
        (hcast_m1pq ▸ ((g.comp (m + (p + 1))).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x)))) : (G.obj (m + (p + q + 1))).carrier) := by
    rw [cast_trans, cast_trans]; rfl
  rw [hT2']
  let X := (hcast_p1q ▸ ((G.d (m + p + q)).toFun ((g.comp (m + p)).toFun ((f.comp m).toFun x))) : (G.obj (m + (p + q + 1))).carrier)
  let Y := sgn A q (congrArg (m + ·) (Nat.add_right_comm p 1 q) ▸
      (hcast_m1pq ▸ ((g.comp (m + (p + 1))).toFun ((F.d (m + p)).toFun ((f.comp m).toFun x)))) : (G.obj (m + (p + q + 1))).carrier)
  let Z := A.neg (sgn A (p + q) (congrArg (m + ·) (Nat.add_right_comm p 1 q) ▸
      (hcast_m1pq ▸ ((g.comp (m + (p + 1))).toFun
        (hcast_m1p ▸ ((f.comp (m + 1)).toFun ((E.d m).toFun x))))) : (G.obj (m + (p + q + 1))).carrier))
  change A.add X Z = A.add (A.add X (A.neg Y)) (A.add Y Z)
  rw [A.add_assoc, ← A.add_assoc (A.neg Y) Y Z, A.add_left_neg, A.zero_add]

private theorem homComp_assoc (E F G H : CochainComplex) (p q r : Nat)
    (f : HomCochain E F p) (g : HomCochain F G q) (h : HomCochain G H r)
    (m : Nat) (x : (E.obj m).carrier) :
    (((homComp (homComp h g) f).comp m).toFun x) =
    ((Nat.add_assoc p q r ▸ homComp h (homComp g f)).comp m).toFun x := by
  have hCast : ∀ (s : Nat) (hs : p + q + r = s) (u : HomCochain E H (p + q + r)),
      ((hs ▸ u : HomCochain E H s).comp m).toFun x =
        (congrArg (m + ·) hs ▸ ((u.comp m).toFun x) : (H.obj (m + s)).carrier) := by
    intro s hs u; cases hs; rfl
  rw [hCast _ (Nat.add_assoc p q r), homComp_apply, homComp_apply, homComp_apply, homComp_apply]
  have hGen : ∀ (a b : Nat) (hab : a = b)
      (ha : a + r = m + (p + (q + r))) (hb : b + r = m + (p + (q + r)))
      (y : (G.obj a).carrier),
      (ha ▸ ((h.comp a).toFun y) : (H.obj (m + (p + (q + r)))).carrier) =
      (hb ▸ ((h.comp b).toFun (hab ▸ y)) : (H.obj (m + (p + (q + r)))).carrier) := by
    intro a b hab ha hb y
    cases hab; rfl
  rw [cast_trans, cast_trans]
  exact hGen (m + p + q) (m + (p + q)) (Nat.add_assoc m p q) _ _ ((g.comp (m + p)).toFun ((f.comp m).toFun x))

private theorem homDiff_zero_iff_shift (E F : CochainComplex) (p : Nat) (f : HomCochain E F p) :
    HomCochainEq (homDiff f) (homZero E F (p + 1)) ↔
      ∀ m x, ((shiftComplex F p).d m).toFun ((Nat.add_comm m p ▸ (f.comp m).toFun x : (F.obj (p + m)).carrier)) =
        (Nat.add_comm (m + 1) p ▸ (f.comp (m + 1)).toFun ((E.d m).toFun x) : (F.obj (p + (m + 1))).carrier) := by
  constructor
  · intro hZero m x
    have hm := hZero m x
    rw [homDiff_apply] at hm
    have hEq := eq_of_add_neg_eq_zero (F.obj (m + (p + 1))) hm
    have hSign := congrArg (sgn (F.obj (m + (p + 1))) p) hEq
    rw [sgn_sgn] at hSign
    have h2p : (p + p) % 2 = 0 := by
      have : p + p = 2 * p := (Nat.two_mul p).symm
      rw [this, Nat.mul_mod_right]
    have hSgnId : sgn (F.obj (m + (p + 1))) (p + p) = fun y => y := by
      funext y; unfold sgn; simp [h2p]
    rw [hSgnId] at hSign
    change (signHom p (F.d (p + m))).toFun (Nat.add_comm m p ▸ (f.comp m).toFun x) = _
    rw [signHom_apply, cast_d_apply F (Nat.add_comm m p), ← cast_abHom_sgn]
    have hSign' : sgn (F.obj (m + p + 1)) p ((F.d (m + p)).toFun ((f.comp m).toFun x)) =
        ((by rw [Nat.add_assoc, Nat.add_comm 1 p]; rfl : m + 1 + p = m + p + 1) ▸
          ((f.comp (m + 1)).toFun ((E.d m).toFun x)) : (F.obj (m + p + 1)).carrier) := hSign
    rw [hSign', cast_trans]
  · intro hShift m x
    rw [homDiff_apply]
    have hs := hShift m x
    change (signHom p (F.d (p + m))).toFun (Nat.add_comm m p ▸ (f.comp m).toFun x) = _ at hs
    rw [signHom_apply, cast_d_apply F (Nat.add_comm m p), ← cast_abHom_sgn] at hs
    have hBack := congrArg (fun (y : (F.obj (p + (m + 1))).carrier) =>
      ((congrArg (· + 1) (Nat.add_comm m p)).symm ▸ y : (F.obj (m + (p + 1))).carrier)) hs
    rw [cast_trans, cast_trans] at hBack
    have hId : ∀ (y : (F.obj (m + (p + 1))).carrier),
        (Eq.refl (m + (p + 1)) ▸ y : (F.obj (m + (p + 1))).carrier) = y := fun _ => rfl
    change sgn (F.obj (m + (p + 1))) p ((F.d (m + p)).toFun ((f.comp m).toFun x)) =
      ((by rw [Nat.add_assoc, Nat.add_comm 1 p] : m + 1 + p = m + (p + 1)) ▸
        ((f.comp (m + 1)).toFun ((E.d m).toFun x)) : (F.obj (m + (p + 1))).carrier) at hBack
    have hSign := congrArg (sgn (F.obj (m + (p + 1))) p) hBack
    rw [sgn_sgn] at hSign
    have h2p : (p + p) % 2 = 0 := by
      have : p + p = 2 * p := (Nat.two_mul p).symm
      rw [this, Nat.mul_mod_right]
    have hSgnId : ∀ y, sgn (F.obj (m + (p + 1))) (p + p) y = y := fun y => by
      unfold sgn; simp [h2p]
    rw [hSgnId] at hSign
    rw [hSign]
    exact add_right_neg (F.obj (m + (p + 1))) _

/-! ### Part 2: Cech-Hom Double Complex (`δ^2 = 0`, `D^2 = 0`, `δ D = D δ`, `d_tot^2 = 0`) -/

private theorem localFinSum_apply {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (N : Nat) (g : Nat → LocalHom E F U l) (V : List I) (hUV : CoverSubset U V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((localFinSum N g).app V hUV).comp m).toFun x =
      grpSum ((F.sec V).obj (m + l)) N (fun r => (((g r).app V hUV).comp m).toFun x) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    show ((F.sec V).obj (m + l)).add
        ((((localFinSum n g).app V hUV).comp m).toFun x)
        ((((g n).app V hUV).comp m).toFun x) =
      ((F.sec V).obj (m + l)).add
        (grpSum ((F.sec V).obj (m + l)) n (fun r => (((g r).app V hUV).comp m).toFun x))
        ((((g n).app V hUV).comp m).toFun x)
    rw [ih]

private theorem localSign_apply {I : Type} {E F : PresheafComplex I} {U : List I} {l : Nat}
    (n : Nat) (f : LocalHom E F U l) (V : List I) (hUV : CoverSubset U V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((localSign n f).app V hUV).comp m).toFun x =
      sgn ((F.sec V).obj (m + l)) n (((f.app V hUV).comp m).toFun x) := by
  unfold localSign sgn
  by_cases h : n % 2 = 0
  · simp [h]
  · simp [h, localNeg, homNeg, abNeg]

private theorem faceIdx_comm (k r s : Nat) (hsr : s < r) (j : Fin (k + 1)) :
    faceIdx (k + 1) r (faceIdx k s j) = faceIdx (k + 1) s (faceIdx k (r - 1) j) := by
  apply Fin.ext
  unfold faceIdx
  by_cases h1 : j.val < s
  · have h2 : j.val < r := Nat.lt_trans h1 hsr
    have h3 : j.val < r - 1 := Nat.lt_of_lt_of_le h1 (Nat.le_sub_one_of_lt hsr)
    simp [h1, h2, h3]
  · by_cases h2 : j.val + 1 < r
    · have h3 : j.val < r - 1 := Nat.lt_sub_of_add_lt h2
      simp [h1, h2, h3]
    · have h3 : ¬ (j.val < r - 1) := fun hlt => h2 (Nat.add_lt_of_lt_sub hlt)
      have h4 : ¬ (j.val + 1 < s) := fun hlt => h1 (Nat.lt_trans (Nat.lt_succ_self j.val) hlt)
      simp [h1, h2, h3, h4]

private theorem faceSimplex_comm {I : Type} (k r s : Nat) (hsr : s < r)
    (σ : Fin (k + 3) → I) :
    faceSimplex k s (faceSimplex (k + 1) r σ) =
      faceSimplex k (r - 1) (faceSimplex (k + 1) s σ) := by
  funext j
  show σ (faceIdx (k + 1) r (faceIdx k s j)) = σ (faceIdx (k + 1) s (faceIdx k (r - 1) j))
  rw [faceIdx_comm k r s hsr j]

private theorem coverSubset_trans {I : Type} {U V W : List I}
    (h1 : CoverSubset U V) (h2 : CoverSubset V W) : CoverSubset U W :=
  fun i hi => h2 i (h1 i hi)

private theorem faceSimplex_subset {I : Type} (k r : Nat) (σ : Fin (k + 2) → I) :
    CoverSubset (simplexList k (faceSimplex k r σ)) (simplexList (k + 1) σ) :=
  (reindexSubset σ (faceIdx k r)).sub

private theorem frontSimplex_subset {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 1) → I) :
    CoverSubset (simplexList k1 (frontSimplex k1 k2 σ)) (simplexList (k1 + k2) σ) :=
  (reindexSubset σ (fun j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ (Nat.le_add_right k1 k2))⟩)).sub

private theorem backSimplex_subset {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 1) → I) :
    CoverSubset (simplexList k2 (backSimplex k1 k2 σ)) (simplexList (k1 + k2) σ) :=
  (reindexSubset σ (fun j => ⟨k1 + j.val, by rw [Nat.add_assoc]; exact Nat.add_lt_add_left j.isLt k1⟩)).sub

private theorem cechDiff_sq {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechDiff (cechDiff f)) (cechZero E F (k + 2) l) := by
  intro σ V hSub m x
  let A := (F.sec V).obj (m + l)
  rw [cechDiff, localFinSum_apply]
  have hInner : ∀ r, (((localSign r (localRes (reindexSubset σ (faceIdx (k + 1) r)).sub
      (cechDiff f (faceSimplex (k + 1) r σ)))).app V hSub).comp m).toFun x =
      grpSum A (k + 2) (fun s =>
        sgn A (r + s) ((((f (faceSimplex k s (faceSimplex (k + 1) r σ))).app V
          (coverSubset_trans (faceSimplex_subset k s (faceSimplex (k + 1) r σ))
            (coverSubset_trans (faceSimplex_subset (k + 1) r σ) hSub))).comp m).toFun x)) := by
    intro r
    rw [localSign_apply]
    change sgn A r ((((cechDiff f (faceSimplex (k + 1) r σ)).app V
      (coverSubset_trans (faceSimplex_subset (k + 1) r σ) hSub)).comp m).toFun x) = _
    refine Eq.trans (congrArg (sgn A r) (localFinSum_apply (k + 2) _ V
      (coverSubset_trans (faceSimplex_subset (k + 1) r σ) hSub) m x)) ?_
    rw [← grpSum_sgn]
    refine grpSum_congr A (k + 2) (fun s _ => ?_)
    rw [localSign_apply, sgn_sgn]
    rfl
  rw [grpSum_congr A (k + 3) (fun r _ => hInner r)]
  refine grpSum_double_antisym A (k + 2) _ (fun r s _ hsr => ?_)
  have hFace := faceSimplex_comm k r s hsr σ
  have hVal : ∀ (τ₁ τ₂ : Fin (k + 1) → I) (hτ : τ₁ = τ₂)
      (h1 : CoverSubset (simplexList k τ₁) V) (h2 : CoverSubset (simplexList k τ₂) V),
      (((f τ₁).app V h1).comp m).toFun x = (((f τ₂).app V h2).comp m).toFun x := by
    intro τ₁ τ₂ hτ h1 h2
    cases hτ; rfl
  rw [hVal _ _ hFace]
  have hPar : r + s = (s + (r - 1)) + 1 := by
    have hr : r = (r - 1) + 1 := (Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le s) hsr)).symm
    calc r + s = ((r - 1) + 1) + s := congrArg (· + s) hr
      _ = (r - 1) + (1 + s) := Nat.add_assoc (r - 1) 1 s
      _ = (r - 1) + (s + 1) := by rw [Nat.add_comm 1 s]
      _ = ((r - 1) + s) + 1 := (Nat.add_assoc (r - 1) s 1).symm
      _ = (s + (r - 1)) + 1 := by rw [Nat.add_comm (r - 1) s]
  rw [hPar, sgn_succ]

private theorem cechHomDiff_sq {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechHomDiff f)) (cechZero E F k (l + 2)) := by
  intro σ V hSub m x
  exact homDiff_sq (E.sec V) (F.sec V) l ((f σ).app V hSub) m x

private theorem cechDiff_homDiff_comm {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (f : CechHom E F k l) :
    CechHomEq (cechDiff (cechHomDiff f)) (cechHomDiff (cechDiff f)) := by
  intro σ V hSub m x
  let A := (F.sec V).obj (m + (l + 1))
  have hidx : m + 1 + l = m + (l + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 l]
  rw [cechDiff, localFinSum_apply]
  change grpSum A (k + 2) _ = (((homDiff ((cechDiff f σ).app V hSub)).comp m).toFun x)
  rw [homDiff_apply]
  change grpSum A (k + 2) _ = A.add
      (((F.sec V).d (m + l)).toFun ((((cechDiff f σ).app V hSub).comp m).toFun x))
      (A.neg (sgn A l (hidx ▸ ((((cechDiff f σ).app V hSub).comp (m + 1)).toFun (((E.sec V).d m).toFun x)) : ((F.sec V).obj (m + (l + 1))).carrier)))
  rw [cechDiff, localFinSum_apply, localFinSum_apply]
  rw [map_grpSum]
  have hCastSum : ∀ (a b : Nat) (hab : a = b) (N : Nat) (g : Nat → ((F.sec V).obj a).carrier),
      (hab ▸ grpSum ((F.sec V).obj a) N g : ((F.sec V).obj b).carrier) =
        grpSum ((F.sec V).obj b) N (fun r => (hab ▸ g r : ((F.sec V).obj b).carrier)) := by
    intro a b hab N g; cases hab; rfl
  rw [hCastSum _ _ hidx, ← grpSum_sgn, ← grpSum_neg]
  refine Eq.trans ?_ (grpSum_add A (k + 2) _ _)
  refine grpSum_congr A (k + 2) (fun r _ => ?_)
  rw [localSign_apply]
  change sgn A r (((homDiff ((f (faceSimplex k r σ)).app V _)).comp m).toFun x) = _
  rw [homDiff_apply, sgn_add, sgn_neg, sgn_sgn, sgn_add_comm A r l, ← sgn_sgn]
  rw [localSign_apply, localSign_apply, map_sgn, cast_abHom_sgn]
  rfl

private theorem cechDiff_add {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (u v : CechHom E F k l) :
    CechHomEq (cechDiff (cechAdd u v)) (cechAdd (cechDiff u) (cechDiff v)) := by
  intro σ V hSub m a
  let A := (F.sec V).obj (m + l)
  show (((cechDiff (cechAdd u v) σ).app V hSub).comp m).toFun a =
    A.add ((((cechDiff u σ).app V hSub).comp m).toFun a)
      ((((cechDiff v σ).app V hSub).comp m).toFun a)
  unfold cechDiff
  rw [localFinSum_apply, localFinSum_apply, localFinSum_apply, ← grpSum_add]
  refine grpSum_congr A (k + 2) (fun r _ => ?_)
  rw [localSign_apply, localSign_apply, localSign_apply]
  exact sgn_add A r _ _

private theorem cechDiff_sign {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (s : Nat) (u : CechHom E F k l) :
    CechHomEq (cechDiff (cechSign s u)) (cechSign s (cechDiff u)) := by
  intro σ V hSub m a
  let A := (F.sec V).obj (m + l)
  show (((cechDiff (cechSign s u) σ).app V hSub).comp m).toFun a =
    (((localSign s (cechDiff u σ)).app V hSub).comp m).toFun a
  rw [localSign_apply]
  unfold cechDiff
  rw [localFinSum_apply, localFinSum_apply, ← grpSum_sgn]
  refine grpSum_congr A (k + 2) (fun r _ => ?_)
  rw [localSign_apply, localSign_apply]
  refine Eq.trans (congrArg (sgn A r) (localSign_apply s (u (faceSimplex k r σ)) V
    (coverSubset_trans (faceSimplex_subset k r σ) hSub) m a)) ?_
  rw [sgn_sgn, sgn_add_comm A r s, ← sgn_sgn]
  rfl

private theorem cechHomDiff_add {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (u v : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechAdd u v)) (cechAdd (cechHomDiff u) (cechHomDiff v)) := by
  intro σ V hSub m a
  let A := (F.sec V).obj (m + (l + 1))
  change ((homDiff (homAdd ((u σ).app V hSub) ((v σ).app V hSub))).comp m).toFun a =
    A.add (((homDiff ((u σ).app V hSub)).comp m).toFun a) (((homDiff ((v σ).app V hSub)).comp m).toFun a)
  rw [homDiff_apply, homDiff_apply, homDiff_apply]
  have hidx : m + 1 + l = m + (l + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 l]
  change A.add (((F.sec V).d (m + l)).toFun (((F.sec V).obj (m + l)).add _ _))
      (A.neg (sgn A l (hidx ▸ (((F.sec V).obj (m + 1 + l)).add _ _) : ((F.sec V).obj (m + (l + 1))).carrier))) = _
  rw [((F.sec V).d (m + l)).map_add, cast_abHom_add, sgn_add, neg_add]
  let u1 : A.carrier := ((F.sec V).d (m + l)).toFun ((((u σ).app V hSub).comp m).toFun a)
  let v1 : A.carrier := ((F.sec V).d (m + l)).toFun ((((v σ).app V hSub).comp m).toFun a)
  let u2 : A.carrier := A.neg (sgn A l (hidx ▸ (((u σ).app V hSub).comp (m + 1)).toFun (((E.sec V).d m).toFun a) : ((F.sec V).obj (m + (l + 1))).carrier))
  let v2 : A.carrier := A.neg (sgn A l (hidx ▸ (((v σ).app V hSub).comp (m + 1)).toFun (((E.sec V).d m).toFun a) : ((F.sec V).obj (m + (l + 1))).carrier))
  show A.add (A.add u1 v1) (A.add u2 v2) = A.add (A.add u1 u2) (A.add v1 v2)
  rw [A.add_assoc, ← A.add_assoc v1 u2 v2, A.add_comm v1 u2, A.add_assoc u2 v1 v2, ← A.add_assoc u1 u2]

private theorem cechHomDiff_sign {I : Type} {E F : PresheafComplex I} {k l : Nat}
    (r : Nat) (u : CechHom E F k l) :
    CechHomEq (cechHomDiff (cechSign r u)) (cechSign r (cechHomDiff u)) := by
  intro σ V hSub m a
  let A := (F.sec V).obj (m + (l + 1))
  show (((cechHomDiff (cechSign r u) σ).app V hSub).comp m).toFun a =
    (((localSign r (cechHomDiff u σ)).app V hSub).comp m).toFun a
  rw [localSign_apply]
  unfold cechSign localSign sgn
  by_cases hr : r % 2 = 0
  · simp [hr]
  · simp only [hr, ite_false]
    change ((homDiff (homNeg ((u σ).app V hSub))).comp m).toFun a =
      A.neg (((homDiff ((u σ).app V hSub)).comp m).toFun a)
    rw [homDiff_apply, homDiff_apply]
    have hidx : m + 1 + l = m + (l + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 l]
    change A.add (((F.sec V).d (m + l)).toFun (((F.sec V).obj (m + l)).neg _))
        (A.neg (sgn A l (hidx ▸ (((F.sec V).obj (m + 1 + l)).neg _) : ((F.sec V).obj (m + (l + 1))).carrier))) = _
    rw [map_neg, cast_abHom_neg, sgn_neg, neg_add]
    rfl

private theorem cechZero_apply {I : Type} (E F : PresheafComplex I) (k l : Nat)
    (σ : Fin (k + 1) → I) (V : List I) (hSub : CoverSubset (simplexList k σ) V)
    (m : Nat) (a : ((E.sec V).obj m).carrier) :
    (((cechZero E F k l σ).app V hSub).comp m).toFun a = ((F.sec V).obj (m + l)).zero := rfl

private theorem totDiff_sq {I : Type} (E F : PresheafComplex I) (n : Nat)
    (x : TotCochain E F n) :
    TotEq (totDiff (totDiff x)) (totZero E F (n + 2)) := by
  intro k l h σ V hSub m a
  cases k with
  | zero =>
    cases l with
    | zero => exact absurd h (Nat.noConfusion)
    | succ l1 =>
      cases l1 with
      | zero => exact absurd (Nat.succ.inj h) (Nat.noConfusion)
      | succ l2 =>
        exact cechHomDiff_sq E F 0 l2 (x 0 l2 (Nat.succ.inj (Nat.succ.inj h))) σ V hSub m a
  | succ k1 =>
    cases l with
    | zero =>
      cases k1 with
      | zero => exact absurd (Nat.succ.inj h) (Nat.noConfusion)
      | succ k2 =>
        exact cechDiff_sq E F k2 0 (x k2 0 (Nat.succ.inj (Nat.succ.inj h))) σ V hSub m a
    | succ l1 =>
      let A := (F.sec V).obj (m + (l1 + 1))
      cases k1 with
      | zero =>
        cases l1 with
        | zero =>
          have hn : 0 + 0 = n := Nat.succ.inj (Nat.succ.inj h)
          show A.add
              ((((cechDiff (cechHomDiff (x 0 0 hn)) σ).app V hSub).comp m).toFun a)
              ((((cechSign 1 (cechHomDiff (cechDiff (x 0 0 hn))) σ).app V hSub).comp m).toFun a) = A.zero
          rw [cechDiff_homDiff_comm, cechSign, localSign_apply]
          exact add_right_neg A _
        | succ l2 =>
          have h01 : 0 + (l2 + 1) = n := Nat.succ.inj (Nat.succ.inj (by rw [Nat.succ_add] at h; exact h))
          have h10 : 1 + l2 = n := Nat.succ.inj (Nat.succ.inj h)
          show A.add
              ((((cechDiff (cechHomDiff (x 0 (l2 + 1) h01)) σ).app V hSub).comp m).toFun a)
              ((((cechSign 1 (cechHomDiff (cechAdd (cechDiff (x 0 (l2 + 1) h01))
                (cechSign 1 (cechHomDiff (x 1 l2 h10))))) σ).app V hSub).comp m).toFun a) = A.zero
          rw [cechSign, localSign_apply, cechHomDiff_add]
          change A.add _ (sgn A 1 (A.add _ _)) = A.zero
          rw [cechHomDiff_sign, cechSign, localSign_apply, cechHomDiff_sq, cechZero_apply, sgn_zero, A.add_zero,
            cechDiff_homDiff_comm]
          exact add_right_neg A _
      | succ k2 =>
        cases l1 with
        | zero =>
          show A.add
              ((((cechDiff (cechAdd (cechDiff (x k2 1 _)) (cechSign (k2 + 1) (cechHomDiff (x (k2 + 1) 0 _)))) σ).app V hSub).comp m).toFun a)
              ((((cechSign (k2 + 2) (cechHomDiff (cechDiff (x (k2 + 1) 0 _))) σ).app V hSub).comp m).toFun a) = A.zero
          rw [cechDiff_add]
          change A.add (A.add _ _) _ = A.zero
          rw [cechDiff_sq, cechZero_apply, A.zero_add, cechDiff_sign, cechSign, localSign_apply,
            cechDiff_homDiff_comm, cechSign, localSign_apply, sgn_succ, sgn_succ, sgn_succ, neg_neg]
          exact A.add_left_neg _
        | succ l2 =>
          show A.add
              ((((cechDiff (cechAdd (cechDiff (x k2 (l2 + 2) _))
                (cechSign (k2 + 1) (cechHomDiff (x (k2 + 1) (l2 + 1) _)))) σ).app V hSub).comp m).toFun a)
              ((((cechSign (k2 + 2) (cechHomDiff (cechAdd (cechDiff (x (k2 + 1) (l2 + 1) _))
                (cechSign (k2 + 2) (cechHomDiff (x (k2 + 2) l2 _))))) σ).app V hSub).comp m).toFun a) = A.zero
          rw [cechDiff_add]
          change A.add (A.add _ _) _ = A.zero
          rw [cechDiff_sq, cechZero_apply, A.zero_add, cechDiff_sign, cechSign, localSign_apply,
            cechDiff_homDiff_comm, cechSign, localSign_apply, cechHomDiff_add]
          change A.add _ (sgn A (k2 + 2) (A.add _ _)) = A.zero
          rw [cechHomDiff_sign, cechSign, localSign_apply, cechHomDiff_sq, cechZero_apply, sgn_zero, A.add_zero,
            sgn_succ, sgn_succ, sgn_succ, neg_neg]
          exact A.add_left_neg _

/-! ### Part 3: Explicit Hypercohomology Cup Product (Leibniz Rules & Strict Associativity) -/

private theorem cast_simplex_apply {I : Type} {n1 n2 : Nat} (hn : n1 = n2)
    (τ : Fin (n1 + 1) → I) (i : Fin (n2 + 1)) :
    (Eq.rec (motive := fun x _ => Fin (x + 1) → I) τ hn) i = τ ⟨i.val, by cases hn; exact i.isLt⟩ := by
  cases hn; rfl

private theorem front_face_lt {I : Type} (k1 k2 r : Nat) (_hr : r ≤ k1)
    (σ : Fin (k1 + k2 + 2) → I) :
    frontSimplex k1 k2 (faceSimplex (k1 + k2) r σ) =
      faceSimplex k1 r (frontSimplex (k1 + 1) k2 ((Nat.add_right_comm k1 1 k2).symm ▸ σ)) := by
  funext j
  unfold frontSimplex faceSimplex faceIdx
  dsimp only
  rw [cast_simplex_apply]
  by_cases hj : j.val < r <;> simp [hj]

private theorem back_face_lt {I : Type} (k1 k2 r : Nat) (hr : r ≤ k1)
    (σ : Fin (k1 + k2 + 2) → I) :
    backSimplex k1 k2 (faceSimplex (k1 + k2) r σ) =
      backSimplex (k1 + 1) k2 ((Nat.add_right_comm k1 1 k2).symm ▸ σ) := by
  funext j
  unfold backSimplex faceSimplex faceIdx
  rw [cast_simplex_apply]
  have hnot : ¬ (k1 + j.val < r) := Nat.not_lt_of_ge (Nat.le_trans hr (Nat.le_add_right k1 j.val))
  simp [hnot]
  congr 1
  apply Fin.ext
  exact (Nat.succ_add k1 j.val).symm

private theorem front_face_gt {I : Type} (k1 k2 b : Nat)
    (σ : Fin (k1 + k2 + 2) → I) :
    frontSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + b) σ) =
      frontSimplex k1 (k2 + 1) σ := by
  funext j
  unfold frontSimplex faceSimplex faceIdx
  have hlt : j.val < k1 + 1 + b :=
    Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right (k1 + 1) b)
  simp [hlt]

private theorem back_face_gt {I : Type} (k1 k2 b : Nat)
    (σ : Fin (k1 + k2 + 2) → I) :
    backSimplex k1 k2 (faceSimplex (k1 + k2) (k1 + 1 + b) σ) =
      faceSimplex k2 (b + 1) (backSimplex k1 (k2 + 1) σ) := by
  funext j
  unfold backSimplex faceSimplex faceIdx
  by_cases hj : j.val < b + 1
  · have hlt : k1 + j.val < k1 + 1 + b := by
      rw [Nat.add_assoc, Nat.add_comm 1 b]
      exact Nat.add_lt_add_left hj k1
    simp [hj, hlt]
  · have hnot : ¬ (k1 + j.val < k1 + 1 + b) := by
      intro hlt
      rw [Nat.add_assoc, Nat.add_comm 1 b] at hlt
      exact hj (Nat.lt_of_add_lt_add_left hlt)
    simp [hj, hnot]
    exact congrArg σ (Fin.ext (Nat.add_assoc k1 j.val 1).symm)

private theorem front_boundary {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 2) → I) :
    faceSimplex k1 (k1 + 1) (frontSimplex (k1 + 1) k2 ((Nat.add_right_comm k1 1 k2).symm ▸ σ)) =
      frontSimplex k1 (k2 + 1) σ := by
  funext j
  unfold frontSimplex faceSimplex faceIdx
  dsimp only
  rw [cast_simplex_apply]
  simp [j.isLt]

private theorem back_boundary {I : Type} (k1 k2 : Nat) (σ : Fin (k1 + k2 + 2) → I) :
    backSimplex (k1 + 1) k2 ((Nat.add_right_comm k1 1 k2).symm ▸ σ) =
      faceSimplex k2 0 (backSimplex k1 (k2 + 1) σ) := by
  funext j
  unfold backSimplex faceSimplex faceIdx
  rw [cast_simplex_apply]
  have hnot : ¬ (j.val < 0) := Nat.not_lt_zero j.val
  simp [hnot]
  congr 1
  apply Fin.ext
  dsimp only
  rw [Nat.add_assoc, Nat.add_comm 1 j.val]

private theorem cechCup_apply {I : Type} {E F G : PresheafComplex I}
    {k1 l1 k2 l2 : Nat} (g : CechHom F G k1 l1) (f : CechHom E F k2 l2)
    (σ : Fin (k1 + k2 + 1) → I) (V : List I) (hSub : CoverSubset (simplexList (k1 + k2) σ) V)
    (m : Nat) (x : ((E.sec V).obj m).carrier) :
    (((cechCup g f σ).app V hSub).comp m).toFun x =
      sgn ((G.sec V).obj (m + (l2 + l1))) (l1 * k2)
        (Nat.add_assoc m l2 l1 ▸
          (((g (frontSimplex k1 k2 σ)).app V (coverSubset_trans (frontSimplex_subset k1 k2 σ) hSub)).comp (m + l2)).toFun
            ((((f (backSimplex k1 k2 σ)).app V (coverSubset_trans (backSimplex_subset k1 k2 σ) hSub)).comp m).toFun x) :
          ((G.sec V).obj (m + (l2 + l1))).carrier) := by
  unfold cechCup
  rw [localSign_apply]
  exact congrArg (sgn _ _) (homComp_apply _ _ m x)

private theorem cechCup_cechDiff_leibniz {I : Type} (E F G : PresheafComplex I)
    (k1 l1 k2 l2 : Nat) (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechDiff (cechCup g f))
      (cechAdd
        ((Nat.add_right_comm k1 1 k2) ▸ cechCup (cechDiff g) f)
        (cechSign (k1 + l1) (cechCup (k1 := k1) (k2 := k2 + 1) g (cechDiff f)))) := by
  intro σ V hSub m x
  let A := (G.sec V).obj (m + (l2 + l1))
  have hCastCech : ∀ (a b : Nat) (hab : a = b) (u : CechHom E G a (l2 + l1))
      (τ : Fin (b + 1) → I) (hT : CoverSubset (simplexList b τ) V),
      (((hab ▸ u : CechHom E G b (l2 + l1)) τ).app V hT).comp m =
        ((u (hab.symm ▸ τ)).app V (by cases hab; exact hT)).comp m := by
    intro a b hab u τ hT; cases hab; rfl
  -- Express LHS as a sum of `k1 + k2 + 2` terms and split into `k1 + 1` and `k2 + 1`
  rw [cechDiff, localFinSum_apply]
  have hSplitLen : k1 + k2 + 2 = (k1 + 1) + (k2 + 1) := by
    rw [Nat.add_assoc k1 1 (k2 + 1), ← Nat.add_assoc 1 k2 1, Nat.add_comm 1 k2,
      Nat.add_assoc k2 1 1, ← Nat.add_assoc k1 k2 2]
  rw [hSplitLen, grpSum_split A (k1 + 1) (k2 + 1)]
  -- Express RHS as `sum1 + sum2`
  change A.add _ _ = A.add
      ((((((Nat.add_right_comm k1 1 k2) ▸ cechCup (cechDiff g) f) σ).app V hSub).comp m).toFun x)
      ((((cechSign (k1 + l1) (cechCup (k1 := k1) (k2 := k2 + 1) g (cechDiff f)) σ).app V hSub).comp m).toFun x)
  rw [hCastCech _ _ (Nat.add_right_comm k1 1 k2)]
  let σ' : Fin (k1 + 1 + k2 + 1) → I := (Nat.add_right_comm k1 1 k2).symm ▸ σ
  have hSubCast : CoverSubset (simplexList (k1 + 1 + k2) σ') V :=
    (fun (a b : Nat) (hab : b = a) (τ : Fin (b + 1) → I) (hT : CoverSubset (simplexList b τ) V) =>
      (by cases hab; exact hT : CoverSubset (simplexList a (hab ▸ τ)) V))
      (k1 + 1 + k2) (k1 + k2 + 1) (Nat.add_right_comm k1 1 k2).symm σ hSub
  have hSubFront1 : CoverSubset (simplexList (k1 + 1) (frontSimplex (k1 + 1) k2 σ')) V :=
    coverSubset_trans (frontSimplex_subset (k1 + 1) k2 σ') hSubCast
  have hSubBack1 : CoverSubset (simplexList k2 (backSimplex (k1 + 1) k2 σ')) V :=
    coverSubset_trans (backSimplex_subset (k1 + 1) k2 σ') hSubCast
  have hSubFace1 : ∀ r, CoverSubset (simplexList k1 (faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ'))) V :=
    fun r => coverSubset_trans (faceSimplex_subset k1 r (frontSimplex (k1 + 1) k2 σ')) hSubFront1
  have hSubFront2 : CoverSubset (simplexList k1 (frontSimplex k1 (k2 + 1) σ)) V :=
    coverSubset_trans (frontSimplex_subset k1 (k2 + 1) σ) hSub
  have hSubBack2 : CoverSubset (simplexList (k2 + 1) (backSimplex k1 (k2 + 1) σ)) V :=
    coverSubset_trans (backSimplex_subset k1 (k2 + 1) σ) hSub
  have hSubFace2 : ∀ b, CoverSubset (simplexList k2 (faceSimplex k2 b (backSimplex k1 (k2 + 1) σ))) V :=
    fun b => coverSubset_trans (faceSimplex_subset k2 b (backSimplex k1 (k2 + 1) σ)) hSubBack2
  -- Unfold RHS term 1: `(cechDiff g ⌣ f)`
  have hRHS1 : ((((cechCup (cechDiff g) f σ').app V hSubCast).comp m).toFun x) =
      grpSum A (k1 + 2) (fun r =>
        sgn A (l1 * k2 + r)
          (Nat.add_assoc m l2 l1 ▸
            (((g (faceSimplex k1 r (frontSimplex (k1 + 1) k2 σ'))).app V (hSubFace1 r)).comp (m + l2)).toFun
              ((((f (backSimplex (k1 + 1) k2 σ')).app V hSubBack1).comp m).toFun x) : ((G.sec V).obj (m + (l2 + l1))).carrier)) := by
    rw [cechCup, localSign_apply]
    change sgn A (l1 * k2) (((homComp _ _).comp m).toFun x) = _
    rw [homComp_apply]
    change sgn A (l1 * k2) (Nat.add_assoc m l2 l1 ▸
        ((((cechDiff g (frontSimplex (k1 + 1) k2 σ')).app V hSubFront1).comp (m + l2)).toFun _) : ((G.sec V).obj (m + (l2 + l1))).carrier) = _
    rw [cechDiff, localFinSum_apply]
    have hCastSum : ∀ (a b : Nat) (hab : a = b) (N : Nat) (u : Nat → ((G.sec V).obj a).carrier),
        (hab ▸ grpSum ((G.sec V).obj a) N u : ((G.sec V).obj b).carrier) =
          grpSum ((G.sec V).obj b) N (fun r => (hab ▸ u r : ((G.sec V).obj b).carrier)) := by
      intro a b hab N u; cases hab; rfl
    rw [hCastSum, ← grpSum_sgn]
    refine grpSum_congr A (k1 + 2) (fun r _ => ?_)
    rw [localSign_apply, cast_abHom_sgn, sgn_sgn]; rfl
  -- Unfold RHS term 2: `(-1)^{k1+l1} (g ⌣ cechDiff f)`
  have hRHS2 : ((((cechSign (k1 + l1) (cechCup (k1 := k1) (k2 := k2 + 1) g (cechDiff f)) σ).app V hSub).comp m).toFun x) =
      grpSum A (k2 + 2) (fun b =>
        sgn A (k1 + l1 + l1 * (k2 + 1) + b)
          (Nat.add_assoc m l2 l1 ▸
            (((g (frontSimplex k1 (k2 + 1) σ)).app V hSubFront2).comp (m + l2)).toFun
              ((((f (faceSimplex k2 b (backSimplex k1 (k2 + 1) σ))).app V (hSubFace2 b)).comp m).toFun x) : ((G.sec V).obj (m + (l2 + l1))).carrier)) := by
    rw [cechSign, localSign_apply, cechCup, localSign_apply, sgn_sgn]
    change sgn A (k1 + l1 + l1 * (k2 + 1)) (((homComp _ _).comp m).toFun x) = _
    rw [homComp_apply]
    change sgn A (k1 + l1 + l1 * (k2 + 1)) (Nat.add_assoc m l2 l1 ▸
        (((g (frontSimplex k1 (k2 + 1) σ)).app V hSubFront2).comp (m + l2)).toFun
          ((((cechDiff f (backSimplex k1 (k2 + 1) σ)).app V hSubBack2).comp m).toFun x) : ((G.sec V).obj (m + (l2 + l1))).carrier) = _
    rw [cechDiff, localFinSum_apply, map_grpSum]
    have hCastSum : ∀ (a b : Nat) (hab : a = b) (N : Nat) (u : Nat → ((G.sec V).obj a).carrier),
        (hab ▸ grpSum ((G.sec V).obj a) N u : ((G.sec V).obj b).carrier) =
          grpSum ((G.sec V).obj b) N (fun r => (hab ▸ u r : ((G.sec V).obj b).carrier)) := by
      intro a b hab N u; cases hab; rfl
    rw [hCastSum, ← grpSum_sgn]
    refine grpSum_congr A (k2 + 2) (fun b _ => ?_)
    rw [localSign_apply, map_sgn, cast_abHom_sgn, sgn_sgn]; rfl
  rw [hRHS1, hRHS2]
  -- Split RHS1 last term `r = k1 + 1` and RHS2 first term `b = 0`
  show A.add _ _ = A.add (A.add (grpSum A (k1 + 1) _) _) _
  rw [grpSum_succ_front A (k2 + 1)]
  -- Check that the two boundary terms cancel: `B1 + B2 = 0`
  have hBndCancel : A.add
      (sgn A (l1 * k2 + (k1 + 1))
        (Nat.add_assoc m l2 l1 ▸
          (((g (faceSimplex k1 (k1 + 1) (frontSimplex (k1 + 1) k2 σ'))).app V (hSubFace1 (k1 + 1))).comp (m + l2)).toFun
            ((((f (backSimplex (k1 + 1) k2 σ')).app V hSubBack1).comp m).toFun x) : ((G.sec V).obj (m + (l2 + l1))).carrier))
      (sgn A (k1 + l1 + l1 * (k2 + 1) + 0)
        (Nat.add_assoc m l2 l1 ▸
          (((g (frontSimplex k1 (k2 + 1) σ)).app V hSubFront2).comp (m + l2)).toFun
            ((((f (faceSimplex k2 0 (backSimplex k1 (k2 + 1) σ))).app V (hSubFace2 0)).comp m).toFun x) : ((G.sec V).obj (m + (l2 + l1))).carrier)) = A.zero := by
    have hVal : ∀ (τ₁ τ₂ : Fin (k1 + 1) → I) (μ₁ μ₂ : Fin (k2 + 1) → I)
        (hτ : τ₁ = τ₂) (hμ : μ₁ = μ₂)
        (h1 : CoverSubset (simplexList k1 τ₁) V) (h2 : CoverSubset (simplexList k1 τ₂) V)
        (h3 : CoverSubset (simplexList k2 μ₁) V) (h4 : CoverSubset (simplexList k2 μ₂) V),
        (((g τ₁).app V h1).comp (m + l2)).toFun ((((f μ₁).app V h3).comp m).toFun x) =
        (((g τ₂).app V h2).comp (m + l2)).toFun ((((f μ₂).app V h4).comp m).toFun x) := by
      intro τ₁ τ₂ μ₁ μ₂ hτ hμ h1 h2 h3 h4; cases hτ; cases hμ; rfl
    rw [hVal _ _ _ _ (front_boundary k1 k2 σ) (back_boundary k1 k2 σ)]
    have hMod : (k1 + l1 + l1 * (k2 + 1) + 0) % 2 = (l1 * k2 + k1) % 2 := by
      have hEq : k1 + l1 + l1 * (k2 + 1) + 0 = (l1 * k2 + k1) + 2 * l1 := by
        rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.two_mul]
        rw [Nat.add_assoc k1 l1 (l1 * k2 + l1), ← Nat.add_assoc l1 (l1 * k2) l1,
          Nat.add_comm l1 (l1 * k2), Nat.add_assoc (l1 * k2) l1 l1,
          ← Nat.add_assoc k1 (l1 * k2) (l1 + l1), Nat.add_comm k1 (l1 * k2)]
      rw [hEq, Nat.add_mul_mod_self_left]
    rw [sgn_mod_congr A hMod]
    have hSucc : l1 * k2 + (k1 + 1) = (l1 * k2 + k1) + 1 := (Nat.add_assoc _ _ _).symm
    rw [hSucc, sgn_succ]
    exact A.add_left_neg _
  -- Cancel the boundary terms on RHS: `(S1 + B1) + (B2 + S2) = S1 + S2`
  rw [A.add_assoc, ← A.add_assoc _ (sgn A (k1 + l1 + l1 * (k2 + 1) + 0) _), hBndCancel, A.zero_add]
  -- Match LHS part 1 with S1 and LHS part 2 with S2
  congr 1
  · refine grpSum_congr A (k1 + 1) (fun r hr => ?_)
    rw [localSign_apply]
    refine Eq.trans (congrArg (sgn A r) (cechCup_apply g f (faceSimplex (k1 + k2) r σ) V
      (coverSubset_trans (faceSimplex_subset (k1 + k2) r σ) hSub) m x)) ?_
    rw [sgn_sgn]
    have hVal : ∀ (τ₁ τ₂ : Fin (k1 + 1) → I) (μ₁ μ₂ : Fin (k2 + 1) → I)
        (hτ : τ₁ = τ₂) (hμ : μ₁ = μ₂)
        (h1 : CoverSubset (simplexList k1 τ₁) V) (h2 : CoverSubset (simplexList k1 τ₂) V)
        (h3 : CoverSubset (simplexList k2 μ₁) V) (h4 : CoverSubset (simplexList k2 μ₂) V),
        (((g τ₁).app V h1).comp (m + l2)).toFun ((((f μ₁).app V h3).comp m).toFun x) =
        (((g τ₂).app V h2).comp (m + l2)).toFun ((((f μ₂).app V h4).comp m).toFun x) := by
      intro τ₁ τ₂ μ₁ μ₂ hτ hμ h1 h2 h3 h4; cases hτ; cases hμ; rfl
    rw [hVal _ _ _ _ (front_face_lt k1 k2 r (Nat.le_of_lt_succ hr) σ)
      (back_face_lt k1 k2 r (Nat.le_of_lt_succ hr) σ), sgn_add_comm A r (l1 * k2)]
  · refine grpSum_congr A (k2 + 1) (fun b _ => ?_)
    rw [localSign_apply]
    refine Eq.trans (congrArg (sgn A (k1 + 1 + b)) (cechCup_apply g f (faceSimplex (k1 + k2) (k1 + 1 + b) σ) V
      (coverSubset_trans (faceSimplex_subset (k1 + k2) (k1 + 1 + b) σ) hSub) m x)) ?_
    rw [sgn_sgn]
    have hVal : ∀ (τ₁ τ₂ : Fin (k1 + 1) → I) (μ₁ μ₂ : Fin (k2 + 1) → I)
        (hτ : τ₁ = τ₂) (hμ : μ₁ = μ₂)
        (h1 : CoverSubset (simplexList k1 τ₁) V) (h2 : CoverSubset (simplexList k1 τ₂) V)
        (h3 : CoverSubset (simplexList k2 μ₁) V) (h4 : CoverSubset (simplexList k2 μ₂) V),
        (((g τ₁).app V h1).comp (m + l2)).toFun ((((f μ₁).app V h3).comp m).toFun x) =
        (((g τ₂).app V h2).comp (m + l2)).toFun ((((f μ₂).app V h4).comp m).toFun x) := by
      intro τ₁ τ₂ μ₁ μ₂ hτ hμ h1 h2 h3 h4; cases hτ; cases hμ; rfl
    rw [hVal _ _ _ _ (front_face_gt k1 k2 b σ) (back_face_gt k1 k2 b σ)]
    have hMod : (k1 + 1 + b + l1 * k2) % 2 = (k1 + l1 + l1 * (k2 + 1) + (b + 1)) % 2 := by
      have hEq : k1 + l1 + l1 * (k2 + 1) + (b + 1) = (k1 + 1 + b + l1 * k2) + 2 * l1 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.two_mul]
        rw [Nat.add_assoc k1 l1 (l1 * k2 + l1), ← Nat.add_assoc l1 (l1 * k2) l1,
          Nat.add_comm l1 (l1 * k2), Nat.add_assoc (l1 * k2) l1 l1,
          ← Nat.add_assoc k1 (l1 * k2) (l1 + l1), Nat.add_assoc (k1 + l1 * k2) (l1 + l1) (b + 1),
          Nat.add_comm (l1 + l1) (b + 1), ← Nat.add_assoc (k1 + l1 * k2) (b + 1) (l1 + l1)]
        congr 1
        rw [Nat.add_assoc k1 (l1 * k2) (b + 1), Nat.add_comm (l1 * k2) (b + 1),
          ← Nat.add_assoc k1 (b + 1) (l1 * k2), Nat.add_comm b 1, ← Nat.add_assoc k1 1 b]
      rw [hEq, Nat.add_mul_mod_self_left]
    rw [sgn_mod_congr A hMod]

private theorem cechCup_homDiff_leibniz {I : Type} (E F G : PresheafComplex I)
    (k1 l1 k2 l2 : Nat) (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechSign (k1 + k2) (cechHomDiff (cechCup g f)))
      (cechAdd
        (cechCup (l1 := l1 + 1) (l2 := l2) (cechSign k1 (cechHomDiff g)) f)
        (cechSign (k1 + l1) ((Nat.add_right_comm l2 1 l1) ▸
          cechCup g (cechSign k2 (cechHomDiff f))))) := by
  intro σ V hSub m x
  let A := (G.sec V).obj (m + (l2 + l1 + 1))
  have hDiffSign : ∀ (r : Nat) (u : HomCochain (E.sec V) (G.sec V) (l2 + l1)),
      ((homDiff (homSign r u)).comp m).toFun x =
        sgn A r (((homDiff u).comp m).toFun x) := by
    intro r u
    unfold homSign sgn
    by_cases hr : r % 2 = 0
    · simp only [hr, ite_true]
      rw [homDiff_apply, homDiff_apply]
      simp [signHom, hr]
    · simp only [hr, ite_false]
      rw [homDiff_apply, homDiff_apply]
      simp only [signHom, abNeg, hr, ite_false]
      rw [map_neg, cast_abHom_neg, sgn_neg, neg_add]
      rfl
  have hCastCechL : ∀ (a b : Nat) (hab : a = b) (u : CechHom E G (k1 + k2) a),
      (((hab ▸ u : CechHom E G (k1 + k2) b) σ).app V hSub).comp m =
        (congrArg (m + ·) hab ▸ (((u σ).app V hSub).comp m)) := by
    intro a b hab u; cases hab; rfl
  -- LHS
  rw [cechSign, localSign_apply, cechHomDiff]
  change sgn A (k1 + k2) (((homDiff ((cechCup g f σ).app V hSub)).comp m).toFun x) = _
  rw [cechCup]
  have hLocSignHom : ((localSign (l1 * k2) (localComp (localRes (frontSimplex_subset k1 k2 σ) (g (frontSimplex k1 k2 σ)))
      (localRes (backSimplex_subset k1 k2 σ) (f (backSimplex k1 k2 σ))))).app V hSub) =
      homSign (l1 * k2) (homComp ((g (frontSimplex k1 k2 σ)).app V (coverSubset_trans (frontSimplex_subset k1 k2 σ) hSub))
        ((f (backSimplex k1 k2 σ)).app V (coverSubset_trans (backSimplex_subset k1 k2 σ) hSub))) := by
    unfold localSign homSign
    by_cases h : (l1 * k2) % 2 = 0
    · simp only [h, ite_true, localComp, localRes]
      show HomCochain.mk _ = HomCochain.mk _
      congr 1; funext q; unfold signHom; simp [h]; rfl
    · simp only [h, ite_false, localComp, localNeg, homNeg, localRes]
      congr 1; funext q; unfold signHom; simp [h]
  rw [hLocSignHom, hDiffSign, sgn_sgn]
  rw [homDiff_comp_leibniz (E.sec V) (F.sec V) (G.sec V) l2 l1
    ((f (backSimplex k1 k2 σ)).app V _) ((g (frontSimplex k1 k2 σ)).app V _)]
  change sgn A (k1 + k2 + l1 * k2) (A.add _ _) = _
  rw [sgn_add]
  -- RHS
  change A.add _ _ = A.add
      ((((cechCup (l1 := l1 + 1) (l2 := l2) (cechSign k1 (cechHomDiff g)) f σ).app V hSub).comp m).toFun x)
      ((((cechSign (k1 + l1) ((Nat.add_right_comm l2 1 l1) ▸
        cechCup g (cechSign k2 (cechHomDiff f))) σ).app V hSub).comp m).toFun x)
  congr 1
  · rw [cechCup_apply, homComp_apply, cechSign, localSign_apply, cast_abHom_sgn, sgn_sgn]
    have hEq : k1 + k2 + l1 * k2 = (l1 + 1) * k2 + k1 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (l1 * k2) k2,
        Nat.add_assoc k1 k2 (l1 * k2), Nat.add_comm k1 (k2 + l1 * k2)]
    rw [hEq]
    rfl
  · rw [cechSign, localSign_apply, hCastCechL _ _ (Nat.add_right_comm l2 1 l1),
      cast_abHom_apply, cechCup_apply, cast_abHom_sgn, sgn_sgn]
    have hCastH : ∀ (r : Nat) (hr : l2 + 1 + l1 = r) (u : HomCochain (E.sec V) (G.sec V) (l2 + 1 + l1)),
        ((hr ▸ u : HomCochain (E.sec V) (G.sec V) r).comp m).toFun x =
          (congrArg (m + ·) hr ▸ ((u.comp m).toFun x) : ((G.sec V).obj (m + r)).carrier) := by
      intro r hr u; cases hr; rfl
    change sgn A (k1 + k2 + l1 * k2)
        ((signHom l1 ((Nat.add_right_comm l2 1 l1 ▸
          homComp (p := l2 + 1) (q := l1) ((g (frontSimplex k1 k2 σ)).app V _)
            (homDiff ((f (backSimplex k1 k2 σ)).app V _))).comp m)).toFun x) = _
    rw [signHom_apply, sgn_sgn, hCastH _ (Nat.add_right_comm l2 1 l1), homComp_apply,
      cechSign, localSign_apply, map_sgn, cast_abHom_sgn, cast_abHom_sgn, sgn_sgn]
    have hEq : k1 + k2 + l1 * k2 + l1 = k1 + l1 + l1 * k2 + k2 := by
      rw [Nat.add_assoc k1 k2 (l1 * k2), Nat.add_assoc k1 (k2 + l1 * k2) l1,
        Nat.add_comm (k2 + l1 * k2) l1, ← Nat.add_assoc l1 k2 (l1 * k2),
        Nat.add_assoc l1 k2 (l1 * k2), Nat.add_comm k2 (l1 * k2),
        ← Nat.add_assoc l1 (l1 * k2) k2, ← Nat.add_assoc k1 (l1 + l1 * k2) k2,
        ← Nat.add_assoc k1 l1 (l1 * k2)]
    rw [hEq]
    rfl

private theorem cechCup_assoc {I : Type} (E F G H : PresheafComplex I)
    (k1 l1 k2 l2 k3 l3 : Nat)
    (h : CechHom G H k3 l3) (g : CechHom F G k1 l1) (f : CechHom E F k2 l2) :
    CechHomEq (cechCup (cechCup h g) f)
      ((Nat.add_assoc k3 k1 k2).symm ▸
        ((Nat.add_assoc l2 l1 l3).symm ▸ cechCup h (cechCup g f) :
          CechHom E H (k3 + (k1 + k2)) (l2 + (l1 + l3)))) := by
  intro σ V hSub m x
  have hCastKL : ∀ (a1 b1 a2 b2 : Nat) (h1 : a1 = b1) (h2 : a2 = b2)
      (u : CechHom E H a1 a2) (τ : Fin (b1 + 1) → I) (hT : CoverSubset (simplexList b1 τ) V),
      ((((h1 ▸ (h2 ▸ u : CechHom E H a1 b2) : CechHom E H b1 b2) τ).app V hT).comp m).toFun x =
        (congrArg (m + ·) h2 ▸ (((u (h1.symm ▸ τ)).app V (by cases h1; exact hT)).comp m).toFun x :
          ((H.sec V).obj (m + b2)).carrier) := by
    intro a1 b1 a2 b2 h1 h2 u τ hT; cases h1; cases h2; rfl
  refine Eq.trans ?_ (hCastKL _ _ _ _ (Nat.add_assoc k3 k1 k2).symm (Nat.add_assoc l2 l1 l3)
    (cechCup h (cechCup g f)) σ hSub).symm
  rw [cechCup_apply, cechCup_apply, cechCup_apply, cechCup_apply]
  rw [cast_abHom_sgn, sgn_sgn, cast_abHom_sgn, map_sgn, cast_abHom_sgn, cast_abHom_sgn, sgn_sgn]
  have hF1 : frontSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ) =
      frontSimplex k3 (k1 + k2) ((Nat.add_assoc k3 k1 k2) ▸ σ) := by
    funext j
    unfold frontSimplex
    rw [cast_simplex_apply]
  have hF2 : backSimplex k3 k1 (frontSimplex (k3 + k1) k2 σ) =
      frontSimplex k1 k2 (backSimplex k3 (k1 + k2) ((Nat.add_assoc k3 k1 k2) ▸ σ)) := by
    funext j
    unfold frontSimplex backSimplex
    rw [cast_simplex_apply]
  have hF3 : backSimplex (k3 + k1) k2 σ =
      backSimplex k1 k2 (backSimplex k3 (k1 + k2) ((Nat.add_assoc k3 k1 k2) ▸ σ)) := by
    funext j
    unfold backSimplex
    rw [cast_simplex_apply]
    congr 1
    apply Fin.ext
    exact Nat.add_assoc k3 k1 j.val
  have hSgnEq : (l1 + l3) * k2 + l3 * k1 = l3 * (k1 + k2) + l1 * k2 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.add_assoc (l1 * k2), Nat.add_comm (l3 * k2) (l3 * k1),
      Nat.add_comm (l1 * k2)]
  rw [hSgnEq]
  congr 1
  have hVal : ∀ (τ₁ τ₂ : Fin (k3 + 1) → I) (μ₁ μ₂ : Fin (k1 + 1) → I) (ν₁ ν₂ : Fin (k2 + 1) → I)
      (hτ : τ₁ = τ₂) (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂)
      (h1 : CoverSubset (simplexList k3 τ₁) V) (h2 : CoverSubset (simplexList k3 τ₂) V)
      (h3 : CoverSubset (simplexList k1 μ₁) V) (h4 : CoverSubset (simplexList k1 μ₂) V)
      (h5 : CoverSubset (simplexList k2 ν₁) V) (h6 : CoverSubset (simplexList k2 ν₂) V),
      (Nat.add_assoc m l2 (l1 + l3) ▸
        (Nat.add_assoc (m + l2) l1 l3 ▸
          (((h τ₁).app V h1).comp (m + l2 + l1)).toFun
            ((((g μ₁).app V h3).comp (m + l2)).toFun
              ((((f ν₁).app V h5).comp m).toFun x)) :
          ((H.sec V).obj (m + l2 + (l1 + l3))).carrier) :
        ((H.sec V).obj (m + (l2 + (l1 + l3)))).carrier) =
      (congrArg (m + ·) (Nat.add_assoc l2 l1 l3) ▸
        (Nat.add_assoc m (l2 + l1) l3 ▸
          (((h τ₂).app V h2).comp (m + (l2 + l1))).toFun
            (Nat.add_assoc m l2 l1 ▸
              (((g μ₂).app V h4).comp (m + l2)).toFun
                ((((f ν₂).app V h6).comp m).toFun x) :
              ((G.sec V).obj (m + (l2 + l1))).carrier) :
          ((H.sec V).obj (m + (l2 + l1 + l3))).carrier) :
        ((H.sec V).obj (m + (l2 + (l1 + l3)))).carrier) := by
    intro τ₁ τ₂ μ₁ μ₂ ν₁ ν₂ hτ hμ hν h1 h2 h3 h4 h5 h6
    cases hτ; cases hμ; cases hν
    have hA := homComp_assoc (E.sec V) (F.sec V) (G.sec V) (H.sec V) l2 l1 l3
      ((f ν₁).app V h5) ((g μ₁).app V h3) ((h τ₁).app V h1) m x
    have hR : ((Nat.add_assoc l2 l1 l3 ▸
        homComp ((h τ₁).app V h1) (homComp ((g μ₁).app V h3) ((f ν₁).app V h5))).comp m).toFun x =
        (congrArg (m + ·) (Nat.add_assoc l2 l1 l3) ▸
          (((homComp ((h τ₁).app V h1) (homComp ((g μ₁).app V h3) ((f ν₁).app V h5))).comp m).toFun x) :
          ((H.sec V).obj (m + (l2 + (l1 + l3)))).carrier) := by
      have hGen : ∀ (s : Nat) (hs : l2 + l1 + l3 = s) (u : HomCochain (E.sec V) (H.sec V) (l2 + l1 + l3)),
          ((hs ▸ u : HomCochain (E.sec V) (H.sec V) s).comp m).toFun x =
            (congrArg (m + ·) hs ▸ ((u.comp m).toFun x) : ((H.sec V).obj (m + s)).carrier) := by
        intro s hs u; cases hs; rfl
      exact hGen _ (Nat.add_assoc l2 l1 l3) _
    rw [homComp_apply, homComp_apply, hR, homComp_apply, homComp_apply] at hA
    exact hA
  exact hVal _ _ _ _ _ _ hF1 hF2 hF3 _ _ _ _ _ _

/-! ### Part 4: Global Edge Coincidence & Non-Trivial Concrete Witness -/

private theorem part4 :
    (∀ {I : Type} (E F G : PresheafComplex I) (l1 l2 : Nat)
      (g : LocalHom F G [] l1) (f : LocalHom E F [] l2),
      CechHomEq (cechCup (edgeIncl g) (edgeIncl f)) (edgeIncl (localComp g f))) ∧
    ((((cechCup (edgeIncl idGlobalInt) (edgeIncl idGlobalInt) (fun _ => true)).app [true] (fun _ h => h)).comp 0).toFun (1 : Int) = (1 : Int)) ∧
    ((1 : Int) ≠ (0 : Int)) := by
  refine ⟨?_, rfl, by decide⟩
  intro I E F G l1 l2 g f σ V hSub m x
  rw [cechCup, localSign_apply]
  have h0 : (l1 * 0) % 2 = 0 := by rw [Nat.mul_zero]
  unfold sgn
  simp only [h0, ite_true]
  rfl

end OMA.P_mo_354692

theorem OMA.solution : type_of% @OMA.S_mo_354692.main := by
  exact ⟨fun E F G p q f g =>
           ⟨OMA.P_mo_354692.homDiff_sq E F p f,
            OMA.P_mo_354692.homDiff_comp_leibniz E F G p q f g,
            fun H r h m x => OMA.P_mo_354692.homComp_assoc E F G H p q r f g h m x,
            OMA.P_mo_354692.homDiff_zero_iff_shift E F p f⟩,
         fun E F k l n f x =>
           ⟨OMA.P_mo_354692.cechDiff_sq E F k l f,
            OMA.P_mo_354692.cechHomDiff_sq E F k l f,
            OMA.P_mo_354692.cechDiff_homDiff_comm E F k l f,
            OMA.P_mo_354692.totDiff_sq E F n x⟩,
         fun E F G k1 l1 k2 l2 g f =>
           ⟨OMA.P_mo_354692.cechCup_cechDiff_leibniz E F G k1 l1 k2 l2 g f,
            OMA.P_mo_354692.cechCup_homDiff_leibniz E F G k1 l1 k2 l2 g f,
            fun H k3 l3 h => OMA.P_mo_354692.cechCup_assoc E F G H k1 l1 k2 l2 k3 l3 h g f⟩,
         OMA.P_mo_354692.part4⟩
