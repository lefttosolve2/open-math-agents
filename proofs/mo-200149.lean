import OMAStatements.S_mo_200149

namespace OMA.P_mo_200149

open OMA.S_mo_200149

/-! ### Part 1: Path & Term Equality Helpers -/

private theorem pathComp_nil_right {Q : FinQuiver} {u v : Fin Q.numVerts} (p : Path Q u v) :
    pathComp p (Path.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons a rest ih => simp only [pathComp, ih]

private theorem pathComp_assoc {Q : FinQuiver} {u v w x : Fin Q.numVerts}
    (p : Path Q u v) (q : Path Q v w) (r : Path Q w x) :
    pathComp (pathComp p q) r = pathComp p (pathComp q r) := by
  induction p with
  | nil _ => rfl
  | cons a rest ih => simp only [pathComp, ih]

private theorem pathEq_refl {Q : FinQuiver} {u v : Fin Q.numVerts} (p : Path Q u v) :
    pathEq p p = true := by
  induction p with
  | nil _ => rfl
  | cons a rest ih =>
    simp only [pathEq, ↓reduceDIte, decide_true, Bool.true_and]
    exact ih

private theorem pathEq_true_iff {Q : FinQuiver} {u v : Fin Q.numVerts} :
    ∀ (p q : Path Q u v), pathEq p q = true ↔ p = q
  | Path.nil _, Path.nil _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | Path.nil _, Path.cons _ _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | Path.cons _ _, Path.nil _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | @Path.cons _ _ v1 _ a1 p1, @Path.cons _ _ v2 _ a2 p2 => by
    simp only [pathEq]
    if h : v1 = v2 then
      subst h
      simp only [↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, pathEq_true_iff p1 p2]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro heq; cases heq; exact ⟨rfl, rfl⟩
    else
      simp only [dif_neg h]
      constructor
      · intro hf; exact Bool.noConfusion hf
      · intro heq; cases heq; exact absurd rfl h

private theorem pathEq_false_of_ne {Q : FinQuiver} {u v : Fin Q.numVerts}
    {p q : Path Q u v} (h : p ≠ q) : pathEq p q = false := by
  cases he : pathEq p q
  · rfl
  · exact absurd ((pathEq_true_iff p q).mp he) h

private theorem term0Eq_refl {Q : FinQuiver} {u v : Fin Q.numVerts} (t : Term0 Q u v) :
    term0Eq t t = true := by
  simp only [term0Eq, ↓reduceDIte, pathEq_refl, Bool.and_self]

private theorem term0Eq_true_iff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (t1 t2 : Term0 Q u v) : term0Eq t1 t2 = true ↔ t1 = t2 := by
  rcases t1 with ⟨m1, l1, r1⟩
  rcases t2 with ⟨m2, l2, r2⟩
  simp only [term0Eq]
  if h : m1 = m2 then
    subst h
    simp only [↓reduceDIte, Bool.and_eq_true, pathEq_true_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro heq; cases heq; exact ⟨rfl, rfl⟩
  else
    simp only [dif_neg h]
    constructor
    · intro hf; exact Bool.noConfusion hf
    · intro heq; cases heq; exact absurd rfl h

private theorem term1Eq_refl {Q : FinQuiver} {u v : Fin Q.numVerts} (t : Term1 Q u v) :
    term1Eq t t = true := by
  simp only [term1Eq, ↓reduceDIte, decide_true, pathEq_refl, Bool.and_self]

private theorem term1Eq_true_iff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (t1 t2 : Term1 Q u v) : term1Eq t1 t2 = true ↔ t1 = t2 := by
  rcases t1 with ⟨s1, g1, a1, p1, q1⟩
  rcases t2 with ⟨s2, g2, a2, p2, q2⟩
  simp only [term1Eq]
  if h1 : s1 = s2 then
    subst h1
    if h2 : g1 = g2 then
      subst h2
      simp only [↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq, pathEq_true_iff]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      · intro heq; cases heq; exact ⟨⟨rfl, rfl⟩, rfl⟩
    else
      simp only [dif_neg h2]
      constructor
      · intro hf; exact Bool.noConfusion hf
      · intro heq; cases heq; exact absurd rfl h2
  else
    simp only [dif_neg h1]
    constructor
    · intro hf; exact Bool.noConfusion hf
    · intro heq; cases heq; exact absurd rfl h1

private theorem term1Eq_false_of_ne {Q : FinQuiver} {u v : Fin Q.numVerts}
    {t1 t2 : Term1 Q u v} (h : t1 ≠ t2) : term1Eq t1 t2 = false := by
  cases he : term1Eq t1 t2
  · rfl
  · exact absurd ((term1Eq_true_iff t1 t2).mp he) h

/-! ### Part 2: Coefficient Linearity & Bimodule Action Laws -/

private theorem b0Coeff_append {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x y : Bimod0 Q u v) (t : Term0 Q u v) :
    b0Coeff (x ++ y) t = b0Coeff x t + b0Coeff y t := by
  induction x with
  | nil => simp [b0Coeff]
  | cons hd tl ih =>
    rcases hd with ⟨s, c⟩
    simp only [List.cons_append, b0Coeff, ih, Int.add_assoc]

private theorem b1Coeff_append {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x y : Bimod1 Q u v) (t : Term1 Q u v) :
    b1Coeff (x ++ y) t = b1Coeff x t + b1Coeff y t := by
  induction x with
  | nil => simp [b1Coeff]
  | cons hd tl ih =>
    rcases hd with ⟨s, c⟩
    simp only [List.cons_append, b1Coeff, ih, Int.add_assoc]

private theorem b1Coeff_scale1 {Q : FinQuiver} {u v : Fin Q.numVerts}
    (c : Int) (x : Bimod1 Q u v) (t : Term1 Q u v) :
    b1Coeff (scale1 c x) t = c * b1Coeff x t := by
  induction x with
  | nil => simp [scale1, b1Coeff]
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    simp only [scale1, List.map_cons, b1Coeff]
    simp only [scale1] at ih
    rw [ih, Int.mul_add]
    cases term1Eq s t <;> simp

private theorem d1_append {Q : FinQuiver} {u v : Fin Q.numVerts}
    (x y : Bimod1 Q u v) : d1 (x ++ y) = d1 x ++ d1 y := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, c⟩
    simp only [List.cons_append, d1, ih]

private theorem d1_scale1_coeff {Q : FinQuiver} {u v : Fin Q.numVerts}
    (c : Int) (x : Bimod1 Q u v) (t : Term0 Q u v) :
    b0Coeff (d1 (scale1 c x)) t = c * b0Coeff (d1 x) t := by
  induction x with
  | nil => simp [scale1, d1, b0Coeff]
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    simp only [scale1, List.map_cons, d1, b0Coeff]
    simp only [scale1] at ih
    rw [ih, Int.mul_add, Int.mul_add, ← Int.mul_neg]
    cases term0Eq ⟨s.tgt, pathComp s.pre (Path.cons s.arr (Path.nil s.tgt)), s.suf⟩ t <;>
      cases term0Eq ⟨s.src, s.pre, Path.cons s.arr s.suf⟩ t <;> simp

private theorem leftMul1_nil {Q : FinQuiver} {u v : Fin Q.numVerts} (x : Bimod1 Q u v) :
    leftMul1 (Path.nil u) x = x := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨s, t, a, pre, suf⟩, c⟩
    simp only [leftMul1, List.map_cons, pathComp]
    exact congrArg ((⟨s, t, a, pre, suf⟩, c) :: ·) ih

private theorem leftMul1_append {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (x y : Bimod1 Q v w) :
    leftMul1 p (x ++ y) = leftMul1 p x ++ leftMul1 p y :=
  List.map_append

private theorem leftMul1_comp {Q : FinQuiver} {u v w z : Fin Q.numVerts}
    (p : Path Q u v) (q : Path Q v w) (x : Bimod1 Q w z) :
    leftMul1 (pathComp p q) x = leftMul1 p (leftMul1 q x) := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨s, t, a, pre, suf⟩, c⟩
    simp only [leftMul1, List.map_cons, pathComp_assoc]
    simp only [leftMul1, pathComp_assoc] at ih
    exact congrArg _ ih

private theorem leftMul1_scale1 {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (c : Int) (x : Bimod1 Q v w) :
    leftMul1 p (scale1 c x) = scale1 c (leftMul1 p x) := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, d⟩
    simp only [leftMul1, scale1, List.map_cons]
    exact congrArg _ ih

private theorem rightMul1_leftMul1 {Q : FinQuiver} {u v w z : Fin Q.numVerts}
    (p : Path Q u v) (x : Bimod1 Q v w) (q : Path Q w z) :
    rightMul1 (leftMul1 p x) q = leftMul1 p (rightMul1 x q) := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨s, t, a, pre, suf⟩, c⟩
    simp only [leftMul1, rightMul1, List.map_cons]
    exact congrArg _ ih

/-! ### Part 3: Exact Telescoping Identity d_1(delta(r)) = r tensor e_v - e_u tensor r -/

/-- Left multiplication by a single arrow on Bimod0. -/
private def leftMul0 {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (x : Bimod0 Q v w) : Bimod0 Q u w :=
  x.map (fun tc => (⟨tc.1.mid, pathComp p tc.1.left, tc.1.right⟩, tc.2))

private theorem d1_leftMul1 {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (x : Bimod1 Q v w) :
    d1 (leftMul1 p x) = leftMul0 p (d1 x) := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨s, t, a, pre, suf⟩, c⟩
    simp only [leftMul1, List.map_cons, d1, leftMul0, pathComp_assoc]
    exact congrArg (fun rest => _ :: _ :: rest) ih

/-- Left multiplication by a path on Bimod0 is injective on basis terms, so
    b0Coeff (leftMul0 p x) t equals b0Coeff x t' when t = p * t', and 0 otherwise. -/
private theorem b0Coeff_leftMul0_cons {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (a : Fin (Q.numArrs u v)) (x : Bimod0 Q v w) (t : Term0 Q u w) :
    b0Coeff (leftMul0 (Path.cons a (Path.nil v)) x) t =
    match t with
    | ⟨mid, Path.cons (v := v') a' pre', suf⟩ =>
        if h : v' = v then
          match h with
          | rfl => if a' = a then b0Coeff x ⟨mid, pre', suf⟩ else 0
        else 0
    | ⟨_, Path.nil _, _⟩ => 0 := by
  induction x with
  | nil =>
    rcases t with ⟨mid, l, r⟩
    cases l with
    | nil _ => rfl
    | cons a' pre' =>
      simp only [leftMul0, List.map_nil, b0Coeff]
      split
      · subst_vars; simp [b0Coeff]
      · rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨m, l0, r0⟩, c⟩
    simp only [leftMul0, List.map_cons, b0Coeff, pathComp]
    simp only [leftMul0, pathComp] at ih
    rw [ih]
    rcases t with ⟨mid, l, r⟩
    cases l with
    | nil _ =>
      have hne : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨u, Path.nil u, r⟩ = false := by
        cases h : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨u, Path.nil u, r⟩
        · rfl
        · exfalso
          have heq := (term0Eq_true_iff _ _).mp h
          cases heq
      rw [hne]; simp
    | cons a' pre' =>
      rename_i v'
      if hv : v' = v then
        subst hv
        simp only [↓reduceDIte]
        if ha : a' = a then
          subst ha
          simp only [↓reduceIte]
          have hteq : term0Eq ⟨m, Path.cons a' l0, r0⟩ ⟨mid, Path.cons a' pre', r⟩ =
              term0Eq ⟨m, l0, r0⟩ ⟨mid, pre', r⟩ := by
            simp only [term0Eq]
            if hm : m = mid then
              subst hm
              simp only [↓reduceDIte, pathEq, decide_true, Bool.true_and]
            else
              simp only [dif_neg hm]
          rw [hteq]; rfl
        else
          simp only [if_neg ha]
          have hne : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
            cases h : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨mid, Path.cons a' pre', r⟩
            · rfl
            · exfalso
              have heq := (term0Eq_true_iff _ _).mp h
              cases heq; exact ha rfl
          rw [hne]; simp
      else
        simp only [dif_neg hv]
        have hne : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
          cases h : term0Eq ⟨m, Path.cons a l0, r0⟩ ⟨mid, Path.cons a' pre', r⟩
          · rfl
          · exfalso
            have heq := (term0Eq_true_iff _ _).mp h
            cases heq; exact hv rfl
        rw [hne]; simp

private theorem d1_foxDerivPath {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : Path Q u v) (t : Term0 Q u v) :
    b0Coeff (d1 (foxDerivPath p)) t =
    (if term0Eq ⟨v, p, Path.nil v⟩ t then 1 else 0) +
    (if term0Eq ⟨u, Path.nil u, p⟩ t then -1 else 0) := by
  induction p with
  | nil u =>
    simp only [foxDerivPath, d1, b0Coeff]
    cases term0Eq ⟨u, Path.nil u, Path.nil u⟩ t <;> rfl
  | @cons u v w a rest ih =>
    simp only [foxDerivPath, d1, b0Coeff, pathComp]
    rw [d1_leftMul1, b0Coeff_leftMul0_cons]
    rcases t with ⟨mid, l, r⟩
    cases l with
    | nil _ =>
      have hne1 : term0Eq ⟨v, Path.cons a (Path.nil v), rest⟩ ⟨u, Path.nil u, r⟩ = false := by
        cases h : term0Eq ⟨v, Path.cons a (Path.nil v), rest⟩ ⟨u, Path.nil u, r⟩
        · rfl
        · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq
      have hne2 : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨u, Path.nil u, r⟩ = false := by
        cases h : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨u, Path.nil u, r⟩
        · rfl
        · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq
      rw [hne1, hne2]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, Int.add_zero]
    | @cons _ v' _ a' pre' =>
      have hne_nil : term0Eq ⟨u, Path.nil u, Path.cons a rest⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
        cases h : term0Eq ⟨u, Path.nil u, Path.cons a rest⟩ ⟨mid, Path.cons a' pre', r⟩
        · rfl
        · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq
      rw [hne_nil]
      if hv : v' = v then
        subst hv
        simp only [↓reduceDIte]
        if ha : a' = a then
          subst ha
          simp only [↓reduceIte]
          rw [ih ⟨mid, pre', r⟩]
          have h1 : term0Eq ⟨v', Path.cons a' (Path.nil v'), rest⟩ ⟨mid, Path.cons a' pre', r⟩ =
              term0Eq ⟨v', Path.nil v', rest⟩ ⟨mid, pre', r⟩ := by
            simp only [term0Eq]
            if hm : v' = mid then
              subst hm
              simp only [↓reduceDIte, pathEq, decide_true, Bool.true_and]
            else
              simp only [dif_neg hm]
          have h2 : term0Eq ⟨w, Path.cons a' rest, Path.nil w⟩ ⟨mid, Path.cons a' pre', r⟩ =
              term0Eq ⟨w, rest, Path.nil w⟩ ⟨mid, pre', r⟩ := by
            simp only [term0Eq]
            if hm : w = mid then
              subst hm
              simp only [↓reduceDIte, pathEq, decide_true, Bool.true_and]
            else
              simp only [dif_neg hm]
          rw [h1, h2]
          cases term0Eq ⟨v', Path.nil v', rest⟩ ⟨mid, pre', r⟩ <;>
            cases term0Eq ⟨w, rest, Path.nil w⟩ ⟨mid, pre', r⟩ <;> rfl
        else
          simp only [if_neg ha]
          have hne1 : term0Eq ⟨v', Path.cons a (Path.nil v'), rest⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
            cases h : term0Eq ⟨v', Path.cons a (Path.nil v'), rest⟩ ⟨mid, Path.cons a' pre', r⟩
            · rfl
            · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq; exact ha rfl
          have hne2 : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
            cases h : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨mid, Path.cons a' pre', r⟩
            · rfl
            · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq; exact ha rfl
          rw [hne1, hne2]; rfl
      else
        simp only [dif_neg hv]
        have hne1 : term0Eq ⟨v, Path.cons a (Path.nil v), rest⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
          cases h : term0Eq ⟨v, Path.cons a (Path.nil v), rest⟩ ⟨mid, Path.cons a' pre', r⟩
          · rfl
          · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq; exact hv rfl
        have hne2 : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨mid, Path.cons a' pre', r⟩ = false := by
          cases h : term0Eq ⟨w, Path.cons a rest, Path.nil w⟩ ⟨mid, Path.cons a' pre', r⟩
          · rfl
          · exfalso; have heq := (term0Eq_true_iff _ _).mp h; cases heq; exact hv rfl
        rw [hne1, hne2]; rfl

private theorem d1_foxDeriv {Q : FinQuiver} {u v : Fin Q.numVerts}
    (r : PPoly Q u v) (t : Term0 Q u v) :
    b0Coeff (d1 (foxDeriv r)) t = b0Coeff (boundary0 r) t := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, c⟩
    simp only [foxDeriv, d1_append, b0Coeff_append, d1_scale1_coeff, boundary0, b0Coeff]
    rw [d1_foxDerivPath p t, ih, Int.mul_add]
    cases term0Eq ⟨v, p, Path.nil v⟩ t <;> cases term0Eq ⟨u, Path.nil u, p⟩ t <;>
      simp [Int.add_assoc]

/-! ### Part 4: Bimodule Leibniz Rule -/

private theorem foxDerivPath_comp {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (q : Path Q v w) :
    foxDerivPath (pathComp p q) =
      rightMul1 (foxDerivPath p) q ++ leftMul1 p (foxDerivPath q) := by
  induction p with
  | nil u =>
    simp only [pathComp, foxDerivPath, rightMul1, List.map_nil, List.nil_append, leftMul1_nil]
  | @cons u v' w' a rest ih =>
    simp only [pathComp, foxDerivPath, ih, leftMul1_append]
    change (⟨u, v', a, Path.nil u, pathComp rest q⟩, 1) ::
      (leftMul1 (Path.cons a (Path.nil v')) (rightMul1 (foxDerivPath rest) q) ++
       leftMul1 (Path.cons a (Path.nil v')) (leftMul1 rest (foxDerivPath q))) =
      (⟨u, v', a, Path.nil u, pathComp rest q⟩, 1) ::
      (rightMul1 (leftMul1 (Path.cons a (Path.nil v')) (foxDerivPath rest)) q ++
       leftMul1 (Path.cons a rest) (foxDerivPath q))
    rw [rightMul1_leftMul1, ← leftMul1_comp]
    rfl

private theorem foxDeriv_polyLeftMul {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (p : Path Q u v) (r : PPoly Q v w) (t : Term1 Q u w) :
    b1Coeff (foxDeriv (polyLeftMul p r)) t =
      b1Coeff (leftMul1 p (foxDeriv r)) t +
      (r.map (fun qc => qc.2 * b1Coeff (rightMul1 (foxDerivPath p) qc.1) t)).foldr (· + ·) 0 := by
  induction r with
  | nil => simp [polyLeftMul, foxDeriv, leftMul1, b1Coeff]
  | cons hd tl ih =>
    rcases hd with ⟨q, c⟩
    simp only [polyLeftMul, List.map_cons, foxDeriv, List.foldr_cons,
      leftMul1_append, leftMul1_scale1, b1Coeff_append, b1Coeff_scale1]
    simp only [polyLeftMul] at ih
    rw [foxDerivPath_comp p q, b1Coeff_append, Int.mul_add, ih]
    -- Reassociate integer additions cleanly
    have hcomm : ∀ a b d e : Int, (a + b) + (d + e) = (b + d) + (a + e) := by
      intro a b d e
      rw [Int.add_assoc, ← Int.add_assoc b d e, Int.add_comm a (b + d + e),
          Int.add_assoc, Int.add_comm e a, ← Int.add_assoc]
    exact hcomm _ _ _ _

/-! ### Part 5: Simple-Module Reduction & Admissibility-Minimality Criterion -/

private theorem b1Coeff_leftMul1_nil {Q : FinQuiver} {u v w : Fin Q.numVerts}
    (a : Fin (Q.numArrs u v)) (x : Bimod1 Q v w) (a0 : Fin (Q.numArrs u w)) :
    b1Coeff (leftMul1 (Path.cons a (Path.nil v)) x) ⟨u, w, a0, Path.nil u, Path.nil w⟩ = 0 := by
  induction x with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨⟨s, t, ar, pre, suf⟩, c⟩
    simp only [leftMul1, List.map_cons, b1Coeff, pathComp]
    have hne : term1Eq ⟨s, t, ar, Path.cons a pre, suf⟩ ⟨u, w, a0, Path.nil u, Path.nil w⟩ = false := by
      apply term1Eq_false_of_ne
      intro heq
      cases heq
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    exact ih

private theorem simpRed1_foxDerivPath {Q : FinQuiver} {u v : Fin Q.numVerts}
    (p : Path Q u v) (a : Fin (Q.numArrs u v)) :
    simpRed1 (foxDerivPath p) a = if pathEq p (Path.cons a (Path.nil v)) then 1 else 0 := by
  cases p with
  | nil u =>
    simp only [simpRed1, foxDerivPath, b1Coeff, pathEq]
    rfl
  | @cons u v' _ a' rest =>
    simp only [simpRed1, foxDerivPath, b1Coeff]
    rw [b1Coeff_leftMul1_nil, Int.add_zero]
    cases rest with
    | nil _ =>
      have heq : term1Eq ⟨u, v, a', Path.nil u, Path.nil v⟩ ⟨u, v, a, Path.nil u, Path.nil v⟩ =
          pathEq (Path.cons a' (Path.nil v)) (Path.cons a (Path.nil v)) := by
        simp only [term1Eq, pathEq, ↓reduceDIte, Bool.and_true]
      rw [heq]
    | cons b rest' =>
      have hne1 : term1Eq ⟨u, v', a', Path.nil u, Path.cons b rest'⟩
          ⟨u, v, a, Path.nil u, Path.nil v⟩ = false := by
        apply term1Eq_false_of_ne; intro h; cases h
      have hne2 : pathEq (Path.cons a' (Path.cons b rest')) (Path.cons a (Path.nil v)) = false := by
        apply pathEq_false_of_ne; intro h; cases h
      rw [hne1, hne2]

private theorem simpRed1_foxDeriv {Q : FinQuiver} {u v : Fin Q.numVerts}
    (r : PPoly Q u v) (a : Fin (Q.numArrs u v)) :
    simpRed1 (foxDeriv r) a = pCoeff r (Path.cons a (Path.nil v)) := by
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, c⟩
    simp only [simpRed1, foxDeriv, b1Coeff_append, b1Coeff_scale1, pCoeff]
    have h1 := simpRed1_foxDerivPath p a
    simp only [simpRed1] at h1 ih
    rw [h1, ih]
    cases pathEq p (Path.cons a (Path.nil v)) <;> simp

private theorem admissible_imp_inRadBimod1 {Q : FinQuiver} {u v : Fin Q.numVerts}
    {r : PPoly Q u v} (hadm : IsAdmissiblePoly r) : InRadBimod1 (foxDeriv r) := by
  intro a
  rw [simpRed1_foxDeriv]
  exact hadm (Path.cons a (Path.nil v)) (by simp [pathLen])

/-! ### Part 6: Concrete Non-Degenerate Positive & Counterexample Witnesses -/

private theorem witness_A3 :
    ∃ (r : PPoly quiverA3 ⟨0, by decide⟩ ⟨2, by decide⟩)
      (t : Term1 quiverA3 ⟨0, by decide⟩ ⟨2, by decide⟩),
      IsAdmissiblePoly r ∧ InRadBimod1 (foxDeriv r) ∧ b1Coeff (foxDeriv r) t ≠ 0 := by
  let v0 : Fin quiverA3.numVerts := ⟨0, by decide⟩
  let v1 : Fin quiverA3.numVerts := ⟨1, by decide⟩
  let v2 : Fin quiverA3.numVerts := ⟨2, by decide⟩
  let a01 : Fin (quiverA3.numArrs v0 v1) := ⟨0, by decide⟩
  let a12 : Fin (quiverA3.numArrs v1 v2) := ⟨0, by decide⟩
  let p02 : Path quiverA3 v0 v2 := Path.cons a01 (Path.cons a12 (Path.nil v2))
  let r : PPoly quiverA3 v0 v2 := [(p02, 1)]
  let t : Term1 quiverA3 v0 v2 := ⟨v0, v1, a01, Path.nil v0, Path.cons a12 (Path.nil v2)⟩
  refine ⟨r, t, ?_, ?_, ?_⟩
  · intro p hp
    simp only [r, pCoeff]
    have hne : p02 ≠ p := by
      intro heq; subst heq; exact absurd hp (by decide)
    rw [pathEq_false_of_ne hne]; rfl
  · intro a
    exact Fin.elim0 a
  · decide

private theorem witness_Loop1 :
    ∃ (r : PPoly quiverLoop1 ⟨0, by decide⟩ ⟨0, by decide⟩)
      (t : Term1 quiverLoop1 ⟨0, by decide⟩ ⟨0, by decide⟩),
      IsAdmissiblePoly r ∧ InRadBimod1 (foxDeriv r) ∧ b1Coeff (foxDeriv r) t ≠ 0 := by
  let v0 : Fin quiverLoop1.numVerts := ⟨0, by decide⟩
  let x : Fin (quiverLoop1.numArrs v0 v0) := ⟨0, by decide⟩
  let x2 : Path quiverLoop1 v0 v0 := Path.cons x (Path.cons x (Path.nil v0))
  let r : PPoly quiverLoop1 v0 v0 := [(x2, 1)]
  let t : Term1 quiverLoop1 v0 v0 := ⟨v0, v0, x, Path.nil v0, Path.cons x (Path.nil v0)⟩
  refine ⟨r, t, ?_, ?_, ?_⟩
  · intro p hp
    simp only [r, pCoeff]
    have hne : x2 ≠ p := by
      intro heq; subst heq; exact absurd hp (by decide)
    rw [pathEq_false_of_ne hne]; rfl
  · intro a
    rw [simpRed1_foxDeriv]
    simp only [r, pCoeff]
    have hne : x2 ≠ Path.cons a (Path.nil v0) := by
      intro heq
      have hlen : pathLen x2 = pathLen (Path.cons a (Path.nil v0)) := congrArg pathLen heq
      change 2 = 1 at hlen
      exact absurd hlen (by decide)
    rw [pathEq_false_of_ne hne]; rfl
  · decide

private theorem witness_A2_nonadmissible :
    ∃ (r : PPoly quiverA2 ⟨0, by decide⟩ ⟨1, by decide⟩),
      ¬ InRadBimod1 (foxDeriv r) := by
  let v0 : Fin quiverA2.numVerts := ⟨0, by decide⟩
  let v1 : Fin quiverA2.numVerts := ⟨1, by decide⟩
  let a01 : Fin (quiverA2.numArrs v0 v1) := ⟨0, by decide⟩
  let r : PPoly quiverA2 v0 v1 := [(Path.cons a01 (Path.nil v1), 1)]
  refine ⟨r, ?_⟩
  intro hrad
  have h0 := hrad a01
  rw [simpRed1_foxDeriv] at h0
  exact absurd h0 (by decide)

end OMA.P_mo_200149

open OMA.S_mo_200149 in
theorem OMA.solution : type_of% @OMA.S_mo_200149.main :=
  ⟨fun _ _ _ r t => OMA.P_mo_200149.d1_foxDeriv r t,
   fun _ _ _ _ p q => OMA.P_mo_200149.foxDerivPath_comp p q,
   fun _ _ _ _ p r t => OMA.P_mo_200149.foxDeriv_polyLeftMul p r t,
   fun _ _ _ r a => OMA.P_mo_200149.simpRed1_foxDeriv r a,
   fun _ _ _ _ hadm => OMA.P_mo_200149.admissible_imp_inRadBimod1 hadm,
   OMA.P_mo_200149.witness_A3,
   OMA.P_mo_200149.witness_Loop1,
   OMA.P_mo_200149.witness_A2_nonadmissible⟩
