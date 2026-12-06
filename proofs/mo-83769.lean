import OMAStatements.S_mo_83769


/- PLAN (multi-session handover; keep updated)

Notation: P = positiveCompletion K, G = integerCompletion K, cp = completionPoint,
J_k = matObj (shiftM k) (nilpotent k×k shift, mark n = J^n), resObj j = group object j viewed
as positive object (mark ∘ embPZ), resMap : P → G restriction (multiplicative, resMap (cp n) = pTIC n).
Inf x := ∀ k, x_{J_k} = 0.

DONE: compat, closure_lemma, agree, agree2 (product form), agreeSum (sum form), matrix test
objects (matAS, matObj, mpt), shiftM_pow, completionPoint_injective, completionPoint_mul,
main_of_stubs, exists_embed (from S5–S8), not_Inf_cp (S6), cp_of_not_Inf (S5),
eval_decomp, resMap_inj (S7, from STUB decomp).

STATUS: COMPLETE — all stubs proved (decomp, resMap_surj via X0/val), VERIFIED_PASS.
-/

namespace OMA.S_mo_83769

lemma eval_bind {σ τ : Type*} {K : Type*} [CommRing K] (x : τ → K) (f : σ → MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    MvPolynomial.eval x (MvPolynomial.bind₁ f p) = MvPolynomial.eval (fun i => MvPolynomial.eval x (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma compat {K : Type*} [Field K] {D : Type*} [Semigroup D] {elig : AffineSemigroup K → Prop}
    (x : completion (D := D) elig) (t : Transition (D := D) elig) :
    t.hom (x.1 t.source) = x.1 t.destination :=
  MulHom.mem_eqLocus.mp (Subsemigroup.mem_iInf.mp x.2 t)


section closure
variable {K : Type*} [Field K] {D : Type*} [Semigroup D]

/-- polynomials vanishing on the marks -/
def vanish (i : TestObject K D (fun _ => True)) : Set (MvPolynomial (Fin i.target.space.dim) K) :=
  {g | ∀ d, MvPolynomial.eval (i.mark d).val g = 0}

lemma mulPoly (S : AffineSemigroup K) : ∃ P : Fin S.space.dim → MvPolynomial (Fin S.space.dim ⊕ Fin S.space.dim) K,
    ∀ x y : S.space.points, ∀ j, MvPolynomial.eval (Sum.elim x.val y.val) (P j) = (x * y).val j := by
  choose P hP using S.regularMul
  exact ⟨P, fun x y j => hP j x y⟩

lemma closure_mem_S (i : TestObject K D (fun _ => True)) (y : Fin i.target.space.dim → K)
    (hy : ∀ g ∈ vanish i, MvPolynomial.eval y g = 0) : y ∈ i.target.space.points := by
  obtain ⟨E, hE⟩ := i.target.space.closed
  have key : ∀ z ∈ i.target.space.points, ∀ p ∈ E, MvPolynomial.eval z p = 0 := by
    intro z hz; rw [hE] at hz; exact hz
  rw [hE]
  intro p hp
  exact hy p (fun d => key _ (i.mark d).2 p hp)

end closure

section closure2
variable {K : Type*} [Field K] {D : Type*} [Semigroup D]
open MvPolynomial

noncomputable def leftP {n : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin n) K) (a : Fin n → K)
    (g : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  bind₁ (fun j => bind₁ (Sum.elim (fun k => C (a k)) X) (P j)) g

noncomputable def rightP {n : ℕ} (P : Fin n → MvPolynomial (Fin n ⊕ Fin n) K) (a : Fin n → K)
    (g : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) K :=
  bind₁ (fun j => bind₁ (Sum.elim X (fun k => C (a k))) (P j)) g

lemma eval_leftP (S : AffineSemigroup K) (P : Fin S.space.dim → MvPolynomial (Fin S.space.dim ⊕ Fin S.space.dim) K)
    (hP : ∀ x y : S.space.points, ∀ j, MvPolynomial.eval (Sum.elim x.val y.val) (P j) = (x * y).val j)
    (a z : S.space.points) (g : MvPolynomial (Fin S.space.dim) K) :
    eval z.val (leftP P a.val g) = eval (a * z).val g := by
  unfold leftP
  rw [eval_bind]
  congr 2
  funext j
  rw [eval_bind, ← hP a z j]
  congr 2
  funext k
  cases k <;> simp

lemma eval_rightP (S : AffineSemigroup K) (P : Fin S.space.dim → MvPolynomial (Fin S.space.dim ⊕ Fin S.space.dim) K)
    (hP : ∀ x y : S.space.points, ∀ j, MvPolynomial.eval (Sum.elim x.val y.val) (P j) = (x * y).val j)
    (a z : S.space.points) (g : MvPolynomial (Fin S.space.dim) K) :
    eval z.val (rightP P a.val g) = eval (z * a).val g := by
  unfold rightP
  rw [eval_bind]
  congr 2
  funext j
  rw [eval_bind, ← hP z a j]
  congr 2
  funext k
  cases k <;> simp

lemma closure_mul (i : TestObject K D (fun _ => True)) (y z : i.target.space.points)
    (hy : ∀ g ∈ vanish i, eval y.val g = 0) (hz : ∀ g ∈ vanish i, eval z.val g = 0) :
    ∀ g ∈ vanish i, eval (y * z).val g = 0 := by
  obtain ⟨P, hP⟩ := mulPoly i.target
  have ha : ∀ d, ∀ w : i.target.space.points, (∀ g ∈ vanish i, eval w.val g = 0) →
      ∀ g ∈ vanish i, eval (i.mark d * w).val g = 0 := by
    intro d w hw g hg
    rw [← eval_leftP i.target P hP]
    apply hw
    intro e
    rw [eval_leftP i.target P hP, ← map_mul]
    exact hg _
  intro g hg
  rw [← eval_rightP i.target P hP]
  apply hy
  intro e
  rw [eval_rightP i.target P hP]
  exact ha e z hz g hg

end closure2

section closure3
variable {K : Type*} [Field K] {D : Type*} [Semigroup D]
open MvPolynomial

def clSet (i : TestObject K D (fun _ => True)) : AffineSet K where
  dim := i.target.space.dim
  points := {y | ∀ g ∈ vanish i, eval y g = 0}
  closed := ⟨vanish i, rfl⟩

def clIncl (i : TestObject K D (fun _ => True)) (y : (clSet i).points) : i.target.space.points :=
  ⟨y.1, closure_mem_S i y.1 y.2⟩

instance clMul (i : TestObject K D (fun _ => True)) : Mul (clSet i).points where
  mul a b := ⟨(clIncl i a * clIncl i b).1, closure_mul i _ _ a.2 b.2⟩

lemma clIncl_mul (i : TestObject K D (fun _ => True)) (a b : (clSet i).points) :
    clIncl i (a * b) = clIncl i a * clIncl i b := rfl

lemma clIncl_inj (i : TestObject K D (fun _ => True)) : Function.Injective (clIncl i) := by
  intro a b h
  apply Subtype.ext
  have := congrArg Subtype.val h
  exact this

instance clSemi (i : TestObject K D (fun _ => True)) : Semigroup (clSet i).points where
  mul_assoc a b c := by
    apply clIncl_inj i
    simp only [clIncl_mul, mul_assoc]

def clAS (i : TestObject K D (fun _ => True)) : AffineSemigroup K where
  space := clSet i
  semigroup := clSemi i
  regularMul := by
    obtain ⟨P, hP⟩ := mulPoly i.target
    intro j
    refine ⟨P j, fun x y => ?_⟩
    exact hP (clIncl i x) (clIncl i y) j

def clObj (i : TestObject K D (fun _ => True)) : TestObject K D (fun _ => True) where
  target := clAS i
  allowed := trivial
  mark := {
    toFun := fun d => (⟨(i.mark d).1, fun g hg => hg d⟩ : (clSet i).points)
    map_mul' := by
      intro a b
      apply clIncl_inj i
      show i.mark (a * b) = _
      rw [map_mul]
      rfl }

def clTrans (i : TestObject K D (fun _ => True)) : Transition (K := K) (D := D) (fun _ => True) where
  source := clObj i
  destination := i
  hom := { toFun := clIncl i, map_mul' := clIncl_mul i }
  regular := fun j => ⟨(X j : MvPolynomial (Fin i.target.space.dim) K), fun x => eval_X (f := x.val) (n := j)⟩
  commutes := fun _ => rfl

lemma closure_lemma (x : completion (D := D) (fun _ => True)) (i : TestObject K D (fun _ => True))
    (g : MvPolynomial (Fin i.target.space.dim) K) (hg : ∀ d, eval (i.mark d).val g = 0) :
    eval (x.1 i).val g = 0 := by
  have h : clIncl i (x.1 (clObj i)) = x.1 i := compat x (clTrans i)
  rw [← h]
  exact (x.1 (clObj i)).2 g hg

end closure3

section prod
variable {K : Type*} [Field K]
open MvPolynomial

def pl {a b : ℕ} (z : Fin (a + b) → K) : Fin a → K := fun k => z (Fin.castAdd b k)
def pr {a b : ℕ} (z : Fin (a + b) → K) : Fin b → K := fun k => z (Fin.natAdd a k)

def prodSet (A B : AffineSet K) : AffineSet K where
  dim := A.dim + B.dim
  points := {z | pl z ∈ A.points ∧ pr z ∈ B.points}
  closed := by
    obtain ⟨E1, h1⟩ := A.closed
    obtain ⟨E2, h2⟩ := B.closed
    refine ⟨rename (Fin.castAdd B.dim) '' E1 ∪ rename (Fin.natAdd A.dim) '' E2, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    rw [h1, h2]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ha, hb⟩ p (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · rw [eval_rename]; exact ha q hq
      · rw [eval_rename]; exact hb q hq
    · intro h
      exact ⟨fun q hq => by rw [← h _ (Or.inl ⟨q, hq, rfl⟩), eval_rename]; rfl,
        fun q hq => by rw [← h _ (Or.inr ⟨q, hq, rfl⟩), eval_rename]; rfl⟩

def join {a b : ℕ} (x : Fin a → K) (y : Fin b → K) : Fin (a + b) → K := Fin.append x y

omit [Field K] in
lemma pl_join {a b : ℕ} (x : Fin a → K) (y : Fin b → K) : pl (join x y) = x := by
  funext k; simp [pl, join]
omit [Field K] in
lemma pr_join {a b : ℕ} (x : Fin a → K) (y : Fin b → K) : pr (join x y) = y := by
  funext k; simp [pr, join]

end prod

section prod2
variable {K : Type*} [Field K]
open MvPolynomial

def toPair (S T : AffineSemigroup K) (z : (prodSet S.space T.space).points) :
    S.space.points × T.space.points := (⟨pl z.1, z.2.1⟩, ⟨pr z.1, z.2.2⟩)

def ofPair (S T : AffineSemigroup K) (p : S.space.points × T.space.points) :
    (prodSet S.space T.space).points :=
  ⟨join p.1.1 p.2.1, by
    refine ⟨?_, ?_⟩
    · show pl (join _ _) ∈ _; rw [pl_join]; exact p.1.2
    · show pr (join _ _) ∈ _; rw [pr_join]; exact p.2.2⟩

lemma toPair_ofPair (S T : AffineSemigroup K) (p : S.space.points × T.space.points) :
    toPair S T (ofPair S T p) = p := by
  ext <;> simp [toPair, ofPair, pl_join, pr_join]

lemma ofPair_toPair (S T : AffineSemigroup K) (z : (prodSet S.space T.space).points) :
    ofPair S T (toPair S T z) = z := by
  apply Subtype.ext
  show join (pl z.1) (pr z.1) = z.1
  funext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp [join, pl, pr]

instance prodSemi (S T : AffineSemigroup K) : Semigroup (prodSet S.space T.space).points where
  mul z w := ofPair S T (toPair S T z * toPair S T w)
  mul_assoc a b c := by
    show ofPair S T (toPair S T (ofPair S T (toPair S T a * toPair S T b)) * toPair S T c) =
      ofPair S T (toPair S T a * toPair S T (ofPair S T (toPair S T b * toPair S T c)))
    rw [toPair_ofPair, toPair_ofPair, mul_assoc]

lemma prod_mul_val (S T : AffineSemigroup K) (z w : (prodSet S.space T.space).points) :
    (z * w).1 = join ((⟨pl z.1, z.2.1⟩ : S.space.points) * ⟨pl w.1, w.2.1⟩).1
        ((⟨pr z.1, z.2.2⟩ : T.space.points) * ⟨pr w.1, w.2.2⟩).1 := rfl

def prodAS (S T : AffineSemigroup K) : AffineSemigroup K where
  space := prodSet S.space T.space
  semigroup := prodSemi S T
  regularMul := by
    obtain ⟨P, hP⟩ := mulPoly S
    obtain ⟨Q, hQ⟩ := mulPoly T
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · refine ⟨rename (Sum.map (Fin.castAdd T.space.dim) (Fin.castAdd T.space.dim)) (P k), fun x y => ?_⟩
      erw [eval_rename, prod_mul_val]
      have := hP ⟨pl x.1, x.2.1⟩ ⟨pl y.1, y.2.1⟩ k
      convert this using 3
      · funext l; cases l <;> rfl
      · simp [join]
    · refine ⟨rename (Sum.map (Fin.natAdd S.space.dim) (Fin.natAdd S.space.dim)) (Q k), fun x y => ?_⟩
      erw [eval_rename, prod_mul_val]
      have := hQ ⟨pr x.1, x.2.2⟩ ⟨pr y.1, y.2.2⟩ k
      convert this using 3
      · funext l; cases l <;> rfl
      · simp [join]

end prod2

section prod3
variable {K : Type*} [Field K] {D : Type*} [Semigroup D]
open MvPolynomial

def prodObj (i j : TestObject K D (fun _ => True)) : TestObject K D (fun _ => True) where
  target := prodAS i.target j.target
  allowed := trivial
  mark := {
    toFun := fun d => ofPair i.target j.target (i.mark d, j.mark d)
    map_mul' := by
      intro a b
      show _ = ofPair i.target j.target (toPair i.target j.target (ofPair _ _ _) * toPair _ _ (ofPair _ _ _))
      rw [toPair_ofPair, toPair_ofPair, map_mul, map_mul]; rfl }

def fstTrans (i j : TestObject K D (fun _ => True)) : Transition (K := K) (D := D) (fun _ => True) where
  source := prodObj i j
  destination := i
  hom := { toFun := fun z => (toPair i.target j.target z).1
           map_mul' := fun z w => by
             show (toPair _ _ (ofPair _ _ _)).1 = _
             rw [toPair_ofPair]; rfl }
  regular := fun k => ⟨(X (Fin.castAdd j.target.space.dim k) : MvPolynomial (Fin (i.target.space.dim + j.target.space.dim)) K),
    fun x => eval_X (f := x.val) (n := Fin.castAdd j.target.space.dim k)⟩
  commutes := fun d => by
    show (toPair _ _ (ofPair _ _ _)).1 = _
    rw [toPair_ofPair]

def sndTrans (i j : TestObject K D (fun _ => True)) : Transition (K := K) (D := D) (fun _ => True) where
  source := prodObj i j
  destination := j
  hom := { toFun := fun z => (toPair i.target j.target z).2
           map_mul' := fun z w => by
             show (toPair _ _ (ofPair _ _ _)).2 = _
             rw [toPair_ofPair]; rfl }
  regular := fun k => ⟨(X (Fin.natAdd i.target.space.dim k) : MvPolynomial (Fin (i.target.space.dim + j.target.space.dim)) K),
    fun x => eval_X (f := x.val) (n := Fin.natAdd i.target.space.dim k)⟩
  commutes := fun d => by
    show (toPair _ _ (ofPair _ _ _)).2 = _
    rw [toPair_ofPair]

/-- Agreement lemma: polynomial identities between marks pass to completion points. -/
lemma agree (x : completion (D := D) (fun _ => True)) (i j : TestObject K D (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) (f' : MvPolynomial (Fin j.target.space.dim) K)
    (h : ∀ d, eval (i.mark d).val f = eval (j.mark d).val f') :
    eval (x.1 i).val f = eval (x.1 j).val f' := by
  have h1 : (toPair i.target j.target (x.1 (prodObj i j))).1 = x.1 i := compat x (fstTrans i j)
  have h2 : (toPair i.target j.target (x.1 (prodObj i j))).2 = x.1 j := compat x (sndTrans i j)
  let g : MvPolynomial (Fin (i.target.space.dim + j.target.space.dim)) K :=
    rename (Fin.castAdd j.target.space.dim) f - rename (Fin.natAdd i.target.space.dim) f'
  have ev : ∀ z : Fin (i.target.space.dim + j.target.space.dim) → K,
      eval z g = eval (pl z) f - eval (pr z) f' := by
    intro z; simp only [g, map_sub, eval_rename]; rfl
  have key := closure_lemma x (prodObj i j) g (by
    intro d
    have e1 := ev (((prodObj i j).mark d).val)
    have e2 : pl (((prodObj i j).mark d).val) = (i.mark d).val := pl_join _ _
    have e3 : pr (((prodObj i j).mark d).val) = (j.mark d).val := pr_join _ _
    rw [e2, e3, h d, sub_self] at e1
    exact e1)
  have e1 := (ev ((x.1 (prodObj i j)).val)).symm.trans key
  have : eval (pl (x.1 (prodObj i j)).val) f = eval (pr (x.1 (prodObj i j)).val) f' :=
    sub_eq_zero.mp e1
  rw [← h1, ← h2]
  exact this

/-- Product agreement: `f(markᵢ) * g(markⱼ) = h(markⱼ)` passes to completion points. -/
lemma agree2 (x : completion (D := D) (fun _ => True)) (i j : TestObject K D (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) (g h : MvPolynomial (Fin j.target.space.dim) K)
    (hfg : ∀ d, eval (i.mark d).val f * eval (j.mark d).val g = eval (j.mark d).val h) :
    eval (x.1 i).val f * eval (x.1 j).val g = eval (x.1 j).val h := by
  have h1 : (toPair i.target j.target (x.1 (prodObj i j))).1 = x.1 i := compat x (fstTrans i j)
  have h2 : (toPair i.target j.target (x.1 (prodObj i j))).2 = x.1 j := compat x (sndTrans i j)
  let q : MvPolynomial (Fin (i.target.space.dim + j.target.space.dim)) K :=
    rename (Fin.castAdd j.target.space.dim) f * rename (Fin.natAdd i.target.space.dim) g -
      rename (Fin.natAdd i.target.space.dim) h
  have ev : ∀ z : Fin (i.target.space.dim + j.target.space.dim) → K,
      eval z q = eval (pl z) f * eval (pr z) g - eval (pr z) h := by
    intro z; simp only [q, map_sub, map_mul, eval_rename]; rfl
  have key := closure_lemma x (prodObj i j) q (by
    intro d
    have e1 := ev (((prodObj i j).mark d).val)
    have e2 : pl (((prodObj i j).mark d).val) = (i.mark d).val := pl_join _ _
    have e3 : pr (((prodObj i j).mark d).val) = (j.mark d).val := pr_join _ _
    rw [e2, e3, hfg d, sub_self] at e1
    exact e1)
  have e1 := (ev ((x.1 (prodObj i j)).val)).symm.trans key
  rw [← h1, ← h2]
  exact sub_eq_zero.mp e1

/-- Sum agreement: `f(markᵢ) = g(markⱼ) + h(mark_J)` passes to completion points. -/
lemma agreeSum (x : completion (D := D) (fun _ => True)) (i j J : TestObject K D (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) (g : MvPolynomial (Fin j.target.space.dim) K)
    (h : MvPolynomial (Fin J.target.space.dim) K)
    (hd : ∀ d, eval (i.mark d).val f = eval (j.mark d).val g + eval (J.mark d).val h) :
    eval (x.1 i).val f = eval (x.1 j).val g + eval (x.1 J).val h := by
  have h1 : (toPair j.target J.target (x.1 (prodObj j J))).1 = x.1 j := compat x (fstTrans j J)
  have h2 : (toPair j.target J.target (x.1 (prodObj j J))).2 = x.1 J := compat x (sndTrans j J)
  let q : MvPolynomial (Fin (j.target.space.dim + J.target.space.dim)) K :=
    rename (Fin.castAdd J.target.space.dim) g + rename (Fin.natAdd j.target.space.dim) h
  have ev : ∀ z : Fin (j.target.space.dim + J.target.space.dim) → K,
      eval z q = eval (pl z) g + eval (pr z) h := by
    intro z; simp only [q, map_add, eval_rename]; rfl
  have key := agree x i (prodObj j J) f q (by
    intro d
    have e1 := ev (((prodObj j J).mark d).val)
    have e2 : pl (((prodObj j J).mark d).val) = (j.mark d).val := pl_join _ _
    have e3 : pr (((prodObj j J).mark d).val) = (J.mark d).val := pr_join _ _
    rw [e2, e3] at e1
    rw [hd d]
    exact e1.symm)
  have e1 := key.trans (ev ((x.1 (prodObj j J)).val))
  rw [← h1, ← h2]
  exact e1

end prod3

section mat
variable {K : Type*} [Field K]
open MvPolynomial

def toM {k : ℕ} (v : Fin (k * k) → K) : Matrix (Fin k) (Fin k) K :=
  fun i j => v (finProdFinEquiv (i, j))
def toV {k : ℕ} (M : Matrix (Fin k) (Fin k) K) : Fin (k * k) → K :=
  fun r => M (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

omit [Field K] in
lemma toM_toV {k : ℕ} (M : Matrix (Fin k) (Fin k) K) : toM (toV M) = M := by
  funext i j; simp [toM, toV]

def matSet (K : Type*) [Field K] (k : ℕ) : AffineSet K where
  dim := k * k
  points := Set.univ
  closed := ⟨∅, by ext; simp⟩

instance matSemi (k : ℕ) : Semigroup (matSet K k).points where
  mul a b := ⟨toV (toM a.1 * toM b.1), trivial⟩
  mul_assoc a b c := by
    apply Subtype.ext
    show toV (toM (toV (toM a.1 * toM b.1)) * toM c.1) = toV (toM a.1 * toM (toV (toM b.1 * toM c.1)))
    rw [toM_toV, toM_toV, mul_assoc]

lemma matSemi_mul_val (k : ℕ) (a b : (matSet K k).points) :
    (a * b).1 = toV (toM a.1 * toM b.1) := rfl

noncomputable def matPoly (K : Type*) [Field K] (k : ℕ) (r : Fin (k * k)) :
    MvPolynomial (Fin (k * k) ⊕ Fin (k * k)) K :=
  ∑ l : Fin k, X (Sum.inl (finProdFinEquiv ((finProdFinEquiv.symm r).1, l))) *
      X (Sum.inr (finProdFinEquiv (l, (finProdFinEquiv.symm r).2)))

lemma eval_matPoly {k : ℕ} (r : Fin (k * k)) (x y : Fin (k * k) → K) :
    eval (Sum.elim x y) (matPoly K k r) = toV (toM x * toM y) r := by
  simp [matPoly, toV, toM, Matrix.mul_apply]

def matAS (K : Type*) [Field K] (k : ℕ) : AffineSemigroup K where
  space := matSet K k
  semigroup := matSemi k
  regularMul := fun r => ⟨matPoly K k r, fun x y => eval_matPoly r x.1 y.1⟩

/-- the embedding of matrices as points -/
def mpt {k : ℕ} (M : Matrix (Fin k) (Fin k) K) : (matAS K k).space.points := ⟨toV M, trivial⟩

lemma mpt_mul {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) : mpt M * mpt N = mpt (M * N) := by
  apply Subtype.ext
  show toV (toM (toV M) * toM (toV N)) = toV (M * N)
  rw [toM_toV, toM_toV]

def matObj {k : ℕ} (A : Matrix (Fin k) (Fin k) K) : TestObject K Positive (fun _ => True) where
  target := matAS K k
  allowed := trivial
  mark := {
    toFun := fun n => mpt (A ^ (n.toAdd : ℕ))
    map_mul' := by
      intro a b
      rw [mpt_mul, ← pow_add]
      rfl }

lemma matObj_mark {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (n : Positive) :
    (matObj A).mark n = mpt (A ^ (n.toAdd : ℕ)) := rfl

end mat

section gl
variable {K : Type*} [Field K]
open MvPolynomial

omit [Field K] in
lemma toV_toM {k : ℕ} (v : Fin (k * k) → K) : toV (toM v) = v := by
  funext r; simp only [toV, toM, Prod.mk.eta, Equiv.apply_symm_apply]

lemma toM_zero {k : ℕ} : toM (0 : Fin (k * k) → K) = 0 := by
  funext i j; rfl

noncomputable def glEq (k : ℕ) (r : Fin (k * k)) : MvPolynomial (Fin (k * k + k * k)) K :=
  (∑ l : Fin k, X (Fin.castAdd (k * k) (finProdFinEquiv ((finProdFinEquiv.symm r).1, l))) *
     X (Fin.natAdd (k * k) (finProdFinEquiv (l, (finProdFinEquiv.symm r).2)))) -
  C ((1 : Matrix (Fin k) (Fin k) K) (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2)

lemma eval_glEq (k : ℕ) (r : Fin (k * k)) (z : Fin (k * k + k * k) → K) :
    eval z (glEq k r) = toV (toM (pl z) * toM (pr z) - 1) r := by
  simp only [glEq, toV, toM, pl, pr, Matrix.mul_apply, map_sub, map_sum, map_mul, eval_X, eval_C,
    Matrix.sub_apply]

def glSet (K : Type*) [Field K] (k : ℕ) : AffineSet K where
  dim := k * k + k * k
  points := {z | toM (pl z) * toM (pr z) = 1}
  closed := ⟨Set.range (glEq k), by
    ext z
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, eval_glEq]
    constructor
    · intro h r; rw [h, sub_self]; rfl
    · intro h
      have e : toV (toM (pl z) * toM (pr z) - 1) = 0 := funext h
      have := congrArg toM e
      rw [toM_toV, toM_zero] at this
      exact sub_eq_zero.mp this⟩

def gM {k : ℕ} (z : (glSet K k).points) : Matrix (Fin k) (Fin k) K := toM (pl z.1)
def gN {k : ℕ} (z : (glSet K k).points) : Matrix (Fin k) (Fin k) K := toM (pr z.1)

lemma gM_gN {k : ℕ} (z : (glSet K k).points) : gM z * gN z = 1 := z.2

lemma gN_gM {k : ℕ} (z : (glSet K k).points) : gN z * gM z = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (gM_gN z)

def glPt {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) (h : M * N = 1) : (glSet K k).points :=
  ⟨join (toV M) (toV N), by
    show toM (pl (join _ _)) * toM (pr (join _ _)) = 1
    rw [pl_join, pr_join, toM_toV, toM_toV, h]⟩

lemma gM_glPt {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) (h : M * N = 1) : gM (glPt M N h) = M := by
  simp only [gM, glPt, pl_join, toM_toV]
lemma gN_glPt {k : ℕ} (M N : Matrix (Fin k) (Fin k) K) (h : M * N = 1) : gN (glPt M N h) = N := by
  simp only [gN, glPt, pr_join, toM_toV]

lemma gl_ext {k : ℕ} (z w : (glSet K k).points) (h1 : gM z = gM w) (h2 : gN z = gN w) : z = w := by
  apply Subtype.ext
  have e1 : pl z.1 = pl w.1 := by rw [← toV_toM (pl z.1), ← toV_toM (pl w.1)]; exact congrArg toV h1
  have e2 : pr z.1 = pr w.1 := by rw [← toV_toM (pr z.1), ← toV_toM (pr w.1)]; exact congrArg toV h2
  funext r
  refine Fin.addCases (fun a => ?_) (fun a => ?_) r
  · exact congrFun e1 a
  · exact congrFun e2 a

instance glMul (k : ℕ) : Mul (glSet K k).points where
  mul z w := glPt (gM z * gM w) (gN w * gN z) (by
    rw [mul_assoc, ← mul_assoc (gM w), gM_gN, one_mul, gM_gN])

instance glOne (k : ℕ) : One (glSet K k).points where
  one := glPt 1 1 (mul_one 1)

instance glInv (k : ℕ) : Inv (glSet K k).points where
  inv z := glPt (gN z) (gM z) (gN_gM z)

lemma gM_mul {k : ℕ} (z w : (glSet K k).points) : gM (z * w) = gM z * gM w := gM_glPt _ _ _
lemma gN_mul {k : ℕ} (z w : (glSet K k).points) : gN (z * w) = gN w * gN z := gN_glPt _ _ _

lemma gl_one_mul {k : ℕ} (a : (glSet K k).points) : 1 * a = a := by
  apply gl_ext
  · rw [gM_mul]
    show gM (glPt 1 1 (mul_one 1)) * _ = _
    rw [gM_glPt, one_mul]
  · rw [gN_mul]
    show _ * gN (glPt 1 1 (mul_one 1)) = _
    rw [gN_glPt, mul_one]

lemma gl_inv_mul {k : ℕ} (a : (glSet K k).points) : a⁻¹ * a = 1 := by
  apply gl_ext
  · rw [gM_mul]
    show gM (glPt (gN a) (gM a) (gN_gM a)) * _ = gM (glPt 1 1 (mul_one 1))
    rw [gM_glPt, gM_glPt, gN_gM]
  · rw [gN_mul]
    show _ * gN (glPt (gN a) (gM a) (gN_gM a)) = gN (glPt 1 1 (mul_one 1))
    rw [gN_glPt, gN_glPt, gN_gM]

instance glGroup (k : ℕ) : Group (glSet K k).points :=
  Group.ofLeftAxioms
    (fun a b c => gl_ext _ _ (by simp only [gM_mul, mul_assoc]) (by simp only [gN_mul, mul_assoc]))
    gl_one_mul gl_inv_mul

lemma gl_val_castAdd {k : ℕ} (z : (glSet K k).points) (r : Fin (k * k)) :
    z.1 (Fin.castAdd (k * k) r) = toV (gM z) r := by
  rw [gM, toV_toM]; rfl

lemma gl_val_natAdd {k : ℕ} (z : (glSet K k).points) (r : Fin (k * k)) :
    z.1 (Fin.natAdd (k * k) r) = toV (gN z) r := by
  rw [gN, toV_toM]; rfl

lemma eval_glP1 {k : ℕ} (x y : Fin (k * k + k * k) → K) (r : Fin (k * k)) :
    eval (Sum.elim x y) (rename (Sum.map (Fin.castAdd (k * k)) (Fin.castAdd (k * k))) (matPoly K k r)) =
      toV (toM (pl x) * toM (pl y)) r := by
  rw [eval_rename]
  have e : (Sum.elim x y ∘ Sum.map (Fin.castAdd (k * k)) (Fin.castAdd (k * k))) =
      Sum.elim (pl x) (pl y) := by funext s; cases s <;> rfl
  rw [e, eval_matPoly]

lemma eval_glP2 {k : ℕ} (x y : Fin (k * k + k * k) → K) (r : Fin (k * k)) :
    eval (Sum.elim x y) (rename (fun s => Sum.swap (Sum.map (Fin.natAdd (k * k)) (Fin.natAdd (k * k)) s))
      (matPoly K k r)) = toV (toM (pr y) * toM (pr x)) r := by
  rw [eval_rename]
  have e : (Sum.elim x y ∘ fun s => Sum.swap (Sum.map (Fin.natAdd (k * k)) (Fin.natAdd (k * k)) s)) =
      Sum.elim (pr y) (pr x) := by funext s; cases s <;> rfl
  rw [e, eval_matPoly]

def glAS (K : Type*) [Field K] (k : ℕ) : AffineSemigroup K where
  space := glSet K k
  semigroup := (glGroup k).toDivInvMonoid.toMonoid.toSemigroup
  regularMul := by
    intro j
    refine Fin.addCases (fun r => ?_) (fun r => ?_) j
    · refine ⟨rename (Sum.map (Fin.castAdd (k * k)) (Fin.castAdd (k * k))) (matPoly K k r),
        fun x y => ?_⟩
      refine (eval_glP1 x.1 y.1 r).trans ?_
      show _ = (x * y : (glSet K k).points).1 (Fin.castAdd (k * k) r)
      rw [gl_val_castAdd, gM_mul]; rfl
    · refine ⟨rename (fun s => Sum.swap (Sum.map (Fin.natAdd (k * k)) (Fin.natAdd (k * k)) s))
        (matPoly K k r), fun x y => ?_⟩
      refine (eval_glP2 x.1 y.1 r).trans ?_
      show _ = (x * y : (glSet K k).points).1 (Fin.natAdd (k * k) r)
      rw [gl_val_natAdd, gN_mul]; rfl

lemma gl_inv_val1 {k : ℕ} (x : (glSet K k).points) (r : Fin (k * k)) :
    x.1 (Fin.natAdd (k * k) r) = (x⁻¹).1 (Fin.castAdd (k * k) r) := by
  rw [gl_val_natAdd, gl_val_castAdd]
  show _ = toV (gM (glPt (gN x) (gM x) (gN_gM x))) r
  rw [gM_glPt]

lemma gl_inv_val2 {k : ℕ} (x : (glSet K k).points) (r : Fin (k * k)) :
    x.1 (Fin.castAdd (k * k) r) = (x⁻¹).1 (Fin.natAdd (k * k) r) := by
  rw [gl_val_natAdd, gl_val_castAdd]
  show _ = toV (gN (glPt (gN x) (gM x) (gN_gM x))) r
  rw [gN_glPt]

lemma glAS_isGroup (k : ℕ) : (glAS K k).IsAlgebraicGroup := by
  refine ⟨glGroup k, fun x y => rfl, ?_⟩
  intro j
  refine Fin.addCases (fun r => ?_) (fun r => ?_) j
  · refine ⟨X (Fin.natAdd (k * k) r), fun x => ?_⟩
    exact (eval_X (f := x.1) (n := Fin.natAdd (k * k) r)).trans (gl_inv_val1 (K := K) x r)
  · refine ⟨X (Fin.castAdd (k * k) r), fun x => ?_⟩
    exact (eval_X (f := x.1) (n := Fin.castAdd (k * k) r)).trans (gl_inv_val2 (K := K) x r)

end gl

section shift
variable {K : Type*} [Field K]

def shiftM (k : ℕ) : Matrix (Fin k) (Fin k) K := fun i j => if (j : ℕ) = i + 1 then 1 else 0

lemma shiftM_pow (k n : ℕ) (i j : Fin k) :
    (shiftM (K := K) k ^ n) i j = if (j : ℕ) = i + n then 1 else 0 := by
  induction n generalizing j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases h : (i : ℕ) + n < k
    · rw [Finset.sum_eq_single ⟨i + n, h⟩]
      · simp [ih, shiftM, add_assoc]
      · intro b _ hb
        rw [ih]
        have : (b : ℕ) ≠ i + n := fun e => hb (Fin.ext e)
        simp [this]
      · simp
    · have hj : (j : ℕ) ≠ i + (n + 1) := by omega
      rw [if_neg hj]
      apply Finset.sum_eq_zero
      intro b _
      rw [ih]
      have : (b : ℕ) ≠ i + n := by omega
      simp [this]

end shift

section tail
variable {K : Type*} [Field K]
open MvPolynomial

/-- S8b: a polynomial vanishing on all marks `m ≥ N` of a ℤ-marked object vanishes on all marks. -/
lemma tailvanish {elig : AffineSemigroup K → Prop} (j : TestObject K (Multiplicative ℤ) elig)
    (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℤ)
    (h : ∀ m : ℤ, N ≤ m → eval (j.mark (Multiplicative.ofAdd m)).1 p = 0) :
    ∀ m : ℤ, eval (j.mark (Multiplicative.ofAdd m)).1 p = 0 := by
  classical
  obtain ⟨P, hP⟩ := mulPoly j.target
  let a := j.mark (Multiplicative.ofAdd (-1))
  have hφ : ∀ (q : MvPolynomial (Fin j.target.space.dim) K) (m : ℤ),
      eval (j.mark (Multiplicative.ofAdd m)).1 (leftP P a.1 q) =
        eval (j.mark (Multiplicative.ofAdd (m - 1))).1 q := by
    intro q m
    rw [eval_leftP j.target P (fun x y k => hP x y k), ← map_mul]
    congr 4
    show -1 + m = m - 1
    ring
  let I : ℤ → Ideal (MvPolynomial (Fin j.target.space.dim) K) := fun t =>
    { carrier := {q | ∀ m : ℤ, t ≤ m → eval (j.mark (Multiplicative.ofAdd m)).1 q = 0}
      add_mem' := fun ha hb m hm => by simp [ha m hm, hb m hm]
      zero_mem' := fun m _ => by simp
      smul_mem' := fun c q hq m hm => by simp [hq m hm] }
  have hI : ∀ t q, q ∈ I t ↔ ∀ m : ℤ, t ≤ m → eval (j.mark (Multiplicative.ofAdd m)).1 q = 0 :=
    fun _ _ => Iff.rfl
  have mono : ∀ t t' : ℤ, t ≤ t' → I t ≤ I t' := by
    intro t t' htt q hq
    rw [hI] at hq ⊢
    exact fun m hm => hq m (le_trans htt hm)
  have hstep : ∀ s : ℤ, I (s + 1) ≤ I s → I s ≤ I (s - 1) := by
    intro s hs q hq
    have h1 : leftP P a.1 q ∈ I (s + 1) := by
      rw [hI] at hq ⊢
      intro m hm
      rw [hφ]
      exact hq _ (by omega)
    have h2 := hs h1
    rw [hI] at h2 ⊢
    intro m hm
    have := h2 (m + 1) (by omega)
    rwa [hφ, add_sub_cancel_right] at this
  let f : ℕ →o Ideal (MvPolynomial (Fin j.target.space.dim) K) :=
    ⟨fun s => I (N + s), fun s s' hss => mono _ _ (by omega)⟩
  have : IsNoetherianRing (MvPolynomial (Fin j.target.space.dim) K) :=
    MvPolynomial.isNoetherianRing_fin
  obtain ⟨n0, hn0⟩ := (monotone_stabilizes_iff_noetherian).mpr
    (inferInstance : IsNoetherian (MvPolynomial (Fin j.target.space.dim) K)
      (MvPolynomial (Fin j.target.space.dim) K)) f
  set T : ℤ := N + n0
  have base : I (T + 1) ≤ I T := by
    have e := hn0 (n0 + 1) (by omega)
    have e' : f (n0 + 1) = I (T + 1) := by
      show I (N + ((n0 + 1 : ℕ) : ℤ)) = I (T + 1)
      congr 1; push_cast; ring
    rw [e', show f n0 = I T from rfl] at e
    rw [e]
  have hall : ∀ k : ℕ, I (T - k) ≤ I (T - k - 1) := by
    intro k
    induction k with
    | zero => simpa using hstep T base
    | succ k ih =>
      apply hstep
      have : T - ((k + 1 : ℕ) : ℤ) + 1 = T - k := by push_cast; ring
      have e2 : T - ((k + 1 : ℕ) : ℤ) = T - k - 1 := by push_cast; ring
      rw [this, e2]
      exact ih
  have hp : ∀ k : ℕ, p ∈ I (T - k) := by
    intro k
    induction k with
    | zero => simpa using mono N T (by omega) h
    | succ k ih =>
      have := hall k ih
      have e : T - (k : ℤ) - 1 = T - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this
  intro m
  have := hp (T - m).toNat
  rw [hI] at this
  exact this m (by omega)

end tail

section grp
variable {K : Type*} [Field K]
open MvPolynomial

/-- NOTE: inside `∃ g : Group _, ...` of `IsAlgebraicGroup` the product `x * y` elaborates with
`g` itself, so eligibility only asks for *some* group structure with regular inverse.  Any infinite
point set carries an `𝔽₂`-vector-space structure whose inverse is the identity. -/
lemma exists_grp_id (X : Type*) [Infinite X] : ∃ g : Group X, ∀ x : X, (letI := g; x⁻¹) = x := by
  have hc : Cardinal.mk (X →₀ ZMod 2) = Cardinal.mk X := by
    rw [Cardinal.mk_finsupp_lift_of_infinite, Cardinal.lift_uzero]
    exact max_eq_left ((Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite _)).le.trans
      (Cardinal.aleph0_le_mk X))
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let e' : X ≃ Multiplicative (X →₀ ZMod 2) := e.symm.trans Multiplicative.ofAdd
  refine ⟨e'.group, fun x => ?_⟩
  show e'.symm (e' x)⁻¹ = x
  have : (e' x)⁻¹ = e' x := by
    show (Multiplicative.ofAdd (e.symm x))⁻¹ = Multiplicative.ofAdd (e.symm x)
    rw [← ofAdd_neg]
    congr 1
    ext a
    exact ZMod.neg_eq_self_mod_two _
  rw [this, Equiv.symm_apply_apply]

lemma infinite_isGroup (S : AffineSemigroup K) (h : Infinite S.space.points) : S.IsAlgebraicGroup := by
  obtain ⟨g, hg⟩ := exists_grp_id S.space.points
  refine ⟨g, fun _ _ => rfl, fun j => ⟨X j, fun x => ?_⟩⟩
  rw [eval_X]
  exact congrArg (fun y : S.space.points => y.1 j) (hg x).symm

abbrev GObj (K : Type*) [Field K] := TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup

abbrev fgt (j : GObj K) : TestObject K (Multiplicative ℤ) (fun _ => True) :=
  ⟨j.target, trivial, j.mark⟩

def oneObj : TestObject K (Multiplicative ℤ) (fun _ => True) where
  target := matAS K 1
  allowed := trivial
  mark := ⟨fun _ => mpt 1, fun _ _ => by rw [mpt_mul, mul_one]⟩

lemma aug_infinite [Infinite K] (i : TestObject K (Multiplicative ℤ) (fun _ => True)) :
    Infinite (prodObj i oneObj).target.space.points := by
  let f : K → (prodObj i oneObj).target.space.points := fun t =>
    ofPair i.target (matAS K 1) (i.mark 1, ⟨fun _ => t, trivial⟩)
  refine Infinite.of_injective f (fun t t' h => ?_)
  have h0 : 0 < (matAS K 1).space.dim := by show 0 < 1 * 1; norm_num
  have := congrArg (fun z : (prodObj i oneObj).target.space.points =>
    z.1 (Fin.natAdd i.target.space.dim (⟨0, h0⟩ : Fin (matAS K 1).space.dim))) h
  simp only [f, ofPair, join] at this
  exact (Fin.append_right _ _ _).symm.trans (this.trans (Fin.append_right _ _ _))

/-- the eligible padding `i × K` of any ℤ-marked object -/
def gAug [Infinite K] (i : TestObject K (Multiplicative ℤ) (fun _ => True)) : GObj K where
  target := (prodObj i oneObj).target
  allowed := infinite_isGroup _ (aug_infinite i)
  mark := (prodObj i oneObj).mark

def gclTrans [Infinite K] (j : GObj K) : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup where
  source := gAug (clObj (fgt j))
  destination := j
  hom := (clTrans (fgt j)).hom.comp (fstTrans (clObj (fgt j)) oneObj).hom
  regular := fun k => ⟨(X (Fin.castAdd (1 * 1) k) : MvPolynomial (Fin (j.target.space.dim + 1 * 1)) K),
    fun x => eval_X (f := x.val) (n := Fin.castAdd (1 * 1) k)⟩
  commutes := fun d => by
    show clIncl (fgt j) (toPair (clAS (fgt j)) (matAS K 1)
      (ofPair (clAS (fgt j)) (matAS K 1) ((clObj (fgt j)).mark d, oneObj.mark d))).1 = j.mark d
    rw [toPair_ofPair]
    rfl

lemma gclosure_lemma [Infinite K] (x : integerCompletion K) (j : GObj K)
    (g : MvPolynomial (Fin j.target.space.dim) K) (hg : ∀ d, eval (j.mark d).val g = 0) :
    eval (x.1 j).val g = 0 := by
  have h : (gclTrans j).hom (x.1 (gAug (clObj (fgt j)))) = x.1 j := compat x (gclTrans j)
  rw [← h]
  exact (x.1 (gAug (clObj (fgt j)))).2.1 g hg

def gprod [Infinite K] (j1 j2 : GObj K) : GObj K := gAug (prodObj (fgt j1) (fgt j2))

def gfstTrans [Infinite K] (j1 j2 : GObj K) : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup where
  source := gprod j1 j2
  destination := j1
  hom := (fstTrans (fgt j1) (fgt j2)).hom.comp (fstTrans (prodObj (fgt j1) (fgt j2)) oneObj).hom
  regular := fun k => ⟨(X (Fin.castAdd (1 * 1) (Fin.castAdd j2.target.space.dim k)) :
      MvPolynomial (Fin ((j1.target.space.dim + j2.target.space.dim) + 1 * 1)) K),
    fun x => eval_X (f := x.val) (n := Fin.castAdd (1 * 1) (Fin.castAdd j2.target.space.dim k))⟩
  commutes := fun d => by
    show (toPair j1.target j2.target (toPair (prodAS j1.target j2.target) (matAS K 1)
      (ofPair (prodAS j1.target j2.target) (matAS K 1)
        (ofPair j1.target j2.target (j1.mark d, j2.mark d), oneObj.mark d))).1).1 = j1.mark d
    rw [toPair_ofPair, toPair_ofPair]

def gsndTrans [Infinite K] (j1 j2 : GObj K) : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup where
  source := gprod j1 j2
  destination := j2
  hom := (sndTrans (fgt j1) (fgt j2)).hom.comp (fstTrans (prodObj (fgt j1) (fgt j2)) oneObj).hom
  regular := fun k => ⟨(X (Fin.castAdd (1 * 1) (Fin.natAdd j1.target.space.dim k)) :
      MvPolynomial (Fin ((j1.target.space.dim + j2.target.space.dim) + 1 * 1)) K),
    fun x => eval_X (f := x.val) (n := Fin.castAdd (1 * 1) (Fin.natAdd j1.target.space.dim k))⟩
  commutes := fun d => by
    show (toPair j1.target j2.target (toPair (prodAS j1.target j2.target) (matAS K 1)
      (ofPair (prodAS j1.target j2.target) (matAS K 1)
        (ofPair j1.target j2.target (j1.mark d, j2.mark d), oneObj.mark d))).1).2 = j2.mark d
    rw [toPair_ofPair, toPair_ofPair]

lemma gpl [Infinite K] (x : integerCompletion K) (j1 j2 : GObj K) :
    pl (pl (x.1 (gprod j1 j2)).1) = (x.1 j1).1 :=
  congrArg Subtype.val (compat x (gfstTrans j1 j2))

lemma gpr [Infinite K] (x : integerCompletion K) (j1 j2 : GObj K) :
    pr (pl (x.1 (gprod j1 j2)).1) = (x.1 j2).1 :=
  congrArg Subtype.val (compat x (gsndTrans j1 j2))

lemma gmark_pl [Infinite K] (j1 j2 : GObj K) (d : Multiplicative ℤ) :
    pl (pl ((gprod j1 j2).mark d).1) = (j1.mark d).1 := by
  show pl (pl (join (join _ _) _)) = _
  rw [pl_join, pl_join]

lemma gmark_pr [Infinite K] (j1 j2 : GObj K) (d : Multiplicative ℤ) :
    pr (pl ((gprod j1 j2).mark d).1) = (j2.mark d).1 := by
  show pr (pl (join (join _ _) _)) = _
  rw [pl_join, pr_join]

end grp

section top
universe w
open Matrix
variable (K : Type w) [Field K]

lemma completionPoint_mul {D : Type*} [Semigroup D] (elig : AffineSemigroup K → Prop) (a b : D) :
    completionPoint (K := K) elig (a * b) = completionPoint elig a * completionPoint elig b := by
  apply Subtype.ext; funext i; simp [completionPoint, map_mul]

/-- STUB B: positive points are separated (nilpotent shift matrices). -/
lemma completionPoint_injective :
    Function.Injective (completionPoint (K := K) (D := Positive) (fun _ => True)) := by
  have key : ∀ a b : Positive, (a.toAdd : ℕ) < b.toAdd →
      completionPoint (K := K) (D := Positive) (fun _ => True) a ≠ completionPoint _ b := by
    intro a b hab h
    have h1 := congrArg (fun x : positiveCompletion K => (x.1 (matObj (shiftM (K := K) ((b.toAdd : ℕ) + 1)))).1) h
    simp only [completionPoint, matObj_mark, mpt] at h1
    have h2 := congrArg toM h1
    rw [toM_toV, toM_toV] at h2
    have h3 := congrFun (congrFun h2 0) ⟨a.toAdd, by omega⟩
    rw [shiftM_pow, shiftM_pow] at h3
    simp only [Fin.val_zero, zero_add] at h3
    rw [if_pos trivial, if_neg (by omega)] at h3
    exact one_ne_zero h3
  intro a b h
  rcases lt_trichotomy (a.toAdd : ℕ) b.toAdd with hlt | heq | hgt
  · exact absurd h (key a b hlt)
  · exact Multiplicative.toAdd.injective (PNat.coe_injective heq)
  · exact absurd h.symm (key b a hgt)

/-- embedding of positive naturals into integers (multiplicative notation) -/
def embPZ : Positive →ₙ* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd (Int.ofNat (n.toAdd : ℕ))
  map_mul' a b := by
    show Multiplicative.ofAdd (Int.ofNat ((a.toAdd + b.toAdd : ℕ+) : ℕ)) = _
    rw [PNat.add_coe]; rfl

/-- a group test object viewed as a positive test object -/
def resObj (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    TestObject K Positive (fun _ => True) where
  target := j.target
  allowed := trivial
  mark := j.mark.comp embPZ

def resTrans (t : Transition (K := K) (D := Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup) :
    Transition (K := K) (D := Positive) (fun _ => True) where
  source := resObj K t.source
  destination := resObj K t.destination
  hom := t.hom
  regular := t.regular
  commutes := fun _ => t.commutes _

/-- the restriction map `P → G` -/
def resMap (x : positiveCompletion K) : integerCompletion K :=
  ⟨fun j => x.1 (resObj K j),
    Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr (compat x (resTrans K t))⟩

lemma resMap_mul (x y : positiveCompletion K) : resMap K (x * y) = resMap K x * resMap K y := rfl

lemma resMap_cp (n : Positive) :
    resMap K (completionPoint _ n) = positiveToIntegerCompletion K n := rfl

/-- the "infinite" part of the positive completion: kills all nilpotent shift objects -/
def Inf (x : positiveCompletion K) : Prop :=
  ∀ k, x.1 (matObj (shiftM (K := K) k)) = mpt 0

lemma mpt_zero_mul {k : ℕ} (a : (matAS K k).space.points) : mpt 0 * a = mpt 0 := by
  apply Subtype.ext
  show toV (toM (toV 0) * toM a.1) = toV 0
  rw [toM_toV, zero_mul]

lemma mpt_mul_zero {k : ℕ} (a : (matAS K k).space.points) : a * mpt 0 = mpt 0 := by
  apply Subtype.ext
  show toV (toM a.1 * toM (toV 0)) = toV 0
  rw [toM_toV, mul_zero]

lemma Inf_mul_left (x y : positiveCompletion K) (hy : Inf K y) : Inf K (x * y) := by
  intro k
  show x.1 (matObj (shiftM (K := K) k)) * y.1 (matObj (shiftM (K := K) k)) = _
  rw [hy k]; exact mpt_mul_zero K _

lemma Inf_mul_right (x y : positiveCompletion K) (hx : Inf K x) : Inf K (x * y) := by
  intro k
  show x.1 (matObj (shiftM (K := K) k)) * y.1 (matObj (shiftM (K := K) k)) = _
  rw [hx k]; exact mpt_zero_mul K _

/-- STUB S6: positive points are not infinite. -/
lemma not_Inf_cp (n : Positive) : ¬ Inf K (completionPoint _ n) := by
  intro h
  have h1 := congrArg Subtype.val (h ((n.toAdd : ℕ) + 1))
  simp only [completionPoint, matObj_mark, mpt] at h1
  have h2 := congrArg toM h1
  rw [toM_toV, toM_toV] at h2
  have h3 := congrFun (congrFun h2 0) ⟨n.toAdd, by omega⟩
  rw [shiftM_pow] at h3
  simp only [Fin.val_zero, zero_add] at h3
  rw [if_pos trivial] at h3
  exact one_ne_zero h3

/-- STUB S5: a point that is not infinite is a positive point (delta detection). -/
lemma cp_of_not_Inf (x : positiveCompletion K) (hx : ¬ Inf K x) :
    ∃ n, x = completionPoint _ n := by
  simp only [Inf, not_forall] at hx
  obtain ⟨k, hk⟩ := hx
  have hex : ∃ r, (x.1 (matObj (shiftM (K := K) k))).1 r ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hk
    apply Subtype.ext
    funext r
    rw [hc r]
    simp [mpt, toV]
  obtain ⟨r, hr⟩ := hex
  have hmark : ∀ n : Positive, ((matObj (shiftM (K := K) k)).mark n).1 r =
      if ((finProdFinEquiv.symm r).2 : ℕ) = (finProdFinEquiv.symm r).1 + (n.toAdd : ℕ) then 1 else 0 := by
    intro n
    show toV (shiftM k ^ (n.toAdd : ℕ)) r = _
    simp only [toV]
    rw [shiftM_pow]
  have hab : ((finProdFinEquiv.symm r).1 : ℕ) < (finProdFinEquiv.symm r).2 := by
    by_contra hc
    apply hr
    have := closure_lemma x (matObj (shiftM (K := K) k)) (MvPolynomial.X r) (fun d => by
      rw [MvPolynomial.eval_X, hmark, if_neg]
      have := d.toAdd.pos
      omega)
    rwa [MvPolynomial.eval_X] at this
  let n0 : Positive := Multiplicative.ofAdd
    ⟨((finProdFinEquiv.symm r).2 : ℕ) - (finProdFinEquiv.symm r).1, by omega⟩
  refine ⟨n0, ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext c
  show (x.1 i).1 c = (i.mark n0).1 c
  have key := agree2 x i (matObj (shiftM (K := K) k)) (MvPolynomial.X c) (MvPolynomial.X r)
    (MvPolynomial.C ((i.mark n0).1 c) * MvPolynomial.X r) (fun d => by
      simp only [MvPolynomial.eval_X, MvPolynomial.eval_mul, MvPolynomial.eval_C, hmark]
      split_ifs with h
      · have hd : d = n0 := Multiplicative.toAdd.injective (PNat.eq (by
          show ((d.toAdd : ℕ+) : ℕ) = ((finProdFinEquiv.symm r).2 : ℕ) - (finProdFinEquiv.symm r).1
          omega))
        rw [hd]
      · simp)
  simp only [MvPolynomial.eval_X, MvPolynomial.eval_mul, MvPolynomial.eval_C] at key
  exact mul_right_cancel₀ hr key

lemma bind_partial_fg {σ τ : Type*} (F : MvPolynomial (σ ⊕ τ) K) :
    ∃ W : Submodule K (MvPolynomial σ K), W.FG ∧
      ∀ y : τ → K, MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j))) F ∈ W := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨K ∙ MvPolynomial.C a, Submodule.fg_span_singleton _, fun y => by simp⟩
  | add p q hp hq =>
    obtain ⟨W1, h1, hp⟩ := hp
    obtain ⟨W2, h2, hq⟩ := hq
    exact ⟨W1 ⊔ W2, h1.sup h2, fun y => by
      rw [map_add]; exact Submodule.add_mem_sup (hp y) (hq y)⟩
  | mul_X p i hp =>
    obtain ⟨W, hW, hp⟩ := hp
    cases i with
    | inl a =>
      refine ⟨W.map (LinearMap.mulRight K (MvPolynomial.X a)), hW.map _, fun y => ?_⟩
      rw [map_mul, MvPolynomial.bind₁_X_right]
      exact Submodule.mem_map_of_mem (hp y)
    | inr b =>
      refine ⟨W, hW, fun y => ?_⟩
      rw [map_mul, MvPolynomial.bind₁_X_right]
      simp only [Sum.elim_inr]
      rw [mul_comm, ← MvPolynomial.smul_eq_C_mul]
      exact W.smul_mem _ (hp y)

lemma eval_bind_partial {σ τ : Type*} (F : MvPolynomial (σ ⊕ τ) K) (x : σ → K) (y : τ → K) :
    MvPolynomial.eval x (MvPolynomial.bind₁ (Sum.elim MvPolynomial.X (fun j => MvPolynomial.C (y j))) F) =
      MvPolynomial.eval (Sum.elim x y) F := by
  rw [eval_bind]
  congr 2
  funext s
  cases s <;> simp

/-- D1: coordinate sequences are matrix-power sequences (exponent n-1). -/
lemma linrec (i : TestObject K Positive (fun _ => True)) (f : MvPolynomial (Fin i.target.space.dim) K) :
    ∃ (k : ℕ) (A : Matrix (Fin k) (Fin k) K) (c v : Fin k → K),
      ∀ n : Positive, MvPolynomial.eval (i.mark n).1 f = c ⬝ᵥ ((A ^ ((n.toAdd : ℕ) - 1)) *ᵥ v) := by
  classical
  obtain ⟨P, hP⟩ := mulPoly i.target
  obtain ⟨W, hW, hWmem⟩ := bind_partial_fg K (MvPolynomial.bind₁ P f)
  let E : MvPolynomial (Fin i.target.space.dim) K →ₗ[K] (Positive → K) :=
    { toFun := fun q n => MvPolynomial.eval (i.mark n).1 q
      map_add' := by intros; funext n; simp
      map_smul' := by intros; funext n; simp }
  let u : Positive → K := fun n => MvPolynomial.eval (i.mark n).1 f
  let one : Positive := Multiplicative.ofAdd 1
  let S : Module.End K (Positive → K) := LinearMap.funLeft K K (fun n : Positive => n * one)
  have hS : ∀ (m : ℕ) (n : Positive), (S ^ m) u n =
      u (Multiplicative.ofAdd ⟨(n.toAdd : ℕ) + m, by have := n.toAdd.pos; omega⟩) := by
    intro m
    induction m with
    | zero =>
      intro n
      simp only [pow_zero, Module.End.one_apply]
      congr 1
    | succ m ih =>
      intro n
      rw [pow_succ', Module.End.mul_apply]
      show (S ^ m) u (n * one) = _
      rw [ih]
      congr 2
      apply PNat.eq
      show (((n.toAdd + 1 : ℕ+)) : ℕ) + m = _
      rw [PNat.add_coe]
      simp only [PNat.val_ofNat, PNat.mk_coe]
      omega
  have hmem : ∀ m : ℕ, (S ^ m) u ∈ (K ∙ u) ⊔ W.map E := by
    intro m
    cases m with
    | zero => exact Submodule.mem_sup_left (by simp)
    | succ m =>
      apply Submodule.mem_sup_right
      let y := (i.mark (Multiplicative.ofAdd ⟨m + 1, by omega⟩)).1
      refine ⟨_, hWmem y, ?_⟩
      funext n
      show MvPolynomial.eval (i.mark n).1 _ = _
      rw [eval_bind_partial, eval_bind, hS]
      have e : (fun j => MvPolynomial.eval (Sum.elim (i.mark n).1 y) (P j)) =
          (i.mark n * i.mark (Multiplicative.ofAdd ⟨m + 1, by omega⟩)).1 := by
        funext j; exact hP _ _ j
      rw [e, ← map_mul]
      show MvPolynomial.eval (i.mark _).1 f = MvPolynomial.eval (i.mark _).1 f
      congr 4
  let U := Submodule.span K (Set.range fun m : ℕ => (S ^ m) u)
  have hUle : U ≤ (K ∙ u) ⊔ W.map E :=
    Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact hmem m)
  have : FiniteDimensional K ↥((K ∙ u) ⊔ W.map E) :=
    (Submodule.fg_iff_finiteDimensional _).mp ((Submodule.fg_span_singleton u).sup (hW.map E))
  have : FiniteDimensional K U := Submodule.finiteDimensional_of_le hUle
  have hSU : ∀ w ∈ U, S w ∈ U := by
    intro w hw
    have : U ≤ U.comap S := Submodule.span_le.mpr (by
      rintro _ ⟨m, rfl⟩
      show S ((S ^ m) u) ∈ U
      rw [← Module.End.mul_apply, ← pow_succ']
      exact Submodule.subset_span ⟨m + 1, rfl⟩)
    exact this hw
  let T : Module.End K U := S.restrict hSU
  have hT : ∀ (m : ℕ) (w : U), ((T ^ m) w).1 = (S ^ m) w.1 := by
    intro m
    induction m with
    | zero => intro w; rfl
    | succ m ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
      rfl
  let b := Module.finBasis K U
  let u0 : U := ⟨u, Submodule.subset_span ⟨0, by simp⟩⟩
  refine ⟨Module.finrank K U, LinearMap.toMatrix b b T, fun r => (b r).1 one, b.repr u0, fun n => ?_⟩
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_mulVec_repr]
  set z := (T ^ ((n.toAdd : ℕ) - 1)) u0
  have hz : z.1 one = u n := by
    rw [hT, hS]
    congr 1
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd n.toAdd
    congr 1
    apply PNat.eq
    show 1 + ((n.toAdd : ℕ) - 1) = n.toAdd
    have := n.toAdd.pos
    omega
  show u n = _
  rw [← hz]
  have h2 := congrArg (fun w : U => w.1 one) (b.sum_repr z)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h2
  rw [← h2]
  simp only [dotProduct]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- STUB D2a: Fitting decomposition — eventually a power sequence of an invertible matrix. -/
lemma fitting {k : ℕ} (A : Matrix (Fin k) (Fin k) K) (c v : Fin k → K) :
    ∃ (B : Matrix (Fin k) (Fin k) K) (v' : Fin k → K) (N : ℕ), IsUnit B ∧
      ∀ n : ℕ, N ≤ n → c ⬝ᵥ ((A ^ n) *ᵥ v) = c ⬝ᵥ ((B ^ n) *ᵥ v') := by
  classical
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd A.charpoly
    (Matrix.charpoly_monic A).ne_zero 0
  rw [map_zero, sub_zero] at hq hnd
  set r := A.charpoly.rootMultiplicity 0
  obtain ⟨a, b, hab⟩ := (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hnd).pow_left (m := r)
  have hχ : Polynomial.aeval A A.charpoly = 0 := Matrix.aeval_self_charpoly A
  have hc : ∀ p p' : Polynomial K,
      Polynomial.aeval A p * Polynomial.aeval A p' = Polynomial.aeval A p' * Polynomial.aeval A p := by
    intro p p'; rw [← map_mul, ← map_mul, mul_comm]
  have hX : Polynomial.aeval A (Polynomial.X : Polynomial K) = A := Polynomial.aeval_X A
  have hXr : Polynomial.aeval A ((Polynomial.X : Polynomial K) ^ r) = A ^ r := by simp
  have hPQ : Polynomial.aeval A (a * Polynomial.X ^ r) + Polynomial.aeval A (b * q) = 1 := by
    rw [← map_add, hab, map_one]
  have hPQ0 : Polynomial.aeval A (a * Polynomial.X ^ r) * Polynomial.aeval A (b * q) = 0 := by
    rw [← map_mul, show a * Polynomial.X ^ r * (b * q) = a * b * (Polynomial.X ^ r * q) by ring,
      ← hq, map_mul, hχ, mul_zero]
  have hArQ : A ^ r * Polynomial.aeval A (b * q) = 0 := by
    rw [← hXr, ← map_mul, show Polynomial.X ^ r * (b * q) = b * (Polynomial.X ^ r * q) by ring,
      ← hq, map_mul, hχ, mul_zero]
  have hqP : Polynomial.aeval A q * Polynomial.aeval A (a * Polynomial.X ^ r) = 0 := by
    rw [← map_mul, show q * (a * Polynomial.X ^ r) = a * (Polynomial.X ^ r * q) by ring,
      ← hq, map_mul, hχ, mul_zero]
  have hAP := hc Polynomial.X (a * Polynomial.X ^ r)
  have hAQ := hc Polynomial.X (b * q)
  have hQP0 : Polynomial.aeval A (b * q) * Polynomial.aeval A (a * Polynomial.X ^ r) = 0 := by
    rw [hc]; exact hPQ0
  rw [hX] at hAP hAQ
  set P := Polynomial.aeval A (a * Polynomial.X ^ r) with hP
  set Q := Polynomial.aeval A (b * q) with hQ
  have hPP : P * P = P := by
    have := congrArg (P * ·) hPQ
    simp only [mul_add, hPQ0, add_zero, mul_one] at this
    exact this
  have hQQ : Q * Q = Q := by
    have := congrArg (Q * ·) hPQ
    simp only [mul_add, hQP0, zero_add, mul_one] at this
    exact this
  set B := A * P + Q with hB
  have hBP : B * P = A * P := by rw [hB, add_mul, mul_assoc, hPP, hQP0, add_zero]
  have hBnP : ∀ n : ℕ, B ^ n * P = A ^ n * P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hBP, hAP, ← mul_assoc, ih, mul_assoc, ← hAP, ← mul_assoc, ← pow_succ]
  have hAnP : ∀ n : ℕ, r ≤ n → A ^ n = A ^ n * P := by
    intro n hn
    have e : A ^ n * Q = 0 := by
      rw [show n = (n - r) + r by omega, pow_add, mul_assoc, hArQ, mul_zero]
    calc A ^ n = A ^ n * (P + Q) := by rw [hPQ, mul_one]
      _ = A ^ n * P := by rw [mul_add, e, add_zero]
  have hQB : Q * B = Q := by
    rw [hB, mul_add, ← mul_assoc, ← hAQ, mul_assoc, hQP0, mul_zero, zero_add, hQQ]
  have hPB : P * B = A * P := by
    rw [hB, mul_add, ← mul_assoc, ← hAP, mul_assoc, hPP, hPQ0, add_zero]
  have q0 : q.coeff 0 ≠ 0 := fun h => hnd (Polynomial.X_dvd_iff.mpr h)
  obtain ⟨s, hs⟩ := Polynomial.X_dvd_sub_C (p := q)
  have hqA : Polynomial.aeval A q = algebraMap K _ (q.coeff 0) + Polynomial.aeval A s * A := by
    have : q = Polynomial.C (q.coeff 0) + Polynomial.X * s := by rw [← hs]; ring
    conv_lhs => rw [this]
    rw [map_add, map_mul, Polynomial.aeval_C, hc, hX]
  have hunit : IsUnit B := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro w w' hw
    have hu : B *ᵥ (w - w') = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
    have hQu : Q *ᵥ (w - w') = 0 := by rw [← hQB, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    have hAPu : A *ᵥ (P *ᵥ (w - w')) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hPB, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
    have hPu : P *ᵥ (w - w') = 0 := by
      have h1 : Polynomial.aeval A q *ᵥ (P *ᵥ (w - w')) = 0 := by
        rw [Matrix.mulVec_mulVec, hqP, Matrix.zero_mulVec]
      rw [hqA, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hAPu, Matrix.mulVec_zero, add_zero,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      exact (smul_eq_zero.mp h1).resolve_left q0
    have : w - w' = 0 := by
      rw [← Matrix.one_mulVec (w - w'), ← hPQ, Matrix.add_mulVec, hPu, hQu, add_zero]
    exact sub_eq_zero.mp this
  refine ⟨B, P *ᵥ v, r, hunit, fun n hn => ?_⟩
  have e := hAnP n hn
  conv_lhs => rw [e]
  rw [Matrix.mulVec_mulVec, hBnP]

noncomputable def rowPoly (N : ℕ) (a : Fin (N + 1) → K) : MvPolynomial (Fin ((N + 1) * (N + 1))) K :=
  ∑ m : Fin (N + 1), MvPolynomial.C (a m) * MvPolynomial.X (finProdFinEquiv ((0 : Fin (N + 1)), m))

lemma eval_rowPoly (N : ℕ) (a : Fin (N + 1) → K) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) K) :
    MvPolynomial.eval (toV M) (rowPoly K N a) = ∑ m, a m * M 0 m := by
  simp [rowPoly, toV]

/-- STUB D2b: finitely supported sequences come from nilpotent shifts. -/
lemma finsupp_rep (d : Positive → K) (N : ℕ) (hd : ∀ n : Positive, N ≤ (n.toAdd : ℕ) → d n = 0) :
    ∃ h : MvPolynomial (Fin (matAS K (N + 1)).space.dim) K,
      MvPolynomial.eval (mpt (K := K) (0 : Matrix (Fin (N + 1)) (Fin (N + 1)) K)).1 h = 0 ∧
      ∀ n, d n = MvPolynomial.eval ((matObj (shiftM (K := K) (N + 1))).mark n).1 h := by
  let d' : ℕ → K := fun m => if hm : 0 < m then d (Multiplicative.ofAdd ⟨m, hm⟩) else 0
  refine ⟨rowPoly K N (fun m => d' m), ?_, fun n => ?_⟩
  · show MvPolynomial.eval (toV 0) (rowPoly K N (fun m => d' m)) = 0
    rw [eval_rowPoly]; simp
  · show d n = MvPolynomial.eval (toV (shiftM (N + 1) ^ (n.toAdd : ℕ))) (rowPoly K N (fun m => d' m))
    rw [eval_rowPoly]
    simp only [shiftM_pow, Fin.val_zero, zero_add, mul_ite, mul_one, mul_zero]
    by_cases hn : ((n.toAdd : ℕ+) : ℕ) ≤ N
    · rw [Finset.sum_eq_single ⟨(n.toAdd : ℕ), by omega⟩]
      · simp only [if_pos trivial, d', dif_pos n.toAdd.pos]
        rfl
      · intro b _ hb
        have : (b : ℕ) ≠ n.toAdd := fun e => hb (Fin.ext e)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero, hd n (by omega)]
      intro b _
      have : (b : ℕ) ≠ n.toAdd := by omega
      simp [this]

noncomputable def glPoly {k : ℕ} (c v : Fin k → K) : MvPolynomial (Fin (k * k + k * k)) K :=
  ∑ a : Fin k, ∑ b : Fin k, MvPolynomial.C (c a * v b) *
      MvPolynomial.X (Fin.castAdd (k * k) (finProdFinEquiv (a, b)))

lemma eval_glPoly {k : ℕ} (c v : Fin k → K) (z : Fin (k * k + k * k) → K)
    (M : Matrix (Fin k) (Fin k) K) (hz : ∀ a b, z (Fin.castAdd (k * k) (finProdFinEquiv (a, b))) = M a b) :
    MvPolynomial.eval z (glPoly K c v) = c ⬝ᵥ (M *ᵥ v) := by
  simp only [glPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, hz, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- STUB D3: invertible matrix power sequences come from algebraic group test objects. -/
lemma glObj {k : ℕ} (B : Matrix (Fin k) (Fin k) K) (hB : IsUnit B) (c v : Fin k → K) :
    ∃ (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
      (g : MvPolynomial (Fin j.target.space.dim) K),
      ∀ n : Positive, MvPolynomial.eval ((resObj K j).mark n).1 g = c ⬝ᵥ ((B ^ (n.toAdd : ℕ)) *ᵥ v) := by
  obtain ⟨u, rfl⟩ := hB
  let w : (glSet K k).points := glPt (u : Matrix (Fin k) (Fin k) K) (↑u⁻¹ : Matrix (Fin k) (Fin k) K) u.mul_inv
  have hw : ∀ n : ℕ, gM (w ^ n) = (u : Matrix (Fin k) (Fin k) K) ^ n := by
    intro n
    induction n with
    | zero =>
      show gM (glPt 1 1 (mul_one 1)) = _
      rw [gM_glPt, pow_zero]
    | succ n ih => rw [pow_succ, pow_succ, gM_mul, ih, gM_glPt]
  let j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup :=
    { target := glAS K k
      allowed := glAS_isGroup k
      mark := (zpowersHom (glSet K k).points w).toMulHom }
  refine ⟨j, glPoly K c v, fun n => ?_⟩
  have hm : ((resObj K j).mark n : (glSet K k).points) = w ^ (n.toAdd : ℕ) := by
    show w ^ ((Int.ofNat (n.toAdd : ℕ)) : ℤ) = _
    rw [Int.ofNat_eq_natCast, zpow_natCast]
  rw [hm]
  refine (eval_glPoly K c v _ ((u : Matrix (Fin k) (Fin k) K) ^ (n.toAdd : ℕ)) fun a b => ?_)
  rw [gl_val_castAdd, hw]
  simp [toV]

/-- STUB D (decomposition): every coordinate sequence of a positive test object is a
group-representable sequence plus a nilpotent-shift sequence vanishing at the zero matrix. -/
lemma decomp (i : TestObject K Positive (fun _ => True)) (f : MvPolynomial (Fin i.target.space.dim) K) :
    ∃ (j : TestObject K (Multiplicative ℤ) AffineSemigroup.IsAlgebraicGroup)
      (g : MvPolynomial (Fin j.target.space.dim) K) (k : ℕ)
      (h : MvPolynomial (Fin (matAS K k).space.dim) K),
      MvPolynomial.eval (mpt (K := K) (0 : Matrix (Fin k) (Fin k) K)).1 h = 0 ∧
      ∀ n, MvPolynomial.eval (i.mark n).1 f =
        MvPolynomial.eval ((resObj K j).mark n).1 g +
          MvPolynomial.eval ((matObj (shiftM (K := K) k)).mark n).1 h := by
  obtain ⟨k, A, c, v, hA⟩ := linrec K i f
  obtain ⟨B, v', N, hB, hN⟩ := fitting K A c v
  obtain ⟨w, rfl⟩ := hB
  obtain ⟨j, g, hg⟩ := glObj K (w : Matrix (Fin k) (Fin k) K) w.isUnit c ((↑w⁻¹ : Matrix (Fin k) (Fin k) K) *ᵥ v')
  obtain ⟨h, h0, hh⟩ := finsupp_rep K
    (fun n => MvPolynomial.eval (i.mark n).1 f - MvPolynomial.eval ((resObj K j).mark n).1 g) (N + 1)
    (fun n hn => by
      show MvPolynomial.eval (i.mark n).1 f - MvPolynomial.eval ((resObj K j).mark n).1 g = 0
      rw [hA, hg, hN _ (by omega), Matrix.mulVec_mulVec]
      have e : (w : Matrix (Fin k) (Fin k) K) ^ ((n.toAdd : ℕ)) * ((w⁻¹ : (Matrix (Fin k) (Fin k) K)ˣ) : Matrix (Fin k) (Fin k) K) =
          (w : Matrix (Fin k) (Fin k) K) ^ ((n.toAdd : ℕ) - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, (n.toAdd : ℕ) = m + 1 := ⟨(n.toAdd : ℕ) - 1, by omega⟩
        rw [hm, pow_succ, mul_assoc, Units.mul_inv, mul_one, Nat.add_sub_cancel]
      rw [e, sub_self])
  refine ⟨j, g, N + 1 + 1, h, h0, fun n => ?_⟩
  rw [← hh n]
  ring

lemma eval_decomp (x : positiveCompletion K) (hx : Inf K x)
    (i : TestObject K Positive (fun _ => True)) (f : MvPolynomial (Fin i.target.space.dim) K)
    (j : TestObject K Positive (fun _ => True)) (g : MvPolynomial (Fin j.target.space.dim) K) (k : ℕ)
    (h : MvPolynomial (Fin (matAS K k).space.dim) K)
    (h0 : MvPolynomial.eval (mpt (K := K) (0 : Matrix (Fin k) (Fin k) K)).1 h = 0)
    (hd : ∀ n, MvPolynomial.eval (i.mark n).1 f =
        MvPolynomial.eval (j.mark n).1 g +
          MvPolynomial.eval ((matObj (shiftM (K := K) k)).mark n).1 h) :
    MvPolynomial.eval (x.1 i).1 f = MvPolynomial.eval (x.1 j).1 g := by
  have := agreeSum x i j (matObj (shiftM (K := K) k)) f g h hd
  rw [this, hx k]
  exact (congrArg _ h0).trans (add_zero _)

/-- S7: restriction is injective on the infinite part. -/
lemma resMap_inj (x y : positiveCompletion K) (hx : Inf K x) (hy : Inf K y)
    (h : resMap K x = resMap K y) : x = y := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext c
  obtain ⟨j, g, k, hh, h0, hd⟩ := decomp K i (MvPolynomial.X c)
  have ex := eval_decomp K x hx i _ (resObj K j) g k hh h0 hd
  have ey := eval_decomp K y hy i _ (resObj K j) g k hh h0 hd
  rw [MvPolynomial.eval_X] at ex ey
  rw [ex, ey]
  have : x.1 (resObj K j) = y.1 (resObj K j) := congrArg (fun z => z.1 j) h
  rw [this]

section surj
variable {K}
variable [Infinite K]
open MvPolynomial

def L1 (j1 j2 : GObj K) (k : Fin j1.target.space.dim) : Fin (gprod j1 j2).target.space.dim :=
  Fin.castAdd _ (Fin.castAdd j2.target.space.dim k)
def L2 (j1 j2 : GObj K) (k : Fin j2.target.space.dim) : Fin (gprod j1 j2).target.space.dim :=
  Fin.castAdd _ (Fin.natAdd j1.target.space.dim k)

lemma evL1 (j1 j2 : GObj K) (z : Fin (gprod j1 j2).target.space.dim → K)
    (p : MvPolynomial (Fin j1.target.space.dim) K) :
    eval z (rename (L1 j1 j2) p) = eval (pl (pl z)) p := by
  rw [eval_rename]; rfl
lemma evL2 (j1 j2 : GObj K) (z : Fin (gprod j1 j2).target.space.dim → K)
    (p : MvPolynomial (Fin j2.target.space.dim) K) :
    eval z (rename (L2 j1 j2) p) = eval (pr (pl z)) p := by
  rw [eval_rename]; rfl

def Rep (u : Positive → K) (j : GObj K) (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℕ) : Prop :=
  ∀ n : Positive, N ≤ (n.toAdd : ℕ) → u n = eval (j.mark (embPZ n)).1 p

lemma gagree_tail (x : integerCompletion K) (j1 j2 : GObj K)
    (p1 : MvPolynomial (Fin j1.target.space.dim) K) (p2 : MvPolynomial (Fin j2.target.space.dim) K)
    (N : ℕ) (h : ∀ n : Positive, N ≤ (n.toAdd : ℕ) →
      eval (j1.mark (embPZ n)).1 p1 = eval (j2.mark (embPZ n)).1 p2) :
    eval (x.1 j1).1 p1 = eval (x.1 j2).1 p2 := by
  let q : MvPolynomial (Fin (gprod j1 j2).target.space.dim) K :=
    rename (L1 j1 j2) p1 - rename (L2 j1 j2) p2
  have ev : ∀ z, eval z q = eval (pl (pl z)) p1 - eval (pr (pl z)) p2 := by
    intro z; simp only [q, map_sub, evL1, evL2]
  have hall := tailvanish (gprod j1 j2) q (max N 1 : ℕ) (fun m hm => by
    let n : Positive := Multiplicative.ofAdd ⟨m.toNat, by omega⟩
    have hn : embPZ n = Multiplicative.ofAdd m := by
      show Multiplicative.ofAdd (Int.ofNat m.toNat) = _
      rw [Int.ofNat_eq_natCast, Int.toNat_of_nonneg (by omega)]
    rw [← hn, ev, gmark_pl, gmark_pr, h n (by show N ≤ m.toNat; omega), sub_self])
  have key := gclosure_lemma x (gprod j1 j2) q (fun d => hall (Multiplicative.toAdd d))
  rw [ev, gpl, gpr] at key
  exact sub_eq_zero.mp key

open Classical in
noncomputable def val (x : integerCompletion K) (u : Positive → K) : K :=
  if h : ∃ (j : GObj K) (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℕ), Rep u j p N then
    eval (x.1 h.choose).1 h.choose_spec.choose else 0

lemma val_eq (x : integerCompletion K) (u : Positive → K) (j : GObj K)
    (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℕ) (h : Rep u j p N) :
    val x u = eval (x.1 j).1 p := by
  have hex : ∃ (j : GObj K) (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℕ), Rep u j p N :=
    ⟨j, p, N, h⟩
  rw [val, dif_pos hex]
  obtain ⟨N', hN'⟩ := hex.choose_spec.choose_spec
  apply gagree_tail x _ _ _ _ (max N N') (fun n hn => ?_)
  rw [← hN' n (by omega), ← h n (by omega)]

lemma Rep_add {u u' : Positive → K} {j1 j2 : GObj K} {p1 p2} {N1 N2 : ℕ}
    (h1 : Rep u j1 p1 N1) (h2 : Rep u' j2 p2 N2) :
    Rep (fun n => u n + u' n) (gprod j1 j2) (rename (L1 j1 j2) p1 + rename (L2 j1 j2) p2) (max N1 N2) := by
  intro n hn
  show u n + u' n = _
  rw [map_add, evL1, evL2, gmark_pl, gmark_pr, h1 n (by omega), h2 n (by omega)]

lemma Rep_mul {u u' : Positive → K} {j1 j2 : GObj K} {p1 p2} {N1 N2 : ℕ}
    (h1 : Rep u j1 p1 N1) (h2 : Rep u' j2 p2 N2) :
    Rep (fun n => u n * u' n) (gprod j1 j2) (rename (L1 j1 j2) p1 * rename (L2 j1 j2) p2) (max N1 N2) := by
  intro n hn
  show u n * u' n = _
  rw [map_mul, evL1, evL2, gmark_pl, gmark_pr, h1 n (by omega), h2 n (by omega)]

lemma val_add (x : integerCompletion K) {u u' : Positive → K} {j1 j2 : GObj K} {p1 p2} {N1 N2 : ℕ}
    (h1 : Rep u j1 p1 N1) (h2 : Rep u' j2 p2 N2) :
    val x (fun n => u n + u' n) = val x u + val x u' := by
  rw [val_eq x _ _ _ _ (Rep_add h1 h2), val_eq x _ _ _ _ h1, val_eq x _ _ _ _ h2, map_add, evL1, evL2,
    gpl, gpr]

lemma val_mul (x : integerCompletion K) {u u' : Positive → K} {j1 j2 : GObj K} {p1 p2} {N1 N2 : ℕ}
    (h1 : Rep u j1 p1 N1) (h2 : Rep u' j2 p2 N2) :
    val x (fun n => u n * u' n) = val x u * val x u' := by
  rw [val_eq x _ _ _ _ (Rep_mul h1 h2), val_eq x _ _ _ _ h1, val_eq x _ _ _ _ h2, map_mul, evL1, evL2,
    gpl, gpr]

lemma Rep_const (a : K) : Rep (fun _ => a) (gAug oneObj) (C a) 0 := by
  intro n _; simp

lemma val_const (x : integerCompletion K) (a : K) : val x (fun _ => a) = a := by
  rw [val_eq x _ _ _ _ (Rep_const a), eval_C]

omit [Infinite K] in
lemma shiftM_pow_zero (k n : ℕ) (hn : k ≤ n) : shiftM (K := K) k ^ n = 0 := by
  ext a b
  rw [shiftM_pow]
  have := b.2
  simp only [Matrix.zero_apply]
  rw [if_neg (by omega)]

omit [Infinite K] in
lemma rep_exists (i : TestObject K Positive (fun _ => True)) (f : MvPolynomial (Fin i.target.space.dim) K) :
    ∃ (j : GObj K) (p : MvPolynomial (Fin j.target.space.dim) K) (N : ℕ),
      Rep (fun n => eval (i.mark n).1 f) j p N := by
  obtain ⟨j, g, k, h, h0, hd⟩ := decomp K i f
  refine ⟨j, g, k, fun n hn => ?_⟩
  show eval (i.mark n).1 f = _
  rw [hd n, matObj_mark, shiftM_pow_zero k _ hn]
  erw [h0, add_zero]
  rfl

noncomputable def Φ (x : integerCompletion K) (i : TestObject K Positive (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) : K :=
  val x (fun n => eval (i.mark n).1 f)

lemma Φ_eval (x : integerCompletion K) (i : TestObject K Positive (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) :
    Φ x i f = eval (fun c => Φ x i (X c)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [eval_C, Φ]
    simp only [eval_C]
    exact val_const x a
  | add p q hp hq =>
    obtain ⟨j1, p1, N1, h1⟩ := rep_exists i p
    obtain ⟨j2, p2, N2, h2⟩ := rep_exists i q
    rw [map_add, ← hp, ← hq, Φ]
    simp only [map_add]
    exact val_add x h1 h2
  | mul_X p c hp =>
    obtain ⟨j1, p1, N1, h1⟩ := rep_exists i p
    obtain ⟨j2, p2, N2, h2⟩ := rep_exists i (X c)
    rw [map_mul, ← hp, eval_X, Φ]
    simp only [map_mul]
    exact val_mul x h1 h2

lemma Φ_zero_of (x : integerCompletion K) (i : TestObject K Positive (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) (hf : ∀ n, eval (i.mark n).1 f = 0) :
    Φ x i f = 0 := by
  have : (fun n => eval (i.mark n).1 f) = fun _ => (0 : K) := funext hf
  rw [Φ, this, val_const]

noncomputable def xpt (x : integerCompletion K) (i : TestObject K Positive (fun _ => True)) : i.target.space.points :=
  ⟨fun c => Φ x i (X c), by
    obtain ⟨E, hE⟩ := i.target.space.closed
    have hpts : ∀ z ∈ i.target.space.points, ∀ p ∈ E, eval z p = 0 := by
      intro z hz; rw [hE] at hz; exact hz
    rw [hE]
    intro p hp
    rw [← Φ_eval]
    exact Φ_zero_of x i p (fun n => hpts _ (i.mark n).2 p hp)⟩

omit [Infinite K] in
lemma Φ_congr (x : integerCompletion K) (i i' : TestObject K Positive (fun _ => True))
    (f : MvPolynomial (Fin i.target.space.dim) K) (f' : MvPolynomial (Fin i'.target.space.dim) K)
    (h : ∀ n, eval (i.mark n).1 f = eval (i'.mark n).1 f') : Φ x i f = Φ x i' f' := by
  have : (fun n => eval (i.mark n).1 f) = fun n => eval (i'.mark n).1 f' := funext h
  rw [Φ, Φ, this]

noncomputable def X0 (x : integerCompletion K) : positiveCompletion K :=
  ⟨fun i => xpt x i, Subsemigroup.mem_iInf.mpr fun t => MulHom.mem_eqLocus.mpr (by
    show t.hom (xpt x t.source) = xpt x t.destination
    apply Subtype.ext
    funext c'
    obtain ⟨q, hq⟩ := t.regular c'
    rw [← hq]
    show eval (fun c => Φ x t.source (X c)) q = Φ x t.destination (X c')
    rw [← Φ_eval]
    apply Φ_congr
    intro n
    rw [hq, t.commutes, eval_X])⟩

lemma X0_Inf (x : integerCompletion K) : Inf K (X0 x) := by
  intro k
  apply Subtype.ext
  funext c
  show Φ x (matObj (shiftM (K := K) k)) (X c) = (mpt (0 : Matrix (Fin k) (Fin k) K)).1 c
  have hR : Rep (fun n => eval ((matObj (shiftM (K := K) k)).mark n).1 (X c)) (gAug oneObj) 0 k := by
    intro n hn
    show eval (mpt (shiftM (K := K) k ^ (n.toAdd : ℕ))).1 (X c) = _
    rw [map_zero, shiftM_pow_zero k _ hn]
    exact (eval_X (f := (mpt (0 : Matrix (Fin k) (Fin k) K)).1) (n := c)).trans rfl
  rw [Φ, val_eq x _ _ _ _ hR, map_zero]
  rfl

lemma X0_res (x : integerCompletion K) : resMap K (X0 x) = x := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  funext c
  show Φ x (resObj K j) (X c) = (x.1 j).1 c
  have hR : Rep (fun n => eval ((resObj K j).mark n).1 (X c)) j (X c) 0 := fun n _ => rfl
  rw [Φ, val_eq x _ _ _ _ hR, eval_X]

end surj

/-- STUB S8: restriction is onto from the infinite part. -/
lemma resMap_surj [IsAlgClosed K] (g : integerCompletion K) :
    ∃ x, Inf K x ∧ resMap K x = g := by
  have : Infinite K := inferInstance
  exact ⟨X0 g, X0_Inf g, X0_res g⟩

lemma exists_embed [IsAlgClosed K] : ∃ ι : integerCompletion K → positiveCompletion K,
    (∀ g h, ι (g * h) = ι g * ι h) ∧ Function.Injective ι ∧
    (∀ n g, ι (positiveToIntegerCompletion K n * g) = completionPoint _ n * ι g) ∧
    (∀ n g, ι (g * positiveToIntegerCompletion K n) = ι g * completionPoint _ n) ∧
    (∀ n g, ι g ≠ completionPoint _ n) ∧
    (∀ x : positiveCompletion K, (∃ n, x = completionPoint _ n) ∨ ∃ g, x = ι g) := by
  choose ι hI hr using resMap_surj K
  refine ⟨ι, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    apply resMap_inj K _ _ (hI _) (Inf_mul_left K _ _ (hI h))
    rw [resMap_mul, hr, hr, hr]
  · intro g h e
    rw [← hr g, ← hr h, e]
  · intro n g
    apply resMap_inj K _ _ (hI _) (Inf_mul_left K _ _ (hI g))
    rw [resMap_mul, hr, hr, resMap_cp]
  · intro n g
    apply resMap_inj K _ _ (hI _) (Inf_mul_right K _ _ (hI g))
    rw [resMap_mul, hr, hr, resMap_cp]
  · intro n g e
    exact not_Inf_cp K n (e ▸ hI g)
  · intro x
    by_cases hx : Inf K x
    · right
      exact ⟨resMap K x, resMap_inj K _ _ hx (hI _) (hr _).symm⟩
    · left
      exact cp_of_not_Inf K x hx

theorem main_of_stubs [IsAlgClosed K] :
    ∃ e : (Positive ⊕ integerCompletion K) ≃ positiveCompletion K,
      (∀ x y, e (disjointMul K x y) = e x * e y) := by
  obtain ⟨ι, hmul, hinj, hl, hr, hne, hcov⟩ := exists_embed K
  have hP := completionPoint_injective K
  let f : Positive ⊕ integerCompletion K → positiveCompletion K :=
    Sum.elim (completionPoint _) ι
  have hbij : Function.Bijective f := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (hP h)
      · exact absurd h.symm (hne _ _)
      · exact absurd h (hne _ _)
      · exact congrArg Sum.inr (hinj h)
    · intro x
      rcases hcov x with ⟨n, rfl⟩ | ⟨g, rfl⟩
      · exact ⟨Sum.inl n, rfl⟩
      · exact ⟨Sum.inr g, rfl⟩
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  rintro (a | a) (b | b)
  · exact completionPoint_mul K _ a b
  · exact hl a b
  · exact hr b a
  · exact hmul a b

end top

end OMA.S_mo_83769

theorem OMA.solution : type_of% @OMA.S_mo_83769.main := by
  intro K _ _
  exact OMA.S_mo_83769.main_of_stubs K
