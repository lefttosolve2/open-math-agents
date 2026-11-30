import OMAStatements.S_mo_343247
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.Disproof_mo_343247

/-- The Coxeter matrix of type B3 with `M 0 1 = 4`, `M 1 2 = 3`, `M 0 2 = 2`. -/
def M_B3_fun (i j : Fin 3) : ℕ :=
  match i.val, j.val with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => 1
  | 0, 1 => 4 | 1, 0 => 4
  | 1, 2 => 3 | 2, 1 => 3
  | 0, 2 => 2 | 2, 0 => 2
  | _, _ => 1

def M_B3 : CoxeterMatrix (Fin 3) where
  M := Matrix.of M_B3_fun
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j h := by
    fin_cases i <;> fin_cases j <;> simp_all [M_B3_fun]

abbrev W : Type := M_B3.Group
abbrev cs : CoxeterSystem M_B3 W := M_B3.toCoxeterSystem

/-- Concrete monoid of ℤ/2-equivariant endomorphisms of `Fin 3 × Bool` (containing B3). -/
structure SP3 where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  s0 : Bool
  s1 : Bool
  s2 : Bool
deriving DecidableEq

def SP3.eval (a : SP3) (i : Fin 3) : Fin 3 × Bool :=
  match i with
  | ⟨0, _⟩ => (a.p0, a.s0)
  | ⟨1, _⟩ => (a.p1, a.s1)
  | ⟨2, _⟩ => (a.p2, a.s2)

lemma SP3.ext {a b : SP3} (h : ∀ i : Fin 3, a.eval i = b.eval i) : a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [SP3.eval, Prod.mk.injEq] at h0 h1 h2
  rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
  rfl

def SP3.one : SP3 := ⟨0, 1, 2, false, false, false⟩

def SP3.mul (a b : SP3) : SP3 :=
  let r0 := a.eval b.p0
  let r1 := a.eval b.p1
  let r2 := a.eval b.p2
  ⟨r0.1, r1.1, r2.1, xor b.s0 r0.2, xor b.s1 r1.2, xor b.s2 r2.2⟩

lemma SP3.eval_mul (a b : SP3) (i : Fin 3) :
    (SP3.mul a b).eval i = ((a.eval (b.eval i).1).1, xor (b.eval i).2 (a.eval (b.eval i).1).2) := by
  fin_cases i <;> rfl

instance : Monoid SP3 where
  one := SP3.one
  mul := SP3.mul
  one_mul a := SP3.ext fun i => by
    change (SP3.mul SP3.one a).eval i = a.eval i
    rw [SP3.eval_mul]
    rcases h : a.eval i with ⟨j, t⟩
    fin_cases j <;> cases t <;> rfl
  mul_one a := SP3.ext fun i => by
    change (SP3.mul a SP3.one).eval i = a.eval i
    rw [SP3.eval_mul]
    cases a
    fin_cases i <;> simp [SP3.one, SP3.eval]
  mul_assoc a b c := SP3.ext fun i => by
    change (SP3.mul (SP3.mul a b) c).eval i = (SP3.mul a (SP3.mul b c)).eval i
    simp only [SP3.eval_mul]
    rcases c.eval i with ⟨j1, t1⟩
    rcases b.eval j1 with ⟨j2, t2⟩
    rcases a.eval j2 with ⟨j3, t3⟩
    cases t1 <;> cases t2 <;> cases t3 <;> rfl

def genSP3 : Fin 3 → SP3
  | ⟨0, _⟩ => ⟨0, 1, 2, false, false, true⟩
  | ⟨1, _⟩ => ⟨0, 2, 1, false, false, false⟩
  | ⟨2, _⟩ => ⟨1, 0, 2, false, false, false⟩

lemma genSP3_liftable : M_B3.IsLiftable genSP3 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

def φ : W →* SP3 := cs.lift ⟨genSP3, genSP3_liftable⟩

lemma φ_wordProd (l : List (Fin 3)) : φ (cs.wordProd l) = (l.map genSP3).prod := by
  induction l with
  | nil => simp [cs.wordProd_nil]
  | cons i rest ih =>
    rw [cs.wordProd_cons, map_mul, ih, List.map_cons, List.prod_cons, φ, cs.lift_apply_simple]

/-- Canonical shortlex reduced words for the 48 elements of B3. -/
def word (k : Fin 48) : List (Fin 3) :=
  match k.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 1]
  | 5 => [0, 2]
  | 6 => [1, 0]
  | 7 => [1, 2]
  | 8 => [2, 1]
  | 9 => [0, 1, 0]
  | 10 => [0, 1, 2]
  | 11 => [0, 2, 1]
  | 12 => [1, 0, 1]
  | 13 => [1, 0, 2]
  | 14 => [1, 2, 1]
  | 15 => [2, 1, 0]
  | 16 => [0, 1, 0, 1]
  | 17 => [0, 1, 0, 2]
  | 18 => [0, 1, 2, 1]
  | 19 => [0, 2, 1, 0]
  | 20 => [1, 0, 1, 2]
  | 21 => [1, 0, 2, 1]
  | 22 => [1, 2, 1, 0]
  | 23 => [2, 1, 0, 1]
  | 24 => [0, 1, 0, 1, 2]
  | 25 => [0, 1, 0, 2, 1]
  | 26 => [0, 1, 2, 1, 0]
  | 27 => [0, 2, 1, 0, 1]
  | 28 => [1, 0, 1, 2, 1]
  | 29 => [1, 0, 2, 1, 0]
  | 30 => [1, 2, 1, 0, 1]
  | 31 => [2, 1, 0, 1, 2]
  | 32 => [0, 1, 0, 1, 2, 1]
  | 33 => [0, 1, 0, 2, 1, 0]
  | 34 => [0, 1, 2, 1, 0, 1]
  | 35 => [0, 2, 1, 0, 1, 2]
  | 36 => [1, 0, 1, 2, 1, 0]
  | 37 => [1, 0, 2, 1, 0, 1]
  | 38 => [1, 2, 1, 0, 1, 2]
  | 39 => [0, 1, 0, 1, 2, 1, 0]
  | 40 => [0, 1, 0, 2, 1, 0, 1]
  | 41 => [0, 1, 2, 1, 0, 1, 2]
  | 42 => [1, 0, 1, 2, 1, 0, 1]
  | 43 => [1, 0, 2, 1, 0, 1, 2]
  | 44 => [0, 1, 0, 1, 2, 1, 0, 1]
  | 45 => [0, 1, 0, 2, 1, 0, 1, 2]
  | 46 => [1, 0, 1, 2, 1, 0, 1, 2]
  | 47 => [0, 1, 0, 1, 2, 1, 0, 1, 2]
  | _ => []

def wElem (k : Fin 48) : W := cs.wordProd (word k)
def elem (k : Fin 48) : SP3 := ((word k).map genSP3).prod

lemma φ_wElem (k : Fin 48) : φ (wElem k) = elem k := φ_wordProd (word k)

def permIdx (p0 p1 : Fin 3) : ℕ :=
  match p0.val, p1.val with
  | 0, 1 => 0 | 0, _ => 1
  | 1, 0 => 2 | 1, _ => 3
  | _, 0 => 4 | _, _ => 5

def codeToFin48 (c : ℕ) : Fin 48 :=
  match c with
  | 0 => 0
  | 1 => 1
  | 2 => 12
  | 3 => 16
  | 4 => 31
  | 5 => 35
  | 6 => 46
  | 7 => 47
  | 8 => 2
  | 9 => 6
  | 10 => 4
  | 11 => 9
  | 12 => 38
  | 13 => 43
  | 14 => 41
  | 15 => 45
  | 16 => 3
  | 17 => 5
  | 18 => 23
  | 19 => 27
  | 20 => 20
  | 21 => 24
  | 22 => 42
  | 23 => 44
  | 24 => 8
  | 25 => 15
  | 26 => 11
  | 27 => 19
  | 28 => 28
  | 29 => 36
  | 30 => 32
  | 31 => 39
  | 32 => 7
  | 33 => 13
  | 34 => 30
  | 35 => 37
  | 36 => 10
  | 37 => 17
  | 38 => 34
  | 39 => 40
  | 40 => 14
  | 41 => 22
  | 42 => 21
  | 43 => 29
  | 44 => 18
  | 45 => 26
  | 46 => 25
  | 47 => 33
  | _ => 0

def toFin48 (a : SP3) : Fin 48 :=
  codeToFin48 (permIdx a.p0 a.p1 * 8 + (if a.s0 then 4 else 0) + (if a.s1 then 2 else 0) + (if a.s2 then 1 else 0))

lemma toFin48_elem : ∀ k : Fin 48, toFin48 (elem k) = k := by decide

lemma wElem_injective : Function.Injective wElem := by
  intro j k h
  have h' := congrArg (fun g => toFin48 (φ g)) h
  simpa only [φ_wElem, toFin48_elem] using h'

/-- Right Cayley multiplication by simple generators. -/
def mulGen (k : Fin 48) (i : Fin 3) : Fin 48 :=
  match k.val, i.val with
  | 0, 0 => 1 | 0, 1 => 2 | 0, 2 => 3
  | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 5
  | 2, 0 => 6 | 2, 1 => 0 | 2, 2 => 7
  | 3, 0 => 5 | 3, 1 => 8 | 3, 2 => 0
  | 4, 0 => 9 | 4, 1 => 1 | 4, 2 => 10
  | 5, 0 => 3 | 5, 1 => 11 | 5, 2 => 1
  | 6, 0 => 2 | 6, 1 => 12 | 6, 2 => 13
  | 7, 0 => 13 | 7, 1 => 14 | 7, 2 => 2
  | 8, 0 => 15 | 8, 1 => 3 | 8, 2 => 14
  | 9, 0 => 4 | 9, 1 => 16 | 9, 2 => 17
  | 10, 0 => 17 | 10, 1 => 18 | 10, 2 => 4
  | 11, 0 => 19 | 11, 1 => 5 | 11, 2 => 18
  | 12, 0 => 16 | 12, 1 => 6 | 12, 2 => 20
  | 13, 0 => 7 | 13, 1 => 21 | 13, 2 => 6
  | 14, 0 => 22 | 14, 1 => 7 | 14, 2 => 8
  | 15, 0 => 8 | 15, 1 => 23 | 15, 2 => 22
  | 16, 0 => 12 | 16, 1 => 9 | 16, 2 => 24
  | 17, 0 => 10 | 17, 1 => 25 | 17, 2 => 9
  | 18, 0 => 26 | 18, 1 => 10 | 18, 2 => 11
  | 19, 0 => 11 | 19, 1 => 27 | 19, 2 => 26
  | 20, 0 => 24 | 20, 1 => 28 | 20, 2 => 12
  | 21, 0 => 29 | 21, 1 => 13 | 21, 2 => 28
  | 22, 0 => 14 | 22, 1 => 30 | 22, 2 => 15
  | 23, 0 => 27 | 23, 1 => 15 | 23, 2 => 31
  | 24, 0 => 20 | 24, 1 => 32 | 24, 2 => 16
  | 25, 0 => 33 | 25, 1 => 17 | 25, 2 => 32
  | 26, 0 => 18 | 26, 1 => 34 | 26, 2 => 19
  | 27, 0 => 23 | 27, 1 => 19 | 27, 2 => 35
  | 28, 0 => 36 | 28, 1 => 20 | 28, 2 => 21
  | 29, 0 => 21 | 29, 1 => 37 | 29, 2 => 36
  | 30, 0 => 37 | 30, 1 => 22 | 30, 2 => 38
  | 31, 0 => 35 | 31, 1 => 38 | 31, 2 => 23
  | 32, 0 => 39 | 32, 1 => 24 | 32, 2 => 25
  | 33, 0 => 25 | 33, 1 => 40 | 33, 2 => 39
  | 34, 0 => 40 | 34, 1 => 26 | 34, 2 => 41
  | 35, 0 => 31 | 35, 1 => 41 | 35, 2 => 27
  | 36, 0 => 28 | 36, 1 => 42 | 36, 2 => 29
  | 37, 0 => 30 | 37, 1 => 29 | 37, 2 => 43
  | 38, 0 => 43 | 38, 1 => 31 | 38, 2 => 30
  | 39, 0 => 32 | 39, 1 => 44 | 39, 2 => 33
  | 40, 0 => 34 | 40, 1 => 33 | 40, 2 => 45
  | 41, 0 => 45 | 41, 1 => 35 | 41, 2 => 34
  | 42, 0 => 44 | 42, 1 => 36 | 42, 2 => 46
  | 43, 0 => 38 | 43, 1 => 46 | 43, 2 => 37
  | 44, 0 => 42 | 44, 1 => 39 | 44, 2 => 47
  | 45, 0 => 41 | 45, 1 => 47 | 45, 2 => 40
  | 46, 0 => 47 | 46, 1 => 43 | 46, 2 => 42
  | 47, 0 => 46 | 47, 1 => 45 | 47, 2 => 44
  | _, _ => 0

def ruleLHS : Fin 6 → List (Fin 3)
  | ⟨0, _⟩ => [0, 2]
  | ⟨1, _⟩ => [2, 0]
  | ⟨2, _⟩ => [1, 2, 1]
  | ⟨3, _⟩ => [2, 1, 2]
  | ⟨4, _⟩ => [0, 1, 0, 1]
  | ⟨5, _⟩ => [1, 0, 1, 0]

def ruleRHS : Fin 6 → List (Fin 3)
  | ⟨0, _⟩ => [2, 0]
  | ⟨1, _⟩ => [0, 2]
  | ⟨2, _⟩ => [2, 1, 2]
  | ⟨3, _⟩ => [1, 2, 1]
  | ⟨4, _⟩ => [1, 0, 1, 0]
  | ⟨5, _⟩ => [0, 1, 0, 1]

lemma wordProd_braid02 : cs.wordProd [0, 2] = cs.wordProd [2, 0] := by
  simpa [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, M_B3, M_B3_fun] using
    cs.wordProd_braidWord_eq 0 2

lemma wordProd_braid12 : cs.wordProd [1, 2, 1] = cs.wordProd [2, 1, 2] := by
  simpa [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, M_B3, M_B3_fun] using
    cs.wordProd_braidWord_eq 2 1

lemma wordProd_braid01 : cs.wordProd [0, 1, 0, 1] = cs.wordProd [1, 0, 1, 0] := by
  simpa [CoxeterSystem.braidWord, CoxeterSystem.alternatingWord, M_B3, M_B3_fun] using
    cs.wordProd_braidWord_eq 0 1

lemma wordProd_rule (r : Fin 6) : cs.wordProd (ruleRHS r) = cs.wordProd (ruleLHS r) := by
  fin_cases r
  · exact wordProd_braid02.symm
  · exact wordProd_braid02
  · exact wordProd_braid12.symm
  · exact wordProd_braid12
  · exact wordProd_braid01.symm
  · exact wordProd_braid01

def applyMove (l : List (Fin 3)) (pos : ℕ) (r : Fin 6) : List (Fin 3) :=
  let pre := l.take pos
  let rest := l.drop pos
  let lhs := ruleLHS r
  if rest.take lhs.length == lhs then
    pre ++ ruleRHS r ++ rest.drop lhs.length
  else
    l

lemma wordProd_applyMove (l : List (Fin 3)) (pos : ℕ) (r : Fin 6) :
    cs.wordProd (applyMove l pos r) = cs.wordProd l := by
  unfold applyMove
  dsimp only
  split_ifs with h
  · have heq : (l.drop pos).take (ruleLHS r).length = ruleLHS r := beq_iff_eq.mp h
    have hsplit : l = l.take pos ++ ruleLHS r ++ (l.drop pos).drop (ruleLHS r).length := by
      have h1 : l = l.take pos ++ l.drop pos := (List.take_append_drop pos l).symm
      have h2 : l.drop pos = (l.drop pos).take (ruleLHS r).length ++ (l.drop pos).drop (ruleLHS r).length :=
        (List.take_append_drop _ _).symm
      rw [heq] at h2
      conv_lhs => rw [h1, h2]
      rw [List.append_assoc]
    conv_rhs => rw [hsplit]
    simp only [cs.wordProd_append, wordProd_rule]
  · rfl

def applyMoves (l : List (Fin 3)) (ms : List (ℕ × Fin 6)) : List (Fin 3) :=
  ms.foldl (fun acc p => applyMove acc p.1 p.2) l

lemma wordProd_applyMoves (l : List (Fin 3)) (ms : List (ℕ × Fin 6)) :
    cs.wordProd (applyMoves l ms) = cs.wordProd l := by
  induction ms generalizing l with
  | nil => rfl
  | cons p rest ih =>
    change cs.wordProd (applyMoves (applyMove l p.1 p.2) rest) = cs.wordProd l
    rw [ih, wordProd_applyMove]

def edgeMoves (k : Fin 48) (i : Fin 3) : List (ℕ × Fin 6) :=
  match k.val, i.val with
  | 3, 0 => [(0, 1)]
  | 7, 0 => [(1, 1)]
  | 8, 2 => [(0, 3)]
  | 10, 0 => [(2, 1)]
  | 11, 2 => [(1, 3)]
  | 12, 0 => [(0, 5)]
  | 15, 2 => [(2, 0), (0, 3)]
  | 19, 2 => [(3, 0), (1, 3)]
  | 20, 0 => [(3, 1), (0, 5)]
  | 21, 2 => [(2, 3)]
  | 23, 0 => [(1, 5), (0, 1)]
  | 25, 2 => [(3, 3)]
  | 29, 2 => [(4, 0), (2, 3)]
  | 30, 0 => [(2, 5), (1, 1)]
  | 31, 0 => [(4, 1), (1, 5), (0, 1)]
  | 31, 1 => [(3, 2), (2, 0), (0, 3)]
  | 33, 2 => [(5, 0), (3, 3)]
  | 34, 0 => [(3, 5), (2, 1)]
  | 35, 1 => [(4, 2), (3, 0), (1, 3)]
  | 38, 0 => [(5, 1), (2, 5), (1, 1)]
  | 41, 0 => [(6, 1), (3, 5), (2, 1)]
  | 42, 0 => [(4, 5), (3, 1), (0, 5)]
  | 43, 1 => [(5, 2), (4, 0), (2, 3)]
  | 45, 1 => [(6, 2), (5, 0), (3, 3)]
  | 46, 0 => [(7, 1), (4, 5), (3, 1), (0, 5)]
  | _, _ => []

lemma edgeMoves_ok : ∀ (k : Fin 48) (i : Fin 3),
    (word k).length < (word (mulGen k i)).length →
    applyMoves (word k ++ [i]) (edgeMoves k i) = word (mulGen k i) := by decide

lemma mulGen_invol : ∀ (k : Fin 48) (i : Fin 3), mulGen (mulGen k i) i = k := by decide

lemma mulGen_len_lt_or_gt : ∀ (k : Fin 48) (i : Fin 3),
    (word k).length < (word (mulGen k i)).length ∨
    (word (mulGen k i)).length < (word k).length := by decide

lemma wElem_mul_simple_fwd (k : Fin 48) (i : Fin 3)
    (h : (word k).length < (word (mulGen k i)).length) :
    wElem k * cs.simple i = wElem (mulGen k i) := by
  unfold wElem
  rw [← edgeMoves_ok k i h, wordProd_applyMoves, cs.wordProd_append, cs.wordProd_singleton]

lemma wElem_mul_simple (k : Fin 48) (i : Fin 3) : wElem k * cs.simple i = wElem (mulGen k i) := by
  rcases mulGen_len_lt_or_gt k i with h | h
  · exact wElem_mul_simple_fwd k i h
  · have h' : (word (mulGen k i)).length < (word (mulGen (mulGen k i) i)).length := by
      rwa [mulGen_invol]
    have hfwd := wElem_mul_simple_fwd (mulGen k i) i h'
    rw [mulGen_invol] at hfwd
    rw [← hfwd, mul_assoc, cs.simple_mul_simple_self, mul_one]

lemma wElem_zero : wElem 0 = 1 := cs.wordProd_nil

lemma wElem_surjective : Function.Surjective wElem := by
  intro g
  refine cs.simple_induction_right (p := fun g => ∃ k : Fin 48, wElem k = g) g ⟨0, wElem_zero⟩ ?_
  rintro _ i ⟨k, rfl⟩
  exact ⟨mulGen k i, (wElem_mul_simple k i).symm⟩

def mulWord (k : Fin 48) (l : List (Fin 3)) : Fin 48 := l.foldl mulGen k

lemma wElem_mulWord (k : Fin 48) (l : List (Fin 3)) :
    wElem (mulWord k l) = wElem k * cs.wordProd l := by
  induction l generalizing k with
  | nil => simp [mulWord, cs.wordProd_nil]
  | cons i rest ih =>
    change wElem (mulWord (mulGen k i) rest) = wElem k * cs.wordProd (i :: rest)
    rw [ih, ← wElem_mul_simple, cs.wordProd_cons, mul_assoc]

def mul48 (a b : Fin 48) : Fin 48 := mulWord a (word b)
def inv48 (a : Fin 48) : Fin 48 := mulWord 0 (word a).reverse
def gen48 (i : Fin 3) : Fin 48 := mulGen 0 i

lemma wElem_mul48 (a b : Fin 48) : wElem (mul48 a b) = wElem a * wElem b :=
  wElem_mulWord a (word b)

lemma wElem_inv48 (a : Fin 48) : wElem (inv48 a) = (wElem a)⁻¹ := by
  unfold inv48
  rw [wElem_mulWord, wElem_zero, one_mul, cs.wordProd_reverse]
  rfl

lemma wElem_gen48 (i : Fin 3) : wElem (gen48 i) = cs.simple i := by
  unfold gen48
  rw [← wElem_mul_simple, wElem_zero, one_mul]

/-- Exact length function via `word`. -/
def len48 (k : Fin 48) : ℕ := (word k).length

lemma len48_mulGen_le : ∀ (k : Fin 48) (i : Fin 3), len48 (mulGen k i) ≤ len48 k + 1 := by decide

lemma len48_mulWord_le (k : Fin 48) (l : List (Fin 3)) :
    len48 (mulWord k l) ≤ len48 k + l.length := by
  induction l generalizing k with
  | nil => simp [mulWord]
  | cons i rest ih =>
    change len48 (mulWord (mulGen k i) rest) ≤ len48 k + (rest.length + 1)
    have h1 := ih (mulGen k i)
    have h2 := len48_mulGen_le k i
    omega

lemma length_wElem (k : Fin 48) : cs.length (wElem k) = len48 k := by
  apply le_antisymm
  · exact cs.length_wordProd_le (word k)
  · rcases cs.exists_isReduced (wElem k) with ⟨l, hl, hprod⟩
    have hEq : wElem (mulWord 0 l) = wElem k := by
      rw [wElem_mulWord, wElem_zero, one_mul, ← hprod]
    have hk : mulWord 0 l = k := wElem_injective hEq
    have hle := len48_mulWord_le 0 l
    rw [hk] at hle
    have h0 : len48 0 = 0 := rfl
    have hl' : l.length = cs.length (wElem k) := by rw [← hl.eq, ← hprod]
    omega

/-- The 9 reflections in B3. -/
def refls48 : List (Fin 48) := [1, 2, 3, 9, 12, 14, 26, 31, 42]

def reflWitness (t : Fin 48) : Fin 48 × Fin 3 :=
  match t.val with
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 9 => (1, 1)
  | 12 => (2, 0)
  | 14 => (2, 2)
  | 26 => (4, 2)
  | 31 => (8, 0)
  | 42 => (12, 2)
  | _ => (0, 0)

lemma refl_fwd : ∀ (u : Fin 48) (i : Fin 3),
    mul48 (mul48 u (gen48 i)) (inv48 u) ∈ refls48 := by decide

lemma refl_bwd : ∀ t ∈ refls48,
    t = mul48 (mul48 (reflWitness t).1 (gen48 (reflWitness t).2)) (inv48 (reflWitness t).1) := by decide

lemma isReflection_wElem (t : Fin 48) : cs.IsReflection (wElem t) ↔ t ∈ refls48 := by
  constructor
  · rintro ⟨w, i, hw⟩
    rcases wElem_surjective w with ⟨u, rfl⟩
    have hEq : wElem t = wElem (mul48 (mul48 u (gen48 i)) (inv48 u)) := by
      rw [wElem_mul48, wElem_mul48, wElem_gen48, wElem_inv48, hw]
    rw [wElem_injective hEq]
    exact refl_fwd u i
  · intro ht
    have h := refl_bwd t ht
    refine ⟨wElem (reflWitness t).1, (reflWitness t).2, ?_⟩
    rw [← wElem_gen48, ← wElem_inv48, ← wElem_mul48, ← wElem_mul48, ← h]

/-- Bruhat order upper bound (bitmasks) and lower bound (chains). -/
def step48 (a b : Fin 48) : Bool :=
  refls48.any fun t => (b == mul48 t a) && decide (len48 a < len48 b)

lemma step48_iff (a b : Fin 48) :
    step48 a b = true ↔
    ∃ t, cs.IsReflection t ∧ wElem b = t * wElem a ∧ cs.length (wElem a) < cs.length (wElem b) := by
  simp only [step48, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hmul, hlt⟩
    refine ⟨wElem k, (isReflection_wElem k).mpr hk, ?_, ?_⟩
    · rw [← wElem_mul48, hmul]
    · rwa [length_wElem, length_wElem]
  · rintro ⟨t, ht, hmul, hlt⟩
    rcases wElem_surjective t with ⟨k, rfl⟩
    refine ⟨k, (isReflection_wElem k).mp ht, ?_, ?_⟩
    · apply wElem_injective; rwa [wElem_mul48]
    · rwa [length_wElem, length_wElem] at hlt

def bruhatMask (a : Fin 48) : ℕ :=
  match a.val with
  | 0 => 281474976710655
  | 1 => 281474976693874
  | 2 => 281474976710612
  | 3 => 281474976640424
  | 4 => 281474972458512
  | 5 => 281474976623648
  | 6 => 281474976428608
  | 7 => 281474833474688
  | 8 => 281474958674176
  | 9 => 281196593086976
  | 10 => 281335777592320
  | 11 => 281474954430464
  | 12 => 281474904428544
  | 13 => 281474833195008
  | 14 => 281474815508480
  | 15 => 281470359339008
  | 16 => 281196525322240
  | 17 => 281058482454528
  | 18 => 281335759634432
  | 19 => 281192247590912
  | 20 => 280210395103232
  | 21 => 281438236704768
  | 22 => 281470216175616
  | 23 => 280842685382656
  | 24 => 279933100228608
  | 25 => 272159226200064
  | 26 => 281054137024512
  | 27 => 280564577861632
  | 28 => 280173870055424
  | 29 => 278941482876928
  | 30 => 280806035554304
  | 31 => 257597106028544
  | 32 => 271033911214080
  | 33 => 195171903864832
  | 34 => 271596551929856
  | 35 => 257320080637952
  | 36 => 277695405490176
  | 37 => 278313880780800
  | 38 => 257560598806528
  | 39 => 194063802302464
  | 40 => 194613558116352
  | 41 => 248489627877376
  | 42 => 233096465088512
  | 43 => 255086697644032
  | 44 => 158329674399744
  | 45 => 175921860444160
  | 46 => 211106232532992
  | 47 => 140737488355328
  | _ => 0

def bruhat48 (a b : Fin 48) : Bool := (bruhatMask a).testBit b.val

lemma bruhat48_refl : ∀ a : Fin 48, bruhat48 a a = true := by decide

lemma bruhatMask_step : ∀ (a : Fin 48), ∀ t ∈ refls48,
    len48 a < len48 (mul48 t a) →
    (bruhatMask (mul48 t a) &&& bruhatMask a) = bruhatMask (mul48 t a) := by decide

lemma le_imp_bruhat48 {a b : Fin 48} (h : OMA.S_mo_343247.le cs (wElem a) (wElem b)) :
    bruhat48 a b = true := by
  suffices ∀ u v : W, OMA.S_mo_343247.le cs u v →
      ∀ a b : Fin 48, u = wElem a → v = wElem b → bruhat48 a b = true from
    this _ _ h a b rfl rfl
  intro u v huv
  refine Relation.ReflTransGen.head_induction_on huv ?_ ?_
  · intro a b ha hb
    have hab : a = b := wElem_injective (ha.symm.trans hb)
    subst hab
    exact bruhat48_refl a
  · intro u1 u2 hstep _ ih a b ha hb
    rcases wElem_surjective u2 with ⟨c, rfl⟩
    subst ha
    have hbc : bruhat48 c b = true := ih c b rfl hb
    have hs : step48 a c = true := (step48_iff a c).mpr hstep
    simp only [step48, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
    rcases hs with ⟨t, ht, rfl, hlt⟩
    have hand := bruhatMask_step a t ht hlt
    have hbit := congrArg (fun n => n.testBit b.val) hand
    rw [Nat.testBit_and] at hbit
    unfold bruhat48 at hbc ⊢
    rw [hbc, Bool.true_and] at hbit
    exact hbit

def validChain (a b : Fin 48) (ch : List (Fin 48)) : Bool :=
  match ch with
  | [] => a == b
  | c :: rest => step48 a c && validChain c b rest

lemma validChain_le {a b : Fin 48} {ch : List (Fin 48)} (h : validChain a b ch = true) :
    OMA.S_mo_343247.le cs (wElem a) (wElem b) := by
  induction ch generalizing a with
  | nil =>
    simp only [validChain, beq_iff_eq] at h
    subst h
    exact Relation.ReflTransGen.refl
  | cons c rest ih =>
    simp only [validChain, Bool.and_eq_true] at h
    exact Relation.ReflTransGen.head ((step48_iff a c).mp h.1) (ih h.2)

/-- Counterexample: x = wElem 1 (len 1), y = wElem 5 (len 2), w = wElem 42 (len 7). -/
def Nxw : List (Fin 48) := [2, 3, 9, 12, 14, 26]
def Nyw : List (Fin 48) := [2, 9, 12, 14, 26, 31]

def chainX (k : Fin 48) : List (Fin 48) :=
  match k.val with
  | 2 => [9, 32, 42]
  | 3 => [10, 20, 42]
  | 9 => [9, 32, 42]
  | 12 => [24, 32, 42]
  | 14 => [26, 34, 42]
  | 26 => [25, 32, 42]
  | _ => []

def chainY (k : Fin 48) : List (Fin 48) :=
  match k.val with
  | 2 => [20, 42]
  | 9 => [20, 42]
  | 12 => [32, 42]
  | 14 => [23, 42]
  | 26 => [23, 42]
  | 31 => [34, 42]
  | _ => []

lemma Nxw_sub : ∀ k ∈ Nxw,
    k ∈ refls48 ∧ step48 1 (mul48 k 1) = true ∧ (1 : Fin 48) ≠ mul48 k 1 ∧
    validChain (mul48 k 1) 42 (chainX k) = true := by decide

lemma Nxw_sup : ∀ k : Fin 48,
    k ∈ refls48 → bruhat48 1 (mul48 k 1) = true → (1 : Fin 48) ≠ mul48 k 1 →
    bruhat48 (mul48 k 1) 42 = true → k ∈ Nxw := by decide

lemma Nyw_sub : ∀ k ∈ Nyw,
    k ∈ refls48 ∧ step48 5 (mul48 k 5) = true ∧ (5 : Fin 48) ≠ mul48 k 5 ∧
    validChain (mul48 k 5) 42 (chainY k) = true := by decide

lemma Nyw_sup : ∀ k : Fin 48,
    k ∈ refls48 → bruhat48 5 (mul48 k 5) = true → (5 : Fin 48) ≠ mul48 k 5 →
    bruhat48 (mul48 k 5) 42 = true → k ∈ Nyw := by decide

lemma N_xw_eq : OMA.S_mo_343247.N cs (wElem 1) (wElem 42) = wElem '' (Nxw.toFinset : Set (Fin 48)) := by
  ext g
  rcases wElem_surjective g with ⟨k, rfl⟩
  simp only [OMA.S_mo_343247.N, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨ht, h1, hne, h2⟩
    rw [← wElem_mul48] at h1 hne h2
    refine ⟨k, Nxw_sup k ((isReflection_wElem k).mp ht) (le_imp_bruhat48 h1) ?_ (le_imp_bruhat48 h2), rfl⟩
    intro hEq; exact hne (congrArg wElem hEq)
  · rintro ⟨k', hk', hEq⟩
    have hk : k' = k := wElem_injective hEq
    subst hk
    rcases Nxw_sub k' hk' with ⟨hrefl, hstep, hne, hch⟩
    refine ⟨(isReflection_wElem k').mpr hrefl, ?_, ?_, ?_⟩
    · rw [← wElem_mul48]
      exact Relation.ReflTransGen.single ((step48_iff 1 (mul48 k' 1)).mp hstep)
    · rw [← wElem_mul48]
      intro hEq'; exact hne (wElem_injective hEq')
    · rw [← wElem_mul48]
      exact validChain_le hch

lemma N_yw_eq : OMA.S_mo_343247.N cs (wElem 5) (wElem 42) = wElem '' (Nyw.toFinset : Set (Fin 48)) := by
  ext g
  rcases wElem_surjective g with ⟨k, rfl⟩
  simp only [OMA.S_mo_343247.N, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset]
  constructor
  · rintro ⟨ht, h1, hne, h2⟩
    rw [← wElem_mul48] at h1 hne h2
    refine ⟨k, Nyw_sup k ((isReflection_wElem k).mp ht) (le_imp_bruhat48 h1) ?_ (le_imp_bruhat48 h2), rfl⟩
    intro hEq; exact hne (congrArg wElem hEq)
  · rintro ⟨k', hk', hEq⟩
    have hk : k' = k := wElem_injective hEq
    subst hk
    rcases Nyw_sub k' hk' with ⟨hrefl, hstep, hne, hch⟩
    refine ⟨(isReflection_wElem k').mpr hrefl, ?_, ?_, ?_⟩
    · rw [← wElem_mul48]
      exact Relation.ReflTransGen.single ((step48_iff 5 (mul48 k' 5)).mp hstep)
    · rw [← wElem_mul48]
      intro hEq'; exact hne (wElem_injective hEq')
    · rw [← wElem_mul48]
      exact validChain_le hch

lemma ncard_Nxw : (OMA.S_mo_343247.N cs (wElem 1) (wElem 42)).ncard = 6 := by
  rw [N_xw_eq, Set.ncard_image_of_injective _ wElem_injective, Set.ncard_coe_finset]
  decide

lemma ncard_Nyw : (OMA.S_mo_343247.N cs (wElem 5) (wElem 42)).ncard = 6 := by
  rw [N_yw_eq, Set.ncard_image_of_injective _ wElem_injective, Set.ncard_coe_finset]
  decide

lemma df_xw : OMA.S_mo_343247.df cs (wElem 1) (wElem 42) = 0 := by
  rw [OMA.S_mo_343247.df, ncard_Nxw, length_wElem, length_wElem]
  decide

lemma df_yw : OMA.S_mo_343247.df cs (wElem 5) (wElem 42) = 1 := by
  rw [OMA.S_mo_343247.df, ncard_Nyw, length_wElem, length_wElem]
  decide

lemma le_xy : OMA.S_mo_343247.le cs (wElem 1) (wElem 5) :=
  validChain_le (ch := [5]) (by decide)

lemma le_yw : OMA.S_mo_343247.le cs (wElem 5) (wElem 42) :=
  validChain_le (ch := [10, 20, 42]) (by decide)

lemma le_xw : OMA.S_mo_343247.le cs (wElem 1) (wElem 42) :=
  Relation.ReflTransGen.trans le_xy le_yw

end OMA.Disproof_mo_343247

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343247.main) := by
  intro h
  have hiff := h (Fin 3) OMA.Disproof_mo_343247.M_B3 OMA.Disproof_mo_343247.W
    OMA.Disproof_mo_343247.cs (OMA.Disproof_mo_343247.wElem 1) (OMA.Disproof_mo_343247.wElem 42)
    OMA.Disproof_mo_343247.le_xw
  have h0 : OMA.S_mo_343247.df OMA.Disproof_mo_343247.cs (OMA.Disproof_mo_343247.wElem 5)
      (OMA.Disproof_mo_343247.wElem 42) = 0 :=
    hiff.mp OMA.Disproof_mo_343247.df_xw (OMA.Disproof_mo_343247.wElem 5)
      OMA.Disproof_mo_343247.le_xy OMA.Disproof_mo_343247.le_yw
  rw [OMA.Disproof_mo_343247.df_yw] at h0
  omega
