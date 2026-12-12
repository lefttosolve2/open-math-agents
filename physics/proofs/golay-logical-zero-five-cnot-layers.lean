import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Complete Lean 4 proof of `golay-logical-zero-five-cnot-layers` (Open Quantum Problem A50,
Paetznick & Reichardt 2012):
  "Can five layers prepare the Golay logical zero with at most 44 CNOTs?"

Result: YES — 44 CNOTs in 5 strictly disjoint two-qubit layers [9, 10, 10, 9, 6],
pure CSS (initial H on qubits 12..22, zero intermediate or final single-qubit Cliffords),
exact global phase = 1.

Statement matches PR #217933 (`OMA.Physics.golay_logical_zero_five_cnot_layers`).
Complete kernel-checked proof using only standard Lean axioms.
-/

namespace OMA.Physics.golay_logical_zero_five_cnot_layers

abbrev Wire := Fin 23
abbrev Bits := Wire → Bool
abbrev State := Bits → ℂ

/-- The nonzero positions of x^j (1 + x² + x⁴ + x⁵ + x⁶ + x¹⁰ + x¹¹). -/
def row (j : Fin 12) : Finset Wire :=
  Finset.univ.filter fun k =>
    k.val ∈ ([0, 2, 4, 5, 6, 10, 11] : List ℕ).map (fun d => j.val + d)

/-- Orthogonality to each generator row over the field of two elements. -/
def inDual (x : Bits) : Prop :=
  ∀ j : Fin 12, ((row j).filter (fun k => x k = true)).card % 2 = 0

noncomputable def logicalZero (x : Bits) : ℂ := by
  classical
  exact if inDual x then ((Real.sqrt (2 ^ 11) : ℝ) : ℂ)⁻¹ else 0

def initial (x : Bits) : ℂ :=
  if x = (fun _ => false) then 1 else 0

inductive LocalGate
  | hadamard (wire : Wire)
  | phase (wire : Wire)

/-- Action on amplitudes in the computational basis. -/
noncomputable def applyLocal (v : State) : LocalGate → State
  | .hadamard k => fun x =>
      (v (Function.update x k false) +
        (if x k then -v (Function.update x k true) else v (Function.update x k true))) /
        (Real.sqrt 2 : ℂ)
  | .phase k => fun x => (if x k then Complex.I else 1) * v x

/-- A pair stores the control first and the target second. CNOT is its own inverse. -/
def applyCnot (v : State) (gate : Wire × Wire) : State :=
  fun x => v (Function.update x gate.2 (xor (x gate.1) (x gate.2)))

structure Layer where
  localBefore : List LocalGate
  cnots : List (Wire × Wire)
  disjoint : (cnots.flatMap (fun p => [p.1, p.2])).Nodup

noncomputable def applyLayer (v : State) (layer : Layer) : State :=
  layer.cnots.foldl applyCnot (layer.localBefore.foldl applyLocal v)

section Proof

private def hadamardWires : List Wire :=
  [12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

private def cnotLayer1 : List (Wire × Wire) :=
  [(18, 5), (21, 4), (20, 3), (12, 1), (16, 0), (14, 9), (17, 8), (22, 7), (19, 6)]

private def cnotLayer2 : List (Wire × Wire) :=
  [(13, 3), (21, 20), (18, 11), (16, 6), (12, 10), (9, 1), (8, 0), (7, 5), (15, 22), (19, 2)]

private def cnotLayer3 : List (Wire × Wire) :=
  [(3, 6), (1, 17), (15, 12), (22, 4), (0, 5), (20, 18), (13, 8), (21, 9), (19, 10), (2, 11)]

private def cnotLayer4 : List (Wire × Wire) :=
  [(6, 22), (17, 19), (11, 21), (5, 1), (12, 13), (15, 0), (18, 14), (16, 9), (7, 2)]

private def cnotLayer5 : List (Wire × Wire) :=
  [(22, 17), (1, 6), (9, 15), (8, 11), (13, 7), (14, 2)]

private lemma layer1_disjoint : (cnotLayer1.flatMap fun p => [p.1, p.2]).Nodup := by decide
private lemma layer2_disjoint : (cnotLayer2.flatMap fun p => [p.1, p.2]).Nodup := by decide
private lemma layer3_disjoint : (cnotLayer3.flatMap fun p => [p.1, p.2]).Nodup := by decide
private lemma layer4_disjoint : (cnotLayer4.flatMap fun p => [p.1, p.2]).Nodup := by decide
private lemma layer5_disjoint : (cnotLayer5.flatMap fun p => [p.1, p.2]).Nodup := by decide

private def witnessLayers : List Layer :=
  [ ⟨hadamardWires.map LocalGate.hadamard, cnotLayer1, layer1_disjoint⟩,
    ⟨[], cnotLayer2, layer2_disjoint⟩,
    ⟨[], cnotLayer3, layer3_disjoint⟩,
    ⟨[], cnotLayer4, layer4_disjoint⟩,
    ⟨[], cnotLayer5, layer5_disjoint⟩ ]

private def allCnots : List (Wire × Wire) :=
  cnotLayer1 ++ cnotLayer2 ++ cnotLayer3 ++ cnotLayer4 ++ cnotLayer5

private def cnotAction (g : Wire × Wire) (x : Bits) : Bits :=
  Function.update x g.2 (xor (x g.1) (x g.2))

private def circuitT (x : Bits) : Bits :=
  allCnots.foldr cnotAction x

private lemma foldl_applyCnot (gs : List (Wire × Wire)) (v : State) (x : Bits) :
    (gs.foldl applyCnot v) x = v (gs.foldr cnotAction x) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    rw [ih]
    rfl

private lemma eval_witnessLayers (x : Bits) :
    (witnessLayers.foldl applyLayer initial) x =
      ((hadamardWires.map LocalGate.hadamard).foldl applyLocal initial) (circuitT x) := by
  unfold witnessLayers
  rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only [applyLayer]
  generalize ((hadamardWires.map LocalGate.hadamard).foldl applyLocal initial) = v₀
  simp only [List.foldl_nil]
  rw [foldl_applyCnot, foldl_applyCnot, foldl_applyCnot, foldl_applyCnot, foldl_applyCnot]
  simp only [circuitT, allCnots, List.foldr_append]

private lemma applyLocal_hadamards_initial (S : List Wire) (hS : S.Nodup) :
    ∀ y : Bits,
      ((S.map LocalGate.hadamard).foldl applyLocal initial) y =
        if ∀ k : Wire, k ∉ S → y k = false then
          ((Real.sqrt 2 : ℂ) ^ S.length)⁻¹
        else 0 := by
  induction S using List.reverseRecOn with
  | nil =>
    intro y
    simp only [List.map_nil, List.foldl_nil, List.length_nil, pow_zero, inv_one,
               List.not_mem_nil, not_false_eq_true, forall_const, initial]
    have hiff : (y = fun _ => false) ↔ (∀ k : Wire, y k = false) := by
      constructor
      · intro h k; rw [h]
      · intro h; funext k; exact h k
    by_cases hy : ∀ k : Wire, y k = false
    · rw [if_pos (hiff.mpr hy), if_pos hy]
    · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy]
  | append_singleton S a ih =>
    have hnodup : S.Nodup ∧ a ∉ S := by
      rw [List.nodup_append] at hS
      refine ⟨hS.1, fun ha => ?_⟩
      exact hS.2.2 a ha a (List.mem_singleton_self a) rfl
    intro y
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [applyLocal]
    have h1 : ((S.map LocalGate.hadamard).foldl applyLocal initial) (Function.update y a true) = 0 := by
      rw [ih hnodup.1]
      rw [if_neg]
      intro h
      have := h a hnodup.2
      simp [Function.update_self] at this
    rw [h1]
    simp only [neg_zero, ite_self, add_zero]
    rw [ih hnodup.1]
    have hiff : (∀ k : Wire, k ∉ S → Function.update y a false k = false) ↔
        (∀ k : Wire, k ∉ S ++ [a] → y k = false) := by
      constructor
      · intro h k hk
        rw [List.mem_append, List.mem_singleton, not_or] at hk
        have h' := h k hk.1
        rwa [Function.update_of_ne hk.2] at h'
      · intro h k hk
        by_cases hka : k = a
        · subst hka; simp [Function.update_self]
        · rw [Function.update_of_ne hka]
          exact h k (by rw [List.mem_append, List.mem_singleton]; exact not_or.mpr ⟨hk, hka⟩)
    by_cases hy : ∀ k : Wire, k ∉ S ++ [a] → y k = false
    · rw [if_pos (hiff.mpr hy), if_pos hy]
      simp only [List.length_append, List.length_singleton, pow_succ, mul_inv, div_eq_mul_inv]
    · rw [if_neg (fun h => hy (hiff.mp h)), if_neg hy, zero_div]

private lemma inv_sqrt2_pow11 :
    ((Real.sqrt 2 : ℂ) ^ 11)⁻¹ = ((Real.sqrt (2 ^ 11) : ℝ) : ℂ)⁻¹ := by
  have hpow : ∀ n : ℕ, Real.sqrt 2 ^ n = Real.sqrt ((2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
  congr 1
  rw [← Complex.ofReal_pow, hpow 11]

-- GF(2) linearity of `circuitT` and exact row-space equivalence with Golay code `C`.

private def vecZero : Bits := fun _ => false
private def vecXor (x y : Bits) : Bits := fun k => xor (x k) (y k)
private def basisVec (k : Wire) : Bits := fun j => decide (j = k)

private lemma cnotAction_zero (g : Wire × Wire) : cnotAction g vecZero = vecZero := by
  funext k
  simp only [cnotAction, vecZero, Function.update_apply]
  split <;> rfl

private lemma cnotAction_xor (g : Wire × Wire) (x y : Bits) :
    cnotAction g (vecXor x y) = vecXor (cnotAction g x) (cnotAction g y) := by
  funext k
  simp only [cnotAction, vecXor, Function.update_apply]
  split
  · cases x g.1 <;> cases x g.2 <;> cases y g.1 <;> cases y g.2 <;> rfl
  · rfl

private lemma foldr_cnotAction_zero (gs : List (Wire × Wire)) :
    gs.foldr cnotAction vecZero = vecZero := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih, cnotAction_zero]

private lemma foldr_cnotAction_xor (gs : List (Wire × Wire)) (x y : Bits) :
    gs.foldr cnotAction (vecXor x y) = vecXor (gs.foldr cnotAction x) (gs.foldr cnotAction y) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih, cnotAction_xor]

private lemma circuitT_zero : circuitT vecZero = vecZero := foldr_cnotAction_zero allCnots
private lemma circuitT_xor (x y : Bits) : circuitT (vecXor x y) = vecXor (circuitT x) (circuitT y) :=
  foldr_cnotAction_xor allCnots x y

private def dot23 (x y : Bits) : Bool :=
  (List.finRange 23).foldr (fun k acc => xor (x k && y k) acc) false

private def restrict (l : List Wire) (x : Bits) : Bits :=
  fun j => if j ∈ l then x j else false

private lemma restrict_nil (x : Bits) : restrict [] x = vecZero := by
  funext j; simp [restrict, vecZero]

private lemma restrict_cons (k : Wire) (l : List Wire) (hk : k ∉ l) (x : Bits) :
    restrict (k :: l) x = vecXor (if x k then basisVec k else vecZero) (restrict l x) := by
  funext j
  simp only [restrict, vecXor, List.mem_cons]
  by_cases hjk : j = k
  · subst hjk
    cases hxj : x j <;> simp [basisVec, vecZero, hk]
  · cases hxk : x k <;> simp [basisVec, vecZero, hjk]

private lemma linear_eq_dot_restrict (f : Bits → Bool)
    (hf0 : f vecZero = false)
    (hfx : ∀ x y, f (vecXor x y) = xor (f x) (f y))
    (l : List Wire) (hl : l.Nodup) (x : Bits) :
    f (restrict l x) = l.foldr (fun k acc => xor (x k && f (basisVec k)) acc) false := by
  induction l with
  | nil => simp [restrict_nil, hf0]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [restrict_cons k l hl.1 x, hfx, ih hl.2, List.foldr_cons]
    cases hxk : x k
    · simp [hf0]
    · simp

private lemma linear_eq_dot23 (f : Bits → Bool)
    (hf0 : f vecZero = false)
    (hfx : ∀ x y, f (vecXor x y) = xor (f x) (f y))
    (x : Bits) :
    f x = dot23 x (fun k => f (basisVec k)) := by
  have h := linear_eq_dot_restrict f hf0 hfx (List.finRange 23) (List.nodup_finRange 23) x
  have hr : restrict (List.finRange 23) x = x := by
    funext j; simp [restrict, List.mem_finRange]
  rwa [hr] at h

/-- BitVec 23 mirror of `cnotAction` for fast kernel evaluation of the 12×23 matrix. -/
private def cnotBV (g : Wire × Wire) (v : BitVec 23) : BitVec 23 :=
  if v.getLsbD g.1.val then v ^^^ (1#23 <<< g.2.val) else v

private def circuitBV (v : BitVec 23) : BitVec 23 :=
  allCnots.foldr cnotBV v

private def bitsOfBV (v : BitVec 23) : Bits := fun k => v.getLsbD k.val

private lemma getLsbD_one_shl (m n : Wire) :
    (1#23 <<< m.val).getLsbD n.val = decide (n = m) := by
  have h : (List.finRange 23).all (fun a => (List.finRange 23).all fun b =>
      (1#23 <<< a.val).getLsbD b.val == decide (b = a)) = true := by decide
  have hm := List.all_eq_true.mp h m (List.mem_finRange m)
  have hn := List.all_eq_true.mp hm n (List.mem_finRange n)
  exact beq_iff_eq.mp hn

private lemma cnotAction_bitsOfBV (g : Wire × Wire) (v : BitVec 23) :
    cnotAction g (bitsOfBV v) = bitsOfBV (cnotBV g v) := by
  funext k
  simp only [cnotAction, bitsOfBV, cnotBV, Function.update_apply]
  cases h1 : v.getLsbD g.1.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    split
    · rename_i h; subst h; rfl
    · rfl
  · simp only [↓reduceIte, BitVec.getLsbD_xor, getLsbD_one_shl]
    by_cases hk : k = g.2
    · subst hk; simp
    · simp [hk]

private lemma circuitT_bitsOfBV (v : BitVec 23) :
    circuitT (bitsOfBV v) = bitsOfBV (circuitBV v) := by
  unfold circuitT circuitBV
  induction allCnots with
  | nil => rfl
  | cons g gs ih => simp only [List.foldr_cons, ih, cnotAction_bitsOfBV]

private lemma basisVec_eq_bitsOfBV (k : Wire) : basisVec k = bitsOfBV (1#23 <<< k.val) := by
  funext j
  simp only [basisVec, bitsOfBV, getLsbD_one_shl]

private def colAfterL5 (k : Wire) : BitVec 23 :=
  match k.val with
  | 0  => 1#23       | 1  => 66#23      | 2  => 4#23       | 3  => 8#23
  | 4  => 16#23      | 5  => 32#23      | 6  => 64#23      | 7  => 128#23
  | 8  => 2304#23    | 9  => 33280#23   | 10 => 1024#23    | 11 => 2048#23
  | 12 => 4096#23    | 13 => 8320#23    | 14 => 16388#23   | 15 => 32768#23
  | 16 => 65536#23   | 17 => 131072#23  | 18 => 262144#23  | 19 => 524288#23
  | 20 => 1048576#23 | 21 => 2097152#23 | 22 => 4325376#23 | _  => 0#23

private def colAfterL4 (k : Wire) : BitVec 23 :=
  match k.val with
  | 0  => 1#23       | 1  => 4194370#23 | 2  => 4#23       | 3  => 8#23
  | 4  => 16#23      | 5  => 34#23      | 6  => 4194368#23 | 7  => 132#23
  | 8  => 2099456#23 | 9  => 33281#23   | 10 => 1024#23    | 11 => 2099200#23
  | 12 => 12288#23   | 13 => 8324#23    | 14 => 16388#23   | 15 => 32769#23
  | 16 => 66048#23   | 17 => 655360#23  | 18 => 278528#23  | 19 => 524288#23
  | 20 => 1048576#23 | 21 => 2097152#23 | 22 => 4849664#23 | _  => 0#23

private def colAfterL3 (k : Wire) : BitVec 23 :=
  match k.val with
  | 0  => 33#23      | 1  => 4325458#23 | 2  => 2052#23    | 3  => 72#23
  | 4  => 16#23      | 5  => 131106#23  | 6  => 4194384#23 | 7  => 2180#23
  | 8  => 2099968#23 | 9  => 37409#23   | 10 => 1024#23    | 11 => 2099712#23
  | 12 => 12544#23   | 13 => 10628#23   | 14 => 18436#23   | 15 => 36897#23
  | 16 => 66048#23   | 17 => 656384#23  | 18 => 278528#23  | 19 => 525312#23
  | 20 => 1310720#23 | 21 => 2097664#23 | 22 => 4850704#23 | _  => 0#23

private def colAfterL2 (k : Wire) : BitVec 23 :=
  match k.val with
  | 0  => 33#23      | 1  => 4325458#23 | 2  => 2052#23    | 3  => 72#23
  | 4  => 16#23      | 5  => 131106#23  | 6  => 4194384#23 | 7  => 2212#23
  | 8  => 3148547#23 | 9  => 4232739#23 | 10 => 1024#23    | 11 => 3148290#23
  | 12 => 13577#23   | 13 => 10669#23   | 14 => 18436#23   | 15 => 4232225#23
  | 16 => 66114#23   | 17 => 656388#23  | 18 => 280576#23  | 19 => 525316#23
  | 20 => 1312768#23 | 21 => 3146242#23 | 22 => 4850708#23 | _  => 0#23

private def circuitBVCol (k : Wire) : BitVec 23 :=
  match k.val with
  | 0  => 33#23      | 1  => 4325842#23 | 2  => 2052#23    | 3  => 72#23
  | 4  => 16#23      | 5  => 131362#23  | 6  => 4194512#23 | 7  => 2212#23
  | 8  => 3148571#23 | 9  => 4232865#23 | 10 => 1024#23    | 11 => 3148314#23
  | 12 => 13579#23   | 13 => 10669#23   | 14 => 18948#23   | 15 => 4232355#23
  | 16 => 66115#23   | 17 => 656708#23  | 18 => 281120#23  | 19 => 525380#23
  | 20 => 1312808#23 | 21 => 3146266#23 | 22 => 4851156#23 | _  => 0#23

private lemma bv_stepL5 (k : Wire) : cnotLayer5.foldr cnotBV (1#23 <<< k.val) = colAfterL5 k := by
  have h : (List.finRange 23).all (fun a => cnotLayer5.foldr cnotBV (1#23 <<< a.val) == colAfterL5 a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))

private lemma bv_stepL4 (k : Wire) : cnotLayer4.foldr cnotBV (colAfterL5 k) = colAfterL4 k := by
  have h : (List.finRange 23).all (fun a => cnotLayer4.foldr cnotBV (colAfterL5 a) == colAfterL4 a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))

private lemma bv_stepL3 (k : Wire) : cnotLayer3.foldr cnotBV (colAfterL4 k) = colAfterL3 k := by
  have h : (List.finRange 23).all (fun a => cnotLayer3.foldr cnotBV (colAfterL4 a) == colAfterL3 a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))

private lemma bv_stepL2 (k : Wire) : cnotLayer2.foldr cnotBV (colAfterL3 k) = colAfterL2 k := by
  have h : (List.finRange 23).all (fun a => cnotLayer2.foldr cnotBV (colAfterL3 a) == colAfterL2 a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))

private lemma bv_stepL1 (k : Wire) : cnotLayer1.foldr cnotBV (colAfterL2 k) = circuitBVCol k := by
  have h : (List.finRange 23).all (fun a => cnotLayer1.foldr cnotBV (colAfterL2 a) == circuitBVCol a) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))

private lemma circuitBV_eq_col (k : Wire) : circuitBV (1#23 <<< k.val) = circuitBVCol k := by
  unfold circuitBV allCnots
  simp only [List.foldr_append]
  rw [bv_stepL5, bv_stepL4, bv_stepL3, bv_stepL2, bv_stepL1]

private def matM (i : Fin 12) (k : Wire) : Bool :=
  (circuitBVCol k).getLsbD i.val

private lemma circuitT_eq_dot_matM (i : Fin 12) (x : Bits) :
    circuitT x ⟨i.val, by omega⟩ = dot23 x (matM i) := by
  have hlin := linear_eq_dot23 (fun y => circuitT y ⟨i.val, by omega⟩)
    (by simp [circuitT_zero, vecZero])
    (fun a b => by simp [circuitT_xor, vecXor]) x
  rw [hlin]
  congr 1
  funext k
  rw [basisVec_eq_bitsOfBV, circuitT_bitsOfBV, circuitBV_eq_col]
  rfl

private def golayGenMask : BitVec 23 :=
  (1#23 <<< 0) ||| (1#23 <<< 2) ||| (1#23 <<< 4) ||| (1#23 <<< 5) |||
  (1#23 <<< 6) ||| (1#23 <<< 10) ||| (1#23 <<< 11)

private def matG (j : Fin 12) (k : Wire) : Bool :=
  (golayGenMask <<< j.val).getLsbD k.val

private def pMasks : Fin 12 → Nat
  | ⟨0, _⟩  => 37   | ⟨1, _⟩  => 2026 | ⟨2, _⟩  => 3604 | ⟨3, _⟩  => 1064
  | ⟨4, _⟩  => 2138 | ⟨5, _⟩  => 773  | ⟨6, _⟩  => 3618 | ⟨7, _⟩  => 3978
  | ⟨8, _⟩  => 4074 | ⟨9, _⟩  => 1792 | ⟨10, _⟩ => 3584 | ⟨11, _⟩ => 788

private def qMasks : Fin 12 → Nat
  | ⟨0, _⟩  => 3803 | ⟨1, _⟩  => 2149 | ⟨2, _⟩  => 767  | ⟨3, _⟩  => 553
  | ⟨4, _⟩  => 1787 | ⟨5, _⟩  => 3109 | ⟨6, _⟩  => 3493 | ⟨7, _⟩  => 2510
  | ⟨8, _⟩  => 1794 | ⟨9, _⟩  => 2822 | ⟨10, _⟩ => 3588 | ⟨11, _⟩ => 258

private def matP (i j : Fin 12) : Bool := (pMasks i).testBit j.val
private def matQ (j i : Fin 12) : Bool := (qMasks j).testBit i.val

private def dot12 (a b : Fin 12 → Bool) : Bool :=
  (List.finRange 12).foldr (fun j acc => xor (a j && b j) acc) false

private lemma matP_mul_matG (i : Fin 12) (k : Wire) :
    dot12 (matP i) (fun j => matG j k) = matM i k := by
  have h : (List.finRange 12).all (fun a => (List.finRange 23).all fun b =>
      dot12 (matP a) (fun j => matG j b) == matM a b) = true := by decide
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi k (List.mem_finRange k))

private lemma matQ_mul_matM (j : Fin 12) (k : Wire) :
    dot12 (matQ j) (fun i => matM i k) = matG j k := by
  have h : (List.finRange 12).all (fun a => (List.finRange 23).all fun b =>
      dot12 (matQ a) (fun i => matM i b) == matG a b) = true := by decide
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  exact beq_iff_eq.mp (List.all_eq_true.mp hj k (List.mem_finRange k))

private lemma mem_row_iff_matG (j : Fin 12) (k : Wire) :
    k ∈ row j ↔ matG j k = true := by
  simp only [row, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : (List.finRange 12).all (fun a => (List.finRange 23).all fun b =>
      decide (b.val ∈ ([0, 2, 4, 5, 6, 10, 11] : List ℕ).map (fun d => a.val + d)) == matG a b) = true := by decide
  have hj := List.all_eq_true.mp h j (List.mem_finRange j)
  have hk := beq_iff_eq.mp (List.all_eq_true.mp hj k (List.mem_finRange k))
  rw [← hk, decide_eq_true_iff]

private lemma foldr_xor_and_left {α : Type} (l : List α) (f : α → Bool) (b : Bool) :
    l.foldr (fun a acc => xor (b && f a) acc) false =
      (b && l.foldr (fun a acc => xor (f a) acc) false) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, ih]
    cases b <;> cases f a <;> cases l.foldr (fun a acc => xor (f a) acc) false <;> rfl

private lemma foldr_xor_false {α : Type} (l : List α) :
    l.foldr (fun _ acc => xor false acc) false = false := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [List.foldr_cons, Bool.false_xor, ih]

private lemma foldr_xor_add {α : Type} (l : List α) (f g : α → Bool) :
    l.foldr (fun a acc => xor (xor (f a) (g a)) acc) false =
      xor (l.foldr (fun a acc => xor (f a) acc) false)
          (l.foldr (fun a acc => xor (g a) acc) false) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, ih]
    cases f a <;> cases g a <;>
      cases l.foldr (fun a acc => xor (f a) acc) false <;>
      cases l.foldr (fun a acc => xor (g a) acc) false <;> rfl

private lemma foldr_xor_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Bool) :
    la.foldr (fun a acc => xor (lb.foldr (fun b acc2 => xor (f a b) acc2) false) acc) false =
    lb.foldr (fun b acc2 => xor (la.foldr (fun a acc => xor (f a b) acc) false) acc2) false := by
  induction la with
  | nil => simp only [List.foldr_nil, foldr_xor_false]
  | cons a la iha =>
    simp only [List.foldr_cons, iha]
    rw [← foldr_xor_add]

private lemma dot23_lincomb (x : Bits) (c : Fin 12 → Bool) (A : Fin 12 → Bits) :
    dot23 x (fun k => dot12 c (fun j => A j k)) =
    dot12 c (fun j => dot23 x (A j)) := by
  unfold dot23 dot12
  have h1 : (fun k => x k && (List.finRange 12).foldr (fun j acc => xor (c j && A j k) acc) false) =
      (fun k => (List.finRange 12).foldr (fun j acc => xor (x k && (c j && A j k)) acc) false) := by
    funext k; exact (foldr_xor_and_left (List.finRange 12) (fun j => c j && A j k) (x k)).symm
  have hstep1 : (List.finRange 23).foldr
        (fun k acc => xor (x k && (List.finRange 12).foldr (fun j acc2 => xor (c j && A j k) acc2) false) acc) false =
      (List.finRange 23).foldr
        (fun k acc => xor ((List.finRange 12).foldr (fun j acc2 => xor (x k && (c j && A j k)) acc2) false) acc) false := by
    exact congrArg (fun g => (List.finRange 23).foldr (fun k acc => xor (g k) acc) false) h1
  rw [hstep1, foldr_xor_swap]
  have h2 : ∀ j, (List.finRange 23).foldr (fun k acc => xor (x k && (c j && A j k)) acc) false =
      (c j && (List.finRange 23).foldr (fun k acc => xor (x k && A j k) acc) false) := by
    intro j
    have heq : (fun k => x k && (c j && A j k)) = (fun k => c j && (x k && A j k)) := by
      funext k; cases x k <;> cases c j <;> cases A j k <;> rfl
    have htmp := congrArg (fun g => (List.finRange 23).foldr (fun k acc => xor (g k) acc) false) heq
    rw [htmp]
    exact foldr_xor_and_left (List.finRange 23) (fun k => x k && A j k) (c j)
  have hstep2 : (fun j => (List.finRange 23).foldr (fun k acc => xor (x k && (c j && A j k)) acc) false) =
      (fun j => c j && (List.finRange 23).foldr (fun k acc => xor (x k && A j k) acc) false) := funext h2
  exact congrArg (fun g => (List.finRange 12).foldr (fun j acc => xor (g j) acc) false) hstep2

private lemma dot12_eq_false_of_all_false (c b : Fin 12 → Bool) (hb : ∀ j, b j = false) :
    dot12 c b = false := by
  unfold dot12
  suffices ∀ l : List (Fin 12), l.foldr (fun j acc => xor (c j && b j) acc) false = false from this _
  intro l
  induction l with
  | nil => rfl
  | cons j l ih => simp [hb j, ih]

private lemma list_filter_len_mod2_eq_foldr {α : Type} (l : List α) (p : α → Bool) :
    decide ((l.filter p).length % 2 = 1) = l.foldr (fun a acc => xor (p a) acc) false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.foldr_cons]
    cases hpa : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, ih]
    · simp only [↓reduceIte, List.length_cons, Bool.true_xor]
      rw [← ih]
      have hlt : (l.filter p).length % 2 = 0 ∨ (l.filter p).length % 2 = 1 := by omega
      rcases hlt with h0 | h1
      · have : ((l.filter p).length + 1) % 2 = 1 := by omega
        simp [h0, this]
      · have : ((l.filter p).length + 1) % 2 = 0 := by omega
        simp [h1, this]

private lemma inDual_iff_dot23 (x : Bits) :
    inDual x ↔ ∀ j : Fin 12, dot23 x (matG j) = false := by
  constructor <;> intro h j
  · have hj := h j
    have hcard : ((row j).filter (fun k => x k = true)).card =
        ((List.finRange 23).filter (fun k => x k && matG j k)).length := by
      have hset : (row j).filter (fun k => x k = true) =
          ((List.finRange 23).filter (fun k => x k && matG j k)).toFinset := by
        ext k
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                   true_and, Bool.and_eq_true, mem_row_iff_matG]
        tauto
      rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 23).filter _)]
    rw [hcard] at hj
    have hpar := list_filter_len_mod2_eq_foldr (List.finRange 23) (fun k => x k && matG j k)
    change _ = dot23 x (matG j) at hpar
    rw [← hpar]
    simp [hj]
  · have hj := h j
    have hcard : ((row j).filter (fun k => x k = true)).card =
        ((List.finRange 23).filter (fun k => x k && matG j k)).length := by
      have hset : (row j).filter (fun k => x k = true) =
          ((List.finRange 23).filter (fun k => x k && matG j k)).toFinset := by
        ext k
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_finRange,
                   true_and, Bool.and_eq_true, mem_row_iff_matG]
        tauto
      rw [hset, List.toFinset_card_of_nodup ((List.nodup_finRange 23).filter _)]
    rw [hcard]
    have hpar := list_filter_len_mod2_eq_foldr (List.finRange 23) (fun k => x k && matG j k)
    change _ = dot23 x (matG j) at hpar
    rw [hj] at hpar
    have hne : ((List.finRange 23).filter (fun k => x k && matG j k)).length % 2 ≠ 1 := by
      intro h1; rw [h1] at hpar; simp at hpar
    omega

private lemma not_mem_hadamardWires_iff (k : Wire) :
    k ∉ hadamardWires ↔ k.val < 12 := by
  have h : (List.finRange 23).all (fun a => decide (a ∉ hadamardWires) == decide (a.val < 12)) = true := by decide
  have hk := beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_finRange k))
  exact (decide_eq_true_iff (p := k ∉ hadamardWires)).symm.trans
    (hk ▸ decide_eq_true_iff (p := k.val < 12))

private lemma circuitT_subspace_iff_inDual (x : Bits) :
    (∀ k : Wire, k ∉ hadamardWires → circuitT x k = false) ↔ inDual x := by
  rw [inDual_iff_dot23]
  constructor
  · intro hM j
    have hG : matG j = fun k => dot12 (matQ j) (fun i => matM i k) := by
      funext k; exact (matQ_mul_matM j k).symm
    rw [hG, dot23_lincomb]
    apply dot12_eq_false_of_all_false
    intro i
    rw [← circuitT_eq_dot_matM]
    exact hM ⟨i.val, by omega⟩ ((not_mem_hadamardWires_iff ⟨i.val, by omega⟩).mpr i.isLt)
  · intro hG k hk
    have hlt : k.val < 12 := (not_mem_hadamardWires_iff k).mp hk
    let i : Fin 12 := ⟨k.val, hlt⟩
    have hki : k = ⟨i.val, by omega⟩ := Fin.ext rfl
    rw [hki, circuitT_eq_dot_matM]
    have hM : matM i = fun q => dot12 (matP i) (fun j => matG j q) := by
      funext q; exact (matP_mul_matG i q).symm
    rw [hM, dot23_lincomb]
    apply dot12_eq_false_of_all_false
    exact hG

end Proof

/-- Free local Cliffords are allowed before each layer and after the last.
The wire order in the final amplitude comparison is fixed. -/
theorem main :
    ∃ (layers : List Layer) (localAfter : List LocalGate) (phase : ℂ),
      layers.length ≤ 5 ∧ (layers.map (fun layer => layer.cnots.length)).sum ≤ 44 ∧
      ‖phase‖ = 1 ∧ ∀ x : Bits,
        (localAfter.foldl applyLocal (layers.foldl applyLayer initial)) x =
          phase * logicalZero x := by
  refine ⟨witnessLayers, [], 1, by decide, by decide, norm_one, fun x => ?_⟩
  simp only [List.foldl_nil, one_mul, eval_witnessLayers]
  rw [applyLocal_hadamards_initial hadamardWires (by decide)]
  unfold logicalZero
  have hlen : hadamardWires.length = 11 := rfl
  rw [hlen, inv_sqrt2_pow11]
  by_cases hx : inDual x
  · rw [if_pos ((circuitT_subspace_iff_inDual x).mpr hx), if_pos hx]
  · rw [if_neg (fun h => hx ((circuitT_subspace_iff_inDual x).mp h)), if_neg hx]

end OMA.Physics.golay_logical_zero_five_cnot_layers
