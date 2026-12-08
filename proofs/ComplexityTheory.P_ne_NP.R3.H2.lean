import OMAReductions.R_ComplexityTheory_P_ne_NP_R3
import Mathlib

namespace OPSPart1

/-!
# Part 1: Composable Boolean Circuits, Fixed-Length Encoding, Majority Soundness & Universal Evaluator
-/

abbrev Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ

def valid (n : ℕ) (c : Circuit) : Prop :=
  c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
    let g := c.1[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

def evalWires (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) : List Bool :=
  gs.foldl (fun (w : List Bool) g =>
    w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x

def run (c : Circuit) (x : List Bool) : Bool :=
  (evalWires c.1 x)[c.2]?.getD false

def bitsToNat (x : List Bool) : ℕ :=
  x.foldl (fun a b => 2 * a + cond b 1 0) 0

def small (n bound : ℕ) (table : List Bool) : Prop :=
  ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
    ∀ x : List Bool, x.length = n →
      run c x = (table[bitsToNat x]?).getD false

/- ## Basic `evalWires` and `bitsToNat` lemmas -/

lemma evalWires_nil (x : List Bool) : evalWires [] x = x := rfl

lemma evalWires_append (gs₁ gs₂ : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    evalWires (gs₁ ++ gs₂) x = evalWires gs₂ (evalWires gs₁ x) := by
  unfold evalWires; exact List.foldl_append

lemma evalWires_snoc (gs : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (g : (Bool → Bool → Bool) × ℕ × ℕ) (x : List Bool) :
    evalWires (gs ++ [g]) x =
      evalWires gs x ++ [g.1 ((evalWires gs x)[g.2.1]?.getD false) ((evalWires gs x)[g.2.2]?.getD false)] := by
  rw [evalWires_append]; rfl

lemma evalWires_length (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (x : List Bool) :
    (evalWires gs x).length = x.length + gs.length := by
  induction gs generalizing x with
  | nil => simp [evalWires]
  | cons g tl ih =>
    simp only [evalWires, List.foldl_cons, List.length_cons]
    change (evalWires tl _).length = _
    rw [ih]
    simp; omega

lemma evalWires_getElem?_append_left (gs₁ gs₂ : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (x : List Bool) (k : ℕ) (hk : k < x.length + gs₁.length) :
    (evalWires (gs₁ ++ gs₂) x)[k]? = (evalWires gs₁ x)[k]? := by
  rw [evalWires_append]
  have hlen : (evalWires gs₁ x).length = x.length + gs₁.length := evalWires_length gs₁ x
  induction gs₂ generalizing gs₁ x with
  | nil => rfl
  | cons g tl ih =>
    have hstep : evalWires (g :: tl) (evalWires gs₁ x) =
        evalWires tl (evalWires (gs₁ ++ [g]) x) := by
      rw [evalWires_snoc]; rfl
    rw [hstep]
    have h1 := ih (gs₁ ++ [g]) x (by simp; omega) (evalWires_length _ _)
    rw [h1, evalWires_snoc, List.getElem?_append_left (by omega)]

lemma evalWires_getElem?_init (gs : List ((Bool → Bool → Bool) × ℕ × ℕ))
    (x : List Bool) (k : ℕ) (hk : k < x.length) :
    (evalWires gs x)[k]? = x[k]? := by
  simpa [evalWires_nil] using evalWires_getElem?_append_left [] gs x k (by simpa using hk)

lemma bitsToNat_cons (b : Bool) (tl : List Bool) :
    bitsToNat (b :: tl) = (cond b 1 0) * 2 ^ tl.length + bitsToNat tl := by
  unfold bitsToNat
  have hgen : ∀ (l : List Bool) (acc : ℕ),
      l.foldl (fun a c => 2 * a + cond c 1 0) acc =
        acc * 2 ^ l.length + l.foldl (fun a c => 2 * a + cond c 1 0) 0 := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons c cs ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (2 * acc + cond c 1 0), ih (2 * 0 + cond c 1 0)]
      ring
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact hgen tl (cond b 1 0)

lemma bitsToNat_lt (x : List Bool) : bitsToNat x < 2 ^ x.length := by
  induction x with
  | nil => simp [bitsToNat]
  | cons b tl ih =>
    rw [bitsToNat_cons, List.length_cons]
    cases b <;> simp <;> omega

def natToBits (b v : ℕ) : List Bool :=
  match b with
  | 0 => []
  | b' + 1 => natToBits b' (v / 2) ++ [decide (v % 2 = 1)]

lemma natToBits_length (b v : ℕ) : (natToBits b v).length = b := by
  induction b generalizing v with
  | zero => rfl
  | succ b' ih => simp [natToBits, ih]

lemma bitsToNat_append (l₁ l₂ : List Bool) :
    bitsToNat (l₁ ++ l₂) = bitsToNat l₁ * 2 ^ l₂.length + bitsToNat l₂ := by
  induction l₁ with
  | nil => simp [bitsToNat]
  | cons a tl ih =>
    simp only [List.cons_append, bitsToNat_cons, List.length_append, pow_add]
    rw [ih]; ring

lemma bitsToNat_natToBits (b v : ℕ) (hv : v < 2 ^ b) : bitsToNat (natToBits b v) = v := by
  induction b generalizing v with
  | zero => simp at hv; simp [natToBits, bitsToNat, hv]
  | succ b' ih =>
    simp only [natToBits]
    rw [bitsToNat_append]
    have hdiv : v / 2 < 2 ^ b' := by
      have : 2 ^ (b' + 1) = 2 ^ b' * 2 := by ring
      omega
    rw [ih (v / 2) hdiv]
    simp only [List.length_singleton, pow_one, bitsToNat, List.foldl_cons, List.foldl_nil,
      Nat.mul_zero, Nat.zero_add]
    by_cases hmod : v % 2 = 1
    · simp [hmod]; omega
    · simp [hmod]; omega

/- ## Composable Circuit Builder (`CEnv`) -/

structure CEnv (n : ℕ) where
  gs : List ((Bool → Bool → Bool) × ℕ × ℕ)
  hvalid : ∀ i (hi : i < gs.length),
    let g := gs[i]
    g.2.1 < n + i ∧ g.2.2 < n + i

namespace CEnv

variable {n : ℕ}

def empty (n : ℕ) : CEnv n := ⟨[], fun _ hi => absurd hi (by simp)⟩

def size (E : CEnv n) : ℕ := E.gs.length

def wireVal (E : CEnv n) (x : List Bool) (w : ℕ) : Bool :=
  (evalWires E.gs x)[w]?.getD false

def toCircuit (E : CEnv n) (out : ℕ) : Circuit := (E.gs, out)

lemma toCircuit_valid (E : CEnv n) (out : ℕ) (hout : out < n + E.size) :
    valid n (E.toCircuit out) :=
  ⟨hout, E.hvalid⟩

lemma run_toCircuit (E : CEnv n) (out : ℕ) (x : List Bool) :
    run (E.toCircuit out) x = E.wireVal x out := rfl

lemma wireVal_input (E : CEnv n) (x : List Bool) (i : ℕ) (hi : i < x.length) :
    E.wireVal x i = x[i]?.getD false := by
  unfold wireVal; rw [evalWires_getElem?_init _ _ _ hi]

/-- Extension relation: `E₂` extends `E₁` by appending gates. -/
def Extends (E₁ E₂ : CEnv n) : Prop :=
  ∃ suf, E₂.gs = E₁.gs ++ suf

lemma Extends.refl (E : CEnv n) : E.Extends E := ⟨[], by simp⟩

lemma Extends.trans {E₁ E₂ E₃ : CEnv n} (h₁ : E₁.Extends E₂) (h₂ : E₂.Extends E₃) :
    E₁.Extends E₃ := by
  rcases h₁ with ⟨s₁, hs₁⟩; rcases h₂ with ⟨s₂, hs₂⟩
  exact ⟨s₁ ++ s₂, by rw [hs₂, hs₁, List.append_assoc]⟩

lemma Extends.size_le {E₁ E₂ : CEnv n} (h : E₁.Extends E₂) : E₁.size ≤ E₂.size := by
  rcases h with ⟨s, hs⟩; simp [size, hs]

lemma Extends.wireVal_eq {E₁ E₂ : CEnv n} (h : E₁.Extends E₂) (x : List Bool)
    (hx : x.length = n) (w : ℕ) (hw : w < n + E₁.size) :
    E₂.wireVal x w = E₁.wireVal x w := by
  rcases h with ⟨s, hs⟩
  unfold wireVal
  rw [hs, evalWires_getElem?_append_left E₁.gs s x w (by rw [hx]; exact hw)]

/-- Append a single gate `(op, i1, i2)`. -/
def addGate (E : CEnv n) (op : Bool → Bool → Bool) (i1 i2 : ℕ)
    (h1 : i1 < n + E.size) (h2 : i2 < n + E.size) : CEnv n × ℕ :=
  let E' : CEnv n :=
    ⟨E.gs ++ [(op, i1, i2)], by
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < E.gs.length
      · have hget : (E.gs ++ [(op, i1, i2)])[i] = E.gs[i] := List.getElem_append_left hlt
        simpa [hget] using E.hvalid i hlt
      · have heq : i = E.gs.length := by omega
        subst heq
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
        exact ⟨h1, h2⟩⟩
  (E', n + E.size)

lemma addGate_extends (E : CEnv n) (op i1 i2 h1 h2) :
    E.Extends (E.addGate op i1 i2 h1 h2).1 := ⟨[(op, i1, i2)], rfl⟩

lemma addGate_size (E : CEnv n) (op i1 i2 h1 h2) :
    (E.addGate op i1 i2 h1 h2).1.size = E.size + 1 := by
  simp [addGate, size]

lemma addGate_wire_lt (E : CEnv n) (op i1 i2 h1 h2) :
    (E.addGate op i1 i2 h1 h2).2 < n + (E.addGate op i1 i2 h1 h2).1.size := by
  simp [addGate, size]

lemma addGate_wireVal (E : CEnv n) (op i1 i2 h1 h2) (x : List Bool) (hx : x.length = n) :
    (E.addGate op i1 i2 h1 h2).1.wireVal x (E.addGate op i1 i2 h1 h2).2 =
      op (E.wireVal x i1) (E.wireVal x i2) := by
  unfold wireVal addGate
  dsimp only [size]
  rw [evalWires_snoc]
  have hlen : (evalWires E.gs x).length = n + E.gs.length := by rw [evalWires_length, hx]
  rw [List.getElem?_append_right (by omega)]
  simp [hlen]

/-- Primitive gates (require `0 < n` so wire `0` always exists as a dummy input for constants). -/
def addConst (hn : 0 < n) (E : CEnv n) (b : Bool) : CEnv n × ℕ :=
  E.addGate (fun _ _ => b) 0 0 (by omega) (by omega)

lemma addConst_extends (hn : 0 < n) (E : CEnv n) (b : Bool) : E.Extends (E.addConst hn b).1 :=
  E.addGate_extends _ _ _ _ _

lemma addConst_size (hn : 0 < n) (E : CEnv n) (b : Bool) : (E.addConst hn b).1.size = E.size + 1 :=
  E.addGate_size _ _ _ _ _

lemma addConst_wire_lt (hn : 0 < n) (E : CEnv n) (b : Bool) :
    (E.addConst hn b).2 < n + (E.addConst hn b).1.size :=
  E.addGate_wire_lt _ _ _ _ _

lemma addConst_wireVal (hn : 0 < n) (E : CEnv n) (b : Bool) (x : List Bool) (hx : x.length = n) :
    (E.addConst hn b).1.wireVal x (E.addConst hn b).2 = b :=
  E.addGate_wireVal _ _ _ _ _ x hx

def addNot (E : CEnv n) (a : ℕ) (ha : a < n + E.size) : CEnv n × ℕ :=
  E.addGate (fun u _ => !u) a a ha ha

def addAnd (E : CEnv n) (a b : ℕ) (ha : a < n + E.size) (hb : b < n + E.size) : CEnv n × ℕ :=
  E.addGate (fun u v => u && v) a b ha hb

def addOr (E : CEnv n) (a b : ℕ) (ha : a < n + E.size) (hb : b < n + E.size) : CEnv n × ℕ :=
  E.addGate (fun u v => u || v) a b ha hb

def addXor (E : CEnv n) (a b : ℕ) (ha : a < n + E.size) (hb : b < n + E.size) : CEnv n × ℕ :=
  E.addGate (fun u v => xor u v) a b ha hb

def addXnor (E : CEnv n) (a b : ℕ) (ha : a < n + E.size) (hb : b < n + E.size) : CEnv n × ℕ :=
  E.addGate (fun u v => u == v) a b ha hb

/-- 3-gate MUX: `if s then a else b`, using `(s && a) || ((!s) && b)` in 3 gates! -/
def addMux (E : CEnv n) (s a b : ℕ)
    (hs : s < n + E.size) (ha : a < n + E.size) (hb : b < n + E.size) : CEnv n × ℕ :=
  let p1 := E.addGate (fun u v => u && v) s a hs ha
  let h1 : E.Extends p1.1 := E.addGate_extends _ _ _ _ _
  let p2 := p1.1.addGate (fun u v => (!u) && v) s b
    (lt_of_lt_of_le hs (by have := h1.size_le; omega))
    (lt_of_lt_of_le hb (by have := h1.size_le; omega))
  let h2 : p1.1.Extends p2.1 := p1.1.addGate_extends _ _ _ _ _
  p2.1.addGate (fun u v => u || v) p1.2 p2.2
    (lt_of_lt_of_le (E.addGate_wire_lt _ _ _ _ _) (by have := h2.size_le; dsimp only [p1] at this ⊢; omega))
    (p1.1.addGate_wire_lt _ _ _ _ _)

lemma addMux_extends (E : CEnv n) (s a b hs ha hb) : E.Extends (E.addMux s a b hs ha hb).1 := by
  unfold addMux
  exact (E.addGate_extends _ _ _ _ _).trans
    ((addGate_extends _ _ _ _ _ _).trans (addGate_extends _ _ _ _ _ _))

lemma addMux_size (E : CEnv n) (s a b hs ha hb) : (E.addMux s a b hs ha hb).1.size = E.size + 3 := by
  unfold addMux; simp [addGate_size]

lemma addMux_wire_lt (E : CEnv n) (s a b hs ha hb) :
    (E.addMux s a b hs ha hb).2 < n + (E.addMux s a b hs ha hb).1.size := by
  unfold addMux; exact addGate_wire_lt _ _ _ _ _ _

lemma addMux_wireVal (E : CEnv n) (s a b hs ha hb) (x : List Bool) (hx : x.length = n) :
    (E.addMux s a b hs ha hb).1.wireVal x (E.addMux s a b hs ha hb).2 =
      if E.wireVal x s then E.wireVal x a else E.wireVal x b := by
  unfold addMux
  dsimp only
  rw [addGate_wireVal]
  · have h1 := E.addGate_extends (fun u v => u && v) s a hs ha
    have h2 := (E.addGate (fun u v => u && v) s a hs ha).1.addGate_extends
      (fun u v => (!u) && v) s b (by have := h1.size_le; omega) (by have := h1.size_le; omega)
    rw [h2.wireVal_eq x hx _ (E.addGate_wire_lt _ _ _ _ _)]
    rw [addGate_wireVal _ _ _ _ _ _ x hx, addGate_wireVal _ _ _ _ _ _ x hx]
    rw [h1.wireVal_eq x hx s hs, h1.wireVal_eq x hx b hb]
    cases E.wireVal x s <;> simp
  · exact hx

/-- Embed a valid `k`-input circuit `C` into `E` with input wires `inW : Fin k → ℕ`. -/
def addSubCircuit (E : CEnv n) {k : ℕ} (C : Circuit) (hC : valid k C)
    (inW : Fin k → ℕ) (hinW : ∀ i, inW i < n + E.size) : CEnv n × ℕ :=
  let base := n + E.size
  let remap (idx : ℕ) : ℕ :=
    if h : idx < k then inW ⟨idx, h⟩ else base + (idx - k)
  let gs' := C.1.map fun g => (g.1, remap g.2.1, remap g.2.2)
  let E' : CEnv n :=
    ⟨E.gs ++ gs', by
      intro i hi
      simp only [List.length_append, gs', List.length_map] at hi
      by_cases hlt : i < E.gs.length
      · have hget : (E.gs ++ gs')[i] = E.gs[i] := List.getElem_append_left hlt
        simpa [hget] using E.hvalid i hlt
      · let j := i - E.gs.length
        have hj : j < C.1.length := by omega
        have hget : (E.gs ++ gs')[i] = (C.1[j].1, remap C.1[j].2.1, remap C.1[j].2.2) := by
          rw [List.getElem_append_right (by omega)]
          simp [gs', j]
        have hCj := hC.2 j hj
        rw [hget]
        constructor
        · dsimp only [remap]
          split_ifs with h1
          · exact lt_of_lt_of_le (hinW ⟨_, h1⟩) (by simp [size]; omega)
          · simp [base, size]; omega
        · dsimp only [remap]
          split_ifs with h2
          · exact lt_of_lt_of_le (hinW ⟨_, h2⟩) (by simp [size]; omega)
          · simp [base, size]; omega⟩
  (E', remap C.2)

lemma addSubCircuit_extends (E : CEnv n) {k : ℕ} (C : Circuit) (hC : valid k C)
    (inW : Fin k → ℕ) (hinW : ∀ i, inW i < n + E.size) :
    E.Extends (E.addSubCircuit C hC inW hinW).1 :=
  ⟨_, rfl⟩

lemma addSubCircuit_size (E : CEnv n) {k : ℕ} (C : Circuit) (hC : valid k C)
    (inW : Fin k → ℕ) (hinW : ∀ i, inW i < n + E.size) :
    (E.addSubCircuit C hC inW hinW).1.size = E.size + C.1.length := by
  simp [addSubCircuit, size]

lemma addSubCircuit_wire_lt (E : CEnv n) {k : ℕ} (C : Circuit) (hC : valid k C)
    (inW : Fin k → ℕ) (hinW : ∀ i, inW i < n + E.size) :
    (E.addSubCircuit C hC inW hinW).2 < n + (E.addSubCircuit C hC inW hinW).1.size := by
  simp only [addSubCircuit, size, List.length_append, List.length_map]
  split_ifs with h
  · exact lt_of_lt_of_le (hinW ⟨C.2, h⟩) (by simp [size])
  · have := hC.1; omega

lemma addSubCircuit_wireVal (E : CEnv n) {k : ℕ} (C : Circuit) (hC : valid k C)
    (inW : Fin k → ℕ) (hinW : ∀ i, inW i < n + E.size) (x : List Bool) (hx : x.length = n) :
    (E.addSubCircuit C hC inW hinW).1.wireVal x (E.addSubCircuit C hC inW hinW).2 =
      run C (List.ofFn fun i : Fin k => E.wireVal x (inW i)) := by
  let base := n + E.size
  let remap (idx : ℕ) : ℕ :=
    if h : idx < k then inW ⟨idx, h⟩ else base + (idx - k)
  let inp := List.ofFn fun i : Fin k => E.wireVal x (inW i)
  have hinp_len : inp.length = k := List.length_ofFn
  have hprefix : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)),
      (∀ i (hi : i < gs.length), gs[i].2.1 < k + i ∧ gs[i].2.2 < k + i) →
      ∀ j, j < k + gs.length →
        ((evalWires (E.gs ++ gs.map fun g => (g.1, remap g.2.1, remap g.2.2)) x)[remap j]?).getD false =
          ((evalWires gs inp)[j]?).getD false := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil =>
      intro _ j hj
      simp only [List.length_nil, add_zero] at hj
      simp only [List.map_nil, List.append_nil, evalWires_nil, remap, dif_pos hj]
      have hget : inp[j]? = some (E.wireVal x (inW ⟨j, hj⟩)) := by
        simp [inp, List.getElem?_ofFn, hj]
      rw [hget]; rfl
    | append_singleton gs g ih =>
      intro hvg j hj
      have hvg_pre : ∀ i (hi : i < gs.length), gs[i].2.1 < k + i ∧ gs[i].2.2 < k + i := by
        intro i hi
        have := hvg i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      have hvg_last : g.2.1 < k + gs.length ∧ g.2.2 < k + gs.length := by
        have := hvg gs.length (by simp)
        simpa [List.getElem_append_right (le_refl _)] using this
      have hmap : (gs ++ [g]).map (fun g => (g.1, remap g.2.1, remap g.2.2)) =
          gs.map (fun g => (g.1, remap g.2.1, remap g.2.2)) ++ [(g.1, remap g.2.1, remap g.2.2)] := by
        simp
      rw [hmap, ← List.append_assoc, evalWires_snoc, evalWires_snoc]
      have hlen1 : (evalWires (E.gs ++ gs.map fun g => (g.1, remap g.2.1, remap g.2.2)) x).length =
          base + gs.length := by
        rw [evalWires_length, hx, List.length_append, List.length_map]; dsimp only [base, size]; omega
      have hlen2 : (evalWires gs inp).length = k + gs.length := by
        rw [evalWires_length, hinp_len]
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt : j < k + gs.length
      · have hrm_lt : remap j < base + gs.length := by
          dsimp only [remap]
          split_ifs with h1
          · exact lt_of_lt_of_le (hinW ⟨j, h1⟩) (by omega)
          · omega
        rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        exact ih hvg_pre j hlt
      · have heq : j = k + gs.length := by omega
        subst heq
        have hrm_eq : remap (k + gs.length) = base + gs.length := by
          simp [remap]
        rw [hrm_eq, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        simp only [hlen1, hlen2, Nat.sub_self, List.getElem?_singleton, Option.getD_some]
        rw [ih hvg_pre g.2.1 hvg_last.1, ih hvg_pre g.2.2 hvg_last.2]
  exact hprefix C.1 hC.2 C.2 hC.1

/-! Proof-friendly DP for `buildAtLeast`: explicit invariant-carrying recursion. -/

structure AtLeastRes (n : ℕ) (E0 : CEnv n) (r thresh : ℕ) (ws : Fin r → ℕ) where
  E : CEnv n
  out : ℕ
  ext : E0.Extends E
  out_lt : out < n + E.size
  size_le : E.size ≤ E0.size + 3 * r * thresh + 2
  eval_eq : ∀ x : List Bool, x.length = n →
    E.wireVal x out = decide (thresh ≤ ((Finset.univ : Finset (Fin r)).filter fun i => E0.wireVal x (ws i) = true).card)

def buildAtLeast (hn : 0 < n) (E0 : CEnv n) (r thresh : ℕ)
    (ws : Fin r → ℕ) (hws : ∀ i, ws i < n + E0.size) :
    AtLeastRes n E0 r thresh ws := by
  let rowInv (k : ℕ) (hk : k ≤ r) (E : CEnv n) (row : Fin (thresh + 1) → ℕ) : Prop :=
    E0.Extends E ∧
    E.size ≤ E0.size + 3 * k * thresh + 2 ∧
    (∀ j : Fin (thresh + 1), row j < n + E.size) ∧
    (∀ (x : List Bool), x.length = n → ∀ j : Fin (thresh + 1),
      E.wireVal x (row j) =
        decide (j.val ≤ ((Finset.univ : Finset (Fin k)).filter fun i =>
          E0.wireVal x (ws ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = true).card))
  have hbuild : ∀ (k : ℕ) (hk : k ≤ r),
      { p : CEnv n × (Fin (thresh + 1) → ℕ) // rowInv k hk p.1 p.2 } := by
    intro k
    induction k with
    | zero =>
      intro hk
      let p1 := E0.addConst hn true
      let p2 := p1.1.addConst hn false
      have he1 : E0.Extends p1.1 := E0.addConst_extends hn true
      have he2 : p1.1.Extends p2.1 := p1.1.addConst_extends hn false
      have he02 : E0.Extends p2.1 := he1.trans he2
      let row : Fin (thresh + 1) → ℕ := fun j => if j.val = 0 then p1.2 else p2.2
      refine ⟨(p2.1, row), he02, ?_, ?_, ?_⟩
      · simp [p2, p1, addConst_size]
      · intro j; dsimp only [row]; split_ifs
        · exact lt_of_lt_of_le (E0.addConst_wire_lt hn true) (by have := he2.size_le; dsimp only [p1] at this ⊢; omega)
        · exact p1.1.addConst_wire_lt hn false
      · intro x hx j; dsimp only [row]; split_ifs with hj
        · rw [he2.wireVal_eq x hx _ (E0.addConst_wire_lt hn true), E0.addConst_wireVal hn true x hx]
          simp [hj]
        · rw [p1.1.addConst_wireVal hn false x hx]
          have : 0 < j.val := Nat.pos_of_ne_zero hj
          simp [Nat.not_le.mpr this]
    | succ k ih =>
      intro hk
      obtain ⟨⟨E, row⟩, hEext, hEsize, hrow_lt, hrow_eval⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at hEext hEsize hrow_lt hrow_eval
      have hinner : ∀ (m : ℕ) (hm : m ≤ thresh),
          { p : CEnv n × (Fin (thresh + 1) → ℕ) //
            E.Extends p.1 ∧
            p.1.size ≤ E.size + 3 * m ∧
            (∀ j : Fin (thresh + 1), j.val ≤ m → p.2 j < n + p.1.size) ∧
            (∀ (x : List Bool), x.length = n → ∀ j : Fin (thresh + 1), j.val ≤ m →
              p.1.wireVal x (p.2 j) =
                decide (j.val ≤ ((Finset.univ : Finset (Fin (k + 1))).filter fun i =>
                  E0.wireVal x (ws ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = true).card)) } := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨(E, fun _ => row ⟨0, Nat.zero_lt_succ _⟩), Extends.refl E, by dsimp only; omega, ?_, ?_⟩
          · intro j _; exact hrow_lt ⟨0, Nat.zero_lt_succ _⟩
          · intro x hx j hj
            have hj0 : j.val = 0 := by omega
            rw [hrow_eval x hx ⟨0, Nat.zero_lt_succ _⟩]
            simp [hj0]
        | succ m ihm =>
          intro hm
          obtain ⟨⟨E1, nxt⟩, h1ext, h1size, h1lt, h1eval⟩ := ihm (Nat.le_of_succ_le hm)
          dsimp only at h1ext h1size h1lt h1eval
          have h01 : E0.Extends E1 := hEext.trans h1ext
          have hs_lt : ws ⟨k, hk⟩ < n + E1.size :=
            lt_of_lt_of_le (hws ⟨k, hk⟩) (by have := h01.size_le; omega)
          have ha_lt : row ⟨m, by omega⟩ < n + E1.size :=
            lt_of_lt_of_le (hrow_lt ⟨m, by omega⟩) (by have := h1ext.size_le; omega)
          have hb_lt : row ⟨m + 1, by omega⟩ < n + E1.size :=
            lt_of_lt_of_le (hrow_lt ⟨m + 1, by omega⟩) (by have := h1ext.size_le; omega)
          let pmux := E1.addMux (ws ⟨k, hk⟩) (row ⟨m, by omega⟩) (row ⟨m + 1, by omega⟩) hs_lt ha_lt hb_lt
          have hmux_ext : E1.Extends pmux.1 := E1.addMux_extends _ _ _ _ _ _
          let nxt' : Fin (thresh + 1) → ℕ :=
            fun j => if j.val = m + 1 then pmux.2 else nxt j
          refine ⟨(pmux.1, nxt'), h1ext.trans hmux_ext, ?_, ?_, ?_⟩
          · have := E1.addMux_size (ws ⟨k, hk⟩) (row ⟨m, by omega⟩) (row ⟨m + 1, by omega⟩) hs_lt ha_lt hb_lt
            dsimp only [pmux]; omega
          · intro j hj; dsimp only [nxt']; split_ifs with hjm
            · exact E1.addMux_wire_lt _ _ _ _ _ _
            · exact lt_of_lt_of_le (h1lt j (by omega)) (by have := hmux_ext.size_le; omega)
          · intro x hx j hj; dsimp only [nxt']; split_ifs with hjm
            · dsimp only [pmux]
              rw [E1.addMux_wireVal _ _ _ _ _ _ x hx]
              rw [h01.wireVal_eq x hx _ (hws ⟨k, hk⟩)]
              rw [h1ext.wireVal_eq x hx _ (hrow_lt ⟨m, by omega⟩)]
              rw [h1ext.wireVal_eq x hx _ (hrow_lt ⟨m + 1, by omega⟩)]
              rw [hrow_eval x hx ⟨m, by omega⟩, hrow_eval x hx ⟨m + 1, by omega⟩]
              have hcard :
                  ((Finset.univ : Finset (Fin (k + 1))).filter fun i =>
                    E0.wireVal x (ws ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) = true).card =
                  ((Finset.univ : Finset (Fin k)).filter fun i =>
                    E0.wireVal x (ws ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) = true).card +
                    if E0.wireVal x (ws ⟨k, hk⟩) = true then 1 else 0 := by
                simp only [Finset.card_filter]
                rw [Fin.sum_univ_castSucc]
                rfl
              rw [hcard, hjm]
              cases E0.wireVal x (ws ⟨k, hk⟩) <;> simp
            · rw [hmux_ext.wireVal_eq x hx _ (h1lt j (by omega))]
              exact h1eval x hx j (by omega)
      obtain ⟨⟨E2, row2⟩, h2ext, h2size, h2lt, h2eval⟩ := hinner thresh (le_refl _)
      dsimp only at h2ext h2size h2lt h2eval
      refine ⟨(E2, row2), hEext.trans h2ext, ?_, ?_, ?_⟩
      · calc E2.size ≤ E.size + 3 * thresh := h2size
          _ ≤ E0.size + 3 * k * thresh + 2 + 3 * thresh := by omega
          _ = E0.size + 3 * (k + 1) * thresh + 2 := by ring
      · intro j; exact h2lt j (Nat.le_of_lt_succ j.isLt)
      · intro x hx j; exact h2eval x hx j (Nat.le_of_lt_succ j.isLt)
  obtain ⟨⟨Ef, rowf⟩, hExt, hSize, hLt, hEval⟩ := hbuild r (le_refl r)
  dsimp only at hExt hSize hLt hEval
  exact {
    E := Ef
    out := rowf ⟨thresh, Nat.lt_succ_self _⟩
    ext := hExt
    out_lt := hLt ⟨thresh, Nat.lt_succ_self _⟩
    size_le := hSize
    eval_eq := fun x hx => by
      simpa using hEval x hx ⟨thresh, Nat.lt_succ_self _⟩
  }

/-- `2^k`-to-1 multiplexer tree selecting `ws[bitsToNat sel]` in `≤ 3 * (2^k - 1)` gates. -/
structure MuxTreeRes (n : ℕ) (E0 : CEnv n) (k : ℕ) (ws : Fin (2 ^ k) → ℕ) (sel : Fin k → ℕ) where
  E : CEnv n
  out : ℕ
  ext : E0.Extends E
  out_lt : out < n + E.size
  size_le : E.size ≤ E0.size + 3 * (2 ^ k - 1)
  eval_eq : ∀ x : List Bool, x.length = n →
    let idx := bitsToNat (List.ofFn fun i : Fin k => E0.wireVal x (sel i))
    E.wireVal x out = E0.wireVal x (ws ⟨idx, by
      have hlt := bitsToNat_lt (List.ofFn fun i : Fin k => E0.wireVal x (sel i))
      simpa [List.length_ofFn] using hlt⟩)

def buildMuxTree (E0 : CEnv n) (k : ℕ) (ws : Fin (2 ^ k) → ℕ) (sel : Fin k → ℕ)
    (hws : ∀ i, ws i < n + E0.size) (hsel : ∀ i, sel i < n + E0.size) :
    MuxTreeRes n E0 k ws sel := by
  induction k generalizing E0 with
  | zero =>
    exact {
      E := E0
      out := ws ⟨0, by simp⟩
      ext := Extends.refl E0
      out_lt := hws ⟨0, by simp⟩
      size_le := by simp only [Nat.pow_zero, Nat.sub_self, mul_zero, add_zero]; exact le_rfl
      eval_eq := fun x _ => by simp [bitsToNat]
    }
  | succ k ih =>
    let ws0 : Fin (2 ^ k) → ℕ := fun i => ws ⟨i.val, by have := i.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (by ring); omega⟩
    let ws1 : Fin (2 ^ k) → ℕ := fun i => ws ⟨2 ^ k + i.val, by have := i.isLt; have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := (by ring); omega⟩
    let selTail : Fin k → ℕ := fun i => sel i.succ
    let r0 := ih E0 ws0 selTail (fun i => hws _) (fun i => hsel _)
    let r1 := ih r0.E ws1 selTail
      (fun i => lt_of_lt_of_le (hws _) (by have := r0.ext.size_le; omega))
      (fun i => lt_of_lt_of_le (hsel _) (by have := r0.ext.size_le; omega))
    have h01 : E0.Extends r1.E := r0.ext.trans r1.ext
    have hs_lt : sel 0 < n + r1.E.size := lt_of_lt_of_le (hsel 0) (by have := h01.size_le; omega)
    have ha_lt : r1.out < n + r1.E.size := r1.out_lt
    have hb_lt : r0.out < n + r1.E.size := lt_of_lt_of_le r0.out_lt (by have := r1.ext.size_le; omega)
    let pm := r1.E.addMux (sel 0) r1.out r0.out hs_lt ha_lt hb_lt
    have hpm_ext : r1.E.Extends pm.1 := r1.E.addMux_extends _ _ _ _ _ _
    exact {
      E := pm.1
      out := pm.2
      ext := h01.trans hpm_ext
      out_lt := r1.E.addMux_wire_lt _ _ _ _ _ _
      size_le := by
        have hm := r1.E.addMux_size (sel 0) r1.out r0.out hs_lt ha_lt hb_lt
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have h0s := r0.size_le
        have h1s := r1.size_le
        dsimp only [pm]
        omega
      eval_eq := fun x hx => by
        dsimp only [pm]
        rw [r1.E.addMux_wireVal _ _ _ _ _ _ x hx]
        rw [h01.wireVal_eq x hx _ (hsel 0)]
        rw [r1.ext.wireVal_eq x hx _ r0.out_lt]
        rw [r0.eval_eq x hx, r1.eval_eq x hx]
        have hsel_eq : (List.ofFn fun i : Fin k => r0.E.wireVal x (selTail i)) =
            (List.ofFn fun i : Fin k => E0.wireVal x (selTail i)) := by
          congr 1; funext i; exact r0.ext.wireVal_eq x hx _ (hsel i.succ)
        have hsplit : bitsToNat (List.ofFn fun i : Fin (k + 1) => E0.wireVal x (sel i)) =
            (cond (E0.wireVal x (sel 0)) 1 0) * 2 ^ k +
              bitsToNat (List.ofFn fun i : Fin k => E0.wireVal x (selTail i)) := by
          rw [List.ofFn_succ, bitsToNat_cons, List.length_ofFn]
        have hws1_eq : ∀ j : Fin (2 ^ k), r0.E.wireVal x (ws1 j) = E0.wireVal x (ws1 j) :=
          fun j => r0.ext.wireVal_eq x hx _ (hws _)
        rw [hws1_eq]
        cases h0 : E0.wireVal x (sel 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, ws0]
          congr 2; apply Fin.ext; simp [bitsToNat_cons, h0, selTail]
        · simp only [↓reduceIte, ws1]
          congr 2; apply Fin.ext; simp [bitsToNat_cons, h0, hsel_eq, selTail]
    }

/-- Check equality of a `b`-bit wire vector with a constant `j : ℕ` (`natToBits b j`). -/
structure EqConstRes (n : ℕ) (E0 : CEnv n) (b : ℕ) (bits : Fin b → ℕ) (target : List Bool) where
  E : CEnv n
  out : ℕ
  ext : E0.Extends E
  out_lt : out < n + E.size
  size_le : E.size ≤ E0.size + 2 * b + 1
  eval_eq : ∀ x : List Bool, x.length = n →
    E.wireVal x out = decide ((List.ofFn fun i : Fin b => E0.wireVal x (bits i)) = target.take b)

def buildEqConst (hn : 0 < n) (E0 : CEnv n) (b : ℕ) (bits : Fin b → ℕ)
    (hbits : ∀ i, bits i < n + E0.size) (target : List Bool) :
    EqConstRes n E0 b bits target := by
  induction b generalizing E0 target with
  | zero =>
    let p := E0.addConst hn true
    exact {
      E := p.1
      out := p.2
      ext := E0.addConst_extends hn true
      out_lt := E0.addConst_wire_lt hn true
      size_le := by simp [p, addConst_size]
      eval_eq := fun x hx => by simp [p, E0.addConst_wireVal hn true x hx]
    }
  | succ b ih =>
    let rTail := ih E0 (fun i => bits i.succ) (fun i => hbits i.succ) target.tail
    let tb := target.headD false
    cases target with
    | nil =>
      let p := E0.addConst hn false
      exact {
        E := p.1
        out := p.2
        ext := E0.addConst_extends hn false
        out_lt := E0.addConst_wire_lt hn false
        size_le := by simp [p, addConst_size]
        eval_eq := fun x hx => by
          rw [E0.addConst_wireVal hn false x hx]
          simp [List.ofFn_succ]
      }
    | cons a tl =>
      have h0_lt : bits 0 < n + rTail.E.size :=
        lt_of_lt_of_le (hbits 0) (by have := rTail.ext.size_le; omega)
      let p := rTail.E.addGate (fun u v => (u == a) && v) (bits 0) rTail.out h0_lt rTail.out_lt
      have hp_ext : rTail.E.Extends p.1 := rTail.E.addGate_extends _ _ _ _ _
      exact {
        E := p.1
        out := p.2
        ext := rTail.ext.trans hp_ext
        out_lt := rTail.E.addGate_wire_lt _ _ _ _ _
        size_le := by
          have := rTail.E.addGate_size (fun u v => (u == a) && v) (bits 0) rTail.out h0_lt rTail.out_lt
          have := rTail.size_le
          dsimp only [p]; omega
        eval_eq := fun x hx => by
          dsimp only [p]
          rw [rTail.E.addGate_wireVal _ _ _ _ _ x hx]
          rw [rTail.ext.wireVal_eq x hx _ (hbits 0)]
          rw [rTail.eval_eq x hx]
          simp only [List.tail_cons, List.ofFn_succ, List.take_succ_cons, List.cons.injEq]
          cases E0.wireVal x (bits 0) <;> cases a <;> simp <;> rfl
      }

/-- Select wire `ws[bitsToNat sel]` from a list `ws` of wires (default `false` if out-of-range). -/
structure SelectByBinRes (n : ℕ) (E0 : CEnv n) (b : ℕ) (ws : List ℕ) (sel : Fin b → ℕ) where
  E : CEnv n
  out : ℕ
  ext : E0.Extends E
  out_lt : out < n + E.size
  size_le : E.size ≤ E0.size + ws.length * (2 * b + 4) + 1
  eval_eq : ∀ x : List Bool, x.length = n →
    let idx := bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i))
    E.wireVal x out = match ws[idx]? with
      | some w => E0.wireVal x w
      | none => false

def buildSelectByBin (hn : 0 < n) (E0 : CEnv n) (b : ℕ) (ws : List ℕ)
    (hb : ∀ j < ws.length, j < 2 ^ b)
    (hws : ∀ w ∈ ws, w < n + E0.size)
    (sel : Fin b → ℕ) (hsel : ∀ i, sel i < n + E0.size) :
    SelectByBinRes n E0 b ws sel := by
  let stepInv (k : ℕ) (hk : k ≤ ws.length) (E : CEnv n) (acc : ℕ) : Prop :=
    E0.Extends E ∧
    E.size ≤ E0.size + k * (2 * b + 4) + 1 ∧
    acc < n + E.size ∧
    (∀ x : List Bool, x.length = n →
      let idx := bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i))
      E.wireVal x acc = if h : idx < k then E0.wireVal x (ws[idx]'(lt_of_lt_of_le h hk)) else false)
  have hbuild : ∀ (k : ℕ) (hk : k ≤ ws.length), { p : CEnv n × ℕ // stepInv k hk p.1 p.2 } := by
    intro k
    induction k with
    | zero =>
      intro hk
      let p := E0.addConst hn false
      refine ⟨p, E0.addConst_extends hn false, ?_, E0.addConst_wire_lt hn false, ?_⟩
      · simp [p, addConst_size]
      · intro x hx; simp [p, E0.addConst_wireVal hn false x hx]
    | succ k ih =>
      intro hk
      obtain ⟨⟨E1, acc1⟩, h1ext, h1size, h1lt, h1eval⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at h1ext h1size h1lt h1eval
      let req := buildEqConst hn E1 b sel
        (fun i => lt_of_lt_of_le (hsel i) (by have := h1ext.size_le; omega))
        (natToBits b k)
      have h02 : E0.Extends req.E := h1ext.trans req.ext
      have hwk_mem : ws[k] ∈ ws := List.getElem_mem hk
      have hwk_lt : ws[k] < n + req.E.size :=
        lt_of_lt_of_le (hws _ hwk_mem) (by have := h02.size_le; omega)
      have hacc1_lt : acc1 < n + req.E.size :=
        lt_of_lt_of_le h1lt (by have := req.ext.size_le; omega)
      let pm := req.E.addMux req.out (ws[k]) acc1 req.out_lt hwk_lt hacc1_lt
      have hpm_ext : req.E.Extends pm.1 := req.E.addMux_extends _ _ _ _ _ _
      refine ⟨pm, h02.trans hpm_ext, ?_, req.E.addMux_wire_lt _ _ _ _ _ _, ?_⟩
      · have hms := req.E.addMux_size req.out (ws[k]) acc1 req.out_lt hwk_lt hacc1_lt
        have hrs := req.size_le
        calc pm.1.size = req.E.size + 3 := hms
          _ ≤ E1.size + (2 * b + 1) + 3 := by omega
          _ ≤ E0.size + k * (2 * b + 4) + 1 + (2 * b + 4) := by omega
          _ = E0.size + (k + 1) * (2 * b + 4) + 1 := by ring
      · intro x hx
        dsimp only [pm]
        rw [req.E.addMux_wireVal _ _ _ _ _ _ x hx]
        rw [req.eval_eq x hx]
        rw [h02.wireVal_eq x hx _ (hws _ hwk_mem)]
        rw [req.ext.wireVal_eq x hx _ h1lt, h1eval x hx]
        have hsel_eq : (List.ofFn fun i : Fin b => E1.wireVal x (sel i)) =
            (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) := by
          congr 1; funext i; exact h1ext.wireVal_eq x hx _ (hsel i)
        rw [hsel_eq]
        have htake : (natToBits b k).take b = natToBits b k := by
          rw [List.take_of_length_le (by rw [natToBits_length])]
        rw [htake]
        have hiff : ((List.ofFn fun i : Fin b => E0.wireVal x (sel i)) = natToBits b k) ↔
            bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) = k := by
          constructor
          · intro h; rw [h, bitsToNat_natToBits b k (hb k hk)]
          · intro h
            have hlen : (List.ofFn fun i : Fin b => E0.wireVal x (sel i)).length = b := List.length_ofFn
            have huniq : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length → bitsToNat l₁ = bitsToNat l₂ → l₁ = l₂ := by
              intro l₁; induction l₁ with
              | nil => intro l₂ hlen' _; cases l₂ with | nil => rfl | cons _ _ => simp at hlen'
              | cons c₁ t₁ iht =>
                intro l₂ hlen' hval
                cases l₂ with
                | nil => simp at hlen'
                | cons c₂ t₂ =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen'
                  rw [bitsToNat_cons, bitsToNat_cons, hlen'] at hval
                  have ht1 := bitsToNat_lt t₁
                  have ht2 := bitsToNat_lt t₂
                  rw [hlen'] at ht1
                  have hc : c₁ = c₂ := by
                    cases c₁ <;> cases c₂ <;> simp at hval ⊢ <;> omega
                  subst hc
                  congr 1
                  exact iht t₂ hlen' (by omega)
            exact huniq _ _ (by rw [hlen, natToBits_length]) (by rw [h, bitsToNat_natToBits b k (hb k hk)])
        by_cases hkeq : bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) = k
        · have hdec : decide ((List.ofFn fun i : Fin b => E0.wireVal x (sel i)) = natToBits b k) = true :=
            decide_eq_true (hiff.mpr hkeq)
          simp [hdec, hkeq]
        · have hdec : decide ((List.ofFn fun i : Fin b => E0.wireVal x (sel i)) = natToBits b k) = false :=
            decide_eq_false (fun h => hkeq (hiff.mp h))
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          by_cases hlt : bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) < k
          · have hlt' : bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) < k + 1 := by omega
            simp [hlt, hlt']
          · have hlt' : ¬ bitsToNat (List.ofFn fun i : Fin b => E0.wireVal x (sel i)) < k + 1 := by omega
            simp [hlt, hlt']
  obtain ⟨⟨Ef, accf⟩, hExt, hSize, hLt, hEval⟩ := hbuild ws.length (le_refl _)
  dsimp only at hExt hSize hLt hEval
  exact {
    E := Ef
    out := accf
    ext := hExt
    out_lt := hLt
    size_le := hSize
    eval_eq := fun x hx => by
      rw [hEval x hx]
      split_ifs with hlt
      · simp [List.getElem?_eq_getElem hlt]
      · simp [List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
  }

end CEnv

/- ## Fixed-Length Circuit Encoding (`L = s * (4 + 2 * b) + b`) -/

def encLen (s b : ℕ) : ℕ := s * (4 + 2 * b) + b

def decodeOp (b00 b01 b10 b11 : Bool) : Bool → Bool → Bool :=
  fun x y => if x then (if y then b11 else b10) else (if y then b01 else b00)

def encodeOp (op : Bool → Bool → Bool) : List Bool :=
  [op false false, op false true, op true false, op true true]

lemma decodeOp_encodeOp (op : Bool → Bool → Bool) (x y : Bool) :
    decodeOp (op false false) (op false true) (op true false) (op true true) x y = op x y := by
  cases x <;> cases y <;> rfl

def decodeGate (b : ℕ) (chunk : List Bool) : (Bool → Bool → Bool) × ℕ × ℕ :=
  let b00 := chunk[0]?.getD false
  let b01 := chunk[1]?.getD false
  let b10 := chunk[2]?.getD false
  let b11 := chunk[3]?.getD false
  let w1 := bitsToNat ((chunk.drop 4).take b)
  let w2 := bitsToNat ((chunk.drop (4 + b)).take b)
  (decodeOp b00 b01 b10 b11, w1, w2)

def decodeCircuit (s b : ℕ) (D : List Bool) : Circuit :=
  let gs := (List.range s).map fun i => decodeGate b ((D.drop (i * (4 + 2 * b))).take (4 + 2 * b))
  let out := bitsToNat ((D.drop (s * (4 + 2 * b))).take b)
  (gs, out)

def validEnc (n s b : ℕ) (D : List Bool) : Bool :=
  decide (D.length = encLen s b) &&
  decide ((decodeCircuit s b D).2 < n + s) &&
  (List.range s).all fun i =>
    let g := decodeGate b ((D.drop (i * (4 + 2 * b))).take (4 + 2 * b))
    decide (g.2.1 < n + i ∧ g.2.2 < n + i)

lemma validEnc_implies_valid {n s b : ℕ} {D : List Bool} (h : validEnc n s b D = true) :
    valid n (decodeCircuit s b D) ∧ (decodeCircuit s b D).1.length = s ∧ D.length = encLen s b := by
  simp only [validEnc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨⟨hLen, hOut⟩, hGates⟩
  refine ⟨⟨?_, ?_⟩, ?_, hLen⟩
  · simpa [decodeCircuit] using hOut
  · intro i hi
    simp only [decodeCircuit, List.length_map, List.length_range] at hi
    have hgi := hGates i hi
    simpa [decodeCircuit, List.getElem_map, List.getElem_range] using hgi
  · simp [decodeCircuit]

def encodeGate (b : ℕ) (g : (Bool → Bool → Bool) × ℕ × ℕ) : List Bool :=
  encodeOp g.1 ++ natToBits b g.2.1 ++ natToBits b g.2.2

lemma encodeGate_length (b : ℕ) (g : (Bool → Bool → Bool) × ℕ × ℕ) :
    (encodeGate b g).length = 4 + 2 * b := by
  simp [encodeGate, encodeOp, natToBits_length]; omega

def padCircuit (s : ℕ) (c : Circuit) : Circuit :=
  (c.1 ++ List.replicate (s - c.1.length) (fun _ _ => false, 0, 0), c.2)

def encodeCircuit (s b : ℕ) (c : Circuit) : List Bool :=
  let c' := padCircuit s c
  (c'.1.map (encodeGate b)).flatten ++ natToBits b c'.2

lemma encodeCircuit_length {s b : ℕ} {c : Circuit} (hc : c.1.length ≤ s) :
    (encodeCircuit s b c).length = encLen s b := by
  unfold encodeCircuit padCircuit encLen
  rw [List.length_append, natToBits_length]
  have hflat : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)),
      ((gs.map (encodeGate b)).flatten).length = gs.length * (4 + 2 * b) := by
    intro gs; induction gs with
    | nil => simp
    | cons g tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, encodeGate_length, ih,
        List.length_cons]
      ring
  rw [hflat]
  simp only [List.length_append, List.length_replicate]
  have : c.1.length + (s - c.1.length) = s := by omega
  rw [this]

lemma encodeCircuit_valid_and_run {n s b : ℕ} {c : Circuit}
    (hn : 0 < n) (hv : valid n c) (hlen : c.1.length ≤ s) (hb : n + s ≤ 2 ^ b) :
    validEnc n s b (encodeCircuit s b c) = true ∧
    ∀ x : List Bool, x.length = n → run (decodeCircuit s b (encodeCircuit s b c)) x = run c x := by
  let c' := padCircuit s c
  have hc'_len : c'.1.length = s := by simp [c', padCircuit]; omega
  have hc'_valid : valid n c' := by
    refine ⟨by rw [hc'_len]; dsimp only [c', padCircuit]; have := hv.1; omega, ?_⟩
    intro i hi
    rw [hc'_len] at hi
    by_cases hlt : i < c.1.length
    · have hget : c'.1[i] = c.1[i] := List.getElem_append_left hlt
      simpa [hget] using hv.2 i hlt
    · have hget : c'.1[i] = (fun _ _ => false, 0, 0) := by
        simp [c', padCircuit, List.getElem_append_right (Nat.le_of_not_lt hlt)]
      simp [hget]; omega
  have hchunks : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)) (suf : List Bool) (i : ℕ) (hi : i < gs.length),
      (((gs.map (encodeGate b)).flatten ++ suf).drop (i * (4 + 2 * b))).take (4 + 2 * b) =
        encodeGate b gs[i] := by
    intro gs; induction gs with
    | nil => intro _ _ hi; simp at hi
    | cons g tl ih =>
      intro suf i hi
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      cases i with
      | zero =>
        simp only [zero_mul, List.drop_zero, List.getElem_cons_zero]
        rw [List.take_left' (encodeGate_length b g)]
      | succ i' =>
        have hmul : (i' + 1) * (4 + 2 * b) = (4 + 2 * b) + i' * (4 + 2 * b) := by ring
        rw [hmul, ← List.drop_drop, List.drop_left' (encodeGate_length b g)]
        exact ih suf i' (by simpa using hi)
  have hdec_gate : ∀ (i : ℕ) (hi : i < s),
      let g := c'.1[i]'(by omega)
      let g' := decodeGate b (((encodeCircuit s b c).drop (i * (4 + 2 * b))).take (4 + 2 * b))
      (∀ u v, g'.1 u v = g.1 u v) ∧ g'.2.1 = g.2.1 ∧ g'.2.2 = g.2.2 := by
    intro i hi
    have hch := hchunks c'.1 (natToBits b c'.2) i (by omega)
    dsimp only [encodeCircuit]
    rw [hch]
    have hgi := hc'_valid.2 i (by omega)
    have hw1 : c'.1[i].2.1 < 2 ^ b := lt_of_lt_of_le hgi.1 (by omega)
    have hw2 : c'.1[i].2.2 < 2 ^ b := lt_of_lt_of_le hgi.2 (by omega)
    dsimp only [decodeGate, encodeGate, encodeOp]
    have hd1 : (([c'.1[i].1 false false, c'.1[i].1 false true, c'.1[i].1 true false, c'.1[i].1 true true] ++
        natToBits b c'.1[i].2.1 ++ natToBits b c'.1[i].2.2).drop 4).take b = natToBits b c'.1[i].2.1 := by
      simp [List.append_assoc, List.take_left' (natToBits_length b _)]
    have hd2 : (([c'.1[i].1 false false, c'.1[i].1 false true, c'.1[i].1 true false, c'.1[i].1 true true] ++
        natToBits b c'.1[i].2.1 ++ natToBits b c'.1[i].2.2).drop (4 + b)).take b = natToBits b c'.1[i].2.2 := by
      rw [← List.drop_drop]
      simp [List.drop_left' (natToBits_length b _), List.take_of_length_le (le_of_eq (natToBits_length b _))]
    rw [hd1, hd2, bitsToNat_natToBits b _ hw1, bitsToNat_natToBits b _ hw2]
    refine ⟨fun u v => ?_, rfl, rfl⟩
    cases u <;> cases v <;> simp [decodeOp]
  have hdec_out : (decodeCircuit s b (encodeCircuit s b c)).2 = c'.2 := by
    dsimp only [decodeCircuit, encodeCircuit]
    have hflat_len : ((c'.1.map (encodeGate b)).flatten).length = s * (4 + 2 * b) := by
      have hflat : ∀ (gs : List ((Bool → Bool → Bool) × ℕ × ℕ)),
          ((gs.map (encodeGate b)).flatten).length = gs.length * (4 + 2 * b) := by
        intro gs; induction gs with
        | nil => simp
        | cons g tl ih => simp [encodeGate_length, ih]; ring
      rw [hflat, hc'_len]
    rw [List.drop_left' hflat_len, List.take_of_length_le (by rw [natToBits_length])]
    exact bitsToNat_natToBits b c'.2 (lt_of_lt_of_le hc'_valid.1 (by rw [hc'_len]; exact hb))
  constructor
  · simp only [validEnc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨encodeCircuit_length hlen, ?_⟩, ?_⟩
    · rw [hdec_out]; have := hc'_valid.1; rw [hc'_len] at this; exact this
    · intro i hi
      obtain ⟨_, hw1, hw2⟩ := hdec_gate i hi
      rw [hw1, hw2]; exact hc'_valid.2 i (by omega)
  · intro x hx
    have heval_eq : ∀ (k : ℕ) (hk : k ≤ s),
        evalWires ((decodeCircuit s b (encodeCircuit s b c)).1.take k) x =
          evalWires (c'.1.take k) x := by
      intro k; induction k with
      | zero => intro _; simp [evalWires]
      | succ k ih =>
        intro hk
        have hlen1 : (decodeCircuit s b (encodeCircuit s b c)).1.length = s := by simp [decodeCircuit]
        rw [List.take_succ_eq_append_getElem (by omega), List.take_succ_eq_append_getElem (by omega)]
        rw [evalWires_snoc, evalWires_snoc, ih (Nat.le_of_succ_le hk)]
        obtain ⟨hop, hw1, hw2⟩ := hdec_gate k hk
        have hget1 : (decodeCircuit s b (encodeCircuit s b c)).1[k]'(by omega) =
            decodeGate b (((encodeCircuit s b c).drop (k * (4 + 2 * b))).take (4 + 2 * b)) := by
          simp [decodeCircuit]
        rw [hget1]
        congr 1; congr 1
        rw [hw1, hw2, hop]
    have hfull := heval_eq s (le_refl s)
    rw [List.take_of_length_le (by simp [decodeCircuit]), List.take_of_length_le (by omega)] at hfull
    unfold run
    rw [hfull, hdec_out]
    dsimp only [c', padCircuit]
    rw [evalWires_getElem?_append_left c.1 _ x c.2 (by rw [hx]; exact hv.1)]

/- ## Deterministic Soundness: Majority of `r` valid `s`-gate encodings gives a small circuit -/

def majBool (r : ℕ) (bs : Fin r → Bool) : Bool :=
  decide ((r + 1) / 2 ≤ ((Finset.univ : Finset (Fin r)).filter fun i => bs i = true).card)

theorem maj_soundness {n s b r : ℕ} (hn : 0 < n) (table : List Bool)
    (Ds : Fin r → List Bool)
    (hvalid : ∀ i : Fin r, validEnc n s b (Ds i) = true)
    (hagree : ∀ x : List Bool, x.length = n →
      majBool r (fun i => run (decodeCircuit s b (Ds i)) x) = (table[bitsToNat x]?).getD false) :
    small n (r * s + 3 * r * ((r + 1) / 2) + 2) table := by
  let subInv (k : ℕ) (hk : k ≤ r) (E : CEnv n) (outs : Fin r → ℕ) : Prop :=
    E.size = k * s ∧
    (∀ i : Fin r, i.val < k → outs i < n + E.size) ∧
    (∀ (x : List Bool), x.length = n → ∀ i : Fin r, i.val < k →
      E.wireVal x (outs i) = run (decodeCircuit s b (Ds i)) x)
  have hbuild : ∀ (k : ℕ) (hk : k ≤ r), { p : CEnv n × (Fin r → ℕ) // subInv k hk p.1 p.2 } := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨(CEnv.empty n, fun _ => 0), by simp [CEnv.empty, CEnv.size], fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega)⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨E, outs⟩, hsz, hlt, hev⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at hsz hlt hev
      have hvk := validEnc_implies_valid (hvalid ⟨k, hk⟩)
      let p := E.addSubCircuit (decodeCircuit s b (Ds ⟨k, hk⟩)) hvk.1
        (fun i : Fin n => i.val) (fun i => by omega)
      have hp_ext : E.Extends p.1 := E.addSubCircuit_extends _ _ _ _
      let outs' : Fin r → ℕ := fun i => if i.val = k then p.2 else outs i
      refine ⟨(p.1, outs'), ?_, ?_, ?_⟩
      · dsimp only [p]; rw [E.addSubCircuit_size, hsz, hvk.2.1]; ring
      · intro i hi; dsimp only [outs']; split_ifs with hik
        · exact E.addSubCircuit_wire_lt _ _ _ _
        · exact lt_of_lt_of_le (hlt i (by omega)) (by have := hp_ext.size_le; omega)
      · intro x hx i hi; dsimp only [outs']; split_ifs with hik
        · dsimp only [p]
          rw [E.addSubCircuit_wireVal _ _ _ _ x hx]
          have hinp : (List.ofFn fun j : Fin n => E.wireVal x j.val) = x := by
            apply List.ext_getElem (by simp [hx])
            intro j hj _
            simp only [List.getElem_ofFn, E.wireVal_input x j (by omega)]
            simp [List.getElem?_eq_getElem (by omega : j < x.length)]
          rw [hinp]
          have : i = ⟨k, hk⟩ := Fin.ext hik
          rw [this]
        · rw [hp_ext.wireVal_eq x hx _ (hlt i (by omega))]
          exact hev x hx i (by omega)
  obtain ⟨⟨Er, outs⟩, hsz, hlt, hev⟩ := hbuild r (le_refl r)
  dsimp only at hsz hlt hev
  let maj := CEnv.buildAtLeast hn Er r ((r + 1) / 2) outs (fun i => hlt i i.isLt)
  refine ⟨maj.E.toCircuit maj.out, maj.E.toCircuit_valid maj.out maj.out_lt, ?_, ?_⟩
  · have := maj.size_le
    dsimp only [CEnv.toCircuit, CEnv.size] at this hsz ⊢
    omega
  · intro x hx
    rw [maj.E.run_toCircuit, maj.eval_eq x hx, ← hagree x hx]
    unfold majBool
    congr 3
    ext i
    simp [hev x hx i i.isLt]

/- ## Universal Circuit Evaluator inside `CEnv N` -/

namespace CEnv

/-- 4-to-1 MUX computing `decodeOp b00 b01 b10 b11 v1 v2` in 9 gates. -/
structure Mux4Res (N : ℕ) (E0 : CEnv N) (v1 v2 w00 w01 w10 w11 : ℕ) where
  E : CEnv N
  out : ℕ
  ext : E0.Extends E
  out_lt : out < N + E.size
  size_le : E.size = E0.size + 9
  eval_eq : ∀ inp : List Bool, inp.length = N →
    E.wireVal inp out = decodeOp (E0.wireVal inp w00) (E0.wireVal inp w01)
      (E0.wireVal inp w10) (E0.wireVal inp w11) (E0.wireVal inp v1) (E0.wireVal inp v2)

def buildMux4 {N : ℕ} (E0 : CEnv N) (v1 v2 w00 w01 w10 w11 : ℕ)
    (hv1 : v1 < N + E0.size) (hv2 : v2 < N + E0.size)
    (h00 : w00 < N + E0.size) (h01 : w01 < N + E0.size)
    (h10 : w10 < N + E0.size) (h11 : w11 < N + E0.size) :
    Mux4Res N E0 v1 v2 w00 w01 w10 w11 := by
  let p1 := E0.addMux v2 w01 w00 hv2 h01 h00
  have he1 : E0.Extends p1.1 := E0.addMux_extends _ _ _ _ _ _
  have hs1 : p1.1.size = E0.size + 3 := E0.addMux_size _ _ _ _ _ _
  let p2 := p1.1.addMux v2 w11 w10 (by omega) (by omega) (by omega)
  have he2 : p1.1.Extends p2.1 := p1.1.addMux_extends _ _ _ _ _ _
  have hs2 : p2.1.size = p1.1.size + 3 := p1.1.addMux_size _ _ _ _ _ _
  have he02 : E0.Extends p2.1 := he1.trans he2
  let p3 := p2.1.addMux v1 p2.2 p1.2 (by omega) (p1.1.addMux_wire_lt _ _ _ _ _ _)
    (lt_of_lt_of_le (E0.addMux_wire_lt _ _ _ _ _ _) (by dsimp only [p1] at hs2 ⊢; omega))
  have he3 : p2.1.Extends p3.1 := p2.1.addMux_extends _ _ _ _ _ _
  have hs3 : p3.1.size = p2.1.size + 3 := p2.1.addMux_size _ _ _ _ _ _
  exact {
    E := p3.1
    out := p3.2
    ext := he02.trans he3
    out_lt := p2.1.addMux_wire_lt _ _ _ _ _ _
    size_le := by omega
    eval_eq := fun inp hinp => by
      dsimp only [p3]
      rw [p2.1.addMux_wireVal _ _ _ _ _ _ inp hinp]
      rw [he02.wireVal_eq inp hinp _ hv1]
      rw [he2.wireVal_eq inp hinp _ (E0.addMux_wire_lt _ _ _ _ _ _)]
      dsimp only [p2]
      rw [p1.1.addMux_wireVal _ _ _ _ _ _ inp hinp]
      rw [he1.wireVal_eq inp hinp _ hv2, he1.wireVal_eq inp hinp _ h11, he1.wireVal_eq inp hinp _ h10]
      dsimp only [p1]
      rw [E0.addMux_wireVal _ _ _ _ _ _ inp hinp]
      rfl
  }

/-- Evaluate `decodeCircuit s b D` on a CONSTANT input `xConst` (`xConst.length = n`)
    where `D` is given as `L = encLen s b` wires in `E0`. -/
structure EvalEncRes (N : ℕ) (E0 : CEnv N) (n s b : ℕ) (D : Fin (encLen s b) → ℕ) (xConst : List Bool) where
  E : CEnv N
  out : ℕ
  ext : E0.Extends E
  out_lt : out < N + E.size
  size_le : E.size ≤ E0.size + n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2
  eval_eq : ∀ inp : List Bool, inp.length = N →
    E.wireVal inp out = run (decodeCircuit s b (List.ofFn fun i : Fin (encLen s b) => E0.wireVal inp (D i))) xConst

def buildEvalEnc {N : ℕ} (hN : 0 < N) (E0 : CEnv N) (n s b : ℕ) (hb : n + s ≤ 2 ^ b)
    (D : Fin (encLen s b) → ℕ) (hD : ∀ i, D i < N + E0.size)
    (xConst : List Bool) (hxConst : xConst.length = n) :
    EvalEncRes N E0 n s b D xConst := by
  have hinit : ∀ (k : ℕ) (hk : k ≤ n),
      { p : CEnv N × List ℕ //
        E0.Extends p.1 ∧ p.1.size = E0.size + k ∧ p.2.length = k ∧
        (∀ w ∈ p.2, w < N + p.1.size) ∧
        (∀ inp : List Bool, inp.length = N → p.2.map (p.1.wireVal inp) = xConst.take k) } := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨(E0, []), Extends.refl E0, rfl, rfl, fun _ h => absurd h (by simp), fun _ _ => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨E1, ws1⟩, h1ext, h1sz, h1len, h1lt, h1ev⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only at h1ext h1sz h1len h1lt h1ev
      let p := E1.addConst hN (xConst[k]'(by omega))
      have hp_ext : E1.Extends p.1 := E1.addConst_extends hN _
      refine ⟨(p.1, ws1 ++ [p.2]), h1ext.trans hp_ext, by dsimp only [p]; rw [E1.addConst_size, h1sz]; omega,
        by simp [h1len], ?_, ?_⟩
      · intro w hw; dsimp only at hw ⊢; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact lt_of_lt_of_le (h1lt w hw) (by have := hp_ext.size_le; omega)
        · exact E1.addConst_wire_lt hN _
      · intro inp hinp
        dsimp only
        rw [List.map_append, List.map_singleton, List.take_succ_eq_append_getElem (by omega)]
        have hpre : ws1.map (p.1.wireVal inp) = ws1.map (E1.wireVal inp) := by
          apply List.map_congr_left
          intro w hw; exact hp_ext.wireVal_eq inp hinp w (h1lt w hw)
        rw [hpre, h1ev inp hinp, E1.addConst_wireVal hN _ inp hinp]
  obtain ⟨⟨Einit, wInit⟩, hInitExt, hInitSz, hInitLen, hInitLt, hInitEv⟩ := hinit n (le_refl n)
  dsimp only at hInitExt hInitSz hInitLen hInitLt hInitEv
  let Dbits (inp : List Bool) : List Bool := List.ofFn fun i : Fin (encLen s b) => E0.wireVal inp (D i)
  have hgateLoop : ∀ (g : ℕ) (hg : g ≤ s),
      { p : CEnv N × List ℕ //
        E0.Extends p.1 ∧
        p.1.size ≤ E0.size + n + g * (2 * (n + s) * (2 * b + 4) + 12) ∧
        p.2.length = n + g ∧
        (∀ w ∈ p.2, w < N + p.1.size) ∧
        (∀ inp : List Bool, inp.length = N →
          p.2.map (p.1.wireVal inp) = evalWires ((decodeCircuit s b (Dbits inp)).1.take g) xConst) } := by
    intro g; induction g with
    | zero =>
      intro _
      refine ⟨(Einit, wInit), hInitExt, by dsimp only; omega, by dsimp only; omega, hInitLt, ?_⟩
      intro inp hinp
      dsimp only
      simp only [List.take_zero, evalWires_nil, hInitEv inp hinp, List.take_of_length_le (le_of_eq hxConst)]
    | succ g ih =>
      intro hg
      obtain ⟨⟨E1, ws1⟩, h1ext, h1sz, h1len, h1lt, h1ev⟩ := ih (Nat.le_of_succ_le hg)
      dsimp only at h1ext h1sz h1len h1lt h1ev
      let base := g * (4 + 2 * b)
      have hbase_le : base + (4 + 2 * b) ≤ encLen s b := by
        unfold encLen base
        have : (g + 1) * (4 + 2 * b) ≤ s * (4 + 2 * b) := Nat.mul_le_mul_right _ hg
        linarith
      let sel1 : Fin b → ℕ := fun i => D ⟨base + 4 + i.val, by omega⟩
      let sel2 : Fin b → ℕ := fun i => D ⟨base + 4 + b + i.val, by omega⟩
      let r1 := buildSelectByBin hN E1 b ws1 (fun j hj => by omega) h1lt sel1
        (fun i => lt_of_lt_of_le (hD _) (by have := h1ext.size_le; omega))
      have h02 : E0.Extends r1.E := h1ext.trans r1.ext
      let r2 := buildSelectByBin hN r1.E b ws1 (fun j hj => by omega)
        (fun w hw => lt_of_lt_of_le (h1lt w hw) (by have := r1.ext.size_le; omega)) sel2
        (fun i => lt_of_lt_of_le (hD _) (by have := h02.size_le; omega))
      have h03 : E0.Extends r2.E := h02.trans r2.ext
      have h13 : E1.Extends r2.E := r1.ext.trans r2.ext
      let w00 := D ⟨base, by omega⟩
      let w01 := D ⟨base + 1, by omega⟩
      let w10 := D ⟨base + 2, by omega⟩
      let w11 := D ⟨base + 3, by omega⟩
      let rm := buildMux4 r2.E r1.out r2.out w00 w01 w10 w11
        (lt_of_lt_of_le r1.out_lt (by have := r2.ext.size_le; omega)) r2.out_lt
        (lt_of_lt_of_le (hD _) (by have := h03.size_le; omega))
        (lt_of_lt_of_le (hD _) (by have := h03.size_le; omega))
        (lt_of_lt_of_le (hD _) (by have := h03.size_le; omega))
        (lt_of_lt_of_le (hD _) (by have := h03.size_le; omega))
      have h1f : E1.Extends rm.E := h13.trans rm.ext
      have h0f : E0.Extends rm.E := h1ext.trans h1f
      refine ⟨(rm.E, ws1 ++ [rm.out]), h0f, ?_, by dsimp only; simp [h1len]; omega, ?_, ?_⟩
      · dsimp only
        have hs1 := r1.size_le
        have hs2 := r2.size_le
        have hsm := rm.size_le
        have hws_le : ws1.length * (2 * b + 4) ≤ (n + s) * (2 * b + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        have hstep_eq : 2 * (n + s) * (2 * b + 4) = (n + s) * (2 * b + 4) + (n + s) * (2 * b + 4) := by ring
        calc rm.E.size = r2.E.size + 9 := hsm
          _ ≤ E1.size + ws1.length * (2 * b + 4) + 1 + ws1.length * (2 * b + 4) + 1 + 9 := by omega
          _ ≤ E0.size + n + g * (2 * (n + s) * (2 * b + 4) + 12) + (2 * (n + s) * (2 * b + 4) + 12) := by omega
          _ = E0.size + n + (g + 1) * (2 * (n + s) * (2 * b + 4) + 12) := by ring
      · intro w hw; dsimp only at hw ⊢; simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact lt_of_lt_of_le (h1lt w hw) (by have := h1f.size_le; omega)
        · exact rm.out_lt
      · intro inp hinp
        dsimp only
        rw [List.map_append, List.map_singleton]
        have hpre : ws1.map (rm.E.wireVal inp) = ws1.map (E1.wireVal inp) := by
          apply List.map_congr_left
          intro w hw; exact h1f.wireVal_eq inp hinp w (h1lt w hw)
        rw [hpre, h1ev inp hinp]
        have hlenC : (decodeCircuit s b (Dbits inp)).1.length = s := by simp [decodeCircuit]
        rw [List.take_succ_eq_append_getElem (by omega), evalWires_snoc]
        apply congrArg (evalWires ((decodeCircuit s b (Dbits inp)).1.take g) xConst ++ ·)
        apply congrArg (fun v => [v])
        rw [rm.eval_eq inp hinp]
        rw [r2.ext.wireVal_eq inp hinp _ r1.out_lt]
        rw [h03.wireVal_eq inp hinp _ (hD _), h03.wireVal_eq inp hinp _ (hD _)]
        rw [h03.wireVal_eq inp hinp _ (hD _), h03.wireVal_eq inp hinp _ (hD _)]
        rw [r1.eval_eq inp hinp, r2.eval_eq inp hinp]
        have hchunk : ∀ j (hj : j < 4 + 2 * b),
            (((Dbits inp).drop base).take (4 + 2 * b))[j]? = some (E0.wireVal inp (D ⟨base + j, by omega⟩)) := by
          intro j hj
          rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
          simp [Dbits, show base + j < encLen s b by omega]
        have hsel1_eq : (List.ofFn fun i : Fin b => E1.wireVal inp (sel1 i)) =
            ((((Dbits inp).drop base).take (4 + 2 * b)).drop 4).take b := by
          apply List.ext_getElem
          · simp [Dbits]; omega
          · intro j hj _
            simp only [List.length_ofFn] at hj
            simp only [List.getElem_ofFn, sel1, List.getElem_take, List.getElem_drop, Dbits]
            rw [h1ext.wireVal_eq inp hinp _ (hD _)]
            congr 2; apply Fin.ext; dsimp only; omega
        have hsel2_eq : (List.ofFn fun i : Fin b => r1.E.wireVal inp (sel2 i)) =
            ((((Dbits inp).drop base).take (4 + 2 * b)).drop (4 + b)).take b := by
          apply List.ext_getElem
          · simp [Dbits]; omega
          · intro j hj _
            simp only [List.length_ofFn] at hj
            simp only [List.getElem_ofFn, sel2, List.getElem_take, List.getElem_drop, Dbits]
            rw [h02.wireVal_eq inp hinp _ (hD _)]
            congr 2; apply Fin.ext; dsimp only; omega
        have hget_ws : ∀ (idx : ℕ),
            (match ws1[idx]? with | some w => E1.wireVal inp w | none => false) =
              ((evalWires ((decodeCircuit s b (Dbits inp)).1.take g) xConst)[idx]?).getD false := by
          intro idx
          rw [← h1ev inp hinp, List.getElem?_map]
          cases ws1[idx]? <;> rfl
        have hget_ws2 : ∀ (idx : ℕ),
            (match ws1[idx]? with | some w => r1.E.wireVal inp w | none => false) =
              ((evalWires ((decodeCircuit s b (Dbits inp)).1.take g) xConst)[idx]?).getD false := by
          intro idx
          have : ws1.map (r1.E.wireVal inp) = ws1.map (E1.wireVal inp) := by
            apply List.map_congr_left; intro w hw; exact r1.ext.wireVal_eq inp hinp w (h1lt w hw)
          rw [← h1ev inp hinp, ← this, List.getElem?_map]
          cases ws1[idx]? <;> rfl
        rw [hget_ws, hget_ws2, hsel1_eq, hsel2_eq]
        have hgetG : (decodeCircuit s b (Dbits inp)).1[g]'(by omega) =
            decodeGate b (((Dbits inp).drop base).take (4 + 2 * b)) := by
          simp [decodeCircuit, base]
        rw [hgetG]
        dsimp only [decodeGate]
        rw [hchunk 0 (by omega), hchunk 1 (by omega), hchunk 2 (by omega), hchunk 3 (by omega)]
        simp [w00, w01, w10, w11]
  obtain ⟨⟨Es, wss⟩, hsExt, hsSz, hsLen, hsLt, hsEv⟩ := hgateLoop s (le_refl s)
  dsimp only at hsExt hsSz hsLen hsLt hsEv
  let selOut : Fin b → ℕ := fun i => D ⟨s * (4 + 2 * b) + i.val, by unfold encLen; omega⟩
  let rOut := buildSelectByBin hN Es b wss (fun j hj => by omega) hsLt selOut
    (fun i => lt_of_lt_of_le (hD _) (by have := hsExt.size_le; omega))
  exact {
    E := rOut.E
    out := rOut.out
    ext := hsExt.trans rOut.ext
    out_lt := rOut.out_lt
    size_le := by
      have hr := rOut.size_le
      have hws_le : wss.length * (2 * b + 4) ≤ (n + s) * (2 * b + 4) :=
        Nat.mul_le_mul_right _ (by omega)
      calc rOut.E.size ≤ Es.size + wss.length * (2 * b + 4) + 1 := hr
        _ ≤ E0.size + n + s * (2 * (n + s) * (2 * b + 4) + 12) + (n + s) * (2 * b + 4) + 1 := by omega
        _ ≤ E0.size + n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2 := by ring_nf; omega
    eval_eq := fun inp hinp => by
      rw [rOut.eval_eq inp hinp]
      have hsel_eq : (List.ofFn fun i : Fin b => Es.wireVal inp (selOut i)) =
          ((Dbits inp).drop (s * (4 + 2 * b))).take b := by
        apply List.ext_getElem
        · simp [Dbits, encLen]
        · intro j hj _
          simp only [List.length_ofFn] at hj
          simp only [List.getElem_ofFn, selOut, List.getElem_take, List.getElem_drop, Dbits]
          exact hsExt.wireVal_eq inp hinp _ (hD _)
      rw [hsel_eq]
      have hfull : evalWires ((decodeCircuit s b (Dbits inp)).1.take s) xConst =
          evalWires (decodeCircuit s b (Dbits inp)).1 xConst := by
        rw [List.take_of_length_le (by simp [decodeCircuit])]
      unfold run
      rw [← hfull, ← hsEv inp hinp, List.getElem?_map]
      dsimp only [decodeCircuit]
      cases wss[bitsToNat (((Dbits inp).drop (s * (4 + 2 * b))).take b)]? <;> rfl
  }

end CEnv

end OPSPart1


/-!
# Part 2: Plain-NP Isolation Language `L_iso`, Pairwise-Independent Affine Hashing & Tail Bounds
-/

noncomputable section

namespace OPSPart2

open OPSPart1

/- ## GF(2) Dot Product & Pairwise-Independent Affine Hashing -/

def listDotXor : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => xor (a && b) (listDotXor as bs)

def gf2Dot {L : ℕ} (a d : Fin L → Bool) : Bool :=
  (List.finRange L).foldl (fun acc j => xor acc (a j && d j)) false

lemma gf2Dot_eq_listDotXor {L : ℕ} (a d : Fin L → Bool) :
    gf2Dot a d = listDotXor (List.ofFn a) (List.ofFn d) := by
  have hgen : ∀ (l : List (Fin L)) (init : Bool),
      l.foldl (fun acc j => xor acc (a j && d j)) init =
        xor init (listDotXor (l.map a) (l.map d)) := by
    intro l; induction l with
    | nil => intro init; simp [listDotXor]
    | cons j tl ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, listDotXor]
      rw [ih]
      cases init <;> cases a j <;> cases d j <;> cases listDotXor (tl.map a) (tl.map d) <;> rfl
  unfold gf2Dot
  rw [hgen, Bool.false_xor]
  simp [List.ofFn_eq_map]

lemma gf2Dot_update {L : ℕ} (a d : Fin L → Bool) (j₀ : Fin L) (v : Bool) :
    gf2Dot (Function.update a j₀ v) d =
      xor (gf2Dot a d) (xor (a j₀ && d j₀) (v && d j₀)) := by
  have hfold : ∀ (l : List (Fin L)) (hnodup : l.Nodup) (init : Bool),
      l.foldl (fun acc j => xor acc (Function.update a j₀ v j && d j)) init =
        if j₀ ∈ l then
          xor (l.foldl (fun acc j => xor acc (a j && d j)) init) (xor (a j₀ && d j₀) (v && d j₀))
        else l.foldl (fun acc j => xor acc (a j && d j)) init := by
    intro l; induction l with
    | nil => intro _ init; simp
    | cons j tl ih =>
      intro hnd init
      simp only [List.nodup_cons] at hnd
      simp only [List.foldl_cons, List.mem_cons]
      by_cases hj : j = j₀
      · subst hj
        have hnot : j ∉ tl := hnd.1
        rw [ih hnd.2, if_neg hnot, if_pos (Or.inl rfl)]
        have hshift : ∀ (l' : List (Fin L)) (b₁ b₂ : Bool),
            l'.foldl (fun acc x => xor acc (a x && d x)) (xor b₁ b₂) =
              xor (l'.foldl (fun acc x => xor acc (a x && d x)) b₁) b₂ := by
          intro l'; induction l' with
          | nil => intro _ _; rfl
          | cons x xs ihx =>
            intro b₁ b₂
            simp only [List.foldl_cons]
            rw [← ihx]
            congr 1
            cases b₁ <;> cases b₂ <;> cases a x <;> cases d x <;> rfl
        have h1 : xor init (Function.update a j v j && d j) =
            xor (xor init (a j && d j)) (xor (a j && d j) (v && d j)) := by
          simp only [Function.update_self]
          cases init <;> cases a j <;> cases v <;> cases d j <;> rfl
        rw [h1, hshift]
      · have hupd : Function.update a j₀ v j = a j := Function.update_of_ne hj _ _
        have hj' : j₀ ≠ j := fun h => hj h.symm
        rw [hupd, ih hnd.2]
        simp [hj']
  unfold gf2Dot
  rw [hfold (List.finRange L) (List.nodup_finRange L) false]
  simp [List.mem_finRange]

/-- A hash element has `L + 2` affine rows; at level `k ≤ L + 2` we use the first `k` rows. -/
abbrev HashElem (L : ℕ) := (Fin (L + 2) → Fin L → Bool) × (Fin (L + 2) → Bool)

def hashZero (L k : ℕ) (hk : k ≤ L + 2) (h : HashElem L) (D : Fin L → Bool) : Prop :=
  ∀ i : Fin k, gf2Dot (h.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) D = h.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

instance instDecidableHashZero (L k : ℕ) (hk : k ≤ L + 2) (h : HashElem L) (D : Fin L → Bool) :
    Decidable (hashZero L k hk h D) :=
  inferInstanceAs (Decidable (∀ i : Fin k, _))

lemma card_hashZero_single (L k : ℕ) (hk : k ≤ L + 2) (D : Fin L → Bool) :
    (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D).card * 2 ^ k =
      Fintype.card (HashElem L) := by
  let S := Finset.univ.filter fun h : HashElem L => hashZero L k hk h D
  have hbij : S.card * Fintype.card (Fin k → Bool) = Fintype.card (HashElem L) := by
    rw [← Finset.card_univ (α := Fin k → Bool), ← Finset.card_product]
    apply Finset.card_bij
      (fun (p : HashElem L × (Fin k → Bool)) _ =>
        (p.1.1, fun i : Fin (L + 2) => if hi : i.val < k then xor (p.1.2 i) (p.2 ⟨i.val, hi⟩) else p.1.2 i))
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨h₁, u₁⟩ h1 ⟨h₂, u₂⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter, true_and] at h1 h2
      have hA : h₁.1 = h₂.1 := (Prod.ext_iff.mp heq).1
      have hb := (Prod.ext_iff.mp heq).2
      have h12 : h₁.2 = h₂.2 := by
        funext i
        by_cases hi : i.val < k
        · have e1 := h1 ⟨i.val, hi⟩
          have e2 := h2 ⟨i.val, hi⟩
          rw [← e1, ← e2, hA]
        · have := congrFun hb i
          simpa [hi] using this
      have hu : u₁ = u₂ := by
        funext i
        have hbi := congrFun hb ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        simp only [i.isLt, ↓reduceDIte] at hbi
        rw [h12] at hbi
        cases h₂.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ <;> simpa using hbi
      exact Prod.ext (Prod.ext hA h12) hu
    · intro h _
      let h0 : HashElem L :=
        (h.1, fun i : Fin (L + 2) => if i.val < k then gf2Dot (h.1 i) D else h.2 i)
      let u : Fin k → Bool :=
        fun i => xor (gf2Dot (h.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) D)
          (h.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
      refine ⟨(h0, u), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter, true_and]
        intro i; simp [h0, i.isLt]
      · apply Prod.ext
        · rfl
        · funext i; dsimp only [h0, u]
          split_ifs with hi
          · cases gf2Dot (h.1 i) D <;> cases h.2 i <;> rfl
          · rfl
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hbij

lemma card_hashZero_pair (L k : ℕ) (hk : k ≤ L + 2) {D₁ D₂ : Fin L → Bool} (hne : D₁ ≠ D₂) :
    (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D₁ ∧ hashZero L k hk h D₂).card * 2 ^ (2 * k) =
      Fintype.card (HashElem L) := by
  have hex : ∃ j₀ : Fin L, D₁ j₀ ≠ D₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  let S := Finset.univ.filter fun h : HashElem L => hashZero L k hk h D₁ ∧ hashZero L k hk h D₂
  have hbij : S.card * Fintype.card ((Fin k → Bool) × (Fin k → Bool)) = Fintype.card (HashElem L) := by
    rw [← Finset.card_univ (α := (Fin k → Bool) × (Fin k → Bool)), ← Finset.card_product]
    apply Finset.card_bij
      (fun (p : HashElem L × ((Fin k → Bool) × (Fin k → Bool))) _ =>
        ((fun i : Fin (L + 2) =>
            if hi : i.val < k then Function.update (p.1.1 i) j₀ (xor (p.1.1 i j₀) (p.2.1 ⟨i.val, hi⟩))
            else p.1.1 i),
         (fun i : Fin (L + 2) =>
            if hi : i.val < k then xor (p.1.2 i) (p.2.2 ⟨i.val, hi⟩) else p.1.2 i)))
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨h₁, u₁, v₁⟩ h1 ⟨h₂, u₂, v₂⟩ h2 heq
      simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter, true_and] at h1 h2
      have hA := (Prod.ext_iff.mp heq).1
      have hb := (Prod.ext_iff.mp heq).2
      have hA_other : ∀ (i : Fin (L + 2)) (j : Fin L), (i.val < k → j ≠ j₀) → h₁.1 i j = h₂.1 i j := by
        intro i j hcond
        have hi_eq := congrFun (congrFun hA i) j
        by_cases hi : i.val < k
        · simp only [hi, ↓reduceDIte] at hi_eq
          rwa [Function.update_of_ne (hcond hi), Function.update_of_ne (hcond hi)] at hi_eq
        · simpa [hi] using hi_eq
      have hA_eq : h₁.1 = h₂.1 := by
        funext i j
        by_cases hi : i.val < k
        · by_cases hj : j = j₀
          · subst hj
            have hd1 := h1.1 ⟨i.val, hi⟩
            have hd2 := h1.2 ⟨i.val, hi⟩
            have he1 := h2.1 ⟨i.val, hi⟩
            have he2 := h2.2 ⟨i.val, hi⟩
            have h1eq : gf2Dot (h₁.1 i) D₁ = gf2Dot (h₁.1 i) D₂ := hd1.trans hd2.symm
            have h2eq : gf2Dot (h₂.1 i) D₁ = gf2Dot (h₂.1 i) D₂ := he1.trans he2.symm
            have hrow : h₂.1 i = Function.update (h₁.1 i) j (h₂.1 i j) := by
              funext j'
              by_cases hjj : j' = j
              · subst hjj; simp
              · rw [Function.update_of_ne hjj]; exact (hA_other i j' (fun _ => hjj)).symm
            rw [hrow, gf2Dot_update, gf2Dot_update, h1eq] at h2eq
            cases h_dot : gf2Dot (h₁.1 i) D₂ <;> cases h_a1 : h₁.1 i j <;> cases h_a2 : h₂.1 i j <;>
              cases hd1j : D₁ j <;> cases hd2j : D₂ j <;>
              simp [h_dot, h_a1, h_a2, hd1j, hd2j] at h2eq hj₀ ⊢
          · exact hA_other i j (fun _ => hj)
        · exact hA_other i j (fun h => absurd h hi)
      have hb_eq : h₁.2 = h₂.2 := by
        funext i
        by_cases hi : i.val < k
        · rw [← h1.1 ⟨i.val, hi⟩, ← h2.1 ⟨i.val, hi⟩, hA_eq]
        · have := congrFun hb i; simpa [hi] using this
      have hu_eq : u₁ = u₂ := by
        funext i
        have hai := congrFun (congrFun hA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) j₀
        simp only [i.isLt, ↓reduceDIte, Function.update_self] at hai
        rw [hA_eq] at hai
        cases h₂.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ j₀ <;> simpa using hai
      have hv_eq : v₁ = v₂ := by
        funext i
        have hbi := congrFun hb ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        simp only [i.isLt, ↓reduceDIte] at hbi
        rw [hb_eq] at hbi
        cases h₂.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ <;> simpa using hbi
      exact Prod.ext (Prod.ext hA_eq hb_eq) (Prod.ext hu_eq hv_eq)
    · intro h _
      let flipA (i : Fin (L + 2)) : Bool :=
        xor (gf2Dot (h.1 i) D₁) (gf2Dot (h.1 i) D₂)
      let A0 : Fin (L + 2) → Fin L → Bool :=
        fun i => if i.val < k then Function.update (h.1 i) j₀ (xor (h.1 i j₀) (flipA i)) else h.1 i
      let b0 : Fin (L + 2) → Bool :=
        fun i => if i.val < k then gf2Dot (A0 i) D₁ else h.2 i
      let u : Fin k → Bool := fun i => flipA ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
      let v : Fin k → Bool := fun i => xor (b0 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
        (h.2 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)
      refine ⟨((A0, b0), (u, v)), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, S, Finset.mem_filter, true_and]
        constructor
        · intro i; simp [b0, i.isLt]
        · intro i
          simp only [b0, i.isLt, ↓reduceIte, A0]
          rw [gf2Dot_update, gf2Dot_update]
          dsimp only [flipA]
          cases gf2Dot (h.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) D₁ <;>
            cases gf2Dot (h.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) D₂ <;>
            cases h.1 ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ j₀ <;>
            cases hd1j : D₁ j₀ <;> cases hd2j : D₂ j₀ <;>
            simp [hd1j, hd2j] at hj₀ ⊢
      · apply Prod.ext
        · funext i j
          dsimp only [A0, u]
          split_ifs with hi
          · rw [Function.update_idem]
            by_cases hjj : j = j₀
            · subst hjj; simp only [Function.update_self]
              cases h.1 i j <;> cases flipA i <;> rfl
            · simp [Function.update_of_ne hjj]
          · rfl
        · funext i
          dsimp only [v]
          split_ifs with hi
          · cases b0 i <;> cases h.2 i <;> rfl
          · simp [b0, hi]
  have hpow : Fintype.card ((Fin k → Bool) × (Fin k → Bool)) = 2 ^ (2 * k) := by
    simp [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, two_mul, pow_add]
  rwa [hpow] at hbij

/-- Isolation event: `D` is the UNIQUE element of `S` mapped to `0` by `h` at level `k`. -/
def isoEvent (L k : ℕ) (hk : k ≤ L + 2) (S : Finset (Fin L → Bool)) (h : HashElem L) (D : Fin L → Bool) : Prop :=
  hashZero L k hk h D ∧ ∀ D' ∈ S, hashZero L k hk h D' → D' = D

instance instDecidableIsoEvent (L k : ℕ) (hk : k ≤ L + 2) (S : Finset (Fin L → Bool))
    (h : HashElem L) (D : Fin L → Bool) : Decidable (isoEvent L k hk S h D) :=
  inferInstanceAs (Decidable (_ ∧ ∀ D' ∈ S, _))

lemma isoEvent_card_upper (L k : ℕ) (hk : k ≤ L + 2) (S : Finset (Fin L → Bool)) (D : Fin L → Bool) :
    (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D).card * 2 ^ k ≤
      Fintype.card (HashElem L) := by
  have hsub : (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D) ⊆
      (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D) := by
    intro h hh; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh.1
  calc _ ≤ (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D).card * 2 ^ k :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = Fintype.card (HashElem L) := card_hashZero_single L k hk D

lemma isoEvent_card_lower (L k : ℕ) (hk : k ≤ L + 2) (S : Finset (Fin L → Bool))
    (D : Fin L → Bool) (h4S : 4 * S.card ≤ 2 ^ k) :
    3 * Fintype.card (HashElem L) ≤
      4 * (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D).card * 2 ^ k := by
  let H0 := Finset.univ.filter fun h : HashElem L => hashZero L k hk h D
  let Hiso := Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D
  let Hcoll := (S.erase D).biUnion fun D' =>
    Finset.univ.filter fun h : HashElem L => hashZero L k hk h D ∧ hashZero L k hk h D'
  have hcov : H0 ⊆ Hiso ∪ Hcoll := by
    intro h hh
    simp only [H0, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    by_cases hall : ∀ D' ∈ S, hashZero L k hk h D' → D' = D
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh, hall⟩)
    · push Not at hall
      rcases hall with ⟨D', hD'S, hD'z, hne⟩
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨D', Finset.mem_erase.mpr ⟨hne, hD'S⟩, ?_⟩)
      simp [hh, hD'z]
  have hcard_cov : H0.card ≤ Hiso.card + Hcoll.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  have hcoll_le : Hcoll.card * 2 ^ (2 * k) ≤ S.card * Fintype.card (HashElem L) := by
    have h1 : Hcoll.card ≤ (S.erase D).sum fun D' =>
        (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D ∧ hashZero L k hk h D').card :=
      Finset.card_biUnion_le
    calc Hcoll.card * 2 ^ (2 * k)
        ≤ ((S.erase D).sum fun D' =>
            (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D ∧ hashZero L k hk h D').card) * 2 ^ (2 * k) :=
          Nat.mul_le_mul_right _ h1
      _ = (S.erase D).sum fun D' =>
            (Finset.univ.filter fun h : HashElem L => hashZero L k hk h D ∧ hashZero L k hk h D').card * 2 ^ (2 * k) :=
          Finset.sum_mul _ _ _
      _ = (S.erase D).sum fun _ => Fintype.card (HashElem L) := by
          apply Finset.sum_congr rfl
          intro D' hD'
          exact card_hashZero_pair L k hk (Finset.mem_erase.mp hD').1.symm
      _ = (S.erase D).card * Fintype.card (HashElem L) := by simp
      _ ≤ S.card * Fintype.card (HashElem L) := Nat.mul_le_mul_right _ (Finset.card_erase_le)
  have hH0 : H0.card * 2 ^ k = Fintype.card (HashElem L) := card_hashZero_single L k hk D
  have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [two_mul, pow_add]
  rw [h2k] at hcoll_le
  have hstep : 4 * Fintype.card (HashElem L) * 2 ^ k ≤
      4 * Hiso.card * 2 ^ k * 2 ^ k + 4 * S.card * Fintype.card (HashElem L) := by
    calc 4 * Fintype.card (HashElem L) * 2 ^ k
        = 4 * (H0.card * 2 ^ k) * 2 ^ k := by rw [hH0]
      _ ≤ 4 * ((Hiso.card + Hcoll.card) * 2 ^ k) * 2 ^ k := by
          gcongr
      _ = 4 * Hiso.card * 2 ^ k * 2 ^ k + 4 * (Hcoll.card * (2 ^ k * 2 ^ k)) := by ring
      _ ≤ 4 * Hiso.card * 2 ^ k * 2 ^ k + 4 * (S.card * Fintype.card (HashElem L)) := by
          have := Nat.mul_le_mul_left 4 hcoll_le; omega
      _ = 4 * Hiso.card * 2 ^ k * 2 ^ k + 4 * S.card * Fintype.card (HashElem L) := by ring
  have h4s : 4 * S.card * Fintype.card (HashElem L) ≤ 2 ^ k * Fintype.card (HashElem L) :=
    Nat.mul_le_mul_right _ h4S
  have h3 : 3 * Fintype.card (HashElem L) * 2 ^ k ≤ 4 * Hiso.card * 2 ^ k * 2 ^ k := by
    have : 4 * Fintype.card (HashElem L) * 2 ^ k =
        3 * Fintype.card (HashElem L) * 2 ^ k + 2 ^ k * Fintype.card (HashElem L) := by ring
    omega
  exact Nat.le_of_mul_le_mul_right h3 (by positivity : 0 < 2 ^ k)

/-- Total isolated event for a subset `B ⊆ S`: `∃ D ∈ B, isoEvent S k h D`. -/
def isoSet (L k : ℕ) (hk : k ≤ L + 2) (S B : Finset (Fin L → Bool)) : Finset (HashElem L) :=
  Finset.univ.filter fun h : HashElem L => ∃ D ∈ B, isoEvent L k hk S h D

lemma isoSet_card_eq_sum (L k : ℕ) (hk : k ≤ L + 2) (S B : Finset (Fin L → Bool)) (hBS : B ⊆ S) :
    (isoSet L k hk S B).card =
      B.sum fun D => (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D).card := by
  have hEq : isoSet L k hk S B =
      B.biUnion fun D => Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D := by
    ext h; simp [isoSet]
  rw [hEq, Finset.card_biUnion]
  intro D₁ hD₁ D₂ hD₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro h h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (h2.2 D₁ (hBS hD₁) h1.1)

lemma isoSet_card_upper (L k : ℕ) (hk : k ≤ L + 2) (S B : Finset (Fin L → Bool)) (hBS : B ⊆ S) :
    (isoSet L k hk S B).card * 2 ^ k ≤ B.card * Fintype.card (HashElem L) := by
  rw [isoSet_card_eq_sum L k hk S B hBS, Finset.sum_mul]
  calc (B.sum fun D => (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D).card * 2 ^ k)
      ≤ B.sum fun _ => Fintype.card (HashElem L) :=
        Finset.sum_le_sum fun D _ => isoEvent_card_upper L k hk S D
    _ = B.card * Fintype.card (HashElem L) := by simp

lemma isoSet_card_lower (L k : ℕ) (hk : k ≤ L + 2) (S : Finset (Fin L → Bool))
    (h4S : 4 * S.card ≤ 2 ^ k) :
    3 * S.card * Fintype.card (HashElem L) ≤ 4 * (isoSet L k hk S S).card * 2 ^ k := by
  rw [isoSet_card_eq_sum L k hk S S (Finset.Subset.refl S), Finset.mul_sum, Finset.sum_mul]
  calc 3 * S.card * Fintype.card (HashElem L)
      = S.sum fun _ => 3 * Fintype.card (HashElem L) := by simp; ring
    _ ≤ S.sum fun D => 4 * (Finset.univ.filter fun h : HashElem L => isoEvent L k hk S h D).card * 2 ^ k :=
        Finset.sum_le_sum fun D _ => isoEvent_card_lower L k hk S D h4S

lemma isoSet_bad_ratio (L k : ℕ) (hk : k ≤ L + 2) (S B : Finset (Fin L → Bool))
    (hBS : B ⊆ S) (h4S : 4 * S.card ≤ 2 ^ k) :
    3 * S.card * (isoSet L k hk S B).card ≤ 4 * B.card * (isoSet L k hk S S).card := by
  have hU := isoSet_card_upper L k hk S B hBS
  have hL := isoSet_card_lower L k hk S h4S
  have hpos : 0 < Fintype.card (HashElem L) * 2 ^ k := by
    have h1 : 0 < Fintype.card (HashElem L) := Fintype.card_pos
    have h2 : 0 < 2 ^ k := by positivity
    exact Nat.mul_pos h1 h2
  have hmul : 3 * S.card * (isoSet L k hk S B).card * (Fintype.card (HashElem L) * 2 ^ k) ≤
      4 * B.card * (isoSet L k hk S S).card * (Fintype.card (HashElem L) * 2 ^ k) := by
    calc 3 * S.card * (isoSet L k hk S B).card * (Fintype.card (HashElem L) * 2 ^ k)
        = (3 * S.card * Fintype.card (HashElem L)) * ((isoSet L k hk S B).card * 2 ^ k) := by ring
      _ ≤ (4 * (isoSet L k hk S S).card * 2 ^ k) * (B.card * Fintype.card (HashElem L)) :=
          Nat.mul_le_mul hL hU
      _ = 4 * B.card * (isoSet L k hk S S).card * (Fintype.card (HashElem L) * 2 ^ k) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/- ## Pure-`ℚ` Binomial Tail Bounds -/

lemma binom_upper_tail {α : Type*} [Fintype α] [DecidableEq α] (r t : ℕ)
    (E : Finset α) (q : ℚ) (hq0 : 0 ≤ q) (hq : (E.card : ℚ) ≤ q * (Fintype.card α : ℚ)) :
    ((Finset.univ.filter fun ω : Fin r → α =>
      t ≤ ((Finset.univ : Finset (Fin r)).filter fun i => ω i ∈ E).card).card : ℚ) ≤
      (2 : ℚ) ^ r * q ^ t * (Fintype.card α : ℚ) ^ r := by
  let Big := Finset.univ.filter fun ω : Fin r → α =>
    t ≤ ((Finset.univ : Finset (Fin r)).filter fun i => ω i ∈ E).card
  let subSet (I : Finset (Fin r)) : Finset (Fin r → α) :=
    Finset.univ.filter fun ω => ∀ i ∈ I, ω i ∈ E
  have hcov : Big ⊆ (Finset.powersetCard t (Finset.univ : Finset (Fin r))).biUnion subSet := by
    intro ω hω
    simp only [Big, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hω
    refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
    simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi; exact (Finset.mem_filter.mp (hIsub hi)).2
  have hsub_card : ∀ I : Finset (Fin r), I.card = t →
      ((subSet I).card : ℚ) ≤ q ^ t * (Fintype.card α : ℚ) ^ r := by
    intro I hI
    have hpi : subSet I = Fintype.piFinset fun i : Fin r => if i ∈ I then E else Finset.univ := by
      ext ω; simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        split_ifs with hi
        · exact h i hi
        · exact Finset.mem_univ _
      · intro h i hi; simpa [hi] using h i
    rw [hpi, Fintype.card_piFinset]
    have hprod : (∏ i : Fin r, ((if i ∈ I then E else Finset.univ).card : ℚ)) =
        (E.card : ℚ) ^ I.card * (Fintype.card α : ℚ) ^ (r - I.card) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      have h1 : (Finset.univ.filter fun i : Fin r => i ∈ I) = I := by ext i; simp
      have h2 : (Finset.univ.filter fun i : Fin r => i ∉ I).card = r - I.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (p := (· ∈ I))
        rw [h1, Finset.card_univ, Fintype.card_fin] at hsum; omega
      have hp1 : (∏ i ∈ Finset.univ.filter (· ∈ I), ((if i ∈ I then E else Finset.univ).card : ℚ)) =
          (E.card : ℚ) ^ I.card := by
        rw [h1]
        calc (∏ i ∈ I, ((if i ∈ I then E else Finset.univ).card : ℚ))
            = ∏ _i ∈ I, (E.card : ℚ) := Finset.prod_congr rfl fun i hi => by simp [hi]
          _ = (E.card : ℚ) ^ I.card := by simp
      have hp2 : (∏ i ∈ Finset.univ.filter (· ∉ I), ((if i ∈ I then E else Finset.univ).card : ℚ)) =
          (Fintype.card α : ℚ) ^ (r - I.card) := by
        calc (∏ i ∈ Finset.univ.filter (· ∉ I), ((if i ∈ I then E else Finset.univ).card : ℚ))
            = ∏ _i ∈ Finset.univ.filter (· ∉ I), (Fintype.card α : ℚ) :=
              Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          _ = (Fintype.card α : ℚ) ^ (r - I.card) := by simp [h2]
      rw [hp1, hp2]
    rw [Nat.cast_prod, hprod, hI]
    have ht_le : t ≤ r := by
      rw [← hI]; exact le_trans (Finset.card_le_univ I) (by simp)
    have hpow : (E.card : ℚ) ^ t ≤ (q * (Fintype.card α : ℚ)) ^ t :=
      pow_le_pow_left₀ (by positivity) hq t
    calc (E.card : ℚ) ^ t * (Fintype.card α : ℚ) ^ (r - t)
        ≤ (q * (Fintype.card α : ℚ)) ^ t * (Fintype.card α : ℚ) ^ (r - t) := by gcongr
      _ = q ^ t * ((Fintype.card α : ℚ) ^ t * (Fintype.card α : ℚ) ^ (r - t)) := by rw [mul_pow]; ring
      _ = q ^ t * (Fintype.card α : ℚ) ^ r := by rw [← pow_add, Nat.add_sub_cancel' ht_le]
  have hbi : (Big.card : ℚ) ≤
      ∑ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin r)), ((subSet I).card : ℚ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  have hpc : ((Finset.powersetCard t (Finset.univ : Finset (Fin r))).card : ℚ) ≤ (2 : ℚ) ^ r := by
    have hsub : Finset.powersetCard t (Finset.univ : Finset (Fin r)) ⊆
        Finset.powerset (Finset.univ : Finset (Fin r)) := fun I hI =>
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_powerset, Finset.card_univ, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc (Big.card : ℚ)
      ≤ ∑ I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin r)), ((subSet I).card : ℚ) := hbi
    _ ≤ ∑ _I ∈ Finset.powersetCard t (Finset.univ : Finset (Fin r)), (q ^ t * (Fintype.card α : ℚ) ^ r) :=
        Finset.sum_le_sum fun I hI => hsub_card I (Finset.mem_powersetCard.mp hI).2
    _ = ((Finset.powersetCard t (Finset.univ : Finset (Fin r))).card : ℚ) * (q ^ t * (Fintype.card α : ℚ) ^ r) := by
        simp
    _ ≤ (2 : ℚ) ^ r * (q ^ t * (Fintype.card α : ℚ) ^ r) := by gcongr
    _ = (2 : ℚ) ^ r * q ^ t * (Fintype.card α : ℚ) ^ r := by ring

/-- Pure-`ℚ` lower tail via `(1/2)^count` moment generating function (no `Real.exp`!). -/
lemma binom_lower_tail {α : Type*} [Fintype α] [DecidableEq α] (M r : ℕ)
    (G : Finset α) (p : ℚ) (hp : p * (Fintype.card α : ℚ) ≤ (G.card : ℚ)) :
    ((Finset.univ.filter fun ω : Fin M → α =>
      ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card < r).card : ℚ) ≤
      (2 : ℚ) ^ r * (1 - p / 2) ^ M * (Fintype.card α : ℚ) ^ M := by
  let Low := Finset.univ.filter fun ω : Fin M → α =>
    ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card < r
  have hmarkov : (Low.card : ℚ) * ((1 / 2 : ℚ) ^ r) ≤
      ∑ ω : Fin M → α, (1 / 2 : ℚ) ^ ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card := by
    calc (Low.card : ℚ) * ((1 / 2 : ℚ) ^ r)
        = ∑ _ω ∈ Low, (1 / 2 : ℚ) ^ r := by simp
      _ ≤ ∑ ω ∈ Low, (1 / 2 : ℚ) ^ ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card := by
          apply Finset.sum_le_sum
          intro ω hω
          have hlt := (Finset.mem_filter.mp hω).2
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hlt)
      _ ≤ ∑ ω : Fin M → α, (1 / 2 : ℚ) ^ ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
  have hfactor :
      (∑ ω : Fin M → α, (1 / 2 : ℚ) ^ ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card) =
        (∑ a : α, (if a ∈ G then (1 / 2 : ℚ) else 1)) ^ M := by
    have hprod : ∀ ω : Fin M → α,
        (1 / 2 : ℚ) ^ ((Finset.univ : Finset (Fin M)).filter fun i => ω i ∈ G).card =
          ∏ i : Fin M, (if ω i ∈ G then (1 / 2 : ℚ) else 1) := by
      intro ω
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (_ : Fin M) (a : α) => if a ∈ G then (1 / 2 : ℚ) else 1)]
    simp
  have h1 : (∑ a : α, (if a ∈ G then (1 / 2 : ℚ) else 1)) ≤ (1 - p / 2) * (Fintype.card α : ℚ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    have hcomp : (Finset.univ.filter fun a : α => a ∉ G).card + G.card = Fintype.card α := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (p := (· ∈ G))
      have hG : (Finset.univ.filter fun a : α => a ∈ G) = G := by ext a; simp
      rw [hG, Finset.card_univ] at h; omega
    have hG2 : (Finset.univ.filter fun a : α => a ∈ G) = G := by ext a; simp
    rw [hG2]
    have hcompQ : ((Finset.univ.filter fun a : α => a ∉ G).card : ℚ) = (Fintype.card α : ℚ) - (G.card : ℚ) := by
      have : ((Finset.univ.filter fun a : α => a ∉ G).card : ℚ) + (G.card : ℚ) = (Fintype.card α : ℚ) := by
        exact_mod_cast hcomp
      linarith
    simp only [nsmul_eq_mul, mul_one]
    rw [hcompQ]
    linarith
  have hsum_nonneg : 0 ≤ ∑ a : α, (if a ∈ G then (1 / 2 : ℚ) else 1) :=
    Finset.sum_nonneg fun a _ => by split_ifs <;> norm_num
  have hpow_le : (∑ a : α, (if a ∈ G then (1 / 2 : ℚ) else 1)) ^ M ≤
      ((1 - p / 2) * (Fintype.card α : ℚ)) ^ M :=
    pow_le_pow_left₀ hsum_nonneg h1 M
  rw [hfactor] at hmarkov
  have hcomb : (Low.card : ℚ) * ((1 / 2 : ℚ) ^ r) ≤ (1 - p / 2) ^ M * (Fintype.card α : ℚ) ^ M := by
    rw [mul_pow] at hpow_le; exact le_trans hmarkov hpow_le
  have hmul2 : (Low.card : ℚ) = (Low.card : ℚ) * ((1 / 2 : ℚ) ^ r) * (2 : ℚ) ^ r := by
    rw [mul_assoc, ← mul_pow]; norm_num
  rw [hmul2]
  calc (Low.card : ℚ) * ((1 / 2 : ℚ) ^ r) * (2 : ℚ) ^ r
      ≤ (1 - p / 2) ^ M * (Fintype.card α : ℚ) ^ M * (2 : ℚ) ^ r := by gcongr
    _ = (2 : ℚ) ^ r * (1 - p / 2) ^ M * (Fintype.card α : ℚ) ^ M := by ring

/- ## First-`r` Isolated Conditioning Lemma via Disjoint Slice Partition -/

def firstRList {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α) : List (Fin M) :=
  ((List.finRange M).filter fun u => ω u ∈ G).take r

lemma firstRList_nodup {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α) :
    (firstRList G r ω).Nodup :=
  ((List.nodup_finRange M).filter _).take

lemma firstRList_length {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α)
    (hcnt : r ≤ ((Finset.univ : Finset (Fin M)).filter fun u => ω u ∈ G).card) :
    (firstRList G r ω).length = r := by
  unfold firstRList
  rw [List.length_take]
  have hlen : ((List.finRange M).filter fun u => ω u ∈ G).length =
      ((Finset.univ : Finset (Fin M)).filter fun u => ω u ∈ G).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
    congr 1; ext u; simp
  omega

lemma firstRList_mem_G {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α)
    {u : Fin M} (hu : u ∈ firstRList G r ω) : ω u ∈ G := by
  have h1 := List.mem_of_mem_take hu
  simp only [List.mem_filter, decide_eq_true_eq] at h1
  exact h1.2

lemma firstRList_sorted {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α) :
    (firstRList G r ω).Pairwise (· < ·) := by
  have hfin : (List.finRange M).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [List.getElem_finRange, hij]
  exact (hfin.filter _).take

lemma firstRList_lt_not_mem {α : Type*} [DecidableEq α] {M : ℕ} (G : Finset α) (r : ℕ) (ω : Fin M → α)
    {u v : Fin M} (hv : v ∈ firstRList G r ω) (huv : u < v) (hu_not : u ∉ firstRList G r ω) :
    ω u ∉ G := by
  intro huG
  let L := (List.finRange M).filter fun w => ω w ∈ G
  have hL_sorted : L.Pairwise (· < ·) := by
    have hfin : (List.finRange M).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij; simp [List.getElem_finRange, hij]
    exact hfin.filter _
  have huL : u ∈ L := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true huG⟩
  obtain ⟨iv, hiv, hgetv⟩ := List.getElem_of_mem hv
  have hiv_lt : iv < r := by
    have : (firstRList G r ω).length ≤ r := List.length_take_le r L
    omega
  have hiv_L : iv < L.length := by
    have hle : (firstRList G r ω).length ≤ L.length := List.length_take_le' r L
    omega
  have hgetvL : L[iv] = v := by
    simpa [firstRList, L, List.getElem_take] using hgetv
  obtain ⟨iu, hiu, hgetu⟩ := List.getElem_of_mem huL
  have hiu_lt : iu < iv := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [hgetvL] at hgetu; exact absurd hgetu (ne_of_gt huv)
    · have := List.pairwise_iff_getElem.mp hL_sorted iv iu hiv_L hiu hgt
      rw [hgetvL, hgetu] at this
      exact not_lt_of_gt huv this
  have hu_in : u ∈ firstRList G r ω := by
    rw [← hgetu]
    have hiu_take : iu < (firstRList G r ω).length := by omega
    have hget_take : (firstRList G r ω)[iu]'hiu_take = L[iu]'hiu := by
      simp [firstRList, L, List.getElem_take]
    rw [← hget_take]
    exact List.getElem_mem hiu_take
  exact hu_not hu_in

/-- Disjoint-slice conditioning bound on the first `r` hits in `G`! -/
lemma firstR_bad_bound {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (G B : Finset α) (hBG : B ⊆ G) (r t : ℕ) (hr : 1 ≤ r)
    (q : ℚ) (hq0 : 0 ≤ q) (hq : (B.card : ℚ) ≤ q * (G.card : ℚ)) :
    ((Finset.univ.filter fun ω : Fin M → α =>
      r ≤ ((Finset.univ : Finset (Fin M)).filter fun u => ω u ∈ G).card ∧
      t ≤ ((firstRList G r ω).filter fun u => ω u ∈ B).length).card : ℚ) ≤
      (2 : ℚ) ^ r * q ^ t * (Fintype.card α : ℚ) ^ M := by
  let Target := Finset.univ.filter fun ω : Fin M → α =>
    r ≤ ((Finset.univ : Finset (Fin M)).filter fun u => ω u ∈ G).card ∧
    t ≤ ((firstRList G r ω).filter fun u => ω u ∈ B).length
  let AllI := Finset.powersetCard r (Finset.univ : Finset (Fin M))
  let Slice (I : Finset (Fin M)) : Finset (Fin M → α) :=
    if hI : I.Nonempty then
      let m := I.max' hI
      Fintype.piFinset fun u : Fin M =>
        if u ∈ I then G else if u < m then Gᶜ else Finset.univ
    else ∅
  have hmem_slice : ∀ ω : Fin M → α,
      r ≤ ((Finset.univ : Finset (Fin M)).filter fun u => ω u ∈ G).card →
      (firstRList G r ω).toFinset ∈ AllI ∧ ω ∈ Slice (firstRList G r ω).toFinset := by
    intro ω hcnt
    let I := (firstRList G r ω).toFinset
    have hIcard : I.card = r := by
      rw [List.toFinset_card_of_nodup (firstRList_nodup G r ω), firstRList_length G r ω hcnt]
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIcard⟩, ?_⟩
    change ω ∈ Slice I
    simp only [Slice, dif_pos hIne, Fintype.mem_piFinset]
    intro u
    split_ifs with hu hum
    · exact firstRList_mem_G G r ω (List.mem_toFinset.mp hu)
    · rw [Finset.mem_compl]
      have hm_mem : I.max' hIne ∈ firstRList G r ω := List.mem_toFinset.mp (Finset.max'_mem I hIne)
      exact firstRList_lt_not_mem G r ω hm_mem hum (fun h => hu (List.mem_toFinset.mpr h))
    · exact Finset.mem_univ _
  have hdisj : (AllI : Set (Finset (Fin M))).PairwiseDisjoint Slice := by
    intro I₁ hI₁ I₂ hI₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro ω h1 h2
    have h1card := (Finset.mem_powersetCard.mp hI₁).2
    have h2card := (Finset.mem_powersetCard.mp hI₂).2
    have h1ne : I₁.Nonempty := Finset.card_pos.mp (by omega)
    have h2ne : I₂.Nonempty := Finset.card_pos.mp (by omega)
    simp only [Slice, h1ne, h2ne, ↓reduceDIte, Fintype.mem_piFinset] at h1 h2
    have hEq_first : ∀ (I : Finset (Fin M)) (hIne : I.Nonempty),
        (∀ u : Fin M, ω u ∈ if u ∈ I then G else if u < I.max' hIne then Gᶜ else Finset.univ) →
        ∀ u : Fin M, u ≤ I.max' hIne → (ω u ∈ G ↔ u ∈ I) := by
      intro I hIne hω u hu
      have hspec := hω u
      by_cases huI : u ∈ I
      · simp [huI] at hspec; exact ⟨fun _ => huI, fun _ => hspec⟩
      · have hlt : u < I.max' hIne := lt_of_le_of_ne hu (fun heq => huI (heq ▸ Finset.max'_mem I hIne))
        simp [huI, hlt] at hspec; exact ⟨fun h => absurd h hspec, fun h => absurd h huI⟩
    have hm_eq : I₁.max' h1ne = I₂.max' h2ne := by
      rcases lt_trichotomy (I₁.max' h1ne) (I₂.max' h2ne) with hlt | heq | hgt
      · -- If `m₁ < m₂`, then `I₁ ⊂ I₂`, contradicting `I₁.card = I₂.card`!
        have hsub : I₁ ⊆ I₂ := fun u hu => by
          have hu_le : u ≤ I₂.max' h2ne := le_trans (Finset.le_max' I₁ u hu) (le_of_lt hlt)
          exact (hEq_first I₂ h2ne h2 u hu_le).mp ((hEq_first I₁ h1ne h1 u (Finset.le_max' I₁ u hu)).mpr hu)
        have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact absurd hEq hne
      · exact heq
      · have hsub : I₂ ⊆ I₁ := fun u hu => by
          have hu_le : u ≤ I₁.max' h1ne := le_trans (Finset.le_max' I₂ u hu) (le_of_lt hgt)
          exact (hEq_first I₁ h1ne h1 u hu_le).mp ((hEq_first I₂ h2ne h2 u (Finset.le_max' I₂ u hu)).mpr hu)
        have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact absurd hEq.symm hne
    apply hne
    ext u
    by_cases hu : u ≤ I₁.max' h1ne
    · rw [← hEq_first I₁ h1ne h1 u hu, hEq_first I₂ h2ne h2 u (hm_eq ▸ hu)]
    · constructor
      · intro h; exact absurd (Finset.le_max' I₁ u h) hu
      · intro h; exact absurd (hm_eq ▸ Finset.le_max' I₂ u h) hu
  have hslice_bound : ∀ I ∈ AllI,
      ((Target ∩ Slice I).card : ℚ) ≤ (2 : ℚ) ^ r * q ^ t * ((Slice I).card : ℚ) := by
    intro I hI
    have hIcard : I.card = r := (Finset.mem_powersetCard.mp hI).2
    have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
    let m := I.max' hIne
    let F : Fin M → Finset α := fun u => if u ∈ I then G else if u < m then Gᶜ else Finset.univ
    have hSlice_eq : Slice I = Fintype.piFinset F := by simp only [Slice, dif_pos hIne]; rfl
    let BadI : Finset (Fin M → α) :=
      (Slice I).filter fun ω => t ≤ (I.filter fun u => ω u ∈ B).card
    have hsub : Target ∩ Slice I ⊆ BadI := by
      intro ω hω
      rw [Finset.mem_inter] at hω
      rcases hω with ⟨hT, hS⟩
      simp only [Target, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      have hIeq : (firstRList G r ω).toFinset = I := by
        have hms := hmem_slice ω hT.1
        by_contra hne'
        have hd := hdisj hms.1 hI hne'
        exact Finset.disjoint_left.mp hd hms.2 hS
      refine Finset.mem_filter.mpr ⟨hS, ?_⟩
      have hcard_eq : ((firstRList G r ω).filter fun u => ω u ∈ B).length =
          (I.filter fun u => ω u ∈ B).card := by
        rw [← List.toFinset_card_of_nodup ((firstRList_nodup G r ω).filter _)]
        congr 1; ext u; simp [← hIeq]
      omega
    let eI : Fin r ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
    let Bsub : Finset {a : α // a ∈ G} := Finset.univ.filter fun a => a.1 ∈ B
    have hBsub_card : Bsub.card = B.card := by
      apply Finset.card_bij (fun a _ => a.1)
      · intro a ha; exact (Finset.mem_filter.mp ha).2
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, hBG hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    let BadOnI : Finset (Fin r → {a : α // a ∈ G}) :=
      Finset.univ.filter fun f => t ≤ ((Finset.univ : Finset (Fin r)).filter fun j => f j ∈ Bsub).card
    let Rest : Finset ((u : {u : Fin M // u ∉ I}) → α) :=
      Fintype.piFinset fun u => F u.1
    have hbij_bad : BadI.card = BadOnI.card * Rest.card := by
      rw [← Finset.card_product]
      apply Finset.card_bij
        (fun ω hω =>
          ((fun j : Fin r => ⟨ω (eI j).1, by
              have hS := (Finset.mem_filter.mp hω).1
              rw [hSlice_eq, Fintype.mem_piFinset] at hS
              simpa [F, (eI j).2] using hS (eI j).1⟩),
           (fun u : {u : Fin M // u ∉ I} => ω u.1)))
      · intro ω hω
        have hS := (Finset.mem_filter.mp hω).1
        have hBcnt := (Finset.mem_filter.mp hω).2
        rw [hSlice_eq, Fintype.mem_piFinset] at hS
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · simp only [BadOnI, Finset.mem_filter, Finset.mem_univ, true_and]
          have hceq : ((Finset.univ : Finset (Fin r)).filter fun j =>
              (⟨ω (eI j).1, by simpa [F, (eI j).2] using hS (eI j).1⟩ : {a : α // a ∈ G}) ∈ Bsub).card =
              (I.filter fun u => ω u ∈ B).card := by
            apply Finset.card_bij (fun j _ => (eI j).1)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bsub] at hj
              exact Finset.mem_filter.mpr ⟨(eI j).2, hj⟩
            · intro j₁ _ j₂ _ h; exact eI.injective (Subtype.ext h)
            · intro u hu
              have huI := (Finset.mem_filter.mp hu).1
              have huB := (Finset.mem_filter.mp hu).2
              refine ⟨eI.symm ⟨u, huI⟩, ?_, by simp⟩
              simp [Bsub, huB]
          omega
        · rw [Fintype.mem_piFinset]; intro u; exact hS u.1
      · intro ω₁ _ ω₂ _ heq
        have h1 := (Prod.ext_iff.mp heq).1
        have h2 := (Prod.ext_iff.mp heq).2
        funext u
        by_cases hu : u ∈ I
        · have := congrArg Subtype.val (congrFun h1 (eI.symm ⟨u, hu⟩))
          simpa using this
        · exact congrFun h2 ⟨u, hu⟩
      · intro ⟨f, g⟩ hfg
        rw [Finset.mem_product] at hfg
        rcases hfg with ⟨hf, hg⟩
        rw [Fintype.mem_piFinset] at hg
        let ω : Fin M → α := fun u => if hu : u ∈ I then (f (eI.symm ⟨u, hu⟩)).1 else g ⟨u, hu⟩
        refine ⟨ω, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [hSlice_eq, Fintype.mem_piFinset]
            intro u; dsimp only [ω]; split_ifs with hu
            · simp only [F, hu, ↓reduceIte]; exact (f (eI.symm ⟨u, hu⟩)).2
            · exact hg ⟨u, hu⟩
          · simp only [BadOnI, Finset.mem_filter, Finset.mem_univ, true_and] at hf
            have hceq : (I.filter fun u => ω u ∈ B).card =
                ((Finset.univ : Finset (Fin r)).filter fun j => f j ∈ Bsub).card := by
              apply Finset.card_bij (fun u hu => eI.symm ⟨u, (Finset.mem_filter.mp hu).1⟩)
              · intro u hu
                have huI := (Finset.mem_filter.mp hu).1
                have huB := (Finset.mem_filter.mp hu).2
                simp only [ω, huI, ↓reduceDIte] at huB
                simp [Bsub, huB]
              · intro u₁ h1 u₂ h2 h
                have := congrArg (fun j => (eI j).1) h
                simpa using this
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bsub] at hj
                refine ⟨(eI j).1, ?_, by simp⟩
                refine Finset.mem_filter.mpr ⟨(eI j).2, ?_⟩
                simp [ω, (eI j).2, hj]
            omega
        · apply Prod.ext
          · funext j; apply Subtype.ext; simp [ω, (eI j).2]
          · funext u; simp [ω, u.2]
    have hslice_prod : (Slice I).card = G.card ^ r * Rest.card := by
      rw [hSlice_eq, Fintype.card_piFinset]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ I)]
      have h1 : (∏ u ∈ Finset.univ.filter (· ∈ I), (F u).card) = G.card ^ r := by
        have hIeq : (Finset.univ.filter fun u : Fin M => u ∈ I) = I := by ext u; simp
        rw [hIeq]
        calc (∏ u ∈ I, (F u).card) = ∏ _u ∈ I, G.card := Finset.prod_congr rfl fun u hu => by simp [F, hu]
          _ = G.card ^ r := by simp [hIcard]
      have h2 : (∏ u ∈ Finset.univ.filter (· ∉ I), (F u).card) = Rest.card := by
        rw [Fintype.card_piFinset]
        exact Finset.prod_subtype (Finset.univ.filter (· ∉ I)) (fun u => by simp) (fun u => (F u).card)
      rw [h1, h2]
    have hbt := binom_upper_tail (α := {a : α // a ∈ G}) r t Bsub q hq0
      (by simp only [Fintype.card_coe, hBsub_card]; exact hq)
    simp only [Fintype.card_coe] at hbt
    have hTarget_le : ((Target ∩ Slice I).card : ℚ) ≤ (BadI.card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub
    calc ((Target ∩ Slice I).card : ℚ)
        ≤ (BadI.card : ℚ) := hTarget_le
      _ = (BadOnI.card : ℚ) * (Rest.card : ℚ) := by exact_mod_cast hbij_bad
      _ ≤ ((2 : ℚ) ^ r * q ^ t * (G.card : ℚ) ^ r) * (Rest.card : ℚ) := by gcongr
      _ = (2 : ℚ) ^ r * q ^ t * ((G.card : ℚ) ^ r * (Rest.card : ℚ)) := by ring
      _ = (2 : ℚ) ^ r * q ^ t * ((Slice I).card : ℚ) := by rw [hslice_prod]; push_cast; rfl
  have hcov : Target ⊆ AllI.biUnion (fun I => Target ∩ Slice I) := by
    intro ω hω
    have hT := (Finset.mem_filter.mp hω).2
    have hms := hmem_slice ω hT.1
    exact Finset.mem_biUnion.mpr ⟨(firstRList G r ω).toFinset, hms.1, Finset.mem_inter.mpr ⟨hω, hms.2⟩⟩
  have hdisj_sum : (AllI.sum fun I => (Slice I).card) ≤ Fintype.card α ^ M := by
    rw [← Finset.card_biUnion hdisj]
    have hle := Finset.card_le_univ (AllI.biUnion Slice)
    simpa [Fintype.card_fun, Fintype.card_fin] using hle
  have htarget_sum : (Target.card : ℚ) ≤ ∑ I ∈ AllI, ((Target ∩ Slice I).card : ℚ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov) Finset.card_biUnion_le
  calc (Target.card : ℚ)
      ≤ ∑ I ∈ AllI, ((Target ∩ Slice I).card : ℚ) := htarget_sum
    _ ≤ ∑ I ∈ AllI, ((2 : ℚ) ^ r * q ^ t * ((Slice I).card : ℚ)) := Finset.sum_le_sum hslice_bound
    _ = (2 : ℚ) ^ r * q ^ t * ∑ I ∈ AllI, ((Slice I).card : ℚ) := by rw [Finset.mul_sum]
    _ ≤ (2 : ℚ) ^ r * q ^ t * (Fintype.card α : ℚ) ^ M := by
        gcongr; exact_mod_cast hdisj_sum

/- ## Isolation Query Format & Plain-`NP` Language `L_iso` -/

/-- Check whether `D` is a valid `(n, s, b)` circuit consistent with `Y`, affine rows `rows`, and prefix `pref`. -/
def isoCheck (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool))
    (rows : List (Bool × List Bool × Bool))
    (pref : List (Bool × Bool))
    (D : List Bool) : Bool :=
  validEnc n s b D &&
  (Y.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) &&
  (rows.all fun row => !row.1 || (decide (row.2.1.length = D.length) && (listDotXor row.2.1 D == row.2.2))) &&
  (decide (pref.length = D.length) &&
    (List.range D.length).all fun i =>
      let p := pref[i]?.getD (false, false)
      !p.1 || (D[i]?.getD false == p.2))

/-- Flat unary-delimited binary encoding of an isolation query `(n, s, b, Y, rows, pref)`. -/
def encIsoInput (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool))
    (rows : List (Bool × List Bool × Bool))
    (pref : List (Bool × Bool)) : List Bool :=
  List.replicate n true ++ [false] ++
  List.replicate s true ++ [false] ++
  List.replicate b true ++ [false] ++
  (Y.map fun slot => [true, slot.1] ++ slot.2.1 ++ [slot.2.2]).flatten ++ [false] ++
  (rows.map fun row => [true, row.1] ++ row.2.1 ++ [row.2.2]).flatten ++ [false] ++
  (pref.map fun p => [p.1, p.2]).flatten

def isoInputLen (n s b T : ℕ) : ℕ :=
  let L := encLen s b
  (n + 1) + (s + 1) + (b + 1) + T * (n + 3) + 1 + (L + 2) * (L + 3) + 1 + 2 * L

lemma encIsoInput_length (n s b T : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hYlen : Y.length = T) (hYx : ∀ p ∈ Y, p.2.1.length = n)
    (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = encLen s b + 2)
    (hRx : ∀ r ∈ rows, r.2.1.length = encLen s b)
    (pref : List (Bool × Bool)) (hPlen : pref.length = encLen s b) :
    (encIsoInput n s b Y rows pref).length = isoInputLen n s b T := by
  unfold encIsoInput isoInputLen
  have hflatY : ((Y.map fun slot => [true, slot.1] ++ slot.2.1 ++ [slot.2.2]).flatten).length =
      Y.length * (n + 3) := by
    clear hYlen
    induction Y with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
      have ha := hYx a (by simp)
      have htl := ih (fun p hp => hYx p (by simp [hp]))
      rw [ha, htl]; ring
  have hflatR : ((rows.map fun row => [true, row.1] ++ row.2.1 ++ [row.2.2]).flatten).length =
      rows.length * (encLen s b + 3) := by
    clear hRlen
    induction rows with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
      have ha := hRx a (by simp)
      have htl := ih (fun p hp => hRx p (by simp [hp]))
      rw [ha, htl]; ring
  have hflatP : ((pref.map fun p => [p.1, p.2]).flatten).length = 2 * pref.length := by
    clear hPlen
    induction pref with
    | nil => simp
    | cons a tl ih => simp [ih]; omega
  simp only [List.length_append, List.length_replicate, List.length_singleton, hflatY, hflatR, hflatP,
    hYlen, hRlen, hPlen]
  omega

/-- Deterministic parser for `encIsoInput`. -/
def parseUnary : List Bool → Option (ℕ × List Bool)
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)
  | [] => none

def parseSlots (width : ℕ) : List Bool → Option (List (Bool × List Bool × Bool) × List Bool)
  | false :: rest => some ([], rest)
  | true :: act :: rest =>
    if rest.length < width + 1 then none
    else
      let x := rest.take width
      let y := (rest.drop width).headD false
      let tail := rest.drop (width + 1)
      (parseSlots width tail).map fun p => ((act, x, y) :: p.1, p.2)
  | _ => none
termination_by l => l.length
decreasing_by
  simp_wf; omega

def parsePairs : List Bool → Option (List (Bool × Bool))
  | [] => some []
  | m :: b :: rest => (parsePairs rest).map fun ps => (m, b) :: ps
  | [_] => none

def parseIsoInput (inp : List Bool) :
    Option (ℕ × ℕ × ℕ × List (Bool × List Bool × Bool) × List (Bool × List Bool × Bool) × List (Bool × Bool)) :=
  match parseUnary inp with
  | none => none
  | some (n, r1) =>
    match parseUnary r1 with
    | none => none
    | some (s, r2) =>
      match parseUnary r2 with
      | none => none
      | some (b, r3) =>
        match parseSlots n r3 with
        | none => none
        | some (Y, r4) =>
          match parseSlots (encLen s b) r4 with
          | none => none
          | some (rows, r5) =>
            match parsePairs r5 with
            | none => none
            | some pref => some (n, s, b, Y, rows, pref)

lemma parseUnary_append (k : ℕ) (rest : List Bool) :
    parseUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, parseUnary, ih]

lemma parseSlots_append (width : ℕ) (slots : List (Bool × List Bool × Bool))
    (hw : ∀ s ∈ slots, s.2.1.length = width) (rest : List Bool) :
    parseSlots width ((slots.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest) =
      some (slots, rest) := by
  induction slots with
  | nil => simp [parseSlots]
  | cons a tl ih =>
    have hcons : ((a :: tl).map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest =
        true :: a.1 :: (a.2.1 ++ a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest)) := by
      simp [List.append_assoc]
    rw [hcons, parseSlots]
    have ha : a.2.1.length = width := hw a (by simp)
    have hnot : ¬ (a.2.1 ++ a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest)).length < width + 1 := by
      simp [ha]
    rw [if_neg hnot]
    have htake : (a.2.1 ++ a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest)).take width = a.2.1 :=
      List.take_left' ha
    have hdrop1 : (a.2.1 ++ a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest)).drop width =
        a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest) :=
      List.drop_left' ha
    have hdrop2 : (a.2.1 ++ a.2.2 :: ((tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest)).drop (width + 1) =
        (tl.map fun s => [true, s.1] ++ s.2.1 ++ [s.2.2]).flatten ++ false :: rest := by
      rw [← List.drop_drop, hdrop1]; rfl
    rw [htake, hdrop1, hdrop2]; dsimp only
    rw [ih (fun s hs => hw s (by simp [hs]))]
    rfl

lemma parsePairs_enc (pref : List (Bool × Bool)) :
    parsePairs ((pref.map fun p => [p.1, p.2]).flatten) = some pref := by
  induction pref with
  | nil => rfl
  | cons a tl ih => simp [parsePairs, ih]

lemma parseIsoInput_enc (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ p ∈ Y, p.2.1.length = n)
    (rows : List (Bool × List Bool × Bool)) (hR : ∀ r ∈ rows, r.2.1.length = encLen s b)
    (pref : List (Bool × Bool)) :
    parseIsoInput (encIsoInput n s b Y rows pref) = some (n, s, b, Y, rows, pref) := by
  unfold encIsoInput parseIsoInput
  have h1 : encIsoInput n s b Y rows pref =
      List.replicate n true ++ false :: (List.replicate s true ++ false :: (List.replicate b true ++
        false :: ((Y.map fun slot => [true, slot.1] ++ slot.2.1 ++ [slot.2.2]).flatten ++
          false :: ((rows.map fun row => [true, row.1] ++ row.2.1 ++ [row.2.2]).flatten ++
            false :: (pref.map fun p => [p.1, p.2]).flatten)))) := by
    simp [encIsoInput]
  unfold encIsoInput at h1
  simp only [h1, parseUnary_append, parseSlots_append n Y hY,
    parseSlots_append (encLen s b) rows hR, parsePairs_enc]

/-- Plain-`NP` verifier relation `isoRel (x, D)` and language `L_iso`. -/
def isoRel (p : List Bool × List Bool) : Bool :=
  match parseIsoInput p.1 with
  | none => false
  | some (n, s, b, Y, rows, pref) => isoCheck n s b Y rows pref p.2

def L_iso : ComplexityTheory.DecisionProblem :=
  fun x =>
    match parseIsoInput x with
    | none => false
    | some (n, s, b, Y, rows, pref) =>
      let L := encLen s b
      if decide (∃ D : Fin L → Bool, isoCheck n s b Y rows pref (List.ofFn D) = true) then true else false

lemma L_iso_iff (x : List Bool) :
    L_iso x = true ↔ ∃ w : List Bool, w.length ≤ x.length ∧ isoRel (x, w) = true := by
  cases hp : parseIsoInput x with
  | none => simp [L_iso, isoRel, hp]
  | some tup =>
    rcases tup with ⟨n, s, b, Y, rows, pref⟩
    simp only [L_iso, isoRel, hp]
    constructor
    · intro h
      have hex : ∃ D : Fin (encLen s b) → Bool, isoCheck n s b Y rows pref (List.ofFn D) = true := by
        split_ifs at h with hd
        · exact of_decide_eq_true hd
      obtain ⟨D, hD⟩ := hex
      refine ⟨List.ofFn D, ?_, hD⟩
      have hplen : pref.length = encLen s b := by
        simp only [isoCheck, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn] at hD
        exact hD.2.1
      have hlen_ge : 2 * pref.length ≤ x.length := by
        have hpu : ∀ l k r, parseUnary l = some (k, r) → r.length ≤ l.length := by
          intro l; induction l with
          | nil => intro _ _ h; simp [parseUnary] at h
          | cons a tl ih =>
            intro k r h; cases a
            · simp [parseUnary] at h; rcases h with ⟨_, rfl⟩; simp
            · simp [parseUnary] at h; rcases h with ⟨k', hk', rfl, rfl⟩
              have := ih k' r hk'; simp; omega
        have hps : ∀ m (w : ℕ) (l : List Bool) sl r, l.length ≤ m →
            parseSlots w l = some (sl, r) → r.length ≤ l.length := by
          intro m; induction m with
          | zero =>
            intro w l sl r hm h
            cases l with
            | nil => simp [parseSlots] at h
            | cons _ _ => simp at hm
          | succ m ih =>
            intro w l sl r hm h
            cases l with
            | nil => simp [parseSlots] at h
            | cons a tl =>
              cases a
              · simp [parseSlots] at h; rcases h with ⟨_, rfl⟩; simp
              · cases tl with
                | nil => simp [parseSlots] at h
                | cons act rest =>
                  rw [parseSlots] at h
                  split_ifs at h with hlt
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
                  rcases h with ⟨⟨sl', r'⟩, hrec, _, rfl⟩
                  have hdrop_len : (rest.drop (w + 1)).length ≤ m := by
                    simp at hm ⊢; omega
                  have hle := ih w (rest.drop (w + 1)) sl' r' hdrop_len hrec
                  simp at hle ⊢; omega
        have hpp : ∀ m (l : List Bool) p, l.length ≤ m → parsePairs l = some p → 2 * p.length = l.length := by
          intro m; induction m with
          | zero =>
            intro l p hm h
            cases l with
            | nil => simp [parsePairs] at h; subst h; rfl
            | cons _ _ => simp at hm
          | succ m ih =>
            intro l p hm h
            cases l with
            | nil => simp [parsePairs] at h; subst h; rfl
            | cons a tl =>
              cases tl with
              | nil => simp [parsePairs] at h
              | cons b rest =>
                simp only [parsePairs] at h
                cases hrec : parsePairs rest with
                | none => simp [hrec] at h
                | some p' =>
                  simp [hrec] at h; subst h
                  have hr : rest.length ≤ m := by simp at hm; omega
                  have := ih rest p' hr hrec
                  simp; omega
        unfold parseIsoInput at hp
        cases h1 : parseUnary x with
        | none => simp [h1] at hp
        | some p1 =>
          simp only [h1] at hp
          cases h2 : parseUnary p1.2 with
          | none => simp [h2] at hp
          | some p2 =>
            simp only [h2] at hp
            cases h3 : parseUnary p2.2 with
            | none => simp [h3] at hp
            | some p3 =>
              simp only [h3] at hp
              cases h4 : parseSlots p1.1 p3.2 with
              | none => simp [h4] at hp
              | some p4 =>
                simp only [h4] at hp
                cases h5 : parseSlots (encLen p2.1 p3.1) p4.2 with
                | none => simp [h5] at hp
                | some p5 =>
                  simp only [h5] at hp
                  cases h6 : parsePairs p5.2 with
                  | none => simp [h6] at hp
                  | some pf =>
                    simp only [h6, Option.some.injEq, Prod.mk.injEq] at hp
                    rcases hp with ⟨_, _, _, _, _, rfl⟩
                    have l1 := hpu x p1.1 p1.2 h1
                    have l2 := hpu p1.2 p2.1 p2.2 h2
                    have l3 := hpu p2.2 p3.1 p3.2 h3
                    have l4 := hps p3.2.length p1.1 p3.2 p4.1 p4.2 le_rfl h4
                    have l5 := hps p4.2.length (encLen p2.1 p3.1) p4.2 p5.1 p5.2 le_rfl h5
                    have l6 := hpp p5.2.length p5.2 pf le_rfl h6
                    omega
      simp [List.length_ofFn]; omega
    · rintro ⟨w, _, hw⟩
      have hwlen : w.length = encLen s b := (validEnc_implies_valid (by
        simp only [isoCheck, Bool.and_eq_true] at hw; exact hw.1.1.1)).2.2
      have hex : ∃ D : Fin (encLen s b) → Bool, isoCheck n s b Y rows pref (List.ofFn D) = true := by
        refine ⟨fun i => w[i.val]'(by omega), ?_⟩
        have hof : (List.ofFn fun i : Fin (encLen s b) => w[i.val]'(by omega)) = w := by
          apply List.ext_getElem (by simp [hwlen])
          intro j hj _; simp
        rwa [hof]
      simp [hex]

/- ## Isolation Search, Learning Algorithm & Union Bound (`exists_good_hashes`) -/

/-- Fixed-length (`L + 2`) list of affine hash rows for level `k : Fin (L + 3)`. -/
def mkRows (L : ℕ) (h : HashElem L) (k : Fin (L + 3)) : List (Bool × List Bool × Bool) :=
  (List.finRange (L + 2)).map fun j => (decide (j.val < k.val), List.ofFn (h.1 j), h.2 j)

lemma mkRows_length (L : ℕ) (h : HashElem L) (k : Fin (L + 3)) :
    (mkRows L h k).length = L + 2 := by
  simp [mkRows]

lemma mkRows_mem_length (L : ℕ) (h : HashElem L) (k : Fin (L + 3)) :
    ∀ row ∈ mkRows L h k, row.2.1.length = L := by
  intro row hrow
  simp only [mkRows, List.mem_map, List.mem_finRange, true_and] at hrow
  rcases hrow with ⟨j, rfl⟩
  simp

lemma mkRows_all_iff (L : ℕ) (h : HashElem L) (k : Fin (L + 3)) (D : Fin L → Bool) :
    ((mkRows L h k).all fun row =>
      !row.1 || (decide (row.2.1.length = (List.ofFn D).length) &&
        (listDotXor row.2.1 (List.ofFn D) == row.2.2))) = true ↔
    hashZero L k.val (by omega) h D := by
  simp only [mkRows, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
    Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, beq_iff_eq, true_and,
    ← gf2Dot_eq_listDotXor]
  constructor
  · intro H j
    rcases H ⟨j.val, by omega⟩ with hnot | heq
    · exact absurd j.isLt hnot
    · exact heq
  · intro H j
    by_cases hj : j.val < k.val
    · exact Or.inr (H ⟨j.val, hj⟩)
    · exact Or.inl hj

/-- Fixed-length (`L`) prefix mask/bit list from a partial prefix `p`. -/
def mkPref (L : ℕ) (p : List Bool) : List (Bool × Bool) :=
  (List.range L).map fun i => (decide (i < p.length), p[i]?.getD false)

lemma mkPref_length (L : ℕ) (p : List Bool) : (mkPref L p).length = L := by
  simp [mkPref]

lemma mkPref_all_iff (L : ℕ) (p : List Bool) (hp : p.length ≤ L) (D : Fin L → Bool) :
    ((List.range (List.ofFn D).length).all fun i =>
      let pr := (mkPref L p)[i]?.getD (false, false)
      !pr.1 || ((List.ofFn D)[i]?.getD false == pr.2)) = true ↔
    ∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i] := by
  simp only [List.length_ofFn, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro H i hi
    have hiL : i < L := by omega
    have h1 := H i hiL
    have hgetP : (mkPref L p)[i]? = some (decide (i < p.length), p[i]?.getD false) := by
      simp [mkPref, hiL]
    have hgetD : (List.ofFn D)[i]? = some (D ⟨i, hiL⟩) := by
      simp [hiL]
    rw [hgetP, hgetD] at h1
    simp only [Option.getD_some, decide_eq_false_iff_not, not_lt] at h1
    rcases h1 with hge | heq
    · omega
    · simpa [hi] using heq
  · intro H i hiL
    have hgetP : (mkPref L p)[i]? = some (decide (i < p.length), p[i]?.getD false) := by
      simp [mkPref, hiL]
    have hgetD : (List.ofFn D)[i]? = some (D ⟨i, hiL⟩) := by
      simp [hiL]
    rw [hgetP, hgetD]
    simp only [Option.getD_some]
    by_cases hi : i < p.length
    · right; simp [hi, H i hi]
    · left; simp [hi]

/-- Candidate set of valid `(n, s, b)` circuits consistent with sample slots `Y`. -/
def candSet (n s b : ℕ) (Y : List (Bool × List Bool × Bool)) : Finset (Fin (encLen s b) → Bool) :=
  Finset.univ.filter fun D =>
    validEnc n s b (List.ofFn D) = true ∧
    (Y.all fun slot =>
      !slot.1 || (decide (slot.2.1.length = n) &&
        (run (decodeCircuit s b (List.ofFn D)) slot.2.1 == slot.2.2))) = true

lemma isoCheck_mkRows_mkPref_iff (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (h : HashElem (encLen s b)) (k : Fin (encLen s b + 3))
    (p : List Bool) (hp : p.length ≤ encLen s b) (D : Fin (encLen s b) → Bool) :
    isoCheck n s b Y (mkRows (encLen s b) h k) (mkPref (encLen s b) p) (List.ofFn D) = true ↔
    D ∈ candSet n s b Y ∧ hashZero (encLen s b) k.val (by omega) h D ∧
      ∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i] := by
  unfold isoCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, mkPref_length]
  rw [mkRows_all_iff, mkPref_all_iff _ _ hp]
  simp only [List.length_ofFn, true_and, candSet, Finset.mem_filter, Finset.mem_univ]
  tauto

lemma L_iso_enc_iff (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (h : HashElem (encLen s b)) (k : Fin (encLen s b + 3))
    (p : List Bool) (hp : p.length ≤ encLen s b) :
    L_iso (encIsoInput n s b Y (mkRows (encLen s b) h k) (mkPref (encLen s b) p)) = true ↔
    ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
      ∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i] := by
  unfold L_iso
  rw [parseIsoInput_enc n s b Y hY (mkRows (encLen s b) h k) (mkRows_mem_length _ _ _) (mkPref (encLen s b) p)]
  simp only [isoCheck_mkRows_mkPref_iff n s b Y h k p hp]
  by_cases hex : ∃ D : Fin (encLen s b) → Bool,
      D ∈ candSet n s b Y ∧ hashZero (encLen s b) k.val (by omega) h D ∧
      ∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i]
  · simp [hex]
  · simp [hex]

/-- Bit-by-bit oracle search extending prefix `p` by `m` bits (preferring `preferTrue` at each bit). -/
def isoSearchAux (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) (preferTrue : Bool) : ℕ → List Bool → List Bool
  | 0, p => p
  | m + 1, p =>
    let q := O (encIsoInput n s b Y rows (mkPref (encLen s b) (p ++ [preferTrue])))
    let bit := if q then preferTrue else !preferTrue
    isoSearchAux O n s b Y rows preferTrue m (p ++ [bit])

lemma isoSearchAux_length (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) (preferTrue : Bool) (m : ℕ) (p : List Bool) :
    (isoSearchAux O n s b Y rows preferTrue m p).length = p.length + m := by
  induction m generalizing p with
  | zero => simp [isoSearchAux]
  | succ m ih =>
    simp only [isoSearchAux, ih, List.length_append, List.length_singleton]
    omega

def isoSearchMin (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) : List Bool :=
  isoSearchAux O n s b Y rows false (encLen s b) []

def isoSearchMax (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) : List Bool :=
  isoSearchAux O n s b Y rows true (encLen s b) []

def isoExists (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) : Bool :=
  O (encIsoInput n s b Y rows (mkPref (encLen s b) []))

def isoUnique (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) : Bool :=
  isoExists O n s b Y rows && (isoSearchMin O n s b Y rows == isoSearchMax O n s b Y rows)

lemma isoSearchMin_length (O : List Bool → Bool) (n s b : ℕ)
    (Y rows : List (Bool × List Bool × Bool)) :
    (isoSearchMin O n s b Y rows).length = encLen s b := by
  simp [isoSearchMin, isoSearchAux_length]

/-- Invariant for `isoSearchAux` with exact oracle `L_iso`: returns a valid solution extending `p`,
    and is extremal (`preferTrue = false` minimizes, `preferTrue = true` maximizes) on every differing first bit! -/
lemma isoSearchAux_L_iso_spec (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (h : HashElem (encLen s b)) (k : Fin (encLen s b + 3)) (preferTrue : Bool)
    (m : ℕ) (p : List Bool) (hpm : p.length + m = encLen s b)
    (hex : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
      ∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i]) :
    ∃ D0 ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D0 ∧
      isoSearchAux L_iso n s b Y (mkRows (encLen s b) h k) preferTrue m p = List.ofFn D0 ∧
      ∀ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D →
        (∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i]) →
        D ≠ D0 →
        ∃ j : Fin (encLen s b), D j ≠ D0 j ∧ D0 j = preferTrue ∧
          ∀ i (hi : i < j.val), D ⟨i, by omega⟩ = D0 ⟨i, by omega⟩ := by
  induction m generalizing p with
  | zero =>
    have hplen : p.length = encLen s b := by omega
    obtain ⟨D0, hD0S, hD0h, hD0p⟩ := hex
    refine ⟨D0, hD0S, hD0h, ?_, ?_⟩
    · simp only [isoSearchAux]
      apply List.ext_getElem (by simp [hplen])
      intro i hi _; simp [hD0p i hi]
    · intro D _ _ hDp hne
      exfalso; apply hne; funext j
      rw [hDp j.val (by omega), hD0p j.val (by omega)]
  | succ m ih =>
    have hplen1 : (p ++ [preferTrue]).length ≤ encLen s b := by simp; omega
    simp only [isoSearchAux]
    cases hq : L_iso (encIsoInput n s b Y (mkRows (encLen s b) h k) (mkPref (encLen s b) (p ++ [preferTrue])))
    · -- No solution starts with `p ++ [preferTrue]`, so ALL solutions starting with `p` must have bit `!preferTrue`!
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hno : ¬ ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
          ∀ i (hi : i < (p ++ [preferTrue]).length), D ⟨i, by omega⟩ = (p ++ [preferTrue])[i] := by
        rw [← L_iso_enc_iff n s b Y hY h k (p ++ [preferTrue]) hplen1, hq]; decide
      have hall_neg : ∀ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D →
          (∀ i (hi : i < p.length), D ⟨i, by omega⟩ = p[i]) →
          ∀ i (hi : i < (p ++ [!preferTrue]).length), D ⟨i, by simp at hi; omega⟩ = (p ++ [!preferTrue])[i] := by
        intro D hDS hDh hDp i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < p.length
        · rw [List.getElem_append_left hilt]; exact hDp i hilt
        · have hieq : i = p.length := by omega
          subst hieq
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          by_contra hne_b
          apply hno
          refine ⟨D, hDS, hDh, fun j hj => ?_⟩
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjlt : j < p.length
          · rw [List.getElem_append_left hjlt]; exact hDp j hjlt
          · have hjeq : j = p.length := by omega
            subst hjeq
            rw [List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            cases hb : D ⟨p.length, by omega⟩ <;> cases preferTrue <;> simp_all
      obtain ⟨D_ex, hDS, hDh, hDp⟩ := hex
      have hex' : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
          ∀ i (hi : i < (p ++ [!preferTrue]).length), D ⟨i, by simp at hi; omega⟩ = (p ++ [!preferTrue])[i] :=
        ⟨D_ex, hDS, hDh, hall_neg D_ex hDS hDh hDp⟩
      obtain ⟨D0, hD0S, hD0h, hD0eq, hD0ext⟩ := ih (p ++ [!preferTrue]) (by simp; omega) hex'
      refine ⟨D0, hD0S, hD0h, hD0eq, fun D hDS hDh hDp hne =>
        hD0ext D hDS hDh (hall_neg D hDS hDh hDp) hne⟩
    · -- A solution starts with `p ++ [preferTrue]`!
      simp only [↓reduceIte]
      have hex' : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
          ∀ i (hi : i < (p ++ [preferTrue]).length), D ⟨i, by omega⟩ = (p ++ [preferTrue])[i] :=
        (L_iso_enc_iff n s b Y hY h k (p ++ [preferTrue]) hplen1).mp hq
      obtain ⟨D0, hD0S, hD0h, hD0eq, hD0ext⟩ := ih (p ++ [preferTrue]) (by simp; omega) hex'
      have hD0_pref : ∀ i (hi : i < (p ++ [preferTrue]).length),
          D0 ⟨i, by omega⟩ = (p ++ [preferTrue])[i] := by
        have hpref_pres : ∀ (q : List Bool) (m' : ℕ) (i : ℕ) (hi : i < q.length),
            (isoSearchAux L_iso n s b Y (mkRows (encLen s b) h k) preferTrue m' q)[i]'(by
              rw [isoSearchAux_length]; omega) = q[i] := by
          intro q m'
          induction m' generalizing q with
          | zero => intro i hi; rfl
          | succ m' ih' =>
            intro i hi
            simp only [isoSearchAux]
            have := ih' (q ++ [if L_iso (encIsoInput n s b Y (mkRows (encLen s b) h k)
                (mkPref (encLen s b) (q ++ [preferTrue]))) then preferTrue else !preferTrue]) i
                (by simp; omega)
            rw [List.getElem_append_left hi] at this
            exact this
        intro i hi
        have h1 := hpref_pres (p ++ [preferTrue]) m i hi
        have h2 : (List.ofFn D0)[i]'(by simp; omega) = D0 ⟨i, by omega⟩ := by simp
        rw [← h2]
        simpa [hD0eq] using h1
      refine ⟨D0, hD0S, hD0h, hD0eq, fun D hDS hDh hDp hne => ?_⟩
      by_cases hDbit : D ⟨p.length, by omega⟩ = preferTrue
      · apply hD0ext D hDS hDh _ hne
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < p.length
        · rw [List.getElem_append_left hilt]; exact hDp i hilt
        · have hieq : i = p.length := by omega
          subst hieq
          rw [List.getElem_append_right (le_refl _)]
          simpa using hDbit
      · refine ⟨⟨p.length, by omega⟩, ?_, ?_, ?_⟩
        · have hD0b := hD0_pref p.length (by simp)
          rw [List.getElem_append_right (le_refl _)] at hD0b
          simp only [Nat.sub_self, List.getElem_cons_zero] at hD0b
          rw [hD0b]; exact hDbit
        · have hD0b := hD0_pref p.length (by simp)
          rw [List.getElem_append_right (le_refl _)] at hD0b
          simpa using hD0b
        · intro i hi
          have hi_lt : i < p.length := hi
          have h1 := hDp i hi_lt
          have h2 := hD0_pref i (by simp; omega)
          rw [List.getElem_append_left hi_lt] at h2
          rw [h1, h2]

lemma isoUnique_L_iso_iff (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (h : HashElem (encLen s b)) (k : Fin (encLen s b + 3)) :
    isoUnique L_iso n s b Y (mkRows (encLen s b) h k) = true ↔
    h ∈ isoSet (encLen s b) k.val (by omega) (candSet n s b Y) (candSet n s b Y) := by
  unfold isoUnique isoExists
  simp only [Bool.and_eq_true, beq_iff_eq, isoSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [L_iso_enc_iff n s b Y hY h k [] (Nat.zero_le _)]
  constructor
  · rintro ⟨hex, hminmax⟩
    have hex0 : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
        ∀ i (hi : i < ([] : List Bool).length), D ⟨i, by simp at hi⟩ = ([] : List Bool)[i] := by
      rcases hex with ⟨D, hDS, hDh, _⟩; exact ⟨D, hDS, hDh, fun i hi => by simp at hi⟩
    obtain ⟨Dmin, hDminS, hDminH, hDminEq, hDminExt⟩ :=
      isoSearchAux_L_iso_spec n s b Y hY h k false (encLen s b) [] (by simp) hex0
    obtain ⟨Dmax, hDmaxS, hDmaxH, hDmaxEq, hDmaxExt⟩ :=
      isoSearchAux_L_iso_spec n s b Y hY h k true (encLen s b) [] (by simp) hex0
    have hD_eq : Dmin = Dmax := by
      have hof : List.ofFn Dmin = List.ofFn Dmax := by
        rw [← hDminEq, ← hDmaxEq]; exact hminmax
      funext j
      have := congrArg (fun l : List Bool => l[j.val]?) hof
      simpa using this
    refine ⟨Dmin, hDminS, hDminH, fun D' hD'S hD'H => ?_⟩
    by_contra hne
    obtain ⟨j1, hj1ne, hj1v, hj1lt⟩ := hDminExt D' hD'S hD'H (fun i hi => by simp at hi) hne
    obtain ⟨j2, hj2ne, hj2v, hj2lt⟩ := hDmaxExt D' hD'S hD'H (fun i hi => by simp at hi) (hD_eq ▸ hne)
    have hjeq : j1 = j2 := by
      rcases lt_trichotomy j1.val j2.val with hlt | heq | hgt
      · exact absurd (by simpa [hD_eq] using hj2lt j1.val hlt) hj1ne
      · exact Fin.ext heq
      · exact absurd (by simpa [← hD_eq] using hj1lt j2.val hgt) hj2ne
    rw [← hjeq, ← hD_eq] at hj2v
    rw [hj1v] at hj2v
    exact Bool.false_ne_true hj2v
  · rintro ⟨D0, hD0S, hD0H, hD0uniq⟩
    have hex0 : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
        ∀ i (hi : i < ([] : List Bool).length), D ⟨i, by simp at hi⟩ = ([] : List Bool)[i] :=
      ⟨D0, hD0S, hD0H, fun i hi => by simp at hi⟩
    refine ⟨hex0, ?_⟩
    obtain ⟨Dmin, hDminS, hDminH, hDminEq, _⟩ :=
      isoSearchAux_L_iso_spec n s b Y hY h k false (encLen s b) [] (by simp) hex0
    obtain ⟨Dmax, hDmaxS, hDmaxH, hDmaxEq, _⟩ :=
      isoSearchAux_L_iso_spec n s b Y hY h k true (encLen s b) [] (by simp) hex0
    have h1 : Dmin = D0 := hD0uniq Dmin hDminS hDminH
    have h2 : Dmax = D0 := hD0uniq Dmax hDmaxS hDmaxH
    unfold isoSearchMin isoSearchMax
    rw [hDminEq, hDmaxEq, h1, h2]

lemma isoUnique_L_iso_searchMin (n s b : ℕ)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (h : HashElem (encLen s b)) (k : Fin (encLen s b + 3))
    (huniq : isoUnique L_iso n s b Y (mkRows (encLen s b) h k) = true) :
    ∃ D0 ∈ candSet n s b Y,
      isoEvent (encLen s b) k.val (by omega) (candSet n s b Y) h D0 ∧
      isoSearchMin L_iso n s b Y (mkRows (encLen s b) h k) = List.ofFn D0 := by
  have hmem := (isoUnique_L_iso_iff n s b Y hY h k).mp huniq
  simp only [isoSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨D0, hD0S, hD0ev⟩
  have hex0 : ∃ D ∈ candSet n s b Y, hashZero (encLen s b) k.val (by omega) h D ∧
      ∀ i (hi : i < ([] : List Bool).length), D ⟨i, by simp at hi⟩ = ([] : List Bool)[i] :=
    ⟨D0, hD0S, hD0ev.1, fun i hi => by simp at hi⟩
  obtain ⟨Dmin, hDminS, hDminH, hDminEq, _⟩ :=
    isoSearchAux_L_iso_spec n s b Y hY h k false (encLen s b) [] (by simp) hex0
  have heq : Dmin = D0 := hD0ev.2 Dmin hDminS hDminH
  exact ⟨D0, hD0S, hD0ev, by unfold isoSearchMin; rw [hDminEq, heq]⟩

/-- One round of hash randomness: for each level `k < L + 3`, `M` independent affine hashes. -/
structure RoundHash (L M : ℕ) where
  get : Fin (L + 3) → Fin M → HashElem L

instance (L M : ℕ) : CoeFun (RoundHash L M) (fun _ => Fin (L + 3) → Fin M → HashElem L) :=
  ⟨RoundHash.get⟩

noncomputable instance (L M : ℕ) : Fintype (RoundHash L M) :=
  Fintype.ofEquiv (Fin (L + 3) → Fin M → HashElem L)
    ⟨RoundHash.mk, RoundHash.get, fun _ => rfl, fun _ => rfl⟩

/-- Evaluate the majority of a list of encoded circuits on input `x`. -/
def evalMaj (s b : ℕ) (Ds : List (List Bool)) (x : List Bool) : Bool :=
  majBool Ds.length (fun i => run (decodeCircuit s b Ds[i.val]) x)

/-- First input `x : Fin (2 ^ n)` where `evalMaj` disagrees with `table`. -/
def findFirstDisagree (n s b : ℕ) (table : Fin (2 ^ n) → Bool) (Ds : List (List Bool)) :
    Option (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).find? fun x => evalMaj s b Ds (natToBits n x.val) != table x

/-- One round of the isolation-search learning algorithm with oracle `O`.
    Returns `(accepted, counterexample)` where `counterexample` comes from the LARGEST `k` with `≥ r` isolated hits. -/
def algRound (O : List Bool → Bool) (n s b r M : ℕ)
    (table : Fin (2 ^ n) → Bool)
    (Y : List (Bool × List Bool × Bool))
    (rh : RoundHash (encLen s b) M) : Bool × Option (Fin (2 ^ n)) :=
  let L := encLen s b
  let oks (k : Fin (L + 3)) :=
    (List.finRange M).filter fun u => isoUnique O n s b Y (mkRows L (rh k u) k)
  let hasR (k : Fin (L + 3)) : Bool := decide (r ≤ (oks k).length)
  let Ds (k : Fin (L + 3)) :=
    ((oks k).take r).map fun u => isoSearchMin O n s b Y (mkRows L (rh k u) k)
  let dis (k : Fin (L + 3)) := findFirstDisagree n s b table (Ds k)
  let accepted := (List.finRange (L + 3)).any fun k => hasR k && (dis k).isNone
  let cex := ((List.finRange (L + 3)).reverse.find? fun k => hasR k).bind dis
  (accepted, cex)

/-- Initial empty sample list of fixed length `T` (all slots inactive). -/
def initY (n T : ℕ) : List (Bool × List Bool × Bool) :=
  List.replicate T (false, List.replicate n false, false)

lemma initY_length (n T : ℕ) : (initY n T).length = T := by simp [initY]

lemma initY_mem_length (n T : ℕ) : ∀ slot ∈ initY n T, slot.2.1.length = n := by
  intro slot hslot
  simp only [initY, List.mem_replicate] at hslot
  rw [hslot.2]; simp

/-- Step `t` of the `T`-round learning loop, returning `(found, Y_next)`. -/
def algStep (O : List Bool → Bool) (n s b r M : ℕ)
    (table : Fin (2 ^ n) → Bool)
    (t : ℕ) (rh : RoundHash (encLen s b) M)
    (state : Bool × List (Bool × List Bool × Bool)) :
    Bool × List (Bool × List Bool × Bool) :=
  let res := algRound O n s b r M table state.2 rh
  let xDef : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
  let x := res.2.getD xDef
  let slot : Bool × List Bool × Bool := (res.2.isSome, natToBits n x.val, table x)
  (state.1 || res.1, state.2.set t slot)

/-- Run the first `m` rounds (out of `T`) of the learning algorithm. -/
def algRunPrefix (O : List Bool → Bool) (n s b r M T : ℕ)
    (table : Fin (2 ^ n) → Bool)
    (H : Fin T → RoundHash (encLen s b) M) :
    (m : ℕ) → m ≤ T → Bool × List (Bool × List Bool × Bool)
  | 0, _ => (false, initY n T)
  | m + 1, hm =>
    algStep O n s b r M table m (H ⟨m, by omega⟩) (algRunPrefix O n s b r M T table H m (by omega))

def algEval (O : List Bool → Bool) (n s b r M T : ℕ)
    (table : Fin (2 ^ n) → Bool)
    (H : Fin T → RoundHash (encLen s b) M) : Bool :=
  (algRunPrefix O n s b r M T table H T (le_refl T)).1

lemma algRunPrefix_Y_invariants (O : List Bool → Bool) (n s b r M T : ℕ)
    (table : Fin (2 ^ n) → Bool) (H : Fin T → RoundHash (encLen s b) M)
    (m : ℕ) (hm : m ≤ T) :
    let Y := (algRunPrefix O n s b r M T table H m hm).2
    Y.length = T ∧
    (∀ slot ∈ Y, slot.2.1.length = n) ∧
    (∀ slot ∈ Y, slot.1 = true → ∃ x : Fin (2 ^ n), slot.2.1 = natToBits n x.val ∧ slot.2.2 = table x) := by
  induction m with
  | zero =>
    refine ⟨initY_length n T, initY_mem_length n T, fun slot hslot hact => ?_⟩
    simp only [algRunPrefix, initY, List.mem_replicate] at hslot
    rw [hslot.2] at hact; exact absurd hact Bool.false_ne_true
  | succ m ih =>
    obtain ⟨hlen, hxlen, htab⟩ := ih (by omega)
    dsimp only [algRunPrefix, algStep]
    refine ⟨by rw [List.length_set, hlen], ?_, ?_⟩
    · intro slot hslot
      rcases List.mem_or_eq_of_mem_set hslot with hmem | rfl
      · exact hxlen slot hmem
      · exact natToBits_length n _
    · intro slot hslot hact
      rcases List.mem_or_eq_of_mem_set hslot with hmem | rfl
      · exact htab slot hmem hact
      · exact ⟨_, rfl, rfl⟩

/-- Deterministic soundness: if `algRound L_iso` accepts, then `small n (r * s + 3 * r * ((r + 1) / 2) + 2) (List.ofFn table)`! -/
lemma algRound_sound (n s b r M : ℕ) (hn : 0 < n) (table : Fin (2 ^ n) → Bool)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (rh : RoundHash (encLen s b) M)
    (hacc : (algRound L_iso n s b r M table Y rh).1 = true) :
    small n (r * s + 3 * r * ((r + 1) / 2) + 2) (List.ofFn table) := by
  dsimp only [algRound] at hacc
  rw [List.any_eq_true] at hacc
  rcases hacc with ⟨k, _, hk⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hk
  rcases hk with ⟨hhasR, hnone⟩
  let L := encLen s b
  let oks := (List.finRange M).filter fun u => isoUnique L_iso n s b Y (mkRows L (rh k u) k)
  let Ds := (oks.take r).map fun u => isoSearchMin L_iso n s b Y (mkRows L (rh k u) k)
  have hDs_len : Ds.length = r := by
    simp only [Ds, List.length_map, List.length_take]
    exact Nat.min_eq_left hhasR
  let DsFn : Fin r → List Bool := fun i => Ds[i.val]'(by omega)
  have hDs_valid : ∀ i : Fin r, validEnc n s b (DsFn i) = true := by
    intro i
    have hmem : DsFn i ∈ Ds := List.getElem_mem (by omega)
    simp only [Ds, List.mem_map] at hmem
    rcases hmem with ⟨u, hu, heq⟩
    have hu_filt := List.mem_of_mem_take hu
    simp only [oks, List.mem_filter, List.mem_finRange, true_and] at hu_filt
    obtain ⟨D0, hD0S, _, hDmin⟩ := isoUnique_L_iso_searchMin n s b Y hY (rh k u) k hu_filt
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and] at hD0S
    rw [← heq, hDmin]
    exact hD0S.1
  have hDs_agree : ∀ x : List Bool, x.length = n →
      majBool r (fun i => run (decodeCircuit s b (DsFn i)) x) = ((List.ofFn table)[bitsToNat x]?).getD false := by
    intro x hx
    have hlt : bitsToNat x < 2 ^ n := by rw [← hx]; exact bitsToNat_lt x
    let xf : Fin (2 ^ n) := ⟨bitsToNat x, hlt⟩
    have hx_eq : natToBits n xf.val = x := by
      have hnb_id : ∀ l : List Bool, natToBits l.length (bitsToNat l) = l := by
        intro l
        induction l using List.reverseRecOn with
        | nil => rfl
        | append_singleton l bit ih =>
          rw [List.length_append, List.length_singleton, natToBits, bitsToNat_append]
          have hb1 : bitsToNat [bit] = cond bit 1 0 := by cases bit <;> rfl
          rw [hb1, List.length_singleton, pow_one]
          cases bit
          · simp only [cond_false, Nat.add_zero]
            have hdiv : bitsToNat l * 2 / 2 = bitsToNat l := Nat.mul_div_cancel _ (by omega)
            have hmod : bitsToNat l * 2 % 2 = 0 := Nat.mul_mod_left _ 2
            simp only [hdiv, hmod, ih]; rfl
          · simp only [cond_true]
            have hdiv : (bitsToNat l * 2 + 1) / 2 = bitsToNat l := by omega
            have hmod : (bitsToNat l * 2 + 1) % 2 = 1 := by omega
            simp only [hdiv, hmod, ih]; rfl
      simpa [xf, hx] using hnb_id x
    have hnot : (evalMaj s b Ds (natToBits n xf.val) != table xf) = false := by
      have := List.find?_eq_none.mp hnone xf (List.mem_finRange xf)
      simpa [Ds, oks, L] using this
    have heq : evalMaj s b Ds (natToBits n xf.val) = table xf := by
      cases h1 : evalMaj s b Ds (natToBits n xf.val) <;> cases h2 : table xf <;> simp_all
    rw [hx_eq] at heq
    have htab : ((List.ofFn table)[bitsToNat x]?).getD false = table xf := by
      simp [xf, hlt]
    rw [htab, ← heq]
    unfold evalMaj majBool
    have hcard_eq :
        ((Finset.univ : Finset (Fin r)).filter fun i => run (decodeCircuit s b (DsFn i)) x = true).card =
        ((Finset.univ : Finset (Fin Ds.length)).filter fun i => run (decodeCircuit s b Ds[i.val]) x = true).card := by
      apply Finset.card_bij (fun i _ => ⟨i.val, by omega⟩)
      · intro i hi; simpa [DsFn] using hi
      · intro i1 _ i2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
        simpa [DsFn] using hj
    dsimp only
    rw [← hcard_eq, hDs_len]
  exact maj_soundness hn (List.ofFn table) DsFn hDs_valid hDs_agree

/-- Deterministic soundness of the full `T`-round algorithm `algEval L_iso`! -/
lemma algEval_no_instance (n s b r M T : ℕ) (hn : 0 < n) (table : Fin (2 ^ n) → Bool)
    (H : Fin T → RoundHash (encLen s b) M)
    (hno : ¬ small n (r * s + 3 * r * ((r + 1) / 2) + 2) (List.ofFn table)) :
    algEval L_iso n s b r M T table H = false := by
  suffices ∀ (m : ℕ) (hm : m ≤ T), (algRunPrefix L_iso n s b r M T table H m hm).1 = false by
    exact this T (le_refl T)
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [algRunPrefix, algStep]
    rw [ih (by omega), Bool.false_or]
    cases hacc : (algRound L_iso n s b r M table (algRunPrefix L_iso n s b r M T table H m (by omega)).2
        (H ⟨m, by omega⟩)).1
    · rfl
    · exfalso
      have hinv := (algRunPrefix_Y_invariants L_iso n s b r M T table H m (by omega)).2.1
      exact hno (algRound_sound n s b r M hn table _ hinv _ hacc)

/-- Helper: if `majBool r bs ≠ target`, at least `(r + 1) / 2` coordinates of `bs` disagree with `target`. -/
lemma majBool_disagree_count (r : ℕ) (bs : Fin r → Bool) (target : Bool) (hne : majBool r bs ≠ target) :
    (r + 1) / 2 ≤ ((Finset.univ : Finset (Fin r)).filter fun i => bs i ≠ target).card := by
  unfold majBool at hne
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r))) (p := fun i => bs i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  cases target
  · -- `target = false`, so `majBool r bs = true`, meaning `(r + 1) / 2 ≤ #{bs i = true}`
    have hmaj : (r + 1) / 2 ≤ ((Finset.univ : Finset (Fin r)).filter fun i => bs i = true).card := by
      simpa using hne
    have hfeq : ((Finset.univ : Finset (Fin r)).filter fun i => bs i ≠ false) =
        ((Finset.univ : Finset (Fin r)).filter fun i => bs i = true) := by
      ext i; cases bs i <;> simp
    rw [hfeq]; exact hmaj
  · -- `target = true`, so `majBool r bs = false`, meaning `#{bs i = true} < (r + 1) / 2`
    have hmaj : ((Finset.univ : Finset (Fin r)).filter fun i => bs i = true).card < (r + 1) / 2 := by
      by_contra hge
      push Not at hge
      exact hne (by simp [hge])
    have hfeq : ((Finset.univ : Finset (Fin r)).filter fun i => bs i ≠ true) =
        ((Finset.univ : Finset (Fin r)).filter fun i => ¬ bs i = true) := rfl
    rw [hfeq]; omega

/-- Numerical helper 1: `8 * (61 / 64) ^ 256 ≤ 1 / 2`. -/
lemma num_bound_lower_tail : (8 : ℚ) * (61 / 64 : ℚ) ^ 256 ≤ 1 / 2 := by
  have h16 : (61 / 64 : ℚ) ^ 16 ≤ 1 / 2 := by norm_num
  have h256 : (61 / 64 : ℚ) ^ 256 = ((61 / 64 : ℚ) ^ 16) ^ 16 := by ring
  rw [h256]
  calc (8 : ℚ) * ((61 / 64 : ℚ) ^ 16) ^ 16
      ≤ 8 * (1 / 2 : ℚ) ^ 16 := by gcongr
    _ ≤ 1 / 2 := by norm_num

/-- Numerical helper 2: `2 ^ (3 * n) * (1 / 24) ^ ((3 * n + 1) / 2) ≤ (1 / 12) ^ n`. -/
lemma num_bound_upper_tail (n : ℕ) :
    (2 : ℚ) ^ (3 * n) * (1 / 24 : ℚ) ^ ((3 * n + 1) / 2) ≤ (1 / 12 : ℚ) ^ n := by
  have hsq : ((2 : ℚ) ^ (3 * n) * (1 / 24 : ℚ) ^ ((3 * n + 1) / 2)) ^ 2 ≤ ((1 / 12 : ℚ) ^ n) ^ 2 := by
    have h2t : 3 * n ≤ 2 * ((3 * n + 1) / 2) := by omega
    have hpow_le : (1 / 24 : ℚ) ^ (2 * ((3 * n + 1) / 2)) ≤ (1 / 24 : ℚ) ^ (3 * n) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h2t
    calc ((2 : ℚ) ^ (3 * n) * (1 / 24 : ℚ) ^ ((3 * n + 1) / 2)) ^ 2
        = (2 : ℚ) ^ (6 * n) * (1 / 24 : ℚ) ^ (2 * ((3 * n + 1) / 2)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (2 : ℚ) ^ (6 * n) * (1 / 24 : ℚ) ^ (3 * n) := by gcongr
      _ = ((64 : ℚ) / 13824) ^ n := by
            have h1 : (2 : ℚ) ^ (6 * n) = (64 : ℚ) ^ n := by rw [pow_mul]; norm_num
            have h2 : (1 / 24 : ℚ) ^ (3 * n) = (1 / 13824 : ℚ) ^ n := by rw [pow_mul]; norm_num
            rw [h1, h2, ← mul_pow]; ring_nf
      _ ≤ ((1 / 144 : ℚ)) ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
      _ = ((1 / 12 : ℚ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  nlinarith [pow_nonneg (show (0 : ℚ) ≤ 2 by norm_num) (3 * n),
    pow_nonneg (show (0 : ℚ) ≤ 1 / 24 by norm_num) ((3 * n + 1) / 2),
    pow_nonneg (show (0 : ℚ) ≤ 1 / 12 by norm_num) n]

/-- Numerical helper 3: `2 * (31 / 32) ^ 32 < 1`. -/
lemma num_bound_shrink : (2 : ℚ) * (31 / 32 : ℚ) ^ 32 < 1 := by
  have h8 : (31 / 32 : ℚ) ^ 8 ≤ 4 / 5 := by norm_num
  have h32 : (31 / 32 : ℚ) ^ 32 = ((31 / 32 : ℚ) ^ 8) ^ 4 := by ring
  rw [h32]
  calc (2 : ℚ) * ((31 / 32 : ℚ) ^ 8) ^ 4
      ≤ 2 * (4 / 5 : ℚ) ^ 4 := by gcongr
    _ < 1 := by norm_num

/-- A round `rh` is **good** for `(table, Y)` if either `algRound` accepts, OR it returns a counterexample `x`
    that shrinks `candSet n s b Y` by strictly more than `1 / 32`! -/
def roundGood (n s b : ℕ) (table : Fin (2 ^ n) → Bool)
    (Y : List (Bool × List Bool × Bool)) (rh : RoundHash (encLen s b) (256 * n)) : Bool :=
  let res := algRound L_iso n s b (3 * n) (256 * n) table Y rh
  res.1 ||
  match res.2 with
  | none => false
  | some x =>
    decide ((candSet n s b Y).card <
      32 * ((candSet n s b Y).filter fun D =>
        run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) ≠ table x).card)

/-- Cylinder-set cardinality lemma for `RoundHash L M` depending on a single level `k`. -/
lemma roundHash_cyl_card (L M : ℕ) (k : Fin (L + 3)) (A : Finset (Fin M → HashElem L))
    [DecidablePred fun rh : RoundHash L M => rh k ∈ A] :
    ((Finset.univ.filter fun rh : RoundHash L M => rh k ∈ A).card : ℚ) *
      (Fintype.card (HashElem L) : ℚ) ^ M =
    (A.card : ℚ) * (Fintype.card (RoundHash L M) : ℚ) := by
  classical
  let Rest := ({ j : Fin (L + 3) // j ≠ k } → Fin M → HashElem L)
  let e : RoundHash L M ≃ (Fin M → HashElem L) × Rest :=
    { toFun := fun rh => (rh k, fun j => rh j.1)
      invFun := fun p => ⟨fun j => if hj : j = k then p.1 else p.2 ⟨j, hj⟩⟩
      left_inv := fun ⟨f⟩ => by
        dsimp only; congr 1; funext j; split_ifs with hj
        · subst hj; rfl
        · rfl
      right_inv := fun ⟨a, g⟩ => by
        apply Prod.ext
        · dsimp only; simp
        · funext j; dsimp only; simp [j.2] }
  have hbij : (Finset.univ.filter fun rh : RoundHash L M => rh k ∈ A).card =
      A.card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    apply Finset.card_bij (fun rh _ => e rh)
    · intro rh hrh; exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hrh).2, Finset.mem_univ _⟩
    · intro r1 _ r2 _ heq; exact e.injective heq
    · intro p hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [e] using (Finset.mem_product.mp hp).1
  have htot : Fintype.card (RoundHash L M) = Fintype.card (HashElem L) ^ M * Fintype.card Rest := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [hbij, htot]; push_cast; ring

/-- Single-round failure probability bound: for any `Y` with nonempty `candSet n s b Y`,
    at most `((L + 4) * (1 / 2)^n)` fraction of `rh : RoundHash L (256 * n)` fail `roundGood`! -/
lemma algRound_bad_prob (n s b : ℕ) (hn : 1 ≤ n)
    (table : Fin (2 ^ n) → Bool)
    (Y : List (Bool × List Bool × Bool)) (hY : ∀ slot ∈ Y, slot.2.1.length = n)
    (hne : (candSet n s b Y).Nonempty) :
    ((Finset.univ.filter fun rh : RoundHash (encLen s b) (256 * n) =>
      roundGood n s b table Y rh = false).card : ℚ) ≤
      (((encLen s b + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) *
        (Fintype.card (RoundHash (encLen s b) (256 * n)) : ℚ) := by
  classical
  let L := encLen s b
  let S := candSet n s b Y
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  have hSle : S.card ≤ 2 ^ L := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  have hkstar_ex : ∃ k : Fin (L + 3), 4 * S.card ≤ 2 ^ k.val ∧ 2 ^ k.val < 8 * S.card := by
    let k0 := Nat.log 2 (4 * S.card)
    by_cases hpow : 4 * S.card = 2 ^ k0
    · have hk0_lt : k0 < L + 3 := by
        have h1 : 2 ^ k0 ≤ 2 ^ (L + 2) := by
          rw [← hpow, pow_add]; simp only [pow_two]; omega
        have h2 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h1
        omega
      refine ⟨⟨k0, hk0_lt⟩, ?_, ?_⟩
      · dsimp; omega
      · dsimp; omega
    · have hgt : 2 ^ k0 < 4 * S.card := lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (Ne.symm hpow)
      have hlt : 4 * S.card < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by omega) (4 * S.card)
      have hk1_lt : k0 + 1 < L + 3 := by
        have h1 : 2 ^ k0 < 2 ^ (L + 2) := by
          have : 4 * S.card ≤ 2 ^ (L + 2) := by rw [pow_add]; simp only [pow_two]; omega
          omega
        have h2 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
        omega
      refine ⟨⟨k0 + 1, hk1_lt⟩, ?_, ?_⟩
      · dsimp; omega
      · dsimp; rw [pow_succ]; omega
  obtain ⟨kstar, hkstar_lo, hkstar_hi⟩ := hkstar_ex
  let G (k : Fin (L + 3)) : Finset (HashElem L) := isoSet L k.val (by omega) S S
  let Bad1 : Finset (RoundHash L (256 * n)) :=
    Finset.univ.filter fun rh =>
      ((Finset.univ : Finset (Fin (256 * n))).filter fun u => rh kstar u ∈ G kstar).card < 3 * n
  let BadX (x : Fin (2 ^ n)) : Finset (Fin L → Bool) :=
    S.filter fun D => run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) ≠ table x
  let Bad2 (k : Fin (L + 3)) (x : Fin (2 ^ n)) : Finset (RoundHash L (256 * n)) :=
    if hkx : kstar.val ≤ k.val ∧ 32 * (BadX x).card ≤ S.card then
      Finset.univ.filter fun rh =>
        3 * n ≤ ((Finset.univ : Finset (Fin (256 * n))).filter fun u => rh k u ∈ G k).card ∧
        (3 * n + 1) / 2 ≤ ((firstRList (G k) (3 * n) (rh k)).filter fun u =>
          rh k u ∈ isoSet L k.val (by omega) S (BadX x)).length
    else ∅
  have hcov : (Finset.univ.filter fun rh : RoundHash L (256 * n) => roundGood n s b table Y rh = false) ⊆
      Bad1 ∪ (Finset.univ : Finset (Fin (L + 3) × Fin (2 ^ n))).biUnion (fun p => Bad2 p.1 p.2) := by
    intro rh hrh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrh
    by_cases h1 : rh ∈ Bad1
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ ?_
      simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h1
      have hok_iff : ∀ (k : Fin (L + 3)) (u : Fin (256 * n)),
          isoUnique L_iso n s b Y (mkRows L (rh k u) k) = true ↔ rh k u ∈ G k :=
        fun k u => isoUnique_L_iso_iff n s b Y hY (rh k u) k
      have hoks_len : ∀ k : Fin (L + 3),
          ((List.finRange (256 * n)).filter fun u => isoUnique L_iso n s b Y (mkRows L (rh k u) k)).length =
            ((Finset.univ : Finset (Fin (256 * n))).filter fun u => rh k u ∈ G k).card := by
        intro k
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (256 * n)).filter _)]
        congr 1; ext u; simp [hok_iff]
      have hhasR_kstar : decide (3 * n ≤ ((List.finRange (256 * n)).filter fun u =>
          isoUnique L_iso n s b Y (mkRows L (rh kstar u) kstar)).length) = true := by
        rw [decide_eq_true_eq, hoks_len]; exact h1
      have hfind_ne : ((List.finRange (L + 3)).reverse.find? fun k =>
          decide (3 * n ≤ ((List.finRange (256 * n)).filter fun u =>
            isoUnique L_iso n s b Y (mkRows L (rh k u) k)).length)) ≠ none := by
        intro hnone
        have := List.find?_eq_none.mp hnone kstar (List.mem_reverse.mpr (List.mem_finRange kstar))
        simp [hhasR_kstar] at this
      cases hfind : ((List.finRange (L + 3)).reverse.find? fun k =>
          decide (3 * n ≤ ((List.finRange (256 * n)).filter fun u =>
            isoUnique L_iso n s b Y (mkRows L (rh k u) k)).length)) with
      | none => exact absurd hfind hfind_ne
      | some kmax =>
        have hkmax_hasR : 3 * n ≤ ((Finset.univ : Finset (Fin (256 * n))).filter fun u => rh kmax u ∈ G kmax).card := by
          have := List.find?_some hfind
          rw [decide_eq_true_eq, hoks_len] at this
          exact this
        have hkmax_ge : kstar.val ≤ kmax.val := by
          by_contra hlt
          push Not at hlt
          have hidx := List.find?_eq_some_iff_getElem.mp hfind
          rcases hidx with ⟨_, i, hi, hget, hbefore⟩
          have hrev_get : ∀ (j : ℕ) (hj : j < (List.finRange (L + 3)).reverse.length),
              ((List.finRange (L + 3)).reverse[j]'hj).val = L + 2 - j := by
            intro j hj
            rw [List.getElem_reverse]
            simp only [List.length_finRange, List.getElem_finRange, Fin.val_cast]
            omega
          have hi_val : kmax.val = L + 2 - i := by
            rw [← hget]; exact hrev_get i hi
          let jstar := L + 2 - kstar.val
          have hjstar_lt : jstar < i := by omega
          have hjstar_len : jstar < (List.finRange (L + 3)).reverse.length := by
            simp only [List.length_reverse, List.length_finRange]; omega
          have hget_jstar : (List.finRange (L + 3)).reverse[jstar]'hjstar_len = kstar := by
            apply Fin.ext
            rw [hrev_get jstar hjstar_len]; omega
          have hfalse := hbefore jstar hjstar_lt
          rw [hget_jstar] at hfalse
          rw [hhasR_kstar] at hfalse
          simp at hfalse
        let Ds_kmax := (((List.finRange (256 * n)).filter fun u =>
            isoUnique L_iso n s b Y (mkRows L (rh kmax u) kmax)).take (3 * n)).map
          fun u => isoSearchMin L_iso n s b Y (mkRows L (rh kmax u) kmax)
        cases hdis : findFirstDisagree n s b table Ds_kmax with
        | none =>
          exfalso
          have hacc : (algRound L_iso n s b (3 * n) (256 * n) table Y rh).1 = true := by
            dsimp only [algRound]
            rw [List.any_eq_true]
            refine ⟨kmax, List.mem_finRange kmax, ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
            exact ⟨by simpa [L] using (hoks_len kmax).symm ▸ hkmax_hasR, hdis⟩
          simp [roundGood, hacc] at hrh
        | some x =>
          have hx_unshrink : 32 * (BadX x).card ≤ S.card := by
            by_contra hgt
            push Not at hgt
            have hcex : (algRound L_iso n s b (3 * n) (256 * n) table Y rh).2 = some x := by
              dsimp only [algRound]
              rw [hfind]; exact hdis
            simp [roundGood, hcex] at hrh
            have hcard_eq :
                ({x_1 ∈ candSet n s b Y | ¬ run (decodeCircuit s b (List.ofFn x_1)) (natToBits n x.val) = table x} : Finset _).card =
                (BadX x).card := by
              congr 1
            rw [hcard_eq] at hrh
            dsimp only [S] at hgt
            omega
          have hdis_x : evalMaj s b Ds_kmax (natToBits n x.val) ≠ table x := by
            have := List.find?_some hdis
            intro heq; simp [heq] at this
          have hlist_eq : ((List.finRange (256 * n)).filter fun u =>
              isoUnique L_iso n s b Y (mkRows L (rh kmax u) kmax)).take (3 * n) =
              firstRList (G kmax) (3 * n) (rh kmax) := by
            unfold firstRList
            congr 2; funext u
            by_cases hu : rh kmax u ∈ G kmax
            · rw [(hok_iff kmax u).mpr hu, decide_eq_true hu]
            · have hne' : isoUnique L_iso n s b Y (mkRows L (rh kmax u) kmax) = false := by
                cases hv : isoUnique L_iso n s b Y (mkRows L (rh kmax u) kmax)
                · rfl
                · exact absurd ((hok_iff kmax u).mp hv) hu
              rw [hne', decide_eq_false hu]
          have hDs_len : Ds_kmax.length = 3 * n := by
            simp only [Ds_kmax, List.length_map, hlist_eq]
            exact firstRList_length (G kmax) (3 * n) (rh kmax) hkmax_hasR
          have hcnt_bad := majBool_disagree_count Ds_kmax.length
            (fun i => run (decodeCircuit s b Ds_kmax[i.val]) (natToBits n x.val)) (table x) hdis_x
          have hfilt_eq :
              ((Finset.univ : Finset (Fin Ds_kmax.length)).filter fun i =>
                run (decodeCircuit s b Ds_kmax[i.val]) (natToBits n x.val) ≠ table x).card =
              ((firstRList (G kmax) (3 * n) (rh kmax)).filter fun u =>
                rh kmax u ∈ isoSet L kmax.val (by omega) S (BadX x)).length := by
            let fl := firstRList (G kmax) (3 * n) (rh kmax)
            have hfl_len : fl.length = Ds_kmax.length := by
              dsimp only [fl, Ds_kmax]
              rw [List.length_map, hlist_eq]
            have hfl_nodup : fl.Nodup := firstRList_nodup (G kmax) (3 * n) (rh kmax)
            rw [← List.toFinset_card_of_nodup (hfl_nodup.filter _)]
            apply Finset.card_bij (fun i _ => fl[i.val]'(by omega))
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hu : fl[i.val]'(by omega) ∈ fl := List.getElem_mem (by omega)
              have huG : rh kmax (fl[i.val]'(by omega)) ∈ G kmax := firstRList_mem_G (G kmax) (3 * n) (rh kmax) hu
              have huUniq : isoUnique L_iso n s b Y (mkRows L (rh kmax (fl[i.val]'(by omega))) kmax) = true :=
                (hok_iff kmax _).mpr huG
              obtain ⟨D0, hD0S, hD0ev, hD0min⟩ :=
                isoUnique_L_iso_searchMin n s b Y hY (rh kmax (fl[i.val]'(by omega))) kmax huUniq
              have hgetD : Ds_kmax[i.val] = List.ofFn D0 := by
                simp only [Ds_kmax, List.getElem_map, hlist_eq]
                exact hD0min
              rw [hgetD] at hi
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
              refine ⟨hu, ?_⟩
              simp only [isoSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨D0, Finset.mem_filter.mpr ⟨hD0S, hi⟩, hD0ev⟩
            · intro i1 _ i2 _ heq
              exact Fin.ext ((List.Nodup.getElem_inj_iff hfl_nodup).mp heq)
            · intro u hu
              simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hu.1
              refine ⟨⟨idx, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have huG : rh kmax (fl[idx]'hidx) ∈ G kmax := firstRList_mem_G (G kmax) (3 * n) (rh kmax) hu.1
              have huUniq : isoUnique L_iso n s b Y (mkRows L (rh kmax (fl[idx]'hidx)) kmax) = true :=
                (hok_iff kmax _).mpr huG
              obtain ⟨D0, hD0S, hD0ev, hD0min⟩ :=
                isoUnique_L_iso_searchMin n s b Y hY (rh kmax (fl[idx]'hidx)) kmax huUniq
              have hgetD : Ds_kmax[idx]'(by omega) = List.ofFn D0 := by
                simp only [Ds_kmax, List.getElem_map, hlist_eq]
                exact hD0min
              rw [hgetD]
              simp only [isoSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rcases hu.2 with ⟨D1, hD1B, hD1ev⟩
              have hD1S := (Finset.mem_filter.mp hD1B).1
              have hD1dis := (Finset.mem_filter.mp hD1B).2
              have hEq : D1 = D0 := hD0ev.2 D1 hD1S hD1ev.1
              exact hEq ▸ hD1dis
          rw [hfilt_eq, hDs_len] at hcnt_bad
          refine Finset.mem_biUnion.mpr ⟨(kmax, x), Finset.mem_univ _, ?_⟩
          dsimp only [Bad2]
          rw [dif_pos ⟨hkmax_ge, hx_unshrink⟩]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hkmax_hasR, hcnt_bad⟩
  have hHpos : (0 : ℚ) < (Fintype.card (HashElem L) : ℚ) ^ (256 * n) := by positivity
  have hBad1 : (Bad1.card : ℚ) ≤ (1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
    let A1 : Finset (Fin (256 * n) → HashElem L) :=
      Finset.univ.filter fun ω =>
        ((Finset.univ : Finset (Fin (256 * n))).filter fun u => ω u ∈ G kstar).card < 3 * n
    have hG_lo : (3 / 32 : ℚ) * (Fintype.card (HashElem L) : ℚ) ≤ ((G kstar).card : ℚ) := by
      have h1 := isoSet_card_lower L kstar.val (by omega) S hkstar_lo
      have h1q : (3 : ℚ) * (S.card : ℚ) * (Fintype.card (HashElem L) : ℚ) ≤
          4 * ((G kstar).card : ℚ) * (2 ^ kstar.val : ℚ) := by exact_mod_cast h1
      have h2q : (2 ^ kstar.val : ℚ) ≤ 8 * (S.card : ℚ) := by exact_mod_cast le_of_lt hkstar_hi
      have hSq : (0 : ℚ) < (S.card : ℚ) := by positivity
      have h3q : 4 * ((G kstar).card : ℚ) * (2 ^ kstar.val : ℚ) ≤
          4 * ((G kstar).card : ℚ) * (8 * (S.card : ℚ)) := by gcongr
      nlinarith
    have hbt := binom_lower_tail (256 * n) (3 * n) (G kstar) (3 / 32) hG_lo
    have hpow : (2 : ℚ) ^ (3 * n) * (1 - (3 / 32 : ℚ) / 2) ^ (256 * n) ≤ (1 / 2 : ℚ) ^ n := by
      have heq : (2 : ℚ) ^ (3 * n) * (1 - (3 / 32 : ℚ) / 2) ^ (256 * n) =
          ((8 : ℚ) * (61 / 64 : ℚ) ^ 256) ^ n := by
        rw [mul_pow, ← pow_mul]
        have h23 : (2 : ℚ) ^ (3 * n) = (8 : ℚ) ^ n := by rw [pow_mul]; norm_num
        have h61 : (1 - (3 / 32 : ℚ) / 2) = 61 / 64 := by norm_num
        rw [h23, h61]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) num_bound_lower_tail n
    have hA1 : (A1.card : ℚ) ≤ (1 / 2 : ℚ) ^ n * (Fintype.card (HashElem L) : ℚ) ^ (256 * n) :=
      le_trans hbt (mul_le_mul_of_nonneg_right hpow (by positivity))
    have hBad1_eq : Bad1 = Finset.univ.filter fun rh : RoundHash L (256 * n) => rh kstar ∈ A1 := by
      ext rh; simp [Bad1, A1]
    have hcyl := roundHash_cyl_card L (256 * n) kstar A1
    rw [← hBad1_eq] at hcyl
    have hmul : (Bad1.card : ℚ) * (Fintype.card (HashElem L) : ℚ) ^ (256 * n) ≤
        ((1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ)) *
          (Fintype.card (HashElem L) : ℚ) ^ (256 * n) := by
      calc (Bad1.card : ℚ) * (Fintype.card (HashElem L) : ℚ) ^ (256 * n)
          = (A1.card : ℚ) * (Fintype.card (RoundHash L (256 * n)) : ℚ) := hcyl
        _ ≤ ((1 / 2 : ℚ) ^ n * (Fintype.card (HashElem L) : ℚ) ^ (256 * n)) *
              (Fintype.card (RoundHash L (256 * n)) : ℚ) := by gcongr
        _ = ((1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ)) *
              (Fintype.card (HashElem L) : ℚ) ^ (256 * n) := by ring
    exact le_of_mul_le_mul_right hmul hHpos
  have hBad2 : ∀ (k : Fin (L + 3)) (x : Fin (2 ^ n)),
      ((Bad2 k x).card : ℚ) ≤ (1 / 12 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
    intro k x
    by_cases hkx : kstar.val ≤ k.val ∧ 32 * (BadX x).card ≤ S.card
    · simp only [Bad2, dif_pos hkx]
      let Bk := isoSet L k.val (by omega) S (BadX x)
      have hBG : Bk ⊆ G k := by
        intro h hh
        simp only [Bk, G, isoSet, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        rcases hh with ⟨D, hDB, hDev⟩
        exact ⟨D, (Finset.mem_filter.mp hDB).1, hDev⟩
      have h4Sk : 4 * S.card ≤ 2 ^ k.val :=
        le_trans hkstar_lo (Nat.pow_le_pow_right (by omega) hkx.1)
      have hratio : (Bk.card : ℚ) ≤ (1 / 24 : ℚ) * ((G k).card : ℚ) := by
        have hr1 := isoSet_bad_ratio L k.val (by omega) S (BadX x) (Finset.filter_subset _ _) h4Sk
        have hr1q : (3 : ℚ) * (S.card : ℚ) * (Bk.card : ℚ) ≤
            4 * ((BadX x).card : ℚ) * ((G k).card : ℚ) := by exact_mod_cast hr1
        have h32q : 32 * ((BadX x).card : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hkx.2
        have hSq : (0 : ℚ) < (S.card : ℚ) := by positivity
        nlinarith
      let A2 : Finset (Fin (256 * n) → HashElem L) :=
        Finset.univ.filter fun ω =>
          3 * n ≤ ((Finset.univ : Finset (Fin (256 * n))).filter fun u => ω u ∈ G k).card ∧
          (3 * n + 1) / 2 ≤ ((firstRList (G k) (3 * n) ω).filter fun u => ω u ∈ Bk).length
      have hfr := firstR_bad_bound (M := 256 * n) (G k) Bk hBG (3 * n) ((3 * n + 1) / 2)
        (by omega) (1 / 24) (by norm_num) hratio
      have hA2 : (A2.card : ℚ) ≤ (1 / 12 : ℚ) ^ n * (Fintype.card (HashElem L) : ℚ) ^ (256 * n) :=
        le_trans hfr (mul_le_mul_of_nonneg_right (num_bound_upper_tail n) (by positivity))
      have hcyl := roundHash_cyl_card L (256 * n) k A2
      have hEq2 : (Finset.univ.filter fun rh : RoundHash L (256 * n) =>
          3 * n ≤ ((Finset.univ : Finset (Fin (256 * n))).filter fun u => rh k u ∈ G k).card ∧
          (3 * n + 1) / 2 ≤ ((firstRList (G k) (3 * n) (rh k)).filter fun u => rh k u ∈ Bk).length) =
          (Finset.univ.filter fun rh : RoundHash L (256 * n) => rh k ∈ A2) := by
        ext rh; simp [A2]
      rw [hEq2]
      have hmul : ((Finset.univ.filter fun rh : RoundHash L (256 * n) => rh k ∈ A2).card : ℚ) *
            (Fintype.card (HashElem L) : ℚ) ^ (256 * n) ≤
          ((1 / 12 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ)) *
            (Fintype.card (HashElem L) : ℚ) ^ (256 * n) := by
        rw [hcyl]
        calc (A2.card : ℚ) * (Fintype.card (RoundHash L (256 * n)) : ℚ)
            ≤ ((1 / 12 : ℚ) ^ n * (Fintype.card (HashElem L) : ℚ) ^ (256 * n)) *
                (Fintype.card (RoundHash L (256 * n)) : ℚ) := by gcongr
          _ = ((1 / 12 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ)) *
                (Fintype.card (HashElem L) : ℚ) ^ (256 * n) := by ring
      exact le_of_mul_le_mul_right hmul hHpos
    · simp only [Bad2, dif_neg hkx, Finset.card_empty, Nat.cast_zero]
      positivity
  have htot_le : ((Finset.univ.filter fun rh : RoundHash L (256 * n) =>
      roundGood n s b table Y rh = false).card : ℚ) ≤
      (Bad1.card : ℚ) + ∑ p : Fin (L + 3) × Fin (2 ^ n), ((Bad2 p.1 p.2).card : ℚ) := by
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le Bad1
      ((Finset.univ : Finset (Fin (L + 3) × Fin (2 ^ n))).biUnion fun p => Bad2 p.1 p.2)
    have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (L + 3) × Fin (2 ^ n))))
      (t := fun p => Bad2 p.1 p.2)
    exact_mod_cast le_trans h1 (le_trans h2 (Nat.add_le_add_left h3 _))
  have hsum2 : (∑ p : Fin (L + 3) × Fin (2 ^ n), ((Bad2 p.1 p.2).card : ℚ)) ≤
      ((L + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
    calc (∑ p : Fin (L + 3) × Fin (2 ^ n), ((Bad2 p.1 p.2).card : ℚ))
        ≤ ∑ _p : Fin (L + 3) × Fin (2 ^ n),
            ((1 / 12 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ)) :=
          Finset.sum_le_sum fun p _ => hBad2 p.1 p.2
      _ = ((L + 3 : ℕ) : ℚ) * ((2 : ℚ) ^ n * (1 / 12 : ℚ) ^ n) *
            (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ ((L + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
          have h212 : (2 : ℚ) ^ n * (1 / 12 : ℚ) ^ n ≤ (1 / 2 : ℚ) ^ n := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by norm_num) n
          gcongr
  calc ((Finset.univ.filter fun rh : RoundHash L (256 * n) =>
          roundGood n s b table Y rh = false).card : ℚ)
      ≤ (Bad1.card : ℚ) + ∑ p : Fin (L + 3) × Fin (2 ^ n), ((Bad2 p.1 p.2).card : ℚ) := htot_le
    _ ≤ (1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) +
        ((L + 3 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n * (Fintype.card (RoundHash L (256 * n)) : ℚ) :=
        add_le_add hBad1 hsum2
    _ = (((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card (RoundHash L (256 * n)) : ℚ) := by
        push_cast; ring

/-- Full `T = 32 * L` round completeness bound: for any YES-instance `table` (`small n s (List.ofFn table)`)
    with `n + s < 2^b`, `1 ≤ n`, `1 ≤ L`, and `64 * L * (L + 4) ≤ 2^n`,
    at most `1/2` of all `H : Fin (32 * L) → RoundHash L (256 * n)` fail to accept `table`! -/
lemma algEval_yes_prob (n s b : ℕ) (hn : 1 ≤ n) (hLpos : 1 ≤ encLen s b)
    (hnb : n + s < 2 ^ b) (hgap : 64 * encLen s b * (encLen s b + 4) ≤ 2 ^ n)
    (table : Fin (2 ^ n) → Bool) (hyes : small n s (List.ofFn table)) :
    ((Finset.univ.filter fun H : Fin (32 * encLen s b) → RoundHash (encLen s b) (256 * n) =>
      algEval L_iso n s b (3 * n) (256 * n) (32 * encLen s b) table H = false).card : ℚ) ≤
      (1 / 2 : ℚ) * (Fintype.card (Fin (32 * encLen s b) → RoundHash (encLen s b) (256 * n)) : ℚ) := by
  classical
  let L := encLen s b
  let T := 32 * L
  let RH := RoundHash L (256 * n)
  obtain ⟨cStar, hcStarV, hcStarS, hcStarRun⟩ := hyes
  let encStar := encodeCircuit s b cStar
  have hencLen : encStar.length = L := encodeCircuit_length hcStarS
  have hencSpec := encodeCircuit_valid_and_run (by omega : 0 < n) hcStarV hcStarS (le_of_lt hnb)
  let DStar : Fin L → Bool := fun i => encStar[i.val]'(by omega)
  have hDStar_ofFn : List.ofFn DStar = encStar := by
    apply List.ext_getElem (by simp [hencLen])
    intro i hi _; simp [DStar]
  have hDStar_mem : ∀ (H : Fin T → RH) (m : ℕ) (hm : m ≤ T),
      DStar ∈ candSet n s b (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m hm).2 := by
    intro H m hm
    have hinv := algRunPrefix_Y_invariants L_iso n s b (3 * n) (256 * n) T table H m hm
    simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, hDStar_ofFn]
    refine ⟨hencSpec.1, ?_⟩
    rw [List.all_eq_true]
    intro slot hslot
    cases hact : slot.1
    · simp
    · simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      obtain ⟨x, hx1, hx2⟩ := hinv.2.2 slot hslot hact
      refine ⟨hinv.2.1 slot hslot, ?_⟩
      rw [hx1, hx2, hencSpec.2 (natToBits n x.val) (natToBits_length n x.val),
        hcStarRun (natToBits n x.val) (natToBits_length n x.val),
        bitsToNat_natToBits n x.val x.isLt]
      simp [x.isLt]
  have hfail_ex : ∀ H : Fin T → RH,
      algEval L_iso n s b (3 * n) (256 * n) T table H = false →
      ∃ t : Fin T, roundGood n s b table
        (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H t.val (le_of_lt t.isLt)).2 (H t) = false := by
    intro H hfalse
    by_contra hall
    push Not at hall
    have hall_true : ∀ t : Fin T, roundGood n s b table
        (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H t.val (le_of_lt t.isLt)).2 (H t) = true := by
      intro t
      cases hv : roundGood n s b table
          (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H t.val (le_of_lt t.isLt)).2 (H t)
      · exact absurd hv (hall t)
      · rfl
    have hshrink : ∀ (m : ℕ) (hm : m ≤ T),
        (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m hm).1 = false →
        ((candSet n s b (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m hm).2).card : ℚ) ≤
          (31 / 32 : ℚ) ^ m * (2 : ℚ) ^ L := by
      intro m
      induction m with
      | zero =>
        intro _ _
        simp only [pow_zero, one_mul]
        have hle := Finset.card_le_univ (candSet n s b (initY n T))
        have h2 : (Fintype.card (Fin L → Bool) : ℚ) = (2 : ℚ) ^ L := by
          simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← h2]; exact_mod_cast hle
      | succ m ih =>
        intro hm hfm1
        have hfm : (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).1 = false := by
          dsimp only [algRunPrefix, algStep] at hfm1
          cases h1 : (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).1
          · rfl
          · simp [h1] at hfm1
        have hacc_f : (algRound L_iso n s b (3 * n) (256 * n) table
            (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).2 (H ⟨m, by omega⟩)).1 = false := by
          dsimp only [algRunPrefix, algStep] at hfm1
          rw [hfm, Bool.false_or] at hfm1; exact hfm1
        have hgood := hall_true ⟨m, by omega⟩
        simp only [roundGood, hacc_f, Bool.false_or] at hgood
        cases hx_eq : (algRound L_iso n s b (3 * n) (256 * n) table
            (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).2 (H ⟨m, by omega⟩)).2 with
        | none => simp [hx_eq] at hgood
        | some x =>
          have hx_shrink : (candSet n s b (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).2).card <
              32 * ((candSet n s b (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).2).filter fun D =>
                run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) ≠ table x).card := by
            simpa [hx_eq] using hgood
          let Ym := (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H m (by omega)).2
          let Ym1 := (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H (m + 1) hm).2
          have hYm_len : Ym.length = T := (algRunPrefix_Y_invariants L_iso n s b (3 * n) (256 * n) T table H m (by omega)).1
          have hslot_inactive : ∀ (j : ℕ) (hj : j ≤ m) (k : ℕ) (hk1 : j ≤ k) (hk2 : k < T),
              ((algRunPrefix L_iso n s b (3 * n) (256 * n) T table H j (by omega)).2[k]?).map Prod.fst = some false := by
            intro j
            induction j with
            | zero =>
              intro _ k _ hk2
              simp [algRunPrefix, initY, hk2]
            | succ j ihj =>
              intro hj k hk1 hk2
              dsimp only [algRunPrefix, algStep]
              rw [List.getElem?_set_ne (by omega : j ≠ k)]
              exact ihj (by omega) k (by omega) hk2
          have hsub : candSet n s b Ym1 ⊆
              (candSet n s b Ym).filter fun D => run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) = table x := by
            intro D hD
            simp only [candSet, Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true] at hD ⊢
            refine ⟨⟨hD.1, fun slot hslot => ?_⟩, ?_⟩
            · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hslot
              by_cases him : idx = m
              · subst idx
                have hfa := hslot_inactive m (le_refl m) m (le_refl m) (by omega)
                rw [List.getElem?_eq_getElem hidx] at hfa
                simp only [Option.map_some, Option.some.injEq] at hfa
                simp [hfa]
              · have hmem1 : Ym[idx] ∈ Ym1 := by
                  have hlt1 : idx < Ym1.length := by
                    simp only [Ym1, algRunPrefix, algStep, List.length_set]; exact hidx
                  have hget1 : Ym1[idx]'hlt1 = Ym[idx]'hidx := by
                    simp only [Ym1, algRunPrefix, algStep]
                    exact List.getElem_set_ne (Ne.symm him) hlt1
                  rw [← hget1]; exact List.getElem_mem hlt1
                exact hD.2 _ hmem1
            · -- Slot `m` of `Ym1` is `(true, natToBits n x.val, table x)`!
              have hm_lt1 : m < Ym1.length := by
                dsimp only [Ym1, algRunPrefix, algStep]
                rw [List.length_set]
                change m < Ym.length
                omega
              have hget_m : Ym1[m]'hm_lt1 = (true, natToBits n x.val, table x) := by
                simp only [Ym1, algRunPrefix, algStep, List.getElem_set_self, hx_eq, Option.isSome_some,
                  Option.getD_some]
              have hspec := hD.2 _ (hget_m ▸ List.getElem_mem hm_lt1)
              simp only [natToBits_length, decide_true, Bool.not_true, Bool.false_or, Bool.true_and,
                beq_iff_eq] at hspec
              exact hspec
          have hcard_le : (candSet n s b Ym1).card * 32 ≤ 31 * (candSet n s b Ym).card := by
            have h1 := Finset.card_le_card hsub
            have hpart := Finset.card_filter_add_card_filter_not (s := candSet n s b Ym)
              (p := fun D => run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) = table x)
            have hneq : ((candSet n s b Ym).filter fun D =>
                ¬ run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) = table x) =
                ((candSet n s b Ym).filter fun D =>
                  run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) ≠ table x) := rfl
            rw [hneq] at hpart
            change (candSet n s b Ym).card < 32 * ((candSet n s b Ym).filter fun D =>
              run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val) ≠ table x).card at hx_shrink
            omega
          have hcard_q : ((candSet n s b Ym1).card : ℚ) ≤ (31 / 32 : ℚ) * ((candSet n s b Ym).card : ℚ) := by
            have hq : ((candSet n s b Ym1).card : ℚ) * 32 ≤ 31 * ((candSet n s b Ym).card : ℚ) := by
              exact_mod_cast hcard_le
            linarith
          have hih := ih (by omega) hfm
          calc ((candSet n s b Ym1).card : ℚ)
              ≤ (31 / 32 : ℚ) * ((candSet n s b Ym).card : ℚ) := hcard_q
            _ ≤ (31 / 32 : ℚ) * ((31 / 32 : ℚ) ^ m * (2 : ℚ) ^ L) := by gcongr
            _ = (31 / 32 : ℚ) ^ (m + 1) * (2 : ℚ) ^ L := by rw [pow_succ]; ring
    have hT_le := hshrink T (le_refl T) hfalse
    have hD_pos : (1 : ℚ) ≤ ((candSet n s b (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H T (le_refl T)).2).card : ℚ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨DStar, hDStar_mem H T (le_refl T)⟩
    have hlt1 : (31 / 32 : ℚ) ^ T * (2 : ℚ) ^ L < 1 := by
      have heq : (31 / 32 : ℚ) ^ T * (2 : ℚ) ^ L = ((2 : ℚ) * (31 / 32 : ℚ) ^ 32) ^ L := by
        simp only [T]; rw [mul_pow, ← pow_mul, mul_comm 32 L, mul_comm ((2 : ℚ) ^ L)]
      rw [heq]
      exact pow_lt_one₀ (by positivity) num_bound_shrink (by omega)
    linarith
  have hprefix_indep : ∀ (t : Fin T) (H1 H2 : Fin T → RH),
      (∀ j : Fin T, j.val < t.val → H1 j = H2 j) →
      algRunPrefix L_iso n s b (3 * n) (256 * n) T table H1 t.val (le_of_lt t.isLt) =
      algRunPrefix L_iso n s b (3 * n) (256 * n) T table H2 t.val (le_of_lt t.isLt) := by
    intro t H1 H2 hEq
    suffices ∀ (m : ℕ) (hm : m ≤ t.val),
        algRunPrefix L_iso n s b (3 * n) (256 * n) T table H1 m (by omega) =
        algRunPrefix L_iso n s b (3 * n) (256 * n) T table H2 m (by omega) by
      exact this t.val (le_refl _)
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      simp only [algRunPrefix]
      rw [ih (by omega), hEq ⟨m, by omega⟩ (by dsimp; omega)]
  let BadAt (t : Fin T) : Finset (Fin T → RH) :=
    Finset.univ.filter fun H =>
      roundGood n s b table
        (algRunPrefix L_iso n s b (3 * n) (256 * n) T table H t.val (le_of_lt t.isLt)).2 (H t) = false
  have hBadAt_bound : ∀ t : Fin T,
      ((BadAt t).card : ℚ) ≤ (((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card (Fin T → RH) : ℚ) := by
    intro t
    let Rest := ({ j : Fin T // j ≠ t } → RH)
    let mkH (g : Rest) (rh : RH) : Fin T → RH := fun j => if hj : j = t then rh else g ⟨j, hj⟩
    let Fiber (g : Rest) : Finset RH := Finset.univ.filter fun rh => mkH g rh ∈ BadAt t
    have hcard_sum : (BadAt t).card = ∑ g : Rest, (Fiber g).card := by
      rw [← Finset.card_sigma]
      apply Finset.card_bij (fun H _ => ⟨fun j => H j.1, H t⟩)
      · intro H hH
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hEqH : mkH (fun j => H j.1) (H t) = H := by
          funext j; dsimp only [mkH]; split_ifs with hj
          · subst hj; rfl
          · rfl
        rwa [hEqH]
      · intro H1 _ H2 _ heq
        have h1 : (fun j : {j : Fin T // j ≠ t} => H1 j.1) = (fun j => H2 j.1) :=
          congrArg Sigma.fst heq
        have h2 : H1 t = H2 t := by simpa using congrArg Sigma.snd heq
        funext j
        by_cases hj : j = t
        · subst hj; exact h2
        · exact congrFun h1 ⟨j, hj⟩
      · intro ⟨g, rh⟩ hgrh
        have hmem := (Finset.mem_filter.mp (Finset.mem_sigma.mp hgrh).2).2
        refine ⟨mkH g rh, hmem, ?_⟩
        apply Sigma.ext
        · funext j; simp [mkH, j.2]
        · simp [mkH]
    have hfiber_le : ∀ g : Rest,
        ((Fiber g).card : ℚ) ≤ (((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card RH : ℚ) := by
      intro g
      let rh0 : RH := ⟨fun _ _ => (fun _ _ => false, fun _ => false)⟩
      let Yg := (algRunPrefix L_iso n s b (3 * n) (256 * n) T table (mkH g rh0) t.val (le_of_lt t.isLt)).2
      have hFg_eq : Fiber g = Finset.univ.filter fun rh : RH => roundGood n s b table Yg rh = false := by
        ext rh
        simp only [Fiber, BadAt, Finset.mem_filter, Finset.mem_univ, true_and]
        have hind := hprefix_indep t (mkH g rh) (mkH g rh0) (fun j hj => by
          have hne : j ≠ t := fun h => by subst h; omega
          simp [mkH, hne])
        have hmt : mkH g rh t = rh := by simp [mkH]
        rw [hind, hmt]
      rw [hFg_eq]
      exact algRound_bad_prob n s b hn table Yg
        (algRunPrefix_Y_invariants L_iso n s b (3 * n) (256 * n) T table (mkH g rh0) t.val (le_of_lt t.isLt)).2.1
        ⟨DStar, hDStar_mem (mkH g rh0) t.val (le_of_lt t.isLt)⟩
    have htot_eq : Fintype.card (Fin T → RH) = Fintype.card Rest * Fintype.card RH := by
      have hbij : Fintype.card (Fin T → RH) = Fintype.card (Rest × RH) := by
        apply Fintype.card_congr
        exact
          { toFun := fun H => (fun j => H j.1, H t)
            invFun := fun p => mkH p.1 p.2
            left_inv := fun H => by funext j; dsimp only [mkH]; split_ifs with hj <;> [subst hj; skip] <;> rfl
            right_inv := fun ⟨g, rh⟩ => by
              apply Prod.ext
              · funext j; simp [mkH, j.2]
              · dsimp only; simp [mkH] }
      rw [hbij, Fintype.card_prod]
    calc ((BadAt t).card : ℚ)
        = ∑ g : Rest, ((Fiber g).card : ℚ) := by exact_mod_cast hcard_sum
      _ ≤ ∑ _g : Rest, ((((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card RH : ℚ)) :=
          Finset.sum_le_sum fun g _ => hfiber_le g
      _ = (((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card (Fin T → RH) : ℚ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htot_eq]
          push_cast; ring
  have hcov_T : (Finset.univ.filter fun H : Fin T → RH =>
      algEval L_iso n s b (3 * n) (256 * n) T table H = false) ⊆
      Finset.univ.biUnion BadAt := by
    intro H hH
    obtain ⟨t, ht⟩ := hfail_ex H (Finset.mem_filter.mp hH).2
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ H, ht⟩⟩
  have hsum_T : ((Finset.univ.filter fun H : Fin T → RH =>
      algEval L_iso n s b (3 * n) (256 * n) T table H = false).card : ℚ) ≤
      ∑ t : Fin T, ((BadAt t).card : ℚ) := by
    exact_mod_cast le_trans (Finset.card_le_card hcov_T) Finset.card_biUnion_le
  calc ((Finset.univ.filter fun H : Fin T → RH =>
        algEval L_iso n s b (3 * n) (256 * n) T table H = false).card : ℚ)
      ≤ ∑ t : Fin T, ((BadAt t).card : ℚ) := hsum_T
    _ ≤ ∑ _t : Fin T, ((((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card (Fin T → RH) : ℚ)) :=
        Finset.sum_le_sum fun t _ => hBadAt_bound t
    _ = ((T : ℚ) * ((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n) * (Fintype.card (Fin T → RH) : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ (1 / 2 : ℚ) * (Fintype.card (Fin T → RH) : ℚ) := by
        have hgap_q : (T : ℚ) * ((L + 4 : ℕ) : ℚ) * (1 / 2 : ℚ) ^ n ≤ 1 / 2 := by
          have h1 : (64 * L * (L + 4) : ℚ) ≤ (2 : ℚ) ^ n := by exact_mod_cast hgap
          have h2 : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
          have h3 : (1 / 2 : ℚ) ^ n = 1 / (2 : ℚ) ^ n := by rw [one_div, inv_pow, one_div]
          rw [h3, show (T : ℚ) = 32 * (L : ℚ) by simp [T], show ((L + 4 : ℕ) : ℚ) = (L : ℚ) + 4 by push_cast; rfl]
          rw [mul_one_div, div_le_iff₀ h2]
          linarith
        gcongr

/-- **Main Probabilistic Theorem (`exists_good_hashes`)**:
    There exists a hardwired tuple `Hs : Fin (2 * L) → Fin (32 * L) → RoundHash L (256 * n)` such that:
    - For EVERY YES-instance `table` (`small n s table`), `∃ j, algEval L_iso ... table (Hs j) = true`, AND
    - For EVERY NO-instance `table` (`¬ small n (3*n*s + 9*n*((3*n+1)/2) + 2) table`), `∀ j, algEval L_iso ... table (Hs j) = false`! -/
theorem exists_good_hashes (n s b : ℕ) (hn : 1 ≤ n) (hLpos : 1 ≤ encLen s b)
    (hnb : n + s < 2 ^ b) (hgap : 64 * encLen s b * (encLen s b + 4) ≤ 2 ^ n) :
    ∃ Hs : Fin (2 * encLen s b) → Fin (32 * encLen s b) → RoundHash (encLen s b) (256 * n),
      (∀ table : Fin (2 ^ n) → Bool, small n s (List.ofFn table) →
        ∃ j : Fin (2 * encLen s b),
          algEval L_iso n s b (3 * n) (256 * n) (32 * encLen s b) table (Hs j) = true) ∧
      (∀ table : Fin (2 ^ n) → Bool,
        ¬ small n (3 * n * s + 3 * (3 * n) * ((3 * n + 1) / 2) + 2) (List.ofFn table) →
        ∀ j : Fin (2 * encLen s b),
          algEval L_iso n s b (3 * n) (256 * n) (32 * encLen s b) table (Hs j) = false) := by
  classical
  let L := encLen s b
  let T := 32 * L
  let K := 2 * L
  let Copy := Fin T → RoundHash L (256 * n)
  let YesTables : Finset (Fin (2 ^ n) → Bool) :=
    Finset.univ.filter fun table => small n s (List.ofFn table)
  have hYes_card : YesTables.card ≤ 2 ^ L := by
    let decFn : (Fin L → Bool) → (Fin (2 ^ n) → Bool) :=
      fun D x => run (decodeCircuit s b (List.ofFn D)) (natToBits n x.val)
    have hsub : YesTables ⊆ Finset.univ.image decFn := by
      intro table htab
      obtain ⟨c, hcV, hcS, hcRun⟩ := (Finset.mem_filter.mp htab).2
      let enc := encodeCircuit s b c
      have hencL : enc.length = L := encodeCircuit_length hcS
      have hencS := encodeCircuit_valid_and_run (by omega : 0 < n) hcV hcS (le_of_lt hnb)
      let D : Fin L → Bool := fun i => enc[i.val]'(by omega)
      have hof : List.ofFn D = enc := by
        apply List.ext_getElem (by simp [hencL])
        intro i hi _; simp [D]
      refine Finset.mem_image.mpr ⟨D, Finset.mem_univ D, ?_⟩
      funext x
      simp only [decFn, hof]
      rw [hencS.2 (natToBits n x.val) (natToBits_length n x.val),
        hcRun (natToBits n x.val) (natToBits_length n x.val),
        bitsToNat_natToBits n x.val x.isLt]
      simp [x.isLt]
    calc YesTables.card
        ≤ (Finset.univ.image decFn).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin L → Bool)).card := Finset.card_image_le
      _ = 2 ^ L := by simp [Fintype.card_bool, Fintype.card_fin]
  let FailTable (table : Fin (2 ^ n) → Bool) : Finset (Fin K → Copy) :=
    Finset.univ.filter fun Hs =>
      ∀ j : Fin K, algEval L_iso n s b (3 * n) (256 * n) T table (Hs j) = false
  have hFailTable_card : ∀ table ∈ YesTables,
      ((FailTable table).card : ℚ) ≤ (1 / 2 : ℚ) ^ K * (Fintype.card (Fin K → Copy) : ℚ) := by
    intro table htab
    let FailOne : Finset Copy :=
      Finset.univ.filter fun H => algEval L_iso n s b (3 * n) (256 * n) T table H = false
    have hpi : FailTable table = Fintype.piFinset (fun _ : Fin K => FailOne) := by
      ext Hs; simp [FailTable, FailOne, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hone := algEval_yes_prob n s b hn hLpos hnb hgap table (Finset.mem_filter.mp htab).2
    have htot : (Fintype.card (Fin K → Copy) : ℚ) = (Fintype.card Copy : ℚ) ^ K := by
      simp [Fintype.card_fun, Fintype.card_fin]
    rw [htot]
    calc ((FailOne.card ^ K : ℕ) : ℚ)
        = (FailOne.card : ℚ) ^ K := by push_cast; rfl
      _ ≤ ((1 / 2 : ℚ) * (Fintype.card Copy : ℚ)) ^ K := pow_le_pow_left₀ (by positivity) hone K
      _ = (1 / 2 : ℚ) ^ K * (Fintype.card Copy : ℚ) ^ K := mul_pow _ _ _
  have hUnion_lt : ((YesTables.biUnion FailTable).card : ℚ) < (Fintype.card (Fin K → Copy) : ℚ) := by
    have hpos : (0 : ℚ) < (Fintype.card (Fin K → Copy) : ℚ) := by
      haveI : Nonempty (RoundHash L (256 * n)) := ⟨⟨fun _ _ => (fun _ _ => false, fun _ => false)⟩⟩
      exact_mod_cast Fintype.card_pos (α := Fin K → Copy)
    have hlt1 : (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ K < 1 := by
      have heq : (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ K = (1 / 2 : ℚ) ^ L := by
        simp only [K, two_mul, pow_add]
        have h1 : (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ L = 1 := by rw [← mul_pow]; norm_num
        rw [← mul_assoc, h1, one_mul]
      rw [heq]
      exact pow_lt_one₀ (by positivity) (by norm_num) (by omega)
    calc ((YesTables.biUnion FailTable).card : ℚ)
        ≤ ∑ table ∈ YesTables, ((FailTable table).card : ℚ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _table ∈ YesTables, ((1 / 2 : ℚ) ^ K * (Fintype.card (Fin K → Copy) : ℚ)) :=
          Finset.sum_le_sum hFailTable_card
      _ = (YesTables.card : ℚ) * (1 / 2 : ℚ) ^ K * (Fintype.card (Fin K → Copy) : ℚ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 : ℚ) ^ L * (1 / 2 : ℚ) ^ K * (Fintype.card (Fin K → Copy) : ℚ) := by
          gcongr; exact_mod_cast hYes_card
      _ < 1 * (Fintype.card (Fin K → Copy) : ℚ) := by nlinarith
      _ = (Fintype.card (Fin K → Copy) : ℚ) := one_mul _
  have hne_good : (Finset.univ \ YesTables.biUnion FailTable).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin K → Copy)) ⊆ YesTables.biUnion FailTable :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge : Fintype.card (Fin K → Copy) ≤ (YesTables.biUnion FailTable).card := by
      simpa using Finset.card_le_card hsub
    have hgeq : (Fintype.card (Fin K → Copy) : ℚ) ≤ ((YesTables.biUnion FailTable).card : ℚ) := by
      exact_mod_cast hge
    linarith
  obtain ⟨Hs, hHs⟩ := hne_good
  refine ⟨Hs, ?_, fun table hno j => algEval_no_instance n s b (3 * n) (256 * n) T (by omega) table (Hs j) hno⟩
  intro table hyes
  have hnot_mem : Hs ∉ YesTables.biUnion FailTable := (Finset.mem_sdiff.mp hHs).2
  have hnot_fail : Hs ∉ FailTable table := fun h =>
    hnot_mem (Finset.mem_biUnion.mpr ⟨table, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyes⟩, h⟩)
  simp only [FailTable, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot_fail
  rcases hnot_fail with ⟨j, hj⟩
  exact ⟨j, by cases hv : algEval L_iso n s b (3 * n) (256 * n) T table (Hs j) <;> simp_all⟩

end OPSPart2

end


/-!
# Part 3A: `L_iso ∈ ComplexityTheory.NP` via a Polynomial-Time Binary-Stack `FinTM2`
-/

namespace OPSPart3A

open OPSPart1 OPSPart2 Turing Turing.TM2 Turing.TM2.Stmt StateTransition

/- ## 1. Stacks, Internal State, and Program Labels -/

inductive K
  | inp | out
  | x | d | d'
  | n | n' | s | s' | b | b'
  | w | w' | a | a' | tmp
  deriving DecidableEq

def K.all : List K :=
  [.inp, .out, .x, .d, .d', .n, .n', .s, .s', .b, .b', .w, .w', .a, .a', .tmp]

instance : Fintype K :=
  ⟨⟨K.all, by decide⟩, fun k => by cases k <;> simp [K.all]⟩

structure St where
  r0 : Bool := false
  r1 : Bool := false
  r2 : Bool := false
  r3 : Bool := false
  r4 : Bool := false
  r5 : Bool := false
  ret : Fin 8 := 0
  deriving DecidableEq

def stEquiv : St ≃ Bool × Bool × Bool × Bool × Bool × Bool × Fin 8 where
  toFun s := (s.r0, s.r1, s.r2, s.r3, s.r4, s.r5, s.ret)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2⟩
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _⟩; rfl

instance : Fintype St := Fintype.ofEquiv _ stEquiv.symm

inductive Λ
  | decX | revX | decD | revD
  | readN | readS | readB
  | rbcStart | rbcBit | rbcMoveA | rbcDbl1 | rbcDbl2 | rbcCheck | rbcRestW | rbcRestB
  | vInitW | vRestN | vGateLoop | vAfterW1 | vAfterW2 | vRestS | vAfterOut
  | vCheckDEmpty | vClrW | vRewD
  | yLoop | yReadX | yRestN | yRevW | ySkipClrW
  | eGateLoop | eIdx1Pop | eIdx1Rest | eIdx2Pop | eIdx2Rest | eAppend1 | eAppend2
  | eRestS | eOutPop | eOutClrW | eOutClrW' | eOutRewD
  | rLoop | rDot | rRewD
  | pLoop
  | accept | reject
  | clrInp | clrX | clrD | clrD' | clrN | clrN' | clrS | clrS'
  | clrB | clrB' | clrW | clrW' | clrA | clrA' | clrTmp | finish
  deriving DecidableEq

def Λ.all : List Λ :=
  [.decX, .revX, .decD, .revD,
   .readN, .readS, .readB,
   .rbcStart, .rbcBit, .rbcMoveA, .rbcDbl1, .rbcDbl2, .rbcCheck, .rbcRestW, .rbcRestB,
   .vInitW, .vRestN, .vGateLoop, .vAfterW1, .vAfterW2, .vRestS, .vAfterOut,
   .vCheckDEmpty, .vClrW, .vRewD,
   .yLoop, .yReadX, .yRestN, .yRevW, .ySkipClrW,
   .eGateLoop, .eIdx1Pop, .eIdx1Rest, .eIdx2Pop, .eIdx2Rest, .eAppend1, .eAppend2,
   .eRestS, .eOutPop, .eOutClrW, .eOutClrW', .eOutRewD,
   .rLoop, .rDot, .rRewD,
   .pLoop,
   .accept, .reject,
   .clrInp, .clrX, .clrD, .clrD', .clrN, .clrN', .clrS, .clrS',
   .clrB, .clrB', .clrW, .clrW', .clrA, .clrA', .clrTmp, .finish]

instance : Fintype Λ :=
  ⟨⟨Λ.all, by decide⟩, fun l => by cases l <;> simp [Λ.all]⟩

/- ## 2. Machine Program -/

abbrev IStmt := TM2.Stmt (fun _ : K => Bool) Λ St

def rbcDispatch (r : Fin 8) : Λ :=
  match r.val with
  | 0 => .vAfterW1
  | 1 => .vAfterW2
  | 2 => .vAfterOut
  | 3 => .eIdx1Pop
  | 4 => .eIdx2Pop
  | 5 => .eOutPop
  | _ => .reject

/-- Move one element from `src` to `dst` using `r5` as scratch, or jump to `onEmpty`. -/
def moveOne (src dst : K) (onMoved onEmpty : IStmt) : IStmt :=
  peek src (fun v o => { v with r5 := o.isSome })
    (branch (fun v => v.r5)
      (pop src (fun v o => { v with r5 := o.getD false })
        (push dst (fun v => v.r5) onMoved))
      onEmpty)

/-- Pop one element from `k` into `dstFn` if non-empty, else jump to `onEmpty`. -/
def popInto (k : K) (dstFn : St → Bool → St) (onSome onEmpty : IStmt) : IStmt :=
  peek k (fun v o => { v with r5 := o.isSome })
    (branch (fun v => v.r5)
      (pop k (fun v o => dstFn v (o.getD false)) onSome)
      onEmpty)

/-- Clear stack `k` and then jump to `next`. -/
def clearLoop (k : K) (self next : Λ) : IStmt :=
  pop k (fun v o => { v with r5 := o.isSome })
    (branch (fun v => v.r5) (goto fun _ => self) (goto fun _ => next))

/-- Move all elements from `src` to `dst`, then jump to `next`. -/
def moveLoop (src dst : K) (self next : Λ) : IStmt :=
  moveOne src dst (goto fun _ => self) (goto fun _ => next)

def isoProg : Λ → IStmt
  | .decX =>
      popInto .inp (fun v b => { v with r4 := b })
        (branch (fun v => v.r4)
          (pop .inp (fun v _ => v)
            (pop .inp (fun v _ => v)
              (pop .inp (fun v o => { v with r0 := o.getD false })
                (pop .inp (fun v _ => v)
                  (pop .inp (fun v _ => v)
                    (push .tmp (fun v => v.r0) (goto fun _ => .decX)))))))
          (goto fun _ => .revX))
        (goto fun _ => .reject)
  | .revX => moveLoop .tmp .x .revX .decD
  | .decD =>
      peek .inp (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (pop .inp (fun v _ => v)
            (pop .inp (fun v o => { v with r0 := o.getD false })
              (pop .inp (fun v _ => v)
                (push .tmp (fun v => v.r0) (goto fun _ => .decD)))))
          (goto fun _ => .revD))
  | .revD => moveLoop .tmp .d .revD .readN

  | .readN =>
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4) (push .n (fun _ => true) (goto fun _ => .readN)) (goto fun _ => .readS))
        (goto fun _ => .reject)
  | .readS =>
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4) (push .s (fun _ => true) (goto fun _ => .readS)) (goto fun _ => .readB))
        (goto fun _ => .reject)
  | .readB =>
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4) (push .b (fun _ => true) (goto fun _ => .readB)) (goto fun _ => .vInitW))
        (goto fun _ => .reject)

  | .rbcStart =>
      peek .w (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5) (goto fun _ => .rbcBit) (goto fun _ => .reject))
  | .rbcBit =>
      pop .b (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (push .b' (fun _ => true)
            (popInto .d (fun v c => { v with r4 := c })
              (push .d' (fun v => v.r4) (goto fun _ => .rbcMoveA))
              (goto fun _ => .reject)))
          (goto fun _ => .rbcRestB))
  | .rbcMoveA => moveLoop .a .a' .rbcMoveA .rbcDbl1
  | .rbcDbl1 =>
      pop .a' (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (moveOne .w .w' (push .a (fun _ => true) (goto fun _ => .rbcDbl2)) (goto fun _ => .reject))
          (branch (fun v => v.r4)
            (moveOne .w .w' (push .a (fun _ => true) (goto fun _ => .rbcCheck)) (goto fun _ => .reject))
            (goto fun _ => .rbcCheck)))
  | .rbcDbl2 =>
      moveOne .w .w' (push .a (fun _ => true) (goto fun _ => .rbcDbl1)) (goto fun _ => .reject)
  | .rbcCheck =>
      peek .w (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5) (goto fun _ => .rbcRestW) (goto fun _ => .reject))
  | .rbcRestW => moveLoop .w' .w .rbcRestW .rbcBit
  | .rbcRestB =>
      moveOne .b' .b (goto fun _ => .rbcRestB) (goto fun v => rbcDispatch v.ret)

  | .vInitW =>
      pop .n (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (push .n' (fun _ => true) (push .w (fun _ => true) (goto fun _ => .vInitW)))
          (goto fun _ => .vRestN))
  | .vRestN => moveLoop .n' .n .vRestN .vGateLoop
  | .vGateLoop =>
      pop .s (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (push .s' (fun _ => true)
            (moveOne .d .d'
              (moveOne .d .d'
                (moveOne .d .d'
                  (moveOne .d .d'
                    (load (fun v => { v with ret := 0 }) (goto fun _ => .rbcStart))
                    (goto fun _ => .reject))
                  (goto fun _ => .reject))
                (goto fun _ => .reject))
              (goto fun _ => .reject)))
          (goto fun _ => .vRestS))
  | .vAfterW1 =>
      pop .a (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5) (goto fun _ => .vAfterW1)
          (load (fun v => { v with ret := 1 }) (goto fun _ => .rbcStart)))
  | .vAfterW2 =>
      pop .a (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5) (goto fun _ => .vAfterW2)
          (push .w (fun _ => true) (goto fun _ => .vGateLoop)))
  | .vRestS =>
      moveOne .s' .s (goto fun _ => .vRestS)
        (load (fun v => { v with ret := 2 }) (goto fun _ => .rbcStart))
  | .vAfterOut => clearLoop .a .vAfterOut .vCheckDEmpty
  | .vCheckDEmpty =>
      peek .d (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5) (goto fun _ => .reject) (goto fun _ => .vClrW))
  | .vClrW => clearLoop .w .vClrW .vRewD
  | .vRewD => moveLoop .d' .d .vRewD .yLoop

  | .yLoop =>
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4)
          (popInto .x (fun v act => { v with r0 := act })
            (goto fun _ => .yReadX)
            (goto fun _ => .reject))
          (goto fun _ => .rLoop))
        (goto fun _ => .reject)
  | .yReadX =>
      pop .n (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (push .n' (fun _ => true)
            (moveOne .x .w' (goto fun _ => .yReadX) (goto fun _ => .reject)))
          (goto fun _ => .yRestN))
  | .yRestN => moveLoop .n' .n .yRestN .yRevW
  | .yRevW =>
      moveOne .w' .w (goto fun _ => .yRevW)
        (popInto .x (fun v ys => { v with r4 := ys })
          (branch (fun v => v.r0)
            (push .tmp (fun v => v.r4) (goto fun _ => .eGateLoop))
            (goto fun _ => .ySkipClrW))
          (goto fun _ => .reject))
  | .ySkipClrW => clearLoop .w .ySkipClrW .yLoop

  | .eGateLoop =>
      pop .s (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (push .s' (fun _ => true)
            (popInto .d (fun v c => { v with r0 := c })
              (push .d' (fun v => v.r0)
                (popInto .d (fun v c => { v with r1 := c })
                  (push .d' (fun v => v.r1)
                    (popInto .d (fun v c => { v with r2 := c })
                      (push .d' (fun v => v.r2)
                        (popInto .d (fun v c => { v with r3 := c })
                          (push .d' (fun v => v.r3)
                            (load (fun v => { v with ret := 3 }) (goto fun _ => .rbcStart)))
                          (goto fun _ => .reject)))
                      (goto fun _ => .reject)))
                  (goto fun _ => .reject)))
              (goto fun _ => .reject)))
          (goto fun _ => .eRestS))
  | .eIdx1Pop =>
      pop .a (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (moveOne .w .w' (goto fun _ => .eIdx1Pop) (goto fun _ => .reject))
          (peek .w (fun v o => { v with r4 := o.getD false })
            (push .tmp (fun v => v.r4) (goto fun _ => .eIdx1Rest))))
  | .eIdx1Rest =>
      moveOne .w' .w (goto fun _ => .eIdx1Rest)
        (load (fun v => { v with ret := 4 }) (goto fun _ => .rbcStart))
  | .eIdx2Pop =>
      pop .a (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (moveOne .w .w' (goto fun _ => .eIdx2Pop) (goto fun _ => .reject))
          (peek .w (fun v o => { v with r4 := o.getD false })
            (pop .tmp (fun v o => { v with r5 := o.getD false })
              (load (fun v => { v with r0 := decodeOp v.r0 v.r1 v.r2 v.r3 v.r5 v.r4 })
                (goto fun _ => .eIdx2Rest)))))
  | .eIdx2Rest => moveLoop .w' .w .eIdx2Rest .eAppend1
  | .eAppend1 =>
      moveOne .w .w' (goto fun _ => .eAppend1)
        (push .w' (fun v => v.r0) (goto fun _ => .eAppend2))
  | .eAppend2 => moveLoop .w' .w .eAppend2 .eGateLoop
  | .eRestS =>
      moveOne .s' .s (goto fun _ => .eRestS)
        (load (fun v => { v with ret := 5 }) (goto fun _ => .rbcStart))
  | .eOutPop =>
      pop .a (fun v o => { v with r5 := o.isSome })
        (branch (fun v => v.r5)
          (moveOne .w .w' (goto fun _ => .eOutPop) (goto fun _ => .reject))
          (peek .w (fun v o => { v with r4 := o.getD false }) (goto fun _ => .eOutClrW)))
  | .eOutClrW => clearLoop .w .eOutClrW .eOutClrW'
  | .eOutClrW' => clearLoop .w' .eOutClrW' .eOutRewD
  | .eOutRewD =>
      moveOne .d' .d (goto fun _ => .eOutRewD)
        (pop .tmp (fun v o => { v with r5 := (v.r4 == o.getD false) })
          (branch (fun v => v.r5) (goto fun _ => .yLoop) (goto fun _ => .reject)))

  | .rLoop =>
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4)
          (popInto .x (fun v act => { v with r0 := act, r1 := false })
            (goto fun _ => .rDot)
            (goto fun _ => .reject))
          (goto fun _ => .pLoop))
        (goto fun _ => .reject)
  | .rDot =>
      popInto .d (fun v di => { v with r4 := di })
        (push .d' (fun v => v.r4)
          (popInto .x (fun v ai => { v with r1 := xor v.r1 (ai && v.r4) })
            (goto fun _ => .rDot)
            (goto fun _ => .reject)))
        (goto fun _ => .rRewD)
  | .rRewD =>
      moveOne .d' .d (goto fun _ => .rRewD)
        (popInto .x (fun v yr => { v with r4 := !(v.r0 && (v.r1 != yr)) })
          (branch (fun v => v.r4) (goto fun _ => .rLoop) (goto fun _ => .reject))
          (goto fun _ => .reject))

  | .pLoop =>
      popInto .x (fun v m => { v with r0 := m })
        (popInto .x (fun v val => { v with r1 := val })
          (popInto .d (fun v di => { v with r4 := !(v.r0 && (di != v.r1)) })
            (branch (fun v => v.r4) (goto fun _ => .pLoop) (goto fun _ => .reject))
            (goto fun _ => .reject))
          (goto fun _ => .reject))
        (peek .d (fun v o => { v with r5 := o.isSome })
          (branch (fun v => v.r5) (goto fun _ => .reject) (goto fun _ => .accept)))

  | .accept => load (fun v => { v with r0 := true }) (goto fun _ => .clrInp)
  | .reject => load (fun v => { v with r0 := false }) (goto fun _ => .clrInp)
  | .clrInp => clearLoop .inp .clrInp .clrX
  | .clrX   => clearLoop .x .clrX .clrD
  | .clrD   => clearLoop .d .clrD .clrD'
  | .clrD'  => clearLoop .d' .clrD' .clrN
  | .clrN   => clearLoop .n .clrN .clrN'
  | .clrN'  => clearLoop .n' .clrN' .clrS
  | .clrS   => clearLoop .s .clrS .clrS'
  | .clrS'  => clearLoop .s' .clrS' .clrB
  | .clrB   => clearLoop .b .clrB .clrB'
  | .clrB'  => clearLoop .b' .clrB' .clrW
  | .clrW   => clearLoop .w .clrW .clrW'
  | .clrW'  => clearLoop .w' .clrW' .clrA
  | .clrA   => clearLoop .a .clrA .clrA'
  | .clrA'  => clearLoop .a' .clrA' .clrTmp
  | .clrTmp => clearLoop .tmp .clrTmp .finish
  | .finish => push .out (fun v => v.r0) (load (fun _ => {}) halt)

def isoTM : FinTM2 where
  K := K
  k₀ := .inp
  k₁ := .out
  Γ _ := Bool
  Λ := Λ
  main := .decX
  σ := St
  initialState := {}
  m := isoProg

/- ## 3. Core `ReachesIn` Helpers & Generic Stack-Loop Lemmas -/

abbrev ICfg := TM2.Cfg (fun _ : K => Bool) Λ St

def ReachesIn (a : ICfg) (b : Option ICfg) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime (TM2.step isoProg) a b m)

lemma reaches_refl (a : ICfg) : ReachesIn a (some a) 0 :=
  ⟨EvalsToInTime.refl (TM2.step isoProg) a⟩

lemma reaches_step1 {c1 c2 : ICfg} (h : TM2.step isoProg c1 = some c2) :
    ReachesIn c1 (some c2) 1 :=
  ⟨⟨⟨1, by simpa [flip, Option.bind] using h⟩, le_rfl⟩⟩

lemma reaches_weaken {a : ICfg} {b : Option ICfg} {m₁ m₂ : ℕ}
    (h : ReachesIn a b m₁) (hle : m₁ ≤ m₂) :
    ReachesIn a b m₂ :=
  let ⟨e⟩ := h
  ⟨⟨e.toEvalsTo, e.steps_le_m.trans hle⟩⟩

lemma reaches_chain {a b : ICfg} {c : Option ICfg} {m₁ m₂ : ℕ}
    (h₁ : ReachesIn a (some b) m₁) (h₂ : ReachesIn b c m₂) :
    ReachesIn a c (m₁ + m₂) :=
  let ⟨e₁⟩ := h₁
  let ⟨e₂⟩ := h₂
  reaches_weaken ⟨EvalsToInTime.trans (TM2.step isoProg) m₁ m₂ a b c e₁ e₂⟩ (by omega)

/-- Sum of lengths of all non-`out` stacks. -/
def totalNonOut (S : K → List Bool) : ℕ :=
  (S .inp).length + (S .x).length + (S .d).length + (S .d').length +
  (S .n).length + (S .n').length + (S .s).length + (S .s').length +
  (S .b).length + (S .b').length + (S .w).length + (S .w').length +
  (S .a).length + (S .a').length + (S .tmp).length

lemma run_clearLoop (k : K) (self next : Λ)
    (hprog : isoProg self = clearLoop k self next)
    (v : St) (S : K → List Bool) :
    ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧ v'.r4 = v.r4 ∧ v'.ret = v.ret ∧
    ReachesIn ⟨some self, v, S⟩ (some ⟨some next, v', Function.update S k []⟩) ((S k).length + 1) := by
  generalize hl : S k = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with r5 := false }, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hupd : Function.update S k [] = S := Function.update_eq_self_iff.mpr hl.symm
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, hprog, clearLoop, hl, hupd]
  | cons c tl ih =>
    have hstep : TM2.step isoProg ⟨some self, v, S⟩ =
        some ⟨some self, { v with r5 := true }, Function.update S k tl⟩ := by
      simp [TM2.step, TM2.stepAux, hprog, clearLoop, hl]
    obtain ⟨v', hr0, hr1, hr2, hr3, hr4, hret, hrest⟩ :=
      ih { v with r5 := true } (Function.update S k tl) (by simp)
    refine ⟨v', hr0, hr1, hr2, hr3, hr4, hret, ?_⟩
    have hupd : Function.update (Function.update S k tl) k [] = Function.update S k [] := by
      simp [Function.update_idem]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

lemma run_moveLoop (src dst : K) (hne : src ≠ dst) (self next : Λ)
    (hprog : isoProg self = moveLoop src dst self next)
    (v : St) (S : K → List Bool) :
    ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧ v'.r4 = v.r4 ∧ v'.ret = v.ret ∧
    ReachesIn ⟨some self, v, S⟩
      (some ⟨some next, v', Function.update (Function.update S src []) dst ((S src).reverse ++ S dst)⟩)
      ((S src).length + 1) := by
  generalize hl : S src = l
  induction l generalizing v S with
  | nil =>
    refine ⟨{ v with r5 := false }, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    have hupd : Function.update (Function.update S src []) dst ([] ++ S dst) = S := by
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [Function.update]
      · by_cases h2 : k = src
        · subst h2; simp [Function.update, h1, hl]
        · simp [Function.update, h1, h2]
    simp only [List.reverse_nil, hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, hprog, moveLoop, moveOne, hl]
  | cons c tl ih =>
    have hstep : TM2.step isoProg ⟨some self, v, S⟩ =
        some ⟨some self, { v with r5 := c }, Function.update (Function.update S src tl) dst (c :: S dst)⟩ := by
      simp [TM2.step, TM2.stepAux, hprog, moveLoop, moveOne, hl, Function.update_of_ne hne.symm]
    obtain ⟨v', hr0, hr1, hr2, hr3, hr4, hret, hrest⟩ :=
      ih { v with r5 := c } (Function.update (Function.update S src tl) dst (c :: S dst))
        (by simp [Function.update_of_ne hne])
    refine ⟨v', hr0, hr1, hr2, hr3, hr4, hret, ?_⟩
    have hupd : Function.update (Function.update (Function.update (Function.update S src tl) dst (c :: S dst)) src [])
        dst (tl.reverse ++ (Function.update (Function.update S src tl) dst (c :: S dst)) dst) =
        Function.update (Function.update S src []) dst ((c :: tl).reverse ++ S dst) := by
      funext k
      by_cases h1 : k = dst
      · subst h1; simp [Function.update, List.reverse_cons, List.append_assoc]
      · by_cases h2 : k = src
        · subst h2; simp [Function.update, h1]
        · simp [Function.update, h1, h2]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

/- ## 4. Phase 6: Cleanup (`clrInp .. finish`), `accept`, and `reject` -/

lemma run_clrInp (v : St) (S : K → List Bool) (hout : S .out = []) :
    ReachesIn ⟨some .clrInp, v, S⟩ (some (haltList isoTM [v.r0])) (totalNonOut S + 16) := by
  let S1 := Function.update S .inp []
  let S2 := Function.update S1 .x []
  let S3 := Function.update S2 .d []
  let S4 := Function.update S3 .d' []
  let S5 := Function.update S4 .n []
  let S6 := Function.update S5 .n' []
  let S7 := Function.update S6 .s []
  let S8 := Function.update S7 .s' []
  let S9 := Function.update S8 .b []
  let S10 := Function.update S9 .b' []
  let S11 := Function.update S10 .w []
  let S12 := Function.update S11 .w' []
  let S13 := Function.update S12 .a []
  let S14 := Function.update S13 .a' []
  let S15 := Function.update S14 .tmp []
  obtain ⟨v1, h1, _, _, _, _, _, r1⟩ := run_clearLoop .inp .clrInp .clrX rfl v S
  obtain ⟨v2, h2, _, _, _, _, _, r2⟩ := run_clearLoop .x .clrX .clrD rfl v1 S1
  obtain ⟨v3, h3, _, _, _, _, _, r3⟩ := run_clearLoop .d .clrD .clrD' rfl v2 S2
  obtain ⟨v4, h4, _, _, _, _, _, r4⟩ := run_clearLoop .d' .clrD' .clrN rfl v3 S3
  obtain ⟨v5, h5, _, _, _, _, _, r5⟩ := run_clearLoop .n .clrN .clrN' rfl v4 S4
  obtain ⟨v6, h6, _, _, _, _, _, r6⟩ := run_clearLoop .n' .clrN' .clrS rfl v5 S5
  obtain ⟨v7, h7, _, _, _, _, _, r7⟩ := run_clearLoop .s .clrS .clrS' rfl v6 S6
  obtain ⟨v8, h8, _, _, _, _, _, r8⟩ := run_clearLoop .s' .clrS' .clrB rfl v7 S7
  obtain ⟨v9, h9, _, _, _, _, _, r9⟩ := run_clearLoop .b .clrB .clrB' rfl v8 S8
  obtain ⟨v10, h10, _, _, _, _, _, r10⟩ := run_clearLoop .b' .clrB' .clrW rfl v9 S9
  obtain ⟨v11, h11, _, _, _, _, _, r11⟩ := run_clearLoop .w .clrW .clrW' rfl v10 S10
  obtain ⟨v12, h12, _, _, _, _, _, r12⟩ := run_clearLoop .w' .clrW' .clrA rfl v11 S11
  obtain ⟨v13, h13, _, _, _, _, _, r13⟩ := run_clearLoop .a .clrA .clrA' rfl v12 S12
  obtain ⟨v14, h14, _, _, _, _, _, r14⟩ := run_clearLoop .a' .clrA' .clrTmp rfl v13 S13
  obtain ⟨v15, h15, _, _, _, _, _, r15⟩ := run_clearLoop .tmp .clrTmp .finish rfl v14 S14
  have hr0 : v15.r0 = v.r0 := by rw [h15, h14, h13, h12, h11, h10, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  have hfin : TM2.step isoProg ⟨some .finish, v15, S15⟩ = some (haltList isoTM [v.r0]) := by
    simp only [TM2.step, TM2.stepAux, isoProg, hr0, haltList, isoTM]
    congr 1; congr 1
    funext k
    cases k <;> simp [S15, S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1, hout] <;> rfl
  have hall := reaches_chain r1 (reaches_chain r2 (reaches_chain r3 (reaches_chain r4
    (reaches_chain r5 (reaches_chain r6 (reaches_chain r7 (reaches_chain r8
      (reaches_chain r9 (reaches_chain r10 (reaches_chain r11 (reaches_chain r12
        (reaches_chain r13 (reaches_chain r14 (reaches_chain r15 (reaches_step1 hfin)))))))))))))))
  refine reaches_weaken hall ?_
  have hs1 : S1 .x = S .x := by simp [S1]
  have hs2 : S2 .d = S .d := by simp [S2, S1]
  have hs3 : S3 .d' = S .d' := by simp [S3, S2, S1]
  have hs4 : S4 .n = S .n := by simp [S4, S3, S2, S1]
  have hs5 : S5 .n' = S .n' := by simp [S5, S4, S3, S2, S1]
  have hs6 : S6 .s = S .s := by simp [S6, S5, S4, S3, S2, S1]
  have hs7 : S7 .s' = S .s' := by simp [S7, S6, S5, S4, S3, S2, S1]
  have hs8 : S8 .b = S .b := by simp [S8, S7, S6, S5, S4, S3, S2, S1]
  have hs9 : S9 .b' = S .b' := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have hs10 : S10 .w = S .w := by simp [S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have hs11 : S11 .w' = S .w' := by simp [S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have hs12 : S12 .a = S .a := by simp [S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have hs13 : S13 .a' = S .a' := by simp [S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  have hs14 : S14 .tmp = S .tmp := by simp [S14, S13, S12, S11, S10, S9, S8, S7, S6, S5, S4, S3, S2, S1]
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14]
  unfold totalNonOut; omega

lemma run_accept (v : St) (S : K → List Bool) (hout : S .out = []) :
    ReachesIn ⟨some .accept, v, S⟩ (some (haltList isoTM [true])) (totalNonOut S + 17) := by
  have h1 : TM2.step isoProg ⟨some .accept, v, S⟩ = some ⟨some .clrInp, { v with r0 := true }, S⟩ := by
    simp [TM2.step, TM2.stepAux, isoProg]
  exact reaches_weaken (reaches_chain (reaches_step1 h1) (run_clrInp { v with r0 := true } S hout)) (by omega)

lemma run_reject (v : St) (S : K → List Bool) (hout : S .out = []) :
    ReachesIn ⟨some .reject, v, S⟩ (some (haltList isoTM [false])) (totalNonOut S + 17) := by
  have h1 : TM2.step isoProg ⟨some .reject, v, S⟩ = some ⟨some .clrInp, { v with r0 := false }, S⟩ := by
    simp [TM2.step, TM2.stepAux, isoProg]
  exact reaches_weaken (reaches_chain (reaches_step1 h1) (run_clrInp { v with r0 := false } S hout)) (by omega)

/- ## 5. Phase 0: Decoding `BitstringEncoding.bitEncode (x, D)` -/

lemma bitEncode_list_bool (l : List Bool) :
    BitstringEncoding.bitEncode l = (l.map fun c => [true, c, false]).flatten := by
  induction l with
  | nil => rfl
  | cons c tl ih =>
    change BitstringEncoding.delimit [c] ++ BitstringEncoding.bitEncode tl = _
    rw [ih]; rfl

lemma delimit_bitEncode_list_bool (x rest : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ rest =
      (x.map fun c => [true, true, true, c, true, false]).flatten ++ false :: rest := by
  rw [bitEncode_list_bool]
  induction x with
  | nil => rfl
  | cons c tl ih =>
    simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append,
      BitstringEncoding.delimit]
    exact congrArg (fun l => true :: true :: true :: c :: true :: false :: l) ih

lemma bitEncode_prod_length (x D : List Bool) :
    (BitstringEncoding.bitEncode (x, D)).length = 6 * x.length + 1 + 3 * D.length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode D).length = _
  rw [List.length_append, BitstringEncoding.length_delimit, bitEncode_list_bool x, bitEncode_list_bool D]
  have hlen : ∀ l : List Bool, ((l.map fun c => [true, c, false]).flatten).length = 3 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]; omega
  rw [hlen x, hlen D]; omega

lemma run_decX (x rest acc : List Bool) (v : St) (S : K → List Bool)
    (hinp : S .inp = (x.map fun c => [true, true, true, c, true, false]).flatten ++ false :: rest)
    (htmp : S .tmp = acc) :
    ∃ v' : St, ReachesIn ⟨some .decX, v, S⟩
      (some ⟨some .revX, v', Function.update (Function.update S .inp rest) .tmp (x.reverse ++ acc)⟩)
      (x.length + 1) := by
  induction x generalizing acc v S with
  | nil =>
    refine ⟨{ v with r4 := false, r5 := true }, ?_⟩
    have hupd : Function.update (Function.update S .inp rest) .tmp ([] ++ acc) =
        Function.update S .inp rest := by
      funext k
      by_cases h1 : k = .tmp
      · subst h1; simp [Function.update, htmp]
      · simp [Function.update, h1]
    simp only [List.reverse_nil, hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, popInto, hinp]
  | cons c tl ih =>
    let S' := Function.update (Function.update S .inp
      ((tl.map fun c => [true, true, true, c, true, false]).flatten ++ false :: rest)) .tmp (c :: acc)
    have hstep : TM2.step isoProg ⟨some .decX, v, S⟩ =
        some ⟨some .decX, { v with r0 := c, r4 := true, r5 := true }, S'⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, popInto, hinp, htmp, S']
    obtain ⟨v', hrest⟩ := ih (c :: acc) { v with r0 := c, r4 := true, r5 := true } S'
      (by simp [S']) (by simp [S'])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S' .inp rest) .tmp (tl.reverse ++ c :: acc) =
        Function.update (Function.update S .inp rest) .tmp ((c :: tl).reverse ++ acc) := by
      funext k
      cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

lemma run_decD (D acc : List Bool) (v : St) (S : K → List Bool)
    (hinp : S .inp = (D.map fun c => [true, c, false]).flatten)
    (htmp : S .tmp = acc) :
    ∃ v' : St, ReachesIn ⟨some .decD, v, S⟩
      (some ⟨some .revD, v', Function.update (Function.update S .inp []) .tmp (D.reverse ++ acc)⟩)
      (D.length + 1) := by
  induction D generalizing acc v S with
  | nil =>
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update (Function.update S .inp []) .tmp ([] ++ acc) = S := by
      funext k; cases k <;> simp [Function.update, hinp, htmp]
    simp only [List.reverse_nil, hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, hinp]
  | cons c tl ih =>
    let S' := Function.update (Function.update S .inp ((tl.map fun c => [true, c, false]).flatten)) .tmp (c :: acc)
    have hstep : TM2.step isoProg ⟨some .decD, v, S⟩ =
        some ⟨some .decD, { v with r0 := c, r5 := true }, S'⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, hinp, htmp, S']
    obtain ⟨v', hrest⟩ := ih (c :: acc) { v with r0 := c, r5 := true } S'
      (by simp [S']) (by simp [S'])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S' .inp []) .tmp (tl.reverse ++ c :: acc) =
        Function.update (Function.update S .inp []) .tmp ((c :: tl).reverse ++ acc) := by
      funext k
      cases k <;> simp [S', Function.update, List.reverse_cons, List.append_assoc]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

def baseStk (x D : List Bool) (n s b : ℕ) : K → List Bool
  | .x => x
  | .d => D
  | .n => List.replicate n true
  | .s => List.replicate s true
  | .b => List.replicate b true
  | _ => []

lemma run_phase0 (x D : List Bool) :
    ∃ v' : St, ReachesIn (initList isoTM (BitstringEncoding.bitEncode (x, D)))
      (some ⟨some .readN, v', baseStk x D 0 0 0⟩)
      (2 * x.length + 2 * D.length + 4) := by
  let S0 : K → List Bool := fun k => if k = .inp then BitstringEncoding.bitEncode (x, D) else []
  have hinit : (initList isoTM (BitstringEncoding.bitEncode (x, D)) : ICfg) = ⟨some .decX, {}, S0⟩ := by
    simp only [initList, isoTM, S0]; congr 1
  rw [hinit]
  have hcode : BitstringEncoding.bitEncode (x, D) =
      (x.map fun c => [true, true, true, c, true, false]).flatten ++
        false :: (D.map fun c => [true, c, false]).flatten := by
    change BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ++ BitstringEncoding.bitEncode D = _
    rw [delimit_bitEncode_list_bool, bitEncode_list_bool]
  obtain ⟨v1, h1⟩ := run_decX x ((D.map fun c => [true, c, false]).flatten) [] {} S0 (by simp [S0, hcode]) (by simp [S0])
  let S1 := Function.update (Function.update S0 .inp ((D.map fun c => [true, c, false]).flatten)) .tmp (x.reverse ++ [])
  obtain ⟨v2, _, _, _, _, _, _, h2⟩ := run_moveLoop .tmp .x (by decide) .revX .decD rfl v1 S1
  let S2 := Function.update (Function.update S1 .tmp []) .x ((S1 .tmp).reverse ++ S1 .x)
  obtain ⟨v3, h3⟩ := run_decD D [] v2 S2 (by simp [S2, S1, S0, Function.update]) (by simp [S2, S1, S0, Function.update])
  let S3 := Function.update (Function.update S2 .inp []) .tmp (D.reverse ++ [])
  obtain ⟨v4, _, _, _, _, _, _, h4⟩ := run_moveLoop .tmp .d (by decide) .revD .readN rfl v3 S3
  refine ⟨v4, ?_⟩
  have hS4 : Function.update (Function.update S3 .tmp []) .d ((S3 .tmp).reverse ++ S3 .d) = baseStk x D 0 0 0 := by
    funext k; cases k <;> simp [S3, S2, S1, S0, Function.update, baseStk]
  rw [hS4] at h4
  refine reaches_weaken (reaches_chain h1 (reaches_chain h2 (reaches_chain h3 h4))) ?_
  simp [S3, S1, S0]; omega

/- ## 6. Phase 1: Parsing Unary `n`, `s`, `b` -/

lemma run_readUnary (dst : K) (hne : dst ≠ .x) (hne_out : dst ≠ .out) (self next : Λ)
    (hprog : isoProg self =
      popInto .x (fun v b => { v with r4 := b })
        (branch (fun v => v.r4) (push dst (fun _ => true) (goto fun _ => self)) (goto fun _ => next))
        (goto fun _ => .reject))
    (v : St) (S : K → List Bool) (hout : S .out = []) (k0 : ℕ) (hdst : S dst = List.replicate k0 true) :
    match parseUnary (S .x) with
    | none =>
      ReachesIn ⟨some self, v, S⟩ (some (haltList isoTM [false]))
        (totalNonOut S + (S .x).length + 18)
    | some (k, rest) =>
      ∃ v' : St, ReachesIn ⟨some self, v, S⟩
        (some ⟨some next, v', Function.update (Function.update S .x rest) dst (List.replicate (k + k0) true)⟩)
        (k + 1) := by
  generalize hx : S .x = xs
  induction xs generalizing v S k0 with
  | nil =>
    simp only [parseUnary]
    have hstep : TM2.step isoProg ⟨some self, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S⟩ := by
      simp [TM2.step, TM2.stepAux, hprog, popInto, hx]
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) (run_reject _ S hout)) (by omega)
  | cons c tl ih =>
    cases c with
    | false =>
      simp only [parseUnary, zero_add]
      refine ⟨{ v with r4 := false, r5 := true }, ?_⟩
      have hupd : Function.update (Function.update S .x tl) dst (List.replicate k0 true) = Function.update S .x tl := by
        funext k; by_cases h1 : k = dst
        · subst h1; simp [Function.update, hne, hdst]
        · simp [Function.update, h1]
      rw [hupd]
      apply reaches_step1
      simp [TM2.step, TM2.stepAux, hprog, popInto, hx]
    | true =>
      let S1 := Function.update (Function.update S .x tl) dst (true :: List.replicate k0 true)
      have hstep : TM2.step isoProg ⟨some self, v, S⟩ = some ⟨some self, { v with r4 := true, r5 := true }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, hprog, popInto, hx, hdst, S1, Function.update_of_ne hne]
      have hout1 : S1 .out = [] := by
        simp [S1, Function.update_of_ne hne_out.symm, hout]
      have hS1x : S1 .x = tl := by simp [S1, Function.update_of_ne hne.symm]
      have hS1d : S1 dst = List.replicate (k0 + 1) true := by simp [S1, List.replicate_succ]
      have hih := ih { v with r4 := true, r5 := true } S1 hout1 (k0 + 1) hS1d hS1x
      cases hp : parseUnary tl with
      | none =>
        simp only [parseUnary, hp, Option.map_none] at hih ⊢
        have htot : totalNonOut S1 ≤ totalNonOut S := by
          unfold totalNonOut
          cases dst <;> (try exact absurd rfl hne) <;> (try exact absurd rfl hne_out) <;>
            simp [S1, Function.update, hx, hdst] <;> omega
        exact reaches_weaken (reaches_chain (reaches_step1 hstep) hih) (by simp [hx]; omega)
      | some p =>
        rcases p with ⟨k, rest⟩
        simp only [parseUnary, hp, Option.map_some] at hih ⊢
        obtain ⟨v', hrest⟩ := hih
        refine ⟨v', ?_⟩
        have hupd : Function.update (Function.update S1 .x rest) dst (List.replicate (k + (k0 + 1)) true) =
            Function.update (Function.update S .x rest) dst (List.replicate (k + 1 + k0) true) := by
          funext k'; by_cases h1 : k' = dst
          · subst h1; simp [S1, show k + (k0 + 1) = k + 1 + k0 by omega]
          · by_cases h2 : k' = .x
            · subst h2; simp [S1, h1]
            · simp [S1, h1, h2]
        rw [hupd] at hrest
        exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

lemma run_phase1 (x D : List Bool) (v : St) :
    match parseUnary x with
    | none => ReachesIn ⟨some .readN, v, baseStk x D 0 0 0⟩ (some (haltList isoTM [false]))
        (2 * x.length + D.length + 25)
    | some (n, r1) =>
      match parseUnary r1 with
      | none => ReachesIn ⟨some .readN, v, baseStk x D 0 0 0⟩ (some (haltList isoTM [false]))
          (2 * x.length + D.length + 25)
      | some (s, r2) =>
        match parseUnary r2 with
        | none => ReachesIn ⟨some .readN, v, baseStk x D 0 0 0⟩ (some (haltList isoTM [false]))
            (2 * x.length + D.length + 25)
        | some (b, r3) =>
          ∃ v' : St, ReachesIn ⟨some .readN, v, baseStk x D 0 0 0⟩
            (some ⟨some .vInitW, v', baseStk r3 D n s b⟩) (x.length + 3) := by
  have hpu_len : ∀ l k r, parseUnary l = some (k, r) → k + r.length + 1 = l.length := by
    intro l; induction l with
    | nil => intro _ _ h; simp [parseUnary] at h
    | cons c tl ih =>
      cases c
      · intro k r h; simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp
      · intro k r h
        simp only [parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨k', r'⟩, hp, hEq⟩
        cases hEq
        have := ih k' r' hp; simp; omega
  have h1 := run_readUnary .n (by decide) (by decide) .readN .readS rfl v (baseStk x D 0 0 0) rfl 0 rfl
  simp only [baseStk] at h1
  cases hp1 : parseUnary x with
  | none =>
    simp only [hp1] at h1 ⊢
    exact reaches_weaken h1 (by unfold totalNonOut baseStk; simp; omega)
  | some p1 =>
    rcases p1 with ⟨n, r1⟩
    simp only [hp1, add_zero] at h1 ⊢
    obtain ⟨v1, hr1⟩ := h1
    have hS1 : Function.update (Function.update (baseStk x D 0 0 0) .x r1) .n (List.replicate n true) =
        baseStk r1 D n 0 0 := by funext k; cases k <;> simp [baseStk]
    rw [hS1] at hr1
    have hn_len := hpu_len x n r1 hp1
    have h2 := run_readUnary .s (by decide) (by decide) .readS .readB rfl v1 (baseStk r1 D n 0 0) rfl 0 rfl
    simp only [baseStk] at h2
    cases hp2 : parseUnary r1 with
    | none =>
      simp only [hp2] at h2 ⊢
      exact reaches_weaken (reaches_chain hr1 h2) (by unfold totalNonOut baseStk; simp; omega)
    | some p2 =>
      rcases p2 with ⟨s, r2⟩
      simp only [hp2, add_zero] at h2 ⊢
      obtain ⟨v2, hr2⟩ := h2
      have hS2 : Function.update (Function.update (baseStk r1 D n 0 0) .x r2) .s (List.replicate s true) =
          baseStk r2 D n s 0 := by funext k; cases k <;> simp [baseStk]
      rw [hS2] at hr2
      have hs_len := hpu_len r1 s r2 hp2
      have h3 := run_readUnary .b (by decide) (by decide) .readB .vInitW rfl v2 (baseStk r2 D n s 0) rfl 0 rfl
      simp only [baseStk] at h3
      cases hp3 : parseUnary r2 with
      | none =>
        simp only [hp3] at h3 ⊢
        exact reaches_weaken (reaches_chain hr1 (reaches_chain hr2 h3)) (by unfold totalNonOut baseStk; simp; omega)
      | some p3 =>
        rcases p3 with ⟨b, r3⟩
        simp only [hp3, add_zero] at h3 ⊢
        obtain ⟨v3, hr3⟩ := h3
        have hS3 : Function.update (Function.update (baseStk r2 D n s 0) .x r3) .b (List.replicate b true) =
            baseStk r3 D n s b := by funext k; cases k <;> simp [baseStk]
        rw [hS3] at hr3
        have hb_len := hpu_len r2 b r3 hp3
        exact ⟨v3, reaches_weaken (reaches_chain hr1 (reaches_chain hr2 hr3)) (by omega)⟩

/- ## 7. Shared `readBinCap` Subroutine (`rbcStart .. rbcRestB`) -/

def bitsToNatFrom (acc : ℕ) (l : List Bool) : ℕ :=
  l.foldl (fun a b => 2 * a + cond b 1 0) acc

lemma bitsToNatFrom_zero (l : List Bool) : bitsToNatFrom 0 l = bitsToNat l := rfl
lemma bitsToNatFrom_nil (acc : ℕ) : bitsToNatFrom acc [] = acc := rfl
lemma bitsToNatFrom_cons (acc : ℕ) (c : Bool) (tl : List Bool) :
    bitsToNatFrom acc (c :: tl) = bitsToNatFrom (2 * acc + cond c 1 0) tl := rfl

lemma bitsToNatFrom_ge (acc : ℕ) (l : List Bool) : acc ≤ bitsToNatFrom acc l := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons c tl ih =>
    rw [bitsToNatFrom_cons]
    exact le_trans (by omega) (ih _)

/-- Doubling loop `rbcDbl1`: doubles `a'` (`m` elements) + adds `v.r4` into `a`, popping from `w` into `w'`. -/
lemma run_rbcDbl_loop (m : ℕ) :
    ∀ (p : ℕ) (w w' : List Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_ha : S .a = List.replicate p true)
      (_ha' : S .a' = List.replicate m true)
      (_hw : S .w = w)
      (_hw' : S .w' = w'),
      if 2 * m + cond v.r4 1 0 < w.length then
        ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧ v'.ret = v.ret ∧
          ReachesIn ⟨some .rbcDbl1, v, S⟩
            (some ⟨some .rbcBit, v',
              Function.update (Function.update (Function.update (Function.update S
                .a (List.replicate (p + 2 * m + cond v.r4 1 0) true))
                .a' [])
                .w (w'.reverse ++ w))
                .w' []⟩)
            (2 * m + (2 * m + cond v.r4 1 0 + w'.length) + 4)
      else
        ReachesIn ⟨some .rbcDbl1, v, S⟩ (some (haltList isoTM [false]))
          (totalNonOut S + 3 * w.length + 25) := by
  induction m with
  | zero =>
    intro p w w' v S hout ha ha' hw hw'
    cases hr4 : v.r4 with
    | false =>
      simp only [Nat.mul_zero, zero_add, Bool.cond_false]
      have hstep1 : TM2.step isoProg ⟨some .rbcDbl1, v, S⟩ =
          some ⟨some .rbcCheck, { v with r5 := false }, S⟩ := by
        have hupd : Function.update S .a' [] = S := Function.update_eq_self_iff.mpr ha'.symm
        simp [TM2.step, TM2.stepAux, isoProg, ha', hr4, hupd]
      cases w with
      | nil =>
        simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
        have hstep2 : TM2.step isoProg ⟨some .rbcCheck, { v with r5 := false }, S⟩ =
            some ⟨some .reject, { v with r5 := false }, S⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, hw]
        exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
          (reaches_chain (reaches_step1 hstep2) (run_reject _ S hout))) (by omega)
      | cons wt wtl =>
        simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte]
        have hstep2 : TM2.step isoProg ⟨some .rbcCheck, { v with r5 := false }, S⟩ =
            some ⟨some .rbcRestW, { v with r5 := true }, S⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, hw]
        obtain ⟨v', h0, h1, h2, h3, _, hret, hmv⟩ := run_moveLoop .w' .w (by decide) .rbcRestW .rbcBit rfl { v with r5 := true } S
        refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
        have hupd : Function.update (Function.update S .w' []) .w ((S .w').reverse ++ S .w) =
            Function.update (Function.update (Function.update (Function.update S
              .a (List.replicate (p + 0) true)) .a' []) .w (w'.reverse ++ wt :: wtl)) .w' [] := by
          funext k; cases k <;> simp [Function.update, ha, ha', hw, hw']
        rw [hupd] at hmv
        exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
          (reaches_chain (reaches_step1 hstep2) hmv)) (by simp [hw']; omega)
    | true =>
      simp only [Nat.mul_zero, zero_add, Bool.cond_true]
      cases w with
      | nil =>
        simp only [List.length_nil, show ¬ (1 < 0) by omega, ↓reduceIte]
        have hstep1 : TM2.step isoProg ⟨some .rbcDbl1, v, S⟩ =
            some ⟨some .reject, { v with r5 := false }, S⟩ := by
          have hupd : Function.update S .a' [] = S := Function.update_eq_self_iff.mpr ha'.symm
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha', hr4, hw, hupd]
        exact reaches_weaken (reaches_chain (reaches_step1 hstep1) (run_reject _ S hout)) (by omega)
      | cons wt wtl =>
        let S1 := Function.update (Function.update (Function.update S .w wtl) .w' (wt :: w')) .a (true :: List.replicate p true)
        have hstep1 : TM2.step isoProg ⟨some .rbcDbl1, v, S⟩ =
            some ⟨some .rbcCheck, { v with r5 := wt }, S1⟩ := by
          have hupd : Function.update S .a' [] = S := Function.update_eq_self_iff.mpr ha'.symm
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha', hr4, hw, hw', ha, hupd, S1]
        have hout1 : S1 .out = [] := by simp [S1, hout]
        cases wtl with
        | nil =>
          simp only [List.length_cons, List.length_nil, show ¬ (1 < 1) by omega, ↓reduceIte]
          have hstep2 : TM2.step isoProg ⟨some .rbcCheck, { v with r5 := wt }, S1⟩ =
              some ⟨some .reject, { v with r5 := false }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, S1]
          have htot : totalNonOut S1 ≤ totalNonOut S + 1 := by
            unfold totalNonOut; simp [S1, hw, hw', ha]; omega
          exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
            (reaches_chain (reaches_step1 hstep2) (run_reject _ S1 hout1))) (by omega)
        | cons wt2 wtl2 =>
          simp only [List.length_cons, show 1 < wtl2.length + 1 + 1 by omega, ↓reduceIte]
          have hstep2 : TM2.step isoProg ⟨some .rbcCheck, { v with r5 := wt }, S1⟩ =
              some ⟨some .rbcRestW, { v with r5 := true }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, S1]
          obtain ⟨v', h0, h1, h2, h3, _, hret, hmv⟩ := run_moveLoop .w' .w (by decide) .rbcRestW .rbcBit rfl { v with r5 := true } S1
          refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
          have hupd : Function.update (Function.update S1 .w' []) .w ((S1 .w').reverse ++ S1 .w) =
              Function.update (Function.update (Function.update (Function.update S
                .a (List.replicate (p + 1) true)) .a' []) .w (w'.reverse ++ wt :: wt2 :: wtl2)) .w' [] := by
            funext k; cases k <;> simp [S1, Function.update, ha', List.replicate_succ, List.reverse_cons, List.append_assoc]
          rw [hupd] at hmv
          exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
            (reaches_chain (reaches_step1 hstep2) hmv)) (by simp [S1]; omega)
  | succ m ih =>
    intro p w w' v S hout ha ha' hw hw'
    cases w with
    | nil =>
      simp only [List.length_nil, Nat.not_lt_zero, ↓reduceIte]
      let S1 := Function.update S .a' (List.replicate m true)
      have hstep1 : TM2.step isoProg ⟨some .rbcDbl1, v, S⟩ =
          some ⟨some .reject, { v with r5 := false }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha', List.replicate_succ, hw, S1]
      have htot : totalNonOut S1 ≤ totalNonOut S := by
        unfold totalNonOut; simp [S1, ha']
      exact reaches_weaken (reaches_chain (reaches_step1 hstep1) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
    | cons wt1 wtl1 =>
      let S1 := Function.update (Function.update (Function.update (Function.update S
        .a' (List.replicate m true)) .w wtl1) .w' (wt1 :: w')) .a (true :: List.replicate p true)
      have hstep1 : TM2.step isoProg ⟨some .rbcDbl1, v, S⟩ =
          some ⟨some .rbcDbl2, { v with r5 := wt1 }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha', List.replicate_succ, hw, hw', ha, S1]
      cases wtl1 with
      | nil =>
        have hnot : ¬ (2 * (m + 1) + cond v.r4 1 0 < [wt1].length) := by simp
        rw [if_neg hnot]
        have hstep2 : TM2.step isoProg ⟨some .rbcDbl2, { v with r5 := wt1 }, S1⟩ =
            some ⟨some .reject, { v with r5 := false }, S1⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, S1]
        have htot : totalNonOut S1 ≤ totalNonOut S := by
          unfold totalNonOut; simp [S1, ha', hw, hw', ha]; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
          (reaches_chain (reaches_step1 hstep2) (run_reject _ S1 (by simp [S1, hout])))) (by omega)
      | cons wt2 wtl2 =>
        let S2 := Function.update (Function.update (Function.update S1
          .w wtl2) .w' (wt2 :: wt1 :: w')) .a (true :: true :: List.replicate p true)
        have hstep2 : TM2.step isoProg ⟨some .rbcDbl2, { v with r5 := wt1 }, S1⟩ =
            some ⟨some .rbcDbl1, { v with r5 := wt2 }, S2⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, S1, S2]
        have hih := ih (p + 2) wtl2 (wt2 :: wt1 :: w') { v with r5 := wt2 } S2
          (by simp [S2, S1, hout])
          (by simp [S2, List.replicate_succ])
          (by simp [S2, S1])
          (by simp [S2])
          (by simp [S2])
        have hcond : (2 * (m + 1) + cond v.r4 1 0 < (wt1 :: wt2 :: wtl2).length) ↔
            (2 * m + cond ({ v with r5 := wt2 } : St).r4 1 0 < wtl2.length) := by
          simp; omega
        by_cases hlt : 2 * m + cond ({ v with r5 := wt2 } : St).r4 1 0 < wtl2.length
        · rw [if_pos (hcond.mpr hlt)]
          rw [if_pos hlt] at hih
          obtain ⟨v', h0, h1, h2, h3, hret, hrest⟩ := hih
          refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
          have hupd : Function.update (Function.update (Function.update (Function.update S2
              .a (List.replicate (p + 2 + 2 * m + cond ({ v with r5 := wt2 } : St).r4 1 0) true))
              .a' []) .w ((wt2 :: wt1 :: w').reverse ++ wtl2)) .w' [] =
            Function.update (Function.update (Function.update (Function.update S
              .a (List.replicate (p + 2 * (m + 1) + cond v.r4 1 0) true))
              .a' []) .w (w'.reverse ++ wt1 :: wt2 :: wtl2)) .w' [] := by
            funext k; cases k <;> simp [S2, S1, Function.update, List.reverse_cons, List.append_assoc,
              show p + 2 + 2 * m + cond v.r4 1 0 = p + 2 * (m + 1) + cond v.r4 1 0 by omega]
          rw [hupd] at hrest
          exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
            (reaches_chain (reaches_step1 hstep2) hrest)) (by simp; omega)
        · rw [if_neg (fun h => hlt (hcond.mp h))]
          rw [if_neg hlt] at hih
          have htot : totalNonOut S2 ≤ totalNonOut S + 1 := by
            unfold totalNonOut; simp [S2, S1, ha', hw, hw', ha]; omega
          exact reaches_weaken (reaches_chain (reaches_step1 hstep1)
            (reaches_chain (reaches_step1 hstep2) hih)) (by simp; omega)

lemma run_rbcBit_loop (rem : ℕ) :
    ∀ (done acc : ℕ) (w d d' : List Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_hacc_lt : acc < w.length)
      (_ha : S .a = List.replicate acc true)
      (_ha' : S .a' = [])
      (_hb : S .b = List.replicate rem true)
      (_hb' : S .b' = List.replicate done true)
      (_hd : S .d = d)
      (_hd' : S .d' = d')
      (_hw : S .w = w)
      (_hw' : S .w' = []),
      if rem ≤ d.length ∧ bitsToNatFrom acc (d.take rem) < w.length then
        ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧ v'.ret = v.ret ∧
          ReachesIn ⟨some .rbcBit, v, S⟩
            (some ⟨some (rbcDispatch v.ret), v',
              Function.update (Function.update (Function.update (Function.update (Function.update S
                .a (List.replicate (bitsToNatFrom acc (d.take rem)) true))
                .b (List.replicate (done + rem) true))
                .b' [])
                .d (d.drop rem))
                .d' ((d.take rem).reverse ++ d')⟩)
            (rem * (5 * w.length + 10) + done + 3)
      else
        ReachesIn ⟨some .rbcBit, v, S⟩ (some (haltList isoTM [false]))
          (totalNonOut S + (rem + 1) * (7 * w.length + 15) + 30) := by
  induction rem with
  | zero =>
    intro done acc w d d' v S hout hacc_lt ha ha' hb hb' hd hd' hw hw'
    simp only [Nat.zero_le, List.take_zero, bitsToNatFrom_nil, hacc_lt, and_self, ↓reduceIte,
      add_zero, List.drop_zero, List.reverse_nil, List.nil_append]
    have hstep1 : TM2.step isoProg ⟨some .rbcBit, v, S⟩ =
        some ⟨some .rbcRestB, { v with r5 := false }, S⟩ := by
      have hupd : Function.update S .b [] = S := Function.update_eq_self_iff.mpr hb.symm
      simp [TM2.step, TM2.stepAux, isoProg, hb, hupd]
    have hrestB : ∀ (k0 k1 : ℕ) (v0 : St) (S0 : K → List Bool),
        S0 .b' = List.replicate k0 true → S0 .b = List.replicate k1 true →
        ∃ v' : St, v'.r0 = v0.r0 ∧ v'.r1 = v0.r1 ∧ v'.r2 = v0.r2 ∧ v'.r3 = v0.r3 ∧ v'.ret = v0.ret ∧
          ReachesIn ⟨some .rbcRestB, v0, S0⟩
            (some ⟨some (rbcDispatch v0.ret), v',
              Function.update (Function.update S0 .b' []) .b (List.replicate (k0 + k1) true)⟩)
            (k0 + 1) := by
      intro k0; induction k0 with
      | zero =>
        intro k1 v0 S0 hb'0 hb0
        refine ⟨{ v0 with r5 := false }, rfl, rfl, rfl, rfl, rfl, ?_⟩
        have hupd : Function.update (Function.update S0 .b' []) .b (List.replicate (0 + k1) true) = S0 := by
          funext k; cases k <;> simp [Function.update, hb'0, hb0]
        rw [hupd]
        apply reaches_step1
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, hb'0]
      | succ k0 ih0 =>
        intro k1 v0 S0 hb'0 hb0
        let S0' := Function.update (Function.update S0 .b' (List.replicate k0 true)) .b (true :: List.replicate k1 true)
        have hst : TM2.step isoProg ⟨some .rbcRestB, v0, S0⟩ =
            some ⟨some .rbcRestB, { v0 with r5 := true }, S0'⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, hb'0, hb0, List.replicate_succ, S0']
        obtain ⟨v', h0, h1, h2, h3, hret, hr⟩ := ih0 (k1 + 1) { v0 with r5 := true } S0'
          (by simp [S0']) (by simp [S0', List.replicate_succ])
        refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
        have hupd : Function.update (Function.update S0' .b' []) .b (List.replicate (k0 + (k1 + 1)) true) =
            Function.update (Function.update S0 .b' []) .b (List.replicate (k0 + 1 + k1) true) := by
          funext k; cases k <;> simp [S0', Function.update, show k0 + (k1 + 1) = k0 + 1 + k1 by omega]
        rw [hupd] at hr
        exact reaches_weaken (reaches_chain (reaches_step1 hst) hr) (by omega)
    obtain ⟨v', h0, h1, h2, h3, hret, hrb⟩ := hrestB done 0 { v with r5 := false } S hb' hb
    refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
    have hupd : Function.update (Function.update S .b' []) .b (List.replicate (done + 0) true) =
        Function.update (Function.update (Function.update (Function.update (Function.update S
          .a (List.replicate acc true)) .b (List.replicate done true)) .b' []) .d d) .d' d' := by
      funext k; cases k <;> simp [Function.update, ha, hd, hd']
    rw [hupd] at hrb
    exact reaches_weaken (reaches_chain (reaches_step1 hstep1) hrb) (by omega)
  | succ rem ih =>
    intro done acc w d d' v S hout hacc_lt ha ha' hb hb' hd hd' hw hw'
    cases d with
    | nil =>
      simp only [List.length_nil, show ¬ (rem + 1 ≤ 0) by omega, false_and, ↓reduceIte]
      let S1 := Function.update (Function.update S .b (List.replicate rem true)) .b' (true :: List.replicate done true)
      have hstep1 : TM2.step isoProg ⟨some .rbcBit, v, S⟩ =
          some ⟨some .reject, { v with r5 := false }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, hb, hb', hd, List.replicate_succ, S1]
      have htot : totalNonOut S1 ≤ totalNonOut S := by
        unfold totalNonOut; simp [S1, hb, hb']; omega
      exact reaches_weaken (reaches_chain (reaches_step1 hstep1) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
    | cons bit dtl =>
      let S1 := Function.update (Function.update (Function.update (Function.update S
        .b (List.replicate rem true)) .b' (true :: List.replicate done true)) .d dtl) .d' (bit :: d')
      have hstep1 : TM2.step isoProg ⟨some .rbcBit, v, S⟩ =
          some ⟨some .rbcMoveA, { v with r4 := bit, r5 := true }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, hb, hb', hd, hd', List.replicate_succ, S1]
      obtain ⟨v1, h10, h11, h12, h13, h14, h1ret, hmvA⟩ :=
        run_moveLoop .a .a' (by decide) .rbcMoveA .rbcDbl1 rfl { v with r4 := bit, r5 := true } S1
      let S2 := Function.update (Function.update S1 .a []) .a' ((S1 .a).reverse ++ S1 .a')
      have hS2a' : S2 .a' = List.replicate acc true := by
        simp [S2, S1, ha, ha']
      have hdbl := run_rbcDbl_loop acc 0 w [] v1 S2
        (by simp [S2, S1, hout]) (by simp [S2]) hS2a' (by simp [S2, S1, hw]) (by simp [S2, S1, hw'])
      have hv1r4 : v1.r4 = bit := h14
      rw [hv1r4] at hdbl
      by_cases hlt1 : 2 * acc + cond bit 1 0 < w.length
      · rw [if_pos hlt1] at hdbl
        obtain ⟨v2, h20, h21, h22, h23, h2ret, hdbl_reach⟩ := hdbl
        let S3 := Function.update (Function.update (Function.update (Function.update S2
          .a (List.replicate (0 + 2 * acc + cond bit 1 0) true)) .a' []) .w (([] : List Bool).reverse ++ w)) .w' []
        have hih := ih (done + 1) (2 * acc + cond bit 1 0) w dtl (bit :: d') v2 S3
          (by simp [S3, S2, S1, hout]) hlt1
          (by simp [S3]) (by simp [S3])
          (by simp [S3, S2, S1]) (by simp [S3, S2, S1, List.replicate_succ])
          (by simp [S3, S2, S1]) (by simp [S3, S2, S1])
          (by simp [S3]) (by simp [S3])
        have hcond : (rem + 1 ≤ (bit :: dtl).length ∧ bitsToNatFrom acc ((bit :: dtl).take (rem + 1)) < w.length) ↔
            (rem ≤ dtl.length ∧ bitsToNatFrom (2 * acc + cond bit 1 0) (dtl.take rem) < w.length) := by
          simp [bitsToNatFrom_cons]
        by_cases hok : rem ≤ dtl.length ∧ bitsToNatFrom (2 * acc + cond bit 1 0) (dtl.take rem) < w.length
        · rw [if_pos (hcond.mpr hok)]
          rw [if_pos hok] at hih
          obtain ⟨v3, h30, h31, h32, h33, h3ret, hrest⟩ := hih
          refine ⟨v3, by rw [h30, h20, h10], by rw [h31, h21, h11], by rw [h32, h22, h12],
            by rw [h33, h23, h13], by rw [h3ret, h2ret, h1ret], ?_⟩
          have hret_eq : v2.ret = v.ret := by rw [h2ret, h1ret]
          rw [hret_eq] at hrest
          have hupd : Function.update (Function.update (Function.update (Function.update (Function.update S3
              .a (List.replicate (bitsToNatFrom (2 * acc + cond bit 1 0) (dtl.take rem)) true))
              .b (List.replicate (done + 1 + rem) true)) .b' [])
              .d (dtl.drop rem)) .d' ((dtl.take rem).reverse ++ bit :: d') =
            Function.update (Function.update (Function.update (Function.update (Function.update S
              .a (List.replicate (bitsToNatFrom acc ((bit :: dtl).take (rem + 1))) true))
              .b (List.replicate (done + (rem + 1)) true)) .b' [])
              .d ((bit :: dtl).drop (rem + 1))) .d' (((bit :: dtl).take (rem + 1)).reverse ++ d') := by
            funext k; cases k <;> simp [S3, S2, S1, Function.update, ha', hw, hw',
              bitsToNatFrom_cons, List.reverse_cons, List.append_assoc,
              show done + 1 + rem = done + (rem + 1) by omega]
          rw [hupd] at hrest
          have hchain := reaches_chain (reaches_step1 hstep1) (reaches_chain hmvA (reaches_chain hdbl_reach hrest))
          refine reaches_weaken hchain ?_
          have hS1a : (S1 .a).length = acc := by simp [S1, ha]
          rw [hS1a]
          have : 2 * acc + cond bit 1 0 < w.length := hlt1
          have : rem * (5 * w.length + 10) + (done + 1) + 3 + (2 * acc + (2 * acc + cond bit 1 0 + 0) + 4) + (acc + 1) + 1 ≤
              (rem + 1) * (5 * w.length + 10) + done + 3 := by
            have : (rem + 1) * (5 * w.length + 10) = rem * (5 * w.length + 10) + (5 * w.length + 10) := by ring
            omega
          simp only [List.length_nil] at *
          omega
        · rw [if_neg (fun h => hok (hcond.mp h))]
          rw [if_neg hok] at hih
          have htot3 : totalNonOut S3 ≤ totalNonOut S + w.length := by
            unfold totalNonOut
            simp [S3, S2, S1, ha, ha', hb, hb', hd, hd', hw, hw']
            omega
          have hchain := reaches_chain (reaches_step1 hstep1) (reaches_chain hmvA (reaches_chain hdbl_reach hih))
          refine reaches_weaken hchain ?_
          have hS1a : (S1 .a).length = acc := by simp [S1, ha]
          rw [hS1a]
          have hmul : (rem + 1 + 1) * (7 * w.length + 15) = (rem + 1) * (7 * w.length + 15) + (7 * w.length + 15) := by ring
          simp only [List.length_nil] at *
          omega
      · have hnot : ¬ (rem + 1 ≤ (bit :: dtl).length ∧ bitsToNatFrom acc ((bit :: dtl).take (rem + 1)) < w.length) := by
          intro ⟨_, hlt⟩
          simp only [List.take_succ_cons, bitsToNatFrom_cons] at hlt
          have := bitsToNatFrom_ge (2 * acc + cond bit 1 0) (dtl.take rem)
          omega
        rw [if_neg hnot]
        rw [if_neg hlt1] at hdbl
        have htot2 : totalNonOut S2 ≤ totalNonOut S := by
          unfold totalNonOut; simp [S2, S1, ha, ha', hb, hb', hd, hd']
          omega
        have hchain := reaches_chain (reaches_step1 hstep1) (reaches_chain hmvA hdbl)
        refine reaches_weaken hchain ?_
        have hS1a : (S1 .a).length = acc := by simp [S1, ha]
        rw [hS1a]
        have hmul : (rem + 1 + 1) * (7 * w.length + 15) = (rem + 1) * (7 * w.length + 15) + (7 * w.length + 15) := by ring
        omega

/-- Full `readBinCap` specification starting at `.rbcStart`. -/
lemma run_rbc (b : ℕ) (w d d' : List Bool) (v : St) (S : K → List Bool)
    (hout : S .out = [])
    (ha : S .a = []) (ha' : S .a' = [])
    (hb : S .b = List.replicate b true) (hb' : S .b' = [])
    (hd : S .d = d) (hd' : S .d' = d')
    (hw : S .w = w) (hw' : S .w' = []) :
    if b ≤ d.length ∧ bitsToNat (d.take b) < w.length then
      ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧ v'.ret = v.ret ∧
        ReachesIn ⟨some .rbcStart, v, S⟩
          (some ⟨some (rbcDispatch v.ret), v',
            Function.update (Function.update (Function.update S
              .a (List.replicate (bitsToNat (d.take b)) true))
              .d (d.drop b))
              .d' ((d.take b).reverse ++ d')⟩)
          (b * (5 * w.length + 10) + 4)
    else
      ReachesIn ⟨some .rbcStart, v, S⟩ (some (haltList isoTM [false]))
        (totalNonOut S + (b + 1) * (7 * w.length + 15) + 31) := by
  cases w with
  | nil =>
    simp only [List.length_nil, Nat.not_lt_zero, and_false, ↓reduceIte]
    have hstep : TM2.step isoProg ⟨some .rbcStart, v, S⟩ =
        some ⟨some .reject, { v with r5 := false }, S⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, hw]
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) (run_reject _ S hout)) (by omega)
  | cons wt wtl =>
    have hstep : TM2.step isoProg ⟨some .rbcStart, v, S⟩ =
        some ⟨some .rbcBit, { v with r5 := true }, S⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, hw]
    have hloop := run_rbcBit_loop b 0 0 (wt :: wtl) d d' { v with r5 := true } S
      hout (by simp) ha ha' hb hb' hd hd' hw hw'
    rw [bitsToNatFrom_zero] at hloop
    by_cases hok : b ≤ d.length ∧ bitsToNat (d.take b) < (wt :: wtl).length
    · rw [if_pos hok]
      rw [if_pos hok] at hloop
      obtain ⟨v', h0, h1, h2, h3, hret, hreach⟩ := hloop
      refine ⟨v', h0, h1, h2, h3, hret, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update (Function.update S
          .a (List.replicate (bitsToNat (d.take b)) true))
          .b (List.replicate (0 + b) true)) .b' []) .d (d.drop b)) .d' ((d.take b).reverse ++ d') =
        Function.update (Function.update (Function.update S
          .a (List.replicate (bitsToNat (d.take b)) true))
          .d (d.drop b)) .d' ((d.take b).reverse ++ d') := by
        funext k; cases k <;> simp [Function.update, hb, hb']
      rw [hupd] at hreach
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hreach) (by omega)
    · rw [if_neg hok]
      rw [if_neg hok] at hloop
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hloop) (by omega)

/- ## 8. Phase 2: Verifying `validEnc n s b D` -/

def validGates (n b : ℕ) : ℕ → ℕ → List Bool → Bool
  | i, 0, d => decide (d.length = b) && decide (bitsToNat (d.take b) < n + i)
  | i, rem + 1, d =>
      decide (4 ≤ d.length) &&
      decide (b ≤ (d.drop 4).length) &&
      decide (bitsToNat ((d.drop 4).take b) < n + i) &&
      decide (b ≤ (d.drop (4 + b)).length) &&
      decide (bitsToNat ((d.drop (4 + b)).take b) < n + i) &&
      validGates n b (i + 1) rem (d.drop (4 + 2 * b))

lemma validGates_eq (n b : ℕ) : ∀ (rem i : ℕ) (d : List Bool),
    validGates n b i rem d =
      (decide (d.length = rem * (4 + 2 * b) + b) &&
       decide (bitsToNat ((d.drop (rem * (4 + 2 * b))).take b) < n + i + rem) &&
       (List.range rem).all fun j =>
         let g := decodeGate b ((d.drop (j * (4 + 2 * b))).take (4 + 2 * b))
         decide (g.2.1 < n + i + j ∧ g.2.2 < n + i + j)) := by
  intro rem; induction rem with
  | zero =>
    intro i d
    simp [validGates]
  | succ rem ih =>
    intro i d
    apply Bool.eq_iff_iff.mpr
    simp only [validGates, ih (i + 1) (d.drop (4 + 2 * b)), Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, List.length_drop, List.drop_drop]
    have hmul : (rem + 1) * (4 + 2 * b) = (4 + 2 * b) + rem * (4 + 2 * b) := by ring
    have hadd : n + i + (rem + 1) = n + (i + 1) + rem := by omega
    have hchunk : ∀ (k : ℕ) (l : List Bool),
        (decodeGate b ((l.drop (k * (4 + 2 * b))).take (4 + 2 * b))).2.1 =
          bitsToNat ((l.drop (k * (4 + 2 * b) + 4)).take b) ∧
        (decodeGate b ((l.drop (k * (4 + 2 * b))).take (4 + 2 * b))).2.2 =
          bitsToNat ((l.drop (k * (4 + 2 * b) + 4 + b)).take b) := by
      intro k l
      simp only [decodeGate, List.drop_take, List.take_take, List.drop_drop]
      constructor
      · congr 2; omega
      · congr 2
        · omega
        · congr 1; omega
    constructor
    · rintro ⟨⟨⟨⟨⟨h4, hb1⟩, hw1⟩, hb2⟩, hw2⟩, ⟨hLen, hOut⟩, hRest⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · omega
      · rw [hmul, hadd]; exact hOut
      · intro j hj
        cases j with
        | zero =>
          rcases hchunk 0 d with ⟨h1, h2⟩
          simp only [zero_mul, zero_add, add_zero] at h1 h2 ⊢
          rw [h1, h2]; exact ⟨hw1, hw2⟩
        | succ j =>
          have hj' : j < rem := by omega
          have hRj := hRest j hj'
          have hidx : 4 + 2 * b + j * (4 + 2 * b) = (j + 1) * (4 + 2 * b) := by ring
          have he3 : n + (i + 1) + j = n + i + (j + 1) := by omega
          rw [hidx, he3] at hRj
          exact hRj
    · rintro ⟨⟨hLen, hOut⟩, hAll⟩
      have h0 := hAll 0 (by omega)
      rcases hchunk 0 d with ⟨h1, h2⟩
      simp only [zero_mul, zero_add, add_zero] at h1 h2 h0
      rw [h1, h2] at h0
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, h0.1⟩, by omega⟩, h0.2⟩, ⟨by omega, ?_⟩, ?_⟩
      · rw [hmul, hadd] at hOut; exact hOut
      · intro j hj
        have hRj := hAll (j + 1) (by omega)
        have hidx : 4 + 2 * b + j * (4 + 2 * b) = (j + 1) * (4 + 2 * b) := by ring
        have he3 : n + (i + 1) + j = n + i + (j + 1) := by omega
        rw [hidx, he3]
        exact hRj

lemma validGates_eq_validEnc (n s b : ℕ) (D : List Bool) :
    validGates n b 0 s D = validEnc n s b D := by
  rw [validGates_eq]
  simp only [validEnc, encLen, decodeCircuit, add_zero]
  rfl

/-- Helper for clearing `a` and jumping to `.rbcStart` with `ret := 1` (`vAfterW1`). -/
lemma run_vAfterW1 (k : ℕ) (v : St) (S : K → List Bool) (ha : S .a = List.replicate k true) :
    ∃ v' : St, ReachesIn ⟨some .vAfterW1, v, S⟩
      (some ⟨some .rbcStart, { v' with ret := 1 }, Function.update S .a []⟩) (k + 1) := by
  induction k generalizing v S with
  | zero =>
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update S .a [] = S := Function.update_eq_self_iff.mpr ha.symm
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, ha, hupd]
  | succ k ih =>
    let S1 := Function.update S .a (List.replicate k true)
    have hstep : TM2.step isoProg ⟨some .vAfterW1, v, S⟩ =
        some ⟨some .vAfterW1, { v with r5 := true }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, ha, List.replicate_succ, S1]
    obtain ⟨v', hrest⟩ := ih { v with r5 := true } S1 (by simp [S1])
    refine ⟨v', ?_⟩
    have hupd : Function.update S1 .a [] = Function.update S .a [] := by simp [S1, Function.update_idem]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

/-- Helper for clearing `a`, pushing `true` to `w`, and jumping to `.vGateLoop` (`vAfterW2`). -/
lemma run_vAfterW2 (k : ℕ) (v : St) (S : K → List Bool) (ha : S .a = List.replicate k true) :
    ∃ v' : St, ReachesIn ⟨some .vAfterW2, v, S⟩
      (some ⟨some .vGateLoop, v', Function.update (Function.update S .a []) .w (true :: S .w)⟩) (k + 1) := by
  induction k generalizing v S with
  | zero =>
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update S .a [] = S := Function.update_eq_self_iff.mpr ha.symm
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, ha, hupd]
  | succ k ih =>
    let S1 := Function.update S .a (List.replicate k true)
    have hstep : TM2.step isoProg ⟨some .vAfterW2, v, S⟩ =
        some ⟨some .vAfterW2, { v with r5 := true }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, ha, List.replicate_succ, S1]
    obtain ⟨v', hrest⟩ := ih { v with r5 := true } S1 (by simp [S1])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S1 .a []) .w (true :: S1 .w) =
        Function.update (Function.update S .a []) .w (true :: S .w) := by
      funext k'; cases k' <;> simp [S1, Function.update]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

/-- Helper for restoring `s' -> s` and jumping to `.rbcStart` with `ret := 2` (`vRestS`). -/
lemma run_vRestS (k0 : ℕ) : ∀ (k1 : ℕ) (v : St) (S : K → List Bool),
    S .s' = List.replicate k0 true → S .s = List.replicate k1 true →
    ∃ v' : St, ReachesIn ⟨some .vRestS, v, S⟩
      (some ⟨some .rbcStart, { v' with ret := 2 },
        Function.update (Function.update S .s' []) .s (List.replicate (k0 + k1) true)⟩) (k0 + 1) := by
  induction k0 with
  | zero =>
    intro k1 v S hs' hs
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update (Function.update S .s' []) .s (List.replicate (0 + k1) true) = S := by
      funext k; cases k <;> simp [Function.update, hs', hs]
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs']
  | succ k0 ih =>
    intro k1 v S hs' hs
    let S1 := Function.update (Function.update S .s' (List.replicate k0 true)) .s (true :: List.replicate k1 true)
    have hstep : TM2.step isoProg ⟨some .vRestS, v, S⟩ =
        some ⟨some .vRestS, { v with r5 := true }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs', hs, List.replicate_succ, S1]
    obtain ⟨v', hrest⟩ := ih (k1 + 1) { v with r5 := true } S1 (by simp [S1]) (by simp [S1, List.replicate_succ])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S1 .s' []) .s (List.replicate (k0 + (k1 + 1)) true) =
        Function.update (Function.update S .s' []) .s (List.replicate (k0 + 1 + k1) true) := by
      funext k; cases k <;> simp [S1, Function.update, show k0 + (k1 + 1) = k0 + 1 + k1 by omega]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

/-- Main gate loop for Phase 2 (`vGateLoop .. vRewD`). -/
lemma run_vGateLoop (n b : ℕ) (rem : ℕ) :
    ∀ (done : ℕ) (d d' : List Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_ha : S .a = []) (_ha' : S .a' = [])
      (_hb : S .b = List.replicate b true) (_hb' : S .b' = [])
      (_hs : S .s = List.replicate rem true) (_hs' : S .s' = List.replicate done true)
      (_hd : S .d = d) (_hd' : S .d' = d')
      (_hw : S .w = List.replicate (n + done) true) (_hw' : S .w' = []),
      let lim := n + done + rem
      let B := (rem + 1) * (2 * (b + 1) * (7 * lim + 15) + 4 * lim + 40) + done + d.length + d'.length + 40
      if validGates n b done rem d then
        ∃ v' : St, ReachesIn ⟨some .vGateLoop, v, S⟩
          (some ⟨some .yLoop, v',
            Function.update (Function.update (Function.update (Function.update (Function.update S
              .s (List.replicate (done + rem) true)) .s' []) .w []) .d (d'.reverse ++ d)) .d' []⟩) B
      else
        ReachesIn ⟨some .vGateLoop, v, S⟩ (some (haltList isoTM [false])) (totalNonOut S + B) := by
  induction rem with
  | zero =>
    intro done d d' v S hout ha ha' hb hb' hs hs' hd hd' hw hw'
    dsimp only
    have hstep1 : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ =
        some ⟨some .vRestS, { v with r5 := false }, S⟩ := by
      have hupd : Function.update S .s [] = S := Function.update_eq_self_iff.mpr hs.symm
      simp [TM2.step, TM2.stepAux, isoProg, hs, hupd]
    obtain ⟨v1, hrestS⟩ := run_vRestS done 0 { v with r5 := false } S hs' hs
    let S1 := Function.update (Function.update S .s' []) .s (List.replicate (done + 0) true)
    have hrbc := run_rbc b (List.replicate (n + done) true) d d' { v1 with ret := 2 } S1
      (by simp [S1, hout]) (by simp [S1, ha]) (by simp [S1, ha'])
      (by simp [S1, hb]) (by simp [S1, hb']) (by simp [S1, hd]) (by simp [S1, hd'])
      (by simp [S1, hw]) (by simp [S1, hw'])
    simp only [List.length_replicate] at hrbc
    by_cases h1 : b ≤ d.length ∧ bitsToNat (d.take b) < n + done
    · rw [if_pos h1] at hrbc
      obtain ⟨v2, _, _, _, _, _, hrbc_r⟩ := hrbc
      simp only [rbcDispatch] at hrbc_r
      let S2 := Function.update (Function.update (Function.update S1
        .a (List.replicate (bitsToNat (d.take b)) true)) .d (d.drop b)) .d' ((d.take b).reverse ++ d')
      obtain ⟨v3, _, _, _, _, _, _, hclrA⟩ := run_clearLoop .a .vAfterOut .vCheckDEmpty rfl v2 S2
      let S3 := Function.update S2 .a []
      cases hdrop : d.drop b with
      | nil =>
        have hlen_eq : d.length = b := by
          have := List.drop_eq_nil_iff.mp hdrop; omega
        have hvg : validGates n b done 0 d = true := by
          simp [validGates, hlen_eq, h1.2]
        rw [if_pos hvg]
        have hstep_chk : TM2.step isoProg ⟨some .vCheckDEmpty, v3, S3⟩ =
            some ⟨some .vClrW, { v3 with r5 := false }, S3⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, S3, S2, hdrop]
        obtain ⟨v4, _, _, _, _, _, _, hclrW⟩ := run_clearLoop .w .vClrW .vRewD rfl { v3 with r5 := false } S3
        let S4 := Function.update S3 .w []
        obtain ⟨v5, _, _, _, _, _, _, hrewD⟩ := run_moveLoop .d' .d (by decide) .vRewD .yLoop rfl v4 S4
        refine ⟨v5, ?_⟩
        have hupd : Function.update (Function.update S4 .d' []) .d ((S4 .d').reverse ++ S4 .d) =
            Function.update (Function.update (Function.update (Function.update (Function.update S
              .s (List.replicate (done + 0) true)) .s' []) .w []) .d (d'.reverse ++ d)) .d' [] := by
          funext k; cases k <;> simp [S4, S3, S2, S1, Function.update, ha, hdrop, hlen_eq, List.take_of_length_le]
        rw [hupd] at hrewD
        have hchain := reaches_chain (reaches_step1 hstep1)
          (reaches_chain hrestS (reaches_chain hrbc_r (reaches_chain hclrA
            (reaches_chain (reaches_step1 hstep_chk) (reaches_chain hclrW hrewD)))))
        refine reaches_weaken hchain ?_
        have hS2a : (S2 .a).length = bitsToNat (d.take b) := by simp [S2]
        have hS3w : (S3 .w).length = n + done := by simp [S3, S2, S1, hw]
        have hS4d' : (S4 .d').length = b + d'.length := by simp [S4, S3, S2, hlen_eq]
        rw [hS2a, hS3w, hS4d']
        have hle1 : b * (5 * (n + done) + 10) ≤ 2 * (b + 1) * (7 * (n + done + 0) + 15) := by
          exact Nat.mul_le_mul (by omega) (by omega)
        have hle2 : bitsToNat (d.take b) < n + done := h1.2
        have hle3 : b = d.length := hlen_eq.symm
        omega
      | cons c ctl =>
        have hlen_ne : d.length ≠ b := by
          intro heq; rw [← heq, List.drop_length] at hdrop; cases hdrop
        have hvg : validGates n b done 0 d = false := by
          simp [validGates, hlen_ne]
        rw [if_neg (by simp [hvg])]
        have hstep_chk : TM2.step isoProg ⟨some .vCheckDEmpty, v3, S3⟩ =
            some ⟨some .reject, { v3 with r5 := true }, S3⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, S3, S2, hdrop]
        have htot3 : totalNonOut S3 ≤ totalNonOut S := by
          unfold totalNonOut; simp [S3, S2, S1, ha, hs, hs', hd, hd']
          have : (d.take b).length + (d.drop b).length = d.length := by simp; omega
          omega
        have hchain := reaches_chain (reaches_step1 hstep1)
          (reaches_chain hrestS (reaches_chain hrbc_r (reaches_chain hclrA
            (reaches_chain (reaches_step1 hstep_chk) (run_reject _ S3 (by simp [S3, S2, S1, hout]))))))
        refine reaches_weaken hchain ?_
        have hS2a : (S2 .a).length = bitsToNat (d.take b) := by simp [S2]
        rw [hS2a]
        have hle1 : b * (5 * (n + done) + 10) ≤ 2 * (b + 1) * (7 * (n + done + 0) + 15) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hle2 : bitsToNat (d.take b) < n + done := h1.2
        omega
    · rw [if_neg h1] at hrbc
      have hvg : validGates n b done 0 d = false := by
        simp only [validGates, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hle : d.length = b
        · right; intro hlt; exact h1 ⟨by omega, hlt⟩
        · left; exact hle
      rw [if_neg (by simp [hvg])]
      have htot1 : totalNonOut S1 ≤ totalNonOut S := by
        unfold totalNonOut; simp [S1, hs, hs']
      have hle1 : (b + 1) * (7 * (n + done) + 15) ≤ 2 * (b + 1) * (7 * (n + done + 0) + 15) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact reaches_weaken (reaches_chain (reaches_step1 hstep1) (reaches_chain hrestS hrbc)) (by omega)
  | succ rem ih =>
    intro done d d' v S hout ha ha' hb hb' hs hs' hd hd' hw hw'
    dsimp only
    by_cases h4 : 4 ≤ d.length
    · obtain ⟨c0, c1, c2, c3, d4, hd_eq⟩ : ∃ c0 c1 c2 c3 d4, d = c0 :: c1 :: c2 :: c3 :: d4 := by
        rcases d with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, d4⟩⟩⟩⟩ <;> simp at h4
        exact ⟨c0, c1, c2, c3, d4, rfl⟩
      let S1 := Function.update (Function.update (Function.update (Function.update S
        .s (List.replicate rem true)) .s' (true :: List.replicate done true))
        .d d4) .d' (c3 :: c2 :: c1 :: c0 :: d')
      have hstep1 : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ =
          some ⟨some .rbcStart, { v with r5 := c3, ret := 0 }, S1⟩ := by
        simp only [TM2.step, TM2.stepAux, isoProg, moveOne, hs, hs', hd, hd', hd_eq, List.replicate_succ,
          List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true,
          Function.update_self, Function.update_of_ne (by decide : K.d ≠ K.s),
          Function.update_of_ne (by decide : K.d ≠ K.s'), Function.update_of_ne (by decide : K.d' ≠ K.s),
          Function.update_of_ne (by decide : K.d' ≠ K.s'), Function.update_of_ne (by decide : K.d' ≠ K.d),
          Function.update_of_ne (by decide : K.d ≠ K.d'), Function.update_of_ne (by decide : K.s' ≠ K.s)]
        congr 1; congr 1; funext k; cases k <;> simp [S1, Function.update]
      have hrbc1 := run_rbc b (List.replicate (n + done) true) d4 (c3 :: c2 :: c1 :: c0 :: d')
        { v with r5 := c3, ret := 0 } S1
        (by simp [S1, hout]) (by simp [S1, ha]) (by simp [S1, ha'])
        (by simp [S1, hb]) (by simp [S1, hb']) (by simp [S1]) (by simp [S1])
        (by simp [S1, hw]) (by simp [S1, hw'])
      simp only [List.length_replicate] at hrbc1
      have hdrop4 : d.drop 4 = d4 := by simp [hd_eq]
      by_cases hw1 : b ≤ d4.length ∧ bitsToNat (d4.take b) < n + done
      · rw [if_pos hw1] at hrbc1
        obtain ⟨v1, _, _, _, _, _, hrbc1_r⟩ := hrbc1
        simp only [rbcDispatch] at hrbc1_r
        let S2 := Function.update (Function.update (Function.update S1
          .a (List.replicate (bitsToNat (d4.take b)) true)) .d (d4.drop b)) .d' ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d')
        obtain ⟨v2, hclr1⟩ := run_vAfterW1 (bitsToNat (d4.take b)) v1 S2 (by simp [S2])
        let S3 := Function.update S2 .a []
        have hrbc2 := run_rbc b (List.replicate (n + done) true) (d4.drop b)
          ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d') { v2 with ret := 1 } S3
          (by simp [S3, S2, S1, hout]) (by simp [S3]) (by simp [S3, S2, S1, ha'])
          (by simp [S3, S2, S1, hb]) (by simp [S3, S2, S1, hb']) (by simp [S3, S2]) (by simp [S3, S2])
          (by simp [S3, S2, S1, hw]) (by simp [S3, S2, S1, hw'])
        simp only [List.length_replicate] at hrbc2
        have hdrop4b : d.drop (4 + b) = d4.drop b := by rw [← List.drop_drop, hdrop4]
        by_cases hw2 : b ≤ (d4.drop b).length ∧ bitsToNat ((d4.drop b).take b) < n + done
        · rw [if_pos hw2] at hrbc2
          obtain ⟨v3, _, _, _, _, _, hrbc2_r⟩ := hrbc2
          change ReachesIn _ (some ⟨some .vAfterW2, v3, _⟩) _ at hrbc2_r
          let S4 := Function.update (Function.update (Function.update S3
            .a (List.replicate (bitsToNat ((d4.drop b).take b)) true))
            .d ((d4.drop b).drop b))
            .d' (((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d'))
          obtain ⟨v4, hclr2⟩ := run_vAfterW2 (bitsToNat ((d4.drop b).take b)) v3 S4 (by simp [S4])
          let S5 := Function.update (Function.update S4 .a []) .w (true :: S4 .w)
          have hdrop_all : (d4.drop b).drop b = d.drop (4 + 2 * b) := by
            rw [List.drop_drop, ← hdrop4, List.drop_drop]; congr 1; omega
          have hd5_rev : (((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d')).reverse ++
              (d4.drop b).drop b = d'.reverse ++ d := by
            simp only [List.reverse_append, List.reverse_reverse, List.reverse_cons, List.append_assoc,
              List.cons_append, List.nil_append, hd_eq]
            congr 1; congr 1; congr 1; congr 1; congr 1
            rw [List.take_append_drop, List.take_append_drop]
          have hih := ih (done + 1) ((d4.drop b).drop b)
            (((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d'))
            v4 S5
            (by simp [S5, S4, S3, S2, S1, hout]) (by simp [S5]) (by simp [S5, S4, S3, S2, S1, ha'])
            (by simp [S5, S4, S3, S2, S1, hb]) (by simp [S5, S4, S3, S2, S1, hb'])
            (by simp [S5, S4, S3, S2, S1]) (by simp [S5, S4, S3, S2, S1, List.replicate_succ])
            (by simp [S5, S4]) (by simp [S5, S4])
            (by simp [S5, S4, S3, S2, S1, hw, List.replicate_succ, show n + (done + 1) = n + done + 1 by omega])
            (by simp [S5, S4, S3, S2, S1, hw'])
          dsimp only at hih
          have hvg_eq : validGates n b done (rem + 1) d = validGates n b (done + 1) rem ((d4.drop b).drop b) := by
            simp only [validGates, h4, hdrop4, hdrop4b, hw1.1, hw1.2, hw2.1, hw2.2, hdrop_all,
              decide_true, Bool.true_and]
          rw [hvg_eq]
          have hlim_eq : n + (done + 1) + rem = n + done + (rem + 1) := by omega
          have hdlen_eq : ((d4.drop b).drop b).length +
              (((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d')).length =
              d.length + d'.length := by
            simp [hd_eq]; omega
          have hmul_step : (rem + 1 + 1) * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) =
              (rem + 1) * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) +
              (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) := by ring
          have hrbc_le : b * (5 * (n + done) + 10) ≤ (b + 1) * (7 * (n + done + (rem + 1)) + 15) := by
            exact Nat.mul_le_mul (by omega) (by omega)
          have h2le : 2 * ((b + 1) * (7 * (n + done + (rem + 1)) + 15)) =
              2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) := by ring
          by_cases hrec : validGates n b (done + 1) rem ((d4.drop b).drop b) = true
          · rw [if_pos hrec] at hih ⊢
            obtain ⟨v5, hrest⟩ := hih
            refine ⟨v5, ?_⟩
            have hupd : Function.update (Function.update (Function.update (Function.update (Function.update S5
                .s (List.replicate (done + 1 + rem) true)) .s' []) .w [])
                .d ((((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ c3 :: c2 :: c1 :: c0 :: d')).reverse ++
                  (d4.drop b).drop b)) .d' [] =
              Function.update (Function.update (Function.update (Function.update (Function.update S
                .s (List.replicate (done + (rem + 1)) true)) .s' []) .w []) .d (d'.reverse ++ d)) .d' [] := by
              funext k; cases k <;> simp [S5, S4, S3, S2, S1, Function.update, ha,
                show done + 1 + rem = done + (rem + 1) by omega]
              exact hd_eq.symm
            rw [hupd] at hrest
            have hchain := reaches_chain (reaches_step1 hstep1)
              (reaches_chain hrbc1_r (reaches_chain hclr1 (reaches_chain hrbc2_r (reaches_chain hclr2 hrest))))
            refine reaches_weaken hchain ?_
            rw [hlim_eq] at *
            omega
          · rw [if_neg hrec] at hih ⊢
            have htot5 : totalNonOut S5 ≤ totalNonOut S + 1 := by
              unfold totalNonOut
              simp [S5, S4, S3, S2, S1, ha, hs, hs', hd, hd', hw, hd_eq]
              omega
            have hchain := reaches_chain (reaches_step1 hstep1)
              (reaches_chain hrbc1_r (reaches_chain hclr1 (reaches_chain hrbc2_r (reaches_chain hclr2 hih))))
            refine reaches_weaken hchain ?_
            rw [hlim_eq] at *
            omega
        · rw [if_neg hw2] at hrbc2
          have hvg : validGates n b done (rem + 1) d = false := by
            simp only [validGates, hdrop4, hdrop4b, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            by_cases hb2 : b ≤ (d4.drop b).length
            · left; right; intro hlt; exact hw2 ⟨hb2, hlt⟩
            · left; left; right; exact hb2
          rw [if_neg (by simp [hvg])]
          have htot3 : totalNonOut S3 ≤ totalNonOut S := by
            unfold totalNonOut; simp [S3, S2, S1, ha, hs, hs', hd, hd', hd_eq]; omega
          have hchain := reaches_chain (reaches_step1 hstep1)
            (reaches_chain hrbc1_r (reaches_chain hclr1 hrbc2))
          refine reaches_weaken hchain ?_
          have h1le : b * (5 * (n + done) + 10) ≤ (b + 1) * (7 * (n + done + (rem + 1)) + 15) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2le : (b + 1) * (7 * (n + done) + 15) ≤ (b + 1) * (7 * (n + done + (rem + 1)) + 15) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2eq : 2 * ((b + 1) * (7 * (n + done + (rem + 1)) + 15)) =
              2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) := by ring
          have hmul : 1 * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) ≤
              (rem + 1 + 1) * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      · rw [if_neg hw1] at hrbc1
        have hvg : validGates n b done (rem + 1) d = false := by
          simp only [validGates, hdrop4, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hb1 : b ≤ d4.length
          · left; left; left; right; intro hlt; exact hw1 ⟨hb1, hlt⟩
          · left; left; left; left; right; exact hb1
        rw [if_neg (by simp [hvg])]
        have htot1 : totalNonOut S1 ≤ totalNonOut S := by
          unfold totalNonOut; simp [S1, hs, hs', hd, hd', hd_eq]; omega
        refine reaches_weaken (reaches_chain (reaches_step1 hstep1) hrbc1) ?_
        have h2le : (b + 1) * (7 * (n + done) + 15) ≤ 2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hmul : 1 * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) ≤
            (rem + 1 + 1) * (2 * (b + 1) * (7 * (n + done + (rem + 1)) + 15) + 4 * (n + done + (rem + 1)) + 40) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
    · have hvg : validGates n b done (rem + 1) d = false := by
        simp [validGates, h4]
      rw [if_neg (by simp [hvg])]
      rcases d with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, d3⟩⟩⟩
      · let S1 := Function.update (Function.update S .s (List.replicate rem true)) .s' (true :: List.replicate done true)
        have hst : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S1⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs, hs', hd, List.replicate_succ, S1]
        have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hs, hs']; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
      · let S1 := Function.update (Function.update (Function.update (Function.update S
          .s (List.replicate rem true)) .s' (true :: List.replicate done true)) .d []) .d' (c0 :: d')
        have hst : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S1⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs, hs', hd, hd', List.replicate_succ, S1]
        have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hs, hs', hd, hd']; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
      · let S1 := Function.update (Function.update (Function.update (Function.update S
          .s (List.replicate rem true)) .s' (true :: List.replicate done true)) .d []) .d' (c1 :: c0 :: d')
        have hst : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S1⟩ := by
          simp only [TM2.step, TM2.stepAux, isoProg, moveOne, hs, hs', hd, hd', List.replicate_succ,
            List.head?_cons, List.head?_nil, List.tail_cons, Option.isSome_some, Option.isSome_none,
            Option.getD_some, cond_true, cond_false, Function.update_self,
            Function.update_of_ne (by decide : K.d ≠ K.s), Function.update_of_ne (by decide : K.d ≠ K.s'),
            Function.update_of_ne (by decide : K.d' ≠ K.s), Function.update_of_ne (by decide : K.d' ≠ K.s'),
            Function.update_of_ne (by decide : K.d' ≠ K.d), Function.update_of_ne (by decide : K.d ≠ K.d'),
            Function.update_of_ne (by decide : K.s' ≠ K.s)]
          congr 1; congr 1; funext k; cases k <;> simp [S1, Function.update]
        have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hs, hs', hd, hd']; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
      · cases d3 with
        | nil =>
          let S1 := Function.update (Function.update (Function.update (Function.update S
            .s (List.replicate rem true)) .s' (true :: List.replicate done true)) .d []) .d' (c2 :: c1 :: c0 :: d')
          have hst : TM2.step isoProg ⟨some .vGateLoop, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S1⟩ := by
            simp only [TM2.step, TM2.stepAux, isoProg, moveOne, hs, hs', hd, hd', List.replicate_succ,
              List.head?_cons, List.head?_nil, List.tail_cons, Option.isSome_some, Option.isSome_none,
              Option.getD_some, cond_true, cond_false, Function.update_self,
              Function.update_of_ne (by decide : K.d ≠ K.s), Function.update_of_ne (by decide : K.d ≠ K.s'),
              Function.update_of_ne (by decide : K.d' ≠ K.s), Function.update_of_ne (by decide : K.d' ≠ K.s'),
              Function.update_of_ne (by decide : K.d' ≠ K.d), Function.update_of_ne (by decide : K.d ≠ K.d'),
              Function.update_of_ne (by decide : K.s' ≠ K.s)]
            congr 1; congr 1; funext k; cases k <;> simp [S1, Function.update]
          have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hs, hs', hd, hd']; omega
          exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
        | cons _ _ => simp at h4

/-- Complete Phase 2: checks `validEnc n s b D` starting from `baseStk r3 D n s b` at `.vInitW`. -/
lemma run_phase2 (r3 D : List Bool) (n s b : ℕ) (v : St) :
    let lim := n + s
    let B := (s + 1) * (2 * (b + 1) * (7 * lim + 15) + 4 * lim + 40) + D.length + 3 * n + 60
    if validEnc n s b D then
      ∃ v' : St, ReachesIn ⟨some .vInitW, v, baseStk r3 D n s b⟩
        (some ⟨some .yLoop, v', baseStk r3 D n s b⟩) B
    else
      ReachesIn ⟨some .vInitW, v, baseStk r3 D n s b⟩ (some (haltList isoTM [false]))
        (totalNonOut (baseStk r3 D n s b) + B) := by
  dsimp only
  have hcopy : ∀ (k0 k1 : ℕ) (v0 : St) (S0 : K → List Bool),
      S0 .n = List.replicate k0 true → S0 .n' = List.replicate k1 true → S0 .w = List.replicate k1 true →
      ∃ v1 : St, ReachesIn ⟨some .vInitW, v0, S0⟩
        (some ⟨some .vRestN, v1,
          Function.update (Function.update (Function.update S0 .n [])
            .n' (List.replicate (k0 + k1) true)) .w (List.replicate (k0 + k1) true)⟩) (k0 + 1) := by
    intro k0; induction k0 with
    | zero =>
      intro k1 v0 S0 hn hn' hw
      refine ⟨{ v0 with r5 := false }, ?_⟩
      have hupd : Function.update (Function.update (Function.update S0 .n [])
          .n' (List.replicate (0 + k1) true)) .w (List.replicate (0 + k1) true) = S0 := by
        funext k; cases k <;> simp [Function.update, hn, hn', hw]
      rw [hupd]
      apply reaches_step1
      have hne : Function.update S0 .n [] = S0 := Function.update_eq_self_iff.mpr hn.symm
      simp [TM2.step, TM2.stepAux, isoProg, hn, hne]
    | succ k0 ih0 =>
      intro k1 v0 S0 hn hn' hw
      let S1 := Function.update (Function.update (Function.update S0 .n (List.replicate k0 true))
        .n' (true :: List.replicate k1 true)) .w (true :: List.replicate k1 true)
      have hst : TM2.step isoProg ⟨some .vInitW, v0, S0⟩ =
          some ⟨some .vInitW, { v0 with r5 := true }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, hn, hn', hw, List.replicate_succ, S1]
      obtain ⟨v1, hr⟩ := ih0 (k1 + 1) { v0 with r5 := true } S1
        (by simp [S1]) (by simp [S1, List.replicate_succ]) (by simp [S1, List.replicate_succ])
      refine ⟨v1, ?_⟩
      have hupd : Function.update (Function.update (Function.update S1 .n [])
          .n' (List.replicate (k0 + (k1 + 1)) true)) .w (List.replicate (k0 + (k1 + 1)) true) =
        Function.update (Function.update (Function.update S0 .n [])
          .n' (List.replicate (k0 + 1 + k1) true)) .w (List.replicate (k0 + 1 + k1) true) := by
        funext k; cases k <;> simp [S1, Function.update, show k0 + (k1 + 1) = k0 + 1 + k1 by omega]
      rw [hupd] at hr
      exact reaches_weaken (reaches_chain (reaches_step1 hst) hr) (by omega)
  obtain ⟨v1, hc⟩ := hcopy n 0 v (baseStk r3 D n s b) rfl rfl rfl
  let S1 := Function.update (Function.update (Function.update (baseStk r3 D n s b) .n [])
    .n' (List.replicate (n + 0) true)) .w (List.replicate (n + 0) true)
  obtain ⟨v2, _, _, _, _, _, _, hrestN⟩ := run_moveLoop .n' .n (by decide) .vRestN .vGateLoop rfl v1 S1
  let S2 := Function.update (Function.update S1 .n' []) .n ((S1 .n').reverse ++ S1 .n)
  have hS2 : S2 = Function.update (baseStk r3 D n s b) .w (List.replicate n true) := by
    funext k; cases k <;> simp [S2, S1, Function.update, baseStk]
  change ReachesIn _ (some ⟨some .vGateLoop, v2, S2⟩) _ at hrestN
  rw [hS2] at hrestN
  have hvg := run_vGateLoop n b s 0 D [] v2 (Function.update (baseStk r3 D n s b) .w (List.replicate n true))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (by simp) rfl
  dsimp only at hvg
  rw [validGates_eq_validEnc] at hvg
  have hS1n' : (S1 .n').length = n := by simp [S1]
  rw [hS1n'] at hrestN
  by_cases hv : validEnc n s b D = true
  · rw [if_pos hv] at hvg ⊢
    obtain ⟨v3, hrest⟩ := hvg
    refine ⟨v3, ?_⟩
    have hfin : Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (baseStk r3 D n s b) .w (List.replicate n true))
        .s (List.replicate (0 + s) true)) .s' []) .w []) .d (([] : List Bool).reverse ++ D)) .d' [] =
      baseStk r3 D n s b := by
      funext k; cases k <;> simp [Function.update, baseStk]
    rw [hfin] at hrest
    exact reaches_weaken (reaches_chain hc (reaches_chain hrestN hrest)) (by simp; omega)
  · rw [if_neg hv] at hvg ⊢
    have htot2 : totalNonOut (Function.update (baseStk r3 D n s b) .w (List.replicate n true)) ≤
        totalNonOut (baseStk r3 D n s b) + n := by
      unfold totalNonOut; simp [baseStk]
    exact reaches_weaken (reaches_chain hc (reaches_chain hrestN hvg)) (by simp; omega)

/- ## 9. Phase 3: Circuit Evaluation & Streaming `check_Y` -/

def evalGates (b : ℕ) (D : List Bool) (wires : List Bool) : ℕ → ℕ → List Bool
  | _, 0 => wires
  | i, rem + 1 =>
      let g := decodeGate b ((D.drop (i * (4 + 2 * b))).take (4 + 2 * b))
      evalGates b D (wires ++ [g.1 (wires[g.2.1]?.getD false) (wires[g.2.2]?.getD false)]) (i + 1) rem

lemma evalGates_eq_foldl (b : ℕ) (D : List Bool) : ∀ (rem i : ℕ) (wires : List Bool),
    evalGates b D wires i rem =
      ((List.range rem).map fun j => decodeGate b ((D.drop ((i + j) * (4 + 2 * b))).take (4 + 2 * b))).foldl
        (fun w g => w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) wires := by
  intro rem; induction rem with
  | zero => intro i wires; rfl
  | succ rem ih =>
    intro i wires
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.foldl_cons, add_zero, evalGates, List.map_map]
    rw [ih (i + 1)]
    congr 1; congr 1; funext j; simp only [Function.comp_apply]
    congr 3; simp only [Nat.succ_eq_add_one]; ring

lemma evalGates_eq_evalWires (s b : ℕ) (D x : List Bool) :
    evalGates b D x 0 s = evalWires (decodeCircuit s b D).1 x := by
  rw [evalGates_eq_foldl]
  simp [evalWires, decodeCircuit]

lemma run_eIdx1Pop (k : ℕ) :
    ∀ (w w' : List Bool) (hk : k < w.length) (v : St) (S : K → List Bool)
      (_ha : S .a = List.replicate k true)
      (_hw : S .w = w) (_hw' : S .w' = w'),
      ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧
        ReachesIn ⟨some .eIdx1Pop, v, S⟩
          (some ⟨some .eIdx1Rest, v',
            Function.update (Function.update (Function.update (Function.update S
              .a []) .w (w.drop k)) .w' ((w.take k).reverse ++ w'))
              .tmp ((w[k]?.getD false) :: S .tmp)⟩)
          (k + 1) := by
  induction k with
  | zero =>
    intro w w' hk v S ha hw hw'
    cases w with
    | nil => simp at hk
    | cons c tl =>
      refine ⟨{ v with r4 := c, r5 := false }, rfl, rfl, rfl, rfl, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update S
          .a []) .w (c :: tl)) .w' ([] ++ w')) .tmp (c :: S .tmp) =
        Function.update S .tmp (c :: S .tmp) := by
        funext k'; cases k' <;> simp [Function.update, ha, hw, hw']
      simp only [List.drop_zero, List.take_zero, List.reverse_nil, List.getElem?_cons_zero,
        Option.getD_some, hupd]
      apply reaches_step1
      have ha0 : Function.update S .a [] = S := Function.update_eq_self_iff.mpr ha.symm
      simp [TM2.step, TM2.stepAux, isoProg, ha, hw, ha0]
  | succ k ih =>
    intro w w' hk v S ha hw hw'
    cases w with
    | nil => simp at hk
    | cons c tl =>
      let S1 := Function.update (Function.update (Function.update S
        .a (List.replicate k true)) .w tl) .w' (c :: w')
      have hstep : TM2.step isoProg ⟨some .eIdx1Pop, v, S⟩ =
          some ⟨some .eIdx1Pop, { v with r5 := c }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha, hw, hw', List.replicate_succ, S1]
      obtain ⟨v', h0, h1, h2, h3, hrest⟩ := ih tl (c :: w') (by simp at hk; omega) { v with r5 := c } S1
        (by simp [S1]) (by simp [S1]) (by simp [S1])
      refine ⟨v', h0, h1, h2, h3, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update S1
          .a []) .w (tl.drop k)) .w' ((tl.take k).reverse ++ c :: w')) .tmp ((tl[k]?.getD false) :: S1 .tmp) =
        Function.update (Function.update (Function.update (Function.update S
          .a []) .w ((c :: tl).drop (k + 1))) .w' (((c :: tl).take (k + 1)).reverse ++ w'))
          .tmp (((c :: tl)[k + 1]?.getD false) :: S .tmp) := by
        funext k'; cases k' <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      rw [hupd] at hrest
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

lemma run_eIdx2Pop (k : ℕ) :
    ∀ (w w' : List Bool) (hk : k < w.length) (val1 : Bool) (tmpTl : List Bool) (v : St) (S : K → List Bool)
      (_ha : S .a = List.replicate k true)
      (_hw : S .w = w) (_hw' : S .w' = w') (_htmp : S .tmp = val1 :: tmpTl),
      ∃ v' : St, v'.r0 = decodeOp v.r0 v.r1 v.r2 v.r3 val1 (w[k]?.getD false) ∧
        ReachesIn ⟨some .eIdx2Pop, v, S⟩
          (some ⟨some .eIdx2Rest, v',
            Function.update (Function.update (Function.update (Function.update S
              .a []) .w (w.drop k)) .w' ((w.take k).reverse ++ w')) .tmp tmpTl⟩)
          (k + 1) := by
  induction k with
  | zero =>
    intro w w' hk val1 tmpTl v S ha hw hw' htmp
    cases w with
    | nil => simp at hk
    | cons c tl =>
      refine ⟨{ v with r0 := decodeOp v.r0 v.r1 v.r2 v.r3 val1 c, r4 := c, r5 := val1 }, rfl, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update S
          .a []) .w (c :: tl)) .w' ([] ++ w')) .tmp tmpTl =
        Function.update S .tmp tmpTl := by
        funext k'; cases k' <;> simp [Function.update, ha, hw, hw']
      simp only [List.drop_zero, List.take_zero, List.reverse_nil, hupd]
      apply reaches_step1
      have ha0 : Function.update S .a [] = S := Function.update_eq_self_iff.mpr ha.symm
      simp [TM2.step, TM2.stepAux, isoProg, ha, hw, htmp, ha0]
  | succ k ih =>
    intro w w' hk val1 tmpTl v S ha hw hw' htmp
    cases w with
    | nil => simp at hk
    | cons c tl =>
      let S1 := Function.update (Function.update (Function.update S
        .a (List.replicate k true)) .w tl) .w' (c :: w')
      have hstep : TM2.step isoProg ⟨some .eIdx2Pop, v, S⟩ =
          some ⟨some .eIdx2Pop, { v with r5 := c }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha, hw, hw', List.replicate_succ, S1]
      obtain ⟨v', h0, hrest⟩ := ih tl (c :: w') (by simp at hk; omega) val1 tmpTl { v with r5 := c } S1
        (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1, htmp])
      refine ⟨v', h0, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update S1
          .a []) .w (tl.drop k)) .w' ((tl.take k).reverse ++ c :: w')) .tmp tmpTl =
        Function.update (Function.update (Function.update (Function.update S
          .a []) .w ((c :: tl).drop (k + 1))) .w' (((c :: tl).take (k + 1)).reverse ++ w')) .tmp tmpTl := by
        funext k'; cases k' <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      rw [hupd] at hrest
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

lemma run_eOutPop (k : ℕ) :
    ∀ (w w' : List Bool) (hk : k < w.length) (v : St) (S : K → List Bool)
      (_ha : S .a = List.replicate k true)
      (_hw : S .w = w) (_hw' : S .w' = w'),
      ∃ v' : St, v'.r4 = w[k]?.getD false ∧
        ReachesIn ⟨some .eOutPop, v, S⟩
          (some ⟨some .eOutClrW, v',
            Function.update (Function.update (Function.update S
              .a []) .w (w.drop k)) .w' ((w.take k).reverse ++ w')⟩)
          (k + 1) := by
  induction k with
  | zero =>
    intro w w' hk v S ha hw hw'
    cases w with
    | nil => simp at hk
    | cons c tl =>
      refine ⟨{ v with r4 := c, r5 := false }, rfl, ?_⟩
      have hupd : Function.update (Function.update (Function.update S
          .a []) .w (c :: tl)) .w' ([] ++ w') = S := by
        funext k'; cases k' <;> simp [Function.update, ha, hw, hw']
      simp only [List.drop_zero, List.take_zero, List.reverse_nil, hupd]
      apply reaches_step1
      have ha0 : Function.update S .a [] = S := Function.update_eq_self_iff.mpr ha.symm
      simp [TM2.step, TM2.stepAux, isoProg, ha, hw, ha0]
  | succ k ih =>
    intro w w' hk v S ha hw hw'
    cases w with
    | nil => simp at hk
    | cons c tl =>
      let S1 := Function.update (Function.update (Function.update S
        .a (List.replicate k true)) .w tl) .w' (c :: w')
      have hstep : TM2.step isoProg ⟨some .eOutPop, v, S⟩ =
          some ⟨some .eOutPop, { v with r5 := c }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, ha, hw, hw', List.replicate_succ, S1]
      obtain ⟨v', h4, hrest⟩ := ih tl (c :: w') (by simp at hk; omega) { v with r5 := c } S1
        (by simp [S1]) (by simp [S1]) (by simp [S1])
      refine ⟨v', h4, ?_⟩
      have hupd : Function.update (Function.update (Function.update S1
          .a []) .w (tl.drop k)) .w' ((tl.take k).reverse ++ c :: w') =
        Function.update (Function.update (Function.update S
          .a []) .w ((c :: tl).drop (k + 1))) .w' (((c :: tl).take (k + 1)).reverse ++ w') := by
        funext k'; cases k' <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      rw [hupd] at hrest
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

lemma run_eAppend1 (v : St) (S : K → List Bool) :
    ∃ v' : St, ReachesIn ⟨some .eAppend1, v, S⟩
      (some ⟨some .eAppend2, v',
        Function.update (Function.update S .w []) .w' (v.r0 :: ((S .w).reverse ++ S .w'))⟩)
      ((S .w).length + 1) := by
  generalize hw : S .w = wl
  induction wl generalizing v S with
  | nil =>
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update (Function.update S .w []) .w' (v.r0 :: ([] ++ S .w')) =
        Function.update S .w' (v.r0 :: S .w') := by
      funext k; cases k <;> simp [Function.update, hw]
    simp only [List.reverse_nil, hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, moveOne, hw]
  | cons c tl ih =>
    let S1 := Function.update (Function.update S .w tl) .w' (c :: S .w')
    have hstep : TM2.step isoProg ⟨some .eAppend1, v, S⟩ =
        some ⟨some .eAppend1, { v with r5 := c }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hw, S1]
    obtain ⟨v', hrest⟩ := ih { v with r5 := c } S1 (by simp [S1])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S1 .w []) .w' (v.r0 :: (tl.reverse ++ S1 .w')) =
        Function.update (Function.update S .w []) .w' (v.r0 :: ((c :: tl).reverse ++ S .w')) := by
      funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

lemma run_eRestS (k0 : ℕ) : ∀ (k1 : ℕ) (v : St) (S : K → List Bool),
    S .s' = List.replicate k0 true → S .s = List.replicate k1 true →
    ∃ v' : St, ReachesIn ⟨some .eRestS, v, S⟩
      (some ⟨some .rbcStart, { v' with ret := 5 },
        Function.update (Function.update S .s' []) .s (List.replicate (k0 + k1) true)⟩) (k0 + 1) := by
  induction k0 with
  | zero =>
    intro k1 v S hs' hs
    refine ⟨{ v with r5 := false }, ?_⟩
    have hupd : Function.update (Function.update S .s' []) .s (List.replicate (0 + k1) true) = S := by
      funext k; cases k <;> simp [Function.update, hs', hs]
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs']
  | succ k0 ih =>
    intro k1 v S hs' hs
    let S1 := Function.update (Function.update S .s' (List.replicate k0 true)) .s (true :: List.replicate k1 true)
    have hstep : TM2.step isoProg ⟨some .eRestS, v, S⟩ =
        some ⟨some .eRestS, { v with r5 := true }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hs', hs, List.replicate_succ, S1]
    obtain ⟨v', hrest⟩ := ih (k1 + 1) { v with r5 := true } S1 (by simp [S1]) (by simp [S1, List.replicate_succ])
    refine ⟨v', ?_⟩
    have hupd : Function.update (Function.update S1 .s' []) .s (List.replicate (k0 + (k1 + 1)) true) =
        Function.update (Function.update S .s' []) .s (List.replicate (k0 + 1 + k1) true) := by
      funext k; cases k <;> simp [S1, Function.update, show k0 + (k1 + 1) = k0 + 1 + k1 by omega]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by omega)

lemma run_eIdx1Rest (v : St) (S : K → List Bool) :
    ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧ v'.r2 = v.r2 ∧ v'.r3 = v.r3 ∧
      ReachesIn ⟨some .eIdx1Rest, v, S⟩
        (some ⟨some .rbcStart, { v' with ret := 4 },
          Function.update (Function.update S .w' []) .w ((S .w').reverse ++ S .w)⟩)
        ((S .w').length + 1) := by
  generalize hw' : S .w' = wl
  induction wl generalizing v S with
  | nil =>
    refine ⟨{ v with r5 := false }, rfl, rfl, rfl, rfl, ?_⟩
    have hupd : Function.update (Function.update S .w' []) .w ([] ++ S .w) = S := by
      funext k; cases k <;> simp [Function.update, hw']
    simp only [List.reverse_nil, hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, moveOne, hw']
  | cons c tl ih =>
    let S1 := Function.update (Function.update S .w' tl) .w (c :: S .w)
    have hstep : TM2.step isoProg ⟨some .eIdx1Rest, v, S⟩ =
        some ⟨some .eIdx1Rest, { v with r5 := c }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hw', S1]
    obtain ⟨v', h0, h1, h2, h3, hrest⟩ := ih { v with r5 := c } S1 (by simp [S1])
    refine ⟨v', h0, h1, h2, h3, ?_⟩
    have hupd : Function.update (Function.update S1 .w' []) .w (tl.reverse ++ S1 .w) =
        Function.update (Function.update S .w' []) .w ((c :: tl).reverse ++ S .w) := by
      funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
    rw [hupd] at hrest
    exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)

lemma run_eOutRewD (ys : Bool) (v : St) (S : K → List Bool)
    (hout : S .out = []) (htmp : S .tmp = [ys]) :
    if v.r4 == ys then
      ∃ v' : St, ReachesIn ⟨some .eOutRewD, v, S⟩
        (some ⟨some .yLoop, v',
          Function.update (Function.update (Function.update S .d' []) .d ((S .d').reverse ++ S .d)) .tmp []⟩)
        ((S .d').length + 1)
    else
      ReachesIn ⟨some .eOutRewD, v, S⟩ (some (haltList isoTM [false]))
        (totalNonOut S + (S .d').length + 20) := by
  generalize hd' : S .d' = dl
  induction dl generalizing v S with
  | nil =>
    by_cases heq : v.r4 == ys
    · rw [if_pos heq]
      refine ⟨{ v with r5 := true }, ?_⟩
      have hupd : Function.update (Function.update (Function.update S .d' []) .d ([] ++ S .d)) .tmp [] =
          Function.update S .tmp [] := by
        funext k; cases k <;> simp [Function.update, hd']
      simp only [List.reverse_nil, hupd]
      apply reaches_step1
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hd', htmp, heq]
    · rw [if_neg heq]
      have hne : (v.r4 == ys) = false := by cases h : (v.r4 == ys) <;> simp_all
      let S1 := Function.update S .tmp []
      have hstep : TM2.step isoProg ⟨some .eOutRewD, v, S⟩ =
          some ⟨some .reject, { v with r5 := false }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, hd', htmp, hne, S1]
      have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, htmp]
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
  | cons c tl ih =>
    let S1 := Function.update (Function.update S .d' tl) .d (c :: S .d)
    have hstep : TM2.step isoProg ⟨some .eOutRewD, v, S⟩ =
        some ⟨some .eOutRewD, { v with r5 := c }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hd', S1]
    have hih := ih { v with r5 := c } S1 (by simp [S1, hout]) (by simp [S1, htmp]) (by simp [S1])
    by_cases heq : v.r4 == ys
    · rw [if_pos heq] at hih ⊢
      obtain ⟨v', hrest⟩ := hih
      refine ⟨v', ?_⟩
      have hupd : Function.update (Function.update (Function.update S1 .d' []) .d (tl.reverse ++ S1 .d)) .tmp [] =
          Function.update (Function.update (Function.update S .d' []) .d ((c :: tl).reverse ++ S .d)) .tmp [] := by
        funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
      rw [hupd] at hrest
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hrest) (by simp; omega)
    · rw [if_neg heq] at hih ⊢
      have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hd']; omega
      exact reaches_weaken (reaches_chain (reaches_step1 hstep) hih) (by simp; omega)

/-- Main gate evaluation loop `eGateLoop .. eOutRewD` assuming `validEnc n s b D = true`. -/
lemma run_eGateLoop (n s b : ℕ) (D : List Bool) (hval : validEnc n s b D = true) (rem : ℕ) :
    ∀ (done : ℕ) (_hsum : done + rem = s) (wires : List Bool) (_hwlen : wires.length = n + done)
      (ys : Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_ha : S .a = []) (_ha' : S .a' = [])
      (_hb : S .b = List.replicate b true) (_hb' : S .b' = [])
      (_hs : S .s = List.replicate rem true) (_hs' : S .s' = List.replicate done true)
      (_hd : S .d = D.drop (done * (4 + 2 * b)))
      (_hd' : S .d' = (D.take (done * (4 + 2 * b))).reverse)
      (_hw : S .w = wires) (_hw' : S .w' = []) (_htmp : S .tmp = [ys]),
      let lim := n + s
      let B := (rem + 1) * (2 * b * (5 * lim + 10) + 10 * lim + 40) + s + D.length + 40
      let res := (evalGates b D wires done rem)[(decodeCircuit s b D).2]?.getD false
      if res == ys then
        ∃ v' : St, ReachesIn ⟨some .eGateLoop, v, S⟩
          (some ⟨some .yLoop, v',
            Function.update (Function.update (Function.update (Function.update (Function.update (Function.update S
              .s (List.replicate s true)) .s' []) .w []) .d D) .d' []) .tmp []⟩) B
      else
        ReachesIn ⟨some .eGateLoop, v, S⟩ (some (haltList isoTM [false])) (totalNonOut S + B) := by
  have hval_info := validEnc_implies_valid hval
  have hDlen : D.length = s * (4 + 2 * b) + b := hval_info.2.2
  have hOut_lt : (decodeCircuit s b D).2 < n + s := by
    have := hval_info.1.1; rw [hval_info.2.1] at this; exact this
  induction rem with
  | zero =>
    intro done hsum wires hwlen ys v S hout ha ha' hb hb' hs hs' hd hd' hw hw' htmp
    dsimp only
    have hdone : done = s := by omega
    rw [hdone] at hwlen hs' hd hd' ⊢
    have hstep1 : TM2.step isoProg ⟨some .eGateLoop, v, S⟩ =
        some ⟨some .eRestS, { v with r5 := false }, S⟩ := by
      have hupd : Function.update S .s [] = S := Function.update_eq_self_iff.mpr hs.symm
      simp [TM2.step, TM2.stepAux, isoProg, hs, hupd]
    obtain ⟨v1, hrestS⟩ := run_eRestS s 0 { v with r5 := false } S hs' hs
    let S1 := Function.update (Function.update S .s' []) .s (List.replicate (s + 0) true)
    have hrbc := run_rbc b wires (D.drop (s * (4 + 2 * b))) (D.take (s * (4 + 2 * b))).reverse
      { v1 with ret := 5 } S1
      (by simp [S1, hout]) (by simp [S1, ha]) (by simp [S1, ha'])
      (by simp [S1, hb]) (by simp [S1, hb']) (by simp [S1, hd]) (by simp [S1, hd'])
      (by simp [S1, hw]) (by simp [S1, hw'])
    have hok : b ≤ (D.drop (s * (4 + 2 * b))).length ∧
        bitsToNat ((D.drop (s * (4 + 2 * b))).take b) < wires.length := by
      refine ⟨by simp [hDlen], ?_⟩
      rw [hwlen]; exact hOut_lt
    rw [if_pos hok] at hrbc
    obtain ⟨v2, _, _, _, _, _, hrbc_r⟩ := hrbc
    change ReachesIn _ (some ⟨some .eOutPop, v2, _⟩) _ at hrbc_r
    let outIdx := bitsToNat ((D.drop (s * (4 + 2 * b))).take b)
    let S2 := Function.update (Function.update (Function.update S1
      .a (List.replicate outIdx true))
      .d ((D.drop (s * (4 + 2 * b))).drop b))
      .d' (((D.drop (s * (4 + 2 * b))).take b).reverse ++ (D.take (s * (4 + 2 * b))).reverse)
    obtain ⟨v3, h3r4, houtPop⟩ := run_eOutPop outIdx wires [] hok.2 v2 S2
      (by simp [S2]) (by simp [S2, S1, hw]) (by simp [S2, S1, hw'])
    let S3 := Function.update (Function.update (Function.update S2 .a [])
      .w (wires.drop outIdx)) .w' ((wires.take outIdx).reverse ++ [])
    obtain ⟨v4, _, _, _, _, h4r4, _, hclrW⟩ := run_clearLoop .w .eOutClrW .eOutClrW' rfl v3 S3
    let S4 := Function.update S3 .w []
    obtain ⟨v5, _, _, _, _, h5r4, _, hclrW'⟩ := run_clearLoop .w' .eOutClrW' .eOutRewD rfl v4 S4
    let S5 := Function.update S4 .w' []
    have hrew := run_eOutRewD ys v5 S5 (by simp [S5, S4, S3, S2, S1, hout]) (by simp [S5, S4, S3, S2, S1, htmp])
    have hv5r4 : v5.r4 = wires[outIdx]?.getD false := by rw [h5r4, h4r4, h3r4]
    rw [hv5r4] at hrew
    have hD_rew : (S5 .d').reverse ++ S5 .d = D := by
      simp [S5, S4, S3, S2, List.drop_drop, List.take_append_drop]
    have hS5d'_len : (S5 .d').length = D.length := by
      simp [S5, S4, S3, S2, hDlen]; omega
    have hS3w_len : (S3 .w).length ≤ n + s := by simp [S3, hwlen]
    have hS4w'_len : (S4 .w').length ≤ n + s := by simp [S4, S3, hwlen]
    by_cases heq : wires[outIdx]?.getD false == ys
    · rw [if_pos heq] at hrew
      change if wires[outIdx]?.getD false == ys then _ else _
      rw [if_pos heq]
      obtain ⟨v6, hrew_r⟩ := hrew
      refine ⟨v6, ?_⟩
      have hupd : Function.update (Function.update (Function.update S5 .d' []) .d ((S5 .d').reverse ++ S5 .d)) .tmp [] =
          Function.update (Function.update (Function.update (Function.update (Function.update (Function.update S
            .s (List.replicate s true)) .s' []) .w []) .d D) .d' []) .tmp [] := by
        rw [hD_rew]; funext k; cases k <;> simp [S5, S4, S3, S2, S1, Function.update, ha, hw']
      rw [hupd] at hrew_r
      have hchain := reaches_chain (reaches_step1 hstep1)
        (reaches_chain hrestS (reaches_chain hrbc_r (reaches_chain houtPop
          (reaches_chain hclrW (reaches_chain hclrW' hrew_r)))))
      refine reaches_weaken hchain ?_
      have hle_rbc : b * (5 * wires.length + 10) ≤ 2 * b * (5 * (n + s) + 10) := by
        rw [hwlen]; exact Nat.mul_le_mul (by omega) (by omega)
      rw [hS5d'_len]
      have : outIdx < n + s := by rw [← hwlen]; exact hok.2
      omega
    · rw [if_neg heq] at hrew
      change if wires[outIdx]?.getD false == ys then _ else _
      rw [if_neg heq]
      have htot5 : totalNonOut S5 ≤ totalNonOut S := by
        unfold totalNonOut
        simp [S5, S4, S3, S2, S1, ha, hs, hs', hd, hd', hw, hw', hDlen]
        omega
      have hchain := reaches_chain (reaches_step1 hstep1)
        (reaches_chain hrestS (reaches_chain hrbc_r (reaches_chain houtPop
          (reaches_chain hclrW (reaches_chain hclrW' hrew)))))
      refine reaches_weaken hchain ?_
      have hle_rbc : b * (5 * wires.length + 10) ≤ 2 * b * (5 * (n + s) + 10) := by
        rw [hwlen]; exact Nat.mul_le_mul (by omega) (by omega)
      rw [hS5d'_len]
      have : outIdx < n + s := by rw [← hwlen]; exact hok.2
      omega
  | succ rem ih =>
    intro done hsum wires hwlen ys v S hout ha ha' hb hb' hs hs' hd hd' hw hw' htmp
    dsimp only
    have hdone_lt : done < s := by omega
    have hd_ge : 4 + 2 * b ≤ (D.drop (done * (4 + 2 * b))).length := by
      simp only [List.length_drop, hDlen]
      have : (done + 1) * (4 + 2 * b) ≤ s * (4 + 2 * b) := Nat.mul_le_mul_right _ (by omega)
      have : (done + 1) * (4 + 2 * b) = done * (4 + 2 * b) + (4 + 2 * b) := by ring
      omega
    obtain ⟨b00, b01, b10, b11, d4, hd_eq⟩ : ∃ b00 b01 b10 b11 d4,
        D.drop (done * (4 + 2 * b)) = b00 :: b01 :: b10 :: b11 :: d4 := by
      cases h : D.drop (done * (4 + 2 * b)) with
      | nil => rw [h] at hd_ge; simp at hd_ge
      | cons b00 l1 => cases l1 with
        | nil => rw [h] at hd_ge; simp at hd_ge; omega
        | cons b01 l2 => cases l2 with
          | nil => rw [h] at hd_ge; simp at hd_ge; omega
          | cons b10 l3 => cases l3 with
            | nil => rw [h] at hd_ge; simp at hd_ge; omega
            | cons b11 d4 => exact ⟨b00, b01, b10, b11, d4, rfl⟩
    let d'_cur := (D.take (done * (4 + 2 * b))).reverse
    let S1 := Function.update (Function.update (Function.update (Function.update S
      .s (List.replicate rem true)) .s' (true :: List.replicate done true))
      .d d4) .d' (b11 :: b10 :: b01 :: b00 :: d'_cur)
    let v0 : St := { v with r0 := b00, r1 := b01, r2 := b10, r3 := b11, r5 := true, ret := 3 }
    have hstep1 : TM2.step isoProg ⟨some .eGateLoop, v, S⟩ = some ⟨some .rbcStart, v0, S1⟩ := by
      simp only [TM2.step, TM2.stepAux, isoProg, popInto, hs, hs', hd, hd', hd_eq, List.replicate_succ,
        List.head?_cons, List.tail_cons, Option.isSome_some, Option.getD_some, cond_true,
        Function.update_self, Function.update_of_ne (by decide : K.d ≠ K.s),
        Function.update_of_ne (by decide : K.d ≠ K.s'), Function.update_of_ne (by decide : K.d' ≠ K.s),
        Function.update_of_ne (by decide : K.d' ≠ K.s'), Function.update_of_ne (by decide : K.d' ≠ K.d),
        Function.update_of_ne (by decide : K.d ≠ K.d'), Function.update_of_ne (by decide : K.s' ≠ K.s)]
      congr 1; congr 1; funext k; cases k <;> simp [S1, Function.update, d'_cur]
    have hg_valid := hval_info.1.2 done (by rw [hval_info.2.1]; exact hdone_lt)
    have hchunk_eq : (D.drop (done * (4 + 2 * b))).take (4 + 2 * b) =
        b00 :: b01 :: b10 :: b11 :: d4.take (2 * b) := by
      rw [hd_eq]; simp [show 4 + 2 * b = 2 * b + 4 by omega]
    have hg_def : decodeGate b ((D.drop (done * (4 + 2 * b))).take (4 + 2 * b)) =
        (decodeOp b00 b01 b10 b11, bitsToNat (d4.take b), bitsToNat ((d4.drop b).take b)) := by
      rw [hchunk_eq]
      simp only [decodeGate, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        List.drop_succ_cons, List.drop_zero, List.take_take, List.drop_take]
      have hm1 : min b (2 * b) = b := by omega
      have hm2 : min b (2 * b - b) = b := by omega
      have h4b : (b00 :: b01 :: b10 :: b11 :: List.take (2 * b) d4).drop (4 + b) =
          (List.take (2 * b) d4).drop b := by
        rw [show 4 + b = b + 1 + 1 + 1 + 1 by omega]; rfl
      rw [h4b, List.drop_take, List.take_take, show min b (2 * b - 0) = b by omega, hm2]
    have hw1_lt : bitsToNat (d4.take b) < n + done := by
      have h1 := hg_valid.1
      simp only [decodeCircuit, List.getElem_map, List.getElem_range] at h1
      rw [hg_def] at h1; exact h1
    have hw2_lt : bitsToNat ((d4.drop b).take b) < n + done := by
      have h2 := hg_valid.2
      simp only [decodeCircuit, List.getElem_map, List.getElem_range] at h2
      rw [hg_def] at h2; exact h2
    have hd4_len : 2 * b ≤ d4.length := by
      have hlen_eq : (b00 :: b01 :: b10 :: b11 :: d4).length = (D.drop (done * (4 + 2 * b))).length :=
        congrArg List.length hd_eq.symm
      simp only [List.length_cons] at hlen_eq
      omega
    let w1 := bitsToNat (d4.take b)
    let w2 := bitsToNat ((d4.drop b).take b)
    have hrbc1 := run_rbc b wires d4 (b11 :: b10 :: b01 :: b00 :: d'_cur) v0 S1
      (by simp [S1, hout]) (by simp [S1, ha]) (by simp [S1, ha'])
      (by simp [S1, hb]) (by simp [S1, hb']) (by simp [S1]) (by simp [S1])
      (by simp [S1, hw]) (by simp [S1, hw'])
    rw [if_pos ⟨by omega, by rw [hwlen]; exact hw1_lt⟩] at hrbc1
    obtain ⟨v1, h10, h11, h12, h13, _, hrbc1_r⟩ := hrbc1
    change ReachesIn _ (some ⟨some .eIdx1Pop, v1, _⟩) _ at hrbc1_r
    let S2 := Function.update (Function.update (Function.update S1
      .a (List.replicate w1 true)) .d (d4.drop b)) .d' ((d4.take b).reverse ++ b11 :: b10 :: b01 :: b00 :: d'_cur)
    let val1 := wires[w1]?.getD false
    obtain ⟨v2, h20, h21, h22, h23, hidx1⟩ := run_eIdx1Pop w1 wires [] (by rw [hwlen]; exact hw1_lt) v1 S2
      (by simp [S2]) (by simp [S2, S1, hw]) (by simp [S2, S1, hw'])
    let S3 := Function.update (Function.update (Function.update (Function.update S2
      .a []) .w (wires.drop w1)) .w' ((wires.take w1).reverse ++ [])) .tmp (val1 :: S2 .tmp)
    obtain ⟨v3, h30, h31, h32, h33, hidx1r⟩ := run_eIdx1Rest v2 S3
    let S4 := Function.update (Function.update S3 .w' []) .w ((S3 .w').reverse ++ S3 .w)
    have hS4w : S4 .w = wires := by simp [S4, S3, List.take_append_drop]
    have hrbc2 := run_rbc b wires (d4.drop b) ((d4.take b).reverse ++ b11 :: b10 :: b01 :: b00 :: d'_cur)
      { v3 with ret := 4 } S4
      (by simp [S4, S3, S2, S1, hout]) (by simp [S4, S3]) (by simp [S4, S3, S2, S1, ha'])
      (by simp [S4, S3, S2, S1, hb]) (by simp [S4, S3, S2, S1, hb'])
      (by simp [S4, S3, S2]) (by simp [S4, S3, S2]) hS4w (by simp [S4])
    rw [if_pos ⟨by simp; omega, by rw [hwlen]; exact hw2_lt⟩] at hrbc2
    obtain ⟨v4, h40, h41, h42, h43, _, hrbc2_r⟩ := hrbc2
    change ReachesIn _ (some ⟨some .eIdx2Pop, v4, _⟩) _ at hrbc2_r
    let S5 := Function.update (Function.update (Function.update S4
      .a (List.replicate w2 true)) .d ((d4.drop b).drop b))
      .d' (((d4.drop b).take b).reverse ++ ((d4.take b).reverse ++ b11 :: b10 :: b01 :: b00 :: d'_cur))
    let val2 := wires[w2]?.getD false
    obtain ⟨v5, h50, hidx2⟩ := run_eIdx2Pop w2 wires [] (by rw [hwlen]; exact hw2_lt) val1 [ys] v4 S5
      (by simp [S5]) (by simp [S5, hS4w]) (by simp [S5, S4]) (by simp [S5, S4, S3, S2, S1, htmp])
    let outBit := decodeOp b00 b01 b10 b11 val1 val2
    have hv5r0 : v5.r0 = outBit := by
      rw [h50, h40, h30, h20, h10, h41, h31, h21, h11, h42, h32, h22, h12, h43, h33, h23, h13]
    let S6 := Function.update (Function.update (Function.update (Function.update S5
      .a []) .w (wires.drop w2)) .w' ((wires.take w2).reverse ++ [])) .tmp [ys]
    obtain ⟨v6, h60, _, _, _, _, _, hidx2r⟩ := run_moveLoop .w' .w (by decide) .eIdx2Rest .eAppend1 rfl v5 S6
    let S7 := Function.update (Function.update S6 .w' []) .w ((S6 .w').reverse ++ S6 .w)
    have hS7w : S7 .w = wires := by simp [S7, S6, List.take_append_drop]
    obtain ⟨v7, happ1⟩ := run_eAppend1 v6 S7
    let S8 := Function.update (Function.update S7 .w []) .w' (v6.r0 :: ((S7 .w).reverse ++ S7 .w'))
    obtain ⟨v8, _, _, _, _, _, _, happ2⟩ := run_moveLoop .w' .w (by decide) .eAppend2 .eGateLoop rfl v7 S8
    let S9 := Function.update (Function.update S8 .w' []) .w ((S8 .w').reverse ++ S8 .w)
    have hS9w : S9 .w = wires ++ [outBit] := by
      simp [S9, S8, S7, S6, hS7w, h60, hv5r0]
    have hS9d : S9 .d = D.drop ((done + 1) * (4 + 2 * b)) := by
      have : (d4.drop b).drop b = D.drop ((done + 1) * (4 + 2 * b)) := by
        have hdrop4 : D.drop (done * (4 + 2 * b) + 4) = d4 := by
          rw [← List.drop_drop, hd_eq]; rfl
        rw [List.drop_drop, ← hdrop4, List.drop_drop]
        congr 1; ring
      simp [S9, S8, S7, S6, S5, S4, S3, S2, this]
    have hS9d' : S9 .d' = (D.take ((done + 1) * (4 + 2 * b))).reverse := by
      have htak : D.take ((done + 1) * (4 + 2 * b)) =
          D.take (done * (4 + 2 * b)) ++ b00 :: b01 :: b10 :: b11 :: d4.take b ++ (d4.drop b).take b := by
        have h1 : (done + 1) * (4 + 2 * b) = done * (4 + 2 * b) + (4 + 2 * b) := by ring
        rw [h1, List.take_add, hchunk_eq]
        have h2 : d4.take (2 * b) = d4.take b ++ (d4.drop b).take b := by
          rw [← List.take_add]; congr 1; omega
        rw [h2]; simp [List.append_assoc]
      simp [S9, S8, S7, S6, S5, S4, S3, S2, d'_cur, htak, List.reverse_append, List.append_assoc]
    have hih := ih (done + 1) (by omega) (wires ++ [outBit]) (by simp [hwlen]; omega) ys v8 S9
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hout])
      (by simp [S9, S8, S7, S6]) (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, ha'])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hb]) (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hb'])
      (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]) (by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, List.replicate_succ])
      hS9d hS9d' hS9w (by simp [S9]) (by simp [S9, S8, S7, S6])
    dsimp only at hih
    have heval_eq : evalGates b D wires done (rem + 1) = evalGates b D (wires ++ [outBit]) (done + 1) rem := by
      simp only [evalGates, hg_def, outBit, val1, val2, w1, w2]
    rw [heval_eq]
    have hstep_cost : (rem + 1 + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) =
        (rem + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) +
        (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) := by ring
    have hrbc_le : b * (5 * wires.length + 10) ≤ b * (5 * (n + s) + 10) :=
      Nat.mul_le_mul_left b (by omega)
    have h2rbc : 2 * (b * (5 * (n + s) + 10)) = 2 * b * (5 * (n + s) + 10) := by ring
    have hS3w'_len : (S3 .w').length = w1 := by simp [S3, List.length_take, hwlen]; omega
    have hS6w'_len : (S6 .w').length = w2 := by simp [S6, List.length_take, hwlen]; omega
    have hS7w_len : (S7 .w).length = n + done := by rw [hS7w, hwlen]
    have hS8w'_len : (S8 .w').length = n + done + 1 := by
      have hS7w' : S7 .w' = [] := by simp [S7]
      simp [S8, hS7w, hS7w', hwlen]
    have hpre := reaches_chain (reaches_step1 hstep1)
      (reaches_chain hrbc1_r (reaches_chain hidx1 (reaches_chain hidx1r
        (reaches_chain hrbc2_r (reaches_chain hidx2 (reaches_chain hidx2r
          (reaches_chain happ1 happ2)))))))
    by_cases heq : ((evalGates b D (wires ++ [outBit]) (done + 1) rem)[(decodeCircuit s b D).2]?.getD false == ys) = true
    · rw [if_pos heq] at hih ⊢
      obtain ⟨v9, hrest⟩ := hih
      refine ⟨v9, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update (Function.update (Function.update S9
          .s (List.replicate s true)) .s' []) .w []) .d D) .d' []) .tmp [] =
        Function.update (Function.update (Function.update (Function.update (Function.update (Function.update S
          .s (List.replicate s true)) .s' []) .w []) .d D) .d' []) .tmp [] := by
        funext k; cases k <;> simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, Function.update, ha, hw']
      rw [hupd] at hrest
      refine reaches_weaken (reaches_chain hpre hrest) ?_
      rw [hS3w'_len, hS6w'_len, hS7w_len, hS8w'_len]
      omega
    · rw [if_neg heq] at hih ⊢
      have htot9 : totalNonOut S9 ≤ totalNonOut S + 1 := by
        have h1 : (S9 .inp).length = (S .inp).length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h2 : (S9 .x).length = (S .x).length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h3 : (S9 .n).length = (S .n).length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h4 : (S9 .n').length = (S .n').length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h5 : (S9 .b).length = (S .b).length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h6 : (S9 .b').length = (S .b').length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1]
        have h7 : (S9 .s).length + (S9 .s').length = (S .s).length + (S .s').length := by
          simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, hs, hs']; omega
        have h8 : (S9 .d).length + (S9 .d').length = (S .d).length + (S .d').length := by
          rw [hS9d, hS9d', hd, hd']; simp [hDlen]
          have : (done + 1) * (4 + 2 * b) ≤ s * (4 + 2 * b) + b := by
            have := Nat.mul_le_mul_right (4 + 2 * b) (show done + 1 ≤ s by omega); omega
          have : done * (4 + 2 * b) ≤ s * (4 + 2 * b) + b := by
            have := Nat.mul_le_mul_right (4 + 2 * b) (show done ≤ s by omega); omega
          omega
        have h9 : (S9 .w).length = (S .w).length + 1 := by rw [hS9w, hw]; simp
        have h10 : (S9 .w').length = (S .w').length := by simp [S9, hw']
        have h11 : (S9 .a).length = (S .a).length := by simp [S9, S8, S7, S6, ha]
        have h12 : (S9 .a').length = (S .a').length := by simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, ha']
        have h13 : (S9 .tmp).length = (S .tmp).length := by simp [S9, S8, S7, S6, htmp]
        unfold totalNonOut; omega
      refine reaches_weaken (reaches_chain hpre hih) ?_
      rw [hS3w'_len, hS6w'_len, hS7w_len, hS8w'_len]
      omega

/-- Read `n` bits from `x` into `w'` (`yReadX`), restoring `n' -> n` (`yRestN`) and reversing `w' -> w` (`yRevW`). -/
lemma run_yReadX (k0 : ℕ) :
    ∀ (k1 : ℕ) (xs acc : List Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_hn : S .n = List.replicate k0 true) (_hn' : S .n' = List.replicate k1 true)
      (_hx : S .x = xs) (_hw' : S .w' = acc),
      if k0 ≤ xs.length then
        ∃ v' : St, v'.r0 = v.r0 ∧
          ReachesIn ⟨some .yReadX, v, S⟩
            (some ⟨some .yRestN, v',
              Function.update (Function.update (Function.update (Function.update S
                .n []) .n' (List.replicate (k0 + k1) true))
                .x (xs.drop k0)) .w' ((xs.take k0).reverse ++ acc)⟩)
            (k0 + 1)
      else
        ReachesIn ⟨some .yReadX, v, S⟩ (some (haltList isoTM [false]))
          (totalNonOut S + xs.length + 20) := by
  induction k0 with
  | zero =>
    intro k1 xs acc v S hout hn hn' hx hw'
    simp only [Nat.zero_le, ↓reduceIte, zero_add, List.drop_zero, List.take_zero, List.reverse_nil, List.nil_append]
    refine ⟨{ v with r5 := false }, rfl, ?_⟩
    have hupd : Function.update (Function.update (Function.update (Function.update S
        .n []) .n' (List.replicate k1 true)) .x xs) .w' acc = S := by
      funext k; cases k <;> simp [Function.update, hn, hn', hx, hw']
    rw [hupd]
    apply reaches_step1
    have hn0 : Function.update S .n [] = S := Function.update_eq_self_iff.mpr hn.symm
    simp [TM2.step, TM2.stepAux, isoProg, hn, hn0]
  | succ k0 ih =>
    intro k1 xs acc v S hout hn hn' hx hw'
    cases xs with
    | nil =>
      simp only [List.length_nil, show ¬ (k0 + 1 ≤ 0) by omega, ↓reduceIte]
      let S1 := Function.update (Function.update S .n (List.replicate k0 true)) .n' (true :: List.replicate k1 true)
      have hst : TM2.step isoProg ⟨some .yReadX, v, S⟩ = some ⟨some .reject, { v with r5 := false }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, hn, hn', hx, List.replicate_succ, S1]
      have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hn, hn']; omega
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
    | cons c tl =>
      let S1 := Function.update (Function.update (Function.update (Function.update S
        .n (List.replicate k0 true)) .n' (true :: List.replicate k1 true)) .x tl) .w' (c :: acc)
      have hst : TM2.step isoProg ⟨some .yReadX, v, S⟩ = some ⟨some .yReadX, { v with r5 := c }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, moveOne, hn, hn', hx, hw', List.replicate_succ, S1]
      have hih := ih (k1 + 1) tl (c :: acc) { v with r5 := c } S1
        (by simp [S1, hout]) (by simp [S1]) (by simp [S1, List.replicate_succ]) (by simp [S1]) (by simp [S1])
      by_cases hle : k0 ≤ tl.length
      · rw [if_pos (by simp; omega)]
        rw [if_pos hle] at hih
        obtain ⟨v', h0, hrest⟩ := hih
        refine ⟨v', h0, ?_⟩
        have hupd : Function.update (Function.update (Function.update (Function.update S1
            .n []) .n' (List.replicate (k0 + (k1 + 1)) true)) .x (tl.drop k0)) .w' ((tl.take k0).reverse ++ c :: acc) =
          Function.update (Function.update (Function.update (Function.update S
            .n []) .n' (List.replicate (k0 + 1 + k1) true)) .x ((c :: tl).drop (k0 + 1))) .w' (((c :: tl).take (k0 + 1)).reverse ++ acc) := by
          funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc,
            show k0 + (k1 + 1) = k0 + 1 + k1 by omega]
        rw [hupd] at hrest
        exact reaches_weaken (reaches_chain (reaches_step1 hst) hrest) (by omega)
      · rw [if_neg (by simp; omega)]
        rw [if_neg hle] at hih
        have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hn, hn', hx, hw']; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hst) hih) (by simp; omega)

/-- Phase 3 (`yLoop`): streams `parseSlots n r3` and verifies every active slot against `decodeCircuit s b D`. -/
lemma run_phase3 (D : List Bool) (n s b : ℕ) (hval : validEnc n s b D = true) :
    ∀ (m : ℕ) (r3 : List Bool) (_hlen : r3.length ≤ m) (v : St),
      let lim := n + s
      let slotB := (s + 1) * (2 * b * (5 * lim + 10) + 10 * lim + 40) + s + D.length + 5 * n + 80
      match parseSlots n r3 with
      | some (Y, r4) =>
        if Y.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2)) then
          ∃ v' : St, ReachesIn ⟨some .yLoop, v, baseStk r3 D n s b⟩
            (some ⟨some .rLoop, v', baseStk r4 D n s b⟩) ((r3.length + 1) * slotB)
        else
          ReachesIn ⟨some .yLoop, v, baseStk r3 D n s b⟩ (some (haltList isoTM [false]))
            (totalNonOut (baseStk r3 D n s b) + (r3.length + 1) * slotB)
      | none =>
        ReachesIn ⟨some .yLoop, v, baseStk r3 D n s b⟩ (some (haltList isoTM [false]))
          (totalNonOut (baseStk r3 D n s b) + (r3.length + 1) * slotB) := by
  intro m; induction m with
  | zero =>
    intro r3 hlen v
    have hr3 : r3 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr3
    simp only [parseSlots]
    have hst : TM2.step isoProg ⟨some .yLoop, v, baseStk [] D n s b⟩ =
        some ⟨some .reject, { v with r5 := false }, baseStk [] D n s b⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
    exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by simp; omega)
  | succ m ih =>
    intro r3 hlen v
    dsimp only
    let lim := n + s
    let slotB := (s + 1) * (2 * b * (5 * lim + 10) + 10 * lim + 40) + s + D.length + 5 * n + 80
    cases r3 with
    | nil =>
      simp only [parseSlots]
      have hst : TM2.step isoProg ⟨some .yLoop, v, baseStk [] D n s b⟩ =
          some ⟨some .reject, { v with r5 := false }, baseStk [] D n s b⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by simp [slotB]; omega)
    | cons c tl =>
      cases c with
      | false =>
        simp only [parseSlots, List.all_nil, ↓reduceIte]
        refine ⟨{ v with r4 := false, r5 := true }, ?_⟩
        have hst : TM2.step isoProg ⟨some .yLoop, v, baseStk (false :: tl) D n s b⟩ =
            some ⟨some .rLoop, { v with r4 := false, r5 := true }, baseStk tl D n s b⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
          funext k; cases k <;> simp [Function.update, baseStk]
        exact reaches_weaken (reaches_step1 hst) (by
          have : 1 ≤ (tl.length + 1 + 1) * slotB := by
            have : 1 ≤ slotB := by omega
            exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by omega))
          simpa using this)
      | true =>
        cases tl with
        | nil =>
          simp only [parseSlots]
          let S1 := Function.update (baseStk [true] D n s b) .x []
          have hst : TM2.step isoProg ⟨some .yLoop, v, baseStk [true] D n s b⟩ =
              some ⟨some .reject, { v with r4 := true, r5 := false }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, S1]
          have htot : totalNonOut S1 ≤ totalNonOut (baseStk [true] D n s b) := by
            unfold totalNonOut; simp [S1, baseStk]
          exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, baseStk]))) (by
            have : 80 ≤ (1 + 1) * slotB := by
              have : 80 ≤ slotB := by omega
              exact Nat.le_trans this (Nat.le_mul_of_pos_left _ (by omega))
            simpa using by omega)
        | cons act rest =>
          let S1 := baseStk rest D n s b
          have hst1 : TM2.step isoProg ⟨some .yLoop, v, baseStk (true :: act :: rest) D n s b⟩ =
              some ⟨some .yReadX, { v with r0 := act, r4 := true, r5 := true }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, S1]
            funext k; cases k <;> simp [Function.update, baseStk]
          have hread := run_yReadX n 0 rest [] { v with r0 := act, r4 := true, r5 := true } S1
            rfl rfl rfl rfl rfl
          by_cases hlen_n : n ≤ rest.length
          · rw [if_pos hlen_n] at hread
            obtain ⟨v1, h10, hread_r⟩ := hread
            let S2 := Function.update (Function.update (Function.update (Function.update S1
              .n []) .n' (List.replicate (n + 0) true)) .x (rest.drop n)) .w' ((rest.take n).reverse ++ [])
            obtain ⟨v2, h20, _, _, _, _, _, hrestN⟩ := run_moveLoop .n' .n (by decide) .yRestN .yRevW rfl v1 S2
            let S3 := Function.update (Function.update S2 .n' []) .n ((S2 .n').reverse ++ S2 .n)
            have hrevW : ∀ (wl acc : List Bool) (v0 : St) (S0 : K → List Bool),
                S0 .w' = wl → S0 .w = acc →
                ∃ v3 : St, v3.r0 = v0.r0 ∧
                  ReachesIn ⟨some .yRevW, v0, S0⟩
                    (some ⟨some .yRevW, v3, Function.update (Function.update S0 .w' []) .w (wl.reverse ++ acc)⟩)
                    wl.length := by
              intro wl; induction wl with
              | nil =>
                intro acc v0 S0 hw' hw
                refine ⟨v0, rfl, ?_⟩
                have hupd : Function.update (Function.update S0 .w' []) .w ([] ++ acc) = S0 := by
                  funext k; cases k <;> simp [Function.update, hw', hw]
                simp only [List.reverse_nil, hupd]; exact reaches_refl _
              | cons c wtl ihw =>
                intro acc v0 S0 hw' hw
                let S0' := Function.update (Function.update S0 .w' wtl) .w (c :: acc)
                have hst : TM2.step isoProg ⟨some .yRevW, v0, S0⟩ =
                    some ⟨some .yRevW, { v0 with r5 := c }, S0'⟩ := by
                  simp [TM2.step, TM2.stepAux, isoProg, moveOne, hw', hw, S0']
                obtain ⟨v3, h0, hr⟩ := ihw (c :: acc) { v0 with r5 := c } S0' (by simp [S0']) (by simp [S0'])
                refine ⟨v3, h0, ?_⟩
                have hupd : Function.update (Function.update S0' .w' []) .w (wtl.reverse ++ c :: acc) =
                    Function.update (Function.update S0 .w' []) .w ((c :: wtl).reverse ++ acc) := by
                  funext k; cases k <;> simp [S0', Function.update, List.reverse_cons, List.append_assoc]
                rw [hupd] at hr
                exact reaches_weaken (reaches_chain (reaches_step1 hst) hr) (by simp; omega)
            obtain ⟨v3, h30, hrevW_r⟩ := hrevW (rest.take n).reverse [] v2 S3 (by simp [S3, S2]) (by simp [S3, S2, S1, baseStk])
            let S4 := Function.update (Function.update S3 .w' []) .w ((rest.take n).reverse.reverse ++ [])
            have hv3r0 : v3.r0 = act := by rw [h30, h20, h10]
            have hS4_eq : S4 = Function.update (baseStk (rest.drop n) D n s b) .w (rest.take n) := by
              funext k; cases k <;> simp [S4, S3, S2, S1, Function.update, baseStk]
            change ReachesIn _ (some ⟨some .yRevW, v3, S4⟩) _ at hrevW_r
            rw [hS4_eq] at hrevW_r
            cases hdrop : rest.drop n with
            | nil =>
              have hlt : rest.length < n + 1 := by
                have := List.drop_eq_nil_iff.mp hdrop; omega
              simp only [parseSlots, hlt, ↓reduceIte]
              have hst_end : TM2.step isoProg ⟨some .yRevW, v3, Function.update (baseStk [] D n s b) .w (rest.take n)⟩ =
                  some ⟨some .reject, { v3 with r5 := false }, Function.update (baseStk [] D n s b) .w (rest.take n)⟩ := by
                simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk]
              rw [hdrop] at hrevW_r
              have htot4 : totalNonOut (Function.update (baseStk [] D n s b) .w (rest.take n)) ≤
                  totalNonOut (baseStk (true :: act :: rest) D n s b) := by
                unfold totalNonOut; simp [baseStk]; omega
              have hchain := reaches_chain (reaches_step1 hst1) (reaches_chain hread_r
                (reaches_chain hrestN (reaches_chain hrevW_r
                  (reaches_chain (reaches_step1 hst_end) (run_reject _ _ (by simp [baseStk]))))))
              refine reaches_weaken hchain ?_
              have hS2n' : (S2 .n').length = n := by simp [S2]
              rw [hS2n']
              have : (rest.take n).length = n := by simp [hlen_n]
              have hmul : 1 * slotB ≤ ((true :: act :: rest).length + 1) * slotB :=
                Nat.mul_le_mul_right slotB (by simp)
              dsimp only [slotB, lim] at hmul ⊢
              simp only [List.length_reverse] at *
              omega
            | cons ys tail =>
              have hnot_lt : ¬ rest.length < n + 1 := by
                have hlen_drop : (rest.drop n).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop; omega
              have hdrop_n1 : rest.drop (n + 1) = tail := by
                rw [← List.drop_drop, hdrop]; rfl
              simp only [parseSlots, hnot_lt, ↓reduceIte, hdrop, List.headD_cons, hdrop_n1]
              have htail_le_rest : tail.length + n + 1 = rest.length := by
                have hlen_drop : (rest.drop n).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop; omega
              have htail_lt : tail.length ≤ m := by
                simp only [List.length_cons] at hlen; omega
              have hS2n' : (S2 .n').length = n := by simp [S2]
              have htak_len : (rest.take n).length = n := by simp [hlen_n]
              have hmul_step : ((true :: act :: rest).length + 1) * slotB ≥ (tail.length + 1) * slotB + slotB := by
                have : tail.length + 1 + 1 ≤ (true :: act :: rest).length + 1 := by simp; omega
                calc (tail.length + 1) * slotB + slotB = (tail.length + 1 + 1) * slotB := by ring
                  _ ≤ ((true :: act :: rest).length + 1) * slotB := Nat.mul_le_mul_right slotB this
              dsimp only [slotB, lim] at hmul_step ⊢
              cases act with
              | false =>
                have hst_skip : TM2.step isoProg ⟨some .yRevW, v3, Function.update (baseStk (ys :: tail) D n s b) .w (rest.take n)⟩ =
                    some ⟨some .ySkipClrW, { v3 with r4 := ys, r5 := true },
                      Function.update (baseStk tail D n s b) .w (rest.take n)⟩ := by
                  simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk, hv3r0]
                  funext k; cases k <;> simp [Function.update, baseStk]
                obtain ⟨v4, _, _, _, _, _, _, hclrW⟩ :=
                  run_clearLoop .w .ySkipClrW .yLoop rfl { v3 with r4 := ys, r5 := true }
                    (Function.update (baseStk tail D n s b) .w (rest.take n))
                have hclr_upd : Function.update (Function.update (baseStk tail D n s b) .w (rest.take n)) .w [] =
                    baseStk tail D n s b := by
                  funext k; cases k <;> simp [Function.update, baseStk]
                rw [hclr_upd] at hclrW
                rw [hdrop] at hrevW_r
                have hpre := reaches_chain (reaches_step1 hst1) (reaches_chain hread_r
                  (reaches_chain hrestN (reaches_chain hrevW_r (reaches_chain (reaches_step1 hst_skip) hclrW))))
                have hih := ih tail htail_lt v4
                cases hp : parseSlots n tail with
                | none =>
                  simp only [hp, Option.map_none] at hih ⊢
                  have htot_tail : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: false :: rest) D n s b) := by
                    unfold totalNonOut; simp [baseStk]; omega
                  refine reaches_weaken (reaches_chain hpre hih) ?_
                  rw [hS2n'] at *; simp only [List.length_reverse, htak_len, Function.update_self] at *
                  omega
                | some p =>
                  rcases p with ⟨Ytl, r4⟩
                  simp only [hp, Option.map_some, List.all_cons, Bool.not_false, Bool.true_or, Bool.true_and] at hih ⊢
                  by_cases hall : (Ytl.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) = true
                  · rw [if_pos hall] at hih ⊢
                    obtain ⟨vfin, hrest⟩ := hih
                    refine ⟨vfin, reaches_weaken (reaches_chain hpre hrest) ?_⟩
                    rw [hS2n'] at *; simp only [List.length_reverse, htak_len, Function.update_self] at *
                    omega
                  · rw [if_neg hall] at hih ⊢
                    have htot_tail : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: false :: rest) D n s b) := by
                      unfold totalNonOut; simp [baseStk]; omega
                    refine reaches_weaken (reaches_chain hpre hih) ?_
                    rw [hS2n'] at *; simp only [List.length_reverse, htak_len, Function.update_self] at *
                    omega
              | true =>
                let S5 := Function.update (Function.update (baseStk tail D n s b) .w (rest.take n)) .tmp [ys]
                have hst_eval : TM2.step isoProg ⟨some .yRevW, v3, Function.update (baseStk (ys :: tail) D n s b) .w (rest.take n)⟩ =
                    some ⟨some .eGateLoop, { v3 with r4 := ys, r5 := true }, S5⟩ := by
                  simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk, hv3r0, S5]
                  funext k; cases k <;> simp [Function.update, baseStk]
                have heval := run_eGateLoop n s b D hval s 0 (by omega) (rest.take n) htak_len ys
                  { v3 with r4 := ys, r5 := true } S5
                  (by simp [S5, baseStk]) (by simp [S5, baseStk]) (by simp [S5, baseStk])
                  (by simp [S5, baseStk]) (by simp [S5, baseStk]) (by simp [S5, baseStk])
                  (by simp [S5, baseStk]) (by simp [S5, baseStk]) (by simp [S5, baseStk])
                  (by simp [S5]) (by simp [S5, baseStk]) (by simp [S5])
                dsimp only at heval
                rw [evalGates_eq_evalWires] at heval
                change if (run (decodeCircuit s b D) (rest.take n) == ys) = true then _ else _ at heval
                rw [hdrop] at hrevW_r
                have hpre := reaches_chain (reaches_step1 hst1) (reaches_chain hread_r
                  (reaches_chain hrestN (reaches_chain hrevW_r (reaches_step1 hst_eval))))
                by_cases hrun : (run (decodeCircuit s b D) (rest.take n) == ys) = true
                · rw [if_pos hrun] at heval
                  obtain ⟨v4, heval_r⟩ := heval
                  have hS5_fin : Function.update (Function.update (Function.update (Function.update (Function.update
                      (Function.update S5 .s (List.replicate s true)) .s' []) .w []) .d D) .d' []) .tmp [] =
                    baseStk tail D n s b := by
                    funext k; cases k <;> simp [S5, Function.update, baseStk]
                  rw [hS5_fin] at heval_r
                  have hpre2 := reaches_chain hpre heval_r
                  have hih := ih tail htail_lt v4
                  cases hp : parseSlots n tail with
                  | none =>
                    simp only [hp, Option.map_none] at hih ⊢
                    have htot_tail : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: true :: rest) D n s b) := by
                      unfold totalNonOut; simp [baseStk]; omega
                    refine reaches_weaken (reaches_chain hpre2 hih) ?_
                    rw [hS2n'] at *; simp only [List.length_reverse, htak_len] at *
                    omega
                  | some p =>
                    rcases p with ⟨Ytl, r4⟩
                    simp only [hp, Option.map_some, List.all_cons, Bool.not_true, Bool.false_or,
                      htak_len, decide_true, Bool.true_and, hrun] at hih ⊢
                    by_cases hall : (Ytl.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) = true
                    · rw [if_pos hall] at hih ⊢
                      obtain ⟨vfin, hrest⟩ := hih
                      refine ⟨vfin, reaches_weaken (reaches_chain hpre2 hrest) ?_⟩
                      rw [hS2n'] at *; simp only [List.length_reverse, htak_len] at *
                      omega
                    · rw [if_neg hall] at hih ⊢
                      have htot_tail : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: true :: rest) D n s b) := by
                        unfold totalNonOut; simp [baseStk]; omega
                      refine reaches_weaken (reaches_chain hpre2 hih) ?_
                      rw [hS2n'] at *; simp only [List.length_reverse, htak_len] at *
                      omega
                · rw [if_neg hrun] at heval
                  have htot5 : totalNonOut S5 ≤ totalNonOut (baseStk (true :: true :: rest) D n s b) := by
                    unfold totalNonOut; simp [S5, baseStk, htak_len]; omega
                  have hfail_reach : ReachesIn ⟨some .yLoop, v, baseStk (true :: true :: rest) D n s b⟩
                      (some (haltList isoTM [false]))
                      (totalNonOut (baseStk (true :: true :: rest) D n s b) + ((true :: true :: rest).length + 1) * slotB) := by
                    refine reaches_weaken (reaches_chain hpre heval) ?_
                    dsimp only [slotB, lim]
                    rw [hS2n'] at *; simp only [List.length_reverse, htak_len] at *
                    omega
                  cases hp : parseSlots n tail with
                  | none =>
                    simp only [hp, Option.map_none]
                    exact hfail_reach
                  | some p =>
                    rcases p with ⟨Ytl, r4⟩
                    have hrun_f : (run (decodeCircuit s b D) (rest.take n) == ys) = false := by
                      cases h : (run (decodeCircuit s b D) (rest.take n) == ys) <;> simp_all
                    simp only [hp, Option.map_some, List.all_cons, Bool.not_true, Bool.false_or,
                      htak_len, decide_true, Bool.true_and, hrun_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                    exact hfail_reach
          · rw [if_neg hlen_n] at hread
            have hlt : rest.length < n + 1 := by omega
            simp only [parseSlots, hlt, ↓reduceIte]
            have htot1 : totalNonOut S1 ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
              unfold totalNonOut; simp [S1, baseStk]; omega
            refine reaches_weaken (reaches_chain (reaches_step1 hst1) hread) ?_
            have h1 : rest.length + 21 ≤ ((true :: act :: rest).length + 1) * slotB := by
              have hsb : 21 ≤ slotB := by dsimp only [slotB]; omega
              have := Nat.mul_le_mul (show rest.length + 1 ≤ (true :: act :: rest).length + 1 by simp) hsb
              omega
            dsimp only [slotB, lim] at h1 ⊢; omega

/- ## 10. Phase 4: Streaming `check_rows` (`rLoop .. rRewD`) -/

lemma run_rDot (d : List Bool) :
    ∀ (d' xs : List Bool) (v : St) (S : K → List Bool)
      (_hout : S .out = [])
      (_hd : S .d = d) (_hd' : S .d' = d') (_hx : S .x = xs),
      if d.length ≤ xs.length then
        ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = xor v.r1 (listDotXor (xs.take d.length) d) ∧
          ReachesIn ⟨some .rDot, v, S⟩
            (some ⟨some .rRewD, v',
              Function.update (Function.update (Function.update S
                .d []) .d' (d.reverse ++ d')) .x (xs.drop d.length)⟩)
            (d.length + 1)
      else
        ReachesIn ⟨some .rDot, v, S⟩ (some (haltList isoTM [false]))
          (totalNonOut S + xs.length + 20) := by
  induction d with
  | nil =>
    intro d' xs v S hout hd hd' hx
    simp only [List.length_nil, Nat.zero_le, ↓reduceIte, List.take_zero, listDotXor, Bool.xor_false,
      List.reverse_nil, List.nil_append, List.drop_zero]
    refine ⟨{ v with r5 := false }, rfl, rfl, ?_⟩
    have hupd : Function.update (Function.update (Function.update S .d []) .d' d') .x xs = S := by
      funext k; cases k <;> simp [Function.update, hd, hd', hx]
    rw [hupd]
    apply reaches_step1
    simp [TM2.step, TM2.stepAux, isoProg, popInto, hd]
  | cons di dtl ih =>
    intro d' xs v S hout hd hd' hx
    cases xs with
    | nil =>
      simp only [List.length_cons, List.length_nil, show ¬ (dtl.length + 1 ≤ 0) by omega, ↓reduceIte]
      let S1 := Function.update (Function.update S .d dtl) .d' (di :: d')
      have hst : TM2.step isoProg ⟨some .rDot, v, S⟩ =
          some ⟨some .reject, { v with r4 := di, r5 := false }, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, hd, hd', hx, S1]
      have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hd, hd']; omega
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 (by simp [S1, hout]))) (by omega)
    | cons ai xtl =>
      let S1 := Function.update (Function.update (Function.update S .d dtl) .d' (di :: d')) .x xtl
      let v1 : St := { v with r1 := xor v.r1 (ai && di), r4 := di, r5 := true }
      have hst : TM2.step isoProg ⟨some .rDot, v, S⟩ = some ⟨some .rDot, v1, S1⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, hd, hd', hx, S1, v1]
      have hih := ih (di :: d') xtl v1 S1 (by simp [S1, hout]) (by simp [S1]) (by simp [S1]) (by simp [S1])
      by_cases hle : dtl.length ≤ xtl.length
      · rw [if_pos (by simp; omega)]
        rw [if_pos hle] at hih
        obtain ⟨v', h0, h1, hrest⟩ := hih
        refine ⟨v', h0, ?_, ?_⟩
        · simp only [List.length_cons, List.take_succ_cons, listDotXor]
          rw [h1]; dsimp only [v1]
          cases v.r1 <;> cases (ai && di) <;> cases listDotXor (xtl.take dtl.length) dtl <;> rfl
        · have hupd : Function.update (Function.update (Function.update S1 .d []) .d' (dtl.reverse ++ di :: d')) .x (xtl.drop dtl.length) =
              Function.update (Function.update (Function.update S .d []) .d' ((di :: dtl).reverse ++ d')) .x ((ai :: xtl).drop (dtl.length + 1)) := by
            funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
          rw [hupd] at hrest
          exact reaches_weaken (reaches_chain (reaches_step1 hst) hrest) (by simp; omega)
      · rw [if_neg (by simp; omega)]
        rw [if_neg hle] at hih
        have htot : totalNonOut S1 ≤ totalNonOut S := by unfold totalNonOut; simp [S1, hd, hd', hx]; omega
        exact reaches_weaken (reaches_chain (reaches_step1 hst) hih) (by simp; omega)

lemma run_rRewD (d' d : List Bool) (v : St) (S : K → List Bool)
    (hd' : S .d' = d') (hd : S .d = d) :
    ∃ v' : St, v'.r0 = v.r0 ∧ v'.r1 = v.r1 ∧
      ReachesIn ⟨some .rRewD, v, S⟩
        (some ⟨some .rRewD, v', Function.update (Function.update S .d' []) .d (d'.reverse ++ d)⟩)
        d'.length := by
  induction d' generalizing d v S with
  | nil =>
    refine ⟨v, rfl, rfl, ?_⟩
    have hupd : Function.update (Function.update S .d' []) .d ([] ++ d) = S := by
      funext k; cases k <;> simp [Function.update, hd', hd]
    simp only [List.reverse_nil, hupd]; exact reaches_refl _
  | cons c tl ih =>
    let S1 := Function.update (Function.update S .d' tl) .d (c :: d)
    have hst : TM2.step isoProg ⟨some .rRewD, v, S⟩ = some ⟨some .rRewD, { v with r5 := c }, S1⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, moveOne, hd', hd, S1]
    obtain ⟨v', h0, h1, hr⟩ := ih (c :: d) { v with r5 := c } S1 (by simp [S1]) (by simp [S1])
    refine ⟨v', h0, h1, ?_⟩
    have hupd : Function.update (Function.update S1 .d' []) .d (tl.reverse ++ c :: d) =
        Function.update (Function.update S .d' []) .d ((c :: tl).reverse ++ d) := by
      funext k; cases k <;> simp [S1, Function.update, List.reverse_cons, List.append_assoc]
    rw [hupd] at hr
    exact reaches_weaken (reaches_chain (reaches_step1 hst) hr) (by simp; omega)

lemma run_phase4 (D : List Bool) (n s b : ℕ) :
    ∀ (m : ℕ) (r4 : List Bool) (_hlen : r4.length ≤ m) (v : St),
      let rowB := 2 * D.length + 30
      match parseSlots D.length r4 with
      | some (rows, r5) =>
        if rows.all fun row => !row.1 || (decide (row.2.1.length = D.length) && (listDotXor row.2.1 D == row.2.2)) then
          ∃ v' : St, ReachesIn ⟨some .rLoop, v, baseStk r4 D n s b⟩
            (some ⟨some .pLoop, v', baseStk r5 D n s b⟩) ((r4.length + 1) * rowB)
        else
          ReachesIn ⟨some .rLoop, v, baseStk r4 D n s b⟩ (some (haltList isoTM [false]))
            (totalNonOut (baseStk r4 D n s b) + (r4.length + 1) * rowB)
      | none =>
        ReachesIn ⟨some .rLoop, v, baseStk r4 D n s b⟩ (some (haltList isoTM [false]))
          (totalNonOut (baseStk r4 D n s b) + (r4.length + 1) * rowB) := by
  intro m; induction m with
  | zero =>
    intro r4 hlen v
    have hr4 : r4 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr4
    simp only [parseSlots]
    have hst : TM2.step isoProg ⟨some .rLoop, v, baseStk [] D n s b⟩ =
        some ⟨some .reject, { v with r5 := false }, baseStk [] D n s b⟩ := by
      simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
    exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by simp; omega)
  | succ m ih =>
    intro r4 hlen v
    dsimp only
    let rowB := 2 * D.length + 30
    cases r4 with
    | nil =>
      simp only [parseSlots]
      have hst : TM2.step isoProg ⟨some .rLoop, v, baseStk [] D n s b⟩ =
          some ⟨some .reject, { v with r5 := false }, baseStk [] D n s b⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by simp [rowB]; omega)
    | cons c tl =>
      cases c with
      | false =>
        simp only [parseSlots, List.all_nil, ↓reduceIte]
        refine ⟨{ v with r4 := false, r5 := true }, ?_⟩
        have hst : TM2.step isoProg ⟨some .rLoop, v, baseStk (false :: tl) D n s b⟩ =
            some ⟨some .pLoop, { v with r4 := false, r5 := true }, baseStk tl D n s b⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
          funext k; cases k <;> simp [Function.update, baseStk]
        exact reaches_weaken (reaches_step1 hst) (by
          have h1 : 1 ≤ rowB := by simp [rowB]
          have h2 : rowB ≤ ((false :: tl).length + 1) * rowB :=
            Nat.le_mul_of_pos_left rowB (show 0 < (false :: tl).length + 1 by simp)
          dsimp only [rowB] at h1 h2 ⊢
          omega)
      | true =>
        cases tl with
        | nil =>
          simp only [parseSlots]
          let S1 := baseStk [] D n s b
          have hst : TM2.step isoProg ⟨some .rLoop, v, baseStk [true] D n s b⟩ =
              some ⟨some .reject, { v with r4 := true, r5 := false }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, S1]
            funext k; cases k <;> simp [Function.update, baseStk]
          have htot : totalNonOut S1 ≤ totalNonOut (baseStk [true] D n s b) := by
            unfold totalNonOut; simp [S1, baseStk]
          exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ S1 rfl)) (by
            have : 2 * rowB = 4 * D.length + 60 := by omega
            simp only [List.length_singleton]; omega)
        | cons act rest =>
          let S1 := baseStk rest D n s b
          have hst1 : TM2.step isoProg ⟨some .rLoop, v, baseStk (true :: act :: rest) D n s b⟩ =
              some ⟨some .rDot, { v with r0 := act, r1 := false, r4 := true, r5 := true }, S1⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, S1]
            funext k; cases k <;> simp [Function.update, baseStk]
          have hdot := run_rDot D [] rest { v with r0 := act, r1 := false, r4 := true, r5 := true } S1 rfl rfl rfl rfl
          by_cases hle : D.length ≤ rest.length
          · rw [if_pos hle] at hdot
            obtain ⟨v1, h10, h11, hdot_r⟩ := hdot
            let S2 := Function.update (Function.update (Function.update S1 .d []) .d' (D.reverse ++ [])) .x (rest.drop D.length)
            obtain ⟨v2, h20, h21, hrew_r⟩ := run_rRewD (D.reverse ++ []) [] v1 S2 (by simp [S2]) (by simp [S2])
            have hS3 : Function.update (Function.update S2 .d' []) .d ((D.reverse ++ []).reverse ++ []) =
                baseStk (rest.drop D.length) D n s b := by
              funext k; cases k <;> simp [S2, S1, Function.update, baseStk]
            rw [hS3] at hrew_r
            have hv20 : v2.r0 = act := by rw [h20, h10]
            have hv21 : v2.r1 = listDotXor (rest.take D.length) D := by
              rw [h21, h11]; simp
            cases hdrop : rest.drop D.length with
            | nil =>
              have hlt : rest.length < D.length + 1 := by
                have := List.drop_eq_nil_iff.mp hdrop; omega
              simp only [parseSlots, hlt, ↓reduceIte]
              rw [hdrop] at hrew_r
              have hst_end : TM2.step isoProg ⟨some .rRewD, v2, baseStk [] D n s b⟩ =
                  some ⟨some .reject, { v2 with r5 := false }, baseStk [] D n s b⟩ := by
                simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk]
              have htot : totalNonOut (baseStk [] D n s b) ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
                unfold totalNonOut; simp [baseStk]
              refine reaches_weaken (reaches_chain (reaches_step1 hst1)
                (reaches_chain hdot_r (reaches_chain hrew_r (reaches_chain (reaches_step1 hst_end) (run_reject _ _ rfl))))) ?_
              have hmul : 1 * rowB ≤ ((true :: act :: rest).length + 1) * rowB := Nat.mul_le_mul_right rowB (by simp)
              dsimp only [rowB] at hmul ⊢
              simp only [List.append_nil, List.length_reverse] at *
              omega
            | cons yr tail =>
              have hnot_lt : ¬ rest.length < D.length + 1 := by
                have hlen_drop : (rest.drop D.length).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop; omega
              have hdrop1 : rest.drop (D.length + 1) = tail := by rw [← List.drop_drop, hdrop]; rfl
              simp only [parseSlots, hnot_lt, ↓reduceIte, hdrop, List.headD_cons, hdrop1]
              have htail_lt : tail.length ≤ m := by
                have hlen_drop : (rest.drop D.length).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop
                simp only [List.length_cons] at hlen; omega
              have htak_len : (rest.take D.length).length = D.length := by simp [hle]
              have hmul_step : (tail.length + 1) * rowB + rowB ≤ ((true :: act :: rest).length + 1) * rowB := by
                have hlen_drop : (rest.drop D.length).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop
                calc (tail.length + 1) * rowB + rowB = (tail.length + 1 + 1) * rowB := by ring
                  _ ≤ ((true :: act :: rest).length + 1) * rowB := Nat.mul_le_mul_right rowB (by simp; omega)
              dsimp only [rowB] at hmul_step ⊢
              rw [hdrop] at hrew_r
              let okRow : Bool := !(act && (listDotXor (rest.take D.length) D != yr))
              have hok_eq : (!act || (decide ((rest.take D.length).length = D.length) &&
                  (listDotXor (rest.take D.length) D == yr))) = okRow := by
                simp only [htak_len, decide_true, Bool.true_and, okRow]
                cases act <;> cases (listDotXor (rest.take D.length) D) <;> cases yr <;> rfl
              have htail_le_rest : tail.length ≤ rest.length := by
                have hlen_drop : (rest.drop D.length).length = tail.length + 1 := by rw [hdrop]; simp
                simp only [List.length_drop] at hlen_drop; omega
              by_cases hok : okRow = true
              · have hcond : (!act || !(listDotXor (rest.take D.length) D != yr)) = true := by
                  dsimp only [okRow] at hok; rw [← Bool.not_and]; exact hok
                have hst_ok : TM2.step isoProg ⟨some .rRewD, v2, baseStk (yr :: tail) D n s b⟩ =
                    some ⟨some .rLoop, { v2 with r4 := true, r5 := true }, baseStk tail D n s b⟩ := by
                  simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk, hv20, hv21, hcond]
                  funext k; cases k <;> simp [Function.update, baseStk]
                have hpre := reaches_chain (reaches_step1 hst1)
                  (reaches_chain hdot_r (reaches_chain hrew_r (reaches_step1 hst_ok)))
                have hih := ih tail htail_lt { v2 with r4 := true, r5 := true }
                cases hp : parseSlots D.length tail with
                | none =>
                  simp only [hp, Option.map_none] at hih ⊢
                  have htot : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
                    unfold totalNonOut; simp [baseStk]; omega
                  refine reaches_weaken (reaches_chain hpre hih) ?_
                  simp only [List.append_nil, List.length_reverse] at *; omega
                | some p =>
                  rcases p with ⟨Rtl, r5⟩
                  simp only [hp, Option.map_some, List.all_cons, hok_eq, hok, Bool.true_and] at hih ⊢
                  by_cases hall : (Rtl.all fun row => !row.1 || (decide (row.2.1.length = D.length) && (listDotXor row.2.1 D == row.2.2))) = true
                  · rw [if_pos hall] at hih ⊢
                    obtain ⟨vfin, hrest⟩ := hih
                    refine ⟨vfin, reaches_weaken (reaches_chain hpre hrest) ?_⟩
                    simp only [List.append_nil, List.length_reverse] at *; omega
                  · rw [if_neg hall] at hih ⊢
                    have htot : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
                      unfold totalNonOut; simp [baseStk]; omega
                    refine reaches_weaken (reaches_chain hpre hih) ?_
                    simp only [List.append_nil, List.length_reverse] at *; omega
              · have hok_f : okRow = false := Bool.eq_false_iff.mpr hok
                have hcond : (!act || !(listDotXor (rest.take D.length) D != yr)) = false := by
                  dsimp only [okRow] at hok_f; rw [← Bool.not_and]; exact hok_f
                have hst_bad : TM2.step isoProg ⟨some .rRewD, v2, baseStk (yr :: tail) D n s b⟩ =
                    some ⟨some .reject, { v2 with r4 := false, r5 := true }, baseStk tail D n s b⟩ := by
                  simp [TM2.step, TM2.stepAux, isoProg, moveOne, popInto, baseStk, hv20, hv21, hcond]
                  funext k; cases k <;> simp [Function.update, baseStk]
                have htot : totalNonOut (baseStk tail D n s b) ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
                  unfold totalNonOut; simp [baseStk]; omega
                have hfail : ReachesIn ⟨some .rLoop, v, baseStk (true :: act :: rest) D n s b⟩
                    (some (haltList isoTM [false]))
                    (totalNonOut (baseStk (true :: act :: rest) D n s b) + ((true :: act :: rest).length + 1) * rowB) := by
                  refine reaches_weaken (reaches_chain (reaches_step1 hst1)
                    (reaches_chain hdot_r (reaches_chain hrew_r (reaches_chain (reaches_step1 hst_bad) (run_reject _ _ rfl))))) ?_
                  dsimp only [rowB]
                  simp only [List.append_nil, List.length_reverse] at *; omega
                cases hp : parseSlots D.length tail with
                | none => simp only [hp, Option.map_none]; exact hfail
                | some p =>
                  rcases p with ⟨Rtl, r5⟩
                  simp only [hp, Option.map_some, List.all_cons, hok_eq, hok_f, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                  exact hfail
          · rw [if_neg hle] at hdot
            have hlt : rest.length < D.length + 1 := by omega
            simp only [parseSlots, hlt, ↓reduceIte]
            have htot1 : totalNonOut S1 ≤ totalNonOut (baseStk (true :: act :: rest) D n s b) := by
              unfold totalNonOut; simp [S1, baseStk]; omega
            refine reaches_weaken (reaches_chain (reaches_step1 hst1) hdot) ?_
            have h1 : rest.length + 21 ≤ ((true :: act :: rest).length + 1) * rowB := by
              have hrb : 30 ≤ rowB := by simp [rowB]
              have := Nat.mul_le_mul (show rest.length + 1 ≤ (true :: act :: rest).length + 1 by simp) hrb
              omega
            dsimp only [rowB] at h1 ⊢; omega

/- ## 11. Phase 5: Streaming `check_pref` (`pLoop`) -/

def prefMatches (pref : List (Bool × Bool)) (D : List Bool) : Bool :=
  decide (pref.length = D.length) &&
    (List.range D.length).all fun i =>
      let p := pref[i]?.getD (false, false)
      !p.1 || (D[i]?.getD false == p.2)

lemma prefMatches_nil (D : List Bool) : prefMatches [] D = decide (D = []) := by
  cases D <;> simp [prefMatches]

lemma prefMatches_cons (m val : Bool) (ptl : List (Bool × Bool)) (d : Bool) (dtl : List Bool) :
    prefMatches ((m, val) :: ptl) (d :: dtl) = (!(m && (d != val)) && prefMatches ptl dtl) := by
  apply Bool.eq_iff_iff.mpr
  simp only [prefMatches, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.length_cons, Nat.add_right_cancel_iff]
  have hhead : (!m || (d == val)) = !(m && (d != val)) := by cases m <;> cases d <;> cases val <;> rfl
  constructor
  · rintro ⟨hlen, hall⟩
    have h0 := hall 0 (by omega)
    simp only [List.getElem?_cons_zero, Option.getD_some, hhead] at h0
    refine ⟨h0, hlen, fun i hi => ?_⟩
    have hi' := hall (i + 1) (by omega)
    simpa using hi'
  · rintro ⟨h0, hlen, hall⟩
    refine ⟨hlen, fun i hi => ?_⟩
    cases i with
    | zero => simpa [hhead] using h0
    | succ i => exact hall i (by omega)

lemma run_phase5 (n s b : ℕ) :
    ∀ (m : ℕ) (r5 D : List Bool) (_hlen : r5.length ≤ m) (v : St),
      let ans : Bool := match parsePairs r5 with
        | none => false
        | some pref => prefMatches pref D
      ReachesIn ⟨some .pLoop, v, baseStk r5 D n s b⟩ (some (haltList isoTM [ans]))
        (totalNonOut (baseStk r5 D n s b) + r5.length + 25) := by
  intro m; induction m with
  | zero =>
    intro r5 D hlen v
    have hr5 : r5 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr5
    simp only [parsePairs, prefMatches_nil]
    cases D with
    | nil =>
      simp only [decide_true]
      have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk [] [] n s b⟩ =
          some ⟨some .accept, { v with r5 := false }, baseStk [] [] n s b⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_accept _ _ rfl)) (by omega)
    | cons d dtl =>
      simp only [List.cons_ne_nil, decide_false]
      have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk [] (d :: dtl) n s b⟩ =
          some ⟨some .reject, { v with r5 := true }, baseStk [] (d :: dtl) n s b⟩ := by
        simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
      exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by omega)
  | succ m ih =>
    intro r5 D hlen v
    cases r5 with
    | nil =>
      simp only [parsePairs, prefMatches_nil]
      cases D with
      | nil =>
        simp only [decide_true]
        have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk [] [] n s b⟩ =
            some ⟨some .accept, { v with r5 := false }, baseStk [] [] n s b⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_accept _ _ rfl)) (by omega)
      | cons d dtl =>
        simp only [List.cons_ne_nil, decide_false]
        have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk [] (d :: dtl) n s b⟩ =
            some ⟨some .reject, { v with r5 := true }, baseStk [] (d :: dtl) n s b⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by omega)
    | cons m0 r5' =>
      cases r5' with
      | nil =>
        simp only [parsePairs]
        have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk [m0] D n s b⟩ =
            some ⟨some .reject, { v with r0 := m0, r5 := false }, baseStk [] D n s b⟩ := by
          simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
          funext k; cases k <;> simp [Function.update, baseStk]
        have htot : totalNonOut (baseStk [] D n s b) ≤ totalNonOut (baseStk [m0] D n s b) := by
          unfold totalNonOut; simp [baseStk]
        exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by omega)
      | cons val tail =>
        cases D with
        | nil =>
          have hans : (match parsePairs (m0 :: val :: tail) with | none => false | some pref => prefMatches pref []) = false := by
            cases hp : parsePairs tail with
            | none => simp [parsePairs, hp]
            | some ps => simp [parsePairs, hp, prefMatches]
          dsimp only
          rw [hans]
          have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk (m0 :: val :: tail) [] n s b⟩ =
              some ⟨some .reject, { v with r0 := m0, r1 := val, r5 := false }, baseStk tail [] n s b⟩ := by
            simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk]
            funext k; cases k <;> simp [Function.update, baseStk]
          have htot : totalNonOut (baseStk tail [] n s b) ≤ totalNonOut (baseStk (m0 :: val :: tail) [] n s b) := by
            unfold totalNonOut; simp [baseStk]; omega
          exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by omega)
        | cons d dtl =>
          let okBit : Bool := !(m0 && (d != val))
          by_cases hok : okBit = true
          · have hcond : (!m0 || !(d != val)) = true := by dsimp only [okBit] at hok; rw [← Bool.not_and]; exact hok
            have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk (m0 :: val :: tail) (d :: dtl) n s b⟩ =
                some ⟨some .pLoop, { v with r0 := m0, r1 := val, r4 := true, r5 := true }, baseStk tail dtl n s b⟩ := by
              simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, hcond]
              funext k; cases k <;> simp [Function.update, baseStk]
            have hih := ih tail dtl (by simp at hlen; omega) { v with r0 := m0, r1 := val, r4 := true, r5 := true }
            dsimp only at hih ⊢
            have hans : (match parsePairs (m0 :: val :: tail) with | none => false | some pref => prefMatches pref (d :: dtl)) =
                (match parsePairs tail with | none => false | some pref => prefMatches pref dtl) := by
              cases hp : parsePairs tail with
              | none => simp [parsePairs, hp]
              | some ps => simp [parsePairs, hp, prefMatches_cons, hcond]
            rw [hans]
            have htot : totalNonOut (baseStk tail dtl n s b) ≤ totalNonOut (baseStk (m0 :: val :: tail) (d :: dtl) n s b) := by
              unfold totalNonOut; simp [baseStk]; omega
            exact reaches_weaken (reaches_chain (reaches_step1 hst) hih) (by simp; omega)
          · have hok_f : okBit = false := Bool.eq_false_iff.mpr hok
            have hcond : (!m0 || !(d != val)) = false := by dsimp only [okBit] at hok_f; rw [← Bool.not_and]; exact hok_f
            have hans : (match parsePairs (m0 :: val :: tail) with | none => false | some pref => prefMatches pref (d :: dtl)) = false := by
              cases hp : parsePairs tail with
              | none => simp [parsePairs, hp]
              | some ps => simp [parsePairs, hp, prefMatches_cons, hcond]
            dsimp only
            rw [hans]
            have hst : TM2.step isoProg ⟨some .pLoop, v, baseStk (m0 :: val :: tail) (d :: dtl) n s b⟩ =
                some ⟨some .reject, { v with r0 := m0, r1 := val, r4 := false, r5 := true }, baseStk tail dtl n s b⟩ := by
              simp [TM2.step, TM2.stepAux, isoProg, popInto, baseStk, hcond]
              funext k; cases k <;> simp [Function.update, baseStk]
            have htot : totalNonOut (baseStk tail dtl n s b) ≤ totalNonOut (baseStk (m0 :: val :: tail) (d :: dtl) n s b) := by
              unfold totalNonOut; simp [baseStk]; omega
            exact reaches_weaken (reaches_chain (reaches_step1 hst) (run_reject _ _ rfl)) (by omega)

/- ## 12. Full Assembly: `isoRel` is Poly-Time & `L_iso ∈ ComplexityTheory.NP` -/

noncomputable def isoTimePoly : Polynomial ℕ :=
  Polynomial.C 500 * Polynomial.X ^ 4 + Polynomial.C 5000

lemma isoTimePoly_eval (N : ℕ) : isoTimePoly.eval N = 500 * N ^ 4 + 5000 := by
  simp [isoTimePoly]

lemma isoTM_outputs_in_poly_time (p : List Bool × List Bool) :
    ReachesIn (initList isoTM (BitstringEncoding.bitEncode p))
      (some (haltList isoTM [isoRel p]))
      (isoTimePoly.eval (BitstringEncoding.bitEncode p).length) := by
  rcases p with ⟨x, D⟩
  let N := (BitstringEncoding.bitEncode (x, D)).length
  change ReachesIn (initList isoTM (BitstringEncoding.bitEncode (x, D)))
    (some (haltList isoTM [isoRel (x, D)])) (isoTimePoly.eval N)
  have hN_eq : N = 6 * x.length + 1 + 3 * D.length := bitEncode_prod_length x D
  have hxN : x.length ≤ N := by omega
  have hDN : D.length ≤ N := by omega
  have hNpos : 1 ≤ N := by omega
  have hN_pow : ∀ k : ℕ, k ≤ 4 → N ^ k ≤ N ^ 4 := fun k hk => Nat.pow_le_pow_right hNpos hk
  obtain ⟨v0, hp0⟩ := run_phase0 x D
  have hp1 := run_phase1 x D v0
  have hpu_len : ∀ l k r, parseUnary l = some (k, r) → k + r.length + 1 = l.length := by
    intro l; induction l with
    | nil => intro _ _ h; simp [parseUnary] at h
    | cons c tl ih =>
      cases c
      · intro k r h; simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; simp
      · intro k r h
        simp only [parseUnary, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨k', r'⟩, hp, hEq⟩
        cases hEq; have := ih k' r' hp; simp; omega
  have hps_len : ∀ w l sl r, parseSlots w l = some (sl, r) → r.length ≤ l.length := by
    intro w l
    have hgen : ∀ m l, l.length ≤ m → ∀ sl r, parseSlots w l = some (sl, r) → r.length ≤ l.length := by
      intro m; induction m with
      | zero =>
        intro l hl sl r h
        have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this; simp [parseSlots] at h
      | succ m ih =>
        intro l hl sl r h
        cases l with
        | nil => simp [parseSlots] at h
        | cons c tl =>
          cases c with
          | false => simp [parseSlots] at h; rcases h with ⟨_, rfl⟩; simp
          | true =>
            cases tl with
            | nil => simp [parseSlots] at h
            | cons act rest =>
              simp only [parseSlots] at h
              by_cases hlt : rest.length < w + 1
              · rw [if_pos hlt] at h; cases h
              · rw [if_neg hlt] at h
                simp only [Option.map_eq_some_iff] at h
                rcases h with ⟨⟨sl', r'⟩, hp, hEq⟩
                cases hEq
                have := ih (rest.drop (w + 1)) (by simp at hl ⊢; omega) sl' r' hp
                simp at this ⊢; omega
    exact hgen l.length l le_rfl
  cases hu1 : parseUnary x with
  | none =>
    simp only [hu1] at hp1
    have hiso : isoRel (x, D) = false := by simp [isoRel, parseIsoInput, hu1]
    rw [hiso, isoTimePoly_eval]
    have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
    exact reaches_weaken (reaches_chain hp0 hp1) (by omega)
  | some p1 =>
    rcases p1 with ⟨n, r1⟩
    simp only [hu1] at hp1
    have hn_len := hpu_len x n r1 hu1
    cases hu2 : parseUnary r1 with
    | none =>
      simp only [hu2] at hp1
      have hiso : isoRel (x, D) = false := by simp [isoRel, parseIsoInput, hu1, hu2]
      rw [hiso, isoTimePoly_eval]
      have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
      exact reaches_weaken (reaches_chain hp0 hp1) (by omega)
    | some p2 =>
      rcases p2 with ⟨s, r2⟩
      simp only [hu2] at hp1
      have hs_len := hpu_len r1 s r2 hu2
      cases hu3 : parseUnary r2 with
      | none =>
        simp only [hu3] at hp1
        have hiso : isoRel (x, D) = false := by simp [isoRel, parseIsoInput, hu1, hu2, hu3]
        rw [hiso, isoTimePoly_eval]
        have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
        exact reaches_weaken (reaches_chain hp0 hp1) (by omega)
      | some p3 =>
        rcases p3 with ⟨b, r3⟩
        simp only [hu3] at hp1
        have hb_len := hpu_len r2 b r3 hu3
        obtain ⟨v1, hp1_r⟩ := hp1
        have hnsb : n + s + b + r3.length ≤ N := by omega
        have hp2 := run_phase2 r3 D n s b v1
        dsimp only at hp2
        have htot_r3 : totalNonOut (baseStk r3 D n s b) ≤ 2 * N := by
          unfold totalNonOut; simp [baseStk]; omega
        have hB2_le : (s + 1) * (2 * (b + 1) * (7 * (n + s) + 15) + 4 * (n + s) + 40) + D.length + 3 * n + 60 ≤
            100 * N ^ 4 + 1000 := by
          have hs1 : s + 1 ≤ 2 * N := by omega
          have hb1 : b + 1 ≤ 2 * N := by omega
          have hns : 7 * (n + s) + 15 ≤ 22 * N := by omega
          have h1 : 2 * (b + 1) * (7 * (n + s) + 15) ≤ 2 * (2 * N) * (22 * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb1) hns
          have h2 : 2 * (b + 1) * (7 * (n + s) + 15) + 4 * (n + s) + 40 ≤ 132 * N ^ 2 := by
            have : N ≤ N ^ 2 := by simpa using Nat.pow_le_pow_right hNpos (show 1 ≤ 2 by omega)
            have : 2 * (2 * N) * (22 * N) = 88 * N ^ 2 := by ring
            omega
          have h3 : (s + 1) * (2 * (b + 1) * (7 * (n + s) + 15) + 4 * (n + s) + 40) ≤ (2 * N) * (132 * N ^ 2) :=
            Nat.mul_le_mul hs1 h2
          have hs1' : s + 1 ≤ N := by omega
          have hb1' : b + 1 ≤ N := by omega
          have hns' : 7 * (n + s) + 15 ≤ 22 * N := by omega
          have ha1 : 2 * (b + 1) * (7 * (n + s) + 15) ≤ 2 * N * (22 * N) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb1') hns'
          have ha2 : 2 * (b + 1) * (7 * (n + s) + 15) + 4 * (n + s) + 40 ≤ 88 * N ^ 2 := by
            have : N ≤ N ^ 2 := by simpa using Nat.pow_le_pow_right hNpos (show 1 ≤ 2 by omega)
            have : 2 * N * (22 * N) = 44 * N ^ 2 := by ring
            omega
          have ha3 : (s + 1) * (2 * (b + 1) * (7 * (n + s) + 15) + 4 * (n + s) + 40) ≤ N * (88 * N ^ 2) :=
            Nat.mul_le_mul hs1' ha2
          have : N * (88 * N ^ 2) = 88 * N ^ 3 := by ring
          have : N ^ 3 ≤ N ^ 4 := hN_pow 3 (by omega)
          have : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
          omega
        by_cases hval : validEnc n s b D = true
        · rw [if_pos hval] at hp2
          obtain ⟨v2, hp2_r⟩ := hp2
          have hDlen_eq : D.length = encLen s b := (validEnc_implies_valid hval).2.2
          have hp3 := run_phase3 D n s b hval r3.length r3 le_rfl v2
          dsimp only at hp3
          have hB3_le : (r3.length + 1) * ((s + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) + s + D.length + 5 * n + 80) ≤
              300 * N ^ 4 + 1000 := by
            have hr3N : r3.length + 1 ≤ N := by omega
            have hs1' : s + 1 ≤ N := by omega
            have h1 : 2 * b * (5 * (n + s) + 10) ≤ 2 * N * (15 * N) :=
              Nat.mul_le_mul (by omega) (by omega)
            have h2 : 2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40 ≤ 80 * N ^ 2 := by
              have : N ≤ N ^ 2 := by simpa using Nat.pow_le_pow_right hNpos (show 1 ≤ 2 by omega)
              have : 2 * N * (15 * N) = 30 * N ^ 2 := by ring
              omega
            have h3 : (s + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) ≤ N * (80 * N ^ 2) :=
              Nat.mul_le_mul hs1' h2
            have h4 : (s + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) + s + D.length + 5 * n + 80 ≤ 167 * N ^ 3 := by
              have : N * (80 * N ^ 2) = 80 * N ^ 3 := by ring
              have : N ≤ N ^ 3 := by simpa using Nat.pow_le_pow_right hNpos (show 1 ≤ 3 by omega)
              omega
            have h5 : (r3.length + 1) * ((s + 1) * (2 * b * (5 * (n + s) + 10) + 10 * (n + s) + 40) + s + D.length + 5 * n + 80) ≤
                N * (167 * N ^ 3) := Nat.mul_le_mul hr3N h4
            have : N * (167 * N ^ 3) = 167 * N ^ 4 := by ring
            omega
          cases hpsY : parseSlots n r3 with
          | none =>
            simp only [hpsY] at hp3
            have hiso : isoRel (x, D) = false := by simp [isoRel, parseIsoInput, hu1, hu2, hu3, hpsY]
            rw [hiso, isoTimePoly_eval]
            have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
            exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r (reaches_chain hp2_r hp3))) (by omega)
          | some pY =>
            rcases pY with ⟨Y, r4⟩
            simp only [hpsY] at hp3
            have hr4_le : r4.length ≤ r3.length := hps_len n r3 Y r4 hpsY
            by_cases hYok : (Y.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) = true
            · rw [if_pos hYok] at hp3
              obtain ⟨v3, hp3_r⟩ := hp3
              have hp4 := run_phase4 D n s b r4.length r4 le_rfl v3
              dsimp only at hp4
              have htot_r4 : totalNonOut (baseStk r4 D n s b) ≤ 2 * N := by
                unfold totalNonOut; simp [baseStk]; omega
              have hB4_le : (r4.length + 1) * (2 * D.length + 30) ≤ 40 * N ^ 4 + 500 := by
                have h1 : (r4.length + 1) * (2 * D.length + 30) ≤ N * (32 * N) :=
                  Nat.mul_le_mul (by omega) (by omega)
                have : N * (32 * N) = 32 * N ^ 2 := by ring
                have : N ^ 2 ≤ N ^ 4 := hN_pow 2 (by omega)
                omega
              cases hpsR : parseSlots D.length r4 with
              | none =>
                simp only [hpsR] at hp4
                have hiso : isoRel (x, D) = false := by
                  simp [isoRel, parseIsoInput, hu1, hu2, hu3, hpsY, ← hDlen_eq, hpsR]
                rw [hiso, isoTimePoly_eval]
                have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
                exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r (reaches_chain hp2_r (reaches_chain hp3_r hp4)))) (by omega)
              | some pR =>
                rcases pR with ⟨rows, r5⟩
                simp only [hpsR] at hp4
                have hr5_le : r5.length ≤ r4.length := hps_len D.length r4 rows r5 hpsR
                by_cases hRok : (rows.all fun row => !row.1 || (decide (row.2.1.length = D.length) && (listDotXor row.2.1 D == row.2.2))) = true
                · rw [if_pos hRok] at hp4
                  obtain ⟨v4, hp4_r⟩ := hp4
                  have hp5 := run_phase5 n s b r5.length r5 D le_rfl v4
                  dsimp only at hp5
                  have htot_r5 : totalNonOut (baseStk r5 D n s b) ≤ 2 * N := by
                    unfold totalNonOut; simp [baseStk]; omega
                  have hiso : isoRel (x, D) = (match parsePairs r5 with | none => false | some pref => prefMatches pref D) := by
                    simp only [isoRel, parseIsoInput, hu1, hu2, hu3, hpsY, ← hDlen_eq, hpsR]
                    cases hpp : parsePairs r5 with
                    | none => rfl
                    | some pref =>
                      simp only [isoCheck, hval, hYok, hRok, Bool.true_and, prefMatches]
                  rw [hiso, isoTimePoly_eval]
                  have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
                  exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r (reaches_chain hp2_r
                    (reaches_chain hp3_r (reaches_chain hp4_r hp5))))) (by omega)
                · rw [if_neg hRok] at hp4
                  have hRf : (rows.all fun row => !row.1 || (decide (row.2.1.length = D.length) && (listDotXor row.2.1 D == row.2.2))) = false :=
                    Bool.eq_false_iff.mpr hRok
                  have hiso : isoRel (x, D) = false := by
                    simp only [isoRel, parseIsoInput, hu1, hu2, hu3, hpsY, ← hDlen_eq, hpsR]
                    cases parsePairs r5 with
                    | none => rfl
                    | some pref => simp [isoCheck, hRf]
                  rw [hiso, isoTimePoly_eval]
                  have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
                  exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r (reaches_chain hp2_r (reaches_chain hp3_r hp4)))) (by omega)
            · rw [if_neg hYok] at hp3
              have hYf : (Y.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) = false :=
                Bool.eq_false_iff.mpr hYok
              have hiso : isoRel (x, D) = false := by
                simp only [isoRel, parseIsoInput, hu1, hu2, hu3, hpsY]
                cases hpsR : parseSlots (encLen s b) r4 with
                | none => simp [hpsR]
                | some pR =>
                  rcases pR with ⟨rows, r5⟩
                  simp only [hpsR]
                  cases hpp : parsePairs r5 with
                  | none => simp [hpp]
                  | some pref => simp [hpp, isoCheck, hYf]
              rw [hiso, isoTimePoly_eval]
              have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
              exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r (reaches_chain hp2_r hp3))) (by omega)
        · rw [if_neg hval] at hp2
          have hvf : validEnc n s b D = false := Bool.eq_false_iff.mpr hval
          have hiso : isoRel (x, D) = false := by
            simp only [isoRel, parseIsoInput, hu1, hu2, hu3]
            cases hpsY : parseSlots n r3 with
            | none => simp [hpsY]
            | some pY =>
              rcases pY with ⟨Y, r4⟩
              simp only [hpsY]
              cases hpsR : parseSlots (encLen s b) r4 with
              | none => simp [hpsR]
              | some pR =>
                rcases pR with ⟨rows, r5⟩
                simp only [hpsR]
                cases hpp : parsePairs r5 with
                | none => simp [hpp]
                | some pref => simp [hpp, isoCheck, hvf]
          rw [hiso, isoTimePoly_eval]
          have hN1 : N ≤ N ^ 4 := by simpa using hN_pow 1 (by omega)
          exact reaches_weaken (reaches_chain hp0 (reaches_chain hp1_r hp2)) (by omega)

lemma isoRel_isPolyTime : ComplexityTheory.IsPolyTime isoRel := by
  refine ⟨{
    tm := isoTM
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := isoTimePoly
    outputsFun := fun p => by
      dsimp only [TM2OutputsInTime, isoTM, Equiv.refl]
      have hmap1 : List.map id (BitstringEncoding.toEncoding.encode p) = BitstringEncoding.bitEncode p :=
        List.map_id _
      have hmap2 : List.map id (BitstringEncoding.toEncoding.encode (isoRel p)) = [isoRel p] := rfl
      rw [hmap1, hmap2]
      exact Classical.choice (isoTM_outputs_in_poly_time p)
  }⟩

theorem L_iso_in_NP : L_iso ∈ ComplexityTheory.NP := by
  refine ⟨Polynomial.X, isoRel, isoRel_isPolyTime, fun x => ?_⟩
  simpa using L_iso_iff x

end OPSPart3A


/-!
# Part 3B: Explicit Circuit Construction & OPS Magnification Theorem

Every circuit builder is stated as an existential `lemma` (`∃ E' ..., ...`) so proof terms
stay completely opaque and compile in seconds with minimal memory.
-/

namespace OPSPart3B

open OPSPart1 OPSPart2

/- ## Tiny gate-wrapper lemmas for `addNot`/`addAnd`/`addOr`/`addXor`/`addXnor` -/
lemma addNot_ext {N : ℕ} (E : CEnv N) (a ha) : E.Extends (E.addNot a ha).1 := E.addGate_extends _ _ _ _ _
lemma addNot_sz {N : ℕ} (E : CEnv N) (a ha) : (E.addNot a ha).1.size = E.size + 1 := E.addGate_size _ _ _ _ _
lemma addNot_lt {N : ℕ} (E : CEnv N) (a ha) : (E.addNot a ha).2 < N + (E.addNot a ha).1.size := E.addGate_wire_lt _ _ _ _ _
lemma addNot_val {N : ℕ} (E : CEnv N) (a ha) (x : List Bool) (hx : x.length = N) :
    (E.addNot a ha).1.wireVal x (E.addNot a ha).2 = !E.wireVal x a := E.addGate_wireVal _ _ _ _ _ x hx

lemma addAnd_ext {N : ℕ} (E : CEnv N) (a b ha hb) : E.Extends (E.addAnd a b ha hb).1 := E.addGate_extends _ _ _ _ _
lemma addAnd_sz {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addAnd a b ha hb).1.size = E.size + 1 := E.addGate_size _ _ _ _ _
lemma addAnd_lt {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addAnd a b ha hb).2 < N + (E.addAnd a b ha hb).1.size := E.addGate_wire_lt _ _ _ _ _
lemma addAnd_val {N : ℕ} (E : CEnv N) (a b ha hb) (x : List Bool) (hx : x.length = N) :
    (E.addAnd a b ha hb).1.wireVal x (E.addAnd a b ha hb).2 = (E.wireVal x a && E.wireVal x b) := E.addGate_wireVal _ _ _ _ _ x hx

lemma addOr_ext {N : ℕ} (E : CEnv N) (a b ha hb) : E.Extends (E.addOr a b ha hb).1 := E.addGate_extends _ _ _ _ _
lemma addOr_sz {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addOr a b ha hb).1.size = E.size + 1 := E.addGate_size _ _ _ _ _
lemma addOr_lt {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addOr a b ha hb).2 < N + (E.addOr a b ha hb).1.size := E.addGate_wire_lt _ _ _ _ _
lemma addOr_val {N : ℕ} (E : CEnv N) (a b ha hb) (x : List Bool) (hx : x.length = N) :
    (E.addOr a b ha hb).1.wireVal x (E.addOr a b ha hb).2 = (E.wireVal x a || E.wireVal x b) := E.addGate_wireVal _ _ _ _ _ x hx

lemma addXor_ext {N : ℕ} (E : CEnv N) (a b ha hb) : E.Extends (E.addXor a b ha hb).1 := E.addGate_extends _ _ _ _ _
lemma addXor_sz {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addXor a b ha hb).1.size = E.size + 1 := E.addGate_size _ _ _ _ _
lemma addXor_lt {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addXor a b ha hb).2 < N + (E.addXor a b ha hb).1.size := E.addGate_wire_lt _ _ _ _ _
lemma addXor_val {N : ℕ} (E : CEnv N) (a b ha hb) (x : List Bool) (hx : x.length = N) :
    (E.addXor a b ha hb).1.wireVal x (E.addXor a b ha hb).2 = xor (E.wireVal x a) (E.wireVal x b) := E.addGate_wireVal _ _ _ _ _ x hx

lemma addXnor_ext {N : ℕ} (E : CEnv N) (a b ha hb) : E.Extends (E.addXnor a b ha hb).1 := E.addGate_extends _ _ _ _ _
lemma addXnor_sz {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addXnor a b ha hb).1.size = E.size + 1 := E.addGate_size _ _ _ _ _
lemma addXnor_lt {N : ℕ} (E : CEnv N) (a b ha hb) : (E.addXnor a b ha hb).2 < N + (E.addXnor a b ha hb).1.size := E.addGate_wire_lt _ _ _ _ _
lemma addXnor_val {N : ℕ} (E : CEnv N) (a b ha hb) (x : List Bool) (hx : x.length = N) :
    (E.addXnor a b ha hb).1.wireVal x (E.addXnor a b ha hb).2 = (E.wireVal x a == E.wireVal x b) := E.addGate_wireVal _ _ _ _ _ x hx

lemma lt_of_lt_ext {N : ℕ} {E1 E2 : CEnv N} (h : E1.Extends E2) {w : ℕ} (hw : w < N + E1.size) :
    w < N + E2.size :=
  lt_of_lt_of_le hw (Nat.add_le_add_left h.size_le N)

/-- A wire-bundle representation of one slot `(active, x_bits, y_bit)` of `Y` in `CEnv N`. -/
structure SlotWires (n : ℕ) where
  act : ℕ
  x : Fin n → ℕ
  y : ℕ

def SlotWires.lt {n N : ℕ} (E : CEnv N) (sw : SlotWires n) : Prop :=
  sw.act < N + E.size ∧ (∀ i : Fin n, sw.x i < N + E.size) ∧ sw.y < N + E.size

def SlotWires.eval {n N : ℕ} (E : CEnv N) (tab : List Bool) (sw : SlotWires n) :
    Bool × List Bool × Bool :=
  (E.wireVal tab sw.act, List.ofFn (fun i : Fin n => E.wireVal tab (sw.x i)), E.wireVal tab sw.y)

lemma SlotWires.lt_extends {n N : ℕ} {E1 E2 : CEnv N} (hext : E1.Extends E2) {sw : SlotWires n}
    (hlt : sw.lt E1) : sw.lt E2 := by
  have hle := hext.size_le
  have h1 := hlt.1; have h3 := hlt.2.2
  exact ⟨by omega, fun i => by have := hlt.2.1 i; omega, by omega⟩

lemma SlotWires.eval_extends {n N : ℕ} {E1 E2 : CEnv N} (hext : E1.Extends E2) {sw : SlotWires n}
    (hlt : sw.lt E1) (tab : List Bool) (htab : tab.length = N) :
    sw.eval E2 tab = sw.eval E1 tab := by
  simp only [SlotWires.eval]
  rw [hext.wireVal_eq tab htab sw.act hlt.1, hext.wireVal_eq tab htab sw.y hlt.2.2]
  congr 1; congr 1
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  simp only [List.getElem_ofFn]
  exact hext.wireVal_eq tab htab (sw.x ⟨i, hi'⟩) (hlt.2.1 ⟨i, hi'⟩)

/-- Convert a constant `Bool` to wire `wTrue` or `wFalse`. -/
def constWire (wFalse wTrue : ℕ) (b : Bool) : ℕ := if b then wTrue else wFalse

lemma constWire_lt {N : ℕ} {E : CEnv N} {wFalse wTrue : ℕ}
    (hF : wFalse < N + E.size) (hT : wTrue < N + E.size) (b : Bool) :
    constWire wFalse wTrue b < N + E.size := by
  cases b <;> simp [constWire, hF, hT]

lemma constWire_val {N : ℕ} {E : CEnv N} {wFalse wTrue : ℕ} {tab : List Bool}
    (hF : E.wireVal tab wFalse = false) (hT : E.wireVal tab wTrue = true) (b : Bool) :
    E.wireVal tab (constWire wFalse wTrue b) = b := by
  cases b <;> simp [constWire, hF, hT]

/-- Flatten the wire indices of `encIsoInput n s b Y rows (mkPref L p)` into a `List ℕ` of length `isoInputLen n s b T`. -/
def isoInputWires (n s b T : ℕ) (wFalse wTrue : ℕ)
    (Yw : Fin T → SlotWires n)
    (rows : List (Bool × List Bool × Bool))
    (pw : List ℕ) : List ℕ :=
  let L := encLen s b
  let cW := constWire wFalse wTrue
  List.replicate n wTrue ++ [wFalse] ++
  List.replicate s wTrue ++ [wFalse] ++
  List.replicate b wTrue ++ [wFalse] ++
  ((List.finRange T).map fun t => [wTrue, (Yw t).act] ++ List.ofFn (Yw t).x ++ [(Yw t).y]).flatten ++ [wFalse] ++
  (rows.map fun row => [wTrue, cW row.1] ++ row.2.1.map cW ++ [cW row.2.2]).flatten ++ [wFalse] ++
  ((List.range L).map fun i => [cW (decide (i < pw.length)), pw[i]?.getD wFalse]).flatten

lemma isoInputWires_length (n s b T : ℕ) (wFalse wTrue : ℕ)
    (Yw : Fin T → SlotWires n)
    (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = encLen s b + 2)
    (hRx : ∀ r ∈ rows, r.2.1.length = encLen s b)
    (pw : List ℕ) :
    (isoInputWires n s b T wFalse wTrue Yw rows pw).length = isoInputLen n s b T := by
  unfold isoInputWires isoInputLen
  have hYflat : (((List.finRange T).map fun t => [wTrue, (Yw t).act] ++ List.ofFn (Yw t).x ++ [(Yw t).y]).flatten).length =
      T * (n + 3) := by
    have hgen : ∀ l : List (Fin T),
        ((l.map fun t => [wTrue, (Yw t).act] ++ List.ofFn (Yw t).x ++ [(Yw t).y]).flatten).length =
          l.length * (n + 3) := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          List.length_nil, List.length_ofFn, ih]
        ring
    rw [hgen, List.length_finRange]
  have hRflat : ((rows.map fun row => [wTrue, constWire wFalse wTrue row.1] ++
      row.2.1.map (constWire wFalse wTrue) ++ [constWire wFalse wTrue row.2.2]).flatten).length =
      rows.length * (encLen s b + 3) := by
    clear hRlen
    induction rows with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        List.length_nil, List.length_map]
      rw [hRx a (by simp), ih (fun r hr => hRx r (by simp [hr]))]; ring
  have hPflat : (((List.range (encLen s b)).map fun i =>
      [constWire wFalse wTrue (decide (i < pw.length)), pw[i]?.getD wFalse]).flatten).length =
      2 * encLen s b := by
    have hgen : ∀ l : List ℕ,
        ((l.map fun i => [constWire wFalse wTrue (decide (i < pw.length)), pw[i]?.getD wFalse]).flatten).length =
          2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
          List.length_nil, ih]
        omega
    rw [hgen, List.length_range]
  simp only [List.length_append, List.length_replicate, List.length_singleton,
    hYflat, hRflat, hPflat, hRlen]
  omega

lemma isoInputWires_lt {N : ℕ} (E : CEnv N) (n s b T : ℕ) (wFalse wTrue : ℕ)
    (hF : wFalse < N + E.size) (hT : wTrue < N + E.size)
    (Yw : Fin T → SlotWires n) (hYw : ∀ t, (Yw t).lt E)
    (rows : List (Bool × List Bool × Bool))
    (pw : List ℕ) (hpw : ∀ w ∈ pw, w < N + E.size) :
    ∀ w ∈ isoInputWires n s b T wFalse wTrue Yw rows pw, w < N + E.size := by
  intro w hw
  unfold isoInputWires at hw
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton, List.mem_flatten,
    List.mem_map, List.mem_finRange, List.mem_range, true_and] at hw
  rcases hw with ((((((((((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨_, rfl⟩) | rfl) |
    ⟨_, ⟨t, rfl⟩, hwt⟩) | rfl) | ⟨_, ⟨row, _, rfl⟩, hwr⟩) | rfl) | ⟨_, ⟨i, _, rfl⟩, hwp⟩)
  · exact hT
  · exact hF
  · exact hT
  · exact hF
  · exact hT
  · exact hF
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ofFn] at hwt
    rcases hwt with ((rfl | rfl) | ⟨i, rfl⟩) | rfl
    · exact hT
    · exact (hYw t).1
    · exact (hYw t).2.1 i
    · exact (hYw t).2.2
  · exact hF
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hwr
    rcases hwr with ((rfl | rfl) | ⟨bit, _, rfl⟩) | rfl
    · exact hT
    · exact constWire_lt hF hT _
    · exact constWire_lt hF hT _
    · exact constWire_lt hF hT _
  · exact hF
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hwp
    rcases hwp with rfl | rfl
    · exact constWire_lt hF hT _
    · cases hget : pw[i]? with
      | none => exact hF
      | some u => exact hpw u (List.mem_of_getElem? hget)

lemma isoInputWires_map_wireVal {N : ℕ} (E : CEnv N) (tab : List Bool)
    (n s b T : ℕ) (wFalse wTrue : ℕ)
    (hF : E.wireVal tab wFalse = false) (hT : E.wireVal tab wTrue = true)
    (Yw : Fin T → SlotWires n)
    (rows : List (Bool × List Bool × Bool))
    (pw : List ℕ) :
    (isoInputWires n s b T wFalse wTrue Yw rows pw).map (E.wireVal tab) =
      encIsoInput n s b
        (List.ofFn fun t => (Yw t).eval E tab)
        rows
        (mkPref (encLen s b) (pw.map (E.wireVal tab))) := by
  unfold isoInputWires encIsoInput mkPref
  simp only [List.map_append, List.map_replicate, List.map_cons, List.map_nil, hT, hF,
    List.map_flatten]
  have hYeq :
      ((List.map (fun t : Fin T => [wTrue, (Yw t).act] ++ List.ofFn (Yw t).x ++ [(Yw t).y])
        (List.finRange T)).map (List.map (E.wireVal tab))).flatten =
      (List.map (fun slot => [true, slot.1] ++ slot.2.1 ++ [slot.2.2])
        (List.ofFn fun t => (Yw t).eval E tab)).flatten := by
    rw [List.ofFn_eq_map, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, SlotWires.eval, List.map_append, List.map_cons, List.map_nil, hT, List.map_ofFn]
    rfl
  have hReq :
      ((rows.map fun row =>
        [wTrue, constWire wFalse wTrue row.1] ++ row.2.1.map (constWire wFalse wTrue) ++ [constWire wFalse wTrue row.2.2]).map
        (List.map (E.wireVal tab))).flatten =
      (rows.map fun row => [true, row.1] ++ row.2.1 ++ [row.2.2]).flatten := by
    rw [List.map_map]
    congr 1; apply List.map_congr_left
    intro row _
    simp only [Function.comp_apply, List.map_append, List.map_cons, List.map_nil, hT,
      constWire_val hF hT, List.map_map]
    congr 2; exact List.map_id'' (fun bit => constWire_val hF hT bit) row.2.1
  have hPeq :
      (((List.range (encLen s b)).map fun i =>
        [constWire wFalse wTrue (decide (i < pw.length)), pw[i]?.getD wFalse]).map (List.map (E.wireVal tab))).flatten =
      (((List.range (encLen s b)).map fun i => (decide (i < (pw.map (E.wireVal tab)).length),
        (pw.map (E.wireVal tab))[i]?.getD false)).map fun p => [p.1, p.2]).flatten := by
    rw [List.map_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, List.map_cons, List.map_nil, constWire_val hF hT, List.length_map,
      List.getElem?_map]
    cases pw[i]? with
    | none => simp [hF]
    | some u => simp
  rw [hYeq, hReq, hPeq]

/-- Build a single oracle call `run C_NP (encIsoInput n s b Y rows (mkPref L p))` in `CEnv N`. -/
lemma exists_isoQuery {N : ℕ} (E : CEnv N) (n s b T : ℕ) (wFalse wTrue : ℕ)
    (hF : wFalse < N + E.size) (hT : wTrue < N + E.size)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b T) C_NP)
    (Yw : Fin T → SlotWires n) (hYw : ∀ t, (Yw t).lt E)
    (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = encLen s b + 2)
    (hRx : ∀ r ∈ rows, r.2.1.length = encLen s b)
    (pw : List ℕ) (hpw : ∀ w ∈ pw, w < N + E.size) :
    ∃ (E' : CEnv N) (w : ℕ),
      E.Extends E' ∧
      E'.size = E.size + C_NP.1.length ∧
      w < N + E'.size ∧
      ∀ tab : List Bool, tab.length = N →
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        E'.wireVal tab w =
          run C_NP (encIsoInput n s b (List.ofFn fun t => (Yw t).eval E tab) rows
            (mkPref (encLen s b) (pw.map (E.wireVal tab)))) := by
  let ws := isoInputWires n s b T wFalse wTrue Yw rows pw
  have hlen : ws.length = isoInputLen n s b T :=
    isoInputWires_length n s b T wFalse wTrue Yw rows hRlen hRx pw
  let inW : Fin (isoInputLen n s b T) → ℕ := fun i => ws[i.val]'(by omega)
  have hinLt : ∀ i : Fin (isoInputLen n s b T), inW i < N + E.size := fun i =>
    isoInputWires_lt E n s b T wFalse wTrue hF hT Yw hYw rows pw hpw _ (List.getElem_mem _)
  let res := E.addSubCircuit C_NP hC inW hinLt
  refine ⟨res.1, res.2, E.addSubCircuit_extends _ _ _ _, E.addSubCircuit_size _ _ _ _,
    E.addSubCircuit_wire_lt _ _ _ _, fun tab htab hFv hTv => ?_⟩
  rw [E.addSubCircuit_wireVal _ _ _ _ tab htab]
  have hof : List.ofFn (fun i : Fin (isoInputLen n s b T) => E.wireVal tab (inW i)) =
      ws.map (E.wireVal tab) := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi _; simp [inW]
  rw [hof, isoInputWires_map_wireVal E tab n s b T wFalse wTrue hFv hTv Yw rows pw]

/-- Build `isoSearchAux (run C_NP) n s b Y rows preferTrue m p` in `CEnv N`. -/
lemma exists_isoSearchAux {N : ℕ} (n s b T : ℕ) (wFalse wTrue : ℕ)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b T) C_NP)
    (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = encLen s b + 2)
    (hRx : ∀ r ∈ rows, r.2.1.length = encLen s b) (preferTrue : Bool) :
    ∀ (m : ℕ) (E : CEnv N),
      wFalse < N + E.size → wTrue < N + E.size →
      (Yw : Fin T → SlotWires n) → (∀ t, (Yw t).lt E) →
      (pw : List ℕ) → (∀ w ∈ pw, w < N + E.size) →
      ∃ (E' : CEnv N) (ws : List ℕ),
        E.Extends E' ∧
        E'.size ≤ E.size + m * (C_NP.1.length + 1) ∧
        ws.length = pw.length + m ∧
        (∀ w ∈ ws, w < N + E'.size) ∧
        ∀ tab : List Bool, tab.length = N →
          E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
          ws.map (E'.wireVal tab) =
            isoSearchAux (run C_NP) n s b (List.ofFn fun t => (Yw t).eval E tab) rows preferTrue m
              (pw.map (E.wireVal tab)) := by
  intro m; induction m with
  | zero =>
    intro E _ _ _ _ pw hpw
    exact ⟨E, pw, CEnv.Extends.refl E, by simp, by simp, hpw, fun _ _ _ _ => rfl⟩
  | succ m ih =>
    intro E hF hT Yw hYw pw hpw
    let pw1 := pw ++ [constWire wFalse wTrue preferTrue]
    have hpw1 : ∀ w ∈ pw1, w < N + E.size := by
      intro w hw; simp only [pw1, List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact hpw w h
      · exact constWire_lt hF hT preferTrue
    obtain ⟨E1, qw, hE01, hE1_sz, hqw_lt, hq_val⟩ :=
      exists_isoQuery E n s b T wFalse wTrue hF hT C_NP hC Yw hYw rows hRlen hRx pw1 hpw1
    have hbit : ∃ (E2 : CEnv N) (bw : ℕ),
        E1.Extends E2 ∧ E2.size ≤ E1.size + 1 ∧ bw < N + E2.size ∧
        ∀ tab : List Bool, tab.length = N →
          E2.wireVal tab bw = if E1.wireVal tab qw then preferTrue else !preferTrue := by
      cases preferTrue with
      | true =>
        refine ⟨E1, qw, CEnv.Extends.refl E1, by omega, hqw_lt, fun tab _ => ?_⟩
        cases E1.wireVal tab qw <;> rfl
      | false =>
        let rN := E1.addNot qw hqw_lt
        refine ⟨rN.1, rN.2, addNot_ext E1 qw hqw_lt, by dsimp only [rN]; rw [addNot_sz],
          addNot_lt E1 qw hqw_lt, fun tab htab => ?_⟩
        dsimp only [rN]; rw [addNot_val E1 qw hqw_lt tab htab]
        cases E1.wireVal tab qw <;> rfl
    obtain ⟨E2, bw, hE12, hE2_sz, hbw_lt, hbw_val⟩ := hbit
    have hE02 : E.Extends E2 := hE01.trans hE12
    have hF2 : wFalse < N + E2.size := lt_of_lt_of_le hF (by have := hE02.size_le; omega)
    have hT2 : wTrue < N + E2.size := lt_of_lt_of_le hT (by have := hE02.size_le; omega)
    have hYw2 : ∀ t, (Yw t).lt E2 := fun t => (Yw t).lt_extends hE02 (hYw t)
    have hpw2 : ∀ w ∈ pw ++ [bw], w < N + E2.size := by
      intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with h | rfl
      · exact lt_of_lt_of_le (hpw w h) (by have := hE02.size_le; omega)
      · exact hbw_lt
    obtain ⟨E3, ws, hE23, hE3_sz, hws_len, hws_lt, hws_val⟩ :=
      ih E2 hF2 hT2 Yw hYw2 (pw ++ [bw]) hpw2
    refine ⟨E3, ws, hE02.trans hE23, by nlinarith, by simp at hws_len; omega, hws_lt,
      fun tab htab hFv hTv => ?_⟩
    have hFv2 : E2.wireVal tab wFalse = false := by rw [hE02.wireVal_eq tab htab wFalse hF, hFv]
    have hTv2 : E2.wireVal tab wTrue = true := by rw [hE02.wireVal_eq tab htab wTrue hT, hTv]
    have hrec := hws_val tab htab hFv2 hTv2
    have hYeq : (List.ofFn fun t => (Yw t).eval E2 tab) = (List.ofFn fun t => (Yw t).eval E tab) := by
      congr 1; funext t; exact (Yw t).eval_extends hE02 (hYw t) tab htab
    have hpw_eq : (pw ++ [bw]).map (E2.wireVal tab) =
        pw.map (E.wireVal tab) ++ [if run C_NP (encIsoInput n s b (List.ofFn fun t => (Yw t).eval E tab) rows
          (mkPref (encLen s b) (pw.map (E.wireVal tab) ++ [preferTrue]))) then preferTrue else !preferTrue] := by
      rw [List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro w hw; exact hE02.wireVal_eq tab htab w (hpw w hw)
      · congr 1
        rw [hbw_val tab htab, hq_val tab htab hFv hTv]
        have hpw1_map : pw1.map (E.wireVal tab) = pw.map (E.wireVal tab) ++ [preferTrue] := by
          simp [pw1, constWire_val hFv hTv]
        rw [hpw1_map]
    rw [hrec, hYeq, hpw_eq]; rfl

/-- Build `isoUnique (run C_NP)` and `isoSearchMin (run C_NP)` in `CEnv N`. -/
lemma exists_isoUnique {N : ℕ} (E : CEnv N) (n s b T : ℕ) (wFalse wTrue : ℕ)
    (hF : wFalse < N + E.size) (hT : wTrue < N + E.size)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b T) C_NP)
    (Yw : Fin T → SlotWires n) (hYw : ∀ t, (Yw t).lt E)
    (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = encLen s b + 2)
    (hRx : ∀ r ∈ rows, r.2.1.length = encLen s b) :
    ∃ (E' : CEnv N) (wUniq : ℕ) (wMin : List ℕ),
      E.Extends E' ∧
      E'.size ≤ E.size + (2 * encLen s b + 1) * (C_NP.1.length + 1) + 2 * encLen s b + 2 ∧
      wUniq < N + E'.size ∧
      wMin.length = encLen s b ∧
      (∀ w ∈ wMin, w < N + E'.size) ∧
      ∀ tab : List Bool, tab.length = N →
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        let Y := List.ofFn fun t => (Yw t).eval E tab
        E'.wireVal tab wUniq = isoUnique (run C_NP) n s b Y rows ∧
        wMin.map (E'.wireVal tab) = isoSearchMin (run C_NP) n s b Y rows := by
  let L := encLen s b
  obtain ⟨E1, wEx, hE01, hE1_sz, hwEx_lt, hEx_val⟩ :=
    exists_isoQuery E n s b T wFalse wTrue hF hT C_NP hC Yw hYw rows hRlen hRx [] (by simp)
  have hF1 : wFalse < N + E1.size := lt_of_lt_of_le hF (by have := hE01.size_le; omega)
  have hT1 : wTrue < N + E1.size := lt_of_lt_of_le hT (by have := hE01.size_le; omega)
  have hYw1 : ∀ t, (Yw t).lt E1 := fun t => (Yw t).lt_extends hE01 (hYw t)
  obtain ⟨E2, wMin, hE12, hE2_sz, hMinLen, hMin_lt, hMin_val⟩ :=
    exists_isoSearchAux n s b T wFalse wTrue C_NP hC rows hRlen hRx false L E1 hF1 hT1 Yw hYw1 [] (by simp)
  have hE02 : E.Extends E2 := hE01.trans hE12
  have hF2 : wFalse < N + E2.size := lt_of_lt_of_le hF (by have := hE02.size_le; omega)
  have hT2 : wTrue < N + E2.size := lt_of_lt_of_le hT (by have := hE02.size_le; omega)
  have hYw2 : ∀ t, (Yw t).lt E2 := fun t => (Yw t).lt_extends hE02 (hYw t)
  obtain ⟨E3, wMax, hE23, hE3_sz, hMaxLen, hMax_lt, hMax_val⟩ :=
    exists_isoSearchAux n s b T wFalse wTrue C_NP hC rows hRlen hRx true L E2 hF2 hT2 Yw hYw2 [] (by simp)
  have hE03 : E.Extends E3 := hE02.trans hE23
  simp only [List.length_nil, zero_add] at hMinLen hMaxLen
  have hEqBuild : ∀ (k : ℕ), k ≤ L →
      ∃ (Ea : CEnv N) (accW : ℕ),
        E3.Extends Ea ∧ Ea.size ≤ E3.size + 2 * k ∧ accW < N + Ea.size ∧
        ∀ tab : List Bool, tab.length = N →
          Ea.wireVal tab accW =
            (E3.wireVal tab wEx &&
              (List.range k).all fun i => E3.wireVal tab (wMin[i]?.getD wFalse) == E3.wireVal tab (wMax[i]?.getD wFalse)) := by
    intro k; induction k with
    | zero =>
      intro _
      have hwEx3 : wEx < N + E3.size := lt_of_lt_of_le hwEx_lt (by have := (hE12.trans hE23).size_le; omega)
      exact ⟨E3, wEx, CEnv.Extends.refl E3, by omega, hwEx3, fun _ _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Ea, accW, hEa_ext, hEa_sz, hacc_lt, hEa_val⟩ := ih (by omega)
      have hu_lt : wMin[k]'(by omega) < N + Ea.size :=
        lt_of_lt_of_le (hMin_lt _ (List.getElem_mem _)) (by have := (hE23.trans hEa_ext).size_le; omega)
      have hv_lt : wMax[k]'(by omega) < N + Ea.size :=
        lt_of_lt_of_le (hMax_lt _ (List.getElem_mem _)) (by have := hEa_ext.size_le; omega)
      let pX := Ea.addXnor (wMin[k]'(by omega)) (wMax[k]'(by omega)) hu_lt hv_lt
      have hpX_ext : Ea.Extends pX.1 := addXnor_ext Ea _ _ _ _
      have hacc_lt1 : accW < N + pX.1.size := lt_of_lt_of_le hacc_lt (by have := hpX_ext.size_le; omega)
      let pA := pX.1.addAnd accW pX.2 hacc_lt1 (addXnor_lt Ea _ _ _ _)
      refine ⟨pA.1, pA.2, hEa_ext.trans (hpX_ext.trans (addAnd_ext pX.1 _ _ _ _)),
        by dsimp only [pA, pX]; rw [addAnd_sz, addXnor_sz]; omega,
        addAnd_lt pX.1 _ _ _ _, fun tab htab => ?_⟩
      dsimp only [pA]; rw [addAnd_val pX.1 _ _ _ _ tab htab, hpX_ext.wireVal_eq tab htab accW hacc_lt]
      dsimp only [pX]; rw [addXnor_val Ea _ _ _ _ tab htab, hEa_val tab htab]
      have hu3 : Ea.wireVal tab (wMin[k]'(by omega)) = E3.wireVal tab (wMin[k]'(by omega)) :=
        hEa_ext.wireVal_eq tab htab _ (lt_of_lt_of_le (hMin_lt _ (List.getElem_mem _)) (by have := hE23.size_le; omega))
      have hv3 : Ea.wireVal tab (wMax[k]'(by omega)) = E3.wireVal tab (wMax[k]'(by omega)) :=
        hEa_ext.wireVal_eq tab htab _ (hMax_lt _ (List.getElem_mem _))
      rw [hu3, hv3, List.range_succ, List.all_append]
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        List.getElem?_eq_getElem (by omega : k < wMin.length),
        List.getElem?_eq_getElem (by omega : k < wMax.length), Option.getD_some, Bool.and_assoc]
  obtain ⟨E4, wUniq, hE34, hE4_sz, hwUniq_lt, hE4_val⟩ := hEqBuild L (le_refl L)
  refine ⟨E4, wUniq, wMin, hE03.trans hE34, by nlinarith, hwUniq_lt, hMinLen,
    fun w hw => lt_of_lt_of_le (hMin_lt w hw) (by have := (hE23.trans hE34).size_le; omega),
    fun tab htab hFv hTv => ?_⟩
  have hFv1 : E1.wireVal tab wFalse = false := by rw [hE01.wireVal_eq tab htab wFalse hF, hFv]
  have hTv1 : E1.wireVal tab wTrue = true := by rw [hE01.wireVal_eq tab htab wTrue hT, hTv]
  have hFv2 : E2.wireVal tab wFalse = false := by rw [hE02.wireVal_eq tab htab wFalse hF, hFv]
  have hTv2 : E2.wireVal tab wTrue = true := by rw [hE02.wireVal_eq tab htab wTrue hT, hTv]
  have hY1 : (List.ofFn fun t => (Yw t).eval E1 tab) = (List.ofFn fun t => (Yw t).eval E tab) := by
    congr 1; funext t; exact (Yw t).eval_extends hE01 (hYw t) tab htab
  have hY2 : (List.ofFn fun t => (Yw t).eval E2 tab) = (List.ofFn fun t => (Yw t).eval E tab) := by
    congr 1; funext t; exact (Yw t).eval_extends hE02 (hYw t) tab htab
  have hMin_v4 : wMin.map (E4.wireVal tab) = isoSearchMin (run C_NP) n s b (List.ofFn fun t => (Yw t).eval E tab) rows := by
    have h1 := hMin_val tab htab hFv1 hTv1
    rw [hY1] at h1
    have hmap : wMin.map (E4.wireVal tab) = wMin.map (E2.wireVal tab) := by
      apply List.map_congr_left; intro w hw; exact (hE23.trans hE34).wireVal_eq tab htab w (hMin_lt w hw)
    rw [hmap, h1]; rfl
  have hMin_v3 : wMin.map (E3.wireVal tab) = isoSearchMin (run C_NP) n s b (List.ofFn fun t => (Yw t).eval E tab) rows := by
    have h1 := hMin_val tab htab hFv1 hTv1
    rw [hY1] at h1
    have hmap : wMin.map (E3.wireVal tab) = wMin.map (E2.wireVal tab) := by
      apply List.map_congr_left; intro w hw; exact hE23.wireVal_eq tab htab w (hMin_lt w hw)
    rw [hmap, h1]; rfl
  have hMax_v3 : wMax.map (E3.wireVal tab) = isoSearchMax (run C_NP) n s b (List.ofFn fun t => (Yw t).eval E tab) rows := by
    have h1 := hMax_val tab htab hFv2 hTv2
    rw [hY2] at h1; exact h1
  refine ⟨?_, hMin_v4⟩
  rw [hE4_val tab htab]
  have hwEx_val : E3.wireVal tab wEx = isoExists (run C_NP) n s b (List.ofFn fun t => (Yw t).eval E tab) rows := by
    rw [(hE12.trans hE23).wireVal_eq tab htab wEx hwEx_lt, hEx_val tab htab hFv hTv]; rfl
  have hall_eq :
      ((List.range L).all fun i => E3.wireVal tab (wMin[i]?.getD wFalse) == E3.wireVal tab (wMax[i]?.getD wFalse)) =
      (wMin.map (E3.wireVal tab) == wMax.map (E3.wireVal tab)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro H
      apply List.ext_getElem (by simp [hMinLen, hMaxLen])
      intro i hi _
      have hiL : i < L := by simp [hMinLen] at hi; exact hi
      have h1 := H i hiL
      simp only [List.getElem?_eq_getElem (by omega : i < wMin.length),
        List.getElem?_eq_getElem (by omega : i < wMax.length), Option.getD_some] at h1
      simpa using h1
    · intro H i hiL
      have h1 := congrArg (fun l : List Bool => l[i]?) H
      simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i < wMin.length),
        List.getElem?_eq_getElem (by omega : i < wMax.length), Option.map_some, Option.some.injEq] at h1 ⊢
      exact h1
  rw [hwEx_val, hall_eq, hMin_v3, hMax_v3]; rfl

/-- DP prefix-scan circuit selecting the first `r` circuits `D_u` where `ok_u = true` among `u < M`. -/
lemma exists_firstR {N : ℕ} (E : CEnv N) (r M L : ℕ) (wFalse wTrue : ℕ)
    (hF : wFalse < N + E.size) (hT : wTrue < N + E.size)
    (okW : Fin M → ℕ) (hokW : ∀ u, okW u < N + E.size)
    (DW : Fin M → List ℕ) (hDLen : ∀ u, (DW u).length = L) (hDLt : ∀ u, ∀ w ∈ DW u, w < N + E.size) :
    ∃ (E' : CEnv N) (hasRW : ℕ) (DsW : Fin r → List ℕ),
      E.Extends E' ∧
      E'.size ≤ E.size + M * (r * (3 * L + 1) + 3 * (r + 1) + 2) ∧
      hasRW < N + E'.size ∧
      (∀ j : Fin r, (DsW j).length = L) ∧
      (∀ j : Fin r, ∀ w ∈ DsW j, w < N + E'.size) ∧
      ∀ tab : List Bool, tab.length = N →
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        let oks := (List.finRange M).filter fun u => E.wireVal tab (okW u)
        E'.wireVal tab hasRW = decide (r ≤ oks.length) ∧
        ∀ (j : Fin r) (hj : j.val < (oks.take r).length),
          (DsW j).map (E'.wireVal tab) = (DW ((oks.take r)[j.val]'hj)).map (E.wireVal tab) := by
  by_cases hr0 : r = 0
  · subst hr0
    exact ⟨E, wTrue, Fin.elim0, CEnv.Extends.refl E, by simp, hT,
      fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun tab _ _ hTv => ⟨by simp [hTv], fun j => Fin.elim0 j⟩⟩
  have hr_pos : 1 ≤ r := by omega
  have hbuild : ∀ (m : ℕ), m ≤ M →
      ∃ (Ea : CEnv N) (isCnt : Fin (r + 1) → ℕ) (Ds : Fin r → List ℕ),
        E.Extends Ea ∧
        Ea.size ≤ E.size + m * (r * (3 * L + 1) + 3 * (r + 1) + 2) ∧
        (∀ c : Fin (r + 1), isCnt c < N + Ea.size) ∧
        (∀ j : Fin r, (Ds j).length = L ∧ ∀ w ∈ Ds j, w < N + Ea.size) ∧
        ∀ tab : List Bool, tab.length = N →
          E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
          let oks := ((List.finRange M).take m).filter fun u => E.wireVal tab (okW u)
          (∀ c : Fin (r + 1), Ea.wireVal tab (isCnt c) = decide (min r oks.length = c.val)) ∧
          (∀ (j : Fin r) (hj : j.val < (oks.take r).length),
            (Ds j).map (Ea.wireVal tab) = (DW ((oks.take r)[j.val]'hj)).map (E.wireVal tab)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨E, (fun c => if c.val = 0 then wTrue else wFalse), fun _ => List.replicate L wFalse,
        CEnv.Extends.refl E, by simp, fun c => by dsimp only; split_ifs <;> assumption,
        fun _ => ⟨by simp, fun w hw => by rw [(List.mem_replicate.mp hw).2]; exact hF⟩,
        fun tab _ hFv hTv => ⟨fun c => by dsimp only; split_ifs with hc <;> simp [hc, hTv, hFv] <;> omega,
          fun j hj => by simp at hj⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨Ea, isCnt, Ds, hEa_ext, hEa_sz, hCnt_lt, hDs_lt, hEa_val⟩ := ih (by omega)
      let u : Fin M := ⟨m, hm⟩
      have hok_lt : okW u < N + Ea.size := lt_of_lt_of_le (hokW u) (by have := hEa_ext.size_le; omega)
      have hUpdD : ∀ (k : ℕ), k ≤ r →
          ∃ (Eb : CEnv N) (Ds1 : Fin r → List ℕ),
            Ea.Extends Eb ∧ Eb.size ≤ Ea.size + k * (3 * L + 1) ∧
            (∀ j : Fin r, (Ds1 j).length = L ∧ ∀ w ∈ Ds1 j, w < N + Eb.size) ∧
            ∀ tab : List Bool, tab.length = N →
              ∀ j : Fin r,
                (Ds1 j).map (Eb.wireVal tab) =
                  if j.val < k ∧ Ea.wireVal tab (okW u) = true ∧ Ea.wireVal tab (isCnt ⟨j.val, by omega⟩) = true
                  then (DW u).map (E.wireVal tab)
                  else (Ds j).map (Ea.wireVal tab) := by
        intro k; induction k with
        | zero =>
          intro _
          exact ⟨Ea, Ds, CEnv.Extends.refl Ea, by simp, hDs_lt, fun _ _ _ => by simp⟩
        | succ k ihk =>
          intro hk
          obtain ⟨Eb, Ds1, hEb_ext, hEb_sz, hDs1_lt, hEb_val⟩ := ihk (by omega)
          have hok_b : okW u < N + Eb.size := lt_of_lt_of_le hok_lt (by have := hEb_ext.size_le; omega)
          have hcnt_b : isCnt ⟨k, by omega⟩ < N + Eb.size :=
            lt_of_lt_of_le (hCnt_lt ⟨k, by omega⟩) (by have := hEb_ext.size_le; omega)
          let pHit := Eb.addAnd (okW u) (isCnt ⟨k, by omega⟩) hok_b hcnt_b
          let Ec := pHit.1; let hitW := pHit.2
          have hEc_ext : Eb.Extends Ec := addAnd_ext Eb _ _ _ _
          have hEc_sz : Ec.size = Eb.size + 1 := addAnd_sz Eb _ _ _ _
          have hhit_lt : hitW < N + Ec.size := addAnd_lt Eb _ _ _ _
          have hMuxBits : ∀ (t : ℕ), t ≤ L →
              ∃ (Ed : CEnv N) (acc : List ℕ),
                Ec.Extends Ed ∧ Ed.size ≤ Ec.size + 3 * t ∧ acc.length = t ∧
                (∀ w ∈ acc, w < N + Ed.size) ∧
                ∀ tab : List Bool, tab.length = N →
                  acc.map (Ed.wireVal tab) =
                    if Ec.wireVal tab hitW then ((DW u).take t).map (E.wireVal tab)
                    else ((Ds1 ⟨k, hk⟩).take t).map (Eb.wireVal tab) := by
            intro t; induction t with
            | zero =>
              intro _
              exact ⟨Ec, [], CEnv.Extends.refl Ec, by simp, rfl, by simp, fun _ _ => by simp⟩
            | succ t iht =>
              intro ht
              obtain ⟨Ed, acc, hEd_ext, hEd_sz, hacc_len, hacc_lt, hEd_val⟩ := iht (by omega)
              have hhit_d : hitW < N + Ed.size := lt_of_lt_of_le hhit_lt (by have := hEd_ext.size_le; omega)
              have hE_Ed : E.Extends Ed := hEa_ext.trans (hEb_ext.trans (hEc_ext.trans hEd_ext))
              have hEb_Ed : Eb.Extends Ed := hEc_ext.trans hEd_ext
              have hdu_d : (DW u)[t]'(by rw [hDLen u]; omega) < N + Ed.size :=
                lt_of_lt_of_le (hDLt u _ (List.getElem_mem _)) (by have := hE_Ed.size_le; omega)
              have hds_d : (Ds1 ⟨k, hk⟩)[t]'(by rw [(hDs1_lt ⟨k, hk⟩).1]; omega) < N + Ed.size :=
                lt_of_lt_of_le ((hDs1_lt ⟨k, hk⟩).2 _ (List.getElem_mem _)) (by have := hEb_Ed.size_le; omega)
              let pM := Ed.addMux hitW ((DW u)[t]'(by rw [hDLen u]; omega))
                ((Ds1 ⟨k, hk⟩)[t]'(by rw [(hDs1_lt ⟨k, hk⟩).1]; omega)) hhit_d hdu_d hds_d
              have hpM_ext : Ed.Extends pM.1 := Ed.addMux_extends _ _ _ _ _ _
              refine ⟨pM.1, acc ++ [pM.2], hEd_ext.trans hpM_ext,
                by dsimp only [pM]; rw [Ed.addMux_size]; omega, by simp [hacc_len], ?_, fun tab htab => ?_⟩
              · intro w hw; simp only [List.mem_append, List.mem_singleton] at hw
                rcases hw with h | rfl
                · exact lt_of_lt_of_le (hacc_lt w h) (by have := hpM_ext.size_le; omega)
                · exact Ed.addMux_wire_lt _ _ _ _ _ _
              · rw [List.map_append, List.map_singleton]
                have hacc_m : acc.map (pM.1.wireVal tab) = acc.map (Ed.wireVal tab) := by
                  apply List.map_congr_left; intro w hw; exact hpM_ext.wireVal_eq tab htab w (hacc_lt w hw)
                rw [hacc_m, hEd_val tab htab]
                dsimp only [pM]
                rw [Ed.addMux_wireVal _ _ _ _ _ _ tab htab, hEd_ext.wireVal_eq tab htab hitW hhit_lt,
                  hE_Ed.wireVal_eq tab htab _ (hDLt u _ (List.getElem_mem _)),
                  hEb_Ed.wireVal_eq tab htab _ ((hDs1_lt ⟨k, hk⟩).2 _ (List.getElem_mem _))]
                cases hhit : Ec.wireVal tab hitW
                · have htk : (Ds1 ⟨k, hk⟩).take (t + 1) = (Ds1 ⟨k, hk⟩).take t ++ [(Ds1 ⟨k, hk⟩)[t]'(by rw [(hDs1_lt ⟨k, hk⟩).1]; omega)] :=
                    List.take_succ_eq_append_getElem (by rw [(hDs1_lt ⟨k, hk⟩).1]; omega)
                  simp only [Bool.false_eq_true, ↓reduceIte, htk, List.map_append, List.map_singleton]
                · have htk : (DW u).take (t + 1) = (DW u).take t ++ [(DW u)[t]'(by rw [hDLen u]; omega)] :=
                    List.take_succ_eq_append_getElem (by rw [hDLen u]; omega)
                  simp only [↓reduceIte, htk, List.map_append, List.map_singleton]
          obtain ⟨Ed, newDk, hEd_ext, hEd_sz, hnew_len, hnew_lt, hEd_val⟩ := hMuxBits L (le_refl L)
          have hEbEd : Eb.Extends Ed := hEc_ext.trans hEd_ext
          let Ds2 : Fin r → List ℕ := fun j => if j.val = k then newDk else Ds1 j
          refine ⟨Ed, Ds2, hEb_ext.trans hEbEd, by nlinarith, ?_, fun tab htab j => ?_⟩
          · intro j; dsimp only [Ds2]; split_ifs
            · exact ⟨hnew_len, hnew_lt⟩
            · exact ⟨(hDs1_lt j).1, fun w hw => lt_of_lt_of_le ((hDs1_lt j).2 w hw) (by have := hEbEd.size_le; omega)⟩
          · dsimp only [Ds2]
            have hhit_v : Ec.wireVal tab hitW = (Ea.wireVal tab (okW u) && Ea.wireVal tab (isCnt ⟨k, by omega⟩)) := by
              dsimp only [Ec, hitW, pHit]
              rw [addAnd_val Eb _ _ _ _ tab htab, hEb_ext.wireVal_eq tab htab _ hok_lt,
                hEb_ext.wireVal_eq tab htab _ (hCnt_lt ⟨k, by omega⟩)]
            by_cases hjk : j.val = k
            · rw [if_pos hjk]
              have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
              subst hjeq
              rw [hEd_val tab htab, hhit_v, List.take_of_length_le (by rw [hDLen u]),
                List.take_of_length_le (by rw [(hDs1_lt ⟨k, hk⟩).1]), hEb_val tab htab ⟨k, hk⟩]
              simp only [lt_irrefl, false_and, ↓reduceIte]
              cases Ea.wireVal tab (okW u) <;> cases Ea.wireVal tab (isCnt ⟨k, by omega⟩) <;> simp
            · rw [if_neg hjk]
              have hmap : (Ds1 j).map (Ed.wireVal tab) = (Ds1 j).map (Eb.wireVal tab) := by
                apply List.map_congr_left; intro w hw; exact hEbEd.wireVal_eq tab htab w ((hDs1_lt j).2 w hw)
              rw [hmap, hEb_val tab htab j]
              have hiff : (j.val < k + 1) ↔ j.val < k := by omega
              simp [hiff]
      obtain ⟨Eb, Ds', hEb_ext, hEb_sz, hDs'_lt, hEb_val⟩ := hUpdD r (le_refl r)
      have hok_b : okW u < N + Eb.size := lt_of_lt_of_le hok_lt (by have := hEb_ext.size_le; omega)
      let pNot := Eb.addNot (okW u) hok_b
      let Ec := pNot.1; let notOkW := pNot.2
      have hEc_ext : Eb.Extends Ec := addNot_ext Eb _ _
      have hEc_sz : Ec.size = Eb.size + 1 := addNot_sz Eb _ _
      have hnotOk_lt : notOkW < N + Ec.size := addNot_lt Eb _ _
      have hUpdCnt : ∀ (k : ℕ), k ≤ r + 1 →
          ∃ (Ed : CEnv N) (cnt1 : Fin (r + 1) → ℕ),
            Ec.Extends Ed ∧ Ed.size ≤ Ec.size + 3 * k ∧
            (∀ c : Fin (r + 1), c.val < k → cnt1 c < N + Ed.size) ∧
            ∀ tab : List Bool, tab.length = N →
              ∀ c : Fin (r + 1), c.val < k →
                Ed.wireVal tab (cnt1 c) =
                  if c.val = 0 then (!Ea.wireVal tab (okW u) && Ea.wireVal tab (isCnt 0))
                  else if hc : c.val < r then
                    (if Ea.wireVal tab (okW u) then Ea.wireVal tab (isCnt ⟨c.val - 1, by omega⟩)
                     else Ea.wireVal tab (isCnt c))
                  else
                    (Ea.wireVal tab (isCnt c) || (Ea.wireVal tab (okW u) && Ea.wireVal tab (isCnt ⟨r - 1, by omega⟩))) := by
        intro k; induction k with
        | zero =>
          intro _
          exact ⟨Ec, isCnt, CEnv.Extends.refl Ec, by simp, fun _ h => absurd h (by omega),
            fun _ _ _ h => absurd h (by omega)⟩
        | succ k ihk =>
          intro hk
          obtain ⟨Ed, cnt1, hEd_ext, hEd_sz, hcnt1_lt, hEd_val⟩ := ihk (by omega)
          have hEaEd : Ea.Extends Ed := hEb_ext.trans (hEc_ext.trans hEd_ext)
          have hStepC : ∃ (Ee : CEnv N) (wC : ℕ),
              Ed.Extends Ee ∧ Ee.size ≤ Ed.size + 3 ∧ wC < N + Ee.size ∧
              ∀ tab : List Bool, tab.length = N →
                Ee.wireVal tab wC =
                  if k = 0 then (!Ea.wireVal tab (okW u) && Ea.wireVal tab (isCnt 0))
                  else if hk' : k < r then
                    (if Ea.wireVal tab (okW u) then Ea.wireVal tab (isCnt ⟨k - 1, by omega⟩)
                     else Ea.wireVal tab (isCnt ⟨k, hk⟩))
                  else
                    (Ea.wireVal tab (isCnt ⟨k, hk⟩) || (Ea.wireVal tab (okW u) && Ea.wireVal tab (isCnt ⟨r - 1, by omega⟩))) := by
            by_cases hk0 : k = 0
            · have hnot_d : notOkW < N + Ed.size := lt_of_lt_of_le hnotOk_lt (by have := hEd_ext.size_le; omega)
              have h0_d : isCnt 0 < N + Ed.size := lt_of_lt_of_le (hCnt_lt 0) (by have := hEaEd.size_le; omega)
              let pA := Ed.addAnd notOkW (isCnt 0) hnot_d h0_d
              refine ⟨pA.1, pA.2, addAnd_ext Ed _ _ _ _, by dsimp only [pA]; rw [addAnd_sz]; omega,
                addAnd_lt Ed _ _ _ _, fun tab htab => ?_⟩
              dsimp only [pA]; rw [addAnd_val Ed _ _ _ _ tab htab, hEd_ext.wireVal_eq tab htab _ hnotOk_lt]
              dsimp only [Ec, notOkW, pNot]
              rw [addNot_val Eb _ _ tab htab, hEb_ext.wireVal_eq tab htab _ hok_lt,
                hEaEd.wireVal_eq tab htab _ (hCnt_lt 0), if_pos hk0]
            · by_cases hkr : k < r
              · have hok_d : okW u < N + Ed.size := lt_of_lt_of_le hok_lt (by have := hEaEd.size_le; omega)
                have hp_d : isCnt ⟨k - 1, by omega⟩ < N + Ed.size :=
                  lt_of_lt_of_le (hCnt_lt ⟨k - 1, by omega⟩) (by have := hEaEd.size_le; omega)
                have hc_d : isCnt ⟨k, hk⟩ < N + Ed.size :=
                  lt_of_lt_of_le (hCnt_lt ⟨k, hk⟩) (by have := hEaEd.size_le; omega)
                let pM := Ed.addMux (okW u) (isCnt ⟨k - 1, by omega⟩) (isCnt ⟨k, hk⟩) hok_d hp_d hc_d
                refine ⟨pM.1, pM.2, Ed.addMux_extends _ _ _ _ _ _, by dsimp only [pM]; rw [Ed.addMux_size],
                  Ed.addMux_wire_lt _ _ _ _ _ _, fun tab htab => ?_⟩
                dsimp only [pM]
                rw [Ed.addMux_wireVal _ _ _ _ _ _ tab htab, hEaEd.wireVal_eq tab htab _ hok_lt,
                  hEaEd.wireVal_eq tab htab _ (hCnt_lt ⟨k - 1, by omega⟩),
                  hEaEd.wireVal_eq tab htab _ (hCnt_lt ⟨k, hk⟩), if_neg hk0, dif_pos hkr]
              · have hok_d : okW u < N + Ed.size := lt_of_lt_of_le hok_lt (by have := hEaEd.size_le; omega)
                have hp_d : isCnt ⟨r - 1, by omega⟩ < N + Ed.size :=
                  lt_of_lt_of_le (hCnt_lt ⟨r - 1, by omega⟩) (by have := hEaEd.size_le; omega)
                let pA := Ed.addAnd (okW u) (isCnt ⟨r - 1, by omega⟩) hok_d hp_d
                have hpA_ext : Ed.Extends pA.1 := addAnd_ext Ed _ _ _ _
                have hc_d : isCnt ⟨k, hk⟩ < N + pA.1.size :=
                  lt_of_lt_of_le (hCnt_lt ⟨k, hk⟩) (by have := (hEaEd.trans hpA_ext).size_le; omega)
                let pO := pA.1.addOr (isCnt ⟨k, hk⟩) pA.2 hc_d (addAnd_lt Ed _ _ _ _)
                refine ⟨pO.1, pO.2, hpA_ext.trans (addOr_ext pA.1 _ _ _ _),
                  by dsimp only [pO, pA]; rw [addOr_sz, addAnd_sz]; omega,
                  addOr_lt pA.1 _ _ _ _, fun tab htab => ?_⟩
                dsimp only [pO]; rw [addOr_val pA.1 _ _ _ _ tab htab,
                  (hEaEd.trans hpA_ext).wireVal_eq tab htab _ (hCnt_lt ⟨k, hk⟩)]
                dsimp only [pA]; rw [addAnd_val Ed _ _ _ _ tab htab, hEaEd.wireVal_eq tab htab _ hok_lt,
                  hEaEd.wireVal_eq tab htab _ (hCnt_lt ⟨r - 1, by omega⟩), if_neg hk0, dif_neg hkr]
          obtain ⟨Ee, wC, hEdEe, hEe_sz, hwC_lt, hEe_val⟩ := hStepC
          let cnt2 : Fin (r + 1) → ℕ := fun c => if c.val = k then wC else cnt1 c
          refine ⟨Ee, cnt2, hEd_ext.trans hEdEe, by omega, ?_, fun tab htab c hc => ?_⟩
          · intro c hc; dsimp only [cnt2]; split_ifs
            · exact hwC_lt
            · exact lt_of_lt_of_le (hcnt1_lt c (by omega)) (by have := hEdEe.size_le; omega)
          · dsimp only [cnt2]
            by_cases hck : c.val = k
            · rw [if_pos hck]
              have hceq : c = ⟨k, hk⟩ := Fin.ext hck
              subst hceq; exact hEe_val tab htab
            · rw [if_neg hck, hEdEe.wireVal_eq tab htab _ (hcnt1_lt c (by omega))]
              exact hEd_val tab htab c (by omega)
      obtain ⟨Ee, isCnt', hEe_ext, hEe_sz, hCnt'_lt, hEe_val⟩ := hUpdCnt (r + 1) (le_refl _)
      have hEbEe : Eb.Extends Ee := hEc_ext.trans hEe_ext
      have hEaEe : Ea.Extends Ee := hEb_ext.trans hEbEe
      refine ⟨Ee, isCnt', Ds', hEa_ext.trans hEaEe, by nlinarith,
        fun c => hCnt'_lt c c.isLt,
        fun j => ⟨(hDs'_lt j).1, fun w hw => lt_of_lt_of_le ((hDs'_lt j).2 w hw) (by have := hEbEe.size_le; omega)⟩,
        fun tab htab hFv hTv => ?_⟩
      have htake : (List.finRange M).take (m + 1) = (List.finRange M).take m ++ [u] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [u]
      have hoks_step : ((List.finRange M).take (m + 1)).filter (fun v => E.wireVal tab (okW v)) =
          (((List.finRange M).take m).filter (fun v => E.wireVal tab (okW v))) ++
            if E.wireVal tab (okW u) then [u] else [] := by
        rw [htake, List.filter_append]
        cases hv : E.wireVal tab (okW u) <;> simp [hv]
      have hok_ea : Ea.wireVal tab (okW u) = E.wireVal tab (okW u) :=
        hEa_ext.wireVal_eq tab htab _ (hokW u)
      obtain ⟨hCnt_v, hDs_v⟩ := hEa_val tab htab hFv hTv
      constructor
      · intro c
        rw [hEe_val tab htab c c.isLt, hok_ea, hoks_step]
        cases hv : E.wireVal tab (okW u)
        · simp only [hv, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, List.append_nil]
          split_ifs with hc0 hcr
          · have : c = 0 := Fin.ext hc0; subst this; exact hCnt_v 0
          · exact hCnt_v c
          · exact hCnt_v c
        · simp only [hv, Bool.not_true, Bool.false_and, Bool.true_and, ↓reduceIte,
            List.length_append, List.length_singleton]
          split_ifs with hc0 hcr
          · symm; rw [decide_eq_false_iff_not]; omega
          · rw [hCnt_v ⟨c.val - 1, by omega⟩]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · have hceq : c.val = r := by omega
            rw [hCnt_v c, hCnt_v ⟨r - 1, by omega⟩]
            apply Bool.eq_iff_iff.mpr
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
      · intro j hj
        have hmap : (Ds' j).map (Ee.wireVal tab) = (Ds' j).map (Eb.wireVal tab) := by
          apply List.map_congr_left; intro w hw; exact hEbEe.wireVal_eq tab htab w ((hDs'_lt j).2 w hw)
        rw [hmap, hEb_val tab htab j, hok_ea, hCnt_v ⟨j.val, by omega⟩]
        let oks0 := ((List.finRange M).take m).filter fun v => E.wireVal tab (okW v)
        cases hv : E.wireVal tab (okW u)
        · simp only [hv, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
          have hstep' : (((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)) = oks0 := by
            rw [hoks_step, hv]; simp [oks0]
          have hj0 : j.val < (oks0.take r).length := by rwa [hstep'] at hj
          have h1 := hDs_v j hj0
          have hget : ((((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)).take r)[j.val]'hj =
              (oks0.take r)[j.val]'hj0 := by simp only [hstep']
          rw [hget]; exact h1
        · by_cases hjeq : oks0.length = j.val
          · have hmin : min r oks0.length = j.val := by omega
            dsimp only [oks0] at hmin
            simp only [j.isLt, hmin, decide_true, and_self, ↓reduceIte]
            have hstep' : (((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)) = oks0 ++ [u] := by
              rw [hoks_step, hv]; rfl
            have htake_u : ((oks0 ++ [u]).take r)[j.val]'(by rwa [← hstep']) = u := by
              rw [List.getElem_take, List.getElem_append_right (by omega)]
              simp [hjeq]
            have hget_u : ((((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)).take r)[j.val]'hj = u := by
              simp only [hstep']; exact htake_u
            rw [hget_u]
          · have hne : ¬ (min r oks0.length = j.val) := by omega
            dsimp only [oks0] at hne
            simp only [hne, decide_false, Bool.false_eq_true, and_false, ↓reduceIte]
            have hstep' : (((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)) = oks0 ++ [u] := by
              rw [hoks_step, hv]; rfl
            have hj_lt : j.val < oks0.length := by
              have hlen : (((oks0 ++ [u]).take r).length) = min r (oks0.length + 1) := by simp
              rw [hstep'] at hj; omega
            have hj0 : j.val < (oks0.take r).length := by simp; omega
            have htake_eq : ((oks0 ++ [u]).take r)[j.val]'(by rwa [← hstep']) = (oks0.take r)[j.val]'hj0 := by
              rw [List.getElem_take, List.getElem_take, List.getElem_append_left hj_lt]
            have h1 := hDs_v j hj0
            have hget : ((((List.finRange M).take (m + 1)).filter fun v => E.wireVal tab (okW v)).take r)[j.val]'hj =
                (oks0.take r)[j.val]'hj0 := by simp only [hstep']; exact htake_eq
            rw [hget]; exact h1
  obtain ⟨Efin, isCnt, Ds, hExt, hSz, hCnt_lt, hDs_lt, hVal⟩ := hbuild M (le_refl M)
  refine ⟨Efin, isCnt ⟨r, Nat.lt_succ_self r⟩, Ds, hExt, hSz, hCnt_lt ⟨r, Nat.lt_succ_self r⟩,
    fun j => (hDs_lt j).1, fun j => (hDs_lt j).2, fun tab htab hFv hTv => ?_⟩
  obtain ⟨hC, hD⟩ := hVal tab htab hFv hTv
  have htakeM : (List.finRange M).take M = List.finRange M := List.take_of_length_le (by simp)
  rw [htakeM] at hC hD
  refine ⟨?_, hD⟩
  rw [hC ⟨r, Nat.lt_succ_self r⟩]
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega

/-- Evaluate `findFirstDisagree n s b table Ds` across all `2^n` inputs in `CEnv (2^n)`. -/
lemma exists_findFirstDisagree (n s b r : ℕ) (hb : n + s ≤ 2 ^ b) (E : CEnv (2 ^ n))
    (wFalse wTrue : ℕ) (hF : wFalse < 2 ^ n + E.size) (hT : wTrue < 2 ^ n + E.size)
    (Ds : Fin r → List ℕ) (hDLen : ∀ j, (Ds j).length = encLen s b)
    (hDLt : ∀ j, ∀ w ∈ Ds j, w < 2 ^ n + E.size) :
    ∃ (E' : CEnv (2 ^ n)) (anyDisW : ℕ) (xW : Fin n → ℕ) (yW : ℕ),
      E.Extends E' ∧
      E'.size ≤ E.size + 2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
        3 * r * ((r + 1) / 2) + 3 * n + 10) ∧
      anyDisW < 2 ^ n + E'.size ∧
      (∀ i : Fin n, xW i < 2 ^ n + E'.size) ∧
      yW < 2 ^ n + E'.size ∧
      ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        let DsVal : List (List Bool) := (List.finRange r).map fun j => (Ds j).map (E.wireVal tab)
        let res := findFirstDisagree n s b table DsVal
        E'.wireVal tab anyDisW = res.isSome ∧
        (∀ x : Fin (2 ^ n), res = some x →
          (List.ofFn fun i : Fin n => E'.wireVal tab (xW i)) = natToBits n x.val ∧
          E'.wireVal tab yW = table x) := by
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  let evalBound := n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2
  let stepBound := r * evalBound + 3 * r * ((r + 1) / 2) + 3 * n + 10
  have hbuild : ∀ (m : ℕ), m ≤ 2 ^ n →
      ∃ (Ea : CEnv (2 ^ n)) (foundW : ℕ) (bestX : Fin n → ℕ) (bestY : ℕ),
        E.Extends Ea ∧
        Ea.size ≤ E.size + m * stepBound ∧
        foundW < 2 ^ n + Ea.size ∧
        (∀ i : Fin n, bestX i < 2 ^ n + Ea.size) ∧
        bestY < 2 ^ n + Ea.size ∧
        ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
          E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
          let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
          let DsVal : List (List Bool) := (List.finRange r).map fun j => (Ds j).map (E.wireVal tab)
          let res := ((List.finRange (2 ^ n)).take m).find? fun x => evalMaj s b DsVal (natToBits n x.val) != table x
          Ea.wireVal tab foundW = res.isSome ∧
          (∀ x : Fin (2 ^ n), res = some x →
            (List.ofFn fun i : Fin n => Ea.wireVal tab (bestX i)) = natToBits n x.val ∧
            Ea.wireVal tab bestY = table x) := by
    intro m; induction m with
    | zero =>
      intro _
      exact ⟨E, wFalse, (fun _ => wFalse), wFalse, CEnv.Extends.refl E, by simp, hF, fun _ => hF, hF,
        fun tab _ hFv _ => ⟨by simp [hFv], fun _ h => by simp at h⟩⟩
    | succ m ih =>
      intro hm
      obtain ⟨Ea, foundW, bestX, bestY, hEa_ext, hEa_sz, hfound_lt, hbestX_lt, hbestY_lt, hEa_val⟩ := ih (by omega)
      let x : Fin (2 ^ n) := ⟨m, hm⟩
      let xBits := natToBits n x.val
      have hxLen : xBits.length = n := natToBits_length n x.val
      have hEvalAll : ∀ (k : ℕ), k ≤ r →
          ∃ (Eb : CEnv (2 ^ n)) (outs : Fin r → ℕ),
            Ea.Extends Eb ∧ Eb.size ≤ Ea.size + k * evalBound ∧
            (∀ j : Fin r, j.val < k → outs j < 2 ^ n + Eb.size) ∧
            ∀ tab : List Bool, tab.length = 2 ^ n →
              ∀ j : Fin r, j.val < k →
                Eb.wireVal tab (outs j) = run (decodeCircuit s b ((Ds j).map (E.wireVal tab))) xBits := by
        intro k; induction k with
        | zero =>
          intro _
          exact ⟨Ea, (fun _ => 0), CEnv.Extends.refl Ea, by simp, fun _ h => absurd h (by omega),
            fun _ _ _ h => absurd h (by omega)⟩
        | succ k ihk =>
          intro hk
          obtain ⟨Eb, outs, hEb_ext, hEb_sz, houts_lt, hEb_val⟩ := ihk (by omega)
          let Dfn : Fin (encLen s b) → ℕ := fun i => (Ds ⟨k, hk⟩)[i.val]'(by rw [hDLen]; exact i.isLt)
          have hDk_lt : ∀ i, Dfn i < 2 ^ n + Eb.size := fun i =>
            lt_of_lt_of_le (hDLt ⟨k, hk⟩ _ (List.getElem_mem _)) (by have := (hEa_ext.trans hEb_ext).size_le; omega)
          let ev := Eb.buildEvalEnc h2n_pos n s b hb Dfn hDk_lt xBits hxLen
          let outs' : Fin r → ℕ := fun j => if j.val = k then ev.out else outs j
          refine ⟨ev.E, outs', hEb_ext.trans ev.ext,
            by have h1 := ev.size_le; dsimp only [evalBound] at hEb_sz ⊢; nlinarith,
            ?_, fun tab htab j hj => ?_⟩
          · intro j hj; dsimp only [outs']; split_ifs
            · exact ev.out_lt
            · exact lt_of_lt_of_le (houts_lt j (by omega)) (by have := ev.ext.size_le; omega)
          · dsimp only [outs']; split_ifs with hjk
            · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
              subst hjeq
              rw [ev.eval_eq tab htab]
              congr 2
              apply List.ext_getElem (by simp [hDLen])
              intro i hi _
              have hiL : i < encLen s b := by simpa using hi
              simp only [List.getElem_ofFn, List.getElem_map, Dfn]
              exact (hEa_ext.trans hEb_ext).wireVal_eq tab htab _ (hDLt ⟨k, hk⟩ _ (List.getElem_mem _))
            · rw [ev.ext.wireVal_eq tab htab _ (houts_lt j (by omega))]
              exact hEb_val tab htab j (by omega)
      obtain ⟨Eb, outs, hEb_ext, hEb_sz, houts_lt, hEb_val⟩ := hEvalAll r (le_refl r)
      let majR := Eb.buildAtLeast h2n_pos r ((r + 1) / 2) outs (fun j => houts_lt j j.isLt)
      let Ec := majR.E; let majW := majR.out
      have hEc_ext : Eb.Extends Ec := majR.ext
      have hx_lt : x.val < 2 ^ n + Ec.size := by omega
      let pDis := Ec.addXor majW x.val majR.out_lt hx_lt
      have hDis_ext : Ec.Extends pDis.1 := addXor_ext Ec _ _ _ _
      have hfound_d : foundW < 2 ^ n + pDis.1.size :=
        lt_of_lt_ext (hEb_ext.trans (hEc_ext.trans hDis_ext)) hfound_lt
      let pNotF := pDis.1.addNot foundW hfound_d
      have hNotF_ext : pDis.1.Extends pNotF.1 := addNot_ext pDis.1 _ _
      have hdis_n : pDis.2 < 2 ^ n + pNotF.1.size := lt_of_lt_ext hNotF_ext (addXor_lt Ec _ _ _ _)
      let pTake := pNotF.1.addAnd pNotF.2 pDis.2 (addNot_lt pDis.1 _ _) hdis_n
      have hTake_ext : pNotF.1.Extends pTake.1 := addAnd_ext pNotF.1 _ _ _ _
      have hfound_t : foundW < 2 ^ n + pTake.1.size := lt_of_lt_ext (hNotF_ext.trans hTake_ext) hfound_d
      have hdis_t : pDis.2 < 2 ^ n + pTake.1.size := lt_of_lt_ext hTake_ext hdis_n
      let pFound := pTake.1.addOr foundW pDis.2 hfound_t hdis_t
      have hFound_ext : pTake.1.Extends pFound.1 := addOr_ext pTake.1 _ _ _ _
      have htake_f : pTake.2 < 2 ^ n + pFound.1.size := lt_of_lt_ext hFound_ext (addAnd_lt pNotF.1 _ _ _ _)
      have hEaFound : Ea.Extends pFound.1 :=
        hEb_ext.trans (hEc_ext.trans (hDis_ext.trans (hNotF_ext.trans (hTake_ext.trans hFound_ext))))
      have hx_f : x.val < 2 ^ n + pFound.1.size := by omega
      have hby_f : bestY < 2 ^ n + pFound.1.size := lt_of_lt_ext hEaFound hbestY_lt
      let pBestY := pFound.1.addMux pTake.2 x.val bestY htake_f hx_f hby_f
      have hBestY_ext : pFound.1.Extends pBestY.1 := pFound.1.addMux_extends _ _ _ _ _ _
      let Ed := pBestY.1
      have hEaEd : Ea.Extends Ed := hEaFound.trans hBestY_ext
      have htake_d : pTake.2 < 2 ^ n + Ed.size := lt_of_lt_ext hBestY_ext htake_f
      have hMuxX : ∀ (k : ℕ), k ≤ n →
          ∃ (Ee : CEnv (2 ^ n)) (bx1 : Fin n → ℕ),
            Ed.Extends Ee ∧ Ee.size ≤ Ed.size + 3 * k ∧
            (∀ i : Fin n, bx1 i < 2 ^ n + Ee.size) ∧
            ∀ tab : List Bool, tab.length = 2 ^ n →
              E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
              ∀ i : Fin n, Ee.wireVal tab (bx1 i) =
                if i.val < k then
                  (if Ed.wireVal tab pTake.2 then xBits[i.val]'(by omega) else Ea.wireVal tab (bestX i))
                else Ea.wireVal tab (bestX i) := by
        intro k; induction k with
        | zero =>
          intro _
          exact ⟨Ed, bestX, CEnv.Extends.refl Ed, by simp,
            fun i => lt_of_lt_of_le (hbestX_lt i) (by have := hEaEd.size_le; omega),
            fun tab htab _ _ i => by simp [hEaEd.wireVal_eq tab htab (bestX i) (hbestX_lt i)]⟩
        | succ k ihk =>
          intro hk
          obtain ⟨Ee, bx1, hEe_ext, hEe_sz, hbx1_lt, hEe_val⟩ := ihk (by omega)
          have htake_e : pTake.2 < 2 ^ n + Ee.size := lt_of_lt_of_le htake_d (by have := hEe_ext.size_le; omega)
          have hE_Ee : E.Extends Ee := hEa_ext.trans (hEaEd.trans hEe_ext)
          have hbit_e : constWire wFalse wTrue (xBits[k]'(by omega)) < 2 ^ n + Ee.size :=
            constWire_lt (lt_of_lt_of_le hF (by have := hE_Ee.size_le; omega))
              (lt_of_lt_of_le hT (by have := hE_Ee.size_le; omega)) _
          let pM := Ee.addMux pTake.2 (constWire wFalse wTrue (xBits[k]'(by omega))) (bx1 ⟨k, hk⟩)
            htake_e hbit_e (hbx1_lt ⟨k, hk⟩)
          have hpM_ext : Ee.Extends pM.1 := Ee.addMux_extends _ _ _ _ _ _
          let bx2 : Fin n → ℕ := fun i => if i.val = k then pM.2 else bx1 i
          refine ⟨pM.1, bx2, hEe_ext.trans hpM_ext, by dsimp only [pM]; rw [Ee.addMux_size]; omega,
            fun i => by
              dsimp only [bx2]; split_ifs
              · exact Ee.addMux_wire_lt _ _ _ _ _ _
              · exact lt_of_lt_of_le (hbx1_lt i) (by have := hpM_ext.size_le; omega),
            fun tab htab hFv hTv i => ?_⟩
          dsimp only [bx2]
          by_cases hik : i.val = k
          · rw [if_pos hik]
            have hieq : i = ⟨k, hk⟩ := Fin.ext hik
            subst hieq
            dsimp only [pM]
            rw [Ee.addMux_wireVal _ _ _ _ _ _ tab htab, hEe_ext.wireVal_eq tab htab _ htake_d,
              constWire_val (by rw [hE_Ee.wireVal_eq tab htab wFalse hF, hFv])
                (by rw [hE_Ee.wireVal_eq tab htab wTrue hT, hTv]),
              hEe_val tab htab hFv hTv ⟨k, hk⟩]
            simp
          · rw [if_neg hik, hpM_ext.wireVal_eq tab htab _ (hbx1_lt i), hEe_val tab htab hFv hTv i]
            have hiff : (i.val < k + 1) ↔ i.val < k := by omega
            simp [hiff]
      obtain ⟨Efin, bestX', hEfin_ext, hEfin_sz, hbx'_lt, hEfin_val⟩ := hMuxX n (le_refl n)
      have hEaFin : Ea.Extends Efin := hEaEd.trans hEfin_ext
      refine ⟨Efin, pFound.2, bestX', pBestY.2, hEa_ext.trans hEaFin, ?_,
        lt_of_lt_ext (hBestY_ext.trans hEfin_ext) (addOr_lt pTake.1 _ _ _ _),
        hbx'_lt,
        lt_of_lt_ext hEfin_ext (pFound.1.addMux_wire_lt _ _ _ _ _ _),
        fun tab htab hFv hTv => ?_⟩
      · have h1 := majR.size_le
        have h2 : pDis.1.size = Ec.size + 1 := addXor_sz Ec _ _ _ _
        have h3 : pNotF.1.size = pDis.1.size + 1 := addNot_sz pDis.1 _ _
        have h4 : pTake.1.size = pNotF.1.size + 1 := addAnd_sz pNotF.1 _ _ _ _
        have h5 : pFound.1.size = pTake.1.size + 1 := addOr_sz pTake.1 _ _ _ _
        have h6 : Ed.size = pFound.1.size + 3 := pFound.1.addMux_size _ _ _ _ _ _
        dsimp only [Ec, stepBound] at h1 h2 h6 hEa_sz hEfin_sz ⊢
        nlinarith
      · let table : Fin (2 ^ n) → Bool := fun y => tab[y.val]'(by have := y.isLt; omega)
        let DsVal : List (List Bool) := (List.finRange r).map fun j => (Ds j).map (E.wireVal tab)
        have hmaj_v : Ec.wireVal tab majW = evalMaj s b DsVal xBits := by
          rw [majR.eval_eq tab htab]
          unfold evalMaj majBool
          have hDlen' : DsVal.length = r := by simp [DsVal]
          have hcard_eq :
              ((Finset.univ : Finset (Fin r)).filter fun j => Eb.wireVal tab (outs j) = true).card =
              ((Finset.univ : Finset (Fin DsVal.length)).filter fun j =>
                run (decodeCircuit s b DsVal[j.val]) xBits = true).card := by
            apply Finset.card_bij (fun j _ => ⟨j.val, by omega⟩)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rw [hEb_val tab htab j j.isLt] at hj
              simpa [DsVal] using hj
            · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              rw [hEb_val tab htab ⟨j.val, by omega⟩ (by omega)]
              simpa [DsVal] using hj
          rw [← hcard_eq, hDlen']
        have hx_val : Ec.wireVal tab x.val = table x := by
          simp [CEnv.wireVal, evalWires_getElem?_init _ _ _ (by omega : x.val < tab.length),
            List.getElem?_eq_getElem (by omega : x.val < tab.length), table]
        have hdis_v : pDis.1.wireVal tab pDis.2 = (evalMaj s b DsVal xBits != table x) := by
          dsimp only [pDis]; rw [addXor_val Ec _ _ _ _ tab htab, hmaj_v, hx_val]
        have htake_v : Ed.wireVal tab pTake.2 =
            (!Ea.wireVal tab foundW && (evalMaj s b DsVal xBits != table x)) := by
          rw [(hFound_ext.trans hBestY_ext).wireVal_eq tab htab _ (addAnd_lt pNotF.1 _ _ _ _)]
          dsimp only [pTake]; rw [addAnd_val pNotF.1 _ _ _ _ tab htab]
          dsimp only [pNotF]; rw [addNot_val pDis.1 _ _ tab htab,
            (hEb_ext.trans (hEc_ext.trans hDis_ext)).wireVal_eq tab htab _ hfound_lt,
            hNotF_ext.wireVal_eq tab htab _ (addXor_lt Ec _ _ _ _), hdis_v]
        have hfound_v : Efin.wireVal tab pFound.2 =
            (Ea.wireVal tab foundW || (evalMaj s b DsVal xBits != table x)) := by
          rw [(hBestY_ext.trans hEfin_ext).wireVal_eq tab htab _ (addOr_lt pTake.1 _ _ _ _)]
          dsimp only [pFound]; rw [addOr_val pTake.1 _ _ _ _ tab htab,
            (hEb_ext.trans (hEc_ext.trans (hDis_ext.trans (hNotF_ext.trans hTake_ext)))).wireVal_eq tab htab _ hfound_lt,
            (hNotF_ext.trans hTake_ext).wireVal_eq tab htab _ (addXor_lt Ec _ _ _ _), hdis_v]
        obtain ⟨hprev_f, hprev_xy⟩ := hEa_val tab htab hFv hTv
        have htake_m : (List.finRange (2 ^ n)).take (m + 1) = (List.finRange (2 ^ n)).take m ++ [x] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [x]
        dsimp only
        rw [htake_m, List.find?_append]
        cases hprev : ((List.finRange (2 ^ n)).take m).find? (fun y => evalMaj s b DsVal (natToBits n y.val) != table y) with
        | some y0 =>
          simp only [Option.some_or, Option.isSome_some]
          rw [hprev] at hprev_f
          have htf : Ed.wireVal tab pTake.2 = false := by rw [htake_v, hprev_f]; rfl
          refine ⟨by rw [hfound_v, hprev_f]; rfl, fun y hy => ?_⟩
          have hy_eq : y = y0 := Option.some.inj hy.symm
          subst hy_eq
          obtain ⟨hbx0, hby0⟩ := hprev_xy y hprev
          refine ⟨?_, ?_⟩
          · rw [← hbx0]; congr 1; funext i
            rw [hEfin_val tab htab hFv hTv i, if_pos i.isLt, htf]; rfl
          · rw [hEfin_ext.wireVal_eq tab htab _ (pFound.1.addMux_wire_lt _ _ _ _ _ _)]
            rw [pFound.1.addMux_wireVal _ _ _ _ _ _ tab htab]
            have htf' : pFound.1.wireVal tab pTake.2 = false := by
              rw [← hBestY_ext.wireVal_eq tab htab _ htake_f]; exact htf
            rw [htf', hEaFound.wireVal_eq tab htab _ hbestY_lt]; exact hby0
        | none =>
          simp only [Option.none_or, List.find?_cons, List.find?_nil]
          rw [hprev] at hprev_f
          cases hdx : (evalMaj s b DsVal (natToBits n x.val) != table x)
          · simp only [hdx, Option.isSome_none]
            exact ⟨by rw [hfound_v, hprev_f, hdx]; rfl, fun _ h => by simp at h⟩
          · simp only [hdx, Option.isSome_some]
            have htt : Ed.wireVal tab pTake.2 = true := by rw [htake_v, hprev_f, hdx]; rfl
            refine ⟨by rw [hfound_v, hprev_f, hdx]; rfl, fun y hy => ?_⟩
            have hy_eq : y = x := Option.some.inj hy.symm
            subst hy_eq
            refine ⟨?_, ?_⟩
            · apply List.ext_getElem (by simp [natToBits_length])
              intro i hi _
              have hi' : i < n := by simpa using hi
              rw [List.getElem_ofFn, hEfin_val tab htab hFv hTv ⟨i, hi'⟩, if_pos hi', htt]; rfl
            · rw [hEfin_ext.wireVal_eq tab htab _ (pFound.1.addMux_wire_lt _ _ _ _ _ _)]
              rw [pFound.1.addMux_wireVal _ _ _ _ _ _ tab htab]
              have htt' : pFound.1.wireVal tab pTake.2 = true := by
                rw [← hBestY_ext.wireVal_eq tab htab _ htake_f]; exact htt
              rw [htt']
              simp [CEnv.wireVal, evalWires_getElem?_init _ _ _ (by omega : x.val < tab.length),
                List.getElem?_eq_getElem (by omega : x.val < tab.length), table]
  obtain ⟨Efin, fw, bx, byW, hExt, hSz, hfw, hbx, hby, hVal⟩ := hbuild (2 ^ n) (le_refl _)
  refine ⟨Efin, fw, bx, byW, hExt, hSz, hfw, hbx, hby, fun tab htab hFv hTv => ?_⟩
  have htake : (List.finRange (2 ^ n)).take (2 ^ n) = List.finRange (2 ^ n) :=
    List.take_of_length_le (by simp)
  simpa [findFirstDisagree, htake] using hVal tab htab hFv hTv

/-- Build one round `algRound (run C_NP) n s b r M table Y rh` in `CEnv (2^n)`. -/
lemma exists_algRound (n s b r M T : ℕ) (hb : n + s ≤ 2 ^ b) (E : CEnv (2 ^ n))
    (wFalse wTrue : ℕ) (hF : wFalse < 2 ^ n + E.size) (hT : wTrue < 2 ^ n + E.size)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b T) C_NP)
    (Yw : Fin T → SlotWires n) (hYw : ∀ t, (Yw t).lt E)
    (rh : RoundHash (encLen s b) M) :
    ∃ (E' : CEnv (2 ^ n)) (accW : ℕ) (cexW : SlotWires n),
      E.Extends E' ∧
      E'.size ≤ E.size + (encLen s b + 3) *
        (M * ((2 * encLen s b + 1) * (C_NP.1.length + 1) + 2 * encLen s b + 2) +
         M * (r * (3 * encLen s b + 1) + 3 * (r + 1) + 2) +
         2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
           3 * r * ((r + 1) / 2) + 3 * n + 10) +
         (3 * n + 10)) ∧
      accW < 2 ^ n + E'.size ∧
      cexW.lt E' ∧
      ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        let Y := List.ofFn fun t => (Yw t).eval E tab
        let res := algRound (run C_NP) n s b r M table Y rh
        let xDef : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
        let x := res.2.getD xDef
        E'.wireVal tab accW = res.1 ∧
        (cexW.eval E' tab).1 = res.2.isSome ∧
        (res.2.isSome = true → cexW.eval E' tab = (true, natToBits n x.val, table x)) := by
  let L := encLen s b
  let levelBound :=
    M * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) +
    M * (r * (3 * L + 1) + 3 * (r + 1) + 2) +
    2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
      3 * r * ((r + 1) / 2) + 3 * n + 10) +
    (3 * n + 10)
  have hbuild : ∀ (k : ℕ), k ≤ L + 3 →
      ∃ (Ea : CEnv (2 ^ n)) (accW : ℕ) (cexW : SlotWires n),
        E.Extends Ea ∧
        Ea.size ≤ E.size + k * levelBound ∧
        accW < 2 ^ n + Ea.size ∧
        cexW.lt Ea ∧
        ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
          E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
          let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
          let Y := List.ofFn fun t => (Yw t).eval E tab
          let oks (kf : Fin (L + 3)) :=
            (List.finRange M).filter fun u => isoUnique (run C_NP) n s b Y (mkRows L (rh kf u) kf)
          let hasR (kf : Fin (L + 3)) : Bool := decide (r ≤ (oks kf).length)
          let Ds (kf : Fin (L + 3)) :=
            ((oks kf).take r).map fun u => isoSearchMin (run C_NP) n s b Y (mkRows L (rh kf u) kf)
          let dis (kf : Fin (L + 3)) := findFirstDisagree n s b table (Ds kf)
          let accK := ((List.finRange (L + 3)).take k).any fun kf => hasR kf && (dis kf).isNone
          let cexK := (((List.finRange (L + 3)).take k).reverse.find? fun kf => hasR kf).bind dis
          let xDef : Fin (2 ^ n) := ⟨0, Nat.two_pow_pos n⟩
          let x := cexK.getD xDef
          Ea.wireVal tab accW = accK ∧
          (cexW.eval Ea tab).1 = cexK.isSome ∧
          (cexK.isSome = true → cexW.eval Ea tab = (true, natToBits n x.val, table x)) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨E, wFalse, ⟨wFalse, fun _ => wFalse, wFalse⟩, CEnv.Extends.refl E, by simp,
        hF, ⟨hF, fun _ => hF, hF⟩, fun tab _ hFv _ => ⟨by simp [hFv], by simp [SlotWires.eval, hFv],
          fun h => by simp at h⟩⟩
    | succ k ih =>
      intro hk
      obtain ⟨Ea, accW, cexW, hEa_ext, hEa_sz, hacc_lt, hcex_lt, hEa_val⟩ := ih (by omega)
      let kf : Fin (L + 3) := ⟨k, hk⟩
      have hUniqAll : ∀ (m : ℕ), m ≤ M →
          ∃ (Eb : CEnv (2 ^ n)) (okW : Fin M → ℕ) (DW : Fin M → List ℕ),
            Ea.Extends Eb ∧
            Eb.size ≤ Ea.size + m * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) ∧
            (∀ u : Fin M, u.val < m → okW u < 2 ^ n + Eb.size) ∧
            (∀ u : Fin M, u.val < m → (DW u).length = L ∧ ∀ w ∈ DW u, w < 2 ^ n + Eb.size) ∧
            ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
              E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
              let Y := List.ofFn fun t => (Yw t).eval E tab
              ∀ u : Fin M, u.val < m →
                Eb.wireVal tab (okW u) = isoUnique (run C_NP) n s b Y (mkRows L (rh kf u) kf) ∧
                (DW u).map (Eb.wireVal tab) = isoSearchMin (run C_NP) n s b Y (mkRows L (rh kf u) kf) := by
        intro m; induction m with
        | zero =>
          intro _
          exact ⟨Ea, (fun _ => 0), (fun _ => []), CEnv.Extends.refl Ea, by simp,
            fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
            fun _ _ _ _ _ h => absurd h (by omega)⟩
        | succ m ihm =>
          intro hm
          obtain ⟨Eb, ok1, D1, hEb_ext, hEb_sz, hok1_lt, hD1_lt, hEb_val⟩ := ihm (by omega)
          have hE_Eb : E.Extends Eb := hEa_ext.trans hEb_ext
          let um : Fin M := ⟨m, hm⟩
          obtain ⟨Ec, wU, wM, hEc_ext, hEc_sz, hwU_lt, hwM_len, hwM_lt, hEc_val⟩ :=
            exists_isoUnique Eb n s b T wFalse wTrue
              (lt_of_lt_of_le hF (by have := hE_Eb.size_le; omega))
              (lt_of_lt_of_le hT (by have := hE_Eb.size_le; omega))
              C_NP hC Yw (fun t => (Yw t).lt_extends hE_Eb (hYw t))
              (mkRows L (rh kf um) kf) (mkRows_length L _ _) (mkRows_mem_length L _ _)
          let ok2 : Fin M → ℕ := fun u => if u.val = m then wU else ok1 u
          let D2 : Fin M → List ℕ := fun u => if u.val = m then wM else D1 u
          refine ⟨Ec, ok2, D2, hEb_ext.trans hEc_ext, by dsimp only [L] at hEb_sz ⊢; nlinarith,
            ?_, ?_, fun tab htab hFv hTv u hu => ?_⟩
          · intro u hu; dsimp only [ok2]; split_ifs
            · exact hwU_lt
            · exact lt_of_lt_of_le (hok1_lt u (by omega)) (by have := hEc_ext.size_le; omega)
          · intro u hu; dsimp only [D2]; split_ifs
            · exact ⟨hwM_len, hwM_lt⟩
            · exact ⟨(hD1_lt u (by omega)).1, fun w hw => lt_of_lt_of_le ((hD1_lt u (by omega)).2 w hw)
                (by have := hEc_ext.size_le; omega)⟩
          · dsimp only [ok2, D2]
            by_cases hum : u.val = m
            · rw [if_pos hum, if_pos hum]
              have hueq : u = um := Fin.ext hum
              subst hueq
              have hFvB : Eb.wireVal tab wFalse = false := by rw [hE_Eb.wireVal_eq tab htab wFalse hF, hFv]
              have hTvB : Eb.wireVal tab wTrue = true := by rw [hE_Eb.wireVal_eq tab htab wTrue hT, hTv]
              have hYB : (List.ofFn fun t => (Yw t).eval Eb tab) = (List.ofFn fun t => (Yw t).eval E tab) := by
                congr 1; funext t; exact (Yw t).eval_extends hE_Eb (hYw t) tab htab
              have huv := hEc_val tab htab hFvB hTvB
              rw [hYB] at huv; exact huv
            · rw [if_neg hum, if_neg hum]
              obtain ⟨h1, h2⟩ := hEb_val tab htab hFv hTv u (by omega)
              refine ⟨by rw [hEc_ext.wireVal_eq tab htab _ (hok1_lt u (by omega))]; exact h1, ?_⟩
              have hmap : (D1 u).map (Ec.wireVal tab) = (D1 u).map (Eb.wireVal tab) := by
                apply List.map_congr_left; intro w hw; exact hEc_ext.wireVal_eq tab htab w ((hD1_lt u (by omega)).2 w hw)
              rw [hmap]; exact h2
      obtain ⟨Eb, okW, DW, hEb_ext, hEb_sz, hokW_lt, hDW_lt, hEb_val⟩ := hUniqAll M (le_refl M)
      have hE_Eb : E.Extends Eb := hEa_ext.trans hEb_ext
      obtain ⟨Ec, hasRW, DsW, hEc_ext, hEc_sz, hhasR_lt, hDsW_len, hDsW_lt, hEc_val⟩ :=
        exists_firstR Eb r M L wFalse wTrue
          (lt_of_lt_of_le hF (by have := hE_Eb.size_le; omega))
          (lt_of_lt_of_le hT (by have := hE_Eb.size_le; omega))
          okW (fun u => hokW_lt u u.isLt) DW (fun u => (hDW_lt u u.isLt).1) (fun u => (hDW_lt u u.isLt).2)
      have hE_Ec : E.Extends Ec := hE_Eb.trans hEc_ext
      obtain ⟨Ed, anyDisW, xW, yW, hEd_ext, hEd_sz, hany_lt, hxW_lt, hyW_lt, hEd_val⟩ :=
        exists_findFirstDisagree n s b r hb Ec wFalse wTrue
          (lt_of_lt_of_le hF (by have := hE_Ec.size_le; omega))
          (lt_of_lt_of_le hT (by have := hE_Ec.size_le; omega))
          DsW hDsW_len hDsW_lt
      have hEaEd : Ea.Extends Ed := hEb_ext.trans (hEc_ext.trans hEd_ext)
      have hhasR_d : hasRW < 2 ^ n + Ed.size := lt_of_lt_of_le hhasR_lt (by have := hEd_ext.size_le; omega)
      let pNotD := Ed.addNot anyDisW hany_lt
      have hNotD_ext : Ed.Extends pNotD.1 := addNot_ext Ed _ _
      have hhasR_1 : hasRW < 2 ^ n + pNotD.1.size := lt_of_lt_of_le hhasR_d (by have := hNotD_ext.size_le; omega)
      let pAccK := pNotD.1.addAnd hasRW pNotD.2 hhasR_1 (addNot_lt Ed _ _)
      have hAccK_ext : pNotD.1.Extends pAccK.1 := addAnd_ext pNotD.1 _ _ _ _
      have hacc_2 : accW < 2 ^ n + pAccK.1.size :=
        lt_of_lt_of_le hacc_lt (by have := (hEaEd.trans (hNotD_ext.trans hAccK_ext)).size_le; omega)
      let pAcc := pAccK.1.addOr accW pAccK.2 hacc_2 (addAnd_lt pNotD.1 _ _ _ _)
      have hAcc_ext : pAccK.1.Extends pAcc.1 := addOr_ext pAccK.1 _ _ _ _
      have hEdAcc : Ed.Extends pAcc.1 := hNotD_ext.trans (hAccK_ext.trans hAcc_ext)
      have hhasR_a : hasRW < 2 ^ n + pAcc.1.size := lt_of_lt_of_le hhasR_d (by have := hEdAcc.size_le; omega)
      have hany_a : anyDisW < 2 ^ n + pAcc.1.size := lt_of_lt_of_le hany_lt (by have := hEdAcc.size_le; omega)
      have hcexAct_a : cexW.act < 2 ^ n + pAcc.1.size :=
        lt_of_lt_of_le hcex_lt.1 (by have := (hEaEd.trans hEdAcc).size_le; omega)
      let pCexAct := pAcc.1.addMux hasRW anyDisW cexW.act hhasR_a hany_a hcexAct_a
      have hCexAct_ext : pAcc.1.Extends pCexAct.1 := pAcc.1.addMux_extends _ _ _ _ _ _
      have hhasR_b : hasRW < 2 ^ n + pCexAct.1.size := lt_of_lt_of_le hhasR_a (by have := hCexAct_ext.size_le; omega)
      have hyW_b : yW < 2 ^ n + pCexAct.1.size :=
        lt_of_lt_of_le hyW_lt (by have := (hEdAcc.trans hCexAct_ext).size_le; omega)
      have hcexY_b : cexW.y < 2 ^ n + pCexAct.1.size :=
        lt_of_lt_of_le hcex_lt.2.2 (by have := (hEaEd.trans (hEdAcc.trans hCexAct_ext)).size_le; omega)
      let pCexY := pCexAct.1.addMux hasRW yW cexW.y hhasR_b hyW_b hcexY_b
      have hCexY_ext : pCexAct.1.Extends pCexY.1 := pCexAct.1.addMux_extends _ _ _ _ _ _
      let Ee := pCexY.1
      have hEdEe : Ed.Extends Ee := hEdAcc.trans (hCexAct_ext.trans hCexY_ext)
      have hEaEe : Ea.Extends Ee := hEaEd.trans hEdEe
      have hMuxCexX : ∀ (j : ℕ), j ≤ n →
          ∃ (Ef : CEnv (2 ^ n)) (cx1 : Fin n → ℕ),
            Ee.Extends Ef ∧ Ef.size ≤ Ee.size + 3 * j ∧
            (∀ i : Fin n, cx1 i < 2 ^ n + Ef.size) ∧
            ∀ (tab : List Bool), tab.length = 2 ^ n →
              ∀ i : Fin n, Ef.wireVal tab (cx1 i) =
                if i.val < j then
                  (if Ec.wireVal tab hasRW then Ed.wireVal tab (xW i) else Ea.wireVal tab (cexW.x i))
                else Ea.wireVal tab (cexW.x i) := by
        intro j; induction j with
        | zero =>
          intro _
          exact ⟨Ee, cexW.x, CEnv.Extends.refl Ee, by simp,
            fun i => lt_of_lt_of_le (hcex_lt.2.1 i) (by have := hEaEe.size_le; omega),
            fun tab htab i => by simp [hEaEe.wireVal_eq tab htab _ (hcex_lt.2.1 i)]⟩
        | succ j ihj =>
          intro hj
          obtain ⟨Ef, cx1, hEf_ext, hEf_sz, hcx1_lt, hEf_val⟩ := ihj (by omega)
          have hhasR_f : hasRW < 2 ^ n + Ef.size :=
            lt_of_lt_of_le hhasR_lt (by have := (hEd_ext.trans (hEdEe.trans hEf_ext)).size_le; omega)
          have hxW_f : xW ⟨j, hj⟩ < 2 ^ n + Ef.size :=
            lt_of_lt_of_le (hxW_lt ⟨j, hj⟩) (by have := (hEdEe.trans hEf_ext).size_le; omega)
          let pM := Ef.addMux hasRW (xW ⟨j, hj⟩) (cx1 ⟨j, hj⟩) hhasR_f hxW_f (hcx1_lt ⟨j, hj⟩)
          have hpM_ext : Ef.Extends pM.1 := Ef.addMux_extends _ _ _ _ _ _
          let cx2 : Fin n → ℕ := fun i => if i.val = j then pM.2 else cx1 i
          refine ⟨pM.1, cx2, hEf_ext.trans hpM_ext, by dsimp only [pM]; rw [Ef.addMux_size]; omega,
            fun i => by
              dsimp only [cx2]; split_ifs
              · exact Ef.addMux_wire_lt _ _ _ _ _ _
              · exact lt_of_lt_of_le (hcx1_lt i) (by have := hpM_ext.size_le; omega),
            fun tab htab i => ?_⟩
          dsimp only [cx2]
          by_cases hij : i.val = j
          · rw [if_pos hij]
            have hieq : i = ⟨j, hj⟩ := Fin.ext hij
            subst hieq
            dsimp only [pM]
            rw [Ef.addMux_wireVal _ _ _ _ _ _ tab htab,
              (hEd_ext.trans (hEdEe.trans hEf_ext)).wireVal_eq tab htab _ hhasR_lt,
              (hEdEe.trans hEf_ext).wireVal_eq tab htab _ (hxW_lt ⟨j, hj⟩),
              hEf_val tab htab ⟨j, hj⟩]
            simp
          · rw [if_neg hij, hpM_ext.wireVal_eq tab htab _ (hcx1_lt i), hEf_val tab htab i]
            have hiff : (i.val < j + 1) ↔ i.val < j := by omega
            simp [hiff]
      obtain ⟨Efin, cexX', hEfin_ext, hEfin_sz, hcx'_lt, hEfin_val⟩ := hMuxCexX n (le_refl n)
      have hEaFin : Ea.Extends Efin := hEaEe.trans hEfin_ext
      let cexW' : SlotWires n := ⟨pCexAct.2, cexX', pCexY.2⟩
      refine ⟨Efin, pAcc.2, cexW', hEa_ext.trans hEaFin, ?_,
        lt_of_lt_ext (hCexAct_ext.trans (hCexY_ext.trans hEfin_ext)) (addOr_lt pAccK.1 _ _ _ _),
        ⟨lt_of_lt_ext (hCexY_ext.trans hEfin_ext) (pAcc.1.addMux_wire_lt _ _ _ _ _ _),
         hcx'_lt,
         lt_of_lt_ext hEfin_ext (pCexAct.1.addMux_wire_lt _ _ _ _ _ _)⟩,
        fun tab htab hFv hTv => ?_⟩
      · have h3 : pNotD.1.size = Ed.size + 1 := addNot_sz Ed _ _
        have h4 : pAccK.1.size = pNotD.1.size + 1 := addAnd_sz pNotD.1 _ _ _ _
        have h5 : pAcc.1.size = pAccK.1.size + 1 := addOr_sz pAccK.1 _ _ _ _
        have h6 : pCexAct.1.size = pAcc.1.size + 3 := pAcc.1.addMux_size _ _ _ _ _ _
        have h7 : Ee.size = pCexAct.1.size + 3 := pCexAct.1.addMux_size _ _ _ _ _ _
        have hstep_sz : Efin.size ≤ Ea.size + levelBound := by
          dsimp only [levelBound, L] at hEb_sz hEc_sz hEd_sz ⊢
          omega
        have hmul_sz : (k + 1) * levelBound = k * levelBound + levelBound := by ring
        omega
      · let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        let Y := List.ofFn fun t => (Yw t).eval E tab
        let oks (k' : Fin (L + 3)) :=
          (List.finRange M).filter fun u => isoUnique (run C_NP) n s b Y (mkRows L (rh k' u) k')
        let hasR (k' : Fin (L + 3)) : Bool := decide (r ≤ (oks k').length)
        let Ds (k' : Fin (L + 3)) :=
          ((oks k').take r).map fun u => isoSearchMin (run C_NP) n s b Y (mkRows L (rh k' u) k')
        let dis (k' : Fin (L + 3)) := findFirstDisagree n s b table (Ds k')
        have hFvB : Eb.wireVal tab wFalse = false := by rw [hE_Eb.wireVal_eq tab htab wFalse hF, hFv]
        have hTvB : Eb.wireVal tab wTrue = true := by rw [hE_Eb.wireVal_eq tab htab wTrue hT, hTv]
        have hFvC : Ec.wireVal tab wFalse = false := by rw [hE_Ec.wireVal_eq tab htab wFalse hF, hFv]
        have hTvC : Ec.wireVal tab wTrue = true := by rw [hE_Ec.wireVal_eq tab htab wTrue hT, hTv]
        obtain ⟨hhasR_eq, hDs_eq⟩ := hEc_val tab htab hFvB hTvB
        have hoks_eq : ((List.finRange M).filter fun u => Eb.wireVal tab (okW u)) = oks kf := by
          apply List.filter_congr; intro u _
          exact (hEb_val tab htab hFv hTv u u.isLt).1
        rw [hoks_eq] at hhasR_eq hDs_eq
        have hhasR_eq' : Ec.wireVal tab hasRW = hasR kf := hhasR_eq
        obtain ⟨hany_eq, hxy_eq⟩ := hEd_val tab htab hFvC hTvC
        have hDs_list_eq : hasR kf = true →
            ((List.finRange r).map fun j => (DsW j).map (Ec.wireVal tab)) = Ds kf := by
          intro hhr
          have hlen_r : ((oks kf).take r).length = r := by
            simp only [List.length_take]
            have : r ≤ (oks kf).length := by simpa [hasR] using hhr
            omega
          apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, Ds, hlen_r])
          intro j hj _
          have hjr : j < r := by simpa using hj
          have h1 := hDs_eq ⟨j, hjr⟩ (by omega)
          have h2 := (hEb_val tab htab hFv hTv ((oks kf).take r)[j] (Fin.isLt _)).2
          simp only [List.getElem_map, List.getElem_finRange, Ds]
          exact h1.trans h2
        obtain ⟨hprev_acc, hprev_act, hprev_cex⟩ := hEa_val tab htab hFv hTv
        have htake_k : (List.finRange (L + 3)).take (k + 1) = (List.finRange (L + 3)).take k ++ [kf] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [kf]
        have hacc_fin : Efin.wireVal tab pAcc.2 =
            (Ea.wireVal tab accW || (Ec.wireVal tab hasRW && !Ed.wireVal tab anyDisW)) := by
          rw [(hCexAct_ext.trans (hCexY_ext.trans hEfin_ext)).wireVal_eq tab htab _ (addOr_lt pAccK.1 _ _ _ _)]
          dsimp only [pAcc]; rw [addOr_val pAccK.1 _ _ _ _ tab htab,
            (hEaEd.trans (hNotD_ext.trans hAccK_ext)).wireVal_eq tab htab _ hacc_lt]
          dsimp only [pAccK]; rw [addAnd_val pNotD.1 _ _ _ _ tab htab,
            (hEd_ext.trans hNotD_ext).wireVal_eq tab htab _ hhasR_lt]
          dsimp only [pNotD]; rw [addNot_val Ed _ _ tab htab]
        have hact_fin : (cexW'.eval Efin tab).1 =
            if Ec.wireVal tab hasRW then Ed.wireVal tab anyDisW else (cexW.eval Ea tab).1 := by
          dsimp only [cexW', SlotWires.eval]
          rw [(hCexY_ext.trans hEfin_ext).wireVal_eq tab htab _ (pAcc.1.addMux_wire_lt _ _ _ _ _ _)]
          dsimp only [pCexAct]; rw [pAcc.1.addMux_wireVal _ _ _ _ _ _ tab htab,
            (hEd_ext.trans hEdAcc).wireVal_eq tab htab _ hhasR_lt,
            hEdAcc.wireVal_eq tab htab _ hany_lt,
            (hEaEd.trans hEdAcc).wireVal_eq tab htab _ hcex_lt.1]
        have hrev_find : (((List.finRange (L + 3)).take (k + 1)).reverse.find? hasR) =
            if hasR kf then some kf else (((List.finRange (L + 3)).take k).reverse.find? hasR) := by
          rw [htake_k, List.reverse_append]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.find?_cons]
          cases hasR kf <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hacc_fin, hprev_acc, hhasR_eq', htake_k, List.any_append]
          simp only [List.any_cons, List.any_nil, Bool.or_false]
          change ((((List.finRange (L + 3)).take k).any fun kf => hasR kf && (dis kf).isNone) ||
              (hasR kf && !Ed.wireVal tab anyDisW)) =
            ((((List.finRange (L + 3)).take k).any fun kf => hasR kf && (dis kf).isNone) ||
              (hasR kf && (dis kf).isNone))
          cases hhr : hasR kf
          · simp
          · simp only [Bool.true_and, hany_eq, hDs_list_eq hhr]
            dsimp only [dis]
            cases findFirstDisagree n s b table (Ds kf) <;> simp
        · rw [hact_fin, hprev_act, hhasR_eq', hrev_find]
          change (if hasR kf = true then Ed.wireVal tab anyDisW
              else ((((List.finRange (L + 3)).take k).reverse.find? hasR).bind dis).isSome) =
            ((if hasR kf = true then some kf else ((List.finRange (L + 3)).take k).reverse.find? hasR).bind dis).isSome
          cases hhr : hasR kf
          · simp
          · simp only [↓reduceIte, Option.bind_some, hany_eq, hDs_list_eq hhr]
            rfl
        · intro hsome
          change ((((List.finRange (L + 3)).take (k + 1)).reverse.find? hasR).bind dis).isSome = true at hsome
          rw [hrev_find] at hsome
          change cexW'.eval Efin tab = (true, natToBits n ((((List.finRange (L + 3)).take (k + 1)).reverse.find? hasR).bind dis |>.getD ⟨0, Nat.two_pow_pos n⟩).val,
            table ((((List.finRange (L + 3)).take (k + 1)).reverse.find? hasR).bind dis |>.getD ⟨0, Nat.two_pow_pos n⟩))
          rw [hrev_find]
          cases hhr : hasR kf
          · simp only [hhr, Bool.false_eq_true, ↓reduceIte] at hsome ⊢
            have hprev_eq := hprev_cex hsome
            have hact_eq : (cexW'.eval Efin tab).1 = (cexW.eval Ea tab).1 := by
              rw [hact_fin, hhasR_eq', hhr]; rfl
            have hx_eq : (cexW'.eval Efin tab).2.1 = (cexW.eval Ea tab).2.1 := by
              dsimp only [cexW', SlotWires.eval]; congr 1; funext i
              rw [hEfin_val tab htab i, if_pos i.isLt, hhasR_eq', hhr]; rfl
            have hy_eq : (cexW'.eval Efin tab).2.2 = (cexW.eval Ea tab).2.2 := by
              dsimp only [cexW', SlotWires.eval]
              rw [hEfin_ext.wireVal_eq tab htab _ (pCexAct.1.addMux_wire_lt _ _ _ _ _ _)]
              rw [pCexAct.1.addMux_wireVal _ _ _ _ _ _ tab htab,
                (hEd_ext.trans (hEdAcc.trans hCexAct_ext)).wireVal_eq tab htab _ hhasR_lt,
                hhasR_eq', hhr]
              exact (hEaEd.trans (hEdAcc.trans hCexAct_ext)).wireVal_eq tab htab _ hcex_lt.2.2
            exact (Prod.ext hact_eq (Prod.ext hx_eq hy_eq)).trans hprev_eq
          · simp only [hhr, ↓reduceIte, Option.bind_some] at hsome ⊢
            cases hdk : dis kf with
            | none => simp [hdk] at hsome
            | some x0 =>
              have hxy0 := hxy_eq x0 (by rwa [hDs_list_eq hhr])
              have hact_eq : (cexW'.eval Efin tab).1 = true := by
                rw [hact_fin, hhasR_eq', hhr]; dsimp only [dis, table] at hdk; simp [hany_eq, hDs_list_eq hhr, hdk]
              have hx_eq : (cexW'.eval Efin tab).2.1 = natToBits n x0.val := by
                dsimp only [cexW', SlotWires.eval]
                rw [← hxy0.1]
                apply List.ext_getElem (by simp)
                intro i hi _
                have hi' : i < n := by simpa using hi
                simp only [List.getElem_ofFn]
                rw [hEfin_val tab htab ⟨i, hi'⟩, if_pos hi', hhasR_eq', hhr]; rfl
              have hy_eq : (cexW'.eval Efin tab).2.2 = table x0 := by
                dsimp only [cexW', SlotWires.eval]
                rw [hEfin_ext.wireVal_eq tab htab _ (pCexAct.1.addMux_wire_lt _ _ _ _ _ _)]
                rw [pCexAct.1.addMux_wireVal _ _ _ _ _ _ tab htab,
                  (hEd_ext.trans (hEdAcc.trans hCexAct_ext)).wireVal_eq tab htab _ hhasR_lt,
                  hhasR_eq', hhr]
                rw [(hEdAcc.trans hCexAct_ext).wireVal_eq tab htab _ hyW_lt]
                exact hxy0.2
              simp [hdk, Prod.ext_iff, hact_eq, hx_eq, hy_eq]
  obtain ⟨Efin, accW, cexW, hExt, hSz, hacc_lt, hcex_lt, hVal⟩ := hbuild (L + 3) (le_refl _)
  refine ⟨Efin, accW, cexW, hExt, hSz, hacc_lt, hcex_lt, fun tab htab hFv hTv => ?_⟩
  have htake : (List.finRange (L + 3)).take (L + 3) = List.finRange (L + 3) :=
    List.take_of_length_le (by simp)
  simpa [algRound, htake] using hVal tab htab hFv hTv

/-- Build one `T`-round copy `algEval L_iso n s b r M T table H` in `CEnv (2^n)`. -/
lemma exists_algCopy (n s b r M T : ℕ) (hb : n + s ≤ 2 ^ b) (E : CEnv (2 ^ n))
    (wFalse wTrue : ℕ) (hF : wFalse < 2 ^ n + E.size) (hT : wTrue < 2 ^ n + E.size)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b T) C_NP)
    (hC_eq : ∀ x : List Bool, x.length = isoInputLen n s b T → run C_NP x = L_iso x)
    (H : Fin T → RoundHash (encLen s b) M) :
    ∃ (E' : CEnv (2 ^ n)) (outW : ℕ),
      E.Extends E' ∧
      E'.size ≤ E.size + T * ((encLen s b + 3) *
        (M * ((2 * encLen s b + 1) * (C_NP.1.length + 1) + 2 * encLen s b + 2) +
         M * (r * (3 * encLen s b + 1) + 3 * (r + 1) + 2) +
         2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
           3 * r * ((r + 1) / 2) + 3 * n + 10) +
         (3 * n + 10)) + 1) ∧
      outW < 2 ^ n + E'.size ∧
      ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
        E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
        let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        E'.wireVal tab outW = algEval L_iso n s b r M T table H := by
  let L := encLen s b
  let roundBound := (L + 3) *
    (M * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) +
     M * (r * (3 * L + 1) + 3 * (r + 1) + 2) +
     2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
       3 * r * ((r + 1) / 2) + 3 * n + 10) +
     (3 * n + 10)) + 1
  let YEquiv (Y1 Y2 : List (Bool × List Bool × Bool)) : Prop :=
    ∃ (h1 : Y1.length = T) (h2 : Y2.length = T),
      ∀ (t : ℕ) (ht : t < T),
        let s1 := Y1[t]'(by omega)
        let s2 := Y2[t]'(by omega)
        s1.1 = s2.1 ∧ s1.2.1.length = n ∧ s2.2.1.length = n ∧ (s1.1 = true → s1 = s2)
  have hO_eq : ∀ (Y1 Y2 : List (Bool × List Bool × Bool)), YEquiv Y1 Y2 →
      ∀ (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = L + 2)
        (hRx : ∀ row ∈ rows, row.2.1.length = L)
        (pref : List (Bool × Bool)) (hPlen : pref.length = L),
        run C_NP (encIsoInput n s b Y1 rows pref) = L_iso (encIsoInput n s b Y2 rows pref) := by
    intro Y1 Y2 ⟨hY1l, hY2l, hYe⟩ rows hRlen hRx pref hPlen
    have h1x : ∀ sl ∈ Y1, sl.2.1.length = n := by
      intro sl hsl; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hsl; exact (hYe t (by omega)).2.1
    have h2x : ∀ sl ∈ Y2, sl.2.1.length = n := by
      intro sl hsl; obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hsl; exact (hYe t (by omega)).2.2.1
    rw [hC_eq _ (encIsoInput_length n s b T Y1 hY1l h1x rows hRlen hRx pref hPlen)]
    unfold L_iso
    rw [parseIsoInput_enc n s b Y1 h1x rows hRx pref, parseIsoInput_enc n s b Y2 h2x rows hRx pref]
    have hchk : ∀ D : List Bool, isoCheck n s b Y1 rows pref D = isoCheck n s b Y2 rows pref D := by
      intro D; unfold isoCheck
      have hYall :
          (Y1.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) =
          (Y2.all fun slot => !slot.1 || (decide (slot.2.1.length = n) && (run (decodeCircuit s b D) slot.2.1 == slot.2.2))) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro H sl hsl
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hsl
          have ht' : t < T := by omega
          obtain ⟨hact, _, _, heq⟩ := hYe t ht'
          cases h2a : (Y2[t]'ht).1
          · simp
          · have h1a : (Y1[t]'(by omega)).1 = true := by rw [hact, h2a]
            have hst : Y2[t]'ht = Y1[t]'(by omega) := (heq h1a).symm
            rw [hst]
            have hH := H (Y1[t]'(by omega)) (List.getElem_mem (by omega))
            rw [h1a] at hH; exact hH
        · intro H sl hsl
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hsl
          have ht' : t < T := by omega
          obtain ⟨hact, _, _, heq⟩ := hYe t ht'
          cases h1a : (Y1[t]'ht).1
          · simp
          · have h2a : (Y2[t]'(by omega)).1 = true := by rw [← hact, h1a]
            have hst : Y1[t]'ht = Y2[t]'(by omega) := heq h1a
            rw [hst]
            have hH := H (Y2[t]'(by omega)) (List.getElem_mem (by omega))
            rw [h2a] at hH; exact hH
      rw [hYall]
    simp [hchk]
  have halgRound_eq : ∀ (table : Fin (2 ^ n) → Bool) (Y1 Y2 : List (Bool × List Bool × Bool)),
      YEquiv Y1 Y2 → ∀ rh : RoundHash L M,
      algRound (run C_NP) n s b r M table Y1 rh = algRound L_iso n s b r M table Y2 rh := by
    intro table Y1 Y2 hYe rh
    have haux : ∀ (rows : List (Bool × List Bool × Bool)) (hRlen : rows.length = L + 2)
        (hRx : ∀ row ∈ rows, row.2.1.length = L) (pt : Bool) (m : ℕ) (p : List Bool),
        isoSearchAux (run C_NP) n s b Y1 rows pt m p = isoSearchAux L_iso n s b Y2 rows pt m p := by
      intro rows hRlen hRx pt m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro p; simp only [isoSearchAux]
        rw [hO_eq Y1 Y2 hYe rows hRlen hRx (mkPref L (p ++ [pt])) (mkPref_length L _)]
        exact ih _
    have huniq : ∀ (k : Fin (L + 3)) (u : Fin M),
        isoUnique (run C_NP) n s b Y1 (mkRows L (rh k u) k) =
        isoUnique L_iso n s b Y2 (mkRows L (rh k u) k) := by
      intro k u
      unfold isoUnique isoExists isoSearchMin isoSearchMax
      rw [hO_eq Y1 Y2 hYe _ (mkRows_length L _ _) (mkRows_mem_length L _ _) _ (mkPref_length L _),
        haux _ (mkRows_length L _ _) (mkRows_mem_length L _ _) false L [],
        haux _ (mkRows_length L _ _) (mkRows_mem_length L _ _) true L []]
    have hmin : ∀ (k : Fin (L + 3)) (u : Fin M),
        isoSearchMin (run C_NP) n s b Y1 (mkRows L (rh k u) k) =
        isoSearchMin L_iso n s b Y2 (mkRows L (rh k u) k) := by
      intro k u; exact haux _ (mkRows_length L _ _) (mkRows_mem_length L _ _) false L []
    dsimp only [L] at huniq hmin
    unfold algRound
    simp only [huniq, hmin]
  have hbuild : ∀ (m : ℕ) (hm : m ≤ T),
      ∃ (Ea : CEnv (2 ^ n)) (foundW : ℕ) (Yw : Fin T → SlotWires n),
        E.Extends Ea ∧
        Ea.size ≤ E.size + m * roundBound ∧
        foundW < 2 ^ n + Ea.size ∧
        (∀ t : Fin T, (Yw t).lt Ea) ∧
        ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
          E.wireVal tab wFalse = false → E.wireVal tab wTrue = true →
          let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
          let st := algRunPrefix L_iso n s b r M T table H m hm
          Ea.wireVal tab foundW = st.1 ∧
          YEquiv (List.ofFn fun t => (Yw t).eval Ea tab) st.2 := by
    intro m; induction m with
    | zero =>
      intro _
      let initW : Fin T → SlotWires n := fun _ => ⟨wFalse, fun _ => wFalse, wFalse⟩
      refine ⟨E, wFalse, initW, CEnv.Extends.refl E, by simp, hF,
        fun _ => ⟨hF, fun _ => hF, hF⟩, fun tab _ hFv _ => ⟨by simp [algRunPrefix, hFv], ?_⟩⟩
      refine ⟨by simp, initY_length n T, fun t ht => ?_⟩
      simp only [algRunPrefix, initY, List.getElem_ofFn, List.getElem_replicate, initW, SlotWires.eval, hFv,
        List.length_ofFn, List.length_replicate, true_and]
      exact fun h => absurd h Bool.false_ne_true
    | succ m ih =>
      intro hm
      obtain ⟨Ea, foundW, Yw, hEa_ext, hEa_sz, hfound_lt, hYw_lt, hEa_val⟩ := ih (by omega)
      obtain ⟨Eb, accW, cexW, hEb_ext, hEb_sz, hacc_lt, hcex_lt, hEb_val⟩ :=
        exists_algRound n s b r M T hb Ea wFalse wTrue
          (lt_of_lt_of_le hF (by have := hEa_ext.size_le; omega))
          (lt_of_lt_of_le hT (by have := hEa_ext.size_le; omega))
          C_NP hC Yw hYw_lt (H ⟨m, hm⟩)
      have hfound_b : foundW < 2 ^ n + Eb.size := lt_of_lt_of_le hfound_lt (by have := hEb_ext.size_le; omega)
      let pOr := Eb.addOr foundW accW hfound_b hacc_lt
      let Ec := pOr.1; let foundW' := pOr.2
      have hEc_ext : Eb.Extends Ec := addOr_ext Eb _ _ _ _
      have hEaEc : Ea.Extends Ec := hEb_ext.trans hEc_ext
      let Yw' : Fin T → SlotWires n := fun t => if t.val = m then cexW else Yw t
      refine ⟨Ec, foundW', Yw', hEa_ext.trans hEaEc,
        by have h2 : Ec.size = Eb.size + 1 := addOr_sz Eb _ _ _ _
           have hstep : Ec.size ≤ Ea.size + roundBound := by dsimp only [roundBound, L] at hEb_sz ⊢; omega
           have hmul : (m + 1) * roundBound = m * roundBound + roundBound := by ring
           omega,
        addOr_lt Eb _ _ _ _, ?_, fun tab htab hFv hTv => ?_⟩
      · intro t; dsimp only [Yw']; split_ifs
        · exact cexW.lt_extends hEc_ext hcex_lt
        · exact (Yw t).lt_extends hEaEc (hYw_lt t)
      · have hFvA : Ea.wireVal tab wFalse = false := by rw [hEa_ext.wireVal_eq tab htab wFalse hF, hFv]
        have hTvA : Ea.wireVal tab wTrue = true := by rw [hEa_ext.wireVal_eq tab htab wTrue hT, hTv]
        obtain ⟨hprev_f, hprev_Y⟩ := hEa_val tab htab hFv hTv
        obtain ⟨hacc_v, hcex_act, hcex_eq⟩ := hEb_val tab htab hFvA hTvA
        let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        have hreq := halgRound_eq table (List.ofFn fun t => (Yw t).eval Ea tab)
          (algRunPrefix L_iso n s b r M T table H m (by omega)).2 hprev_Y (H ⟨m, hm⟩)
        rw [hreq] at hacc_v hcex_act hcex_eq
        refine ⟨?_, ?_⟩
        · dsimp only [algRunPrefix, algStep, Ec, foundW', pOr]
          rw [addOr_val Eb _ _ _ _ tab htab, hEb_ext.wireVal_eq tab htab _ hfound_lt, hprev_f, hacc_v]
        · rcases hprev_Y with ⟨_, hY2l, hYe⟩
          refine ⟨by simp, by dsimp only [algRunPrefix, algStep]; rw [List.length_set]; exact hY2l, fun t ht => ?_⟩
          by_cases htm : t = m
          · subst htm
            simp only [algRunPrefix, algStep, List.getElem_ofFn, List.getElem_set_self, Yw', ↓reduceIte]
            have hcex_ec : cexW.eval Ec tab = cexW.eval Eb tab := cexW.eval_extends hEc_ext hcex_lt tab htab
            rw [hcex_ec]
            refine ⟨hcex_act, by simp [SlotWires.eval], natToBits_length n _, fun hact => ?_⟩
            rw [hcex_act] at hact
            rw [hact]; exact hcex_eq hact
          · simp only [algRunPrefix, algStep, List.getElem_ofFn, List.getElem_set_ne (Ne.symm htm), Yw', if_neg htm]
            have hy_ec : (Yw ⟨t, ht⟩).eval Ec tab = (Yw ⟨t, ht⟩).eval Ea tab :=
              (Yw ⟨t, ht⟩).eval_extends hEaEc (hYw_lt ⟨t, ht⟩) tab htab
            rw [hy_ec]
            simpa using hYe t ht
  obtain ⟨Efin, fw, _, hExt, hSz, hfw, _, hVal⟩ := hbuild T (le_refl T)
  exact ⟨Efin, fw, hExt, hSz, hfw, fun tab htab hFv hTv => (hVal tab htab hFv hTv).1⟩

/-- Build the full `K = 2 * L` parallel-OR solver circuit in `CEnv (2^n)`! -/
lemma exists_algCircuit (n s b : ℕ) (hb : n + s ≤ 2 ^ b)
    (C_NP : Circuit) (hC : valid (isoInputLen n s b (32 * encLen s b)) C_NP)
    (hC_eq : ∀ x : List Bool, x.length = isoInputLen n s b (32 * encLen s b) → run C_NP x = L_iso x)
    (Hs : Fin (2 * encLen s b) → Fin (32 * encLen s b) → RoundHash (encLen s b) (256 * n)) :
    ∃ c : Circuit,
      valid (2 ^ n) c ∧
      c.1.length ≤ 2 + (2 * encLen s b) * ((32 * encLen s b) * ((encLen s b + 3) *
        ((256 * n) * ((2 * encLen s b + 1) * (C_NP.1.length + 1) + 2 * encLen s b + 2) +
         (256 * n) * ((3 * n) * (3 * encLen s b + 1) + 3 * (3 * n + 1) + 2) +
         2 ^ n * ((3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
           3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) +
         (3 * n + 10)) + 1) + 1) ∧
      ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
        let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
        run c tab = decide (∃ j : Fin (2 * encLen s b),
          algEval L_iso n s b (3 * n) (256 * n) (32 * encLen s b) table (Hs j) = true) := by
  let L := encLen s b
  let T := 32 * L
  let K := 2 * L
  let r := 3 * n
  let M := 256 * n
  let copyBound := T * ((L + 3) *
    (M * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) +
     M * (r * (3 * L + 1) + 3 * (r + 1) + 2) +
     2 ^ n * (r * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
       3 * r * ((r + 1) / 2) + 3 * n + 10) +
     (3 * n + 10)) + 1) + 1
  have h2n_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  let E0 := CEnv.empty (2 ^ n)
  let pF := E0.addConst h2n_pos false
  let E1 := pF.1; let wFalse := pF.2
  let pT := E1.addConst h2n_pos true
  let E2 := pT.1; let wTrue := pT.2
  have hE2_sz : E2.size = 2 := by
    dsimp only [E2, E1, E0, pT, pF]
    rw [CEnv.addConst_size, CEnv.addConst_size]; rfl
  have hF2 : wFalse < 2 ^ n + E2.size :=
    lt_of_lt_ext (E1.addConst_extends h2n_pos true) (E0.addConst_wire_lt h2n_pos false)
  have hT2 : wTrue < 2 ^ n + E2.size := E1.addConst_wire_lt h2n_pos true
  have hbuild : ∀ (k : ℕ), k ≤ K →
      ∃ (Ea : CEnv (2 ^ n)) (accW : ℕ),
        E2.Extends Ea ∧
        Ea.size ≤ E2.size + k * copyBound ∧
        accW < 2 ^ n + Ea.size ∧
        ∀ (tab : List Bool) (htab : tab.length = 2 ^ n),
          let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
          Ea.wireVal tab accW = decide (∃ j : Fin K, j.val < k ∧
            algEval L_iso n s b r M T table (Hs j) = true) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨E2, wFalse, CEnv.Extends.refl E2, by simp, hF2, fun tab htab => ?_⟩
      rw [(E1.addConst_extends h2n_pos true).wireVal_eq tab htab wFalse (E0.addConst_wire_lt h2n_pos false),
        E0.addConst_wireVal h2n_pos false tab htab]
      simp
    | succ k ih =>
      intro hk
      obtain ⟨Ea, accW, hEa_ext, hEa_sz, hacc_lt, hEa_val⟩ := ih (by omega)
      obtain ⟨Eb, copyW, hEb_ext, hEb_sz, hcopy_lt, hEb_val⟩ :=
        exists_algCopy n s b r M T hb Ea wFalse wTrue
          (lt_of_lt_of_le hF2 (by have := hEa_ext.size_le; omega))
          (lt_of_lt_of_le hT2 (by have := hEa_ext.size_le; omega))
          C_NP hC hC_eq (Hs ⟨k, hk⟩)
      have hacc_b : accW < 2 ^ n + Eb.size := lt_of_lt_of_le hacc_lt (by have := hEb_ext.size_le; omega)
      let pOr := Eb.addOr accW copyW hacc_b hcopy_lt
      refine ⟨pOr.1, pOr.2, hEa_ext.trans (hEb_ext.trans (addOr_ext Eb _ _ _ _)),
        by have h2 : pOr.1.size = Eb.size + 1 := addOr_sz Eb _ _ _ _
           have hstep : pOr.1.size ≤ Ea.size + copyBound := by
             dsimp only [copyBound, L, T, r, M] at hEb_sz ⊢; omega
           have hmul : (k + 1) * copyBound = k * copyBound + copyBound := by ring
           omega,
        addOr_lt Eb _ _ _ _, fun tab htab => ?_⟩
      have hFv2 : E2.wireVal tab wFalse = false := by
        rw [(E1.addConst_extends h2n_pos true).wireVal_eq tab htab wFalse (E0.addConst_wire_lt h2n_pos false),
          E0.addConst_wireVal h2n_pos false tab htab]
      have hTv2 : E2.wireVal tab wTrue = true := E1.addConst_wireVal h2n_pos true tab htab
      have hFvA : Ea.wireVal tab wFalse = false := by rw [hEa_ext.wireVal_eq tab htab wFalse hF2, hFv2]
      have hTvA : Ea.wireVal tab wTrue = true := by rw [hEa_ext.wireVal_eq tab htab wTrue hT2, hTv2]
      dsimp only [pOr]
      rw [addOr_val Eb _ _ _ _ tab htab, hEb_ext.wireVal_eq tab htab _ hacc_lt, hEa_val tab htab,
        hEb_val tab htab hFvA hTvA]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj, hje⟩ | hk_t)
        · exact ⟨j, by omega, hje⟩
        · exact ⟨⟨k, hk⟩, by dsimp; omega, hk_t⟩
      · rintro ⟨j, hj, hje⟩
        by_cases hjk : j.val = k
        · right; have : j = ⟨k, hk⟩ := Fin.ext hjk; subst this; exact hje
        · left; exact ⟨j, by omega, hje⟩
  obtain ⟨Efin, outW, _, hSz, hout_lt, hVal⟩ := hbuild K (le_refl K)
  refine ⟨Efin.toCircuit outW, Efin.toCircuit_valid outW hout_lt, ?_, fun tab htab => ?_⟩
  · change Efin.size ≤ _
    rw [hE2_sz] at hSz
    exact hSz
  · rw [Efin.run_toCircuit outW tab, hVal tab htab]
    congr 1; exact propext ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨j, h⟩ => ⟨j, j.isLt, h⟩⟩

/- ## Pure-`ℕ` Exponential-Beats-Polynomial Helper & Final Magnification Theorem -/

lemma exists_pow_ge_mul (D : ℕ) : ∃ u₀ : ℕ, 2 ≤ u₀ ∧ ∀ u ≥ u₀, D * (u + 1) ≤ 2 ^ u := by
  let B := max D 3
  refine ⟨4 * B, by omega, fun u hu => ?_⟩
  suffices h : B * (u + 1) ≤ 2 ^ u from le_trans (Nat.mul_le_mul_right (u + 1) (le_max_left D 3)) h
  induction u, hu using Nat.le_induction with
  | base =>
    have hB : B ≤ 2 ^ B := le_of_lt (Nat.lt_two_pow_self)
    have h3 : 3 ≤ B := le_max_right D 3
    have h4 : B ^ 4 ≤ 2 ^ (4 * B) := by
      rw [mul_comm 4 B, pow_mul]
      exact Nat.pow_le_pow_left hB 4
    have hpoly : B * (4 * B + 1) ≤ B ^ 4 := by
      have h1 : B ^ 4 = B * (B * B * B) := by ring
      have h9 : 5 ≤ B * B := le_trans (by norm_num : 5 ≤ 3 * 3) (Nat.mul_le_mul h3 h3)
      have h5B : 5 * B ≤ B * B * B := Nat.mul_le_mul_right B h9
      have h2 : 4 * B + 1 ≤ B * B * B := by omega
      rw [h1]; exact Nat.mul_le_mul_left B h2
    exact le_trans hpoly h4
  | succ k hk ih =>
    rw [pow_succ]
    have h1 : B * (k + 1 + 1) ≤ 2 * (B * (k + 1)) := by
      have : k + 1 + 1 ≤ 2 * (k + 1) := by omega
      calc B * (k + 1 + 1) ≤ B * (2 * (k + 1)) := Nat.mul_le_mul_left B this
        _ = 2 * (B * (k + 1)) := by ring
    omega

lemma exists_pow_ge_poly (C k : ℕ) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, C * (m + 1) ^ k ≤ 2 ^ m := by
  let p := k + 1
  obtain ⟨u₀, hu₀, hlin⟩ := exists_pow_ge_mul ((C + 1) * p)
  refine ⟨p * u₀, Nat.mul_pos (by omega) (by omega), fun m hm => ?_⟩
  let u := m / p
  have hu : u₀ ≤ u := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [mul_comm]; exact hm)
  have hm_le : m + 1 ≤ p * (u + 1) := by
    have h1 := Nat.div_add_mod m p
    have h2 := Nat.mod_lt m (by omega : 0 < p)
    have h3 : p * (u + 1) = p * u + p := by ring
    dsimp only [u] at h3 ⊢
    omega
  have hbase : (C + 1) * (m + 1) ≤ 2 ^ u := by
    calc (C + 1) * (m + 1)
        ≤ (C + 1) * (p * (u + 1)) := Nat.mul_le_mul_left _ hm_le
      _ = ((C + 1) * p) * (u + 1) := by ring
      _ ≤ 2 ^ u := hlin u hu
  have hpu : p * u ≤ m := Nat.mul_div_le m p
  have hpow : ((C + 1) * (m + 1)) ^ p ≤ 2 ^ m := by
    calc ((C + 1) * (m + 1)) ^ p
        ≤ (2 ^ u) ^ p := Nat.pow_le_pow_left hbase p
      _ = 2 ^ (u * p) := (pow_mul 2 u p).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by rw [mul_comm]; exact hpu)
  have hle_p : C * (m + 1) ^ k ≤ ((C + 1) * (m + 1)) ^ p := by
    rw [mul_pow]
    have h1 : C ≤ (C + 1) ^ p := le_trans (Nat.le_succ C) (Nat.le_self_pow (by omega : p ≠ 0) (C + 1))
    have h2 : (m + 1) ^ k ≤ (m + 1) ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul h1 h2
  exact le_trans hle_p hpow

/-- **Oliveira–Pich–Santhanam (2021) Theorem 1.4 (`OMA.R_ComplexityTheory_P_ne_NP_R3.H2`)**,
    given `L_iso ∈ ComplexityTheory.NP` (proved in `Part3A.lean`)! -/
theorem ops_magnification_from_L_iso_in_NP
    (hL_iso_NP : L_iso ∈ ComplexityTheory.NP) :
    OMA.R_ComplexityTheory_P_ne_NP_R3.H2 := by
  intro hNP_poly
  obtain ⟨A, d, hC_NP_all⟩ := hNP_poly L_iso hL_iso_NP
  let q₀ : ℕ := max 20 (10 * (5 * d + 20))
  refine ⟨q₀, by omega, fun q hq => ?_⟩
  obtain ⟨m1, _, hm1⟩ := exists_pow_ge_poly (100 * (q + 1) ^ 2) 4
  obtain ⟨m2, _, hm2⟩ := exists_pow_ge_poly (A + 1000 * (q + 1) ^ 3) 6
  let m₀ : ℕ := max (max 12 m1) m2
  refine ⟨m₀, by omega, fun m hm => ?_⟩
  let n := q * m
  have hm12 : 12 ≤ m := by omega
  have hq20 : 20 ≤ q := by omega
  have hn_pos : 1 ≤ n := Nat.mul_pos (by omega) (by omega)
  have hm_poly1 : 100 * (q + 1) ^ 2 * (m + 1) ^ 4 ≤ 2 ^ m := hm1 m (by omega)
  have hm_poly2 : (A + 1000 * (q + 1) ^ 3) * (m + 1) ^ 6 ≤ 2 ^ m := hm2 m (by omega)
  have hq2_ge1 : 1 ≤ (q + 1) ^ 2 := Nat.one_le_pow 2 (q + 1) (by omega)
  have hq3_ge1 : 1 ≤ (q + 1) ^ 3 := Nat.one_le_pow 3 (q + 1) (by omega)
  have hm4_ge1 : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow 4 (m + 1) (by omega)
  have hm6_ge1 : 1 ≤ (m + 1) ^ 6 := Nat.one_le_pow 6 (m + 1) (by omega)
  have hn_le_qm : n ≤ (q + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hqm_le : (q + 1) * (m + 1) ≤ (q + 1) ^ 2 * (m + 1) ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) (q + 1)) (Nat.le_self_pow (by omega) (m + 1))
  have hq2m2_le : (q + 1) ^ 2 * (m + 1) ^ 2 ≤ (q + 1) ^ 2 * (m + 1) ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hq3m6_le : (q + 1) * (m + 1) ≤ (q + 1) ^ 3 * (m + 1) ^ 6 :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) (q + 1)) (Nat.le_self_pow (by omega) (m + 1))
  have h50n2 : 50 * n ^ 2 + 100 ≤ 2 ^ m := by
    have hn2 : n ^ 2 ≤ (q + 1) ^ 2 * (m + 1) ^ 2 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hn_le_qm 2
    have h1 : 50 * n ^ 2 ≤ 50 * ((q + 1) ^ 2 * (m + 1) ^ 4) :=
      Nat.mul_le_mul_left 50 (le_trans hn2 hq2m2_le)
    have h2 : 100 ≤ 50 * ((q + 1) ^ 2 * (m + 1) ^ 4) := by
      have : 2 ≤ (q + 1) ^ 2 * (m + 1) ^ 4 := by
        have : 2 ≤ (q + 1) := by omega
        exact le_trans this (le_trans (Nat.le_self_pow (by omega) (q + 1)) (Nat.le_mul_of_pos_right _ hm4_ge1))
      omega
    have h3 : 100 * (q + 1) ^ 2 * (m + 1) ^ 4 = 50 * ((q + 1) ^ 2 * (m + 1) ^ 4) + 50 * ((q + 1) ^ 2 * (m + 1) ^ 4) := by ring
    omega
  have h256n : 256 * n + 100 ≤ 2 ^ m := by
    have h1 : 256 * n + 100 ≤ 1000 * ((q + 1) ^ 3 * (m + 1) ^ 6) := by
      have h2 : 256 * n ≤ 256 * ((q + 1) ^ 3 * (m + 1) ^ 6) := Nat.mul_le_mul_left 256 (le_trans hn_le_qm hq3m6_le)
      have h3 : 100 ≤ 100 * ((q + 1) ^ 3 * (m + 1) ^ 6) := Nat.le_mul_of_pos_right 100 (Nat.mul_pos hq3_ge1 hm6_ge1)
      omega
    have h4 : 1000 * ((q + 1) ^ 3 * (m + 1) ^ 6) ≤ (A + 1000 * (q + 1) ^ 3) * (m + 1) ^ 6 := by
      rw [add_mul, mul_assoc]; omega
    omega
  have hn_le_2m : 10 * n ≤ 2 ^ m := by omega
  let s := 2 ^ m / (10 * n)
  have hs_pos : 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < 10 * n)).mpr (by omega)
  have hs_le : s ≤ 2 ^ m := Nat.div_le_self _ _
  let b := Nat.log 2 (n + s) + 1
  have hnb : n + s < 2 ^ b := Nat.lt_pow_succ_log_self (by omega) (n + s)
  have hb_le : b ≤ m + 2 := by
    have hns : n + s < 2 ^ (m + 1) := by rw [pow_succ]; omega
    have hlog : Nat.log 2 (n + s) < m + 1 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hns
    omega
  let L := encLen s b
  have hL_pos : 1 ≤ L := by dsimp only [L, encLen]; omega
  have h3b_le : 4 + 3 * b ≤ 2 ^ m := by
    have h1 : 4 + 3 * b ≤ 100 * (m + 1) := by omega
    have h2 : 100 * (m + 1) ≤ 100 * (q + 1) ^ 2 * (m + 1) ^ 4 := by
      have : m + 1 ≤ (q + 1) ^ 2 * (m + 1) ^ 4 :=
        le_trans (Nat.le_self_pow (by omega) (m + 1)) (Nat.le_mul_of_pos_left _ hq2_ge1)
      rw [mul_assoc]; exact Nat.mul_le_mul_left 100 this
    omega
  have hL_le : L ≤ 2 ^ (2 * m) := by
    calc L = s * (4 + 2 * b) + b := rfl
      _ ≤ 2 ^ m * (4 + 2 * b) + 2 ^ m * b := by
          have : b ≤ 2 ^ m * b := Nat.le_mul_of_pos_left b (Nat.two_pow_pos m)
          have := Nat.mul_le_mul_right (4 + 2 * b) hs_le
          omega
      _ = 2 ^ m * (4 + 3 * b) := by ring
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_left _ h3b_le
      _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
  have hgap : 64 * L * (L + 4) ≤ 2 ^ n := by
    have h64 : 64 * L * (L + 4) ≤ 2 ^ (5 * m) := by
      have hL4 : L + 4 ≤ 2 * 2 ^ (2 * m) := by
        have : 4 ≤ 2 ^ (2 * m) := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have h128 : 128 ≤ 2 ^ m := le_trans (by norm_num : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) (by omega))
      calc 64 * L * (L + 4)
          ≤ 64 * 2 ^ (2 * m) * (2 * 2 ^ (2 * m)) := by gcongr
        _ = 128 * (2 ^ (2 * m) * 2 ^ (2 * m)) := by ring
        _ ≤ 2 ^ m * (2 ^ (2 * m) * 2 ^ (2 * m)) := Nat.mul_le_mul_right _ h128
        _ = 2 ^ (5 * m) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have h5m_n : 5 * m ≤ n := Nat.mul_le_mul_right m (by omega : 5 ≤ q)
    exact le_trans h64 (Nat.pow_le_pow_right (by omega) h5m_n)
  obtain ⟨Hs, hHs_yes, hHs_no⟩ := exists_good_hashes n s b hn_pos hL_pos hnb hgap
  let N_iso := isoInputLen n s b (32 * L)
  have hN_iso_pos : 0 < N_iso := by unfold N_iso isoInputLen; dsimp only; omega
  obtain ⟨C_NP, hC_NP_v, hC_NP_sz, hC_NP_eq⟩ := hC_NP_all N_iso hN_iso_pos
  obtain ⟨c, hc_v, hc_sz, hc_run⟩ := exists_algCircuit n s b (le_of_lt hnb) C_NP hC_NP_v hC_NP_eq Hs
  have hc_size_bound : c.1.length ^ 10 ≤ 2 ^ (11 * n) := by
    have hN_le : N_iso + 1 ≤ 2 ^ (5 * m) := by
      have h2m_4 : 4 ≤ 2 ^ (2 * m) := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      have hT_n : 32 * L * (n + 3) ≤ 2 ^ (4 * m) := by
        have h32n : 32 * (n + 3) ≤ 2 ^ (2 * m) :=
          le_trans (by omega : 32 * (n + 3) ≤ 2 ^ m) (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m))
        calc 32 * L * (n + 3) = L * (32 * (n + 3)) := by ring
          _ ≤ 2 ^ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul hL_le h32n
          _ = 2 ^ (4 * m) := by rw [← pow_add]; congr 1; omega
      have hLL : (L + 2) * (L + 3) ≤ 4 * 2 ^ (4 * m) := by
        have h1 : L + 2 ≤ 2 * 2 ^ (2 * m) := by omega
        have h2 : L + 3 ≤ 2 * 2 ^ (2 * m) := by omega
        calc (L + 2) * (L + 3) ≤ (2 * 2 ^ (2 * m)) * (2 * 2 ^ (2 * m)) := Nat.mul_le_mul h1 h2
          _ = 4 * 2 ^ (4 * m) := by rw [show 4 * m = 2 * m + 2 * m by omega, pow_add]; ring
      have h16 : 16 ≤ 2 ^ m := le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) (by omega))
      have hN1 : N_iso + 1 ≤ 16 * 2 ^ (4 * m) := by
        have hN_eq : N_iso = (n + 1) + (s + 1) + (b + 1) + (32 * L) * (n + 3) + 1 + (L + 2) * (L + 3) + 1 + 2 * L := rfl
        have h2m_le4 : 2 ^ (2 * m) ≤ 2 ^ (4 * m) := Nat.pow_le_pow_right (by omega) (by omega)
        have h_small : (n + 1) + (s + 1) + (b + 1) + 1 + 1 + 2 * L + 1 ≤ 10 * 2 ^ (4 * m) := by
          have : n ≤ 2 ^ (2 * m) := le_trans (by omega) (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m))
          have : s ≤ 2 ^ (2 * m) := le_trans hs_le (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m))
          have : b ≤ 2 ^ (2 * m) := le_trans (by omega : b ≤ 2 ^ m) (Nat.pow_le_pow_right (by omega) (by omega : m ≤ 2 * m))
          omega
        omega
      calc N_iso + 1 ≤ 16 * 2 ^ (4 * m) := hN1
        _ ≤ 2 ^ m * 2 ^ (4 * m) := Nat.mul_le_mul_right _ h16
        _ = 2 ^ (5 * m) := by rw [← pow_add]; congr 1; omega
    have hCNP_le : C_NP.1.length + 1 ≤ 2 ^ ((5 * d + 1) * m) := by
      have hA1 : A + 1 ≤ 2 ^ m := by
        have h1 : A + 1 ≤ A + 1000 * (q + 1) ^ 3 := by omega
        have h2 : A + 1000 * (q + 1) ^ 3 ≤ (A + 1000 * (q + 1) ^ 3) * (m + 1) ^ 6 :=
          Nat.le_mul_of_pos_right _ hm6_ge1
        omega
      have hpow_d : (N_iso + 1) ^ d ≤ 2 ^ (5 * d * m) := by
        calc (N_iso + 1) ^ d ≤ (2 ^ (5 * m)) ^ d := Nat.pow_le_pow_left hN_le d
          _ = 2 ^ (5 * d * m) := by rw [← pow_mul]; congr 1; ring
      have h1_le : 1 ≤ 2 ^ (5 * d * m) := Nat.one_le_two_pow
      calc C_NP.1.length + 1
          ≤ A * (N_iso + 1) ^ d + 1 := by omega
        _ ≤ A * 2 ^ (5 * d * m) + 2 ^ (5 * d * m) := by gcongr
        _ = (A + 1) * 2 ^ (5 * d * m) := by ring
        _ ≤ 2 ^ m * 2 ^ (5 * d * m) := Nat.mul_le_mul_right _ hA1
        _ = 2 ^ ((5 * d + 1) * m) := by rw [← pow_add]; congr 1; ring
    have hM_le : 256 * n ≤ 2 ^ m := by omega
    have h2n_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpart1 : (256 * n) * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) ≤ 2 ^ ((5 * d + 5) * m) := by
      have h2L3 : 2 * L + 2 ≤ 4 * 2 ^ (2 * m) := by
        have : 2 ≤ 2 ^ (2 * m) := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have h8 : 8 ≤ 2 ^ m := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : (2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2 ≤ 8 * 2 ^ (2 * m) * 2 ^ ((5 * d + 1) * m) := by
        have h_1 : 1 ≤ 2 ^ ((5 * d + 1) * m) := Nat.one_le_two_pow
        have h_a : (2 * L + 1) * (C_NP.1.length + 1) ≤ (4 * 2 ^ (2 * m)) * 2 ^ ((5 * d + 1) * m) :=
          Nat.mul_le_mul (by omega) hCNP_le
        have h_b : 2 * L + 2 ≤ (4 * 2 ^ (2 * m)) * 2 ^ ((5 * d + 1) * m) :=
          le_trans h2L3 (Nat.le_mul_of_pos_right _ h_1)
        have h_sum : (4 * 2 ^ (2 * m)) * 2 ^ ((5 * d + 1) * m) + (4 * 2 ^ (2 * m)) * 2 ^ ((5 * d + 1) * m) =
            8 * 2 ^ (2 * m) * 2 ^ ((5 * d + 1) * m) := by ring
        omega
      calc (256 * n) * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2)
          ≤ 2 ^ m * (8 * 2 ^ (2 * m) * 2 ^ ((5 * d + 1) * m)) := Nat.mul_le_mul hM_le h1
        _ ≤ 2 ^ m * (2 ^ m * 2 ^ (2 * m) * 2 ^ ((5 * d + 1) * m)) := by gcongr
        _ = 2 ^ ((5 * d + 5) * m) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hpart2 : (256 * n) * ((3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2) ≤ 2 ^ (5 * m) := by
      have h1 : (3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2 ≤ 2 ^ (4 * m) := by
        have h3n : 3 * n + 1 ≤ 2 ^ m := by omega
        have h3L : 3 * L + 1 ≤ 4 * 2 ^ (2 * m) := by
          have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
          omega
        have h8 : 8 ≤ 2 ^ m := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
        calc (3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2
            ≤ 2 ^ m * (4 * 2 ^ (2 * m)) + 4 * 2 ^ m := by
              have : (3 * n) * (3 * L + 1) ≤ 2 ^ m * (4 * 2 ^ (2 * m)) := Nat.mul_le_mul (by omega) h3L
              omega
          _ ≤ 2 ^ m * (8 * 2 ^ (2 * m)) := by
              have h4 : 4 * 2 ^ m ≤ 4 * 2 ^ m * 2 ^ (2 * m) := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
              have h5 : 2 ^ m * (8 * 2 ^ (2 * m)) = 2 ^ m * (4 * 2 ^ (2 * m)) + 4 * 2 ^ m * 2 ^ (2 * m) := by ring
              omega
          _ ≤ 2 ^ m * (2 ^ m * 2 ^ (2 * m)) := by gcongr
          _ = 2 ^ (4 * m) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc (256 * n) * ((3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2)
          ≤ 2 ^ m * 2 ^ (4 * m) := Nat.mul_le_mul hM_le h1
        _ = 2 ^ (5 * m) := by rw [← pow_add]; congr 1; omega
    have hpart3 : (3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
        3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10 ≤ 2 ^ (6 * m) := by
      have hns_le : n + s ≤ 2 ^ (m + 1) := by rw [pow_succ]; omega
      have hb4_le : 2 * b + 4 ≤ 2 ^ m := by omega
      have hs1_le : s + 1 ≤ 2 * 2 ^ m := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      have hinner : n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2 ≤ 2 ^ (4 * m) := by
        have h1 : 2 * (n + s) * (2 * b + 4) + 12 ≤ 8 * 2 ^ (2 * m) := by
          have h2m : 12 ≤ 4 * 2 ^ (2 * m) := by
            have : 3 ≤ 2 ^ (2 * m) := le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
            omega
          calc 2 * (n + s) * (2 * b + 4) + 12
              ≤ 2 * 2 ^ (m + 1) * 2 ^ m + 4 * 2 ^ (2 * m) := by gcongr
            _ = 8 * 2 ^ (2 * m) := by rw [pow_succ, show 2 * m = m + m by omega, pow_add]; ring
        have h2 : (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) ≤ 16 * 2 ^ (3 * m) := by
          calc (s + 1) * (2 * (n + s) * (2 * b + 4) + 12)
              ≤ (2 * 2 ^ m) * (8 * 2 ^ (2 * m)) := Nat.mul_le_mul hs1_le h1
            _ = 16 * 2 ^ (3 * m) := by rw [show 3 * m = m + 2 * m by omega, pow_add]; ring
        have h32 : 32 ≤ 2 ^ m := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        have h3m_ge : n + 2 ≤ 16 * 2 ^ (3 * m) := by
          have : 2 ^ m ≤ 2 ^ (3 * m) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2
            ≤ 32 * 2 ^ (3 * m) := by omega
          _ ≤ 2 ^ m * 2 ^ (3 * m) := Nat.mul_le_mul_right _ h32
          _ = 2 ^ (4 * m) := by rw [← pow_add]; congr 1; omega
      have h3n_le : 3 * n ≤ 2 ^ m := by omega
      have hquad : 3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10 ≤ 2 ^ (5 * m) := by
        have hdiv : (3 * n + 1) / 2 ≤ 2 ^ m := by omega
        have h1 : 3 * (3 * n) * ((3 * n + 1) / 2) ≤ 3 * 2 ^ m * 2 ^ m := by gcongr
        have h8 : 8 ≤ 2 ^ (3 * m) := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
        have h2m_le : 3 * n + 10 ≤ 2 ^ (2 * m) := by
          have : 2 ^ m ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        calc 3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10
            ≤ 4 * 2 ^ (2 * m) := by
              have : 3 * 2 ^ m * 2 ^ m = 3 * 2 ^ (2 * m) := by rw [show 2 * m = m + m by omega, pow_add]; ring
              omega
          _ ≤ 2 ^ (3 * m) * 2 ^ (2 * m) := Nat.mul_le_mul_right _ (by omega : 4 ≤ 2 ^ (3 * m))
          _ = 2 ^ (5 * m) := by rw [← pow_add]; congr 1; omega
      have h2_le : 2 ≤ 2 ^ m := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
      have hsum3 : (3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
          (3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) ≤ 2 ^ m * 2 ^ (4 * m) + 2 ^ (5 * m) :=
        Nat.add_le_add (Nat.mul_le_mul h3n_le hinner) hquad
      calc (3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
            3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10
          = (3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
            (3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) := by omega
        _ ≤ 2 ^ m * 2 ^ (4 * m) + 2 ^ (5 * m) := hsum3
        _ = 2 * 2 ^ (5 * m) := by rw [← pow_add, show m + 4 * m = 5 * m by omega]; ring
        _ ≤ 2 ^ m * 2 ^ (5 * m) := Nat.mul_le_mul_right _ h2_le
        _ = 2 ^ (6 * m) := by rw [← pow_add]; congr 1; omega
    have hc_le : c.1.length ≤ 2 ^ n * 2 ^ ((5 * d + 20) * m) := by
      have hpow_mono : 2 ^ (5 * m) ≤ 2 ^ ((5 * d + 6) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
      have hpow_mono2 : 2 ^ ((5 * d + 5) * m) ≤ 2 ^ ((5 * d + 6) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
      have hpow_mono3 : 2 ^ (6 * m) ≤ 2 ^ ((5 * d + 6) * m) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega))
      have h3n10 : 3 * n + 10 ≤ 2 ^ ((5 * d + 6) * m) :=
        le_trans (by omega : 3 * n + 10 ≤ 2 ^ m)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega)))
      have hlevel :
          (256 * n) * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) +
          (256 * n) * ((3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2) +
          2 ^ n * ((3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
            3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) +
          (3 * n + 10) ≤ 4 * 2 ^ n * 2 ^ ((5 * d + 6) * m) := by
        have h1 : (256 * n) * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) ≤
            2 ^ n * 2 ^ ((5 * d + 6) * m) :=
          le_trans (le_trans hpart1 hpow_mono2) (Nat.le_mul_of_pos_left _ h2n_ge1)
        have h2 : (256 * n) * ((3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2) ≤
            2 ^ n * 2 ^ ((5 * d + 6) * m) :=
          le_trans (le_trans hpart2 hpow_mono) (Nat.le_mul_of_pos_left _ h2n_ge1)
        have h3 : 2 ^ n * ((3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
            3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) ≤ 2 ^ n * 2 ^ ((5 * d + 6) * m) :=
          Nat.mul_le_mul_left _ (le_trans hpart3 hpow_mono3)
        have h4 : 3 * n + 10 ≤ 2 ^ n * 2 ^ ((5 * d + 6) * m) :=
          le_trans h3n10 (Nat.le_mul_of_pos_left _ h2n_ge1)
        have h4x : 4 * 2 ^ n * 2 ^ ((5 * d + 6) * m) = 4 * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by ring
        omega
      have hL3 : L + 3 ≤ 2 * 2 ^ (2 * m) := by
        have : 3 ≤ 2 ^ (2 * m) := le_trans (by norm_num : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      have houter : 2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1) ≤
          2 ^ n * 2 ^ ((5 * d + 20) * m) := by
        have h1024 : 1024 ≤ 2 ^ (2 * m) :=
          le_trans (by norm_num : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) (by omega))
        have hcore : (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)))) ≤
            512 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by
          have h1 : (2 * L) * (32 * L) * (L + 3) ≤ 128 * 2 ^ (6 * m) := by
            calc (2 * L) * (32 * L) * (L + 3)
                ≤ (2 * 2 ^ (2 * m)) * (32 * 2 ^ (2 * m)) * (2 * 2 ^ (2 * m)) := by gcongr
              _ = 128 * 2 ^ (6 * m) := by
                  rw [show 6 * m = 2 * m + 2 * m + 2 * m by omega, pow_add, pow_add]; ring
          calc (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m))))
              = ((2 * L) * (32 * L) * (L + 3)) * (4 * (2 ^ n * 2 ^ ((5 * d + 6) * m))) := by ring
            _ ≤ (128 * 2 ^ (6 * m)) * (4 * (2 ^ n * 2 ^ ((5 * d + 6) * m))) := Nat.mul_le_mul_right _ h1
            _ = 512 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by ring
        have htail : 2 + (2 * L) * (32 * L) + 2 * L ≤ 512 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by
          have hbig : 1 ≤ 2 ^ n * 2 ^ ((5 * d + 6) * m) := Nat.mul_pos h2n_ge1 Nat.one_le_two_pow
          have hsmall : 2 + (2 * L) * (32 * L) + 2 * L ≤ 512 * 2 ^ (6 * m) := by
            have hL2 : L * L ≤ 2 ^ (4 * m) := by
              calc L * L ≤ 2 ^ (2 * m) * 2 ^ (2 * m) := Nat.mul_le_mul hL_le hL_le
                _ = 2 ^ (4 * m) := by rw [← pow_add]; congr 1; omega
            have h46 : 2 ^ (4 * m) ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by omega) (by omega)
            have h26 : 2 ^ (2 * m) ≤ 2 ^ (6 * m) := Nat.pow_le_pow_right (by omega) (by omega)
            have h16 : 1 ≤ 2 ^ (6 * m) := Nat.one_le_two_pow
            have h64 : (2 * L) * (32 * L) = 64 * (L * L) := by ring
            omega
          exact le_trans hsmall (Nat.le_mul_of_pos_right _ hbig)
        have hsum : 2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1) ≤
            1024 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by
          have hexp : 2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1) =
              (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)))) +
              (2 + (2 * L) * (32 * L) + 2 * L) := by ring
          have h1024x : 1024 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) =
              512 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) +
              512 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by ring
          omega
        calc 2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1)
            ≤ 1024 * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := hsum
          _ ≤ 2 ^ (2 * m) * 2 ^ (6 * m) * (2 ^ n * 2 ^ ((5 * d + 6) * m)) := by gcongr
          _ = 2 ^ n * 2 ^ ((5 * d + 14) * m) := by
              rw [show (5 * d + 14) * m = 2 * m + 6 * m + (5 * d + 6) * m by ring, pow_add, pow_add]; ring
          _ ≤ 2 ^ n * 2 ^ ((5 * d + 20) * m) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right m (by omega)))
      have hstep : c.1.length ≤
          2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1) := by
        calc c.1.length
            ≤ 2 + (2 * L) * ((32 * L) * ((L + 3) *
                ((256 * n) * ((2 * L + 1) * (C_NP.1.length + 1) + 2 * L + 2) +
                 (256 * n) * ((3 * n) * (3 * L + 1) + 3 * (3 * n + 1) + 2) +
                 2 ^ n * ((3 * n) * (n + (s + 1) * (2 * (n + s) * (2 * b + 4) + 12) + 2) +
                   3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 10) +
                 (3 * n + 10)) + 1) + 1) := hc_sz
          _ ≤ 2 + (2 * L) * ((32 * L) * ((L + 3) * (4 * 2 ^ n * 2 ^ ((5 * d + 6) * m)) + 1) + 1) := by gcongr
      exact le_trans hstep houter
    calc c.1.length ^ 10
        ≤ (2 ^ n * 2 ^ ((5 * d + 20) * m)) ^ 10 := Nat.pow_le_pow_left hc_le 10
      _ = 2 ^ (10 * n) * 2 ^ (10 * (5 * d + 20) * m) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 1 <;> congr 1 <;> ring
      _ ≤ 2 ^ (10 * n) * 2 ^ n := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right (by omega)
          have hq_d : 10 * (5 * d + 20) ≤ q := le_trans (le_max_right 20 _) hq
          exact Nat.mul_le_mul_right m hq_d
      _ = 2 ^ (11 * n) := by rw [← pow_add]; congr 1; ring
  refine ⟨c, hc_v, hc_size_bound, fun tab htab => ?_⟩
  have htab' : tab.length = 2 ^ n := htab
  let table : Fin (2 ^ n) → Bool := fun x => tab[x.val]'(by have := x.isLt; omega)
  have hof : List.ofFn table = tab := by
    apply List.ext_getElem (by simp [htab'])
    intro i hi _; simp [table]
  constructor
  · intro hyes
    change run c tab = true
    rw [hc_run tab htab', decide_eq_true_eq]
    exact hHs_yes table (by rwa [hof])
  · intro hno
    change run c tab = false
    rw [hc_run tab htab', decide_eq_false_iff_not, not_exists]
    have hthresh : 3 * n * s + 3 * (3 * n) * ((3 * n + 1) / 2) + 2 ≤ 2 ^ m := by
      have h1 : 3 * n * s ≤ 3 * (2 ^ m / 10) := by
        have hdiv : 10 * n * s ≤ 2 ^ m := Nat.mul_div_le (2 ^ m) (10 * n)
        have hns : n * s ≤ 2 ^ m / 10 := (Nat.le_div_iff_mul_le (by omega : 0 < 10)).mpr (by linarith)
        have h3 : 3 * (n * s) ≤ 3 * (2 ^ m / 10) := Nat.mul_le_mul_left 3 hns
        linarith
      have h2 : 3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 2 ≤ 2 ^ m / 2 := by
        have hdiv : (3 * n + 1) / 2 ≤ 2 * n := by omega
        have hquad : 3 * (3 * n) * ((3 * n + 1) / 2) + 3 * n + 2 ≤ 25 * n ^ 2 + 2 := by
          have h_m : 3 * (3 * n) * ((3 * n + 1) / 2) ≤ 3 * (3 * n) * (2 * n) := Nat.mul_le_mul_left _ hdiv
          have h_e : 3 * (3 * n) * (2 * n) = 18 * n ^ 2 := by ring
          have h_n : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
          omega
        omega
      omega
    have hno' : ¬ small n (3 * n * s + 3 * (3 * n) * ((3 * n + 1) / 2) + 2) (List.ofFn table) := by
      intro hsm
      rw [hof] at hsm
      rcases hsm with ⟨c0, hc0v, hc0s, hc0r⟩
      exact hno ⟨c0, hc0v, le_trans hc0s hthresh, hc0r⟩
    intro j
    have hf := hHs_no table hno' j
    rw [hf]; decide

end OPSPart3B

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3.H2 :=
  OPSPart3B.ops_magnification_from_L_iso_in_NP OPSPart3A.L_iso_in_NP
