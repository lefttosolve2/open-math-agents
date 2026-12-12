import OMAStatements.S_mo_284241
import Mathlib

/-!
# mo-284241: compatible linear orders on the Laver tables of size at most 32

Plan of the proof.
* `OMA.op_eq_tb`: the two axioms determine the operation; it equals the packed table
  (`OMA.tabOK` is the finite table condition used in the induction over rows).
* `OMA.count`: a search certificate (`OMA.Cert`) is checked by `OMA.check`. Each node runs
  derivation steps (transitivity, the compatibility rule and its contrapositive), then either
  splits on an undecided pair or names the unique order of the leaf. Soundness of the checker
  shows that the number of compatible rank bijections equals the number of leaves.
* The six table conditions and certificates are evaluated by the kernel.
-/

/-- A search certificate: a binary tree of case splits; every node first runs a list of
encoded derivation steps. A leaf carries a linear order (packed list `L`) and its inverse `P`. -/
inductive OMA.Cert where
  | leaf (es : List ℕ) (L P : ℕ) : OMA.Cert
  | split (es : List ℕ) (a b : ℕ) (l r : OMA.Cert) : OMA.Cert

/-- Number of leaves of a certificate. -/
def OMA.Cert.leaves : OMA.Cert → ℕ
  | .leaf _ _ _ => 1
  | .split _ _ _ l r => l.leaves + r.leaves

/-- Bounded universal quantifier, as a Boolean. -/
def OMA.allLt : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && OMA.allLt k f

/-- Entry `i` of a packed list (eight bits per entry). -/
def OMA.dg (X i : ℕ) : ℕ := (X >>> (8 * i)) % 256

/-- Entry `(x, a)` of a packed `N × N` table. -/
def OMA.tb (N T x a : ℕ) : ℕ := (T >>> (8 * (x * N + a))) % 256

/-- The state is a bit matrix; bit `(a, b)` records that `a` is known to be below `b`. -/
def OMA.lt (N st a b : ℕ) : Bool := decide (a < N) && (decide (b < N) && st.testBit (a * N + b))

def OMA.add (N st a b : ℕ) : ℕ := st ||| 2 ^ (a * N + b)

/-- One derivation step: transitivity (kind `0`), the compatibility rule (kind `1`),
or its contrapositive (other kinds). -/
def OMA.step (N T st e : ℕ) : Option ℕ :=
  if e / 16777216 = 0 then
    (if OMA.lt N st (e / 65536 % 256) (e / 256 % 256) && OMA.lt N st (e / 256 % 256) (e % 256)
      then some (OMA.add N st (e / 65536 % 256) (e % 256)) else none)
  else if e / 16777216 = 1 then
    (if decide (e / 65536 % 256 < N) && (OMA.lt N st (e / 256 % 256) (e % 256) &&
        (OMA.tb N T (e / 65536 % 256) (e / 256 % 256) != OMA.tb N T (e / 65536 % 256) (e % 256)))
      then some (OMA.add N st (OMA.tb N T (e / 65536 % 256) (e / 256 % 256))
        (OMA.tb N T (e / 65536 % 256) (e % 256))) else none)
  else
    (if decide (e / 65536 % 256 < N) && (decide (e / 256 % 256 < N) && (decide (e % 256 < N) &&
        OMA.lt N st (OMA.tb N T (e / 65536 % 256) (e / 256 % 256))
          (OMA.tb N T (e / 65536 % 256) (e % 256))))
      then some (OMA.add N st (e / 256 % 256) (e % 256)) else none)

def OMA.run (N T : ℕ) : List ℕ → ℕ → Option ℕ
  | [], st => some st
  | e :: es, st =>
    match OMA.step N T st e with
    | none => none
    | some st' => OMA.run N T es st'

/-- Leaf test: `L` and `P` are inverse bijections of `[0, N)`, the order `P` is compatible
with the table, consecutive entries of `L` are known to be increasing, and `P` respects
the decisions made on the way to the leaf. -/
def OMA.leafOK (N T st : ℕ) (ds : List (ℕ × ℕ)) (L P : ℕ) : Bool :=
  OMA.allLt N (fun j => decide (OMA.dg L j < N) && (decide (OMA.dg P (OMA.dg L j) = j) &&
    (decide (OMA.dg P j < N) && decide (OMA.dg L (OMA.dg P j) = j)))) &&
  (OMA.allLt N (fun x => OMA.allLt (N - 1) (fun j =>
    decide (OMA.dg P (OMA.tb N T x (OMA.dg L j)) ≤ OMA.dg P (OMA.tb N T x (OMA.dg L (j + 1)))))) &&
  (OMA.allLt (N - 1) (fun j => OMA.lt N st (OMA.dg L j) (OMA.dg L (j + 1))) &&
  ds.all (fun d => decide (d.1 < N) && (decide (d.2 < N) && decide (OMA.dg P d.1 < OMA.dg P d.2)))))

def OMA.check (N T : ℕ) : OMA.Cert → ℕ → List (ℕ × ℕ) → Bool
  | .leaf es L P, st, ds =>
    match OMA.run N T es st with
    | none => false
    | some st' => OMA.leafOK N T st' ds L P
  | .split es a b l r, st, ds =>
    match OMA.run N T es st with
    | none => false
    | some st' =>
      decide (a < N) && (decide (b < N) && (decide (a ≠ b) &&
        (OMA.check N T l (OMA.add N st' a b) ((a, b) :: ds) &&
          OMA.check N T r (OMA.add N st' b a) ((b, a) :: ds))))

/-- Table test: first column, rows increase, and the recursion for the next column. -/
def OMA.tabOK (N T : ℕ) : Bool :=
  OMA.allLt N (fun x => decide (OMA.tb N T x 0 = (x + 1) % N) &&
    OMA.allLt (N - 1) (fun y => (decide (x + 1 = N) || decide (x < OMA.tb N T x y)) &&
      decide (OMA.tb N T x (y + 1) = OMA.tb N T (OMA.tb N T x y) ((x + 1) % N))))

theorem OMA.allLt_iff (n : ℕ) (f : ℕ → Bool) : OMA.allLt n f = true ↔ ∀ k < n, f k = true := by
  induction n with
  | zero => simp [OMA.allLt]
  | succ m ih =>
    rw [OMA.allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact h2 k h
      · exact h1
    · intro h
      exact ⟨h m (Nat.lt_succ_self m), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

theorem OMA.lt_iff (N st a b : ℕ) :
    OMA.lt N st a b = true ↔ a < N ∧ b < N ∧ st.testBit (a * N + b) = true := by
  simp [OMA.lt]

theorem OMA.pair_inj {N a b c d : ℕ} (hb : b < N) (hd : d < N)
    (h : a * N + b = c * N + d) : a = c ∧ b = d := by
  have hN : 0 < N := by omega
  have h1 : (b + a * N) % N = (d + c * N) % N := by rw [Nat.add_comm b, Nat.add_comm d, h]
  have h2 : (b + a * N) / N = (d + c * N) / N := by rw [Nat.add_comm b, Nat.add_comm d, h]
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hd] at h1
  rw [Nat.add_mul_div_right _ _ hN, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hb,
    Nat.div_eq_of_lt hd] at h2
  omega

theorem OMA.lt_add {N st a b c d : ℕ} (hb : b < N)
    (h : OMA.lt N (OMA.add N st a b) c d = true) :
    OMA.lt N st c d = true ∨ (c = a ∧ d = b) := by
  rw [OMA.lt_iff] at h
  obtain ⟨hc, hd, ht⟩ := h
  rw [OMA.add, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ht
  rcases ht with ht | ht
  · exact Or.inl ((OMA.lt_iff _ _ _ _).mpr ⟨hc, hd, ht⟩)
  · obtain ⟨h1, h2⟩ := OMA.pair_inj hb hd ht
    exact Or.inr ⟨h1.symm, h2.symm⟩

/-- A permutation of `Fin N`, read as a function on the naturals. -/
def OMA.ext {N : ℕ} (σ : Equiv.Perm (Fin N)) (a : ℕ) : ℕ :=
  if h : a < N then (σ ⟨a, h⟩).val else 0

theorem OMA.ext_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) {a : ℕ} (ha : a < N) :
    OMA.ext σ a = (σ ⟨a, ha⟩).val := by
  unfold OMA.ext
  rw [dif_pos ha]

theorem OMA.ext_val {N : ℕ} (σ : Equiv.Perm (Fin N)) (v : Fin N) :
    OMA.ext σ v.val = (σ v).val := OMA.ext_lt σ v.isLt

/-- Every relation recorded in the state is true for `σ`. -/
def OMA.Holds {N : ℕ} (σ : Equiv.Perm (Fin N)) (st : ℕ) : Prop :=
  ∀ a b : ℕ, OMA.lt N st a b = true → OMA.ext σ a < OMA.ext σ b

/-- The order with rank function `σ` is compatible with `op`. -/
def OMA.Compat {N : ℕ} (op : Fin N → Fin N → Fin N) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ x y z : Fin N, σ y ≤ σ z → σ (op x y) ≤ σ (op x z)

/-- `σ` agrees with a list of decisions. -/
def OMA.Sat {N : ℕ} (σ : Equiv.Perm (Fin N)) (ds : List (ℕ × ℕ)) : Prop :=
  ∀ d ∈ ds, OMA.ext σ d.1 < OMA.ext σ d.2

theorem OMA.holds_add {N : ℕ} {σ : Equiv.Perm (Fin N)} {st a b : ℕ} (hb : b < N)
    (h : OMA.Holds σ st) (hab : OMA.ext σ a < OMA.ext σ b) :
    OMA.Holds σ (OMA.add N st a b) := by
  intro c d hl
  rcases OMA.lt_add hb hl with h1 | ⟨rfl, rfl⟩
  · exact h c d h1
  · exact hab

theorem OMA.fw_sound {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val)
    {σ : Equiv.Perm (Fin N)} (hσ : OMA.Compat op σ) {st x a b : ℕ}
    (hx : x < N) (ha : a < N) (hb : b < N) (hne : ¬ OMA.tb N T x a = OMA.tb N T x b)
    (hlt : OMA.ext σ a < OMA.ext σ b) (h : OMA.Holds σ st) :
    OMA.Holds σ (OMA.add N st (OMA.tb N T x a) (OMA.tb N T x b)) := by
  have e1 : (op ⟨x, hx⟩ ⟨a, ha⟩).val = OMA.tb N T x a := hop ⟨x, hx⟩ ⟨a, ha⟩
  have e2 : (op ⟨x, hx⟩ ⟨b, hb⟩).val = OMA.tb N T x b := hop ⟨x, hx⟩ ⟨b, hb⟩
  rw [OMA.ext_lt σ ha, OMA.ext_lt σ hb] at hlt
  have hle : σ (op ⟨x, hx⟩ ⟨a, ha⟩) ≤ σ (op ⟨x, hx⟩ ⟨b, hb⟩) :=
    hσ _ _ _ (Fin.le_def.mpr (le_of_lt hlt))
  have hne2 : σ (op ⟨x, hx⟩ ⟨a, ha⟩) ≠ σ (op ⟨x, hx⟩ ⟨b, hb⟩) := by
    intro heq
    apply hne
    rw [← e1, ← e2, σ.injective heq]
  have hfin := Fin.lt_def.mp (lt_of_le_of_ne hle hne2)
  rw [← OMA.ext_val, ← OMA.ext_val, e1, e2] at hfin
  exact OMA.holds_add (by rw [← e2]; exact (op _ _).isLt) h hfin

theorem OMA.bw_sound {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val)
    {σ : Equiv.Perm (Fin N)} (hσ : OMA.Compat op σ) {st x a b : ℕ}
    (hx : x < N) (ha : a < N) (hb : b < N)
    (hlt : OMA.ext σ (OMA.tb N T x a) < OMA.ext σ (OMA.tb N T x b)) (h : OMA.Holds σ st) :
    OMA.Holds σ (OMA.add N st a b) := by
  have e1 : (op ⟨x, hx⟩ ⟨a, ha⟩).val = OMA.tb N T x a := hop ⟨x, hx⟩ ⟨a, ha⟩
  have e2 : (op ⟨x, hx⟩ ⟨b, hb⟩).val = OMA.tb N T x b := hop ⟨x, hx⟩ ⟨b, hb⟩
  rw [← e1, ← e2, OMA.ext_val, OMA.ext_val] at hlt
  apply OMA.holds_add hb h
  rw [OMA.ext_lt σ ha, OMA.ext_lt σ hb]
  by_contra hcon
  have hle : σ ⟨b, hb⟩ ≤ σ ⟨a, ha⟩ := Fin.le_def.mpr (not_lt.mp hcon)
  have := Fin.le_def.mp (hσ ⟨x, hx⟩ _ _ hle)
  omega

theorem OMA.ite_some {c : Prop} [Decidable c] {x y : ℕ}
    (h : (if c then some x else none) = some y) : c ∧ x = y := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact ⟨hc, Option.some.inj h⟩
  · rw [if_neg hc] at h
    cases h

theorem OMA.step_sound {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val)
    {σ : Equiv.Perm (Fin N)} (hσ : OMA.Compat op σ) {st e st2 : ℕ}
    (hs : OMA.step N T st e = some st2) (h : OMA.Holds σ st) : OMA.Holds σ st2 := by
  unfold OMA.step at hs
  by_cases h0 : e / 16777216 = 0
  · rw [if_pos h0] at hs
    obtain ⟨hc, rfl⟩ := OMA.ite_some hs
    rw [Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := hc
    exact OMA.holds_add ((OMA.lt_iff _ _ _ _).mp h2).2.1 h (lt_trans (h _ _ h1) (h _ _ h2))
  · rw [if_neg h0] at hs
    by_cases h1 : e / 16777216 = 1
    · rw [if_pos h1] at hs
      obtain ⟨hc, rfl⟩ := OMA.ite_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨hx, hl, hne⟩ := hc
      obtain ⟨ha, hb, -⟩ := (OMA.lt_iff _ _ _ _).mp hl
      exact OMA.fw_sound hop hσ hx ha hb hne (h _ _ hl) h
    · rw [if_neg h1] at hs
      obtain ⟨hc, rfl⟩ := OMA.ite_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hx, ha, hb, hl⟩ := hc
      exact OMA.bw_sound hop hσ hx ha hb (h _ _ hl) h

theorem OMA.run_sound {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val)
    {σ : Equiv.Perm (Fin N)} (hσ : OMA.Compat op σ) :
    ∀ (es : List ℕ) (st st2 : ℕ), OMA.run N T es st = some st2 → OMA.Holds σ st →
      OMA.Holds σ st2 := by
  intro es
  induction es with
  | nil =>
    intro st st2 hr h
    rw [OMA.run] at hr
    cases hr
    exact h
  | cons e es ih =>
    intro st st2 hr h
    rw [OMA.run] at hr
    cases hstep : OMA.step N T st e with
    | none =>
      rw [hstep] at hr
      cases hr
    | some st1 =>
      rw [hstep] at hr
      exact ih st1 st2 hr (OMA.step_sound hop hσ hstep h)

theorem OMA.mono_of_adj (f : ℕ → ℕ) (N : ℕ) (h : ∀ j < N - 1, f j ≤ f (j + 1)) :
    ∀ j k, j ≤ k → k < N → f j ≤ f k := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => intro _; exact le_refl _
  | succ k hjk ih => intro hk; exact le_trans (ih (by omega)) (h k (by omega))

theorem OMA.id_of_strict (g : ℕ → ℕ) (N : ℕ) (hlt : ∀ j < N - 1, g j < g (j + 1))
    (hb : ∀ j < N, g j < N) : ∀ j < N, g j = j := by
  have key : ∀ j k, j ≤ k → k < N → g j + (k - j) ≤ g k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => intro _; simp
    | succ k hjk ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hlt k (by omega)
      omega
  intro j hj
  have h1 := key 0 j (Nat.zero_le j) hj
  have h2 := key j (N - 1) (by omega) (by omega)
  have h3 := hb (N - 1) (by omega)
  omega

open Classical in
theorem OMA.leaf_count {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val)
    {st : ℕ} {ds : List (ℕ × ℕ)} {L P : ℕ} (hc : OMA.leafOK N T st ds L P = true)
    (hinv : ∀ σ : Equiv.Perm (Fin N), OMA.Compat op σ → OMA.Sat σ ds → OMA.Holds σ st) :
    (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin N) => OMA.Compat op σ ∧ OMA.Sat σ ds)).card = 1 := by
  unfold OMA.leafOK at hc
  simp only [Bool.and_eq_true, OMA.allLt_iff, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  let τ : Equiv.Perm (Fin N) :=
    { toFun := fun a => ⟨OMA.dg P a.val, (h1 a.val a.isLt).2.2.1⟩
      invFun := fun j => ⟨OMA.dg L j.val, (h1 j.val j.isLt).1⟩
      left_inv := fun a => Fin.ext (h1 a.val a.isLt).2.2.2
      right_inv := fun j => Fin.ext (h1 j.val j.isLt).2.1 }
  have hτ : ∀ a : Fin N, (τ a).val = OMA.dg P a.val := fun a => rfl
  rw [Finset.card_eq_one]
  refine ⟨τ, ?_⟩
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hσ, hs⟩
    have hH := hinv σ hσ hs
    have hid : ∀ j < N, OMA.ext σ (OMA.dg L j) = j := by
      apply OMA.id_of_strict (fun j => OMA.ext σ (OMA.dg L j)) N
      · intro j hj
        exact hH _ _ (h3 j hj)
      · intro j hj
        show OMA.ext σ (OMA.dg L j) < N
        rw [OMA.ext_lt σ (h1 j hj).1]
        exact (σ _).isLt
    apply Equiv.ext
    intro a
    apply Fin.ext
    rw [hτ, ← OMA.ext_val σ a]
    have h5 := hid (OMA.dg P a.val) (h1 a.val a.isLt).2.2.1
    rw [(h1 a.val a.isLt).2.2.2] at h5
    exact h5
  · intro hστ
    subst hστ
    refine ⟨?_, ?_⟩
    · intro x y z hyz
      rw [Fin.le_def, hτ, hτ, hop, hop]
      rw [Fin.le_def, hτ, hτ] at hyz
      have hm := OMA.mono_of_adj (fun i => OMA.dg P (OMA.tb N T x.val (OMA.dg L i))) N
        (h2 x.val x.isLt) (OMA.dg P y.val) (OMA.dg P z.val) hyz (h1 z.val z.isLt).2.2.1
      simp only [(h1 y.val y.isLt).2.2.2, (h1 z.val z.isLt).2.2.2] at hm
      exact hm
    · intro d hd
      obtain ⟨hd1, hd2, hd3⟩ := h4 d hd
      rw [OMA.ext_lt τ hd1, OMA.ext_lt τ hd2]
      exact hd3

open Classical in
theorem OMA.count {N T : ℕ} {op : Fin N → Fin N → Fin N}
    (hop : ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val) :
    ∀ (c : OMA.Cert) (st : ℕ) (ds : List (ℕ × ℕ)), OMA.check N T c st ds = true →
      (∀ σ : Equiv.Perm (Fin N), OMA.Compat op σ → OMA.Sat σ ds → OMA.Holds σ st) →
      (Finset.univ.filter
        (fun σ : Equiv.Perm (Fin N) => OMA.Compat op σ ∧ OMA.Sat σ ds)).card = c.leaves := by
  intro c
  induction c with
  | leaf es L P =>
    intro st ds hc hinv
    rw [OMA.check] at hc
    cases hrun : OMA.run N T es st with
    | none =>
      rw [hrun] at hc
      cases hc
    | some st2 =>
      rw [hrun] at hc
      exact OMA.leaf_count hop hc
        (fun σ h1 h2 => OMA.run_sound hop h1 es st st2 hrun (hinv σ h1 h2))
  | split es a b l r ihl ihr =>
    intro st ds hc hinv
    rw [OMA.check] at hc
    cases hrun : OMA.run N T es st with
    | none =>
      rw [hrun] at hc
      cases hc
    | some st2 =>
      rw [hrun] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨ha, hb, hab, hl, hr⟩ := hc
      have hinv2 : ∀ σ : Equiv.Perm (Fin N), OMA.Compat op σ → OMA.Sat σ ds →
          OMA.Holds σ st2 :=
        fun σ h1 h2 => OMA.run_sound hop h1 es st st2 hrun (hinv σ h1 h2)
      have il := ihl (OMA.add N st2 a b) ((a, b) :: ds) hl (by
        intro σ h1 h2
        exact OMA.holds_add hb (hinv2 σ h1 (fun d hd => h2 d (List.mem_cons_of_mem _ hd)))
          (h2 (a, b) (List.mem_cons.mpr (Or.inl rfl))))
      have ir := ihr (OMA.add N st2 b a) ((b, a) :: ds) hr (by
        intro σ h1 h2
        exact OMA.holds_add ha (hinv2 σ h1 (fun d hd => h2 d (List.mem_cons_of_mem _ hd)))
          (h2 (b, a) (List.mem_cons.mpr (Or.inl rfl))))
      rw [OMA.Cert.leaves, ← il, ← ir, ← Finset.card_union_of_disjoint]
      · apply congrArg Finset.card
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        simp only [OMA.Sat, List.forall_mem_cons]
        have hne : OMA.ext σ a ≠ OMA.ext σ b := by
          rw [OMA.ext_lt σ ha, OMA.ext_lt σ hb]
          intro heq
          exact hab (congrArg Fin.val (σ.injective (Fin.ext heq)))
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_gt_of_ne hne with h3 | h3
          · exact Or.inl ⟨h1, h3, h2⟩
          · exact Or.inr ⟨h1, h3, h2⟩
        · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
      · rw [Finset.disjoint_filter]
        rintro σ _ ⟨_, h1⟩ ⟨_, h2⟩
        exact lt_asymm (h1 (a, b) (List.mem_cons.mpr (Or.inl rfl)))
          (h2 (b, a) (List.mem_cons.mpr (Or.inl rfl)))

/-- The two axioms determine the operation: it is the one stored in the packed table. -/
theorem OMA.op_eq_tb {N T : ℕ} (hN : 0 < N) (hT : OMA.tabOK N T = true)
    (op : Fin N → Fin N → Fin N)
    (h0 : ∀ k : Fin N, (op k ⟨0, hN⟩).val = (k.val + 1) % N)
    (hsd : ∀ x y z : Fin N, op x (op y z) = op (op x y) (op x z)) :
    ∀ x y : Fin N, (op x y).val = OMA.tb N T x.val y.val := by
  unfold OMA.tabOK at hT
  simp only [OMA.allLt_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hT
  have main : ∀ m : ℕ, ∀ x : Fin N, N ≤ x.val + m →
      ∀ y : Fin N, (op x y).val = OMA.tb N T x.val y.val := by
    intro m
    induction m with
    | zero =>
      intro x hx
      exact absurd x.isLt (by omega)
    | succ m ih =>
      intro x hx
      obtain ⟨hx0, hxy⟩ := hT x.val x.isLt
      have inner : ∀ k : ℕ, ∀ hk : k < N, (op x ⟨k, hk⟩).val = OMA.tb N T x.val k := by
        intro k
        induction k with
        | zero =>
          intro hk
          rw [hx0]
          exact h0 x
        | succ k ihk =>
          intro hk
          have hk2 : k < N := by omega
          obtain ⟨hC2, hC3⟩ := hxy k (by omega)
          have e1 : (⟨k + 1, hk⟩ : Fin N) = op ⟨k, hk2⟩ ⟨0, hN⟩ := by
            apply Fin.ext
            rw [h0]
            exact (Nat.mod_eq_of_lt hk).symm
          rw [e1, hsd, hC3, ← ihk hk2, ← h0 x]
          rcases hC2 with hlast | hgt
          · have hc : op x ⟨0, hN⟩ = ⟨0, hN⟩ := by
              apply Fin.ext
              rw [h0, hlast]
              exact Nat.mod_self N
            rw [hc, h0]
            exact ((hT _ (op x ⟨k, hk2⟩).isLt).1).symm
          · apply ih
            rw [ihk hk2]
            omega
      intro y
      exact inner y.val y.isLt
  intro x y
  exact main N x (by omega) y

theorem OMA.main_gen (n T : ℕ) (c : OMA.Cert) (hT : OMA.tabOK (2 ^ n) T = true)
    (hC : OMA.check (2 ^ n) T c 0 [] = true)
    (op : Fin (2 ^ n) → Fin (2 ^ n) → Fin (2 ^ n))
    (h0 : ∀ k : Fin (2 ^ n), ((op k ⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) : ℕ) =
      ((k : ℕ) + 1) % 2 ^ n)
    (hsd : ∀ x y z : Fin (2 ^ n), op x (op y z) = op (op x y) (op x z)) :
    OMA.S_mo_284241.numCompatible n op = c.leaves := by
  classical
  have hop := OMA.op_eq_tb (Nat.two_pow_pos n) hT op h0 hsd
  rw [← OMA.count hop c 0 [] hC (by
    intro σ _ _ a b hl
    rw [OMA.lt_iff] at hl
    simp at hl)]
  unfold OMA.S_mo_284241.numCompatible
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨h, fun d hd => by simp at hd⟩
  · intro h
    exact h.1

/-- The Laver table of size `2 ^ 0`, eight bits per entry, row by row. -/
def OMA.tab0 : ℕ :=
  0

/-- Search certificate for the table of size `2 ^ 0`. -/
def OMA.cert0 : OMA.Cert :=
  (.leaf []
    0
    0)

/-- The Laver table of size `2 ^ 1`, eight bits per entry, row by row. -/
def OMA.tab1 : ℕ :=
  16777473

/-- Search certificate for the table of size `2 ^ 1`. -/
def OMA.cert1 : OMA.Cert :=
  (.split [] 0 1
    (.leaf []
      256
      256)
    (.leaf []
      1
      1))

/-- The Laver table of size `2 ^ 2`, eight bits per entry, row by row. -/
def OMA.tab2 : ℕ :=
  3998088864413516955218205083755938561

/-- Search certificate for the table of size `2 ^ 2`. -/
def OMA.cert2 : OMA.Cert :=
  (.split [] 0 1
    (.split [16777217, 33554945] 0 2
      (.leaf []
        50397696
        50397696)
      (.leaf []
        50397186
        50332161))
    (.split [16777472, 33554690] 0 2
      (.leaf []
        33554691
        196866)
      (.leaf []
        131331
        131331)))

/-- The Laver table of size `2 ^ 3`, eight bits per entry, row by row. -/
def OMA.tab3 : ℕ :=
  367851277924145993496709549143968675971308257138953464998333567711193282652594925575701015077039419707189637600191279628005606695865039822395891559760641

/-- Search certificate for the table of size `2 ^ 3`. -/
def OMA.cert3 : OMA.Cert :=
  (.split [] 0 1
    (.split [16777217, 16908289, 16973825, 33554437, 33555715, 33687041] 0 2
      (.split [16777218, 16842754, 33555458] 0 4
        (.leaf []
          505253085149529088
          505253085149529088)
        (.leaf []
          505253085149528068
          505253080854561793))
      (.split [16777728, 16843264, 33554948] 0 4
        (.leaf []
          505248704249201158
          504407569297638658)
        (.leaf []
          505248704182354438
          504407565002671363)))
    (.split [16777472, 16908544, 16974080, 33555712, 33555205, 33685766] 0 2
      (.split [16777218, 16842754, 33555458] 0 4
        (.leaf []
          432912912311452423
          1973644863865348)
        (.leaf []
          432908531444810503
          1973640568898053))
      (.split [16777728, 16843264, 33554948] 0 4
        (.leaf []
          288232600961876743
          1128129011974918)
        (.leaf []
          1128124717007623
          1128124717007623))))

/-- The Laver table of size `2 ^ 4`, eight bits per entry, row by row. -/
def OMA.tab4 : ℕ :=
  1900503363578520444720241268088795021870447148826986719337826427198726456187048527048413424455666043171269204526963556714787192947035338793578359502888581677832541873531913784698466208964638083754887232172814411155469290643097226911737155106496234620235385691008186531856392353456816382756989486519359767414279223520411023472684105788841821578617872179558730037541745434823878720968032413845506822944062195057524225974542513457604570361472057327325943522923397581891255387671374211341392355534458117422070202183385346498029363877782975059290125238332147285018364128581762969153890131154219668322143560786601831107329

/-- Search certificate for the table of size `2 ^ 4`. -/
def OMA.cert4 : OMA.Cert :=
  (.split [] 0 1
    (.split [16777217, 16908289, 17170433, 17301505, 17498113, 33554445, 33556493, 33688835,
      33753863, 33951233, 33951241] 0 2
      (.split [16777218, 16908290, 17039362, 17104898, 17235970, 33554442, 33556482, 33557506,
        33557514, 33751301, 33753349, 33751558, 33753606] 0 4
        (.split [16973828, 33753092] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974989363003001875655650689016924160
                19974989363003001875655650689016924160)
              (.leaf []
                19974989363003001875655641927283640320
                19974989363001792949836036059842283520))
            (.split [] 2 10
              (.leaf []
                19974989363002964244297740321531627520
                19974989363002997153289167819371710720)
              (.leaf []
                19974989363002964244297731559798343680
                19974989363001788227469553190197070080)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974989363003001875655650689016922120
                19974989363003001857208906615307372545)
              (.leaf []
                19974989363003001875655641927283638280
                19974989363001792931389291986132731905))
            (.split [] 2 10
              (.leaf []
                19974989363002964244297740321531625480
                19974989363002997134842423745662159105)
              (.leaf []
                19974989363002964244297731559798341640
                19974989363001788209022809116487518465))))
        (.split [16974848, 33752072] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974989363003001875655650688949552140
                19974989125318514369756126051509209090)
              (.leaf []
                19974989363003001875655641927216268300
                19974989125317305443936511422334568450))
            (.split [] 2 10
              (.leaf []
                19974989363002964244297740321464255500
                19974989125318509647389643181863995650)
              (.leaf []
                19974989363002964244297731559730971660
                19974989125317300721570028552689355010)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974989363003001875655650688815858700
                19974989125318514351309381977799657475)
              (.leaf []
                19974989363003001875655641927082574860
                19974989125317305425489767348625016835))
            (.split [] 2 10
              (.leaf []
                19974989363002964244297740321330562060
                19974989125318509628942899108154444035)
              (.leaf []
                19974989363002964244297731559597278220
                19974989125317300703123284478979803395)))))
      (.split [16777728, 16908800, 17039872, 17105408, 17236480, 33554952, 33554956, 33556992,
        33557004, 33752321, 33752329, 33752578, 33752586] 0 4
        (.split [16973828, 33753092] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974827736308678365593438128017901070
                19938582754365203841359974996990102020)
              (.leaf []
                19974827736308678365593438127884207630
                19938582754363994915540360367815461380))
            (.split [] 2 10
              (.leaf []
                19974827733842469693579594611617302030
                19938582754365199118993492127344888580)
              (.leaf []
                19974827733842469693579594611483608590
                19938582754363990193173877498170247940)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974827736308678365593429366284617230
                19938582754365203822913230923280550405)
              (.leaf []
                19974827736308678365593429366150923790
                19938582754363994897093616294105909765))
            (.split [] 2 10
              (.leaf []
                19974827733842469693579585849884018190
                19938582754365199100546748053635336965)
              (.leaf []
                19974827733842469693579585849750324750
                19938582754363990174727133424460696325))))
        (.split [16974848, 33752072] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974827736308678365304077505452443150
                19938582516680716335460450359482386950)
              (.leaf []
                19974827736308678365304077505318749710
                19938582516679507409640835730307746310))
            (.split [] 2 10
              (.leaf []
                19974827733842469693290233989051844110
                19938582516680711613093967489837173510)
              (.leaf []
                19974827733842469693290233988918150670
                19938582516679502687274352860662532870)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                19974827736308678364729868552962704910
                19938582516680716317013706285772835335)
              (.leaf []
                19974827736308678364729868552829011470
                19938582516679507391194091656598194695))
            (.split [] 2 10
              (.leaf []
                19974827733842469692716025036562105870
                19938582516680711594647223416127621895)
              (.leaf []
                19974827733842469692716025036428412430
                19938582516679502668827608786952981255))))))
    (.split [16777472, 16908544, 17170688, 17301760, 17498368, 33557760, 33557768, 33686285,
      33752843, 33947918, 33949966] 0 2
      (.split [16777218, 16908290, 17039362, 17104898, 17235970, 33554442, 33556482, 33557506,
        33557514, 33751301, 33753349, 33751558, 33753606] 0 4
        (.split [16973828, 33753092] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                18640548708411086332662024777519793935
                78027302199230476076779885503972360)
              (.leaf []
                18640387082959557233413333947861108495
                78027302198021550257165256329331720))
            (.split [] 2 10
              (.leaf []
                18640548708411086332662016015786510095
                78027302199225753710297015858758920)
              (.leaf []
                18640387082959557233413325186127824655
                78027302198016827890682386684118280)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                18640548708411048701304114410034497295
                78027302199230457630035811794420745)
              (.leaf []
                18640387082959519602055423580375811855
                78027302198021531810421182619780105))
            (.split [] 2 10
              (.leaf []
                18640548708411048701304105648301213455
                78027302199225735263552942149207305)
              (.leaf []
                18640387082959519602055414818642528015
                78027302198016809443938312974566665))))
        (.split [16974848, 33752072] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                18640548707168291921993183391855609615
                78027064514742970177255247996257290)
              (.leaf []
                18640387081716762822744492562196924175
                78027064513534044357640618821616650))
            (.split [] 2 10
              (.leaf []
                18640548707168291921993174630122325775
                78027064514738247810772378351043850)
              (.leaf []
                18640387081716762822744483800463640335
                78027064513529321991157749176403210)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                18640548704702083249979339875455010575
                78027064514742951730511174286705675)
              (.leaf []
                18640387079250554150730649045796325135
                78027064513534025910896545112065035))
            (.split [] 2 10
              (.leaf []
                18640548704702083249979331113721726735
                78027064514738229364028304641492235)
              (.leaf []
                18640387079250554150730640284063041295
                78027064513529303544413675466851595)))))
      (.split [16777728, 16908800, 17039872, 17105408, 17236480, 33554952, 33554956, 33556992,
        33557004, 33752321, 33752329, 33752578, 33752586] 0 4
        (.split [16973828, 33753092] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                15971667399227255541677997856855361295
                41620693561432441781104193477150220)
              (.leaf []
                15971667396761046869664154340454762255
                41620693560223515961489564302509580))
            (.split [] 2 10
              (.leaf []
                15971667399227255541103788904365623055
                41620693561427719414621323831936780)
              (.leaf []
                15971667396761046869089945387965024015
                41620693560218793595006694657296140)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                15971505773775726442429307027196675855
                41620693561432423334360119767598605)
              (.leaf []
                15971505771309517770415463510796076815
                41620693560223497514745490592957965))
            (.split [] 2 10
              (.leaf []
                15971505773775726441855098074706937615
                41620693561427700967877250122385165)
              (.leaf []
                15971505771309517769841254558306338575
                41620693560218775148262620947744525))))
        (.split [16974848, 33752072] 0 8
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                10633906049752988304039002963939362575
                41620455876944935881579555969435150)
              (.leaf []
                10633906047286779632025159447538763535
                41620455875736010061964926794794510))
            (.split [] 2 10
              (.leaf []
                10633906049752988303464794011449624335
                41620455876940213515096686324221710)
              (.leaf []
                10633906047286779631450950495049025295
                41620455875731287695482057149581070)))
          (.split [] 1 9
            (.split [] 2 10
              (.leaf []
                41620458341939941836790452330366735
                41620455876944917434835482259883535)
              (.leaf []
                41620455875731269822946935929767695
                41620455875735991615220853085242895))
            (.split [] 2 10
              (.leaf []
                41620458341939941262581499840628495
                41620455876940195068352612614670095)
              (.leaf []
                41620455875731269248737983440029455
                41620455875731269248737983440029455)))))))

/-- The Laver table of size `2 ^ 5`, eight bits per entry, row by row. -/
def OMA.tab5 : ℕ :=
  132583979453069796331802037222234828831850518053336765874374568889558745204698435756536720225494117374144142533489208973508184567225458787636127292367962389519834335093856528422934530659119277290450782504737512549371623658671023763220225474407209170911025169608958023914090513545261478703572047215669738394358047737122106460929483747701236969832257991784256575761129281313828234589176061980934566291798185614193203258488828859515808175959089432936243567611632744456753523085993365340927535552387730111291446737234652910962666376145791062843087740664931433237613814895291896896669121758053074800728826293699078250736926794005877115066836622984792193764602002217716462739460664338017123854649684057489017057598596369950294875651014830620537160809758408834444633722878926441555788018222071482219147722450437905068918260193019974575717107032604163681683461410462518127549329055691048359955911731579266970131066860780685226322662467977857397684218786248357424490560330087585573108236782125832587226601019672637717140849203143733118236970563144577874003246765633505679138598566150192854468202656395139810197331551043322439109328258005815956822680131394463390936537438214157723409800982426203139956695135388843565621112432886386600357954527030096527908736404631555377692768829670922587913148514355170566205528913480187819629815346831264988331907002261101370580241264649114388740922744857773143657118384772499662090823771304379269546559628655645235790176704926551541511168336954080207597610485222144665332494253304905242955089230621729109769577815643360927087906111690254052857641585189404181331006503698335958898181553949452324065338347294426042487840105728554969055616299231918095389888245575371083628243581045963638756263661989138503927219458598468476632858425440373635943239836824870930954250590193094505709181631081469395743759137478264148714682412796818474716407517109910181910873084833373740341591964878297285003901567717488909808851187173344747576948107620390026875496770121373081012809344199174631979386956138607270404596264360856360462575600227054545411765146450284188897133282867145649258671148731382513045233926090122601824567429961855639461408790155610238478726483484739119656069369250254923118546315482929671226155349909946889628576466491598605274584046224275453663009082487420623884037994949242918184558128958192891225556492954942232879227790437501071268022321345114365906448445549934750665259226118408891219950108029604662059496880963964474754374406689852161

/-- Search certificate for the table of size `2 ^ 5`. -/
def OMA.cert5 : OMA.Cert :=
  (.split [] 0 1
    (.split [17039361, 17170433, 17694721, 17825793, 17956865, 18350081, 18546689, 33751323,
      33816605, 33820701, 33822749, 33751831, 33561351, 33756943, 33955075, 33955091,
      34479617, 34479633, 34479641] 0 2
      (.split [16777218, 16908290, 17039362, 17170434, 17432578, 17563650, 17629186, 17760258,
        18284546, 33554450, 33554458, 33558554, 33560594, 33823746, 33823770, 33685781,
        33689877, 33691909, 33755915, 33686038, 33690134, 33692166, 33752333, 33756429,
        33752590, 33756686] 0 4
        (.split [16777220, 16842756, 16908292, 16973828, 17498116, 17760260, 33554452,
          33560580, 33756172] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488542422967837001396170674106362294269028314766484443136
                  14048359943786524221488542422967837001396170674106362294269028314766484443136)
                (.leaf [16976386, 17238530]
                  14048359943786524221488542422967837001396170350852973647249193250335838703616
                  14048359943785290093070455737464961257946002325784710210556552922242650607616))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488536459995305670452574793913797325195537645406553378816
                  14048359943786519400674409271852591393023318453995730840817026457764438217216)
                (.leaf [16976386, 17238530]
                  14048359943786524221488536459995305670452574470660408678175702580975907639296
                  14048359943785285272256322586349715649573150105674078757104551065240604381696)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488542422967837001396170674106362294269028314766484439056
                  14048359943786524221488542422967837001055888307185423830805653707334716231681)
                (.leaf [16976386, 17238530]
                  14048359943786524221488542422967837001396170350852973647249193250335838699536
                  14048359943785290093070455737464961257605719958863771747093178314810882396161))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488536459995305670452574793913797325195537645406553374736
                  14048359943786519400674409271852591392683036087074792377353651850332670005761)
                (.leaf [16976386, 17238530]
                  14048359943786524221488536459995305670452574470660408678175702580975907635216
                  14048359943785285272256322586349715649232867738753140293641176457808836170241))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488542422967837001396170674106362294269028297242883131416
                  14048359943786524202657237215346293073238464220121555140153981432512570200066)
                (.leaf [16976386, 17238530]
                  14048359943786524221488542422967837001396170350852973647249193232812237391896
                  14048359943785290074239150529843417329788295871799903056441506039988736364546))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488536459995305670452574793913797325195537627882952067096
                  14048359943786519381843104064231047464865612000010923686701979575510523974146)
                (.leaf [16976386, 17238530]
                  14048359943786524221488536459995305670452574470660408678175702563452306327576
                  14048359943785285253425017378728171721415443651689271602989504182986690138626)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488542422967837001396170674106362294269028297242615744536
                  14048359943786524202657237215346293072898181853200616676690606825080801988611)
                (.leaf [16976386, 17238530]
                  14048359943786524221488542422967837001396170350852973647249193232811970005016
                  14048359943785290074239150529843417329448013504878964592978131432556968153091))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048359943786524221488536459995305670452574793913797325195537627882684680216
                  14048359943786519381843104064231047464525329633089985223238604968078755762691)
                (.leaf [16976386, 17238530]
                  14048359943786524221488536459995305670452574470660408678175702563452038940696
                  14048359943785285253425017378728171721075161284768333139526129575554921927171)))))
        (.split [16778240, 16843776, 16909312, 16974848, 17499136, 17761280, 33555480,
          33559552, 33754132] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913462045310319163023266949398453590827411398465046187036
                  14048359755066897576542470798916719795672928980449639050597870272191404773636)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913462045310319163023266626140132601726264467736569842716
                  14048359755065663448124384113413844052222760632127986966885394879667570938116))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913456082246802180021723164217353821769913735775017765916
                  14048359755066892755728337647801474187300076760339007597145868415189358547716)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913456082246802180021722840959032832668766805046541421596
                  14048359755065658627310250962298598443849908412017355513433393022665524712196)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913462045310319163023266949398453590827411380941579619356
                  14048359755066897576542470798916719795332646613528700587134495664759636562181)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913462045310319163023266626140132601726264450213103275036
                  14048359755065663448124384113413844051882478265207048503422020272235802726661))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913456082246802180021723164217353821769913718251551198236
                  14048359755066892755728337647801474186959794393418069133682493807757590336261)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913456082246802180021722840959032832668766787523074853916
                  14048359755065658627310250962298598443509626045096417049970018415233756500741))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913462045310319163023266949398453590826832677219647884316
                  14048359755066897557711165591295175867515222526464831896482823389937490530566)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913462045310319163023266626140132601725685746491171539996
                  14048359755065663429293078905792300124065054178143179812770347997413656695046))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913456082246802180021723164217353821769335014529619463196
                  14048359755066892736897032440179930259142370306354200443030821532935444304646)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913456082246802180021722840959032832668188083801143118876
                  14048359755065658608478945754677054515692201958032548359318346140411610469126)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913462045310319163023266949398453590825684259314668407836
                  14048359755066897557711165591295175867174940159543893433019448782505722319111)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913462045310319163023266626140132601724537328586192063516
                  14048359755065663429293078905792300123724771811222241349306973389981888483591))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048359943786498610913456082246802180021723164217353821768186596624639986716
                  14048359755066892736897032440179930258802087939433261979567446925503676093191)
                (.leaf [16976386, 17238530, 33753618]
                  14048359943786498610913456082246802180021722840959032832667039665896163642396
                  14048359755065658608478945754677054515351919591111609895854971532979842257671))))))
      (.split [16777728, 16908800, 17039872, 17170944, 17433088, 17564160, 17629696, 17760768,
        18285056, 33559040, 33559064, 33561088, 33561104, 33817116, 33823260, 33686809,
        33690881, 33690897, 33753875, 33687066, 33691138, 33691154, 33754373, 33754389,
        33754630, 33754646] 0 4
        (.split [16777220, 16842756, 16908292, 16973828, 17498116, 17760260, 33554452,
          33560580, 33756172] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199462703512289519757525031977643358346252398802678397144606
                  14021809140952418358183918952468025719625663074180818480400833504619564110856)
                (.leaf [16976386, 17238530]
                  14048249946358320199462703512289519757525031977643358346251820081432998841886
                  14021809140951184229765832266965149976175494725859166396688358112095730275336))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199265774877117952041068472997978976467848153726925937184286
                  14021809140952413537369785801352780111252810854070187026948831647617517884936)
                (.leaf [16976386, 17238530]
                  14048249946358320199265774877117952041068472997978976467847575005680538881566
                  14021809140951179408951699115849904367802642505748534943236356255093684049416)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199462703512289519757525031977643358270989682981943426551326
                  14021809140952418358183918952468025719285380707259880016937458897187795899401)
                (.leaf [16976386, 17238530]
                  14048249946358320199462703512289519757525031977643358270989104260698028248606
                  14021809140951184229765832266965149975835212358938227933224983504663962063881))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199265774877117952041068472997978976392585437906190966591006
                  14021809140952413537369785801352780110912528487149248563485457040185749673481)
                (.leaf [16976386, 17238530]
                  14048249946358320199265774877117952041068472997978976392584859184945568288286
                  14021809140951179408951699115849904367462360138827596479772981647661915837961))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199462703512289519757525031654389969699232563738247751405086
                  14021809140952418339352613744846481791467956620196011326285786622365649867786)
                (.leaf [16976386, 17238530]
                  14048249946358320199462703512289519757525031654389969699231985017002353102366
                  14021809140951184210934527059343606048017788271874359242573311229841816032266))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199265774877117952041068472674725587820828318662495291444766
                  14021809140952413518538480593731236183095104400085379872833784765363603641866)
                (.leaf [16976386, 17238530]
                  14048249946358320199265774877117952041068472674725587820827739941249893142046
                  14021809140951179390120393908228360439644936051763727789121309372839769806346)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199462703512289519757525031654385037281888536051214950207006
                  14021809140952418339352613744846481791127674253275072862822412014933881656331)
                (.leaf [16976386, 17238530]
                  14048249946358320199462703512289519757525031654385037281887957329969551904286
                  14021809140951184210934527059343606047677505904953420779109936622410047820811))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  14048249946358320199265774877117952041068472674720655403484290975462490246686
                  14021809140952413518538480593731236182754822033164441409370410157931835430411)
                (.leaf [16976386, 17238530]
                  14048249946358320199265774877117952041068472674720655403483712254217091943966
                  14021809140951179390120393908228360439304653684842789325657934765408001594891)))))
        (.split [16778240, 16843776, 16909312, 16974848, 17499136, 17761280, 33555480,
          33559552, 33754132] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550995067386364770881227290428908482619290037795738643467806
                  14021808952232791713237847328416908513902421380524095236729675462044484441356)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550995067386364770881227290428908482619288310674111732256286
                  14021808952231557584819760642914032770452253032202443153017200069520650605836))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550407358351199081815973259228354889381497734440034140294686
                  14021808952232786892423714177301662905529569160413463783277673605042438215436)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550407358351199081815973259228354889381496007318407229083166
                  14021808952231552764005627491798787162079400812091811699565198212518604379916)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550995067386364770881227290105657579561091540414079326096926
                  14021808952232791713237847328416908513562139013603156773266300854612716229901)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550995067386364770881227290105657579561089813292452414885406
                  14021808952231557584819760642914032770111970665281504689553825462088882394381))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550407358351199081815973258905103986323299237058374822923806
                  14021808952232786892423714177301662905189286793492525319814298997610670003981)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550407358351199081815973258905103986323297509936747911712286
                  14021808952231552764005627491798787161739118445170873236101823605086836168461))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550995067386364770881216614906204601667470732118920010272286
                  14021808952232791694406542120795364585744714926539288082614628579790570198286)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550995067386364770881216614906204601667469004997293099060766
                  14021808952231557565988455435292488842294546578217635998902153187266736362766))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550407358351199081815962583705651008429678428763215507099166
                  14021808952232786873592408969680118977371862706428656629162626722788523972366)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550407358351199081815962583705651008429676701641588595887646
                  14021808952231552745174322284177243233921694358107004545450151330264690136846)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550995067386364770881195430335021779570746327693896792280606
                  14021808952232791694406542120795364585404432559618349619151253972358801986831)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550995067386364770881195430335021779570744600572269881069086
                  14021808952231557565988455435292488841954264211296697535438778579834968151311))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  14048249944679905550407358351199081815941399134468186332954024338192289107486
                  14021808952232786873592408969680118977031580339507718165699252115356755760911)
                (.leaf [16976386, 17238530, 33753618]
                  14048249944679905550407358351199081815941399134468186332952297216565377895966
                  14021808952231552745174322284177243233581411991186066081986776722832921925391)))))))
    (.split [17039616, 17170688, 17694976, 17826048, 17957120, 18350336, 18546944, 33757953,
      33824000, 33824016, 33824024, 33756931, 33556251, 33754903, 33948445, 33952541,
      34472222, 34476318, 34478366] 0 2
      (.split [16777218, 16908290, 17039362, 17170434, 17432578, 17563650, 17629186, 17760258,
        18284546, 33554450, 33554458, 33558554, 33560594, 33823746, 33823770, 33685781,
        33689877, 33691909, 33755915, 33686038, 33690134, 33692166, 33752333, 33756429,
        33752590, 33756686] 0 4
        (.split [16777220, 16842756, 16908292, 16973828, 17498116, 17760260, 33554452,
          33560580, 33756172] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023558168031805990206876616594046356859390730421727072031
                  54876406030416110240189618839718113286703791695727977711988391854556579856)
                (.leaf [16976386, 17238530]
                  13594163321898256688096183598300730786641457445166849965220588182724871130911
                  54876406029181981822102933336842369836535443374075893999512999330722744336))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023558168031805990206876293340657709839555665991081332511
                  54876406030411289426056467724472504913851571585096524259986534852510353936)
                (.leaf [16976386, 17238530]
                  13594163321898256688096183598300730786641457121913461318200753118294225391391
                  54876406029177161007969782221596761463683223263444440547511142328676518416)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023558168031804601854819579165115426290992408807424331551
                  54876406030416110240189618839718112946421424774789514248613784422788368401)
                (.leaf [16976386, 17238530]
                  13594163321898256688096183598300729398289400407737919034652189861110568390431
                  54876406029181981822102933336842369496253076453137430536138391898954532881))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023558168031804601854819255911726779271157344376778592031
                  54876406030411289426056467724472504573569204664158060796611927420742142481)
                (.leaf [16976386, 17238530]
                  13594163321898256688096183598300729398289400084484530387632354796679922650911
                  54876406029177161007969782221596761123400856342505977084136534896908306961))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023552205059274659263280736401481387785900061061796007711
                  54876406030416091408884411218174185128997337710920823596941509600642336786)
                (.leaf [16976386, 17238530]
                  13594163321898256688096177635328199455697861564974284996147097513364940066591
                  54876406029181962990797725715298441678828989389268739884466117076808501266))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023552205059274659263280413148092740766064996631150268191
                  54876406030411270594751260102928576756145117600289370144939652598596110866)
                (.leaf [16976386, 17238530]
                  13594163321898256688096177635328199455697861241720896349127262448934294327071
                  54876406029177142176664574600052833305976769278637286432464260074762275346)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023552204968287618853275793984015657233494746117395910431
                  54876406030416091408884411218174184788714970789982360133566902168874125331)
                (.leaf [16976386, 17238530]
                  13594163321898256688096177635237212415287856622556819265594692198420539969311
                  54876406029181962990797725715298441338546622468330276421091509645040289811))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  13594273319326460710023552204968287618853275470730627010213659681686750170911
                  54876406030411270594751260102928576415862750679350906681565045166827899411)
                (.leaf [16976386, 17238530]
                  13594163321898256688096177635237212415287856299303430618574857133989894229791
                  54876406029177142176664574600052832965694402357698822969089652642994063891)))))
        (.split [16778240, 16843776, 16909312, 16974848, 17499136, 17761280, 33555480,
          33559552, 33754132] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099350013449427047499882979285588444858694621766334240198431
                  54876217310789465294117994788600907563462098039004734040830349279476910356)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039530089094355420180129909286357835581719781171282615668511
                  54876217309555336876031309285725164113293749717352650328354956755643074836))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099350013449427047499882978962330123869593474835605763854111
                  54876217310784644479984843673355299190609877928373280588828492277430684436)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039530089094355420180129908963099514592618634240554139324191
                  54876217309550516061898158170479555740441529606721196876353099753596848916)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099350007486500367189799073014554327376259901570129464856351
                  54876217310789465294117994788600907223179731118066270577455741847708698901)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039530083131428739870046003015323718099285060975077840326431
                  54876217309555336876031309285725163773011382796414186864980349323874863381))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099350007486500367189799072691296006387158754639400988512031
                  54876217310784644479984843673355298850327511007434817125453884845662472981)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039530083131428739870046002692065397110183914044349363982111
                  54876217309550516061898158170479555400159162685782733412978492321828637461))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099153084814255479783426420305924062980290376690581780238111
                  54876217310789446462812787167056979405755644054197579925783467025562667286)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039333160459183852463673350306693453703315536095530155708191
                  54876217309555318044726101664181235955587295732545496213308074501728831766))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435099153084814255479783426419982665741991189229759853303893791
                  54876217310784625648679636051811371032903423943566126473781610023516441366)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842039333160459183852463673349983435132714214389164801679363871
                  54876217309550497230592950548935627582735075621914042761306217499682605846)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435098762298451334678124545041814000734138467598214424961683231
                  54876217310789446462812787167056979065473277133259116462408859593794455831)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842038942374096263050804791971814770124861492757619373337153311
                  54876217309555318044726101664181235615304928811607032749933467069960620311))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  13594273319326435098762298451334678124545041490742413149366451283696485338911
                  54876217310784625648679636051811370692621057022627663010407002591748229911)
                (.leaf [16976386, 17238530, 33753618]
                  13594163320219842038942374096263050804791971491511803872391610688644860808991
                  54876217309550497230592950548935627242452708700975579297931610067914394391))))))
      (.split [16777728, 16908800, 17039872, 17170944, 17433088, 17564160, 17629696, 17760768,
        18285056, 33559040, 33559064, 33561088, 33561104, 33817116, 33823260, 33686809,
        33690881, 33690897, 33753875, 33687066, 33691138, 33691154, 33754373, 33754389,
        33754630, 33754646] 0 4
        (.split [16777220, 16842756, 16908292, 16973828, 17498116, 17760260, 33554452,
          33560580, 33756172] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12686100070406333687093589658159743978714655361730261482372122197530460491551
                  28325603196310246935566148339906831516196191770184163843793581707636247576)
                (.leaf [16976386, 17238530]
                  12686100070406333686896661022988176262258096382065879603967877121778000531231
                  28325603195076118517479462837031088066027843448532080131318189183802412056))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12686100070406333687093589658159743978703979839026380530552816520711827296031
                  28325603196305426121432997224661223143343971659552710391791724705590021656)
                (.leaf [16976386, 17238530]
                  12686100070406333686896661022988176262247420859361998652148571444959367335711
                  28325603195071297703346311721785479693175623337900626679316332181756186136)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12686100070406308076518509280502227528693808674451283784761908784269647875871
                  28325603196310246935566148339906831175913824849245700380418974275868036121)
                (.leaf [16976386, 17238530]
                  12686100070406308076321580645330659812237249694786901906357663708517187915551
                  28325603195076118517479462837031087725745476527593616667943581752034200601))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12686100070406308076518509280502227528683133151747402832942603107451014680351
                  28325603196305426121432997224661222803061604738614246928417117273821810201)
                (.leaf [16976386, 17238530]
                  12686100070406308076321580645330659812226574172083020954538358031698554720031
                  28325603195071297703346311721785479352893256416962163215941724749987974681))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12685990072978129665166215088428668775149236190303065090733319649833604550431
                  28325603196310228104260940718362903358489737785377009728746699453722004506)
                (.leaf [16976386, 17238530]
                  12685990072978129664969286453257101058692677210638683212329074574081144590111
                  28325603195076099686174255215487159908321389463724926016271306929888168986))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12685990072978129665166215088428668775138560667599184138914013973014971354911
                  28325603196305407290127789603117294985637517674745556276744842451675778586)
                (.leaf [16976386, 17238530]
                  12685990072978129664969286453257101058682001687934802260509768897262511394591
                  28325603195071278872041104100241551535469169353093472564269449927841943066)))
            (.split [] 1 9
              (.split [16974089, 17236233, 33755401] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12685990071299715016698584925430600208940738675220674507787068189218023345951
                  28325603196310228104260940718362903018207370864438546265372092021953793051)
                (.leaf [16976386, 17238530]
                  12685990071299715016501656290259032492484179695556292629382823113465563385631
                  28325603195076099686174255215487159568039022542786462552896699498119957531))
              (.split [16976129, 17238273] 2 10
                (.leaf [16974346, 17236490, 33755658]
                  12685990071299715016698584925430600208930063152516793555967762512399390150431
                  28325603196305407290127789603117294645355150753807092813370235019907567131)
                (.leaf [16976386, 17238530]
                  12685990071299715016501656290259032492473504172852411677563517436646930190111
                  28325603195071278872041104100241551195186802432155009100894842496073731611)))))
        (.split [16778240, 16843776, 16909312, 16974848, 17499136, 17761280, 33555480,
          33559552, 33754132] 0 8
          (.split [16973832, 17235976, 33755144] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  10869753572566079842199366548809966117816258227856324725666381741262271614751
                  28325414476683601989494524288789625792954498113460920172635539132556578076)
                (.leaf [16976386, 17238530, 33753618]
                  10869753572566079841611657513644277052562227027302731487874078385557768441631
                  28325414475449473571407838785913882342786149791808836460160146608722742556))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  10869753572566079842199366548809966117784398457220524735321169021079737798431
                  28325414476678781175361373173544017420102278002829466720633682130510352156)
                (.leaf [16976386, 17238530, 33753618]
                  10869753572566079841611657513644277052530367256666931497528865665375234625311
                  28325414475444652757274687670668273969933929681177383008158289606676516636)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  10869643575983677867589004307388411077723109788307080760130658838532454813471
                  28325414476683601989494524288789625452672131192522456709260931700788366621)
                (.leaf [16976386, 17238530, 33753618]
                  10869643575983677867001295272222722012469078587753487522338355482827951640351
                  28325414475449473571407838785913882002503782870870372996785539176954531101))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  10869643575983677867589004307388411077691250017671280769785446118349920997151
                  28325414476678781175361373173544017079819911081891003257259074698742140701)
                (.leaf [16976386, 17238530, 33753618]
                  10869643575983677867001295272222722012437218817117687531993142762645417824031
                  28325414475444652757274687670668273629651562760238919544783682174908305181))))
          (.split [16975872, 17238016, 33753104] 0 16
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  7237061438771252699213532318245920955333970379217350342703406177081919737631
                  28325414476683583158189316667245697635248044128653766057588656878642335006)
                (.leaf [16976386, 17238530, 33753618]
                  7237061438771252698625823283080231890079939178663757104911102821377416564511
                  28325414475449454740102631164369954185079695807001682345113264354808499486))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  7237061438771252699213532318245920955302110608581550352358193456899385921311
                  28325414476678762344056165552000089262395824018022312605586799876596109086)
                (.leaf [16976386, 17238530, 33753618]
                  7237061438771252698625823283080231890048079408027957114565890101194882748191
                  28325414475444633925969480049124345812227475696370228893111407352762273566)))
            (.split [] 1 9
              (.split [16974089, 17236233] 2 10
                (.leaf [16974346, 17236490]
                  28325414475444634513678515214813410757836079964824993567252875808031051551
                  28325414476683583158189316667245697294965677207715302594214049446874123551)
                (.leaf [16976386, 17238530, 33753618]
                  28325414475444633925969480049124345503804879411231755774949520103527878431
                  28325414475449454740102631164369953844797328886063218881738656923040288031))
              (.split [16976129, 17238273, 33753361] 2 10
                (.leaf [16974346, 17236490]
                  28325414475444634513678515214813410725976309329025003222040155625497235231
                  28325414476678762344056165552000088922113457097083849142212192444827897631)
                (.leaf [16976386, 17238530, 33753618]
                  28325414475444633925969480049124345471945108775431765429736799920994062111
                  28325414475444633925969480049124345471945108775431765429736799920994062111))))))))
theorem OMA.tok0 : OMA.tabOK (2 ^ 0) OMA.tab0 = true := by decide +kernel

theorem OMA.tok1 : OMA.tabOK (2 ^ 1) OMA.tab1 = true := by decide +kernel

theorem OMA.tok2 : OMA.tabOK (2 ^ 2) OMA.tab2 = true := by decide +kernel

theorem OMA.tok3 : OMA.tabOK (2 ^ 3) OMA.tab3 = true := by decide +kernel

theorem OMA.tok4 : OMA.tabOK (2 ^ 4) OMA.tab4 = true := by decide +kernel

theorem OMA.tok5 : OMA.tabOK (2 ^ 5) OMA.tab5 = true := by decide +kernel

theorem OMA.chk0 : OMA.check (2 ^ 0) OMA.tab0 OMA.cert0 0 [] = true := by decide +kernel

theorem OMA.chk1 : OMA.check (2 ^ 1) OMA.tab1 OMA.cert1 0 [] = true := by decide +kernel

theorem OMA.chk2 : OMA.check (2 ^ 2) OMA.tab2 OMA.cert2 0 [] = true := by decide +kernel

theorem OMA.chk3 : OMA.check (2 ^ 3) OMA.tab3 OMA.cert3 0 [] = true := by decide +kernel

theorem OMA.chk4 : OMA.check (2 ^ 4) OMA.tab4 OMA.cert4 0 [] = true := by decide +kernel

theorem OMA.chk5 : OMA.check (2 ^ 5) OMA.tab5 OMA.cert5 0 [] = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_284241.main := by
  intro n op hn h0 hsd
  interval_cases n
  · exact (OMA.main_gen 0 OMA.tab0 OMA.cert0 OMA.tok0 OMA.chk0 op h0 hsd).trans (by decide +kernel)
  · exact (OMA.main_gen 1 OMA.tab1 OMA.cert1 OMA.tok1 OMA.chk1 op h0 hsd).trans (by decide +kernel)
  · exact (OMA.main_gen 2 OMA.tab2 OMA.cert2 OMA.tok2 OMA.chk2 op h0 hsd).trans (by decide +kernel)
  · exact (OMA.main_gen 3 OMA.tab3 OMA.cert3 OMA.tok3 OMA.chk3 op h0 hsd).trans (by decide +kernel)
  · exact (OMA.main_gen 4 OMA.tab4 OMA.cert4 OMA.tok4 OMA.chk4 op h0 hsd).trans (by decide +kernel)
  · exact (OMA.main_gen 5 OMA.tab5 OMA.cert5 OMA.tok5 OMA.chk5 op h0 hsd).trans (by decide +kernel)
