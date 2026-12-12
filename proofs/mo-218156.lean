import OMAStatements.S_mo_218156
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_218156

open Set Polynomial

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n + 1 := by
  simp [unary]

@[simp] theorem length_query (i n k : ℕ) : (query i n k).length = i + n + k + 3 := by
  simp [query]
  omega

@[simp] theorem length_pairCode (x w : Word) :
    (pairCode x w).length = 2 * x.length + w.length + 1 := by
  simp [pairCode]
  omega

private theorem eval_mono_nat (p : Bound) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y h
    simp only [eval_add]
    exact add_le_add (hp h) (hq h)
  | monomial k c =>
    intro x y h
    simp only [eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h _)

def rowSize (row : Row) : ℕ :=
  1 + row.negative.length +
    (row.best.map fun p => (pairCode p.1 p.2).length + 1).getD 0 +
    (row.preferred.map fun p => (pairCode p.1 p.2).length + 1).getD 0

def tableSize (t : Table) : ℕ := t.budget + 1 + (t.rows.map rowSize).sum

structure TableCodec where
  encode : Table → Word
  decode : Word → Option Table
  decode_encode : ∀ t, decode (encode t) = some t
  size_le_length : ∀ t, tableSize t ≤ (encode t).length
  length_le_size : ∃ p : Bound, ∀ t, (encode t).length ≤ p.eval (tableSize t)

private theorem p_in_np (M : Runtime) (A : Language) (hA : M.pDec A) : InNP M A := by
  refine ⟨fun x _ => x ∈ A, M.decision_rel A hA, 0, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    exact ⟨[], by simp, hx⟩
  · rintro ⟨_, _, hx⟩
    exact hx

private theorem sampled_in_np (M : Runtime) (A : Language) (h : Samplable M A) : InNP M A := by
  obtain ⟨W, f, hW, hf, ⟨p, hlen⟩, rfl⟩ := h
  refine ⟨fun z w => w ∈ W ∧ f w = z, M.diagonal_rel W hW f hf, p, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hlen w hw).1, hw, rfl⟩
  · rintro ⟨w, _, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

private theorem tagged_complete (M : Runtime) (C : Language) (hC : NPComplete M C)
    (bounded_rel : ∀ V, M.pRel V → ∀ p : Bound,
      M.pRel (fun x w => w.length ≤ p.eval x.length ∧ V x w)) (flag : Bool) :
    let D : Language := if flag then {[]} ∪ List.cons true '' C else
      Set.range (List.cons false) ∪ List.cons true '' C
    NPComplete M D := by
  obtain ⟨⟨V, hV, p, hp⟩, hC⟩ := hC
  let R (x w : Word) := (if flag then x = [] else ∃ y, x = false :: y) ∨
    ∃ y, x = true :: y ∧ w.length ≤ p.eval y.length ∧ V y w
  have hR : M.pRel R := by
    cases flag
    · exact M.dense_tag_rel _ (bounded_rel V hV p)
    · have h := M.tag_rel _ (bounded_rel V hV p) true true
      simpa only [R, Bool.true_eq, and_true, if_true] using h
  refine ⟨⟨R, hR, p, fun x => ⟨?_, ?_⟩⟩, ?_⟩
  · intro hx
    have hx' :
        (if flag then x = [] else ∃ y, x = false :: y) ∨ ∃ y ∈ C, x = true :: y := by
      cases flag <;> simpa [eq_comm] using hx
    rcases hx' with h | ⟨y, hy, rfl⟩
    · exact ⟨[], by simp, Or.inl h⟩
    · obtain ⟨w, hw, hv⟩ := (hp y).1 hy
      refine ⟨w, hw.trans (eval_mono_nat p (by simp)), Or.inr ⟨y, rfl, hw, hv⟩⟩
  · rintro ⟨w, _, hpw | ⟨y, rfl, hw, hv⟩⟩
    · cases flag <;> simp_all [eq_comm]
    · have hy := (hp y).2 ⟨w, hw, hv⟩
      cases flag <;> simp [hy]
  · intro A hA
    obtain ⟨f, hf, hA'⟩ := hC A hA
    refine ⟨List.cons true ∘ f, M.compose _ _ (M.prepend true) hf, fun x => ?_⟩
    cases flag <;> simpa using hA' x

private theorem no_strict_universal (M : Runtime) (C : Language) (hC : NPComplete M C)
    (bounded_rel : ∀ V, M.pRel V → ∀ p : Bound,
      M.pRel (fun x w => w.length ≤ p.eval x.length ∧ V x w)) : ¬ StrictUniversal M := by
  rintro ⟨W, _, hW⟩
  let D : Language := {[]} ∪ List.cons true '' C
  have hD : NPComplete M D := tagged_complete M C hC bounded_rel true
  obtain ⟨f, _, _, he, _, hlt⟩ := hW D hD
  have h0 : ([] : Word) ∈ f '' W := he ▸ (by simp [D] : ([] : Word) ∈ D)
  obtain ⟨w, hw, heq⟩ := h0
  have hc := hlt w hw
  rw [heq] at hc
  simp at hc

private theorem universal_forces_dense (M : Runtime) (C₀ : Language) (hC₀ : NPComplete M C₀)
    (bounded_rel : ∀ V, M.pRel V → ∀ p : Bound,
      M.pRel (fun x w => w.length ≤ p.eval x.length ∧ V x w)) (hU : Universal M) :
    ∀ C : Language, NPComplete M C → LengthDense C := by
  intro C hC
  let D : Language := Set.range (List.cons false) ∪ List.cons true '' C₀
  have hD : NPComplete M D := tagged_complete M C₀ hC₀ bounded_rel false
  obtain ⟨W, _, hW⟩ := hU
  obtain ⟨f, _, ⟨p, hp⟩, hf⟩ := hW C hC
  obtain ⟨g, _, ⟨q, hq⟩, hg⟩ := hW D hD
  refine ⟨p.comp (q.comp (q.comp p + 1)), fun n => ?_⟩
  let y : Word := false :: List.replicate (q.eval (p.eval n)) false
  have hy : y ∈ D := Or.inl ⟨_, rfl⟩
  rw [hg] at hy
  obtain ⟨w, hw, hwg⟩ := hy
  refine ⟨f w, hf.symm ▸ (show f w ∈ f '' W from ⟨w, hw, rfl⟩), ?_, ?_⟩
  · by_contra! h
    have hwlen := (hp w hw).1.trans (eval_mono_nat p h.le)
    have hgy := (hq w hw).2.trans (eval_mono_nat q hwlen)
    simp [y, hwg] at hgy
  · simp only [eval_comp, eval_add, eval_one]
    refine (hp w hw).2.trans (eval_mono_nat p ?_)
    have hgw := (hq w hw).1
    simpa [hwg, y] using hgw

private theorem no_universal_if_p_eq_np (M : Runtime) (C₀ : Language) (hC₀ : NPComplete M C₀)
    (bounded_rel : ∀ V, M.pRel V → ∀ p : Bound,
      M.pRel (fun x w => w.length ≤ p.eval x.length ∧ V x w))
    (hp : ∀ A : Language, InNP M A → M.pDec A) : ¬ Universal M := by
  intro hu
  let S : Language := {[true]}
  have hS : NPComplete M S := by
    refine ⟨p_in_np M S (M.finite_language _ (finite_singleton _)), ?_⟩
    intro A hA
    obtain ⟨f, hf, he⟩ := M.decision_map A (hp A hA)
    exact ⟨f, hf, he⟩
  obtain ⟨_, h⟩ := universal_forces_dense M C₀ hC₀ bounded_rel hu S hS
  obtain ⟨x, hx, hlen, _⟩ := h 2
  simp [S] at hx
  simp [hx] at hlen

private theorem unary_cancel {i j : ℕ} {x y : Word} (h : unary i ++ x = unary j ++ y) :
    i = j ∧ x = y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [unary] at h ⊢; exact h
    | succ j => simp [unary, List.replicate_succ] at h
  | succ i ih =>
    cases j with
    | zero => simp [unary, List.replicate_succ] at h
    | succ j =>
      have he : unary i ++ x = unary j ++ y := by
        simpa only [unary, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using h
      obtain ⟨rfl, rfl⟩ := ih he
      simp

private theorem query_inj {i n k j m l : ℕ} (h : query i n k = query j m l) :
    i = j ∧ n = m ∧ k = l := by
  have h' : unary i ++ (unary n ++ unary k) = unary j ++ (unary m ++ unary l) := by
    simpa only [query, List.append_assoc] using h
  obtain ⟨hij, htail⟩ := unary_cancel h'
  obtain ⟨hnm, htail⟩ := unary_cancel htail
  exact ⟨hij, hnm, (unary_cancel (by simpa using htail : unary k ++ [] = unary l ++ [])).1⟩

def Longer {M : Runtime} (V : BoundedVerifier M) : Language :=
  {q | ∃ i N k x w, q = query i N k ∧ k < x.length + 1 ∧ V.accept i N x w}

private theorem longer_query {M : Runtime} (V : BoundedVerifier M) (i N k : ℕ) :
    query i N k ∈ Longer V ↔ ∃ x w, k < x.length + 1 ∧ V.accept i N x w := by
  constructor
  · rintro ⟨j, N', l, x, w, h, hx, hw⟩
    obtain ⟨rfl, rfl, rfl⟩ := query_inj h
    exact ⟨x, w, hx, hw⟩
  · rintro ⟨x, w, hx, hw⟩
    exact ⟨i, N, k, x, w, rfl, hx, hw⟩

private theorem longer_np {M : Runtime} (V : BoundedVerifier M) : InNP M (Longer V) := by
  refine ⟨_, V.test_longer, 3 * X + 1, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨i, N, k, x, w, hq, hx, hw⟩
    refine ⟨pairCode x w, ?_, i, N, k, x, w, hq, rfl, hx, hw⟩
    have hl := V.acceptance_lengths i N x w hw
    rw [hq]
    simp
    omega
  · rintro ⟨z, _, i, N, k, x, w, hq, _, hx, hw⟩
    exact ⟨i, N, k, x, w, hq, hx, hw⟩

def OptionAccepted {M : Runtime} (V : BoundedVerifier M) (i N : ℕ) :
    Option (Word × Word) → Prop
  | none => True
  | some (x, w) => V.accept i N x w

def ValidRow {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (i N : ℕ) (r : Row) : Prop :=
  OptionAccepted V i N r.best ∧
  OptionAccepted V i N r.preferred ∧
  r.negative.length ≤ p.eval (query i N (rank r)).length ∧
  R (query i N (rank r)) r.negative

def ValidTable {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (t : Table) : Prop :=
  t.rows.length = t.budget + 1 ∧
    ∀ i r, t.rows[i]? = some r → ValidRow V R p i t.budget r

def WitnessSet {M : Runtime} (V : BoundedVerifier M) (codec : TableCodec)
    (R : Word → Word → Prop) (p : Bound) : Language :=
  codec.encode '' {t | ValidTable V R p t}

def extract (codec : TableCodec) (i : ℕ) (guard : Bound) (fallback : Word) (w : Word) : Word :=
  ((codec.decode w).map (chooseOutput i guard fallback)).getD fallback

structure TableOperations (M : Runtime) (V : BoundedVerifier M) (codec : TableCodec) : Prop where
  validate : ∀ R, M.pRel R → ∀ p, M.pDec (WitnessSet V codec R p)
  read : ∀ i guard fallback, M.pMap (extract codec i guard fallback)

private theorem valid_max {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (hR : ∀ q, q ∈ (Longer V)ᶜ ↔ ∃ w, w.length ≤ p.eval q.length ∧ R q w)
    {i N : ℕ} {r : Row} (hr : ValidRow V R p i N r) :
    ∀ x w, V.accept i N x w → x.length + 1 ≤ rank r := by
  obtain ⟨_, _, hn, hR'⟩ := hr
  have hv := (hR _).2 ⟨r.negative, hn, hR'⟩
  intro x w h
  by_contra! hN
  exact hv ((longer_query V i N (rank r)).2 ⟨x, w, hN, h⟩)

private theorem make_row {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (hR : ∀ q, q ∈ (Longer V)ᶜ ↔ ∃ w, w.length ≤ p.eval q.length ∧ R q w)
    (i N : ℕ) (pref : Option (Word × Word)) (hpref : OptionAccepted V i N pref) :
    ∃ r, ValidRow V R p i N r ∧ r.preferred = pref := by
  classical
  let P (k : ℕ) := ∃ x w, x.length + 1 = k ∧ V.accept i N x w
  let k := Nat.findGreatest P (N + 1)
  have hmax (x w : Word) (h : V.accept i N x w) : x.length + 1 ≤ k :=
    Nat.le_findGreatest (Nat.succ_le_succ (V.acceptance_lengths i N x w h).1) ⟨x, w, rfl, h⟩
  have hnq : query i N k ∈ (Longer V)ᶜ := by
    intro h
    obtain ⟨x, w, hlt, hw⟩ := (longer_query V i N k).1 h
    exact (not_lt_of_ge (hmax x w hw)) hlt
  obtain ⟨z, hz, hRz⟩ := (hR _).1 hnq
  by_cases hk : k = 0
  · refine ⟨⟨none, z, pref⟩, ⟨trivial, hpref, ?_, ?_⟩, rfl⟩
    · simpa [rank, hk] using hz
    · simpa [rank, hk] using hRz
  · have hk' : 0 < k := Nat.pos_of_ne_zero hk
    obtain ⟨a, ha, hN, hp⟩ := (Nat.findGreatest_pos (P := P)).1 hk'
    obtain ⟨x', w', hx', hw'⟩ := hp
    obtain ⟨x, w, hx, hw⟩ := Nat.findGreatest_spec hN (show P a from ⟨x', w', hx', hw'⟩)
    refine ⟨⟨some (x,w), z, pref⟩, ⟨hw, hpref, ?_, ?_⟩, rfl⟩
    · simpa [rank, hx] using hz
    · simpa [rank, hx] using hRz

private theorem make_table {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (hR : ∀ q, q ∈ (Longer V)ᶜ ↔ ∃ w, w.length ≤ p.eval q.length ∧ R q w)
    (N : ℕ) (pref : Fin (N + 1) → Option (Word × Word))
    (hpref : ∀ i, OptionAccepted V i.val N (pref i)) :
    ∃ t, t.budget = N ∧ ValidTable V R p t ∧
      ∀ i : Fin (N + 1), ∃ r, t.rows[i.val]? = some r ∧ r.preferred = pref i := by
  classical
  choose row hrow hsel using fun i : Fin (N + 1) =>
    make_row V R p hR i.val N (pref i) (hpref i)
  refine ⟨⟨N, List.ofFn row⟩, rfl, ⟨by simp, ?_⟩, ?_⟩
  · intro i r hr
    change (List.ofFn row)[i]? = some r at hr
    have hi : i < N + 1 := by
      simpa only [List.length_ofFn] using ((List.getElem?_eq_some_iff.mp hr).choose)
    rw [List.getElem?_ofFn, dif_pos hi, Option.some.injEq] at hr
    rw [← hr]
    exact hrow ⟨i, hi⟩
  · intro i
    refine ⟨row i, ?_, hsel i⟩
    change (List.ofFn row)[i.val]? = some (row i)
    rw [List.getElem?_ofFn, dif_pos i.isLt]

private theorem pair_option_bound {M : Runtime} (V : BoundedVerifier M)
    (i N : ℕ) (p : Option (Word × Word)) (hp : OptionAccepted V i N p) :
    (p.map fun x => (pairCode x.1 x.2).length + 1).getD 0 ≤ 3 * N + 2 := by
  cases p with
  | none => simp
  | some x =>
    obtain ⟨x, w⟩ := x
    have h := V.acceptance_lengths i N x w hp
    simp only [Option.map_some, Option.getD_some, length_pairCode]
    omega

private theorem rank_le {M : Runtime} (V : BoundedVerifier M)
    (i N : ℕ) (r : Row) (hr : OptionAccepted V i N r.best) : rank r ≤ N + 1 := by
  unfold rank
  cases h : r.best with
  | none => simp
  | some x =>
    obtain ⟨x, w⟩ := x
    rw [h] at hr
    simpa only [Option.map_some, Option.getD_some, Nat.add_le_add_iff_right] using
      (V.acceptance_lengths i N x w hr).1

private theorem valid_row_size {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) {i N : ℕ} {r : Row} (hi : i ≤ N) (hr : ValidRow V R p i N r) :
    rowSize r ≤ 6 * N + 5 + p.eval (3 * N + 4) := by
  have hn := rank_le V i N r hr.1
  have hq : (query i N (rank r)).length ≤ 3 * N + 4 := by simp; omega
  have hnc : r.negative.length ≤ p.eval (3 * N + 4) := hr.2.2.1.trans (eval_mono_nat p hq)
  have hbest := pair_option_bound V i N r.best hr.1
  have hpref := pair_option_bound V i N r.preferred hr.2.1
  unfold rowSize
  omega

private theorem sum_map_le_mul_length {α : Type*} (l : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

noncomputable def tableSizeBound (p : Bound) : Bound :=
  X + 1 + (X + 1) * (6 * X + 5 + p.comp (3 * X + 4))

private theorem valid_table_size {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (p : Bound) (t : Table) (ht : ValidTable V R p t) :
    tableSize t ≤ (tableSizeBound p).eval t.budget := by
  have hrow (r : Row) (hr : r ∈ t.rows) :
      rowSize r ≤ 6 * t.budget + 5 + p.eval (3 * t.budget + 4) := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hil := (List.getElem?_eq_some_iff.mp hi).choose
    rw [ht.1] at hil
    exact valid_row_size V R p (Nat.lt_succ_iff.mp hil) (ht.2 i r hi)
  have hs := sum_map_le_mul_length t.rows rowSize _ hrow
  unfold tableSize tableSizeBound
  simp only [eval_add, eval_mul, eval_X, eval_one, eval_comp, eval_ofNat]
  rw [ht.1] at hs
  omega

private theorem budget_le_size (t : Table) : t.budget ≤ tableSize t := by
  unfold tableSize
  omega

private theorem choose_preferred (i : ℕ) (guard : Bound) (fallback : Word)
    (t : Table) (r : Row) (x w : Word) (hr : t.rows[i]? = some r)
    (hp : r.preferred = some (x, w)) (hg : t.budget ≤ guard.eval x.length) :
    chooseOutput i guard fallback t = x := by
  simp [chooseOutput, hr, hp, Option.filter_some, hg]

private theorem dense_has_accept {M : Runtime} (V : BoundedVerifier M)
    {C : Language} (i : ℕ) (density time : Bound)
    (hd : ∀ n : ℕ, ∃ x ∈ C, n ≤ x.length ∧ x.length ≤ density.eval n)
    (ht : ∀ x ∈ C, ∃ w, V.accept i (time.eval x.length) x w)
    (n N : ℕ) (hb : (time.comp density).eval n ≤ N) :
    ∃ x w, n ≤ x.length ∧ V.accept i N x w := by
  obtain ⟨x, hx, hl, hu⟩ := hd n
  obtain ⟨w, hw⟩ := ht x hx
  rw [eval_comp] at hb
  exact ⟨x, w, hl, V.acceptance_mono i x w ((eval_mono_nat time hu).trans hb) hw⟩

private theorem choose_output_bound {M : Runtime} (V : BoundedVerifier M)
    (R : Word → Word → Prop) (p : Bound)
    (hR : ∀ q, q ∈ (Longer V)ᶜ ↔ ∃ w, w.length ≤ p.eval q.length ∧ R q w)
    (C : Language) (i : ℕ) (density time guard : Bound)
    (hs : ∀ x, x ∈ C ↔ ∃ N w, V.accept i N x w)
    (hd : ∀ n : ℕ, ∃ x ∈ C, n ≤ x.length ∧ x.length ≤ density.eval n)
    (ht : ∀ x ∈ C, ∃ w, V.accept i (time.eval x.length) x w)
    (fallback : Word) (hfb : fallback ∈ C) :
    ∃ q : Bound, ∀ t, ValidTable V R p t →
      chooseOutput i guard fallback t ∈ C ∧
      t.budget ≤ q.eval (chooseOutput i guard fallback t).length := by
  let ρ := time.comp density
  let q := guard + ρ.comp (X + 1) + Polynomial.C (i + ρ.eval 0)
  have guard_le (n : ℕ) : guard.eval n ≤ q.eval n := by
    dsimp [q]
    simp only [eval_add, eval_comp, eval_X, eval_one, eval_C]
    omega
  have next_le (n : ℕ) : ρ.eval (n + 1) ≤ q.eval n := by
    dsimp [q]
    simp only [eval_add, eval_comp, eval_X, eval_one, eval_C]
    omega
  have base_le (n : ℕ) : i + ρ.eval 0 ≤ q.eval n := by
    dsimp [q]
    simp only [eval_add, eval_comp, eval_X, eval_one, eval_C]
    omega
  refine ⟨q, fun t hValid => ?_⟩
  cases hr : t.rows[i]? with
  | none =>
    rw [chooseOutput, hr]
    have hi := List.getElem?_eq_none_iff.mp hr
    rw [hValid.1] at hi
    refine ⟨hfb, (show t.budget ≤ i + ρ.eval 0 by omega).trans (base_le _)⟩
  | some r =>
    have hrV := hValid.2 i r hr
    by_cases hpr : ∃ x w, r.preferred = some (x, w) ∧ t.budget ≤ guard.eval x.length
    · obtain ⟨x, w, he, hb⟩ := hpr
      rw [choose_preferred i guard fallback t r x w hr he hb]
      have ha := hrV.2.1
      rw [he] at ha
      exact ⟨(hs x).2 ⟨t.budget, w, ha⟩, hb.trans (guard_le _)⟩
    · have hfilter :
        r.preferred.filter (fun p => decide (t.budget ≤ guard.eval p.1.length)) = none := by
        cases hh : r.preferred with
        | none => simp
        | some p =>
          obtain ⟨x, w⟩ := p
          have hno : ¬ t.budget ≤ guard.eval x.length := fun h => hpr ⟨x, w, hh, h⟩
          simp [Option.filter_some, hno]
      have hval := valid_max V R p hR hrV
      rw [chooseOutput, hr]
      dsimp only
      rw [hfilter, Option.none_or]
      cases hb : r.best with
      | none =>
        have hn : t.budget < ρ.eval 0 := by
          by_contra! hge
          obtain ⟨z, w, _, hp⟩ := dense_has_accept V i density time hd ht 0 t.budget hge
          have hl := hval z w hp
          simp [rank, hb] at hl
        exact ⟨hfb, (show t.budget ≤ i + ρ.eval 0 by omega).trans (base_le _)⟩
      | some p' =>
        obtain ⟨x, w⟩ := p'
        have ha := hrV.1
        rw [hb] at ha
        have hn : t.budget < ρ.eval (x.length + 1) := by
          by_contra! hge
          obtain ⟨z, u, hz, hu⟩ :=
            dense_has_accept V i density time hd ht (x.length + 1) t.budget hge
          have hl := hval z u hu
          simp only [rank, hb, Option.map_some, Option.getD_some] at hl
          omega
        exact ⟨(hs x).2 ⟨t.budget, w, ha⟩, hn.le.trans (next_le _)⟩

private theorem table_universal {M : Runtime} (V : BoundedVerifier M) (codec : TableCodec)
    (ops : TableOperations M V codec) (hc : Collapse M)
    (hd : ∀ C : Language, NPComplete M C → LengthDense C) : Universal M := by
  obtain ⟨R, hRP, p, hR⟩ := hc (Longer V) (longer_np V)
  let W := WitnessSet V codec R p
  refine ⟨W, ops.validate R hRP p, ?_⟩
  intro C hC
  obtain ⟨density, hDensity⟩ := hd C hC
  obtain ⟨i, time, hs, ht⟩ := V.enumerates C hC.1
  obtain ⟨fallback, hfb, _, _⟩ := hDensity 0
  let guard := time + Polynomial.C i
  let f := extract codec i guard fallback
  have hf : M.pMap f := ops.read i guard fallback
  obtain ⟨o, ho⟩ := M.output_bound f hf
  obtain ⟨q, hq⟩ := choose_output_bound V R p hR C i density time guard hs hDensity ht fallback hfb
  obtain ⟨b, hb⟩ := codec.length_le_size
  refine ⟨f, hf, ⟨b.comp ((tableSizeBound p).comp q) + o, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨t, hValid, rfl⟩ := hw
    have hout : f (codec.encode t) = chooseOutput i guard fallback t := by
      simp [f, extract, codec.decode_encode]
    have h₁ := hb t
    have h₂ := eval_mono_nat b (valid_table_size V R p t hValid)
    have h₃ := eval_mono_nat (b.comp (tableSizeBound p)) (hq t hValid).2
    have hlen := (h₁.trans h₂).trans (by simpa only [eval_comp] using h₃)
    have hupper := ho (codec.encode t)
    rw [hout] at hupper
    simp only [eval_add, eval_comp, hout]
    constructor
    · have hlen' : (codec.encode t).length ≤
          b.eval ((tableSizeBound p).eval (q.eval (chooseOutput i guard fallback t).length)) := hlen
      omega
    · omega
  · ext x
    constructor
    · intro hx
      obtain ⟨w, hw⟩ := ht x hx
      let N := guard.eval x.length
      have htime : time.eval x.length ≤ N := by simp [N, guard]
      have hidx : i < N + 1 := by simp [N, guard]
      have haccept := V.acceptance_mono i x w htime hw
      let preferred (j : Fin (N + 1)) : Option (Word × Word) :=
        if j.val = i then some (x, w) else none
      have hpr (j : Fin (N + 1)) : OptionAccepted V j.val N (preferred j) := by
        by_cases hej : j.val = i
        · simpa [preferred, hej, OptionAccepted] using haccept
        · simp [preferred, hej, OptionAccepted]
      obtain ⟨t, hN, hValid, hsel⟩ := make_table V R p hR N preferred hpr
      obtain ⟨r, hr, hrp⟩ := hsel ⟨i, hidx⟩
      refine ⟨codec.encode t, ⟨t, hValid, rfl⟩, ?_⟩
      have hpr' : r.preferred = some (x, w) := by simp [preferred] at hrp ⊢; exact hrp
      simp only [f, extract, codec.decode_encode, Option.map_some, Option.getD_some]
      exact choose_preferred i guard fallback t r x w hr hpr' (le_of_eq hN)
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨t, hValid, rfl⟩ := hw
      simpa [f, extract, codec.decode_encode] using (hq t hValid).1

private theorem readUnary_encode (n : ℕ) (w : Word) :
    readUnary (unary n ++ w) = some (n, w) := by
  induction n with
  | zero => simp [unary, readUnary]
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append] at ih ⊢
    simp only [readUnary, ih, Option.map_some]

@[simp] theorem frame_length (x : Word) : (frame x).length = 2 * x.length + 1 := by
  simp [frame]
  omega

private theorem readFrame_encode (x w : Word) :
    readFrame (frame x ++ w) = some (x, w) := by
  simp [readFrame, frame, List.append_assoc, readUnary_encode]

private theorem readOptional_encode (a : Option (Word × Word)) (w : Word) :
    readOptional (encodeOptional a ++ w) = some (a, w) := by
  cases a with
  | none => rfl
  | some p => rcases p with ⟨x, t⟩; simp [encodeOptional, readOptional, List.append_assoc, readFrame_encode]

private theorem readRow_encode (r : Row) (w : Word) :
    readRow (encodeRow r ++ w) = some (r, w) := by
  cases r
  simp [readRow, encodeRow, List.append_assoc, readOptional_encode, readFrame_encode]

private theorem readRows_encode (rows : List Row) (w : Word) :
    readRows rows.length (rows.flatMap encodeRow ++ w) = some (rows, w) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp [readRows, List.append_assoc, readRow_encode, ih]

private theorem readTable_encode (t : Table) : readTable (encodeTable t) = some t := by
  have h := readRows_encode t.rows []
  rw [List.append_nil] at h
  simp [readTable, encodeTable, List.append_assoc, readUnary_encode, h]

private theorem code_optional_length (p : Option (Word × Word)) :
    let s := (p.map fun x => (pairCode x.1 x.2).length + 1).getD 0
    s ≤ (encodeOptional p).length ∧ (encodeOptional p).length ≤ 2 * s + 1 := by
  cases p with
  | none => simp [encodeOptional]
  | some q =>
    rcases q with ⟨x,w⟩
    simp [encodeOptional]
    omega

private theorem code_row_length (r : Row) :
    rowSize r ≤ (encodeRow r).length ∧ (encodeRow r).length ≤ 2 * rowSize r + 1 := by
  have hb := code_optional_length r.best
  have hp := code_optional_length r.preferred
  simp only at hb hp
  simp only [rowSize, encodeRow, List.length_append, frame_length]
  omega

private theorem code_rows_length (rows : List Row) :
    let s := (rows.map rowSize).sum
    s ≤ (rows.flatMap encodeRow).length ∧
      (rows.flatMap encodeRow).length ≤ 3 * s ∧ rows.length ≤ s := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have hrow := code_row_length r
    have h₀ : 1 ≤ rowSize r := by unfold rowSize; omega
    dsimp at ih
    omega

noncomputable def binaryTableCodec : TableCodec where
  encode := encodeTable
  decode := readTable
  decode_encode := readTable_encode
  size_le_length t := by
    have h := (code_rows_length t.rows).1
    simp only [tableSize, encodeTable, List.length_append, length_unary]
    omega
  length_le_size := by
    refine ⟨4 * X + 1, fun t => ?_⟩
    obtain ⟨_, hu, hl⟩ := code_rows_length t.rows
    simp only [tableSize, encodeTable, List.length_append, length_unary, eval_add, eval_mul,
      eval_ofNat, eval_X, eval_one]
    omega

private theorem pairOutput_code (x w : Word) : pairOutput (pairCode x w) = x := by
  change pairOutput (frame x ++ w) = x
  simp [pairOutput, readFrame_encode]

def WitnessDomain (R : Word → Word → Prop) (p : Bound) : Language :=
  {z | ∃ x w, z = pairCode x w ∧ w.length ≤ p.eval x.length ∧ R x w}

structure PairOperations (M : Runtime) : Prop where
  validate : ∀ R, M.pRel R → ∀ p, M.pDec (WitnessDomain R p)
  read : M.pMap pairOutput

private theorem sampled_iff_np (M : Runtime) (ops : PairOperations M) (A : Language) :
    Samplable M A ↔ InNP M A := by
  refine ⟨sampled_in_np M A, ?_⟩
  rintro ⟨R, hR, p, hp⟩
  let W := WitnessDomain R p
  refine ⟨W, pairOutput, ops.validate R hR p, ops.read, ⟨2 * X + p + 1, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨x, w, rfl, hw, _⟩ := hz
    rw [pairOutput_code, length_pairCode]
    simp only [eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
    omega
  · ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hvalid⟩ := (hp x).1 hx
      exact ⟨pairCode x w, ⟨x, w, rfl, hw, hvalid⟩, pairOutput_code _ _⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, w, rfl, hw, hvalid⟩ := hz
      rw [pairOutput_code]
      exact (hp x).2 ⟨w, hw, hvalid⟩

private theorem forall_conp_samplable_iff (M : Runtime) (ops : PairOperations M) :
    (∀ A : Language, InNP M Aᶜ → Samplable M A) ↔ Collapse M := by
  constructor
  · intro h A hA
    apply sampled_in_np M
    exact h Aᶜ (by simpa)
  · intro h A hA
    apply (sampled_iff_np M ops A).2
    simpa using h Aᶜ hA

private theorem singleton_not_total_honest :
    ¬ ∃ f : Word → Word, Honest Set.univ f ∧ f '' Set.univ = {[]} := by
  rintro ⟨f, ⟨p, hp⟩, he⟩
  let w := List.replicate (p.eval 0 + 1) true
  have hw : w ∈ (Set.univ : Language) := trivial
  have h : f w ∈ f '' (Set.univ : Language) := ⟨w, hw, rfl⟩
  rw [he, Set.mem_singleton_iff] at h
  have hb := (hp w hw).1
  rw [h] at hb
  simp [w] at hb

private theorem checkOptional_correct {M : Runtime} (V : BoundedVerifier M)
    (accept : ℕ → ℕ → Word → Word → Bool)
    (h : ∀ i N x w, accept i N x w = true ↔ V.accept i N x w)
    (i N : ℕ) (o : Option (Word × Word)) :
    checkOptional accept i N o = true ↔ OptionAccepted V i N o := by
  cases o with
  | none => simp [checkOptional, OptionAccepted]
  | some p => obtain ⟨x,w⟩ := p; exact h _ _ _ _

private theorem checkRow_correct {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (accept : ℕ → ℕ → Word → Word → Bool) (negative : Word → Word → Bool)
    (h : ∀ i N x w, accept i N x w = true ↔ V.accept i N x w)
    (hR : ∀ x w, negative x w = true ↔ R x w)
    (p : Bound) (i N : ℕ) (r : Row) :
    checkRow accept negative p i N r = true ↔ ValidRow V R p i N r := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, hR,
    checkOptional_correct V accept h, ValidRow, and_assoc]

private theorem checkTable_correct {M : Runtime} (V : BoundedVerifier M) (R : Word → Word → Prop)
    (accept : ℕ → ℕ → Word → Word → Bool) (negative : Word → Word → Bool)
    (h : ∀ i N x w, accept i N x w = true ↔ V.accept i N x w)
    (hR : ∀ x w, negative x w = true ↔ R x w)
    (p : Bound) (w : Word) :
    checkTable accept negative p w = true ↔ w ∈ WitnessSet V binaryTableCodec R p := by
  cases hw : readTable w with
  | none =>
    constructor
    · simp [checkTable, hw]
    · rintro ⟨t, _, rfl⟩
      change readTable (encodeTable t) = none at hw
      simp [readTable_encode] at hw
  | some t =>
    have hrows (i : ℕ) (r : Row) :
        (r, i) ∈ t.rows.zipIdx ↔ t.rows[i]? = some r := by
      exact List.mk_mem_zipIdx_iff_getElem?
    simp only [checkTable, hw, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Prod.forall, hrows, checkRow_correct V R accept negative h hR]
    constructor
    · rintro ⟨⟨he, hl⟩, hr⟩
      exact ⟨t, ⟨hl, fun i r h => hr r i h⟩, he⟩
    · rintro ⟨s, hValid, rfl⟩
      change readTable (encodeTable s) = some t at hw
      rw [readTable_encode, Option.some.injEq] at hw
      subst s
      exact ⟨⟨rfl, hValid.1⟩, fun r i h => hValid.2 i r h⟩

private theorem TablePrograms.toOperations {M : Runtime} {V : BoundedVerifier M}
    (h : TablePrograms M V) : TableOperations M V binaryTableCodec := by
  refine ⟨?_, h.read⟩
  intro R hR p
  obtain ⟨a, ha, h⟩ := h.acceptance_decider
  obtain ⟨b, hb, hp⟩ := h R hR p
  have he : {w | checkTable a b p w = true} = WitnessSet V binaryTableCodec R p :=
    Set.ext fun w => checkTable_correct V R a b ha hb p w
  exact he ▸ hp

private theorem checkWitness_correct (test : Word → Word → Bool) (p : Bound)
    (R : Word → Word → Prop) (h : ∀ x w, test x w = true ↔ R x w) (z : Word) :
    checkWitness test p z = true ↔ z ∈ WitnessDomain R p := by
  cases hz : readFrame z with
  | none =>
    constructor
    · simp [checkWitness, hz]
    · rintro ⟨x, w, rfl, _, _⟩
      change readFrame (frame x ++ w) = none at hz
      simp [readFrame_encode] at hz
  | some p' =>
    obtain ⟨x, w⟩ := p'
    simp only [checkWitness, hz, Bool.and_eq_true, decide_eq_true_eq, h]
    constructor
    · rintro ⟨⟨he, hl⟩, hV⟩
      exact ⟨x, w, he.symm, hl, hV⟩
    · rintro ⟨y, u, rfl, hl, hV⟩
      change readFrame (frame y ++ u) = some (x, w) at hz
      rw [readFrame_encode, Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨⟨rfl, hl⟩, hV⟩

private theorem PairPrograms.toOperations (M : Runtime) (ops : PairPrograms M) :
    PairOperations M := by
  refine ⟨?_, ops.read⟩
  intro R hR p
  obtain ⟨test, htest, hp⟩ := ops.validate R hR p
  have he : {z | checkWitness test p z = true} = WitnessDomain R p :=
    Set.ext fun z => checkWitness_correct test p R htest z
  exact he ▸ hp

private theorem universal_of_isomorphisms (M : Runtime) (ops : PairOperations M)
    (C₀ : Language) (hC₀ : NPComplete M C₀) (hIso : CompleteIsomorphisms M) :
    Universal M := by
  obtain ⟨W, f, hW, hf, ⟨p, hp⟩, he⟩ := (sampled_iff_np M ops C₀).2 hC₀.1
  refine ⟨W, hW, ?_⟩
  intro C hC
  obtain ⟨e, hEf, hEi, hE⟩ := hIso C₀ C hC₀ hC
  obtain ⟨q, hq⟩ := M.output_bound _ hEf
  obtain ⟨r, hr⟩ := M.output_bound _ hEi
  refine ⟨e ∘ f, M.compose _ _ hEf hf, ⟨p.comp r + q.comp p, ?_⟩, ?_⟩
  · intro w hw
    have h₁ := hr (e (f w))
    rw [e.symm_apply_apply] at h₁
    have h₂ := (hp w hw).1.trans (eval_mono_nat p h₁)
    have h₃ := (hq (f w)).trans (eval_mono_nat q (hp w hw).2)
    simp only [eval_add, eval_comp, Function.comp_apply]
    have h₂' : w.length ≤ p.eval (r.eval (e (f w)).length) := h₂
    have h₃' : (e (f w)).length ≤ q.eval (p.eval w.length) := h₃
    omega
  · calc
      C = e '' C₀ := hE.symm
      _ = e '' (f '' W) := congrArg (fun s : Language => e '' s) he
      _ = (e ∘ f) '' W := Set.image_image _ _ _

private theorem compatibility (M : Runtime) (V : BoundedVerifier M) (ops : TablePrograms M V)
    (C₀ : Language) (hC₀ : NPComplete M C₀) :
    (Collapse M ∧ Universal M) ↔ (Collapse M ∧ ∀ C : Language, NPComplete M C → LengthDense C) := by
  constructor
  · rintro ⟨h, hU⟩
    exact ⟨h, universal_forces_dense M C₀ hC₀ M.bounded_rel hU⟩
  · rintro ⟨h, hD⟩
    exact ⟨h, table_universal V binaryTableCodec ops.toOperations h hD⟩

end OMA.S_mo_218156

open OMA.S_mo_218156

theorem OMA.solution : type_of% @OMA.S_mo_218156.main := by
  rintro M V ht hp ⟨C, hC⟩
  have hs := hp.toOperations M
  exact ⟨sampled_iff_np M hs, forall_conp_samplable_iff M hs,
    universal_forces_dense M C hC M.bounded_rel, compatibility M V ht C hC,
    universal_of_isomorphisms M hs C hC, no_universal_if_p_eq_np M C hC M.bounded_rel,
    no_strict_universal M C hC M.bounded_rel, singleton_not_total_honest⟩
