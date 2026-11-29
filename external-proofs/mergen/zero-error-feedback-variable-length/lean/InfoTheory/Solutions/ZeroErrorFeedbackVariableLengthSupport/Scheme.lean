import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Sampling
import InfoTheory.Solutions.ZeroErrorFeedbackVariableLengthSupport.Selection

open scoped BigOperators

namespace InfoTheory.Solutions.ZeroErrorFeedbackVariableLength

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Parameters used by the same protocol at every message count. -/
structure Scheme (α β : Type*) [Fintype α] [Fintype β] where
  W : DMC α β
  P : ProbDist α
  xPlus : α
  xZero : α
  mark : β
  defaultLetter : α
  p_pos : 0 < W.trans xPlus mark
  p_zero : W.trans xZero mark = 0
  default_pos : 0 < P.pmf defaultLetter
  C_pos : 0 < W.capacity
  optimal : W.mutualInfo P = W.capacity
  B : ℝ
  B_nonneg : 0 ≤ B
  inc_le : ∀ x y, logIncrement W P x y ≤ B

namespace Scheme

abbrev p (G : Scheme α β) : ℝ := G.W.trans G.xPlus G.mark

def reserve (G : Scheme α β) : ℝ := 2 / G.p

variable (G : Scheme α β) {M : ℕ}

theorem p_le_one : G.p ≤ 1 := by
  classical
  calc
    G.p ≤ ∑ y, G.W.trans G.xPlus y :=
      Finset.single_le_sum (fun y _ => G.W.nonneg G.xPlus y) (Finset.mem_univ G.mark)
    _ = 1 := G.W.sum_one G.xPlus

theorem two_le_reserve : 2 ≤ G.reserve := by
  apply (le_div_iff₀ G.p_pos).2
  linarith [G.p_le_one]

theorem p_mul_reserve : G.p * G.reserve = 2 := by
  unfold reserve
  field_simp [ne_of_gt G.p_pos]

/-- The inactive candidates have score zero. A live confirmation freezes all scores. -/
structure State (M : ℕ) where
  score : Fin M → ℝ
  second : Bool
  accepted : Option (Fin M)

def initial (M : ℕ) : State M := ⟨fun _ => 1, false, none⟩

open Classical in
private def eligible (r : Fin M → ℝ) : Finset (Fin M) :=
  Finset.univ.filter (fun j => (M : ℝ) ≤ r j)

open Classical in
/-- Pick the first untested threshold crossing in the public order. During a
confirmation this uses the unchanged scores, so the candidate remains fixed. -/
def pick (r : Fin M → ℝ) : Option (Fin M) :=
  if h : (eligible r).Nonempty then some ((eligible r).min' h) else none

theorem pick_none_lt {r : Fin M → ℝ} (h : pick r = none) (m : Fin M) :
    r m < (M : ℝ) := by
  classical
  unfold pick at h
  split at h
  · contradiction
  · next hne =>
    exact lt_of_not_ge (fun hm => hne ⟨m, by simp [eligible, hm]⟩)

theorem pick_ge {r : Fin M → ℝ} {m : Fin M} (h : pick r = some m) :
    (M : ℝ) ≤ r m := by
  classical
  unfold pick at h
  split at h
  · next he =>
    cases h
    simpa [eligible] using Finset.min'_mem _ he
  · contradiction

def letter (c : Option (Fin M → α)) (m : Fin M) : α :=
  supportedLetter G.P G.defaultLetter ((c.map (fun f => f m)).getD G.defaultLetter)

theorem letter_pos (c : Option (Fin M → α)) (m : Fin M) :
    0 < G.P.pmf (G.letter c m) := by
  unfold letter
  exact supportedLetter_pos G.P _ _ G.default_pos

def ratio (x : α) (y : β) : ℝ := G.W.trans x y / (outputLaw G.W G.P).pmf y

theorem ratio_nonneg (x : α) (y : β) : 0 ≤ G.ratio x y :=
  div_nonneg (G.W.nonneg x y) ((outputLaw G.W G.P).nonneg y)

theorem ratio_pos {x : α} {y : β} (hx : 0 < G.P.pmf x) (hy : 0 < G.W.trans x y) :
    0 < G.ratio x y := div_pos hy (outputLaw_pos G.W G.P hx hy)

def onData (c : Option (Fin M → α)) (s : State M) (y : β) : State M :=
  ⟨fun j => s.score j * G.ratio (G.letter c j) y, false, none⟩

/-- On the first slot the matching message sends the disprover's positive input.
On the second slot the order is reversed. -/
def confirmInput (s : State M) (j m : Fin M) : α :=
  if s.second then (if j = m then G.xZero else G.xPlus)
  else (if j = m then G.xPlus else G.xZero)

open Classical in
def onConfirm (s : State M) (j : Fin M) (y : β) : State M :=
  if y = G.mark then
    if s.second then ⟨Function.update s.score j 0, false, none⟩
    else {s with accepted := some j}
  else {s with second := !s.second}

def protocol : ColumnMachine α β (State M) (Fin M) (Fin M → α) where
  useColumn s := (pick s.score).isNone
  input c s m := match pick s.score with
    | none => G.letter c m
    | some j => G.confirmInput s j m
  step c s y := if s.accepted.isSome then s else
    match pick s.score with
    | none => G.onData c s y
    | some j => G.onConfirm s j y
  done s := s.accepted.isSome

def IsValid (m : Fin M) (s : State M) : Prop :=
  (∀ j, 0 ≤ s.score j) ∧ 0 < s.score m ∧
    log2 (s.score m) ≤ log2 (M : ℝ) + G.B ∧
    ∀ j, s.accepted = some j → j = m

theorem valid_initial (hM : 2 ≤ M) (m : Fin M) : G.IsValid m (initial M) := by
  have hcast : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hlog : 0 ≤ log2 (M : ℝ) := by
    simpa [log2] using log2_mono_of_pos (by norm_num : (0 : ℝ) < 1) hcast
  refine ⟨fun _ => zero_le_one, zero_lt_one, ?_, ?_⟩
  · change log2 (1 : ℝ) ≤ log2 (M : ℝ) + G.B
    rw [show log2 (1 : ℝ) = 0 by simp [log2]]
    exact add_nonneg hlog G.B_nonneg
  · simp [initial]

theorem data_valid {m : Fin M} {s : State M} (hs : G.IsValid m s)
    (hn : pick s.score = none) (c : Option (Fin M → α)) (y : β)
    (hy : 0 < G.W.trans (G.letter c m) y) : G.IsValid m (G.onData c s y) := by
  have hr := G.ratio_pos (G.letter_pos c m) hy
  refine ⟨fun j => mul_nonneg (hs.1 j) (G.ratio_nonneg _ _), mul_pos hs.2.1 hr, ?_, ?_⟩
  · change log2 (s.score m * G.ratio (G.letter c m) y) ≤ log2 (M : ℝ) + G.B
    rw [log2_mul_of_pos hs.2.1 hr]
    exact add_le_add (log2_mono_of_pos hs.2.1 (pick_none_lt hn m).le) (G.inc_le _ _)
  · simp [onData]

theorem confirm_valid {m j : Fin M} {s : State M} (hs : G.IsValid m s) (y : β)
    (hy : 0 < G.W.trans (G.confirmInput s j m) y) :
    G.IsValid m (G.onConfirm s j y) := by
  classical
  by_cases hy' : y = G.mark
  · subst y
    cases hb : s.second
    · have hj : j = m := by
        by_contra hj
        simp [confirmInput, hb, hj, G.p_zero] at hy
      simp only [onConfirm, hb, Bool.false_eq_true, ite_false]
      refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
      intro i hi
      exact (Option.some.inj hi).symm.trans hj
    · have hj : m ≠ j := by
        intro hm
        subst j
        simp [confirmInput, hb, G.p_zero] at hy
      have hscore : Function.update s.score j 0 m = s.score m :=
        Function.update_of_ne hj _ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = j
        · subst i
          simp [onConfirm, hb]
        · simpa [onConfirm, hb, Function.update_of_ne hi] using hs.1 i
      · simpa [onConfirm, hb, hscore] using hs.2.1
      · simpa [onConfirm, hb, hscore] using hs.2.2.1
      · simp [onConfirm, hb]
  · simpa [onConfirm, hy', IsValid] using hs

theorem valid_step {m : Fin M} {s : State M} (hs : G.IsValid m s)
    (c : Option (Fin M → α)) (y : β) (hy : 0 < G.W.trans (G.protocol.input c s m) y) :
    G.IsValid m (G.protocol.step c s y) := by
  cases ha : s.accepted with
  | some j => simpa [protocol, ha] using hs
  | none =>
    cases hp : pick s.score with
    | none =>
      simp only [protocol, ha, Option.isSome_none, Bool.false_eq_true, ite_false, hp]
      apply G.data_valid hs hp c y
      simpa [protocol, hp] using hy
    | some j =>
      simp only [protocol, ha, Option.isSome_none, Bool.false_eq_true, ite_false, hp]
      apply G.confirm_valid hs y
      simpa [protocol, hp] using hy

def dataBudget (m : Fin M) (s : State M) : ℝ :=
  (log2 (M : ℝ) + G.B - log2 (s.score m)) / G.W.capacity

def falseBudget (m : Fin M) (s : State M) : ℝ :=
  G.reserve / (M : ℝ) * ∑ j ∈ Finset.univ.erase m, s.score j

def base (m : Fin M) (s : State M) : ℝ :=
  G.dataBudget m s + G.reserve + G.falseBudget m s

def correction (m : Fin M) (s : State M) : ℝ :=
  if s.second then
    match pick s.score with
    | none => 0
    | some j => if j = m then 1 else -1
  else 0

def potential (m : Fin M) (s : State M) : ℝ :=
  if s.accepted.isSome then 0 else G.base m s + correction m s

theorem reserve_le_base {m : Fin M} {s : State M} (hs : G.IsValid m s) :
    G.reserve ≤ G.base m s := by
  have hb : 0 ≤ G.dataBudget m s := div_nonneg (sub_nonneg.mpr hs.2.2.1) G.C_pos.le
  have hf : 0 ≤ G.falseBudget m s := by
    apply mul_nonneg
    · exact div_nonneg (by linarith [G.two_le_reserve]) (Nat.cast_nonneg _)
    · exact Finset.sum_nonneg (fun j _ => hs.1 j)
  unfold base
  linarith

theorem correction_ge_neg_one (m : Fin M) (s : State M) : -1 ≤ correction m s := by
  unfold correction
  split
  · split
    · norm_num
    · split <;> norm_num
  · norm_num

theorem potential_nonneg {m : Fin M} {s : State M} (hs : G.IsValid m s) :
    0 ≤ G.potential m s := by
  unfold potential
  split
  · exact le_rfl
  · linarith [G.reserve_le_base hs, G.two_le_reserve, correction_ge_neg_one m s]

theorem initial_potential_le {M : ℕ} (hM : 2 ≤ M) (m : Fin M) :
    G.potential m (initial M) ≤ log2 (M : ℝ) / G.W.capacity +
      (G.B / G.W.capacity + 4 / G.p) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hcard : ((Finset.univ.erase m).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (show (Finset.univ.erase m).card ≤ M by simp)
  have hf : G.reserve / (M : ℝ) * ((Finset.univ.erase m).card : ℝ) ≤ G.reserve := by
    calc
      _ ≤ G.reserve / (M : ℝ) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (div_nonneg (by linarith [G.two_le_reserve]) hMpos.le)
      _ = G.reserve := div_mul_cancel₀ _ hMpos.ne'
  have hlog : log2 (1 : ℝ) = 0 := by simp [log2]
  have hreserve : G.reserve + G.reserve = 4 / G.p := by
    unfold reserve
    ring
  simp only [potential, initial, Option.isSome_none, Bool.false_eq_true, ite_false,
    correction, add_zero, base, dataBudget, hlog, sub_zero, add_div, falseBudget,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end Scheme

end

end InfoTheory.Solutions.ZeroErrorFeedbackVariableLength
