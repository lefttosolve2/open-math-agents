import OMAReductions.R_mo_478719_R2

-- Step mo-478719.R2.H2, the countable case with n ≠ 1
-- Credit: @mickeyc17 (Codex, GPT-6.3 Astra)
/-!
Dmytro Taranovsky's prefix strategy from MathOverflow 478719 misses exactly
when the test point is a strict record. We bound this event by telescoping
powers of cumulative masses. Conversely, on arbitrarily large finite supports
chosen after seeing the strategy, every strict record must be missed.
This extends the one-observation avoidance idea of @bigdegenenergy in
reduction mo-478719.R2 to all histories of bounded length.

Source: https://mathoverflow.net/questions/478719
-/

namespace RecordPrediction
open OMA.S_mo_478719
open Finset Classical
variable {X : Type}

private lemma increments (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n + 1 : ℝ) * ((b-a) * a^n) ≤ b^(n+1) - a^(n+1) ∧
    b^(n+1) - a^(n+1) ≤ (n + 1 : ℝ) * ((b-a) * b^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (n+1))
      (sub_nonneg.mpr hab)
    push_cast
    rw [pow_succ b (n+1), pow_succ a (n+1)]
    have hl := mul_le_mul_of_nonneg_right ih.1 ha
    have hr := mul_le_mul_of_nonneg_right ih.2 (ha.trans hab)
    rw [mul_assoc, mul_assoc, ← pow_succ] at hl
    rw [mul_assoc, mul_assoc, ← pow_succ] at hr
    constructor
    · linarith only [hl, h]
    · linarith only [hr, h]

/-- Mass of all outcomes where each of the n observations ranks below the test point. -/
private def recordMass (e : X ≃ ℕ) (w : X → ℝ) (n : ℕ) (s : Finset X) : ℝ :=
  ∑ y ∈ s, w y * (∑ x ∈ s, if e x < e y then w x else 0)^n

/-- For total mass one, the record probability lies between
1/(n+1) - δ and 1/(n+1), where δ bounds the largest atom.
Keeping the total mass variable lets us insert a new maximum. -/
private lemma mass_bounds (e : X ≃ ℕ) (w : X → ℝ) (n : ℕ) (s : Finset X)
    (δ : ℝ) (hδ : 0 ≤ δ) (hw : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ δ) :
    (n+1 : ℝ) * recordMass e w n s ≤ (∑ x ∈ s, w x)^(n+1) ∧
    (∑ x ∈ s, w x)^(n+1) ≤
      (n+1 : ℝ) * (recordMass e w n s + δ * (∑ x ∈ s, w x)^n) := by
  induction s using Finset.induction_on_max_value e with
  | empty =>
    simp only [recordMass, sum_empty, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_add]
    exact ⟨le_rfl, by positivity⟩
  | insert a s ha hmax ih =>
    have hs := fun x (hx : x ∈ s) => hw x (mem_insert_of_mem hx)
    have wa := hw a (mem_insert_self _ _)
    specialize ih hs
    let u := ∑ x ∈ s, w x
    have hu : 0 ≤ u := sum_nonneg fun x hx => (hs x hx).1
    have hv : u ≤ w a + u := le_add_of_nonneg_left wa.1
    have htop : (∑ x ∈ s, if e x < e a then w x else 0) = u := by
      apply sum_congr rfl
      intro x hx
      exact if_pos (lt_of_le_of_ne (hmax x hx) (fun he => ha (e.injective he ▸ hx)))
    have hrec : recordMass e w n (insert a s) = w a * u^n + recordMass e w n s := by
      unfold recordMass
      rw [sum_insert ha, sum_insert ha, if_neg (lt_irrefl _), zero_add, htop]
      congr 1
      refine sum_congr rfl (fun x hx => ?_)
      rw [sum_insert ha, if_neg (not_lt.mpr (hmax x hx)), zero_add]
    rw [hrec, sum_insert ha]
    have h := increments u (w a + u) hu hv n
    rw [add_sub_cancel_right] at h
    have herr := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right wa.2 (sub_nonneg.mpr (pow_le_pow_left₀ hu hv n)))
      (show 0 ≤ (n+1 : ℝ) by positivity)
    dsimp [u] at *
    constructor
    · linarith only [ih.1, h.1]
    · linarith only [ih.2, h.2, herr]

private noncomputable def predict (e : X ≃ ℕ) (l : List X) : Finset X :=
  l.toFinset.biUnion fun x => (range (e x + 1)).map e.symm.toEmbedding

private lemma mem_prefix (e : X ≃ ℕ) (l : List X) (y : X) :
    y ∈ predict e l ↔ ∃ x ∈ l, e y ≤ e x := by
  simp [predict, Finset.mem_map_equiv]

/-- Condition on a history l. A test point already covered by l cannot cause
a loss. Otherwise every remaining observation must be strictly below it. -/
private lemma prefix_identity (e : X ≃ ℕ) (w : X → ℝ) (s : Finset X)
    (ht : ∑ x ∈ s, w x = 1) (n : ℕ) (l : List X) :
    win s w (predict e) n l +
      (∑ y ∈ s, if y ∈ predict e l then 0 else
        w y * (∑ x ∈ s, if e x < e y then w x else 0)^n) = 1 := by
  induction n generalizing l with
  | zero =>
    rw [win, ← sum_add_distrib, ← ht]
    apply sum_congr rfl
    intro y _
    split <;> simp
  | succ n ih =>
    let A := fun y => ∑ x ∈ s, if e x < e y then w x else 0
    let L := fun l y => if y ∈ predict e l then (0 : ℝ) else w y * (A y)^n
    have h : (∑ x ∈ s, w x * (win s w (predict e) n (x :: l) +
        ∑ y ∈ s, L (x :: l) y)) = 1 := by
      refine Eq.trans (sum_congr rfl (g := w) fun x _ => ?_) ht
      rw [show win s w (predict e) n (x :: l) + ∑ y ∈ s, L (x :: l) y = 1 from ih _, mul_one]
    simp only [mul_add, sum_add_distrib, Finset.mul_sum] at h
    rw [win, ← h]
    congr 1
    rw [Finset.sum_comm (f := fun x y => w x * L (x :: l) y)]
    refine sum_congr rfl (fun y _ => ?_)
    have hmem (x : X) : y ∈ predict e (x :: l) ↔ e y ≤ e x ∨ y ∈ predict e l := by
      simp only [mem_prefix, List.mem_cons, or_and_right, exists_or, exists_eq_left]
    change (if y ∈ predict e l then 0 else w y * (A y)^(n+1)) = _
    by_cases hy : y ∈ predict e l
    · simp [L, hmem, hy]
    · rw [if_neg hy, pow_succ, ← mul_assoc]
      unfold A
      rw [Finset.mul_sum]
      refine sum_congr rfl (fun x _ => ?_)
      by_cases hxy : e x < e y
      · simp [L, A, hmem, hy, hxy, not_le.mpr hxy, mul_comm]
      · simp [L, hmem, hy, hxy, le_of_not_gt hxy]

private lemma win_eq (e : X ≃ ℕ) (w : X → ℝ) (s : Finset X)
    (ht : ∑ x ∈ s, w x = 1) (n : ℕ) :
    win s w (predict e) n [] + recordMass e w n s = 1 := by
  simpa only [recordMass, mem_prefix, List.not_mem_nil, false_and, exists_false, if_false]
    using prefix_identity e w s ht n []

/-- A finite overestimate for all outputs on histories from s of length at most n. -/
private noncomputable def outputs (g : List X → Finset X) (s : Finset X) :
    ℕ → Finset X
  | 0 => g []
  | n+1 => g [] ∪ s.biUnion fun x => outputs (fun l => g (x :: l)) s n

private lemma outputs_mem (g : List X → Finset X) (s : Finset X) (n : ℕ)
    (l : List X) (hl : l.length ≤ n) (hs : ∀ x ∈ l, x ∈ s) :
    g l ⊆ outputs g s n := by
  induction n generalizing g l with
  | zero =>
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact Subset.rfl
  | succ n ih =>
    rw [outputs]
    cases l with
    | nil => exact subset_union_left
    | cons x l =>
      intro y hy
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨x, hs _ List.mem_cons_self, ?_⟩
      exact ih (fun t => g (x :: t)) l (by simpa using hl)
        (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hy

/-- Add a point above all previous points and all predictions from previous
histories. If it occurs in a history, the prefix covers the whole support.
If it does not occur, the given strategy cannot name it. -/
private lemma sparse (e : X ≃ ℕ) (g : List X → Finset X) (n m : ℕ) :
    ∃ s : Finset X, s.card = m ∧ ∀ l : List X, l.length ≤ n →
      (∀ x ∈ l, x ∈ s) → ∀ y ∈ s, y ∈ g l → y ∈ predict e l := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, h⟩ := ih
    let t := s ∪ outputs g s n
    let a := e.symm (t.sup e + 1)
    have hlarge (x : X) (hx : x ∈ t) : e x < e a := by
      simpa only [a, Equiv.apply_symm_apply] using Nat.lt_succ_of_le (le_sup hx (f := e))
    have ha : a ∉ t := fun ha => (lt_irrefl _) (hlarge _ ha)
    refine ⟨insert a s, by rw [card_insert_of_notMem (fun hh => ha (mem_union_left _ hh)), hcard], ?_⟩
    intro l hl hs y hy hyout
    by_cases hal : a ∈ l
    · refine (mem_prefix _ _ _).mpr ⟨a, hal, ?_⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · exact (hlarge y (mem_union_left _ hy)).le
    · have hold : ∀ x ∈ l, x ∈ s := fun x hx =>
        (mem_insert.mp (hs x hx)).resolve_left (fun hxa => hal (hxa ▸ hx))
      have hya : y ≠ a := fun hya => ha (hya ▸ mem_union_right _ (outputs_mem g s n l hl hold hyout))
      exact h l hl hold y ((mem_insert.mp hy).resolve_left hya) hyout

private lemma win_le (e : X ≃ ℕ) (g : List X → Finset X) (s : Finset X)
    (w : X → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (N : ℕ)
    (h : ∀ l : List X, l.length ≤ N → (∀ x ∈ l, x ∈ s) →
      ∀ y ∈ s, y ∈ g l → y ∈ predict e l)
    (n : ℕ) (l : List X) (hl : l.length + n ≤ N) (hs : ∀ x ∈ l, x ∈ s) :
    win s w g n l ≤ win s w (predict e) n l := by
  induction n generalizing l with
  | zero =>
    rw [win, win]
    refine sum_le_sum (fun y hy => ?_)
    by_cases hyp : y ∈ g l
    · rw [if_pos hyp, if_pos (h l hl hs y hy hyp)]
    · rw [if_neg hyp]
      split
      · exact hw y hy
      · exact le_rfl
  | succ n ih =>
    rw [win, win]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (ih (x :: l) (by simp; omega) ?_) (hw x hx)
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hs _ hy

private lemma achieve (e : X ≃ ℕ) (n : ℕ) :
    (n : ℝ) / (n + 1) ∈ guarantees X n := by
  refine ⟨predict e, ?_⟩
  intro s w hw ht
  have hweights : ∀ x ∈ s, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x hx
    exact ⟨hw x hx, (single_le_sum hw hx).trans_eq ht⟩
  have h := (mass_bounds e w n s 1 (by norm_num) hweights).1
  rw [ht, one_pow] at h
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).mpr
  linarith only [h, congrArg (fun z : ℝ => (n+1 : ℝ) * z) (win_eq e w s ht n)]

/-- Choose a uniform law with atoms smaller than the proposed improvement.
On the constructed support the prefix strategy dominates g pointwise. -/
private lemma upper (e : X ≃ ℕ) (n : ℕ) :
    (n : ℝ) / (n + 1) ∈ upperBounds (guarantees X n) := by
  rintro p ⟨g, hg⟩
  by_contra! hp
  have hd := sub_pos.mpr hp
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (p - (n : ℝ) / (n+1)))
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  let c : ℝ := 1 / m
  have hc : 0 ≤ c := by unfold c; positivity
  have hgap : c < p - (n : ℝ) / (n+1) := by
    apply (div_lt_iff₀ hmpos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp hm
  obtain ⟨s, hs, h⟩ := sparse e g n m
  have ht : ∑ _x ∈ s, c = 1 := by
    rw [sum_const, nsmul_eq_mul, hs]
    unfold c
    field_simp
  have hle := (hg s (fun _ => c) (fun _ _ => hc) ht).trans
    (win_le e g s (fun _ => c) (fun _ _ => hc) n h n [] (by simp) (by simp))
  have hmass := (mass_bounds e (fun _ => c) n s c hc (fun _ _ => ⟨hc, le_rfl⟩)).2
  rw [ht, one_pow, one_pow, mul_one] at hmass
  have hv := win_eq e (fun _ => c) s ht n
  have hpos : (0 : ℝ) < n + 1 := by positivity
  have hlt : (n : ℝ) / (n+1) < p - c := by linarith only [hgap]
  have hgt := (div_lt_iff₀ hpos).mp hlt
  linarith only [hmass, hgt, mul_le_mul_of_nonneg_left hle hpos.le,
    congrArg (fun z : ℝ => (n+1 : ℝ) * z) hv]

end RecordPrediction

theorem OMA.solution : OMA.R_mo_478719_R2.H2 := by
  intro n X _ hX
  have he : Cardinal.mk X = Cardinal.mk ℕ := by
    simpa only [Cardinal.mk_nat, Nat.cast_zero, Cardinal.aleph_zero] using hX
  obtain ⟨e⟩ := Cardinal.eq.mp he
  exact IsGreatest.isLUB ⟨RecordPrediction.achieve e n, RecordPrediction.upper e n⟩
