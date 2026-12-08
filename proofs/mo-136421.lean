import OMAStatements.S_mo_136421
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The four-entry summary composes by concatenation. A dyadic cell has
two ranges of row endpoints. Fixing a row throughout that cell and
merging neighboring fixed summaries leaves its answer unchanged.
-/

namespace OMA.S_mo_136421

private theorem join_assoc (s t u : Score) : join (join s t) u = join s (join t u) := by
  cases s; cases t; cases u
  simp only [join, add_assoc, add_max, max_add, Score.mk.injEq]
  repeat' apply And.intro
  all_goals simp only [max_left_comm, max_comm]

private theorem push_eval (a b : ℕ) (s : Score) (ts : List Token) :
    evaluate a b (push s ts) = join s (evaluate a b ts) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    cases t with
    | inl t => exact join_assoc s t _
    | inr p => rfl

private theorem compress_eval {a b h i j : ℕ}
    (hi : a ≤ i ∧ i < a+h) (hj : b ≤ j ∧ j < b+h) (ts : List Token) :
    evaluate i j (compress a b h ts) = evaluate i j ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | inl s => simp only [compress, push_eval, ih, evaluate]
    | inr p =>
      simp only [compress]
      split
      · rename_i hp
        have he : enabled i j p.1 := by unfold enabled; omega
        simp [push_eval, ih, evaluate, weight, he]
      · split
        · rename_i hp
          have he : ¬enabled i j p.1 := by unfold enabled; omega
          simp [push_eval, ih, evaluate, weight, he]
        · simp only [evaluate, ih]

private theorem greatest_union {A B : Set ℝ} {u v : ℝ}
    (hu : IsGreatest A u) (hv : IsGreatest B v) : IsGreatest (A ∪ B) (max u v) := by
  constructor
  · rcases le_total u v with h | h
    · rw [max_eq_right h]; exact Or.inr hv.1
    · rw [max_eq_left h]; exact Or.inl hu.1
  · rintro z (hz | hz)
    · exact (hu.2 hz).trans (le_max_left _ _)
    · exact (hv.2 hz).trans (le_max_right _ _)

private def grid (a b h : ℕ) (ts : List Token) : Set ℝ :=
  {v | ∃ i, a ≤ i ∧ i < a+h ∧ ∃ j, b ≤ j ∧ j < b+h ∧ (evaluate i j ts).best = v}

private theorem grid_compress (a b h : ℕ) (ts : List Token) :
    grid a b h (compress a b h ts) = grid a b h ts := by
  ext v
  constructor <;> rintro ⟨i, hi, hi', j, hj, hj', he⟩ <;>
    refine ⟨i, hi, hi', j, hj, hj', ?_⟩
  · rwa [← compress_eval ⟨hi, hi'⟩ ⟨hj, hj'⟩ ts]
  · rwa [compress_eval ⟨hi, hi'⟩ ⟨hj, hj'⟩ ts]

private theorem split_grid (a b h : ℕ) (ts : List Token) :
    grid a b (h*2) ts =
    (grid a b h ts ∪ grid (a+h) b h ts) ∪
    (grid a (b+h) h ts ∪ grid (a+h) (b+h) h ts) := by
  ext v
  constructor
  · rintro ⟨i, hi, hi', j, hj, hj', he⟩
    by_cases y : j < b+h <;> by_cases x : i < a+h
    · exact Or.inl (Or.inl ⟨i,hi,x,j,hj,y,he⟩)
    · exact Or.inl (Or.inr ⟨i,by omega,by omega,j,hj,y,he⟩)
    · exact Or.inr (Or.inl ⟨i,hi,x,j,by omega,by omega,he⟩)
    · exact Or.inr (Or.inr ⟨i,by omega,by omega,j,by omega,by omega,he⟩)
  · rintro ((h₁|h₁)|(h₁|h₁)) <;>
      rcases h₁ with ⟨i, hi, hi', j, hj, hj', he⟩ <;>
      exact ⟨i,by omega,by omega,j,by omega,by omega,he⟩

private theorem search_greatest (k a b : ℕ) (ts : List Token) :
    IsGreatest (grid a b (2^k) ts) (solve k a b ts) := by
  induction k generalizing a b ts with
  | zero =>
    constructor
    · exact ⟨a, by omega, by simp, b, by omega, by simp, rfl⟩
    · rintro v ⟨i, hi, hi', j, hj, hj', rfl⟩
      have : i = a := by simpa using (show i = a by simp only [pow_zero] at hi'; omega)
      have : j = b := by simp only [pow_zero] at hj'; omega
      subst i; subst j; exact le_rfl
  | succ k ih =>
    have g (u v : ℕ) := ih u v (compress u v (2^k) ts)
    simp only [grid_compress] at g
    rw [pow_succ, split_grid]
    exact greatest_union (greatest_union (g a b) (g (a+2^k) b))
      (greatest_union (g a (b+2^k)) (g (a+2^k) (b+2^k)))

private noncomputable def score : List ℝ → Score
  | [] => zero
  | x :: xs => join (single x) (score xs)

private def prefixes (xs : List ℝ) : Set ℝ := {v | ∃ s, s <+: xs ∧ s.sum = v}
private def infixes (xs : List ℝ) : Set ℝ := {v | ∃ s, s <:+: xs ∧ s.sum = v}

private theorem prefix_cons (x : ℝ) (xs : List ℝ) :
    prefixes (x::xs) = {0} ∪ (fun v => x+v) '' prefixes xs := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | nil => exact Or.inl rfl
    | cons y ys =>
      obtain ⟨rfl, h⟩ := List.cons_prefix_cons.mp hs
      exact Or.inr ⟨ys.sum, ⟨ys,h,rfl⟩,rfl⟩
  · rintro (h | ⟨v, ⟨s,hs,rfl⟩, rfl⟩)
    · exact ⟨[], by simp, h.symm⟩
    · exact ⟨x::s,List.cons_prefix_cons.mpr ⟨rfl,hs⟩,rfl⟩

private theorem infix_cons (x : ℝ) (xs : List ℝ) :
    infixes (x::xs) = prefixes (x::xs) ∪ infixes xs := by
  ext v
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases List.infix_cons_iff.mp hs with h | h
    · exact Or.inl ⟨s,h,rfl⟩
    · exact Or.inr ⟨s,h,rfl⟩
  · rintro (⟨s,hs,rfl⟩|⟨s,hs,rfl⟩)
    · exact ⟨s,List.infix_cons_iff.mpr (Or.inl hs),rfl⟩
    · exact ⟨s,List.infix_cons_iff.mpr (Or.inr hs),rfl⟩

private theorem score_spec (xs : List ℝ) :
    IsGreatest (prefixes xs) (score xs).pref ∧ IsGreatest (infixes xs) (score xs).best := by
  induction xs with
  | nil => simp [IsGreatest,upperBounds,prefixes,infixes,score,zero]
  | cons x xs ih =>
    obtain ⟨hp, hb⟩ := ih
    have h₀ : 0 ≤ (score xs).pref := hp.2 (show 0 ∈ prefixes xs from ⟨[],by simp,rfl⟩)
    have h₁ : (score xs).pref ≤ (score xs).best := by
      obtain ⟨s, hs, he⟩ := hp.1
      exact hb.2 ⟨s, hs.isInfix, he⟩
    have him : IsGreatest ((fun v => x+v) '' prefixes xs) (x+(score xs).pref) := by
      exact ⟨⟨_,hp.1,rfl⟩, fun z ⟨v,hv,hz⟩ => hz ▸ add_le_add_right (hp.2 hv) x⟩
    have hP : IsGreatest (prefixes (x::xs)) (max 0 (x+(score xs).pref)) := by
      rw [prefix_cons]; exact greatest_union isGreatest_singleton him
    have hB := greatest_union hP hb
    rw [← infix_cons] at hB
    have fP : (score (x::xs)).pref = max 0 (x+(score xs).pref) := by
      simp only [score, join, single]
      grind
    have fB : (score (x::xs)).best = max (max 0 (x+(score xs).pref)) (score xs).best := by
      simp only [score, join, single]
      grind
    rw [fP, fB]
    exact ⟨hP,hB⟩

private theorem point_eval (a b : ℕ) (ps : List Point) :
    evaluate a b (ps.map Sum.inr) = score (ps.map (weight a b)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons,evaluate,score,ih]

private theorem work_formula (k : ℕ) : work k = 2*(2^k)^2 - 2^k := by
  have eqn : work k + 2^k = 2*(2^k)^2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      simp only [work,pow_succ]
      nlinarith [ih]
  omega

private def freeSlot : List Token → ℕ
  | Sum.inl _ :: _ => 1
  | _ => 0

private def packed (ts : List Token) : Prop :=
  ts.length ≤ 2 * (rows ts).length + freeSlot ts

private theorem freeSlot_le (ts : List Token) : freeSlot ts ≤ 1 := by
  cases ts with
  | nil => decide
  | cons t ts => cases t <;> simp [freeSlot]

private theorem rows_push (s : Score) (ts : List Token) : rows (push s ts) = rows ts := by
  cases ts with
  | nil => rfl
  | cons t ts => cases t <;> rfl

private theorem packed_push (s : Score) (ts : List Token) (h : packed ts) : packed (push s ts) := by
  cases ts with
  | nil => simp [packed,push,rows,freeSlot]
  | cons t ts =>
    cases t <;> simp only [packed,push,rows,freeSlot,List.length_cons] at * <;> omega

private theorem compress_packed (a b h : ℕ) (ts : List Token) : packed (compress a b h ts) := by
  induction ts with
  | nil => simp [packed,compress,rows,freeSlot]
  | cons t ts ih =>
    cases t with
    | inl s => exact packed_push s _ ih
    | inr p =>
      simp only [compress]
      split
      · exact packed_push _ _ ih
      · split
        · exact packed_push _ _ ih
        · have := freeSlot_le (compress a b h ts)
          simp only [packed,rows,freeSlot,List.length_cons] at *
          omega

private theorem retained (a b h : ℕ) (ts : List Token) :
    (rows (compress a b h ts)).Sublist (rows ts) ∧
    ∀ r ∈ rows (compress a b h ts), r ∈ Finset.Ico a (a+h) ∪ Finset.Ico b (b+h) := by
  induction ts with
  | nil => simp [compress,rows]
  | cons t ts ih =>
    cases t with
    | inl s => simpa only [compress,rows_push,rows] using ih
    | inr p =>
      simp only [compress]
      split
      · exact ⟨by rw [rows_push]; exact ih.1.cons _, by rw [rows_push]; exact ih.2⟩
      · split
        · exact ⟨by rw [rows_push]; exact ih.1.cons _, by rw [rows_push]; exact ih.2⟩
        · rename_i outside
          refine ⟨ih.1.cons_cons _, ?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with eq | mem
          · subst r; simp only [Finset.mem_union, Finset.mem_Ico]; omega
          · exact ih.2 _ mem

private theorem compress_size (a b h : ℕ) (ts : List Token) (nd : (rows ts).Nodup) :
    (compress a b h ts).length ≤ 4*h+1 := by
  have ⟨sub, mem⟩ := retained a b h ts
  have kept := nd.sublist sub
  have size : (rows (compress a b h ts)).length ≤ 2*h := by
    rw [← List.toFinset_card_of_nodup kept]
    apply le_trans (Finset.card_le_card (show (rows (compress a b h ts)).toFinset ⊆
      Finset.Ico a (a+h) ∪ Finset.Ico b (b+h) from fun r hr => mem r (by simpa using hr)))
    have := Finset.card_union_le (Finset.Ico a (a+h)) (Finset.Ico b (b+h))
    simpa [two_mul] using this
  have len := compress_packed a b h ts
  have := freeSlot_le (compress a b h ts)
  unfold packed at len
  omega

private theorem visits_bound (k a b : ℕ) (ts : List Token) (nd : (rows ts).Nodup)
    (len : ts.length ≤ 4*2^k+1) : visits k a b ts ≤ 24*work k := by
  induction k generalizing a b ts with
  | zero => simp only [pow_zero,visits,work] at *; omega
  | succ k ih =>
    have bound (u v : ℕ) := ih u v (compress u v (2^k) ts)
      (nd.sublist (retained u v (2^k) ts).1) (compress_size u v (2^k) ts nd)
    have hh : 0 < 2^k := by positivity
    have h₁ := bound a b
    have h₂ := bound (a+2^k) b
    have h₃ := bound a (b+2^k)
    have h₄ := bound (a+2^k) (b+2^k)
    simp only [visits,work,pow_succ] at *
    omega

private theorem exact_cost (k : ℕ) (ps : List Point) (len : ps.length ≤ 2^k)
    (nd : (ps.map Prod.fst).Nodup) : visits k 0 0 (ps.map Sum.inr) ≤ 24*work k := by
  apply visits_bound
  · have e : rows (ps.map Sum.inr) = ps.map Prod.fst := by
      clear nd len
      induction ps with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons,rows,ih]
    rwa [e]
  · simp only [List.length_map]; omega

theorem exact_rectangle (k : ℕ) (ps : List Point) :
    IsGreatest (values k ps) (solve k 0 0 (ps.map Sum.inr)) := by
  obtain ⟨hm, hbest⟩ := search_greatest k 0 0 (ps.map Sum.inr)
  constructor
  · obtain ⟨i,_,hi,j,_,hj,he⟩ := hm
    rw [point_eval] at he
    have h := (score_spec (ps.map (weight i j))).2.1
    rcases h with ⟨s,hs,hsum⟩
    exact ⟨i,by simpa using hi,j,by simpa using hj,s,hs,hsum.trans he⟩
  · rintro v ⟨i,hi,j,hj,s,hs,rfl⟩
    have low := (score_spec (ps.map (weight i j))).2.2 ⟨s,hs,rfl⟩
    rw [← point_eval] at low
    exact low.trans (hbest ⟨i,by omega,by simpa using hi,j,by omega,by simpa using hj,rfl⟩)

end OMA.S_mo_136421

theorem OMA.solution : type_of% @OMA.S_mo_136421.main :=
  ⟨S_mo_136421.exact_rectangle, S_mo_136421.exact_cost, S_mo_136421.work_formula⟩
