import OMAStatements.S_mo_288210

/-!
Full zero-pair and exactly-one-pair classifications for both breadth-first
orders, proved by trogus with Codex. The word model and witness induction
are from the original submission in PR 220993. The final theorem specializes
that result to the catalogue's Calkin-Wilf statement by Volkopat (PR 161954).

In Manfred Weis's original question, two earlier pairs may lie on the same
line. We count the pairs separately. Applying a common shear to a target and
its witnesses preserves collinearity and keeps strictly shallower witnesses
in earlier levels of either enumeration.
Source: https://mathoverflow.net/questions/288210/
-/

namespace RationalTreeClassification

abbrev Word := List Bool

/-- The head denotes the outermost shear. False is the left shear. -/
def point : Word → ℤ × ℤ
  | [] => (1, 1)
  | false :: w => ((point w).1, (point w).1 + (point w).2)
  | true :: w => ((point w).1 + (point w).2, (point w).2)

/-- Heap label, starting at one, with the least significant bit first. -/
def code : Word → ℕ
  | [] => 1
  | b :: w => 2 * code w + b.toNat

inductive Order where
  | calkinWilf | sternBrocot
  deriving DecidableEq, Repr

/-- Zero-based breadth-first index. In Stern-Brocot order the outermost
shear selects the half of the row. In Calkin-Wilf order it selects the child. -/
def index (o : Order) (w : Word) : ℕ :=
  code (match o with | .calkinWilf => w | .sternBrocot => w.reverse) - 1

/-- All paths of length strictly less than the bound. -/
def shorter : ℕ → Finset Word
  | 0 => ∅
  | n + 1 => insert [] (((shorter n).image (false :: ·)) ∪ ((shorter n).image (true :: ·)))

def collinear (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

instance (p q r : ℤ × ℤ) : Decidable (collinear p q r) :=
  inferInstanceAs (Decidable (_ = _))

/-- Order the two witnesses by their distinct heap labels so each pair
is counted once, irrespective of which enumeration orders the target. -/
def pairs (u : Finset Word) (w : Word) : Finset (Word × Word) :=
  (u ×ˢ u).filter (fun ab =>
    code ab.1 < code ab.2 ∧ collinear (point ab.1) (point ab.2) (point w))

def earlierPairs (o : Order) (w : Word) : ℕ :=
  (pairs ((shorter (w.length + 1)).filter (fun v => index o v < index o w)) w).card

def noPair (n : ℕ) : Prop := n ∈ ({0, 1, 2, 4, 5} : Finset ℕ)
def onePair (o : Order) (n : ℕ) : Prop :=
  n ∈ ({3, 6, (match o with | .calkinWilf => 10 | .sternBrocot => 8)} : Finset ℕ)

instance (n : ℕ) : Decidable (noPair n) := inferInstanceAs (Decidable (_ ∈ _))
instance (o : Order) (n : ℕ) : Decidable (onePair o n) := inferInstanceAs (Decidable (_ ∈ _))

private theorem shorter_spec (v : Word) (d : ℕ) : v ∈ shorter d ↔ v.length < d := by
  induction d generalizing v with
  | zero => simp [shorter]
  | succ d ih =>
    cases v with
    | nil => simp [shorter]
    | cons b v => cases b <;> simp [shorter, ih]

private theorem code_bound (w : Word) :
    2 ^ w.length ≤ code w ∧ code w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [code, List.length_cons, pow_succ, Bool.toNat_false,
      Bool.toNat_true] at * <;> omega

private theorem index_bounds (o : Order) (w : Word) :
    2 ^ w.length ≤ index o w + 1 ∧ index o w + 1 < 2 ^ (w.length + 1) := by
  have hp : 0 < (2:ℕ)^w.length := by positivity
  cases o with
  | calkinWilf => have h := code_bound w; simp only [index]; omega
  | sternBrocot =>
    have h := code_bound w.reverse
    simp only [List.length_reverse] at h
    simp only [index]
    omega

private theorem col_cons (b : Bool) (p q w : Word)
    (h : collinear (point p) (point q) (point w)) :
    collinear (point (b :: p)) (point (b :: q)) (point (b :: w)) := by
  cases b <;> simp only [point, collinear] at * <;> linarith only [h]

private def oldCount (w : Word) := (pairs (shorter w.length) w).card

private theorem old_grows (b : Bool) (w : Word) : oldCount w ≤ oldCount (b :: w) := by
  apply Finset.card_le_card_of_injOn (fun ab => (b :: ab.1, b :: ab.2))
  · intro ab hab
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product,
      shorter_spec] at hab ⊢
    obtain ⟨⟨hp, hq⟩, hc, hcol⟩ := hab
    exact ⟨⟨by simpa using hp, by simpa using hq⟩, by simp only [code]; omega,
      col_cons b _ _ _ hcol⟩
  · intro a _ c _ he
    exact Prod.ext (by simpa using congrArg Prod.fst he) (by simpa using congrArg Prod.snd he)

private theorem old_le (o : Order) (w : Word) : oldCount w ≤ earlierPairs o w := by
  apply Finset.card_le_card
  intro ab hab
  have early : ∀ v : Word, v.length < w.length → index o v < index o w := by
    intro v hv
    have hx := (index_bounds o v).2
    have hy := (index_bounds o w).1
    have hle : (2:ℕ)^(v.length+1) ≤ 2^w.length :=
      Nat.pow_le_pow_right (by decide) hv
    omega
  simp only [pairs, Finset.mem_filter, Finset.mem_product, shorter_spec] at hab ⊢
  exact ⟨⟨⟨by omega, early _ hab.1.1⟩, ⟨by omega, early _ hab.1.2⟩⟩, hab.2⟩

set_option maxRecDepth 8192 in
private theorem shell_four :
    ∀ w ∈ shorter 5, w.length = 4 → 2 ≤ oldCount w := by decide

private theorem two_old (w : Word) (h : 4 ≤ w.length) : 2 ≤ oldCount w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases hw : 4 ≤ w.length
    · exact le_trans (ih hw) (old_grows b w)
    · have he : (b :: w).length = 4 := by simp_all; omega
      exact shell_four _ ((shorter_spec _ _).2 (by omega)) he

private def Classification (o : Order) (w : Word) : Prop :=
  (earlierPairs o w = 0 ↔ noPair (index o w)) ∧
  (earlierPairs o w = 1 ↔ onePair o (index o w))

private instance (o : Order) (w : Word) : Decidable (Classification o w) := by
  unfold Classification
  infer_instance

private theorem small_cw : ∀ w ∈ shorter 4, Classification .calkinWilf w := by decide
private theorem small_sb : ∀ w ∈ shorter 4, Classification .sternBrocot w := by decide

theorem classify : ∀ (o : Order) (w : Word),
    (earlierPairs o w = 0 ↔ noPair (index o w)) ∧
      (earlierPairs o w = 1 ↔ onePair o (index o w)) := by
  intro o w
  by_cases h : w.length < 4
  · have hw := (shorter_spec w 4).2 h
    cases o with
    | calkinWilf => exact small_cw w hw
    | sternBrocot => exact small_sb w hw
  · have hc := le_trans (two_old w (by omega)) (old_le o w)
    have hl := (index_bounds o w).1
    have ht : (2:ℕ)^4 ≤ 2^w.length := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at ht
    cases o <;> simp [noPair, onePair] <;> omega

private theorem code_pos (w : Word) : 0 < code w := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp only [code, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem code_inj : Function.Injective code := by
  intro u
  induction u with
  | nil =>
    intro v h
    cases v with
    | nil => rfl
    | cons b w => have := code_pos w; cases b <;> simp [code] at h <;> omega
  | cons b w ih =>
    intro v h
    cases v with
    | nil =>
      have := code_pos w
      cases b <;> simp only [code, Bool.toNat_false, Bool.toNat_true] at h <;> omega
    | cons c v =>
      cases b <;> cases c <;> simp [code] at h ⊢
      all_goals first | exact ih (by omega) | omega

private theorem exists_code (m : ℕ) (hm : 0 < m) : ∃ w, code w = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · exact ⟨[], by simpa [code] using h1.symm⟩
    · obtain ⟨w, hw⟩ := ih (m / 2) (by omega) (by omega)
      by_cases he : m % 2 = 0
      · exact ⟨false :: w, by simp [code, hw]; omega⟩
      · exact ⟨true :: w, by simp [code, hw]; omega⟩

theorem index_bijective (o : Order) : Function.Bijective (index o) := by
  constructor
  · intro u v h
    cases o with
    | calkinWilf =>
      have := code_pos u
      have := code_pos v
      simp only [index] at h
      exact code_inj (by omega)
    | sternBrocot =>
      have := code_pos u.reverse
      have := code_pos v.reverse
      have hr : u.reverse = v.reverse := code_inj (by simp only [index] at h; omega)
      simpa using congrArg List.reverse hr
  · intro n
    obtain ⟨w, hw⟩ := exists_code (n+1) (by omega)
    cases o with
    | calkinWilf => exact ⟨w, by simp [index, hw]⟩
    | sternBrocot => exact ⟨w.reverse, by simp [index, hw]⟩

open OMA.S_mo_288210

private theorem bits_pos (m : ℕ) (hm : 0 < m) :
    bits m = bits (m/2) ++ [m%2 == 1] := by
  cases m with
  | zero => omega
  | succ m => rw [bits]

private theorem bits_code (w : Word) : bits (code w) = true :: w.reverse := by
  induction w with
  | nil =>
    change bits 1 = [true]
    rw [bits_pos 1 (by decide)]
    change bits 0 ++ [true] = [true]
    rw [bits]
    rfl
  | cons b w ih =>
    have pos := code_pos w
    rw [code,bits_pos _ (by cases b <;> simp <;> omega)]
    have half : (2 * code w + b.toNat) / 2 = code w := by cases b <;> simp <;> omega
    rw [half,ih]
    cases b <;> simp [List.reverse_cons]

private theorem apply_append (u v : Word) (p : ℤ × ℤ) :
    applyWord (u++v) p = applyWord v (applyWord u p) := by
  induction u generalizing p with
  | nil => rfl
  | cons b u ih => exact ih _

private theorem apply_reverse (w : Word) : applyWord w.reverse (1,1) = point w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [List.reverse_cons,apply_append,applyWord,step,point,ih]

theorem catalogue_point (w : Word) : cw (index .calkinWilf w) = point w := by
  have h : index .calkinWilf w + 1 = code w := by
    have := code_pos w
    simp only [index]; omega
  rw [cw,h,bits_code]
  exact apply_reverse w

private theorem early_length {u w : Word} (h : index .calkinWilf u < index .calkinWilf w) :
    u.length < w.length+1 := by
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have := (index_bounds .calkinWilf u).1
  have := (index_bounds .calkinWilf w).2
  omega

theorem cw_pair_exists (w : Word) : 0 < earlierPairs .calkinWilf w ↔
    ∃ i j : ℕ, i < j ∧ j < index .calkinWilf w ∧
      Col (cw i) (cw j) (cw (index .calkinWilf w)) := by
  change 0 < (pairs _ w).card ↔ _
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    simp only [pairs,Finset.mem_filter,Finset.mem_product] at h
    obtain ⟨⟨⟨_,hu⟩,⟨_,hv⟩⟩,hc,col⟩ := h
    refine ⟨index .calkinWilf u,index .calkinWilf v,?_,hv,?_⟩
    · have := code_pos u
      simp only [index]; omega
    · simpa only [catalogue_point,Col,collinear] using col
  · rintro ⟨i,j,ij,jw,col⟩
    obtain ⟨u,rfl⟩ := (index_bijective .calkinWilf).2 i
    obtain ⟨v,rfl⟩ := (index_bijective .calkinWilf).2 j
    refine ⟨(u,v),?_⟩
    simp only [pairs,Finset.mem_filter,Finset.mem_product,shorter_spec]
    refine ⟨⟨⟨early_length (ij.trans jw),ij.trans jw⟩,early_length jw,jw⟩,?_,?_⟩
    · have := code_pos v
      simp only [index] at ij; omega
    · simpa only [catalogue_point,Col,collinear] using col

end RationalTreeClassification

theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  intro n
  obtain ⟨w,rfl⟩ := (RationalTreeClassification.index_bijective .calkinWilf).2 n
  rw [←RationalTreeClassification.cw_pair_exists]
  have h := (RationalTreeClassification.classify .calkinWilf w).1
  change _ ↔ ¬ RationalTreeClassification.noPair _
  exact Nat.pos_iff_ne_zero.trans (not_congr h)
