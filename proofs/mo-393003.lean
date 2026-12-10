import OMAStatements.S_mo_393003
import Mathlib

-- Problem: mo-393003
-- Upstream: https://mathoverflow.net/questions/393003
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_393003
open OMA.S_mo_393003

private theorem height_append_le (i : ℕ) (w v : List ℕ) (q : ℕ) (h : q ≤ w.length) :
    height i (w ++ v) q = height i w q := by
  simp [height, List.take_append_of_le_length h]

private theorem height_append_end (i : ℕ) (w : List ℕ) (a : ℕ) :
    height i (w ++ [a]) (w.length + 1) = height i w w.length + increment i a := by
  simp [height, List.take_of_length_le (by simp : (w ++ [a]).length ≤ w.length + 1)]

private theorem sig_append (i : ℕ) (l r : List (ℕ × ℕ)) (s t : List ℕ) :
    signature i (l ++ r) s t =
    signature i r (signature i l s t).1 (signature i l s t).2 := by
  induction l generalizing s t with
  | nil => rfl
  | cons b l ih =>
    rcases b with ⟨p,a⟩
    simp only [List.cons_append, signature]
    split
    · exact ih _ _
    · split
      · cases s <;> exact ih _ _
      · exact ih _ _

private theorem open_append (i : ℕ) (w : List ℕ) (a : ℕ) :
    openPositions i (w ++ [a]) =
    signature i [(w.length,a)] (openPositions i w).1 (openPositions i w).2 := by
  simp [openPositions, List.zipIdx_append, sig_append]

private def firstAt (i : ℕ) (w : List ℕ) (m : ℤ) (p : ℕ) : Prop :=
  p < w.length ∧ m < 0 ∧ height i w (p+1) = m ∧ ∀ q ≤ p, m < height i w q

private def lastAt (i : ℕ) (w : List ℕ) (m : ℤ) (p : ℕ) : Prop :=
  p < w.length ∧ height i w p = m ∧ ∀ q, p < q → q ≤ w.length → m < height i w q

private theorem first_ext (i : ℕ) (w : List ℕ) (a : ℕ) (m : ℤ)
    (_he : m ≤ height i (w ++ [a]) (w.length+1))
    (_lb : ∀ q ≤ w.length, m ≤ height i w q)
    (ex : ∃ q ≤ w.length, height i w q = m) (p : ℕ) :
    firstAt i (w ++ [a]) m p ↔ firstAt i w m p := by
  unfold firstAt
  simp only [List.length_append, List.length_singleton]
  by_cases h : p < w.length
  · have h' : p < w.length+1 := by omega
    simp only [h,h',true_and, height_append_le i w [a] (p+1) (by omega)]
    constructor <;> rintro ⟨hn, hh, hc⟩ <;> refine ⟨hn, hh, ?_⟩
    · intro q hq
      rw [← height_append_le i w [a] q (by omega)]
      exact hc q hq
    · intro q hq
      rw [height_append_le i w [a] q (by omega)]
      exact hc q hq
  · simp only [h,false_and,iff_false]
    rintro ⟨hp,_,_,hc⟩
    obtain ⟨q,hq,hqm⟩ := ex
    have hh := hc q (by omega)
    rw [height_append_le i w [a] q hq,hqm] at hh
    omega

private theorem first_new (i : ℕ) (w : List ℕ) (a : ℕ) (m : ℤ)
    (hm : m < 0) (he : height i (w ++ [a]) (w.length+1) = m)
    (lb : ∀ q ≤ w.length, m < height i w q) (p : ℕ) :
    firstAt i (w ++ [a]) m p ↔ p = w.length := by
  unfold firstAt
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨hp,_,hh,_⟩
    by_contra h
    have h' : p+1 ≤ w.length := by omega
    rw [height_append_le i w [a] _ h'] at hh
    have := lb _ h'
    omega
  · rintro rfl
    exact ⟨by omega,hm,he,fun q hq => by rw [height_append_le i w [a] q hq]; exact lb q hq⟩

private theorem last_ext (i : ℕ) (w : List ℕ) (a : ℕ) (m : ℤ)
    (he : m < height i (w ++ [a]) (w.length+1))
    (hb : m < height i w w.length) (p : ℕ) :
    lastAt i (w ++ [a]) m p ↔ lastAt i w m p := by
  unfold lastAt
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    have hp : p ≤ w.length := by omega
    rw [height_append_le i w [a] p hp] at h₂
    have hp' : p < w.length := by
      by_contra h
      have : p = w.length := by omega
      rw [this] at h₂
      omega
    exact ⟨hp',h₂,fun q hq hq' => by
      rw [← height_append_le i w [a] q hq']; exact h₃ q hq (by omega)⟩
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨by omega, (height_append_le i w [a] p (by omega)).trans h₂, ?_⟩
    intro q hq hq'
    by_cases h : q ≤ w.length
    · rw [height_append_le i w [a] q h]; exact h₃ q hq h
    · have : q = w.length+1 := by omega
      rwa [this]

private theorem last_new (i : ℕ) (w : List ℕ) (a : ℕ) (m : ℤ)
    (he : m < height i (w ++ [a]) (w.length+1))
    (hb : m = height i w w.length) (p : ℕ) :
    lastAt i (w ++ [a]) m p ↔ p = w.length := by
  unfold lastAt
  simp only [List.length_append, List.length_singleton]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    by_contra h
    have hh := h₃ w.length (by omega) (by omega)
    rw [height_append_le i w [a] _ (by omega)] at hh
    omega
  · rintro rfl
    refine ⟨by omega, (height_append_le i w [a] _ (by omega)).trans hb.symm, ?_⟩
    intro q hq hq'
    have : q = w.length+1 := by omega
    rwa [this]

private theorem last_none (i : ℕ) (w : List ℕ) (m : ℤ)
    (he : height i w w.length = m) (p : ℕ) : ¬ lastAt i w m p := by
  rintro ⟨hp,_,h⟩
  have := h w.length hp le_rfl
  omega

private theorem bounds_ext (i : ℕ) (w : List ℕ) (a : ℕ) (m : ℤ)
    (he : m ≤ height i (w ++ [a]) (w.length+1))
    (lb : ∀ q ≤ w.length, m ≤ height i w q)
    (ex : ∃ q ≤ w.length, height i w q = m) :
    (∀ q ≤ (w ++ [a]).length, m ≤ height i (w ++ [a]) q) ∧
      ∃ q ≤ (w ++ [a]).length, height i (w ++ [a]) q = m := by
  constructor
  · intro q hq
    simp only [List.length_append, List.length_singleton] at hq
    by_cases h : q ≤ w.length
    · rw [height_append_le i w [a] q h]; exact lb q h
    · have : q = w.length+1 := by omega
      rwa [this]
  · obtain ⟨q,hq,h⟩ := ex
    exact ⟨q, by simp; omega, (height_append_le i w [a] q hq).trans h⟩

private theorem scan (i : ℕ) (w : List ℕ) :
    ∃ m : ℤ, m ≤ 0 ∧
      (∀ q ≤ w.length, m ≤ height i w q) ∧
      (∃ q ≤ w.length, height i w q = m) ∧
      height i w w.length = m + ((openPositions i w).1.length : ℤ) ∧
      (∀ p, (openPositions i w).2.head? = some p ↔ firstAt i w m p) ∧
      (∀ p, (openPositions i w).1.getLast? = some p ↔ lastAt i w m p) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨0, by omega, ?_, ⟨0, by simp, by rfl⟩, ?_, ?_, ?_⟩
    · simp [height]
    · rfl
    · simp [openPositions, signature, firstAt]
    · simp [openPositions, signature, lastAt]
  | append_singleton w a ih =>
    obtain ⟨m, hm, lb, ex, bal, fst, lst⟩ := ih
    have he := height_append_end i w a
    generalize hs : openPositions i w = s at bal fst lst
    have ho := open_append i w a
    rw [hs] at ho
    rcases s with ⟨pos, neg⟩
    change height i w w.length = m + (pos.length : ℤ) at bal
    by_cases ha : a = i
    · have hd : increment i a = 1 := by simp [increment,ha]
      rw [hd] at he
      have he' : m < height i (w ++ [a]) (w.length+1) := by omega
      have ho' : openPositions i (w ++ [a]) = (w.length::pos,neg) := by simpa [signature,ha] using ho
      obtain ⟨lb',ex'⟩ := bounds_ext i w a m (le_of_lt he') lb ex
      refine ⟨m, hm, lb', ex', ?_, ?_, ?_⟩
      · simp [ho']; omega
      · intro p
        rw [ho', fst, first_ext i w a m (le_of_lt he') lb ex]
      · intro p
        rw [ho']
        cases pos with
        | nil =>
          rw [last_new i w a m he' (by simpa using bal.symm)]
          simp
          tauto
        | cons b tl =>
          rw [List.getLast?_cons_cons, lst, last_ext i w a m he' (by simp at bal; omega)]
    · by_cases ha' : a = i+1
      · have hd : increment i a = -1 := by simp [increment,ha']
        rw [hd] at he
        cases pos with
        | nil =>
          have he' : height i (w ++ [a]) (w.length+1) = m-1 := by simp at bal; omega
          have ho' : openPositions i (w ++ [a]) = ([],w.length::neg) := by simpa [signature,ha,ha'] using ho
          refine ⟨m-1, by omega, ?_, ?_, ?_, ?_, ?_⟩
          · intro q hq
            simp at hq
            by_cases h : q ≤ w.length
            · rw [height_append_le i w [a] q h]; have := lb q h; omega
            · have : q = w.length+1 := by omega
              rw [this,he']
          · exact ⟨w.length+1, by simp, he'⟩
          · simp [ho',he']
          · intro p
            rw [ho', first_new i w a (m-1) (by omega) he' (fun q hq => by have := lb q hq; omega)]
            simp
            tauto
          · intro p
            rw [ho']
            simpa using last_none i (w ++ [a]) (m-1) (by simpa using he') p
        | cons b tl =>
          have he' : height i (w ++ [a]) (w.length+1) = m + (tl.length : ℤ) := by simp at bal; omega
          have ho' : openPositions i (w ++ [a]) = (tl,neg) := by simpa [signature,ha,ha'] using ho
          have hh : m ≤ height i (w ++ [a]) (w.length+1) := by omega
          obtain ⟨lb',ex'⟩ := bounds_ext i w a m hh lb ex
          refine ⟨m, hm, lb', ex', ?_, ?_, ?_⟩
          · simp [ho',he']
          · intro p
            rw [ho', fst, first_ext i w a m hh lb ex]
          · intro p
            rw [ho']
            cases tl with
            | nil =>
              simpa using last_none i (w ++ [a]) m (by simpa using he') p
            | cons c tl =>
              rw [last_ext i w a m (by simp at he'; omega) (by simp at bal; omega)]
              simpa only [Prod.fst, List.getLast?_cons_cons] using lst p
      · have hd : increment i a = 0 := by simp [increment,ha,ha']
        rw [hd] at he
        have ho' : openPositions i (w ++ [a]) = (pos,neg) := by simpa [signature,ha,ha'] using ho
        have hh : m ≤ height i (w ++ [a]) (w.length+1) := by omega
        obtain ⟨lb',ex'⟩ := bounds_ext i w a m hh lb ex
        refine ⟨m, hm, lb', ex', ?_, ?_, ?_⟩
        · simp [ho']; omega
        · intro p
          rw [ho', fst, first_ext i w a m hh lb ex]
        · intro p
          rw [ho']
          cases pos with
          | nil =>
            simpa using last_none i (w ++ [a]) m (by simp at bal; simp; omega) p
          | cons b tl =>
            rw [last_ext i w a m (by simp at bal; omega) (by simp at bal; omega)]
            exact lst p

theorem equivalence (i : ℕ) (w : List ℕ) (p : ℕ) :
    (stepInFirstMinimum i w p ↔ (openPositions i w).2.head? = some p) ∧
    (stepOutOfLastMinimum i w p ↔ (openPositions i w).1.getLast? = some p) := by
  obtain ⟨m,hm,lb,⟨q,hq,hqm⟩,_,fst,lst⟩ := scan i w
  rw [fst,lst]
  constructor
  · unfold stepInFirstMinimum firstAt
    constructor
    · rintro ⟨hp,hn,hl,hs⟩
      have h := hl q hq
      have h' := lb (p+1) (by omega)
      exact ⟨hp,by omega,by omega,fun r hr => by have := hs r hr; omega⟩
    · rintro ⟨hp,hn,he,hs⟩
      exact ⟨hp,by omega,fun r hr => by rw [he]; exact lb r hr,fun r hr => by rw [he]; exact hs r hr⟩
  · unfold stepOutOfLastMinimum lastAt
    constructor
    · rintro ⟨hp,hl,hs⟩
      have h := hl q hq
      have h' := lb p (by omega)
      exact ⟨hp,by omega,fun r hr hr' => by have := hs r hr hr'; omega⟩
    · rintro ⟨hp,he,hs⟩
      exact ⟨hp,fun r hr => by rw [he]; exact lb r hr,fun r hr hr' => by rw [he]; exact hs r hr hr'⟩

private def colCells (μ : YoungDiagram) (j : ℕ) : List (ℕ × ℕ) :=
  (List.range (μ.colLen j)).map (fun r => (r,j))

private def cells (μ : YoungDiagram) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n+1 => colCells μ n ++ cells μ n

private theorem cells_eq (μ : YoungDiagram) (n : ℕ) :
    cells μ n = (List.range n).reverse.flatMap (colCells μ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cells, List.range_succ, List.reverse_append, ih]

private theorem word_eq {μ : YoungDiagram} (T : SemistandardYoungTableau μ) :
    pathWord T = (cells μ (μ.rowLen 0)).map (fun c => T c.1 c.2) := by
  simp [pathWord, cells_eq, List.map_flatMap, colCells, List.map_map, Function.comp_def]

private theorem mem_colCells (μ : YoungDiagram) (j r k : ℕ) :
    (r,k) ∈ colCells μ j ↔ k = j ∧ r < μ.colLen j := by
  simp [colCells, List.mem_map, Prod.mk.injEq, and_comm, eq_comm]

private theorem mem_cells (μ : YoungDiagram) (n r j : ℕ) :
    (r,j) ∈ cells μ n ↔ j < n ∧ r < μ.colLen j := by
  rw [cells_eq, List.mem_flatMap]
  simp only [List.mem_reverse, List.mem_range, mem_colCells]
  constructor
  · rintro ⟨k,hk,rfl,hr⟩
    exact ⟨hk,hr⟩
  · rintro ⟨hj,hr⟩
    exact ⟨j,hj,rfl,hr⟩

private theorem cells_nodup (μ : YoungDiagram) (n : ℕ) : (cells μ n).Nodup := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells, List.nodup_append]
    refine ⟨List.Nodup.map (fun x y h => congrArg Prod.fst h) List.nodup_range, ih, ?_⟩
    rintro ⟨r,j⟩ h₁ ⟨r',j'⟩ h₂ h
    rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    rw [mem_colCells] at h₁
    rw [mem_cells] at h₂
    omega

private theorem cells_suffix (μ : YoungDiagram) {k n : ℕ} (h : k ≤ n) :
    ∃ l, cells μ n = l ++ cells μ k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact ⟨[],rfl⟩
  | succ n ih =>
    by_cases h' : k ≤ n
    · obtain ⟨l,hl⟩ := ih h'
      exact ⟨colCells μ n ++ l, by rw [cells,hl,List.append_assoc]⟩
    · have : k = n+1 := by omega
      subst k
      exact ⟨[],rfl⟩

private def offset (μ : YoungDiagram) (j : ℕ) : ℕ :=
  (cells μ (μ.rowLen 0)).length - (cells μ (j+1)).length

private theorem offset_adj (μ : YoungDiagram) {j : ℕ} (hj : j+1 < μ.rowLen 0) :
    offset μ j = offset μ (j+1) + μ.colLen (j+1) := by
  obtain ⟨l,hl⟩ := cells_suffix μ (show j+2 ≤ μ.rowLen 0 by omega)
  have hl' : (cells μ (j+2)).length = μ.colLen (j+1) + (cells μ (j+1)).length := by
    simp [cells, colCells]
  unfold offset
  rw [hl]
  simp only [List.length_append]
  change l.length + (cells μ (j+2)).length - (cells μ (j+1)).length = l.length + (cells μ (j+2)).length - (cells μ (j+2)).length + μ.colLen (j+1)
  omega

private theorem cell_at (μ : YoungDiagram) {r j : ℕ} (hj : j < μ.rowLen 0)
    (hr : r < μ.colLen j) :
    (cells μ (μ.rowLen 0))[offset μ j + r]? = some (r,j) := by
  obtain ⟨l,hl⟩ := cells_suffix μ (show j+1 ≤ μ.rowLen 0 by omega)
  have hoff : offset μ j = l.length := by simp [offset,hl]
  rw [hoff,hl]
  have hh : l.length + r < (l ++ cells μ (j+1)).length := by
    simp [cells, colCells]; omega
  rw [List.getElem?_eq_getElem hh, List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, cells]
  rw [List.getElem_append_left (by simp [colCells]; omega)]
  simp [colCells]

private theorem word_at {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {r j : ℕ}
    (hj : j < μ.rowLen 0) (hr : r < μ.colLen j) :
    (pathWord T)[offset μ j + r]? = some (T r j) := by
  rw [word_eq, List.getElem?_map, cell_at μ hj hr]
  rfl

private theorem exists_cell {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {p : ℕ}
    (hp : p < (pathWord T).length) :
    ∃ r j, j < μ.rowLen 0 ∧ r < μ.colLen j ∧ p = offset μ j + r := by
  let l := cells μ (μ.rowLen 0)
  have h : p < l.length := by simpa [word_eq,l] using hp
  generalize hpair : l[p] = c
  rcases c with ⟨r,j⟩
  have hcell : (r,j) ∈ l := hpair ▸ List.getElem_mem h
  obtain ⟨hj,hr⟩ := (mem_cells μ _ r j).mp hcell
  refine ⟨r,j,hj,hr,?_⟩
  have hc := cell_at μ hj hr
  have hc' := List.getElem?_eq_some_iff.mp hc
  obtain ⟨h',he⟩ := hc'
  exact (cells_nodup μ _).getElem_inj_iff.mp (hpair.trans he.symm)

private theorem height_step (i : ℕ) (w : List ℕ) {p a : ℕ}
    (h : w[p]? = some a) :
    height i w (p+1) = height i w p + increment i a := by
  simp [height, List.take_add_one, h]

private theorem height_mono_on (i : ℕ) (w : List ℕ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → height i w k ≤ height i w (k+1)) :
    height i w a ≤ height i w b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (ih (fun k hk hk' => h k hk (by omega))).trans (h b hab (by omega))

private theorem height_anti_on (i : ℕ) (w : List ℕ) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ k, a ≤ k → k < b → height i w (k+1) ≤ height i w k) :
    height i w b ≤ height i w a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact (h b hab (by omega)).trans (ih (fun k hk hk' => h k hk (by omega)))

private theorem inc_nonpos (i a : ℕ) (h : a ≠ i) : increment i a ≤ 0 := by
  unfold increment
  rw [if_neg h]
  split <;> omega

private theorem inc_nonneg (i a : ℕ) (h : a ≠ i+1) : 0 ≤ increment i a := by
  unfold increment
  rw [if_neg h]
  split <;> omega

private theorem word_bound {μ : YoungDiagram} (T : SemistandardYoungTableau μ) {r j : ℕ}
    (hj : j < μ.rowLen 0) (hr : r < μ.colLen j) :
    offset μ j + r < (pathWord T).length :=
  (List.getElem?_eq_some_iff.mp (word_at T hj hr)).choose

private theorem col_bound {μ : YoungDiagram} {r j : ℕ} (h : (r,j) ∈ μ) :
    j < μ.rowLen 0 :=
  YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le r) le_rfl h)

private theorem e_conditions {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i r j : ℕ) (hj : j < μ.rowLen 0) (hr : r < μ.colLen j)
    (h : stepInFirstMinimum i (pathWord T) (offset μ j+r)) :
    T r j = i+1 ∧
    (∀ s < r, T s j < i) ∧
    (∀ k < j, T r k ≤ i) := by
  obtain ⟨hp,hn,hmin,hfirst⟩ := h
  have hcell : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hs := height_step i _ (word_at T hj hr)
  have hneg := hfirst (offset μ j+r) le_rfl
  have ha : T r j = i+1 := by
    by_contra hh
    have := inc_nonneg i _ hh
    omega
  have habove : ∀ s < r, T s j < i := by
    intro s hs'
    have hlt := T.col_strict hs' hcell
    by_contra hh
    have hsr : s ≤ r-1 := by omega
    have hprev : r-1 < μ.colLen j := by omega
    have hprevcell : (r-1,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hprev
    have h₁ := T.col_weak hsr hprevcell
    have h₂ := T.col_strict (show r-1 < r by omega) hcell
    have hval : T (r-1) j = i := by omega
    have hstep := height_step i _ (word_at T hj hprev)
    rw [hval] at hstep
    simp [increment] at hstep
    have hstep' : height i (pathWord T) (offset μ j+r) =
        height i (pathWord T) (offset μ j+(r-1)) + 1 := by
      rw [show offset μ j+(r-1)+1 = offset μ j+r by omega] at hstep
      exact hstep
    rw [ha] at hs
    simp [increment] at hs
    have hh' := hfirst (offset μ j+(r-1)) (by omega)
    omega
  refine ⟨ha,habove,?_⟩
  intro k hk
  by_contra hh
  have hleftcell : (r,j-1) ∈ μ := μ.up_left_mem le_rfl (by omega) hcell
  have hlr : r < μ.colLen (j-1) := YoungDiagram.mem_iff_lt_colLen.mp hleftcell
  have hlj : j-1 < μ.rowLen 0 := by omega
  have h₁ := T.row_weak_of_le (show k ≤ j-1 by omega) hleftcell
  have h₂ := T.row_weak (show j-1 < j by omega) hcell
  have hval : T r (j-1) = i+1 := by omega
  have hoff' := offset_adj μ (show j-1+1 < μ.rowLen 0 by omega)
  have heq : j-1+1 = j := by omega
  rw [heq] at hoff'
  have hm : height i (pathWord T) (offset μ (j-1)+r) ≤
      height i (pathWord T) (offset μ j+r+1) := by
    apply height_anti_on i _ _ _ (by omega)
    intro q hq hq'
    by_cases hq'' : q < offset μ (j-1)
    · let s := q - offset μ j
      have hsq : q = offset μ j+s := by dsimp [s]; omega
      have hsr : s < μ.colLen j := by omega
      have hrs : r < s := by omega
      have hcell' : (s,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hsr
      have hlt := T.col_strict hrs hcell'
      have hinc := inc_nonpos i (T s j) (by omega)
      rw [hsq, height_step i _ (word_at T hj hsr)]
      omega
    · let s := q - offset μ (j-1)
      have hsq : q = offset μ (j-1)+s := by dsimp [s]; omega
      have hsr : s < r := by omega
      have hsl : s < μ.colLen (j-1) := by omega
      have hright : (s,j) ∈ μ := μ.up_left_mem (by omega) le_rfl hcell
      have hlt := T.row_weak (show j-1 < j by omega) hright
      have hlt' := habove s hsr
      have hinc := inc_nonpos i (T s (j-1)) (by omega)
      rw [hsq, height_step i _ (word_at T hlj hsl)]
      omega
  have hst := height_step i _ (word_at T hlj hlr)
  rw [hval] at hst
  simp [increment] at hst
  have hb := word_bound T hlj hlr
  have hmin' := hmin (offset μ (j-1)+r+1) (by omega)
  omega

private theorem f_conditions {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (i r j : ℕ) (hj : j < μ.rowLen 0) (hr : r < μ.colLen j)
    (h : stepOutOfLastMinimum i (pathWord T) (offset μ j+r)) :
    T r j = i ∧
    (∀ s, r < s → s < μ.colLen j → i+1 < T s j) ∧
    (∀ k, j < k → (r,k) ∈ μ → i+1 ≤ T r k) := by
  obtain ⟨hp,hmin,hlast⟩ := h
  have hcell : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hs := height_step i _ (word_at T hj hr)
  have hpos := hlast (offset μ j+r+1) (by omega) (by omega)
  have ha : T r j = i := by
    by_contra hh
    have := inc_nonpos i _ hh
    omega
  have hbelow : ∀ s, r < s → s < μ.colLen j → i+1 < T s j := by
    intro s hrs hs'
    have hscell : (s,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hs'
    have hlt := T.col_strict hrs hscell
    by_contra hh
    have hn : r+1 < μ.colLen j := by omega
    have hncell : (r+1,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hn
    have h₁ := T.col_strict (show r < r+1 by omega) hncell
    have h₂ := T.col_weak (show r+1 ≤ s by omega) hscell
    have hval : T (r+1) j = i+1 := by omega
    have hstep := height_step i _ (word_at T hj hn)
    rw [hval] at hstep
    simp [increment] at hstep
    rw [ha] at hs
    simp [increment] at hs
    have hb := word_bound T hj hn
    have hh' := hlast (offset μ j+(r+1)+1) (by omega) (by omega)
    have heq : offset μ j+(r+1) = offset μ j+r+1 := by omega
    rw [heq] at hstep hh'
    omega
  refine ⟨ha,hbelow,?_⟩
  intro k hk hkcell
  by_contra hh
  have hrightcell : (r,j+1) ∈ μ := μ.up_left_mem le_rfl (by omega) hkcell
  have hrr : r < μ.colLen (j+1) := YoungDiagram.mem_iff_lt_colLen.mp hrightcell
  have hrj : j+1 < μ.rowLen 0 := col_bound hrightcell
  have h₁ := T.row_weak (show j < j+1 by omega) hrightcell
  have h₂ := T.row_weak_of_le (show j+1 ≤ k by omega) hkcell
  have hval : T r (j+1) = i := by omega
  have hoff' := offset_adj μ hrj
  have hm : height i (pathWord T) (offset μ (j+1)+r+1) ≤
      height i (pathWord T) (offset μ j+r) := by
    apply height_mono_on i _ _ _ (by omega)
    intro q hq hq'
    by_cases hq'' : q < offset μ j
    · let s := q - offset μ (j+1)
      have hsq : q = offset μ (j+1)+s := by dsimp [s]; omega
      have hsr : s < μ.colLen (j+1) := by omega
      have hrs : r < s := by omega
      have hcell' : (s,j+1) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hsr
      have hcell'' : (s,j) ∈ μ := μ.up_left_mem le_rfl (by omega) hcell'
      have hlt := T.row_weak (show j < j+1 by omega) hcell'
      have hlt' := hbelow s hrs (YoungDiagram.mem_iff_lt_colLen.mp hcell'')
      have hinc := inc_nonneg i _ (show T s (j+1) ≠ i+1 by omega)
      rw [hsq, height_step i _ (word_at T hrj hsr)]
      omega
    · let s := q - offset μ j
      have hsq : q = offset μ j+s := by dsimp [s]; omega
      have hsr : s < r := by omega
      have hsl : s < μ.colLen j := by omega
      have hlt := T.col_strict hsr hcell
      have hinc := inc_nonneg i _ (show T s j ≠ i+1 by omega)
      rw [hsq, height_step i _ (word_at T hj hsl)]
      omega
  have hst := height_step i _ (word_at T hrj hrr)
  rw [hval] at hst
  simp [increment] at hst
  have hb := word_bound T hrj hrr
  have hmin' := hmin (offset μ (j+1)+r) (by omega)
  omega


private def edit {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r j v : ℕ) (hc : (r,j) ∈ μ)
    (hl : ∀ k < j, T r k ≤ v)
    (hr : ∀ k, j < k → (r,k) ∈ μ → v ≤ T r k)
    (hu : ∀ s < r, T s j < v)
    (hd : ∀ s, r < s → (s,j) ∈ μ → v < T s j) :
    SemistandardYoungTableau μ where
  entry s k := if (s,k) = (r,j) then v else T s k
  row_weak' := by
    intro s k₁ k₂ hk hcell
    split_ifs with h₁ h₂ h₂
    · simp only [Prod.mk.injEq] at h₁ h₂
      omega
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
      exact hr k₂ hk hcell
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
      exact hl k₁ hk
    · exact T.row_weak hk hcell
  col_strict' := by
    intro s₁ s₂ k hs hcell
    split_ifs with h₁ h₂ h₂
    · simp only [Prod.mk.injEq] at h₁ h₂
      omega
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
      exact hd s₂ hs hcell
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₂
      exact hu s₁ hs
    · exact T.col_strict hs hcell
  zeros' := by
    intro s k hcell
    split_ifs with h
    · exact False.elim (hcell (h.symm ▸ hc))
    · exact T.zeros hcell

private theorem edit_word {μ : YoungDiagram} (T : SemistandardYoungTableau μ)
    (r j v : ℕ) (hc : (r,j) ∈ μ)
    (hl : ∀ k < j, T r k ≤ v)
    (hr : ∀ k, j < k → (r,k) ∈ μ → v ≤ T r k)
    (hu : ∀ s < r, T s j < v)
    (hd : ∀ s, r < s → (s,j) ∈ μ → v < T s j) :
    pathWord (edit T r j v hc hl hr hu hd) = (pathWord T).set (offset μ j+r) v := by
  rw [word_eq, word_eq T]
  let l := cells μ (μ.rowLen 0)
  have hcell := cell_at μ (col_bound hc) (YoungDiagram.mem_iff_lt_colLen.mp hc)
  obtain ⟨hp,he⟩ := List.getElem?_eq_some_iff.mp hcell
  apply List.ext_getElem (by simp)
  intro q hq hq'
  rw [List.getElem_map, List.getElem_set]
  simp only [List.getElem_map]
  change (if (l[q]'(by simpa [l] using hq)) = (r,j) then v else T (l[q]'(by simpa [l] using hq)).1 (l[q]'(by simpa [l] using hq)).2) =
    if offset μ j+r = q then v else T (l[q]'(by simpa [l] using hq)).1 (l[q]'(by simpa [l] using hq)).2
  have hi : (l[q]'(by simpa [l] using hq)) = (r,j) ↔ q = offset μ j+r := by
    rw [← he]
    exact (cells_nodup μ _).getElem_inj_iff
  by_cases h : q = offset μ j+r
  · rw [if_pos (hi.mpr h), if_pos h.symm]
  · rw [if_neg (fun hh => h (hi.mp hh)), if_neg (fun hh => h hh.symm)]

theorem e_closed {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i p : ℕ)
    (h : stepInFirstMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p i := by
  obtain ⟨r,j,hj,hr,rfl⟩ := exists_cell T h.1
  obtain ⟨ha,hu,hl⟩ := e_conditions T i r j hj hr h
  have hc : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hright : ∀ k, j < k → (r,k) ∈ μ → i ≤ T r k := by
    intro k hk hkcell
    have := T.row_weak hk hkcell
    omega
  have hbelow : ∀ s, r < s → (s,j) ∈ μ → i < T s j := by
    intro s hs hscell
    have := T.col_strict hs hscell
    omega
  exact ⟨edit T r j i hc hl hright hu hbelow, edit_word T r j i hc hl hright hu hbelow⟩

theorem f_closed {μ : YoungDiagram} (T : SemistandardYoungTableau μ) (i p : ℕ)
    (h : stepOutOfLastMinimum i (pathWord T) p) :
    ∃ T' : SemistandardYoungTableau μ, pathWord T' = (pathWord T).set p (i+1) := by
  obtain ⟨r,j,hj,hr,rfl⟩ := exists_cell T h.1
  obtain ⟨ha,hd,hri⟩ := f_conditions T i r j hj hr h
  have hc : (r,j) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hr
  have hleft : ∀ k < j, T r k ≤ i+1 := by
    intro k hk
    have := T.row_weak hk hc
    omega
  have habove : ∀ s < r, T s j < i+1 := by
    intro s hs
    have := T.col_strict hs hc
    omega
  have hbelow : ∀ s, r < s → (s,j) ∈ μ → i+1 < T s j := by
    intro s hs hscell
    exact hd s hs (YoungDiagram.mem_iff_lt_colLen.mp hscell)
  exact ⟨edit T r j (i+1) hc hleft hri habove hbelow,
    edit_word T r j (i+1) hc hleft hri habove hbelow⟩

end OMA.Aux_mo_393003

theorem OMA.solution : type_of% @OMA.S_mo_393003.main := by
  exact ⟨OMA.Aux_mo_393003.equivalence, fun _ T i p =>
    ⟨OMA.Aux_mo_393003.e_closed T i p, OMA.Aux_mo_393003.f_closed T i p⟩⟩
