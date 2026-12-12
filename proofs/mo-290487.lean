import OMAStatements.S_mo_290487

/-!
# Anchored increasing triples in permutations

FindStat posed this question and its joint refinement on MathOverflow (290487,
CC BY-SA). SantaDemolisher formalized the catalogue statement and the FindStat
maps Mp00068 and Mp00089. This proof is contributed by @loredan1994 with Codex.
We use the Simion–Schmidt map and count marked adjacencies and superdiagonal
entries by removing the forced entries in each permutation.
-/

section
/-! Structural properties of SantaDemolisher's formalization of FindStat's
Simion–Schmidt and inverse Kreweras maps (MathOverflow 290487). -/
namespace Vincular

open OMA.S_mo_290487

def q0 (w : Word) : Prop := w.Perm ((List.range w.length).map (·+1))

theorem q1 {w : Word} {i : ℕ} (hi : i<w.length) : entry w i = w[i] := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem q2 (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem (by simp [positions])
  intro i h₁ h₂
  simp [positions, q1 h₂]

theorem q3 {w : Word} (h : q0 w) (x : ℕ) :
    x∈w ↔ 0<x ∧ x≤w.length := by
  rw [h.mem_iff,List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨pos,le⟩
    exact ⟨x-1,by omega,by omega⟩

theorem q4 {w : Word} (h : q0 w) : w.Nodup :=
  h.nodup_iff.mpr (List.nodup_range.map (by intro i j h; exact Nat.succ.inj h))

theorem q5 {w : Word} (hw : w.Nodup) {i : ℕ} (hi : i<w.length) :
    w.idxOf (entry w i) = i := by rw [q1 hi]; exact hw.idxOf_getElem i hi

theorem q6 {w : Word} {v : ℕ} (hv : v ∈ w) : entry w (w.idxOf v) = v := by
  have := List.idxOf_lt_length_iff.mpr hv
  rw [q1 this,List.getElem_idxOf]

def q7 (w : Word) := (positions w).filter (fun i => !(leftMin w i))
def q8 (w : Word) := ((q7 w).map (entry w)).mergeSort (fun a b => a ≥ b)
def q9 (w : Word) (i : ℕ) := ((q7 w).filter (· < i)).length

theorem q10 (w : Word) : (simionSchmidt w).length = w.length := by
  simp [simionSchmidt,positions]

theorem q11 {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (simionSchmidt w) i = if leftMin w i then entry w i else entry (q8 w) (q9 w i) := by
  have lt : i < (simionSchmidt w).length := by simpa [q10] using hi
  rw [q1 lt]
  simp [simionSchmidt,positions,q7,q9,q8]

private theorem q12 (l : List ℕ) (asc : l.Pairwise (·<·)) (i : ℕ) (hi : i<l.length) :
    (l.filter (· < l[i])).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp asc
    cases i with
    | zero =>
      have none : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr (by
        intro t ht; have := all t ht; simp; omega)
      simp [none]
    | succ i =>
      have lt : i<xs.length := by simpa using hi
      have xt := all xs[i] (List.getElem_mem ..)
      simp [xt,ih tail i lt]

private theorem q13 (w : Word) : (q7 w).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

private theorem q14 (w : Word) :
    (q7 w).map (fun i => entry (q8 w) (q9 w i)) = q8 w := by
  have len : (q8 w).length = (q7 w).length := by simp [q8]
  apply List.ext_getElem (by simpa only [List.length_map] using len.symm)
  intro i hi hj
  have lt : i<(q7 w).length := by omega
  simp only [List.getElem_map, q9,q12 _ (q13 w) i lt,q1 hj]

theorem q15 (w : Word) : (simionSchmidt w).Perm w := by
  let f (i : ℕ) := if leftMin w i then entry w i else entry (q8 w) (q9 w i)
  let recs := (positions w).filter (leftMin w)
  have hp : (recs++q7 w).Perm (positions w) := List.filter_append_perm .. 
  have records : recs.map f = recs.map (entry w) := by
    apply List.map_congr_left
    intro i hi
    have hr := (List.mem_filter.mp hi).2
    simp [f,hr]
  have holes : (q7 w).map f = q8 w := by
    rw [←q14 w]
    apply List.map_congr_left
    intro i hi
    have hr : leftMin w i = false := by simpa using (List.mem_filter.mp hi).2
    simp [f,hr]
  change ((positions w).map f).Perm w
  have p := (hp.map f).symm
  simp only [List.map_append,records,holes] at p
  have q := hp.map (entry w)
  rw [List.map_append] at q
  have e := p.trans (((List.mergeSort_perm _ _).append_left _).trans q)
  rwa [q2 w] at e

theorem q16 {w : Word} (hw : q0 w) : q0 (simionSchmidt w) := by
  simpa only [q0,q10] using (q15 w).trans hw

theorem q17 {w : Word} {i : ℕ} : i ∈ q7 w ↔ i<w.length ∧ leftMin w i=false := by
  simp [q7,positions]

theorem q18 {w : Word} {i j : ℕ} (hi : i∈q7 w) (hj : j∈q7 w) (lt : i<j) :
    entry (simionSchmidt w) j ≤ entry (simionSchmidt w) i := by
  have ha := q13 w
  have xi := List.idxOf_lt_length_iff.mpr hi
  have xj := List.idxOf_lt_length_iff.mpr hj
  let G := q7 w
  have ix : G[G.idxOf i]=i := List.getElem_idxOf xi
  have jx : G[G.idxOf j]=j := List.getElem_idxOf xj
  have ij : G.idxOf i < G.idxOf j := by
    rcases lt_trichotomy (G.idxOf i) (G.idxOf j) with l|e|g
    · exact l
    · have : i=j := by
        calc
          i = entry G (G.idxOf i) := (q6 hi).symm
          _ = entry G (G.idxOf j) := by rw [e]
          _ = j := q6 hj
      omega
    · have rev := List.pairwise_iff_getElem.mp ha _ _ xj xi g
      change G[G.idxOf j] < G[G.idxOf i] at rev
      omega
  obtain ⟨ui,fi⟩ := q17.mp hi
  obtain ⟨uj,fj⟩ := q17.mp hj
  rw [q11 ui,q11 uj,fi,fj]
  simp only [Bool.false_eq_true,if_false]
  have ri : q9 w i = G.idxOf i := by
    have eq := q12 G ha (G.idxOf i) xi
    rw [ix] at eq
    exact eq
  have rj : q9 w j = G.idxOf j := by
    have eq := q12 G ha (G.idxOf j) xj
    rw [jx] at eq
    exact eq
  have sl : (q8 w).length = G.length := by simp [q8,G]
  have sorted : (q8 w).Pairwise (·≥·) := by
    simpa [q8] using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a≥b))
      (by intros; simp_all; omega) (by intros; simp; omega) ((q7 w).map (entry w))
  rw [ri,rj,q1 (w:=q8 w) (i:=G.idxOf i) (by rw [sl]; exact xi),
      q1 (w:=q8 w) (i:=G.idxOf j) (by rw [sl]; exact xj)]
  apply List.pairwise_iff_getElem.mp sorted _ _ _ _ ij

end Vincular
end

section
namespace VincularSimion
open OMA.S_mo_290487

@[simp] theorem length_simion (w : Word) : (simionSchmidt w).length = w.length := Vincular.q10 w

theorem q19 {w : Word} {i : ℕ} : leftMin w i = true ↔ ∀ j < i, entry w i < entry w j := by
  simp [leftMin]

theorem q20 (w : Word) {i j k : ℕ} (ij : i<j) (jk : j<k) (hk : k<w.length) :
    ¬(entry (simionSchmidt w) i < entry (simionSchmidt w) j ∧
       entry (simionSchmidt w) j < entry (simionSchmidt w) k) := by
  have same (a b : ℕ) (ab : a<b) (hb : b<w.length) (hr : leftMin w a = leftMin w b) :
      entry (simionSchmidt w) b ≤ entry (simionSchmidt w) a := by
    cases ha : leftMin w a with
    | false => exact Vincular.q18 (Vincular.q17.mpr ⟨by omega, ha⟩) (Vincular.q17.mpr ⟨hb, hr.symm.trans ha⟩) ab
    | true =>
      have hrec := hr.symm.trans ha
      have h := q19.mp hrec a ab
      simpa [Vincular.q11 (show a<w.length by omega), Vincular.q11 hb, ha, hrec] using h.le
  intro ⟨hij,hjk⟩
  have H₁ := same i j ij (by omega)
  have H₂ := same j k jk hk
  have H₃ := same i k (by omega) hk
  have pair : leftMin w i = leftMin w j ∨ leftMin w j = leftMin w k ∨ leftMin w i = leftMin w k := by
    cases leftMin w i <;> cases leftMin w j <;> cases leftMin w k <;> decide
  rcases pair with p|p|p
  · exact (Nat.not_lt_of_ge (H₁ p)) hij
  · exact (Nat.not_lt_of_ge (H₂ p)) hjk
  · exact (Nat.not_lt_of_ge (H₃ p)) (lt_trans hij hjk)

theorem q21 {w : Word} {p : ℕ} (hp : p<w.length) (one : entry w p=1)
    (lower : ∀ j < p, 1 < entry w j) : entry (simionSchmidt w) p = 1 := by
  have hrec : leftMin w p = true := q19.mpr (by simpa [one] using lower)
  simp [Vincular.q11 hp, hrec, one]

theorem q22 (w : Word) : (simionSchmidt w).Perm w := Vincular.q15 w

theorem q23 (w : Word) {i : ℕ} (hi : i<w.length) : entry w i ∈ w := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem q24 {w : Word} (hn : w.Nodup) {i j : ℕ} (hi : i<w.length) (hj : j<w.length)
    (hne : i ≠ j) : entry w i ≠ entry w j := by
  simpa [entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
    (mt (hn.getElem_inj_iff (i:=i) (j:=j) (hi:=hi) (hj:=hj)).mp hne)

theorem q25 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p : ℕ}
    (hp : p < w.length) (one : entry w p = 1) : entry (simionSchmidt w) p = 1 := by
  apply q21 hp one
  intro i hip
  have hi : i < w.length := lt_trans hip hp
  have H := q24 hn hi hp (Nat.ne_of_lt hip)
  have P := positive _ (q23 w hi)
  omega

theorem q26 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q : ℕ}
    (hp : p < w.length) (one : entry w p = 1) (two : entry w q = 2) (hq : q < p) :
    entry (simionSchmidt w) q = 2 := by
  have bound := lt_trans hq hp
  have hrecord : leftMin w q = true := by
    apply q19.mpr
    intro i hiq
    have hi : i < w.length := lt_trans hiq bound
    have H := q24 hn hi hp (by omega)
    have G := q24 hn hi bound (by omega)
    have P := positive _ (q23 w hi)
    omega
  simp [Vincular.q11 bound, hrecord, two]

theorem q27 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q j : ℕ}
    (hq : q<w.length) (one : entry w p = 1) (two : entry w q = 2) (pq : p<q)
    (jpos : entry (simionSchmidt w) j = 2) : p<j := by
  by_contra! hle
  have hp : p < w.length := by omega
  have hj : j < w.length := by omega
  have sq : q < (simionSchmidt w).length := by simpa using hq
  have sp : p < (simionSchmidt w).length := by simpa using hp
  have sj : j < (simionSchmidt w).length := by simpa using hj
  have changed := q22 w
  have nd := changed.nodup_iff.mpr hn
  have opos := q25 hn positive hp one
  have memq : q ∈ Vincular.q7 w := by
    apply Vincular.q17.mpr ⟨hq, ?_⟩
    cases h : leftMin w q with
    | false => rfl
    | true => have H := q19.mp h p pq; omega
  have memj : j ∈ Vincular.q7 w := by
    apply Vincular.q17.mpr ⟨hj, ?_⟩
    cases h : leftMin w j with
    | false => rfl
    | true =>
      have ej : entry (simionSchmidt w) j = entry w j := by simp [Vincular.q11 hj, h]
      have H := q24 hn hj hq (by omega)
      omega
  have le := Vincular.q18 memj memq (by omega)
  have neq2 := q24 nd sq sj (by omega)
  have neq1 := q24 nd sq sp (by omega)
  have pos := positive _ (changed.mem_iff.mp (q23 _ sq))
  omega

theorem q5 {w : Word} (hn : w.Nodup) {j : ℕ} (hj : j < w.length) :
    w.idxOf (entry w j) = j := by
  simpa [entry, List.getElem?_eq_getElem hj] using hn.idxOf_getElem j hj

theorem q6 {w : Word} {x : ℕ} (hx : x ∈ w) : entry w (w.idxOf x) = x := by
  simp [entry, hx]

theorem q28 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have os := q25 hn positive hp (q6 one)
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (q5 ((q22 w).nodup_iff.mpr hn) (by simpa using hp))

theorem q29 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 2 < w.idxOf 1) : (simionSchmidt w).idxOf 2 = w.idxOf 2 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have hq := List.idxOf_lt_length_iff.mpr two
  have os := q26 hn positive hp (q6 one) (q6 two) lt
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (q5 ((q22 w).nodup_iff.mpr hn) (by simpa using hq))

theorem q30 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 1 < w.idxOf 2) : w.idxOf 1 < (simionSchmidt w).idxOf 2 :=
  q27 hn positive (List.idxOf_lt_length_iff.mpr two) (q6 one) (q6 two) lt
    (q6 ((q22 w).mem_iff.mpr two))

theorem q31 {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w)
    {i j : ℕ} (lb : w.idxOf 1 < i) (lt : i<j) (hj : j<w.length) :
    entry (simionSchmidt w) j < entry (simionSchmidt w) i := by
  have hi := lt_trans lt hj
  have hs := (q22 w).nodup_iff.mpr hn
  have hp := List.idxOf_lt_length_iff.mpr one
  have ne := q24 hs (i:=i) (j:=w.idxOf 1) (by simpa) (by simpa) (by omega)
  have neq := q24 hs (i:=i) (j:=j) (by simpa) (by simpa) (by omega)
  have os := q25 hn positive hp (q6 one)
  have pos := positive _ ((q22 w).mem_iff.mp (q23 (simionSchmidt w) (i:=i) (by simpa)))
  have nt := q20 w lb lt hj
  omega




end VincularSimion
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Move the first letter to its reflected position. Arrange the two intervals
on either side of the letter in the order needed for the anchor gap. -/
def q32 {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val = a.val then n-1-a.val else if a.val < x.val then x.val-a.val-1 else n-a.val+x.val, by
    have := x.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  invFun y := ⟨if y.val = n-1-a.val then a.val else if y.val < n-1-a.val then y.val+a.val+1 else y.val-(n-a.val), by
    have := y.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  left_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega

@[simp] theorem letterMap_self {n} (a : Fin n) : q32 a a = a.rev := by
  apply Fin.ext
  simp [q32, Fin.rev]
  omega

def q33 {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :=
  (π.trans (q32 (π 0))).symm

def q34 {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :=
  σ.symm.trans (q32 (σ.symm 0).rev).symm

def q35 (n : ℕ) [NeZero n] : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := q33
  invFun := q34
  left_inv π := by
    ext i
    simp [q33, q34]
  right_inv σ := by
    have h : (q32 (σ.symm 0).rev).symm (σ.symm 0) = (σ.symm 0).rev := by
      apply (q32 (σ.symm 0).rev).injective
      simp
    ext i
    simp [q33,q34,h]

abbrev q36 {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (π i).val + 1

@[simp] theorem entry_word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (q36 π) i.val = (π i).val+1 := by
  simp [entry, q36, i.isLt]

theorem q37 {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (q36 π).idxOf (a.val+1) = (π.symm a).val := by
  have hn : (q36 π).Nodup := List.nodup_ofFn_ofInjective
    (fun _ _ h => π.injective (Fin.ext (Nat.add_right_cancel h)))
  have hi : (π.symm a).val < (q36 π).length := by simpa [q36] using (π.symm a).isLt
  simpa [q36] using hn.idxOf_getElem (π.symm a).val hi

theorem q38 {n} (π : Equiv.Perm (Fin n)) :
    (q36 π).Perm ((List.range n).map (·+1)) := by
  have he : (List.range n).map (·+1) = List.ofFn (fun i : Fin n => i.val+1) := by
    apply List.ext_getElem <;> simp
  rw [he]
  exact π.ofFn_comp_perm (fun i : Fin n => i.val+1)

end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

theorem q39 (n b : ℕ) :
    ((List.range n).filter (fun k => decide (b < k+1))).length = n-b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : b ≤ n <;> simp [List.filter_cons, h, Nat.lt_succ_iff] <;> omega

theorem q40 (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem
  · simp [positions]
  · intro i _ h
    simp [positions,entry,h]

theorem q41 (w : Word) (hu : w.Perm ((List.range w.length).map (·+1)))
    (ha : entry w 0 < entry w 1) :
    anchoredTwo w = w.length - entry w 1 := by
  have he : ((positions w).filter fun k =>
      1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k) =
      ((positions w).filter fun k => decide (entry w 1 < entry w k)) := by
    apply List.filter_congr
    intro k hk
    by_cases h : 1 < k
    · simp [h, ha]
    · interval_cases k <;> simp [ha, Nat.not_lt.mpr ha.le]
  rw [anchoredTwo, he]
  let p := fun v : ℕ => decide (entry w 1 < v)
  have heq : ((positions w).filter (p ∘ entry w)).length = (w.filter p).length := by
    conv_rhs => rw [← q40 w, List.filter_map, List.length_map]
  change ((positions w).filter (p ∘ entry w)).length = _
  rw [heq, (hu.filter p).length_eq, List.filter_map, List.length_map]
  exact q39 _ _

theorem q42 {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (q36 π) = if (π 0).val < (π 1).val then n+1-(π 1).val else 0 := by
  have a : entry (q36 π) 0 = (π 0).val+1 := entry_word π 0
  have b : entry (q36 π) 1 = (π 1).val+1 := by simpa using entry_word π 1
  by_cases h : (π 0).val < (π 1).val
  · rw [if_pos h, q41]
    · rw [b]
      simp only [q36, List.length_ofFn]
      omega
    · simpa [q36] using q38 π
    · omega
  · rw [if_neg h, anchoredTwo]
    have hd : ¬ entry (q36 π) 0 < entry (q36 π) 1 := by omega
    simp only [decide_eq_false hd, Bool.and_false, Bool.false_and ]
    simp
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

theorem q43 {n} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (q36 π) =
      ((q36 (q35 (n+2) π)).idxOf 1) -
      ((q36 (q35 (n+2) π)).idxOf 2) - 1 := by
  have hp := q37 (q35 (n+2) π) (0 : Fin (n+2))
  have hq := q37 (q35 (n+2) π) (1 : Fin (n+2))
  simp only [Fin.val_zero, Fin.val_one] at hp hq
  rw [q42, hp, hq]
  change _ = (q32 (π 0) (π 0)).val - (q32 (π 0) (π 1)).val - 1
  have hne : (π 1).val ≠ (π 0).val := by
    intro e
    have e' : (1 : Fin (n+2)) = 0 := π.injective (Fin.ext e)
    simp at e'
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  simp only [q32, Equiv.coe_fn_mk, if_pos rfl, if_neg hne]
  split_ifs <;> omega

theorem q44 {α : Type} (n : ℕ) (f g : Word → α)
    (e : Equiv.Perm (Equiv.Perm (Fin n))) (h : ∀ π, f (q36 π) = g (q36 (e π))) :
    distribution n f = distribution n g := by
  let G := fun π : Equiv.Perm (Fin n) => g (q36 π)
  have he : (fun π : Equiv.Perm (Fin n) => f (q36 π)) = G ∘ e := funext h
  change Multiset.map _ _ = Multiset.map G _
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem q45 (n : ℕ) :
    distribution (n+2) anchoredTwo =
      distribution (n+2) (fun w => w.idxOf 1 - w.idxOf 2 - 1) :=
  q44 _ _ _ (q35 _) q43

end Vincular
end

section
/-! The record statistic of the maps in SantaDemolisher's FindStat formalization. -/
namespace Vincular
open OMA.S_mo_290487

def q46 (n i : ℕ) := (i+1)%n+1
def q47 (w : Word) (i : ℕ) := w.idxOf (q46 w.length i)

theorem q48 {n : ℕ} (h : 0<n) : q46 n (n-1) = 1 := by
  simp [q46,show n-1+1=n by omega]

theorem q49 {n i : ℕ} (hi : i<n-1) : q46 n i=i+2 := by
  simp [q46,Nat.mod_eq_of_lt (show i+1<n by omega)]

theorem q50 {w : Word} (hw : q0 w) (hn : 0<w.length) (i : ℕ) :
    entry w (q47 w i) = q46 w.length i ∧ q47 w i < w.length := by
  have hm : q46 w.length i ∈ w := (q3 hw _).mpr (by
    have := Nat.mod_lt (i+1) hn
    unfold q46; omega)
  exact ⟨q6 hm,List.idxOf_lt_length_iff.mpr hm⟩

theorem q51 {w : Word} (hw : q0 w) (hn : 0<w.length) :
    ((positions w).map (q47 w)).Perm (positions w) := by
  have d : (positions w).Nodup := List.nodup_range
  have inj : ∀ i∈positions w, ∀ j∈positions w, q47 w i=q47 w j → i=j := by
    intro i hi j hj e
    simp [positions] at hi hj
    have eq := (q50 hw hn i).1.symm.trans ((congrArg (entry w) e).trans (q50 hw hn j).1)
    by_cases il : i=w.length-1 <;> by_cases jl : j=w.length-1
    · omega
    · rw [il,q48 hn,q49 (by omega)] at eq; omega
    · rw [jl,q48 hn,q49 (by omega)] at eq; omega
    · rw [q49 (i:=i) (by omega),q49 (i:=j) (by omega)] at eq; omega
  apply (List.perm_ext_iff_of_nodup (d.map_on inj) d).mpr
  intro t
  simp only [positions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (q50 hw hn i).2
  · intro ht
    have mv : entry w t ∈ w := q1 ht ▸ List.getElem_mem ht
    have ⟨vpos,vle⟩ := (q3 hw _).mp mv
    by_cases one : entry w t = 1
    · refine ⟨w.length-1,by omega,?_⟩
      rw [q47,q48 hn,←one,q5 (q4 hw) ht]
    · refine ⟨entry w t-2,by omega,?_⟩
      rw [q47,q49 (by omega),show entry w t-2+2=entry w t by omega,q5 (q4 hw) ht]

theorem q52 {w : Word} (hw : q0 w) (hn : 0<w.length) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have mo : 1∈w := (q3 hw _).mpr (by omega)
  have hp := List.idxOf_lt_length_iff.mpr mo
  have lmin : leftMin w (w.idxOf 1)=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hl := List.mem_range.mp hj
    have hj' : j<w.length := by omega
    have mem : entry w j ∈ w := q1 hj' ▸ List.getElem_mem hj'
    have pos := ((q3 hw _).mp mem).1
    have ne : entry w j ≠ 1 := by
      intro e
      have eq := q5 (q4 hw) hj'
      rw [e] at eq
      omega
    simp [q6 mo]; omega
  have eo : entry (simionSchmidt w) (w.idxOf 1)=1 := by simp [q11 hp,lmin,q6 mo]
  have eq := q5 (q4 (q16 hw)) (i := w.idxOf 1) (q10 w ▸ hp)
  rwa [eo] at eq

theorem q53 {w : Word} (hw : q0 w) {i : ℕ} (lo : w.idxOf 1 < i) (hi : i<w.length) :
    i ∈ q7 w := by
  apply q17.mpr
  refine ⟨hi,?_⟩
  have mo : 1∈w := (q3 hw _).mpr (by omega)
  have mv : entry w i∈w := q1 hi ▸ List.getElem_mem hi
  have pos := ((q3 hw _).mp mv).1
  by_contra! h
  have ht : leftMin w i = true := by simpa using h
  have l := List.all_eq_true.mp ht _ (List.mem_range.mpr lo)
  simp [q6 mo] at l
  omega

theorem q54 {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (invKreweras w) i = q47 w i + 1 := by
  have lt : i<(invKreweras w).length := by simpa [invKreweras,positions] using hi
  rw [q1 lt]
  simp [invKreweras,positions,q47,q46]

private theorem q55 (n p : ℕ) :
    (List.range n).countP (fun i => decide (p ≤ i)) = n-p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : p≤n <;> simp [h] <;> omega

theorem q56 {w : Word} (hw : q0 w) (hn : 0<w.length) :
    rightRecords (fun a b => a>b) (invKreweras (simionSchmidt w)) = w.length-w.idxOf 1 := by
  let s := simionSchmidt w
  have hs : q0 s := q16 hw
  have len : s.length=w.length := q10 w
  have hsn : 0<s.length := by omega
  have ov : q47 s (s.length-1)=w.idxOf 1 := by rw [q47,q48 hsn,q52 hw hn]
  have rpos : positions (invKreweras s) = positions s := by simp [positions,invKreweras]
  change rightRecords _ (invKreweras s) = _
  unfold rightRecords
  rw [rpos,←List.countP_eq_length_filter]
  let p := w.idxOf 1
  have rr : (positions s).countP (fun i => (positions s).all fun j =>
      decide (j ≤ i) || decide (entry (invKreweras s) i > entry (invKreweras s) j)) =
      (positions s).countP ((fun k => decide (p ≤ k)) ∘ q47 s) := by
    apply List.countP_congr
    intro i hi
    have ilt := List.mem_range.mp hi
    simp only [Function.comp_apply,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true]
    constructor
    · intro h
      have lj : s.length-1<s.length := by omega
      have sub := h (s.length-1) (List.mem_range.mpr lj)
      rw [q54 ilt,q54 lj,ov] at sub
      by_cases eq : i=s.length-1
      · rw [eq,ov]
      · dsimp [p]; omega
    · intro h j hj
      have jlt := List.mem_range.mp hj
      by_cases ij : j ≤ i
      · exact Or.inl ij
      right
      rw [q54 ilt,q54 jlt]
      have iv := (q50 hs hsn i)
      have jv := (q50 hs hsn j)
      have ne : q47 s i ≠ q47 s j := by
        intro e
        have eq := iv.1.symm.trans ((congrArg (entry s) e).trans jv.1)
        rw [q49 (i:=i) (by omega)] at eq
        by_cases jl : j=s.length-1
        · rw [jl,q48 hsn] at eq; omega
        · rw [q49 (i:=j) (by omega)] at eq; omega
      by_cases jl : j=s.length-1
      · rw [jl,ov] at ne ⊢; dsimp [p] at h; omega
      have pv : q47 s i ≠ p := by
        intro e
        have mo : 1∈s := (q3 hs _).mpr (by omega)
        have oneval : entry s p=1 := by
          change entry (simionSchmidt w) (w.idxOf 1)=1
          rw [←q52 hw hn]; exact q6 mo
        rw [e,oneval,q49 (by omega)] at iv
        omega
      by_contra! bad
      have hlt : q47 s i < q47 s j := by omega
      have gi := q53 hw (i:=q47 s i) (by change p < _; omega) (by omega)
      have gj := q53 hw (i:=q47 s j) (by change p < _; omega) (by omega)
      have dec := q18 gi gj hlt
      change entry s _ ≤ entry s _ at dec
      rw [iv.1,jv.1,q49 (i:=i) (by omega),q49 (i:=j) (by omega)] at dec
      omega
  rw [rr,←List.countP_map,(q51 hs hsn).countP_congr (by intros; rfl)]
  exact (q55 s.length p).trans (by rw [len])
end Vincular
end

section
/-! In the inverse Kreweras map of a 123-avoiding q36, every anchored
increasing triple ends at the final entry (the original position of 1).
This uses SantaDemolisher's formalization of FindStat Mp00089. -/
namespace Vincular
open OMA.S_mo_290487

private theorem q57 (n a b : ℕ) :
    (List.range n).countP (fun k => decide (a<k ∧ k<b)) = min n b - (a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : a<n ∧ n<b <;> simp [h] <;> omega

private theorem q58 (l : List ℕ) (f : ℕ → Bool) :
    (l.map (fun i => if f i then 1 else 0)).sum = l.countP f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,List.countP_cons,Nat.add_comm]

theorem q59 {s : Word} (hs : q0 s) (hn : 2 ≤ s.length)
    (avoid : ∀ {i j k : ℕ}, i < j → j < k → k < s.length →
      ¬ (entry s i < entry s j ∧ entry s j < entry s k)) :
    anchoredOne (invKreweras s) = s.idxOf 1 - s.idxOf 2 - 1 := by
  have pos : 0<s.length := by omega
  let v := invKreweras s
  let last := s.length-1
  have hlast : last<s.length := by dsimp [last]; omega
  let p := s.idxOf 1
  let q := s.idxOf 2
  have p_lt : p<s.length := List.idxOf_lt_length_iff.mpr ((q3 hs _).mpr (by omega))
  have zero_val : q47 s 0=q := by
    dsimp [q,q47]
    rw [q49 (show 0<s.length-1 by omega)]
  have last_val : q47 s last=p := by simp [last,q47,p,q48 pos]
  have vpos : positions v=positions s := by simp [v,positions,invKreweras]
  let test (j k : ℕ) : Bool := decide (0<j) && decide (j<k) &&
    decide (entry v 0<entry v j) && decide (entry v j<entry v k)
  let good (j : ℕ) := decide (q < q47 s j ∧ q47 s j<p)
  have test_iff (j k : ℕ) (hj : j<s.length) (hk : k<s.length) :
      test j k = true ↔ good j=true ∧ k=last := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,good, v,q54 pos,q54 hj,q54 hk,zero_val]
    constructor
    · rintro ⟨⟨⟨jpos,jk⟩,qj⟩,jk'⟩
      have kl : k=last := by
        by_contra ne
        have k_lt : k<s.length-1 := by change k≠s.length-1 at ne; omega
        have hm := avoid (i:=q47 s 0) (j:=q47 s j) (k:=q47 s k)
          (by omega) (by omega) (q50 hs pos k).2
        have e0 := (q50 hs pos 0).1
        have ej := (q50 hs pos j).1
        have ek := (q50 hs pos k).1
        rw [e0,ej,ek,q49 (i:=0) (by omega),q49 (i:=j) (by omega),q49 k_lt] at hm
        omega
      subst k
      rw [last_val] at jk'
      exact ⟨⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨⟨qj,jp⟩,rfl⟩
      have nz : j≠0 := by intro e; rw [e,zero_val] at qj; omega
      have nl : j≠last := by intro e; rw [e,last_val] at jp; omega
      rw [last_val]
      dsimp [last] at *
      omega
  have inner (j : ℕ) (hj : j∈positions s) :
      ((positions s).filter (test j)).length = if good j then 1 else 0 := by
    rw [←List.countP_eq_length_filter]
    by_cases h : good j=true
    · simp only [h,if_true]
      calc
        _ = (positions s).countP (fun k => k==last) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 1 := by
          rw [←List.count_eq_countP,positions,List.count_range,if_pos hlast]
    · simp only [h]
      calc
        _ = (positions s).countP (fun _ => false) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 0 := by simp
  change anchoredOne v=_
  unfold anchoredOne
  rw [vpos]
  change ((positions s).map (fun j => ((positions s).filter (test j)).length)).sum=_
  rw [List.map_congr_left inner,q58]
  change (positions s).countP ((fun i => decide (q < i ∧ i<p)) ∘ q47 s)=_
  rw [←List.countP_map,(q51 hs pos).countP_congr (by intros; rfl)]
  rw [positions,q57,min_eq_right (by omega)]
  dsimp [p,q]
  omega

end Vincular
end

section
/-! The gap statistic and the q63 assertion of the FindStat question. -/
namespace Vincular
open OMA.S_mo_290487

theorem q60 {w : Word} (hw : q0 w) (hn : 2≤w.length) :
    (simionSchmidt w).idxOf 1 - (simionSchmidt w).idxOf 2 - 1 = w.idxOf 1 - w.idxOf 2 - 1 := by
  have nd := q4 hw
  have pos : ∀ x∈w, 0<x := fun x h => ((q3 hw x).mp h).1
  have one : 1 ∈ w := (q3 hw 1).mpr ⟨by omega,by omega⟩
  have two : 2 ∈ w := (q3 hw 2).mpr ⟨by omega,hn⟩
  rw [VincularSimion.q28 nd pos one]
  by_cases h : w.idxOf 2 < w.idxOf 1
  · rw [VincularSimion.q29 nd pos one two h]
  · have ne : w.idxOf 1 ≠ w.idxOf 2 := by simp [List.idxOf_inj one]
    have lt := VincularSimion.q30 nd pos one two (by omega)
    omega

private theorem q61 {w : Word} (h : w.length≤1) :
    anchoredTwo w = anchoredOne (invKreweras (simionSchmidt w)) := by
  rcases w with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · simp [anchoredOne,anchoredTwo,invKreweras,simionSchmidt,positions, leftMin, List.range_succ]
  · simp at h

theorem q62 {w : Word} (hw : q0 w) (hn : 2 ≤ w.length) :
    anchoredOne (invKreweras (simionSchmidt w)) = w.idxOf 1 - w.idxOf 2 - 1 := by
  apply (q59 (q16 hw) (by simpa using hn) ?_).trans (q60 hw hn)
  intro i j k ij jk hk
  exact VincularSimion.q20 w ij jk (by simpa using hk)

theorem q63 : ∀ n : ℕ, distribution n anchoredTwo =
    distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w))) := by
  intro n
  by_cases small : n ≤ 1
  · apply q44 _ _ _ (Equiv.refl _)
    intro π
    apply q61
    simpa [q36] using small
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [q45]
    apply q44 _ _ _ (Equiv.refl _)
    intro π
    change (q36 π).idxOf 1 - (q36 π).idxOf 2 - 1 = anchoredOne (invKreweras (simionSchmidt (q36 π)))
    let w := q36 π
    have hw : q0 w := by simpa [w, q0, q36] using q38 π
    have length : 2≤w.length := by simp [w]
    exact (q62 hw length).symm


end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Number of new running minima in w q64 the current threshold t. -/
def q64 (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if x<t then 1 else 0) + q64 (min t x) xs

/-- A larger available value in an increasing run never contributes a record. -/
theorem q65 {t : ℕ} (s w : List ℕ) (h : ∀ x∈s, t ≤ x) :
    q64 t (s++w) = q64 t w := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.cons_append, q64, if_neg (Nat.not_lt.mpr hx), zero_add, min_eq_left hx]
    exact ih (fun y hy => h y (by simp [hy]))

theorem q66 (B : List (ℕ × List ℕ))
    (hs : ∀ b∈B, ∀ x∈b.2, b.1 ≤ x) (t : ℕ) :
    q64 t (B.flatMap fun b => b.1 :: b.2) = q64 t (B.map Prod.fst) := by
  induction B generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.map_cons, q64]
    rw [q65 b.2 _ (fun x hx => le_trans (min_le_right _ _) (hs b (by simp) x hx))]
    rw [ih (fun b' hb => hs b' (by simp [hb]))]

def q67 (w : Word) (t : ℕ) : ℕ :=
  ((positions w).filter fun i => leftMin w i && entry w i < t).length

private theorem q68 (x : ℕ) (xs : Word) (i : ℕ) :
    entry (x::xs) (i+1) = entry xs i := by simp [entry]

private theorem q69 (x : ℕ) (xs : Word) (i : ℕ) :
    leftMin (x::xs) (i+1) = (decide (entry xs i < x) && leftMin xs i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [leftMin, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.and_eq_true, q68]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [entry] using h 0 (by omega)
    · simpa [q68] using h (j+1) (by omega)
  · rintro ⟨hx,hi⟩ j hj
    cases j with
    | zero => simpa [entry] using hx
    | succ j => simpa [q68] using hi j (by omega)

theorem q70 (w : Word) (t : ℕ) : q67 w t = q64 t w := by
  induction w generalizing t with
  | nil => simp [q67,positions,q64]
  | cons x xs ih =>
    unfold q67
    rw [show positions (x::xs) = 0 :: (positions xs).map (·+1) by
      simp [positions, List.range_succ_eq_map]]
    simp only [List.filter_cons, List.filter_map, List.length_map]
    have h : (fun i => leftMin (x::xs) (i+1) && decide (entry (x::xs) (i+1)<t)) =
        (fun i => leftMin xs i && decide (entry xs i < min t x)) := by
      funext i
      rw [q69, q68]
      simp [lt_min_iff, Bool.and_comm, Bool.and_assoc, Bool.and_left_comm]
    have hz : leftMin (x::xs) 0 = true := rfl
    have ex : entry (x::xs) 0 = x := rfl
    simp only [Function.comp_def, h, hz, ex, Bool.true_and, q64]
    change _ = _ + q64 (min t x) xs
    rw [← ih]
    by_cases ht : x<t <;> simp [ht,q67,Nat.add_comm]

/-- The precise record statistic in the catalogue is unchanged by expanding
each representative to a block of greater entries. -/
theorem q71 (w : Word) (t : ℕ) (ht : ∀ x∈w, x<t) :
    q64 t w = ((positions w).filter (leftMin w)).length := by
  rw [← q70]
  unfold q67
  congr 1
  apply List.filter_congr
  intro i hi
  have hii : i<w.length := List.mem_range.mp hi
  have hv : entry w i < t := by
    simpa [entry,hii] using ht w[i] (List.getElem_mem ..)
  simp [hv]

def q72 : Word → ℕ
  | [] => 0
  | a::l => (if ∀ x∈l, a<x then 1 else 0) + q72 l

theorem q73 (p s : Word) (x : ℕ) (hx : ∃ z∈s, z ≤ x) :
    q72 (p++x::s) = q72 (p++s) := by
  obtain ⟨z,hz,hle⟩ := hx
  induction p with
  | nil =>
    have h : ¬∀ y∈s, x<y := fun t => (Nat.not_lt.mpr hle) (t z hz)
    simp [q72,h]
  | cons a p ih =>
    have h : (∀ y∈p++x::s, a<y) ↔ ∀ y∈p++s, a<y := by
      simp only [List.mem_append,List.mem_cons, forall_eq_or_imp, or_imp, forall_and]
      constructor
      · grind
      · rintro ⟨hp,hs⟩
        exact ⟨hp, fun y hy => hy ▸ (lt_of_lt_of_le (hs z hz) hle), hs⟩
    simp only [List.cons_append,q72, h, ih]

end Vincular
end

section
namespace Vincular
/-- Mark positions are zero-based. At first value a+1, reverse the first a
q123 onto the top a positions and shift the remaining q123 down. -/
def q74 (N a : ℕ) (ha : a ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨if i.val<a then N-1-i.val else i.val-a, by have := i.isLt; split <;> omega⟩
  invFun j := ⟨if j.val<N-a then j.val+a else N-1-j.val, by have := j.isLt; split <;> omega⟩
  left_inv i := by apply Fin.ext; have := i.isLt; dsimp only; split_ifs <;> omega
  right_inv j := by apply Fin.ext; have := j.isLt; dsimp only; split_ifs <;> omega

theorem q75 {N a} (ha : a ≤ N) (E : Finset (Fin N)) :
    ((E.map (q74 N a ha).toEmbedding).filter (fun j => N-a ≤ j.val)).card =
    (E.filter (fun i => i.val < a)).card := by
  rw [Finset.filter_map]
  simp only [Finset.card_map, Equiv.coe_toEmbedding]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have := i.isLt
  change (N-a ≤ (if i.val < a then N-1-i.val else i.val-a)) ↔ _
  split_ifs <;> omega

/-- Boundary between the two relabeled intervals gives precisely the
forbidden marked edge immediately preceding the first letter. -/
theorem q76 {N a} (ha : a ≤ N) (i : Fin N) :
    (q74 N a ha i).val = N-a ↔ i.val+1 = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = N-a ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem q77 {N a} (ha : a ≤ N) (hab : a < N) (i : Fin N) :
    (q74 N a ha i).val = 0 ↔ i.val = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = 0 ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem q78 {N a b} (hb : b ≤ N) (hab : a < b) (i : Fin N) :
    (q74 N a (by omega) i).val = b-a-1 ↔ i.val+1 = b := by
  change (if i.val<a then N-1-i.val else i.val-a) = b-a-1 ↔ _
  have := i.isLt
  split_ifs <;> omega
end Vincular
end

section
namespace Vincular

/-- The coefficient of the top remaining fiber in the binomial transform is one. -/
theorem q79 (n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ≤ n, (∑ t ∈ Finset.range (n+1), f t * t.choose j) =
      ∑ t ∈ Finset.range (n+1), g t * t.choose j) :
    ∀ t ≤ n, f t = g t := by
  intro t ht
  suffices aux : ∀ d ≤ n, f (n-d) = g (n-d) by
    simpa [Nat.sub_sub_self ht] using aux (n-t) (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    let j := n-d
    have hj : j ≤ n := Nat.sub_le _ _
    have hjm : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have rest : (∑ t ∈ (Finset.range (n+1)).erase j, f t * t.choose j) =
        ∑ t ∈ (Finset.range (n+1)).erase j, g t * t.choose j := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
      have hkbound := Finset.mem_range.mp hk'
      by_cases hlt : k < j
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · have hs : n-k < d := by dsimp [j] at *; omega
        have he := ih (n-k) hs (Nat.sub_le _ _)
        rw [show n-(n-k) = k by omega] at he
        rw [he]
    have eq := h j hj
    rw [← Finset.sum_erase_add _ _ hjm, ← Finset.sum_erase_add _ _ hjm] at eq
    simpa [rest] using eq
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

/-- The open refinement expressed entirely in the original permutation. -/
def q80 (w : Word) : ℕ × ℕ × ℕ × ℕ :=
  (w.idxOf 1-w.idxOf 2-1, w.length-w.idxOf 1,
  ((positions w).filter fun i => entry w i == i+2).length,
  rightRecords (fun a b => a<b) w)

theorem q81 {w : Word} (hw : q0 w) (hn : 2≤w.length) :
    rightStats w = q80 w := by
  simp only [rightStats, q80, q62 hw hn,
    q56 hw (by omega)]

theorem q82 (n : ℕ) :
    distribution (n+2) leftStats = distribution (n+2) rightStats ↔
    distribution (n+2) leftStats = distribution (n+2) q80 := by
  have he : distribution (n+2) rightStats = distribution (n+2) q80 := by
    apply q44 _ _ _ (Equiv.refl _)
    intro π
    change rightStats (q36 π) = q80 (q36 π)
    apply q81
    · simpa only [q0,q36,List.length_ofFn] using q38 π
    · simp only [q36,List.length_ofFn]; omega
  rw [he]

theorem q83 : distribution 1 leftStats = distribution 1 rightStats := by
  apply q44 _ _ _ (Equiv.refl _)
  intro π
  have e : π = Equiv.refl _ := Subsingleton.elim _ _
  subst π
  decide

theorem q84 (h : ∀ n, distribution (n+2) leftStats = distribution (n+2) q80) :
    (∀ n : ℕ, distribution n anchoredTwo =
      distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w)))) ∧
    (∀ n : ℕ, 0 < n → distribution n leftStats = distribution n rightStats) := by
  refine ⟨q63, ?_⟩
  intro n hn
  obtain _|_|n := n
  · omega
  · exact q83
  · exact (q82 n).mpr (h n)

end Vincular
end

section
namespace Vincular
/-- Matching the unrestricted distribution and every positive-anchor fiber
also determines the zero-anchor fiber, including the degenerate ascent that
has no larger third entry. -/
theorem q85 {β : Type*} [DecidableEq β] (X Y : Multiset (ℕ × β))
    (ht : X.map Prod.snd = Y.map Prod.snd)
    (hp : ∀ k b, 0<k → X.count (k,b) = Y.count (k,b)) : X=Y := by
  let p := fun z : ℕ × β => 0<z.1
  have h : X.filter p = Y.filter p := by
    ext ⟨k,b⟩
    by_cases hk : 0<k
    · rw [Multiset.count_filter_of_pos (p:=p) hk, Multiset.count_filter_of_pos (p:=p) hk]
      exact hp _ _ hk
    · rw [Multiset.count_filter_of_neg (p:=p) hk, Multiset.count_filter_of_neg (p:=p) hk]
  have splitX := Multiset.filter_add_not p X
  have splitY := Multiset.filter_add_not p Y
  let q := fun z : ℕ × β => ¬p z
  have tail : (X.filter q).map Prod.snd = (Y.filter q).map Prod.snd := by
    rw [← splitX, ← splitY, Multiset.map_add, Multiset.map_add, h] at ht
    exact add_left_cancel ht
  have reconstruct (Z : Multiset (ℕ × β)) :
      ((Z.filter q).map Prod.snd).map (Prod.mk 0) = Z.filter q := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (Z.filter q)]
    apply Multiset.map_congr rfl
    rintro ⟨k,b⟩ hb
    have hz := (Multiset.mem_filter.mp hb).2
    have : k=0 := by change ¬0<k at hz; omega
    simp [this]
  have z := congrArg (Multiset.map (Prod.mk 0)) tail
  rw [reconstruct, reconstruct] at z
  calc
    X = _ := splitX.symm
    _ = _ := congrArg₂ (·+·) h z
    _ = Y := splitY

/-- Recover exact success-count fibers q232 matching all marked-subset
binomial moments within each anchor/record q138. -/
theorem q86 {β : Type*} [DecidableEq β] (n : ℕ) (X Y : Multiset (ℕ × β))
    (xb : ∀ z∈X, z.1 ≤ n) (yb : ∀ z∈Y, z.1 ≤ n)
    (hm : ∀ b j, j ≤ n →
      (∑ k ∈ Finset.range (n+1), X.count (k,b) * k.choose j) =
      ∑ k ∈ Finset.range (n+1), Y.count (k,b) * k.choose j) : X = Y := by
  ext ⟨k,b⟩
  by_cases hk : k ≤ n
  · exact q79 n _ _ (hm b) k hk
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hk (yb _ h)
    · exact fun h => hk (xb _ h)


end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
abbrev q87 := ℕ × ℕ × ℕ × ℕ
def q88 (z : q87) := (z.2.2.1,z.2.1,z.2.2.2)
def q89 (z : q87) := (z.2.2.1,z.1,z.2.1,z.2.2.2)

theorem q90 (X Y : Multiset q87) (n : ℕ)
    (xb : ∀ z∈X, z.2.2.1 ≤ n) (yb : ∀ z∈Y, z.2.2.1 ≤ n)
    (withoutAnchor : ∀ a r j, j ≤ n →
      (∑ t ∈ Finset.range (n+1), (X.map q88).count (t,a,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), (Y.map q88).count (t,a,r)*t.choose j)
    (positiveAnchor : ∀ k a r j, 0 < k → j ≤ n →
      (∑ t ∈ Finset.range (n+1), X.count (k,a,t,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), Y.count (k,a,t,r)*t.choose j) : X=Y := by
  have bound (Z : Multiset q87) (h : ∀ z∈Z, z.2.2.1≤n) :
      ∀ v∈Z.map q88, v.1≤n := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
    exact h z hz
  have total : X.map q88 = Y.map q88 := by
    apply q86 n _ _ (bound X xb) (bound Y yb)
    rintro ⟨a,r⟩ j
    exact withoutAnchor a r j
  have marg := congrArg (Multiset.map (fun v : ℕ × ℕ × ℕ => (v.2.1,v.1,v.2.2))) total
  rw [Multiset.map_map,Multiset.map_map] at marg
  apply q85 _ _ marg
  rintro k ⟨a,s,r⟩ hk
  by_cases hs : s ≤ n
  · exact q79 n _ _ (positiveAnchor k a r · hk) s hs
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hs (yb _ h)
    · exact fun h => hs (xb _ h)

end Vincular
end

section
namespace Vincular

theorem q91 {α M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (q156 : α → Finset M) (j : ℕ) :
    (∑ x ∈ A, (q156 x).card.choose j) =
    ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (A.filter fun x => E ⊆ q156 x).card := by
  classical
  let P := (Finset.univ : Finset M).powersetCard j
  have row (x : α) : (q156 x).card.choose j =
      ∑ E ∈ P, if E ⊆ q156 x then 1 else 0 := by
    rw [Finset.sum_boole]
    have same : P.filter (fun E => E ⊆ q156 x) = (q156 x).powersetCard j := by
      ext E
      simp [P,Finset.mem_powersetCard,and_comm]
    rw [same,Finset.card_powersetCard]; simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_boole]; simp

/-- Regroup the left count as coefficients of each possible number of q156.
The predicate can fix anchor, first letter and record count simultaneously. -/
theorem q92 {α : Type*} (A : Finset α) (t : α → ℕ) (n j : ℕ)
    (hb : ∀ x∈A, t x ≤ n) :
    (∑ k ∈ Finset.range (n+1), (A.filter fun x => t x=k).card * k.choose j) =
    ∑ x ∈ A, (t x).choose j := by
  classical
  have row (k : ℕ) : (A.filter fun x => t x=k).card * k.choose j =
      ∑ x ∈ A, if t x=k then k.choose j else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have ht : t x ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx))
  simpa [ht, eq_comm] using
    (Finset.sum_ite_eq' (Finset.range (n+1)) (t x) (fun k => k.choose j))

theorem q93 {α β M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (B : Finset β) (L : α → Finset M) (R : β → Finset M)
    (e : Equiv.Perm M) (j : ℕ)
    (h : ∀ E : Finset M, E.card = j →
      (A.filter fun x => E ⊆ L x).card = (B.filter fun y => E.map e.toEmbedding ⊆ R y).card) :
    (∑ x ∈ A, (L x).card.choose j) = ∑ y ∈ B, (R y).card.choose j := by
  classical
  rw [q91, q91]
  calc
    _ = ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (B.filter fun y => E.map e.toEmbedding ⊆ R y).card := by
      apply Finset.sum_congr rfl
      intro E hE
      exact h E (Finset.mem_powersetCard.mp hE).2
    _ = _ := by
      conv_rhs => rw [← Finset.map_univ_equiv e, Finset.powersetCard_map, Finset.sum_map]
      rfl



end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- The bijection proving the first conjecture also transports the first
value to the transformed number of right-to-left maxima. -/
theorem q94 {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    entry (q36 π) 0 =
      rightRecords (fun a b => a>b) (invKreweras (simionSchmidt (q36 (q35 (n+2) π)))) := by
  let σ := q35 (n+2) π
  have hw : q0 (q36 σ) := by simpa only [q0,q36,List.length_ofFn] using q38 σ
  rw [q56 hw (by simp only [q36,List.length_ofFn]; omega),
      show entry (q36 π) 0 = (π 0).val+1 from entry_word π 0]
  have hv := q37 σ (0 : Fin (n+2))
  simp only [Fin.val_zero] at hv
  change (π 0).val + 1 = (q36 σ).length - (q36 σ).idxOf 1
  rw [hv]
  change _ = (q36 σ).length - (q32 (π 0) (π 0)).val
  rw [letterMap_self]
  simp only [q36,List.length_ofFn,Fin.rev]
  have := (π 0).isLt
  omega

theorem q95 (n : ℕ) :
    distribution n (fun w => (anchoredTwo w, entry w 0)) =
    distribution n (fun w => ((rightStats w).1,(rightStats w).2.1)) := by
  obtain _|_|n := n
  · apply q44 _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := Subsingleton.elim _ _
    subst π; decide
  · apply q44 _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := by
      ext i
      change (π i).val=i.val
      have := i.isLt; have := (π i).isLt; omega
    subst π; decide
  · apply q44 _ _ _ (q35 _)
    intro π
    apply Prod.ext
    · change anchoredTwo _ = anchoredOne (invKreweras (simionSchmidt _))
      rw [q43]
      symm
      apply q62
      · simpa only [q0,q36,List.length_ofFn] using q38 _
      · simp only [q36,List.length_ofFn]; omega
    · exact q94 π

end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Take a positive anchor count k; it uniquely specifies the second letter
on the left and the position of 2 on the right, q232 the first is fixed. -/
theorem q96 {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    anchoredTwo (q36 π)=k ∧ entry (q36 π) 0=a ↔
    a<n+2-k ∧ k≤n+2 ∧ entry (q36 π) 0=a ∧ entry (q36 π) 1=n+2-k := by
  rw [q42]
  have ha : entry (q36 π) 0=(π 0).val+1 := entry_word π 0
  have hb : entry (q36 π) 1=(π 1).val+1 := by simpa using entry_word π 1
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  split_ifs <;> omega

theorem q97 {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    ((q36 π).idxOf 1 - (q36 π).idxOf 2 - 1 = k ∧ n+2-(q36 π).idxOf 1=a) ↔
    a<n+2-k ∧ 0<a ∧ (q36 π).idxOf 1=n+2-a ∧ (q36 π).idxOf 2=n+2-k-a-1 := by
  have h1 := q37 π (0 : Fin (n+2))
  have h2 := q37 π (1 : Fin (n+2))
  simp only [Fin.val_zero,Fin.val_one] at h1 h2
  change (q36 π).idxOf 1 = (π.symm 0).val at h1
  change (q36 π).idxOf 2 = (π.symm 1).val at h2
  rw [h1,h2]
  have b1 := (π.symm 0).isLt
  have b2 := (π.symm 1).isLt
  omega
end Vincular
end

section
/-! Reversible contraction of marked successions for FindStat's MO 290487.
The public permutation-q36 statement is due to SantaDemolisher. -/
namespace Vincular.Runs
open OMA.S_mo_290487

/-- The two specified values are consecutive in the q36 in the indicated order. -/
def q98 (x : ℕ) (w : Word) := ∃ l r : Word, w=l++x::(x+1)::r

def q99 (x : ℕ) (w : Word) : Word := w.filter (fun y => decide (y≠x+1))
def q100 (x y : ℕ) : Word := if y=x then [x,x+1] else [y]
def q101 (x : ℕ) (w : Word) : Word := w.flatMap (q100 x)

/-- Marks are listed from largest to smallest.  Expansion in reverse order
extends consecutive marked q123 into a single increasing interval. -/
def q102 : List ℕ → Word → Word
  | [], w => w
  | x::es,w => q102 es (q99 x w)
def q103 : List ℕ → Word → Word
  | [], w => w
  | x::es,w => q101 x (q103 es w)

theorem q104 {x : ℕ} {w : Word} (h : x∉w) : q101 x w=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change q100 x a ++ q101 x l = _
    simp [q100,Ne.symm h.1,ih h.2]

theorem q105 {x : ℕ} {w : Word} (h : x+1∉w) : q99 x w=w := by
  apply List.filter_eq_self.mpr
  intro a ha
  simp only [decide_eq_true_eq]
  exact fun e => h (e ▸ ha)

theorem q106 {x : ℕ} {w : Word} (h : x+1∉w) : q99 x (q101 x w)=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change q99 x (q100 x a ++ q101 x l) = _
    unfold q99 at ih ⊢
    rw [List.filter_append,ih h.2]
    by_cases eq : a=x <;> simp [q100,eq,Ne.symm h.1]

theorem q107 {x : ℕ} {w : Word} (hn : w.Nodup) (he : q98 x w) :
    q101 x (q99 x w)=w := by
  obtain ⟨l,r,rfl⟩ := he
  obtain ⟨_,ht,dis⟩ := List.nodup_append.mp hn
  have xr : x∉r := fun h => (List.nodup_cons.mp ht).1 (by simp [h])
  have nr : x+1∉r := (List.nodup_cons.mp (List.nodup_cons.mp ht).2).1
  have xl : x∉l := fun h => dis x h x (by simp) rfl
  have nl : x+1∉l := fun h => dis _ h _ (by simp) rfl
  have cut : q99 x (l++x::(x+1)::r)=l++x::r := by
    unfold q99
    rw [List.filter_append]
    rw [show List.filter _ l=l from q105 nl]
    simp only [List.filter_cons]
    rw [show List.filter _ r=r from q105 nr]
    simp
  rw [cut]
  unfold q101
  simp [List.flatMap_append,List.flatMap_cons,q100,show l.flatMap (q100 x)=l from q104 xl,
    show r.flatMap (q100 x)=r from q104 xr]

theorem q108 {d x : ℕ} {w : Word} (h : d<x) (hd : q98 d w) :
    q98 d (q99 x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  refine ⟨q99 x l,q99 x r,?_⟩
  simp only [q99,List.filter_append,List.filter_cons]
  simp [show d≠x+1 by omega,show d≠x by omega]

theorem q109 {d x : ℕ} {w : Word} (h : d<x) (hd : q98 d w) :
    q98 d (q101 x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  by_cases eq : d+1=x
  · refine ⟨q101 x l,(x+1)::q101 x r,?_⟩
    simp [q101,List.flatMap_append,q100,eq,show d≠x by omega]
  · refine ⟨q101 x l,q101 x r,?_⟩
    simp [q101,List.flatMap_append,q100,eq,show d≠x by omega]

theorem q110 {x : ℕ} {w : Word} (h : x∈w) : q98 x (q101 x w) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨q101 x l,q101 x r,by simp [q101,List.flatMap_append,q100]⟩

theorem q111 {x y : ℕ} {w : Word} : y∈q99 x w ↔ y∈w ∧ y≠x+1 := by
  simp [q99]

theorem q112 {E : List ℕ} {u : Word} {x : ℕ}
    (desc : (x::E).Pairwise (·>·)) (hu : ∀ e∈x::E, q98 e u) :
    ∀ e∈E, q98 e (q99 x u) := by
  intro e he
  exact q108 ((List.pairwise_cons.mp desc).1 e he) (hu e (by simp [he]))

/-- Partial progress on fixed q156 is an honest equivalence of whole permutation
fibers: every order of the q271 heads has a unique valid expansion. -/
def q113 (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, q98 e u) :
    {w : Word // w.Perm u ∧ ∀ e∈E, q98 e w} ≃ {v : Word // v.Perm (q102 E u)} := by
  induction E generalizing u with
  | nil =>
    exact { toFun := fun w => ⟨w.val,w.property.1⟩
            invFun := fun v => ⟨v.val,v.property,by simp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  | cons x es ih =>
    have ux : q98 x u := hu x (by simp)
    have xm : x∈u := by obtain ⟨l,r,rfl⟩ := ux; simp
    have hx := (List.pairwise_cons.mp desc).1
    let A := q99 x u
    let recEquiv := ih A (List.pairwise_cons.mp desc).2 (hn.filter _) (q112 desc hu)
    let peel : {w : Word // w.Perm u ∧ ∀ e∈x::es, q98 e w} ≃
        {v : Word // v.Perm A ∧ ∀ e∈es, q98 e v} := {
      toFun := fun w => ⟨q99 x w.val,(w.property.1.filter _),q112 desc w.property.2⟩
      invFun := fun v => ⟨q101 x v.val,by
        have perm := List.Perm.flatMap_right (q100 x) v.property.1
        change (q101 x v.val).Perm (q101 x (q99 x u)) at perm
        rwa [q107 hn ux] at perm,by
        intro e he
        rcases List.mem_cons.mp he with rfl|h
        · apply q110
          exact v.property.1.mem_iff.mpr (q111.mpr ⟨xm,by omega⟩)
        · exact q109 (hx _ h) (v.property.2 _ h)⟩
      left_inv := fun w => Subtype.ext (q107 (w.property.1.nodup_iff.mpr hn) (w.property.2 _ (by simp)))
      right_inv := fun v => Subtype.ext (q106 (fun h => (q111.mp (v.property.1.mem_iff.mp h)).2 rfl)) }
    exact peel.trans recEquiv

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem q114 (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, q98 e u) (w) :
    (q113 E u desc hn hu w).val = q102 E w.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih => apply ih

theorem q115 (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, q98 e u) (v) :
    ((q113 E u desc hn hu).symm v).val = q103 E v.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih =>
    change q101 x _ = q101 x _
    congr 1
    apply ih

theorem q116 {E : List ℕ} {w : Word} {a : ℕ} :
    a∈q102 E w ↔ a∈w ∧ ∀ e∈E, a≠e+1 := by
  induction E generalizing w with
  | nil => simp [q102]
  | cons e es ih => simp [q102,ih,q111,and_assoc]

theorem q117 {x : ℕ} {w : Word} (hn : w.Nodup) (hx : x+1∈w) :
    (q99 x w).length=w.length-1 := by
  have h : q99 x w = w.erase (x+1) := by
    rw [hn.erase_eq_filter]; apply List.filter_congr
    intro y hy; by_cases eq : y=x+1 <;> simp [eq]
  simp [h,hx]

theorem q118 {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, q98 e w) :
    (q102 E w).length=w.length-E.length := by
  induction E generalizing w with
  | nil => simp [q102]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [q102,ih (w:=q99 x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (q112 desc hu),q117 hn xm]
    simp; omega

theorem q119 (x t : ℕ) (w : Word) :
    q64 t (q101 x w)=q64 t w := by
  induction w generalizing t with
  | nil => rfl
  | cons a l ih =>
    change q64 t (q100 x a ++ q101 x l) = _
    by_cases eq : a=x
    · subst a
      simp [q100,q64,ih]
    · simp [q100,eq,q64,ih]

theorem q120 (E : List ℕ) (t : ℕ) (w : Word) : q64 t (q103 E w) = q64 t w := by
  induction E with
  | nil => rfl
  | cons x es ih => rw [q103,q119,ih]

theorem q121 (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, q98 e u) (w) (t : ℕ) :
    q64 t (q113 E u desc hn hu w).val = q64 t w.val := by
  let f := q113 E u desc hn hu
  have inv := q115 E u desc hn hu (f w)
  change (f.symm (f w)).val = _ at inv
  rw [f.symm_apply_apply] at inv
  exact (q120 E t _).symm.trans (congrArg (q64 t) inv.symm)

def q122 (N : ℕ) : Fin N ↪ ℕ := ⟨fun i => i.val+1,by intro i j hij; apply Fin.ext; simpa using hij⟩
def q123 {N : ℕ} (E : Finset (Fin N)) := (E.map (q122 N)).sort (·≥·)
def q124 (N : ℕ) := List.range' 1 (N+1)
theorem q125 {N : ℕ} (E : Finset (Fin N)) : (q123 E).Pairwise (·>·) :=
  (E.map (q122 N)).sortedGT_sort.pairwise
theorem q126 {N : ℕ} (E : Finset (Fin N)) : (q123 E).length=E.card := by simp [q123]
theorem q127 {N : ℕ} {E : Finset (Fin N)} {x : ℕ} : x∈q123 E ↔ ∃ i∈E, x=i.val+1 := by
  simp [q123,q122,eq_comm]; rfl

theorem q128 {N : ℕ} (E : Finset (Fin N)) : ∀ x∈q123 E, q98 x (q124 N) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := q127.mp hx
  refine ⟨List.range' 1 i.val,List.range' (i.val+3) (N-1-i.val),?_⟩
  have split := List.range'_append (s:=1) (step:=1) (m:=i.val) (n:=N+1-i.val)
  have h : N+1-i.val=(N-1-i.val)+1+1 := by have := i.isLt; omega
  rw [h,List.range'_succ,List.range'_succ] at split
  simpa [q124,show i.val+(N-1-i.val+1+1)=N+1 by have := i.isLt; omega,Nat.add_comm 1 i.val] using split.symm

/-- Contract any choice of marked q123 in the catalogue's q124 1,...,N+1. -/
def q129 {N : ℕ} (E : Finset (Fin N)) :=
  q113 (q123 E) (q124 N) (q125 E) (List.nodup_range' 1) (q128 E)

theorem q130 {N : ℕ} (E : Finset (Fin N)) :
    (q102 (q123 E) (q124 N)).length=N+1-E.card := by
  rw [q118 (w:=q124 N) (q125 E) (List.nodup_range' 1) (q128 E),q126]
  simp [q124]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem q131 {x : ℕ} {w : Word} :
    q98 x w ↔ ∃ j, j+1<w.length ∧ entry w j=x ∧ entry w (j+1)=x+1 := by
  constructor
  · rintro ⟨l,r,rfl⟩
    refine ⟨l.length,by simp,?_,?_⟩ <;> simp [entry]
  · rintro ⟨j,hj,eq,eq'⟩
    have hi : j<w.length := by omega
    rw [q1 hi] at eq
    rw [q1 hj] at eq'
    have cut := List.take_append_drop j w
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,eq,eq'] at cut
    exact ⟨w.take j,w.drop (j+2),cut.symm⟩

noncomputable def q132 (N : ℕ) (w : Word) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun e => q98 (e.val+1) w)

theorem q133 {N : ℕ} {w : Word} {e : Fin N} :
    e∈q132 N w ↔ q98 (e.val+1) w := by classical simp [q132]

theorem q134 {N : ℕ} {w : Word} {E : Finset (Fin N)} :
    E ⊆ q132 N w ↔ ∀ x∈q123 E, q98 x w := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := q127.mp hx
    exact q133.mp (h hi)
  · intro h i hi
    exact q133.mpr (h _ (q127.mpr ⟨i,hi,rfl⟩))

/-- This is the success count in the third coordinate of the public left statistic. -/
theorem q135 {N : ℕ} {w : Word} (hw : q0 w) (len : w.length=N+1) :
    (q132 N w).card = ((positions w).filter fun i => i+1<w.length &&
      entry w (i+1) == entry w i+1).length := by
  classical
  let indices := (positions w).filter fun i => i+1<w.length && entry w (i+1) == entry w i+1
  have hn : indices.Nodup := List.nodup_range.filter _
  change (q132 N w).card=indices.length
  rw [←List.toFinset_card_of_nodup hn]
  have spec (j : ℕ) : j∈indices.toFinset ↔ j+1<w.length ∧ entry w (j+1)=entry w j+1 := by
    simp [indices,positions]; omega
  apply Finset.card_bij (fun e _ => w.idxOf (e.val+1))
  · intro e he
    obtain ⟨j,hle,eq,eq'⟩ := q131.mp (q133.mp he)
    have hpos := q5 (q4 hw) (i:=j) (by omega)
    rw [eq] at hpos
    rw [hpos]; exact (spec j).mpr ⟨hle,by omega⟩
  · intro e he f hf eq
    have a : e.val+1∈w := (q3 hw _).mpr ⟨by omega,by have := e.isLt; omega⟩
    have b : f.val+1∈w := (q3 hw _).mpr ⟨by omega,by have := f.isLt; omega⟩
    have h := (q6 a).symm.trans ((congrArg (entry w) eq).trans (q6 b))
    apply Fin.ext; omega
  · intro j hj
    obtain ⟨hle,eq⟩ := (spec j).mp hj
    have val := (q3 hw _).mp (q1 (show j<w.length by omega) ▸ List.getElem_mem (l:=w) (n:=j) (by omega))
    have next := (q3 hw _).mp (q1 hle ▸ List.getElem_mem (l:=w) hle)
    let e : Fin N := ⟨entry w j-1,by omega⟩
    have ev : e.val+1=entry w j := by dsimp [e]; omega
    refine ⟨e,q133.mpr (q131.mpr ⟨j,hle,ev.symm,by omega⟩),?_⟩
    rw [ev,q5 (q4 hw) (i:=j) (by omega)]

theorem q136 (x : ℕ) (p : ℕ→Bool) (w : Word) :
    (q99 x w).filter p = q99 x (w.filter p) := by
  simp only [q99,List.filter_filter]
  congr 1
  funext; exact Bool.and_comm ..

/-- Contracting deletes exactly those marked targets lying q64 the threshold. -/
theorem q137 {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, q98 e w) (a : ℕ) :
    ((q102 E w).filter (· < a)).length =
    (w.filter (· < a)).length - E.countP (fun e => decide (e+1<a)) := by
  induction E generalizing w with
  | nil => simp [q102]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [q102,ih (w:=q99 x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (q112 desc hu),
      q136,List.countP_cons]
    by_cases h : x+1<a
    · rw [q117 (hn.filter _) (List.mem_filter.mpr ⟨xm,by simpa using h⟩)]
      simp [h]
      omega
    · rw [q105 (x:=x) (w:=w.filter (· < a)) (by simp [h])]
      simp [h]

end Vincular.Runs
end

section
namespace Vincular
open OMA.S_mo_290487

/-- Keep the first value and record count, and optionally fix the anchor count. -/
def q138 {α : Type} [Fintype α] (f : α → q87) (k : Option ℕ) (a r : ℕ) : Finset α :=
  Finset.univ.filter fun i => (k = none ∨ k = some (f i).1) ∧ (f i).2.1 = a ∧ (f i).2.2.2 = r

def q139 {α : Type} [Fintype α] (f : α → q87) : Multiset q87 :=
  Finset.univ.val.map f

theorem q140 {α : Type} [Fintype α] (f : α → q87) (a r t : ℕ) :
    ((q139 f).map q88).count (t,a,r) =
      ((q138 f none a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [q139,Multiset.map_map,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  simp [q138,q88,Function.comp_def,Prod.mk.injEq,eq_comm,and_comm,and_assoc,and_left_comm]

theorem q141 {α : Type} [Fintype α] (f : α → q87) (k a r t : ℕ) :
    (q139 f).count (k,a,t,r) =
      ((q138 f (some k) a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [q139,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  rcases h : f x with ⟨k',a',t',r'⟩
  simp [q138,h,Prod.mk.injEq,eq_comm,and_assoc,and_comm,and_left_comm]

theorem q142 {α β M : Type} [Fintype α] [Fintype β]
    [DecidableEq M] [Fintype M] (f : α → q87) (g : β → q87)
    (L : α → Finset M) (R : β → Finset M)
    (hL : ∀ i, (L i).card=(f i).2.2.1) (hR : ∀ i, (R i).card=(g i).2.2.1)
    (e : ℕ → Equiv.Perm M)
    (counts : ∀ k : Option ℕ, k ≠ some 0 → ∀ a r (E : Finset M),
      ((q138 f k a r).filter fun x => E ⊆ L x).card =
      ((q138 g k a r).filter fun y => E.map (e a).toEmbedding ⊆ R y).card) :
    q139 f = q139 g := by
  classical
  let n := Fintype.card M
  have bd {T : Type} (m : T → Finset M) (F : T → q87) (hF : ∀ i, (m i).card=(F i).2.2.1) (x : T) :
      (F x).2.2.1 ≤ n := by rw [← hF]; exact Finset.card_le_univ _
  have bound {T : Type} [Fintype T] (m : T → Finset M) (F : T → q87) (hF : ∀ i, (m i).card=(F i).2.2.1) :
      ∀ z∈q139 F, z.2.2.1 ≤ n := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
    exact bd m F hF x
  have pair (k : Option ℕ) (hk : k≠some 0) (a r j : ℕ) :
      (∑ t ∈ Finset.range (n+1),
        ((q138 f k a r).filter fun x => (f x).2.2.1=t).card*t.choose j) =
      ∑ t ∈ Finset.range (n+1),
        ((q138 g k a r).filter fun y => (g y).2.2.1=t).card*t.choose j := by
    rw [q92 (q138 f k a r) (fun x => (f x).2.2.1) n j (fun x _ => bd L f hL x),
        q92 (q138 g k a r) (fun y => (g y).2.2.1) n j (fun y _ => bd R g hR y)]
    simpa only [hL,hR] using q93 (q138 f k a r) (q138 g k a r) L R (e a) j
      (fun E _ => counts k hk a r E)
  apply q90 _ _ n (bound L f hL) (bound R g hR)
  · intro a r j hj
    simp only [q140]
    exact pair none (by simp) a r j
  · intro k a r j hk hj
    simp only [q141]
    exact pair (some k) (by simpa using hk.ne') a r j

end Vincular
end

section
/-! Deletion of arbitrary q150 entries of a permutation. The q150
entries form a partial bijection, so the remaining entries are an unrestricted
bijection from the unoccupied positions to the unused values. -/
namespace Vincular.Pins

variable {α : Type*} [DecidableEq α]

abbrev q143 (α : Type*) := Finset (α × α)
def q144 (G : q143 α) := G.image Prod.fst
def q145 (G : q143 α) := G.image Prod.snd

def q146 (G : q143 α) : Prop :=
  (∀ i x y, (i,x)∈G → (i,y)∈G → x=y) ∧ (∀ i j x, (i,x)∈G → (j,x)∈G → i=j)

def q147 (G : q143 α) (π : Equiv.Perm α) := ∀ i x, (i,x)∈G → π i=x

private theorem q148 (G : q143 α) (i : q144 G) : ∃ x, (i.val,x)∈G := by
  obtain ⟨⟨j,x⟩,h,e⟩ := Finset.mem_image.mp i.property
  exact ⟨x,by simpa only [←e] using h⟩
private theorem q149 (G : q143 α) (x : q145 G) : ∃ i, (i,x.val)∈G := by
  obtain ⟨⟨i,y⟩,h,e⟩ := Finset.mem_image.mp x.property
  exact ⟨i,by simpa only [←e] using h⟩

noncomputable def q150 (G : q143 α) (h : q146 G) : q144 G ≃ q145 G where
  toFun i := ⟨(q148 G i).choose,Finset.mem_image.mpr ⟨_,(q148 G i).choose_spec,rfl⟩⟩
  invFun v := ⟨(q149 G v).choose,Finset.mem_image.mpr ⟨_,(q149 G v).choose_spec,rfl⟩⟩
  left_inv i := Subtype.ext (h.2 _ _ _ (q149 G _).choose_spec (q148 G i).choose_spec)
  right_inv v := Subtype.ext (h.1 _ _ _ (q148 G _).choose_spec (q149 G v).choose_spec)

theorem q151 {G : q143 α} (h : q146 G) (i : q144 G) {x : α} (hx : (i.val,x)∈G) :
    (q150 G h i).val = x := h.1 _ _ _ (q148 G i).choose_spec hx

abbrev q152 (G : q143 α) := ↥((↑(q144 G) : Set α)ᶜ)
abbrev q153 (G : q143 α) := ↥((↑(q145 G) : Set α)ᶜ)

noncomputable def q154 (G : q143 α) (h : q146 G) :
    {π : Equiv.Perm α // q147 G π} ≃ (q152 G ≃ q153 G) := by
  classical
  apply Equiv.trans _ (Equiv.Set.compl (q150 G h))
  apply Equiv.subtypeEquivRight
  intro π
  constructor
  · intro m i
    exact m _ _ (q148 G i).choose_spec
  · intro m i x hx
    let u : q144 G := ⟨i,Finset.mem_image.mpr ⟨_,hx,rfl⟩⟩
    exact (m u).trans (q151 h u hx)

@[simp] theorem deletePins_apply {G : q143 α} (h : q146 G) (π : {π : Equiv.Perm α // q147 G π})
    (i : q152 G) : (q154 G h π i).val = π.val i := by rfl

theorem count [Fintype α] (G : q143 α) (h : q146 G) :
    Nat.card {π : Equiv.Perm α // q147 G π} = (Fintype.card α - (q144 G).card).factorial := by
  classical
  have c : Fintype.card (q152 G) = Fintype.card (q153 G) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set]
    congr 1
    exact Fintype.card_congr (q150 G h)
  rw [Nat.card_congr (q154 G h),Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq c),Fintype.card_compl_set]
  simp

def q156 {N : ℕ} (J : Finset (Fin N)) : q143 (Fin (N+1)) :=
  J.image fun j => (j.castSucc,j.succ)

theorem q157 {N : ℕ} {J : Finset (Fin N)} {i x : Fin (N+1)} :
    (i,x)∈ q156 J ↔ ∃ j∈J, j.castSucc=i ∧ j.succ=x := by
  simp [q156]

theorem q158 {N : ℕ} (J : Finset (Fin N)) : q146 (q156 J) := by
  constructor
  · intro i x y hx hy
    obtain ⟨j,_,rfl,rfl⟩ := q157.mp hx
    obtain ⟨k,_,eq,rfl⟩ := q157.mp hy
    simpa using congrArg Fin.succ (Fin.castSucc_injective _ eq.symm)
  · intro i j x hi hj
    obtain ⟨a,_,rfl,rfl⟩ := q157.mp hi
    obtain ⟨b,_,rfl,eq⟩ := q157.mp hj
    simpa using congrArg Fin.castSucc (Fin.succ_injective _ eq.symm)

theorem q159 {G : q143 α} (h : q146 G) (i x : α)
    (hslot : ∀ y, (i,y)∈G → y=x) (hval : ∀ j, (j,x)∈G → j=i) : q146 (insert (i,x) G) := by
  constructor
  · intro j a b ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hslot _ hb).symm
    · cases eq'; exact hslot _ ha
    · exact h.1 _ _ _ ha hb
  · intro a b j ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hval _ hb).symm
    · cases eq'; exact hval _ ha
    · exact h.2 _ _ _ ha hb

theorem q160 {G : q143 α} {i x : α} {π : Equiv.Perm α} :
    q147 (insert (i,x) G) π ↔ π i=x ∧ q147 G π := by
  constructor
  · intro m; exact ⟨m _ _ (by simp), fun j y hy => m _ _ (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨atPin,rest⟩ j y hy
    rcases Finset.mem_insert.mp hy with eq|old
    · cases eq; exact atPin
    · exact rest _ _ old

theorem q161 {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))} :
    q147 (q156 J) π ↔ ∀ j∈J, π j.castSucc = j.succ := by
  constructor
  · intro m j hj;exact m _ _ (q157.mpr ⟨j,hj,rfl,rfl⟩)
  · intro m i x hx
    rcases q157.mp hx with ⟨j,h,rfl,rfl⟩
    exact m j h

def q162 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) := insert (p,0) (q156 J)

def q163 {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) := insert (q,1) (q162 J p)

theorem q164 {N : ℕ} {J : Finset (Fin N)} {p : Fin (N+1)}
    (free : ∀ j∈J, j.castSucc≠p) : q146 (q162 J p) := by
  apply q159 (q158 J)
  · intro y h
    rcases q157.mp h with ⟨j,hj,e,_⟩
    exact False.elim (free _ hj e)
  · intro i h
    rcases q157.mp h with ⟨j,_,_,e⟩
    exact False.elim (Fin.succ_ne_zero _ e)

/-- The pin for 2 may already be present as the superdiagonal mark in the
first position. The biconditional includes this overlap without double counting. -/
theorem q165 {N : ℕ} {J : Finset (Fin (N+1))} {p q : Fin (N+2)}
    (ne : q≠p) (free : ∀ j∈J, j.castSucc≠p)
    (overlap : ∀ j∈J, j.castSucc=q ↔ j=0) : q146 (q163 J p q) := by
  apply q159 (q164 free)
  · intro y h
    rcases Finset.mem_insert.mp h with pair|old
    · exact False.elim (ne (congrArg Prod.fst pair))
    · rcases q157.mp old with ⟨j,hj,e,rfl⟩
      have z := (overlap j hj).mp e
      subst j; rfl
  · intro i h
    rcases Finset.mem_insert.mp h with pair|old
    · have eq : (1 : Fin (N+2)) = 0 := congrArg Prod.snd pair
      simp at eq
    · rcases q157.mp old with ⟨j,hj,rfl,e⟩
      apply (overlap j hj).mpr
      exact Fin.succ_injective _ (show j.succ = (0 : Fin (N+1)).succ from e)

@[simp] theorem slots_insert (G : q143 α) (i x : α) : q144 (insert (i,x) G) = insert i (q144 G) := by
  simp [q144]

@[simp] theorem slots_marks {N : ℕ} (J : Finset (Fin N)) : q144 (q156 J) = J.map Fin.castSuccEmb := by
  ext i
  simp [q144, q156, Finset.mem_map, Finset.mem_image]

theorem q166 {N : ℕ} {J : Finset (Fin N)} {p : Fin (N+1)}
    (free : ∀ j∈J, j.castSucc≠p) : (q144 (q162 J p)).card = J.card + 1 := by
  have notMem : p ∉ J.map Fin.castSuccEmb := by
    intro hm
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hm
    exact free _ hj e
  simp [q162, notMem]

theorem q167 {N : ℕ} {J : Finset (Fin (N+1))} {p q : Fin (N+2)}
    (ne : q≠p) (free : ∀ j∈J, j.castSucc≠p) (overlap : ∀ j∈J, j.castSucc=q ↔ j=0) :
    (q144 (q163 J p q)).card = J.card + 1 + (if (0:Fin (N+1))∈J then 0 else 1) := by
  have hm : q∈q144 (q162 J p) ↔ (0:Fin (N+1))∈J := by
    simp only [q162,slots_insert,slots_marks,Finset.mem_insert,ne,false_or,Finset.mem_map]
    constructor
    · rintro ⟨j,hj,e⟩; have eq := (overlap j hj).mp e;simpa [eq] using hj
    · intro h;exact ⟨0,h,(overlap 0 h).mpr rfl⟩
  by_cases zero : (0:Fin (N+1))∈J
  · simp [q163,hm.mpr zero,q166 free,zero]
  · have hq : q ∉ q144 (q162 J p) := fun mem => zero (hm.mp mem)
    simp [q163,hq,q166 free,zero]

/-- Increasing enumeration of unoccupied positions. -/
noncomputable def q168 {n : ℕ} (G : q143 (Fin n)) : Fin (n-(q144 G).card) ≃o q152 G := by
  classical
  apply monoEquivOfFin
  rw [Fintype.card_compl_set]
  simp

/-- Increasing enumeration of unused q145. -/
noncomputable def q169 {n : ℕ} (G : q143 (Fin n)) (h : q146 G) :
    Fin (n-(q144 G).card) ≃o q153 G := by
  classical
  have eq : (q144 G).card = (q145 G).card := by simpa using Fintype.card_congr (q150 G h)
  apply monoEquivOfFin
  rw [Fintype.card_compl_set]
  simp [eq]

/-- Renumber both ordered complements consecutively q232 deleting q150 entries. -/
noncomputable def q170 {n : ℕ} (G : q143 (Fin n)) (h : q146 G) :
    {π : Equiv.Perm (Fin n) // q147 G π} ≃ Equiv.Perm (Fin (n-(q144 G).card)) :=
  (q154 G h).trans (Equiv.equivCongr (q168 G).toEquiv.symm (q169 G h).toEquiv.symm)

theorem q171 {n : ℕ} (G : q143 (Fin n)) (h : q146 G)
    (π : {π : Equiv.Perm (Fin n) // q147 G π}) (i : Fin (n-(q144 G).card)) :
    (q169 G h (q170 G h π i)).val = π.val (q168 G i).val := by
  change (q169 G h ((q169 G h).symm (q154 G h π (q168 G i)))).val = _
  rw [OrderIso.apply_symm_apply,deletePins_apply]

open OMA.S_mo_290487

theorem q172 {n : ℕ} (π : Equiv.Perm (Fin n)) (p x : Fin n) :
    π p = x ↔ (q36 π).idxOf (x.val+1) = p.val := by
  rw [q37]
  constructor
  · rintro rfl;simp
  · intro eq
    have E : π.symm x=p := Fin.ext eq
    rw [← E,π.apply_symm_apply]

theorem q173 {N : ℕ} (π : Equiv.Perm (Fin (N+1))) (j : Fin N) :
    π j.castSucc = j.succ ↔ entry (q36 π) j.val = j.val+2 := by
  have e := entry_word π j.castSucc
  change entry (q36 π) j.val = (π j.castSucc).val + 1 at e
  rw [e]
  constructor
  · rintro h;simp [h]
  · intro h;apply Fin.ext;change (π j.castSucc).val = j.val+1;omega

theorem q174 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) (π : Equiv.Perm (Fin (N+1))) :
    q147 (q162 J p) π ↔ (q36 π).idxOf 1 = p.val ∧ ∀ j∈J, entry (q36 π) j.val = j.val+2 := by
  rw [q162,q160,q161,q172]
  simp [q173]

theorem q175 {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) (π : Equiv.Perm (Fin (N+2))) :
    q147 (q163 J p q) π ↔ (q36 π).idxOf 2 = q.val ∧ (q36 π).idxOf 1 = p.val ∧
      ∀ j∈J, entry (q36 π) j.val = j.val+2 := by
  simp [q163,q160,q174,q172]

theorem q176 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    (∃ π, q147 (q162 J p) π) ↔ ∀ j∈J, j.castSucc≠p := by
  constructor
  · rintro ⟨π,m⟩ j hj hit
    obtain ⟨v,rest⟩ := q160.mp m
    have succ := q161.mp rest j hj
    rw [hit,v] at succ
    exact Fin.succ_ne_zero _ succ.symm
  · intro free
    let e := (q170 _ (q164 free)).symm (Equiv.refl _)
    exact ⟨e.val,e.property⟩

theorem q177 {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) :
    (∃ π, q147 (q163 J p q) π) ↔ q≠p ∧ (∀ j∈J, j.castSucc≠p) ∧
      (∀ j∈J, j.castSucc=q ↔ j=0) := by
  constructor
  · rintro ⟨π,m⟩
    obtain ⟨two,one⟩ := q160.mp m
    obtain ⟨v,rest⟩ := q160.mp one
    refine ⟨?_,(q176 J p).mp ⟨π,one⟩,?_⟩
    · intro eq
      have z : (0:Fin (N+2))=1 := v.symm.trans (eq ▸ two)
      simp at z
    · intro j hj
      have eq := q161.mp rest j hj
      refine ⟨fun hit => Fin.succ_injective _ ?_, fun z => π.injective ?_⟩
      · change j.succ = (1 : Fin (N+2))
        rw [←eq,hit,two]
      · rw [eq,two,z];rfl
  · rintro ⟨ne,free,overlap⟩
    let e := (q170 _ (q165 ne free overlap)).symm (Equiv.refl _)
    exact ⟨e.val,e.property⟩





end Vincular.Pins
end

section
namespace Vincular
open OMA.S_mo_290487

abbrev q178 (n : ℕ) := Equiv.Perm (Fin (n+2))
abbrev q179 {n : ℕ} (π : q178 n) := leftStats (q36 π)
abbrev q180 {n : ℕ} (π : q178 n) := q80 (q36 π)
noncomputable def q181 {n : ℕ} (π : q178 n) := Runs.q132 (n+1) (q36 π)
def q182 {n : ℕ} (π : q178 n) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => entry (q36 π) i.val = i.val+2

theorem q183 {n : ℕ} (π : q178 n) : (q181 π).card=(q179 π).2.2.1 :=
  Runs.q135 (by simpa only [q0,q36,List.length_ofFn] using q38 π)
    (by simp only [q36,List.length_ofFn])

theorem q184 {n : ℕ} (π : q178 n) : (q182 π).card=(q180 π).2.2.1 := by
  let w := q36 π
  let indices := (positions w).filter fun i => entry w i == i+2
  change _ = indices.length
  have hn : indices.Nodup := List.Nodup.filter _ (List.nodup_range)
  rw [← List.toFinset_card_of_nodup hn]
  have hw : q0 w := by simpa only [q0,w,q36,List.length_ofFn] using q38 π
  have hlen : w.length = n+2 := List.length_ofFn
  have spec (i : ℕ) : i∈indices.toFinset ↔ i<w.length ∧ entry w i=i+2 := by
    simp [indices,positions,and_comm]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact (spec _).mpr ⟨by have := i.isLt; omega,(Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ hi
    exact Fin.ext hi
  · intro i hi
    obtain ⟨hle,he⟩ := (spec i).mp hi
    have hb := (q3 hw (entry w i)).mp (by simpa [entry,hle] using (List.getElem_mem (l:=w) (n:=i) hle))
    exact ⟨⟨i,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

/-- The remaining statement only compares finite sets with a q150
first value, record count, q156, and optionally a positive anchor count. -/
def q185 (n a : ℕ) : Equiv.Perm (Fin (n+1)) :=
  q74 (n+1) (min (a-1) (n+1)) (min_le_right _ _)

theorem q186
    (h : ∀ (n : ℕ) (k : Option ℕ), k ≠ some 0 → ∀ a r (E : Finset (Fin (n+1))),
      ((q138 (@q179 n) k a r).filter fun π => E ⊆ q181 π).card =
      ((q138 (@q180 n) k a r).filter fun σ => E.map (q185 n a).toEmbedding ⊆ q182 σ).card) :
    type_of% @OMA.S_mo_290487.main := by
  apply q84
  intro n
  exact q142 (@q179 n) (@q180 n) q181 q182
    q183 q184 (q185 n) (h n)

end Vincular
end

section
namespace Vincular

/-- After fixed q144 and values have been removed, transposing the diagram
of the free permutation and reversing its horizontal order matches the two
record statistics, simultaneously at every possible q194. -/
def q187 {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π.symm

def q188 (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := q187
  invFun ρ := ρ.symm.trans Fin.revPerm
  left_inv π := by ext i; simp [q187]
  right_inv ρ := by ext i; simp [q187]

def q189 {n} (π : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (π i).val < d ∧ ∀ j < i, π i < π j)

def q190 {n} (ρ : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.rev.val < d ∧ ∀ l > k, ρ k < ρ l)

theorem q191 {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (q189 π d).map (π.trans Fin.revPerm).toEmbedding =
      q190 (q187 π) d := by
  ext k
  let i := π.symm k.rev
  have hk : (π i).rev = k := by simp [i]
  have hrev (j : Fin n) : k < (π j).rev ↔ π j < π i := by
    conv_lhs => lhs; rw [← hk]
    simp
  have hne (j : Fin n) (h : j ≠ i) : π j ≠ π i := π.injective.ne h
  have he : (∀ j < i, π i<π j) ↔ (∀ l > k, i<π.symm l.rev) := by
    constructor
    · intro h l hl
      let j := π.symm l.rev
      have hj : π j < π i := (hrev j).mp (by simpa [j] using hl)
      by_contra! neg
      change j ≤ i at neg
      rcases neg.lt_or_eq with lt|eq
      · exact (not_lt_of_ge (h j lt).le) hj
      · exact (lt_irrefl _ (eq ▸ hj))
    · intro h j hj
      by_contra! neg
      rcases neg.lt_or_eq with lt|eq
      · have t := h (π j).rev ((hrev j).mpr lt)
        simp only [Fin.rev_rev, Equiv.symm_apply_apply] at t
        exact (not_lt_of_ge hj.le) t
      · exact hne j hj.ne eq
  simp only [q189, q190, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨j,⟨hd,hr⟩,hj⟩
    have e : j=i := by apply π.injective; rw [← Fin.rev_inj, hj,hk]
    subst j
    exact ⟨by simpa [i] using hd, he.mp hr⟩
  · rintro ⟨hd,hr⟩
    exact ⟨i,⟨by simpa [i] using hd, he.mpr hr⟩,hk⟩

theorem q192 {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (q189 π d).card = (q190 (q188 n π) d).card := by
  rw [← show q187 π = q188 n π from rfl, ← q191]
  simp

end Vincular
end

section
namespace Vincular

def q193 {N : ℕ} (n : ℕ) (E : Finset (Fin N)) (c : ℕ) := n+2-E.card-c
def q194 {N : ℕ} (a : ℕ) (E : Finset (Fin N)) :=
  a-1-(E.filter fun i => i.val<a-1).card

noncomputable def q195 (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(q189 π d).card=r}
noncomputable def q196 (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(q190 π d).card=r}

theorem q197 (m d r : ℕ) : q195 m d r = q196 m d r := by
  apply Fintype.card_congr
  apply (q188 m).subtypeEquiv
  intro π
  rw [q192]

theorem q198 {n a : ℕ} (ha : a ≤ n+2) :
    q185 n a = q74 (n+1) (a-1) (by omega) := by
  unfold q185
  congr 1
  omega

theorem q199 {n a} (ha : a ≤ n+2) (E : Finset (Fin (n+1))) :
    (∀ j∈E.map (q185 n a).toEmbedding, j.val ≠ n+1-(a-1)) ↔
    (∀ i∈E, i.val+1 ≠ a-1) := by
  rw [q198 ha]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp]
  constructor
  · intro h i hi hi'
    exact h _ i hi rfl ((q76 (by omega) i).mpr hi')
  · intro h _ i hi eq
    subst_vars
    exact fun hy => h i hi ((q76 (by omega) i).mp hy)

theorem q200 {n a} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1)))
    (boundary : ∀ i∈E, i.val+1 ≠ a-1) :
    n+1-(n+2-a)-((E.map (q185 n a).toEmbedding).filter fun j => n+2-a<j.val).card = q194 a E := by
  have h := q75 (N:=n+1) (a:=a-1) (by omega) E
  rw [← q198 hb] at h
  have b := (q199 hb E).mpr boundary
  have eq : n+1-(a-1)=n+2-a := by omega
  rw [eq] at h b
  have filtereq :
      ((E.map (q185 n a).toEmbedding).filter fun j => n+2-a<j.val) =
      ((E.map (q185 n a).toEmbedding).filter fun j => n+2-a≤j.val) := by
    apply Finset.filter_congr
    intro j hj
    have := b j hj
    omega
  rw [filtereq,h]
  unfold q194
  congr 1
  omega
end Vincular
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem q201 (E : List ℕ) (u v : Word) : q103 E (u++v)=q103 E u++q103 E v := by
  induction E with
  | nil => rfl
  | cons x es ih => simp only [q103,ih,q101,List.flatMap_append]

theorem q202 (E : List ℕ) : q103 E []=[] := by
  induction E with
  | nil => rfl
  | cons x es ih => simp [q103,ih,q101]

theorem q203 (E : List ℕ) (u : Word) :
    q103 E u=u.flatMap (fun a => q103 E [a]) := by
  induction u with
  | nil => exact q202 _
  | cons a u ih =>
    exact (q201 E [a] u).trans (by rw [ih]; rfl)

private theorem q204 {a k i : ℕ} : i∈List.range' a k ↔ a ≤ i ∧ i<a+k := by
  simp only [List.mem_range',one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · rintro ⟨_,_⟩; exact ⟨i-a,by omega,by omega⟩

/-- Starting from any letter, expansion continues exactly as long as its
outgoing edge is marked. For a q271 head its incoming edge is unmarked
as well, by q116. Here m denotes the number of marked q123 in the run. -/
theorem q205 {E : List ℕ} (desc : E.Pairwise (·>·)) (a : ℕ) :
    ∃ m, q103 E [a] = List.range' a (m+1) ∧
      (∀ j, a ≤ j → j < a+m → j∈E) ∧ a+m∉E := by
  induction E with
  | nil => exact ⟨0,by simp [q103,List.range'_succ],by simp,by simp⟩
  | cons x es ih =>
    obtain ⟨hx,hes⟩ := List.pairwise_cons.mp desc
    obtain ⟨m,hm,inter,last⟩ := ih hes
    by_cases eq : a+m=x
    · refine ⟨m+1,?_,?_,?_⟩
      · rw [q103,hm,List.range'_1_concat,q101,List.flatMap_append]
        rw [show List.flatMap (q100 x) (List.range' a m) = List.range' a m from
          q104 (x:=x) (by rw [q204]; omega)]
        rw [List.range'_1_concat,List.range'_1_concat]
        simp [eq,q100,List.append_assoc]; omega
      · intro j lo hi
        by_cases ex : j=x
        · simp [ex]
        · exact List.mem_cons_of_mem _ (inter j lo (by omega))
      · simp only [List.mem_cons,not_or]
        refine ⟨by omega,fun h => ?_⟩
        have := hx _ h; omega
    · have outside : x∉List.range' a (m+1) := by
        rw [q204]; rintro ⟨lo,hi⟩
        have := hx _ (inter x lo (by omega)); omega
      refine ⟨m,?_,?_,?_⟩
      · rw [q103,hm,q104 outside]
      · intro j lo hi; exact List.mem_cons_of_mem _ (inter j lo hi)
      · simp [eq,last]

/-- All q145 q64 a threshold in the canonical q124 1,...,N+1. -/
theorem q206 (N a : ℕ) :
    ((q124 N).filter (·<a)).length=min (N+1) (a-1) := by
  induction N with
  | zero =>
    by_cases h : 1<a <;> simp [q124,List.range'_succ,h] <;> omega
  | succ N ih =>
    change ((List.range' 1 (N+1+1)).filter _).length=_
    rw [List.range'_1_concat,List.filter_append,List.length_append]
    change ((q124 N).filter _).length + _ = _
    rw [ih]
    by_cases h : 1 + (N+1) < a <;> simp [h] <;> omega

private theorem q207 {N : ℕ} (E : Finset (Fin N)) (p : ℕ → Prop) [DecidablePred p] :
    (q123 E).countP (fun e => decide (p e))=(E.filter fun e => p (e.val+1)).card := by
  have nd : (q123 E).Nodup := (E.map (q122 N)).sort_nodup (·≥·)
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _)]
  rw [List.toFinset_filter]
  have same : (q123 E).toFinset = E.map (q122 N) := by ext; simp [q123]
  rw [same,Finset.filter_map,Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e he
  simp [q122]; rfl

/-- The number of q271 heads q64 a first value equals its original
rank minus the number of contracted marked successors q64 it. -/
theorem q208 {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (ha : a ≤ N+1) :
    ((q102 (q123 E) (q124 N)).filter (·<a)).length =
      a-1-(E.filter (fun i => i.val+2<a)).card := by
  rw [q137 (w:=q124 N) (q125 E) (List.nodup_range' 1) (q128 E),
    q206,min_eq_right (by omega)]
  rw [q207]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def q209 (a : ℕ) (w : Word) : Prop := ∃ r, w=a::r
def q210 (a b : ℕ) (w : Word) : Prop := ∃ r, w=a::b::r

@[simp] theorem starts_nil (a : ℕ) : ¬q209 a [] := by simp [q209]
@[simp] theorem starts_cons (a b : ℕ) (w : Word) : q209 a (b::w) ↔ b=a := by simp [q209]
@[simp] theorem startsTwo_nil (a b : ℕ) : ¬q210 a b [] := by simp [q210]
@[simp] theorem startsTwo_cons (a b x : ℕ) (w : Word) : q210 a b (x::w) ↔ x=a ∧ q209 b w := by
  simp [q210,q209]
theorem q211 {a : ℕ} {w : Word} (h : q209 a w) : a∈w := by obtain ⟨l,rfl⟩ := h; simp
theorem q212 {a b : ℕ} {w : Word} (h : q210 a b w) : a∈w ∧ b∈w := by
  obtain ⟨l,rfl⟩ := h; simp

theorem q213 (E : List ℕ) (x : ℕ) (w : Word) :
    q103 E (x::w)=q103 E [x]++q103 E w := q201 E [x] w

theorem q214 {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a : ℕ) :
    q209 a (q103 E w) ↔ q209 a w := by
  cases w with
  | nil => simp [q202]
  | cons x w =>
    obtain ⟨m,hm,_,_⟩ := q205 h x
    simp [q213,hm,List.range'_succ]

theorem q215 {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a b : ℕ) :
    q210 a b (q103 E w) ↔
      if a∈E then b=a+1 ∧ q209 a w else q210 a b w := by
  cases w with
  | nil => simp [q202]
  | cons x w =>
    obtain ⟨m,hm,inter,stop⟩ := q205 h x
    rw [q213,hm]
    cases m with
    | zero =>
      have xm : x∉E := by simpa using stop
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,q214 h]
      · simp [List.range'_succ,eq]
    | succ k =>
      have xm : x∈E := inter x (by omega) (by omega)
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,eq_comm]
      · simp [List.range'_succ,eq]

theorem q216 {N : ℕ} (E : Finset (Fin N)) (w) :
    q103 (q123 E) (q129 E w).val=w.val := by
  have h := q115 (q123 E) (q124 N) (q125 E)
    (List.nodup_range' 1) (q128 E) (q129 E w)
  change ((q129 E).symm (q129 E w)).val=_ at h
  simpa using h.symm

theorem q217 {N : ℕ} (E : Finset (Fin N)) (w) (a : ℕ) :
    q209 a w.val ↔ q209 a (q129 E w).val := by
  simpa only [q216] using q214 (q125 E) (q129 E w).val a

theorem q218 {N : ℕ} (E : Finset (Fin N)) (w) (a b : ℕ) :
    q210 a b w.val ↔ if a∈q123 E then b=a+1 ∧ q209 a (q129 E w).val
      else q210 a b (q129 E w).val := by
  rw [←q215 (q125 E),q216]

abbrev q219 {N : ℕ} (E : Finset (Fin N)) := {w : Word // w.Perm (q124 N) ∧ ∀ e∈q123 E, q98 e w}

theorem q220 {N : ℕ} {E : Finset (Fin N)} {w : q219 E} {a : ℕ} (hw : q209 a w.val) :
    ∀ i∈E, i.val+2≠a := by
  intro i hi eq
  have head := q211 ((q217 E w a).mp hw)
  have mem := (q129 E w).property.mem_iff.mp head
  have miss := (q116.mp mem).2 (i.val+1) (q127.mpr ⟨i,hi,rfl⟩)
  omega

theorem q221 {N : ℕ} {E : Finset (Fin N)} {w : q219 E} {a b : ℕ}
    (hw : q210 a b w.val) (skip : b≠a+1) : a∉q123 E ∧ ∀ i∈E, i.val+2≠b := by
  have h := (q218 E w a b).mp hw
  by_cases active : a∈q123 E
  · simp [active,skip] at h
  · simp only [active,if_false] at h
    refine ⟨active,?_⟩
    intro i hi eq
    have mem := (q129 E w).property.mem_iff.mp (q212 h).2
    have miss := (q116.mp mem).2 (i.val+1) (q127.mpr ⟨i,hi,rfl⟩)
    omega

theorem q222 {N : ℕ} {E : Finset (Fin N)} {w : q219 E} {a : ℕ} (hw : q209 a w.val) (ha : a ≤ N+1) :
    ((q102 (q123 E) (q124 N)).filter (·<a)).length =
      a-1-(E.filter fun i => i.val<a-1).card := by
  rw [q208 E a ha]
  congr 2
  apply Finset.filter_congr
  intro i hi
  have miss := q220 (E:=E) hw i hi
  omega

/-- Once the first head is fixed, only later heads strictly q64 it can
contribute any additional left-to-right minima. -/
theorem q223 (t a : ℕ) (w : Word) (h : t ≤ a) :
    q64 t (w.filter (·<a)) = q64 t w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    by_cases keep : x<a
    · simp only [List.filter_cons,decide_eq_true_eq,keep,if_true,q64]
      rw [ih _ (by omega)]
    · have lo : t ≤ x := by omega
      simp [List.filter_cons,keep,q64,min_eq_left lo,if_neg (not_lt.mpr lo),ih _ h]

theorem q224 {N : ℕ} {E : Finset (Fin N)} {w : q219 E} {a : ℕ} {r : Word}
    (head : (q129 E w).val = a::r) :
    ((positions w.val).filter (leftMin w.val)).length = 1 + q64 a (r.filter (·<a)) := by
  have bound : ∀ x∈w.val, x<N+2 := by
    intro x hx
    have mem := w.property.1.mem_iff.mp hx
    obtain ⟨i,hi,hx'⟩ := List.mem_range'.mp mem
    omega
  have ma : a∈w.val := q211 ((q217 E w a).mpr ⟨r,head⟩)
  have ha := bound a ma
  rw [←q71 _ _ bound,←q121 (q123 E) (q124 N) (q125 E)
    (List.nodup_range' 1) (q128 E) w (N+2)]
  change q64 (N+2) (q129 E w).val=_
  rw [head,q64,if_pos ha,min_eq_right (by omega),q223 a a r le_rfl]

end Vincular.Runs
end

section
namespace Vincular

theorem q225 {n a : ℕ} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1))) (p : Fin (n+2)) (hp : p.val=n+2-a) :
    (∀ j∈E.map (q185 n a).toEmbedding, j.castSucc ≠ p) ↔
      (∀ i∈E, i.val+2≠a) := by
  have h := q199 hb E
  have e : n+1-(a-1)=p.val := by omega
  rw [e] at h
  simpa only [ne_eq,Fin.ext_iff,Fin.val_castSucc] using
    h.trans (by constructor <;> (intro q i hi; have := q i hi; omega))

theorem q226 {n a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n+2)
    (E : Finset (Fin (n+1))) (q : Fin (n+2)) (hq : q.val=b-a-1) :
    (∀ j∈E.map (q185 n a).toEmbedding, j.castSucc=q ↔ j=0) ↔
      (∀ i∈E, i.val+2=b ↔ i.val+1=a) := by
  rw [q198 (by omega)]
  let f := q74 (n+1) (a-1) (by omega)
  have eqs (i : Fin (n+1)) : ((f i).castSucc = q ↔ i.val+2=b) ∧ (f i=0 ↔ i.val+1=a) := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [Fin.val_castSucc,Fin.val_zero]
    have z := q77 (N:=n+1) (a:=a-1) (by omega) (by omega) i
    have b' := q78 (N:=n+1) (a:=a-1) (b:=b-1) (by omega) (by omega) i
    change (f i).val = _ ↔ _ at z b'
    constructor <;> omega
  constructor
  · intro h i hi
    have hh := h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    exact (eqs i).1.symm.trans (hh.trans (eqs i).2)
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (eqs i).1.trans ((h i hi).trans (eqs i).2.symm)

theorem q227 {n a : ℕ} (ha : 0<a) (hb : a < n+2) (E : Finset (Fin (n+1))) :
    0 ∈ E.map (q185 n a).toEmbedding ↔ a ∈ Runs.q123 E := by
  rw [q198 (by omega), Finset.mem_map, Runs.q127]
  constructor
  · rintro ⟨i,hi,he⟩
    have hv := congrArg Fin.val he
    have hh := (q77 (N:=n+1) (a:=a-1) (by omega) (by omega) i).mp hv
    exact ⟨i,hi,by omega⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,Fin.ext ((q77 (N:=n+1) (a:=a-1) (by omega) (by omega) i).mpr (by omega))⟩
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

def q228 (n : ℕ) (k : Option ℕ) (a : ℕ) : Prop :=
  match k with
  | none => 0<a ∧ a≤n+2
  | some b => 0<a ∧ a<n+2-b

theorem q229 {n k a r} {π : q178 n} (hk : k ≠ some 0)
    (h : π∈q138 q179 k a r) : q228 n k a := by
  have H := (Finset.mem_filter.mp h).2
  change (_ ∨ _ = some (anchoredTwo (q36 π))) ∧ entry (q36 π) 0 = a ∧ _ at H
  have ha : entry (q36 π) 0=(π 0).val+1 := entry_word π 0
  have bound := (π 0).isLt
  cases k with
  | none => unfold q228; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : anchoredTwo (q36 π)=b := by simpa [eq_comm] using H.1
    have ref := (q96 π hp).mp ⟨e,H.2.1⟩
    unfold q228; omega

theorem q230 {n k a r} {π : q178 n} (hk : k ≠ some 0)
    (h : π∈q138 q180 k a r) : q228 n k a := by
  have H := (Finset.mem_filter.mp h).2
  have l : (q36 π).length=n+2 := List.length_ofFn
  change (_ ∨ _ = some ((q36 π).idxOf 1-(q36 π).idxOf 2-1)) ∧ (q36 π).length-(q36 π).idxOf 1=a ∧ _ at H
  rw [l] at H
  have ix : (q36 π).idxOf 1=(π.symm 0).val := q37 π 0
  have hb := (π.symm 0).isLt
  cases k with
  | none => unfold q228; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : (q36 π).idxOf 1-(q36 π).idxOf 2-1=b := by simpa [eq_comm] using H.1
    have ref := (q97 π hp).mp ⟨e,H.2.1⟩
    exact ⟨ref.2.1,ref.1⟩

theorem q231 (n : ℕ) (k : Option ℕ) (hk : k ≠ some 0) (a r : ℕ)
    (E : Finset (Fin (n+1))) (bad : ¬q228 n k a) :
    ((q138 (@q179 n) k a r).filter fun π => E ⊆ q181 π).card =
      ((q138 (@q180 n) k a r).filter fun σ => E.map (q185 n a).toEmbedding ⊆ q182 σ).card := by
  have hl : q138 (@q179 n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (q229 hk h)
  have hr : q138 (@q180 n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (q230 hk h)
  simp [hl,hr]
end Vincular
end

section
namespace Vincular.Pins
open Finset

/-- The q271 positions q232 the q150 location of 1. -/
def q232 {n : ℕ} (G : q143 (Fin n)) (p : Fin n) : Finset (Fin n) := Ioi p \ q144 G

private theorem q233 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    Ioi p ∩ q144 (q156 J) = (J.filter (fun j => p.val<j.val)).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_Ioi,slots_marks,Finset.mem_map, mem_filter]
  constructor
  · rintro ⟨lt,j,hj,rfl⟩; exact ⟨j,⟨hj,lt⟩,rfl⟩
  · rintro ⟨j,⟨hj,lt⟩,rfl⟩; exact ⟨lt,j,hj,rfl⟩

theorem q234 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    (q232 (q162 J p) p).card = N-p.val-(J.filter (fun j => p.val<j.val)).card := by
  have inter : Ioi p ∩ q144 (q162 J p) = Ioi p ∩ q144 (q156 J) := by
    ext i
    simp only [q162,slots_insert,mem_inter,mem_Ioi,mem_insert]
    constructor
    · rintro ⟨h,e|m⟩; · subst i;exact False.elim (lt_irrefl _ h)
      · exact ⟨h,m⟩
    · rintro ⟨h,m⟩; exact ⟨h,Or.inr m⟩
  have eq := card_sdiff_add_card_inter (Ioi p) (q144 (q162 J p))
  rw [inter,q233,card_map,Fin.card_Ioi] at eq
  unfold q232
  omega

theorem q235 {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p) :
    q232 (q163 J p q) p = q232 (q162 J p) p := by
  ext i
  simp only [q232,q163,slots_insert,mem_sdiff,mem_Ioi,mem_insert,not_or]
  constructor
  · rintro ⟨h,ne,m⟩;exact ⟨h,m⟩
  · rintro ⟨h,m⟩;exact ⟨h,(lt_trans qp h).ne',m⟩

/-- Increasing renumbering takes the suffix to the final contiguous `d` q144. -/
theorem q236 {n : ℕ} (G : q143 (Fin n)) (p : Fin n) (i : Fin (n-(q144 G).card)) :
    p < (q168 G i).val ↔ n-(q144 G).card-(q232 G p).card ≤ i.val := by
  let A := (Finset.univ : Finset (Fin (n-(q144 G).card))).filter (fun j => p < (q168 G j).val)
  have equiv : A.card=(q232 G p).card := by
    apply Finset.card_bij (fun j _ => (q168 G j).val)
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨mem_Ioi.mpr (mem_filter.mp hj).2, (q168 G j).property⟩
    · intro i _ j _ eq
      exact (q168 G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,free⟩ := Finset.mem_sdiff.mp hj
      let x : q152 G := ⟨j,free⟩
      exact ⟨(q168 G).symm x,by simpa [A,x] using mem_Ioi.mp gt,by simp [x]⟩
  have ib := i.isLt
  constructor
  · intro h
    have incl : Finset.Ici i ⊆ A := by
      intro j hj
      have le := (q168 G).monotone (mem_Ici.mp hj)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le h le⟩
    have card := Finset.card_le_card incl
    rw [Fin.card_Ici,equiv] at card
    omega
  · intro h
    by_contra! bad
    have incl : A ⊆ Finset.Ioi i := by
      intro j hj
      have strict : (q168 G i).val < (q168 G j).val := lt_of_le_of_lt bad (mem_filter.mp hj).2
      exact mem_Ioi.mpr ((q168 G).lt_iff_lt.mp strict)
    have card := Finset.card_le_card incl
    rw [Fin.card_Ioi,equiv] at card
    omega

/-- The protected position is absent from the q156, so `q75`
with a weak q194 also counts the strict upper suffix used by `q190`. -/
theorem q237 {N a : ℕ} (ha : a≤N) (E : Finset (Fin N))
    (free : ∀ j ∈ E.map (Vincular.q74 N a ha).toEmbedding, j.val≠N-a) :
    N - (N-a) - ((E.map (Vincular.q74 N a ha).toEmbedding).filter
      (fun j => N-a<j.val)).card = a - (E.filter (fun i => i.val<a)).card := by
  let J := E.map (Vincular.q74 N a ha).toEmbedding
  have eq : J.filter (fun j => N-a<j.val) = J.filter (fun j => N-a≤j.val) := by
    apply Finset.filter_congr
    intro j mem
    have ne := free j mem
    omega
  change N-(N-a)-(J.filter _).card = _
  rw [eq,Vincular.q75 ha E]
  omega


end Vincular.Pins
end

section
namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev q238 {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop := ∀ j>i, π i<π j

theorem q239 {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rightRecords (fun a b => a<b) (q36 π) = (univ.filter (q238 π)).card := by
  let w := q36 π
  let pred := fun i : ℕ => (positions w).all fun j => j ≤ i || entry w i < entry w j
  change ((positions w).filter pred).length = _
  have order : (List.finRange n).map Fin.val = positions w := by
    apply List.ext_getElem <;> simp [positions, w, q36]
  rw [←order, List.filter_map, List.length_map]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),List.toFinset_filter]
  congr 1
  ext i
  simp only [mem_filter, List.mem_toFinset,List.mem_finRange, Finset.mem_univ,true_and,Function.comp_apply]
  change ((positions w).all _) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro H j hj
    have hv := H j.val (by simpa [positions,w] using j.isLt)
    simpa [entry_word, w, Nat.not_le.mpr hj] using hv
  · intro H j hj
    have jlt : j<n := by simpa [positions,w] using hj
    let k : Fin n := ⟨j,jlt⟩
    by_cases lt : i < k
    · have e := H k lt
      change (decide (k.val ≤ i.val) || decide (entry (q36 π) i.val < entry (q36 π) k.val)) = true
      simpa [entry_word, Nat.not_le.mpr lt] using e
    · have le : j ≤ i.val := le_of_not_gt lt
      simp [le]

theorem q240 {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} (h : q238 π i) : π i ≤ i := by
  have inc : (Iic (π i)).map π.symm.toEmbedding ⊆ Iic i := by
    intro j mem
    rcases mem_map.mp mem with ⟨a,ha,rfl⟩
    rw [mem_Iic]
    change π.symm a ≤ i
    by_contra! gt
    have hh := h _ gt
    rw [π.apply_symm_apply] at hh
    exact (not_lt_of_ge (mem_Iic.mp ha)) hh
  have card := card_le_card inc
  simpa [Fin.card_Iic] using card

private theorem q241 {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin n} (h : ¬q238 π i) :
    ∃ j>i, π j < π i ∧ q238 π j := by
  simp only [q238,not_forall,not_lt] at h
  obtain ⟨j,lt,le⟩ := h
  have strict : π j < π i := lt_of_le_of_ne le (π.injective.ne lt.ne')
  let A := univ.filter (fun j => i<j ∧ π j < π i)
  have nonempty : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,lt,strict⟩⟩
  let t := A.max' nonempty
  have ht := (mem_filter.mp (A.max'_mem nonempty)).2
  refine ⟨t,ht.1,ht.2,?_⟩
  intro k hk
  by_contra! wrong
  have low : π k < π t := lt_of_le_of_ne wrong (π.injective.ne hk.ne')
  have km : k∈A := mem_filter.mpr ⟨mem_univ _,lt_trans ht.1 hk,lt_trans low ht.2⟩
  exact (not_lt_of_ge (A.le_max' k km)) hk

private theorem q242 {n : ℕ} (G : q143 (Fin n)) (h : q146 G)
    (π : {π : Equiv.Perm (Fin n) // q147 G π}) (i j : Fin (n-(q144 G).card)) :
    q170 G h π i < q170 G h π j ↔ π.val (q168 G i).val < π.val (q168 G j).val := by
  rw [←q171,←q171];exact (q169 G h).lt_iff_lt.symm

/-- After the pinned 1, deleted entries are never suffix minima. Every
failure of the record test has a later genuine minimum as a witness. -/
theorem q243 {n : ℕ} (G : q143 (Fin n)) (h : q146 G)
    (π : {π : Equiv.Perm (Fin n) // q147 G π}) (p : Fin n)
    (dead : ∀ j∈q144 G, p<j → ¬ q238 π.val j)
    (i : Fin (n-(q144 G).card)) (hi : p < (q168 G i).val) :
    q238 (q170 G h π) i ↔ q238 π.val (q168 G i).val := by
  constructor
  · intro rec
    by_contra bad
    obtain ⟨j,ij,low,good⟩ := q241 _ bad
    have free : j∉ q144 G := fun mem => dead j mem (lt_trans hi ij) good
    let v : q152 G := ⟨j,free⟩
    let k := (q168 G).symm v
    have actual : (q168 G k).val=j := by simp [k,v]
    have lt : i<k := (q168 G).lt_iff_lt.mp (by change (q168 G i).val < (q168 G k).val; simpa only [actual])
    have e := (q242 G h π i k).mp (rec k lt)
    rw [actual] at e
    exact (not_lt_of_ge e.le) low
  · intro rec j ij
    apply (q242 G h π i j).mpr
    exact rec _ ((q168 G).strictMono ij)

/-- Complete record count q232 deleting a family of q150 positions.
`lowest` identifies the unique global minimum, and `dead` certifies that
none of the pinned q144 q232 that minimum was itself a record. -/
theorem q244 {n : ℕ} (G : q143 (Fin n)) (h : q146 G)
    (π : {π : Equiv.Perm (Fin n) // q147 G π}) (p : Fin n)
    (lowest : ∀ j ≠ p, π.val p < π.val j) (dead : ∀ j∈q144 G, p<j → ¬q238 π.val j) :
    rightRecords (fun a b => a<b) (q36 π.val) =
      1 + (q190 (q170 G h π) (q232 G p).card).card := by
  let T := univ.filter (fun i => p < i ∧ q238 π.val i)
  have rest : (univ.filter (q238 π.val)) = insert p T := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    change q238 π.val i ↔ i=p ∨ i∈T
    constructor
    · intro rec
      rcases lt_trichotomy i p with lt|e|gt
      · exact False.elim ((not_lt_of_ge (lowest i lt.ne).le) (rec p lt))
      · exact Or.inl e
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,gt,rec⟩)
    · rintro (rfl|r)
      · exact fun j hj => lowest j hj.ne'
      · exact (mem_filter.mp r).2.2
  have notMem : p∉T := by simp [T]
  have he (i : Fin (n-(q144 G).card)) : i.rev.val < (q232 G p).card ↔ p<(q168 G i).val := by
    rw [q236,Fin.val_rev]
    have bound := i.isLt
    omega
  have align : (q190 (q170 G h π) (q232 G p).card).card=T.card := by
    apply Finset.card_bij (fun i _ => (q168 G i).val)
    · intro i hi
      obtain ⟨rev,rec⟩ := (mem_filter.mp hi).2
      have gt := (he i).mp rev
      exact mem_filter.mpr ⟨mem_univ _,gt,(q243 G h π p dead i gt).mp rec⟩
    · intro i _ j _ eq;exact (q168 G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,rec⟩ := (mem_filter.mp hj).2
      have free : j∉q144 G := fun mem => dead j mem gt rec
      let i := (q168 G).symm (⟨j,free⟩ : q152 G)
      have orig : (q168 G i).val=j := by simp [i]
      have above : p < (q168 G i).val := orig ▸ gt
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he _).mpr above,
        (q243 G h π p dead i above).mpr (orig ▸ rec)⟩,orig⟩
  rw [q239,rest,card_insert_of_notMem notMem,align,Nat.add_comm]

private theorem q245 {N : ℕ} {π : Equiv.Perm (Fin (N+1))} {p : Fin (N+1)} (h : π p=0) :
    ∀ j≠p, π p < π j := by
  intro j ne
  have q24 := π.injective.ne ne
  rw [h] at q24 ⊢
  exact Fin.pos_iff_ne_zero.mpr q24

private theorem q246 {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))}
    (matched : q147 (q156 J) π) (j : Fin (N+1)) (mem : j∈q144 (q156 J)) : ¬q238 π j := by
  rw [slots_marks] at mem
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp mem
  have fixed := q161.mp matched a ha
  intro rec
  have le := q240 rec
  change π a.castSucc ≤ a.castSucc at le
  rw [fixed] at le
  exact (Nat.not_succ_le_self a.val) le

theorem q247 {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) (h : q146 (q162 J p))
    (π : {π : Equiv.Perm (Fin (N+1)) // q147 (q162 J p) π}) :
    rightRecords (fun a b => a<b) (q36 π.val) =
      1 + (q190 (q170 _ h π) (N-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨one,matched⟩ := q160.mp π.property
  rw [← q234]
  apply q244 _ _ _ p (q245 one)
  intro j mem gt
  rw [q162,slots_insert,mem_insert] at mem
  exact q246 matched j (mem.resolve_left gt.ne')

theorem q248 {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p)
    (h : q146 (q163 J p q)) (π : {π : Equiv.Perm (Fin (N+2)) // q147 (q163 J p q) π}) :
    rightRecords (fun a b => a<b) (q36 π.val) =
      1 + (q190 (q170 _ h π) (N+1-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨_,one,matched⟩ := (q160.mp π.property).imp_right q160.mp
  rw [← q234,←q235 J qp]
  apply q244 _ _ _ p (q245 one)
  intro j mem gt
  rw [q163,slots_insert,q162,slots_insert,mem_insert,mem_insert] at mem
  exact q246 matched j ((mem.resolve_left (lt_trans qp gt).ne').resolve_left gt.ne')


end Vincular.Pins
end

section
namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev q249 {n : ℕ} (k : Option ℕ) (a r : ℕ) (J : Finset (Fin (n+1))) :=
  (q138 (@q180 n) k a r).filter fun π => J ⊆ q182 π

theorem q250 {n : ℕ} (J : Finset (Fin (n+1))) (π : q178 n) :
    J ⊆ q182 π ↔ ∀ j∈J, entry (q36 π) j.val = j.val+2 := by
  simp only [q182,Finset.subset_iff,mem_filter,mem_univ,true_and]

theorem q251 {n a r : ℕ} (J : Finset (Fin (n+1))) (π : q178 n) :
    π ∈ q249 none a r J ↔ 0<a ∧ a≤n+2 ∧ (q36 π).idxOf 1=n+2-a ∧
      rightRecords (fun x y => x<y) (q36 π)=r ∧ J⊆q182 π := by
  have oi := q37 π (0 : Fin (n+2))
  change (q36 π).idxOf 1=(π.symm 0).val at oi
  have bound := (π.symm 0).isLt
  simp only [q249,q138,mem_filter,mem_univ,true_and, true_or, q180,q80]
  have len : (q36 π).length=n+2 := by simp
  rw [len]
  constructor
  · rintro ⟨⟨eq,record⟩,q156⟩
    exact ⟨by omega,by omega,by omega,record,q156⟩
  · rintro ⟨ha,hb,eq,record,q156⟩
    exact ⟨⟨by omega,record⟩,q156⟩

theorem q252 {n k a r : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (π : q178 n) :
    π ∈ q249 (some k) a r J ↔ a<n+2-k ∧ 0<a ∧ (q36 π).idxOf 1=n+2-a ∧
      (q36 π).idxOf 2=n+2-k-a-1 ∧ rightRecords (fun x y => x<y) (q36 π)=r ∧ J⊆q182 π := by
  simp only [q249,q138,mem_filter,mem_univ,true_and, Option.some_ne_none, false_or,
    Option.some.injEq,q180,q80]
  have len : (q36 π).length=n+2 := by simp
  rw [len]
  have test := q97 (a:=a) π hk
  tauto

private theorem q253 {n : ℕ} (G : q143 (Fin n)) (h : q146 G)
    (Q : Finset (Equiv.Perm (Fin n))) (d r : ℕ)
    (ident : ∀π, π∈Q ↔ q147 G π ∧ rightRecords (fun x y=>x<y) (q36 π)=r)
    (calcRecord : ∀π, rightRecords (fun x y=>x<y) (q36 π.val) =
      1 + (q190 (q170 G h π) d).card) :
    Q.card = Fintype.card {τ : Equiv.Perm (Fin (n-(q144 G).card)) // 1+(q190 τ d).card=r} := by
  classical
  let e := q170 G h
  let equiv : ↥Q ≃ {τ : Equiv.Perm (Fin (n-(q144 G).card)) // 1+(q190 τ d).card=r} := {
    toFun := fun π => ⟨e ⟨π.val,((ident _).mp π.property).1⟩,by
      have valueEq := ((ident _).mp π.property).2
      exact (calcRecord ⟨π.val,((ident _).mp π.property).1⟩).symm.trans valueEq⟩
    invFun := fun τ => ⟨(e.symm τ.val).val, (ident _).mpr ⟨(e.symm τ.val).property,by
      rw [calcRecord (e.symm τ.val)]
      change 1 + (q190 (e (e.symm τ.val)) d).card = r
      simpa using τ.property⟩⟩
    left_inv := by
      intro π
      apply Subtype.ext
      change (e.symm (e ⟨π.val,((ident _).mp π.property).1⟩)).val = π.val
      rw [Equiv.symm_apply_apply]
    right_inv := by intro τ;apply Subtype.ext;exact e.apply_symm_apply _ }
  simpa using Fintype.card_congr equiv

theorem q254 {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (ha : 0<a) (bound : a≤n+2) (hp : p.val=n+2-a) (h : q146 (q162 J p)) :
    (q249 none a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(q144 (q162 J p)).card)) //
      1+(q190 τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  apply q253 _ h _ _ _ _ (q247 J p h)
  intro π
  rw [q251,q174,q250,hp]
  tauto

theorem q255 {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (ha : 0<a) (bound : a<n+2-k) (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (h : q146 (q163 J p q)) :
    (q249 (some k) a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(q144 (q163 J p q)).card)) //
      1+(q190 τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  have qp : q < p := by change q.val<p.val;omega
  apply q253 _ h _ _ _ _ (q248 J qp h)
  intro π
  rw [q252 hk,q175,q250,hq,hp]
  tauto

private theorem q256 {α : Type*} {S : Finset α} (h : ∀ x, x∉S) : S.card=0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr h)

theorem q257 {n a r : ℕ} (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a≤n+2)) :
    (q249 none a r J).card = 0 := q256 fun π h => by
  obtain ⟨lo,hi,_⟩ := (q251 J π).mp h
  exact bad ⟨lo,hi⟩

theorem q258 {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a<n+2-k)) :
    (q249 (some k) a r J).card = 0 := q256 fun π h => by
  obtain ⟨hi,lo,_⟩ := (q252 hk J π).mp h
  exact bad ⟨lo,hi⟩

theorem q259 {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (hp : p.val=n+2-a) (bad : ¬ ∀ j∈J, j.castSucc≠p) : (q249 none a r J).card = 0 :=
  q256 fun π mem => by
    obtain ⟨_,_,pos,_,q156⟩ := (q251 J π).mp mem
    apply bad ((q176 J p).mp ⟨π,(q174 J p π).mpr ?_⟩)
    exact ⟨pos.trans hp.symm,(q250 J π).mp q156⟩

theorem q260 {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (bad : ¬ (q≠p ∧ (∀ j∈J, j.castSucc≠p) ∧ (∀ j∈J, j.castSucc=q ↔ j=0))) :
    (q249 (some k) a r J).card = 0 := q256 fun π mem => by
  obtain ⟨_,_,one,two,_,q156⟩ := (q252 hk J π).mp mem
  apply bad ((q177 J p q).mp ⟨π,(q175 J p q π).mpr ?_⟩)
  exact ⟨two.trans hq.symm,one.trans hp.symm,(q250 J π).mp q156⟩


end Vincular.Pins
end

section
namespace Vincular
open Pins
theorem q261 {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (free : ∀ i∈E, i.val+2≠a) :
    (q249 none a r (E.map (q185 n a).toEmbedding)).card = q196 (q193 n E 1) (q194 a E) r := by
  let p : Fin (n+2) := ⟨n+2-a, by omega⟩
  let J := E.map (q185 n a).toEmbedding
  have f := (q225 ha hb E p rfl).mpr free
  have h := q254 (r:=r) J p ha hb rfl (q164 f)
  change _ = q196 _ _ _ at h
  rw [h]
  congr 1
  · rw [q166 f]
    simp [J,q193,Nat.sub_sub]
  · exact q200 ha hb E (fun i hi => by have := free i hi; omega)

theorem q262 {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (free : ∀ i∈E, i.val+2≠a) (both : ∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a) :
    (q249 (some k) a r (E.map (q185 n a).toEmbedding)).card =
      q196 (q193 n E (if a ∈ Runs.q123 E then 1 else 2)) (q194 a E) r := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  let J := E.map (q185 n a).toEmbedding
  have ne : q ≠ p := by intro e; have h := congrArg Fin.val e; dsimp [p,q] at h; omega
  have f := (q225 ha (by omega) E p rfl).mpr free
  have ov := (q226 ha hb (by omega) E q rfl).mpr both
  have h := q255 (r:=r) hk J p q ha hb rfl rfl (q165 ne f ov)
  change _ = q196 _ _ _ at h
  rw [h]
  congr 1
  · rw [q167 ne f ov]
    simp only [q227 ha (by omega) E]
    by_cases hm : a∈Runs.q123 E <;> simp [J,q193,hm,Nat.sub_sub]
  · exact q200 ha (by omega) E (fun i hi => by have := free i hi; omega)

theorem q263 {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (bad : ¬∀ i∈E, i.val+2≠a) :
    (q249 none a r (E.map (q185 n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  exact q259 _ p rfl (fun h => bad ((q225 ha hb E p rfl).mp h))

theorem q264 {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (bad : ¬((∀ i∈E, i.val+2≠a) ∧ (∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a))) :
    (q249 (some k) a r (E.map (q185 n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  apply q260 hk _ p q rfl rfl
  rintro ⟨_,hf,ho⟩
  exact bad ⟨(q225 ha (by omega) E p rfl).mp hf, (q226 ha hb (by omega) E q rfl).mp ho⟩
end Vincular
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def q265 (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) : Word :=
  List.ofFn (fun i => A.orderEmbOfFin rfl (π i))

theorem q266 (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (q265 A π).Perm A.sort := by
  have h := π.ofFn_comp_perm (A.orderEmbOfFin rfl)
  change (q265 A π).Perm _ at h
  have eq : List.ofFn (A.orderEmbOfFin rfl) = A.sort := by
    apply List.ext_getElem (by simp)
    intros; simp [Finset.orderEmbOfFin_apply]
  rwa [eq] at h

@[simp] theorem freeWord_entry (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (i : Fin A.card) :
    entry (q265 A π) i.val = A.orderEmbOfFin rfl (π i) := by simp [q265,entry,i.isLt]

noncomputable def q267 (A : Finset ℕ) :
    Equiv.Perm (Fin A.card) ≃ {w : Word // w.Perm A.sort} := by
  apply Equiv.ofBijective (fun π => ⟨q265 A π,q266 A π⟩)
  constructor
  · intro π ρ eq
    apply Equiv.ext
    intro i
    apply (A.orderEmbOfFin rfl).injective
    have ee : entry (q265 A π) i.val = entry (q265 A ρ) i.val :=
      congrArg (fun (s : {w : Word // w.Perm A.sort}) => entry s.val i.val) eq
    rwa [freeWord_entry,freeWord_entry] at ee
  · intro w
    have len : w.val.length=A.card := by simpa using w.property.length_eq
    have hn : w.val.Nodup := w.property.nodup_iff.mpr (A.sort_nodup _)
    have hm (i : Fin A.card) : entry w.val i.val ∈ A := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hr : entry w.val i.val ∈ w.val := q1 hi ▸ List.getElem_mem hi
      exact (Finset.mem_sort _).mp (w.property.mem_iff.mp hr)
    let f (i : Fin A.card) := (A.orderIsoOfFin rfl).symm ⟨entry w.val i.val,hm i⟩
    have fi : Function.Injective f := by
      intro i j eq
      have ij := congrArg Subtype.val ((A.orderIsoOfFin rfl).symm.injective eq)
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      apply Fin.ext
      exact (q5 hn hi).symm.trans ((congrArg (List.idxOf · w.val) ij).trans (q5 hn hj))
    let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [q265,len])
    intro i hi hj
    have il : i<A.card := by omega
    change (q265 A π)[i]=_
    simp only [q265,List.getElem_ofFn]
    change A.orderEmbOfFin rfl (f ⟨i,il⟩)=_
    rw [←Finset.coe_orderIsoOfFin_apply]
    simp [f,q1 hj]

@[simp] theorem freeWordEquiv_val (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (q267 A π).val=q265 A π := rfl

theorem q268 (A : Finset ℕ) (i : Fin A.card) (a : ℕ) :
    A.orderEmbOfFin rfl i < a ↔ i.val < (A.filter (·<a)).card := by
  let cut := Finset.univ.filter (fun j : Fin A.card => A.orderEmbOfFin rfl j < a)
  have eq : cut.card=(A.filter (·<a)).card := by
    have hm := congrArg (fun S : Finset ℕ => (S.filter (·<a)).card) (A.map_orderEmbOfFin_univ rfl)
    rw [Finset.filter_map,Finset.card_map] at hm
    convert hm using 1
    congr 1
  rw [←eq]
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ cut := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨by simp,lt_of_le_of_lt ((A.orderEmbOfFin rfl).monotone (Finset.mem_Iic.mp hj)) h⟩
    have hc := Finset.card_le_card sub
    simpa using hc
  · intro h
    by_contra! neg
    have sub : cut ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      apply (A.orderEmbOfFin rfl).lt_iff_lt.mp
      exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2 neg
    have hc := Finset.card_le_card sub
    simp at hc
    omega

theorem q269 (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (a : ℕ) :
    q64 a (q265 A π) = (q189 π (A.filter (·<a)).card).card := by
  let w := q265 A π
  have wl : w.length=A.card := by simp [w,q265]
  have hmin (i : Fin A.card) : leftMin w i.val=true ↔ ∀ j < i, π i<π j := by
    simp only [leftMin,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · intro h j hj
      have hj' := h j.val hj
      simpa [w] using hj'
    · intro h j hj
      let z : Fin A.card := ⟨j,lt_trans hj i.isLt⟩
      have t := (A.orderEmbOfFin rfl).strictMono (h z hj)
      simpa [w,←freeWord_entry] using t
  rw [← q70]
  unfold q67
  have rge : positions (q265 A π) = (List.finRange A.card).map Fin.val := by simp [positions,q265]
  rw [rge,List.filter_map,List.length_map,← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  apply congrArg Finset.card
  ext i
  simp only [q189,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
    Bool.and_eq_true,decide_eq_true_eq,freeWord_entry,q268]
  exact (and_comm.trans (and_congr_right (fun _ => hmin i)))

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def q270 (u p : Word) := u.toFinset \ p.toFinset
def q271 {N : ℕ} (E : Finset (Fin N)) : Word := q102 (q123 E) (q124 N)

theorem q272 {w : Word} (E : List ℕ) (hn : w.Nodup) : (q102 E w).Nodup := by
  induction E generalizing w with
  | nil => exact hn
  | cons x es ih => exact ih (hn.filter _)

theorem q273 {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (p++(q270 u p).sort).Perm u := by
  have h : (p++(q270 u p).sort).Nodup := List.nodup_append.mpr ⟨pn,Finset.sort_nodup _ _,by
    intro a ha b hb eq
    have hn := (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)).2
    exact hn (List.mem_toFinset.mpr (eq ▸ ha))⟩
  apply (List.perm_ext_iff_of_nodup h hn).mpr
  intro x
  simp [q270]
  grind

theorem q274 {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (q270 u p).card=u.length-p.length := by
  have h := (q273 hn pn sub).length_eq
  simp at h; omega

theorem q275 {p w : Word} (h : p <+: w) : p++w.drop p.length = w := by
  obtain ⟨t,rfl⟩ := h
  simp

/-- Remove a fixed prefix from a permutation of an arbitrary q124. -/
def q276 (u p : Word) (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    {w : {w : Word // w.Perm u} // p <+: w.val} ≃ {v : Word // v.Perm (q270 u p).sort} where
  toFun w := ⟨w.val.val.drop p.length,by
    apply (List.perm_append_left_iff p).mp
    rw [q275 w.property]
    exact w.val.property.trans (q273 hn pn sub).symm⟩
  invFun v := ⟨⟨p++v.val,(v.property.append_left p).trans (q273 hn pn sub)⟩,⟨v.val,rfl⟩⟩
  left_inv w := Subtype.ext (Subtype.ext (q275 w.property))
  right_inv _ := Subtype.ext List.drop_left

/-- The source condition can be either a q150 first letter, or a
q150 first two q145, already converted to the q271 prefix by
q217 / q218. -/
noncomputable def q277 {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈q271 E) :
    {w : q219 E // p <+: (q129 E w).val} ≃
      Equiv.Perm (Fin (q270 (q271 E) p).card) :=
  (q129 E).subtypeEquivOfSubtype |>.trans <|
    (q276 _ p (q272 _ (List.nodup_range' 1)) pn sub).trans
      (q267 _).symm

theorem q278 {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈q271 E) (w) :
    p++q265 _ (q277 E p pn sub w)=(q129 E w.val).val := by
  let A := q270 (q271 E) p
  let tail := (q276 _ p (q272 _ (List.nodup_range' 1)) pn sub)
    ((q129 E).subtypeEquivOfSubtype (p:=fun v => p <+: v.val) w)
  have h := congrArg Subtype.val ((q267 A).apply_symm_apply tail)
  change q265 A (q277 E p pn sub w) =
    ((q129 E w.val).val).drop p.length at h
  rw [h]
  exact q275 w.property

theorem q279 {u p : Word} (hn : u.Nodup) (a : ℕ) (lo : ∀ x∈p,a≤x) :
    ((q270 u p).filter (·<a)).card=(u.filter (·<a)).length := by
  have h : (q270 u p).filter (·<a)= (u.filter (·<a)).toFinset := by
    ext x
    simp [q270]
    grind
  rw [h,List.toFinset_card_of_nodup (hn.filter _)]

/-- Whole left-record statistic for both one- and two-q150-head cases.
The free permutation is the result of the explicit bijection above. -/
theorem q280 {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈q271 E) (lo : ∀ x∈s,a≤x) (w) :
    ((positions w.val.val).filter (leftMin w.val.val)).length =
      1+(q189 (q277 E (a::s) pn sub w)
        (((q270 (q271 E) (a::s)).filter (·<a)).card)).card := by
  have h := q278 E (a::s) pn sub w
  let A := q270 (q271 E) (a::s)
  let π := q277 E (a::s) pn sub w
  change a::(s++q265 A π)=(q129 E w.val).val at h
  rw [q224 h.symm,q223 a a _ le_rfl,q65 s _ lo,
    q269]

theorem q281 {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈q271 E) :
    (q270 (q271 E) p).card=N+1-E.card-p.length := by
  rw [q274 (u:=q271 E) (q272 _ (List.nodup_range' 1)) pn sub]
  rw [q271,q130]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem q282 (N : ℕ) : q124 N=(List.range (N+1)).map (·+1) := by
  simp [q124,List.range'_eq_map_range,Nat.add_comm]

noncomputable def q283 (n : ℕ) : q178 n ≃ {w : Word // w.Perm (q124 (n+1))} := by
  have generated (π : q178 n) : (q36 π).Perm (q124 (n+1)) := by
    rw [q282]; exact q38 π
  apply Equiv.ofBijective (fun π => ⟨q36 π,generated π⟩)
  constructor
  · intro π σ eq
    apply Equiv.ext
    intro i
    have h : entry (q36 π) i.val=entry (q36 σ) i.val :=
      congrArg (fun (w : {w : Word // w.Perm (q124 (n+1))}) => entry w.val i.val) eq
    rw [entry_word,entry_word] at h
    apply Fin.ext; omega
  · intro w
    have len : w.val.length=n+2 := by simpa [q124] using w.property.length_eq
    have hw : q0 w.val := by rw [q0,len]; simpa [q282] using w.property
    have mem (i : Fin (n+2)) : entry w.val i.val∈w.val := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      rw [q1 hi]; exact List.getElem_mem hi
    let f (i : Fin (n+2)) : Fin (n+2) := ⟨entry w.val i.val-1,by have := (q3 hw _).mp (mem i); omega⟩
    have ev (i : Fin (n+2)) : (f i).val+1=entry w.val i.val := by
      have := ((q3 hw _).mp (mem i)).1; dsimp [f]; omega
    have fi : Function.Injective f := by
      intro i j he
      have eq := (ev i).symm.trans ((congrArg (fun (t : Fin (n+2)) => t.val+1) he).trans (ev j))
      apply Fin.ext
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      exact (q5 (q4 hw) hi).symm.trans ((congrArg (List.idxOf · w.val) eq).trans (q5 (q4 hw) hj))
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [q36,len])
    intro i hi hj
    have lt : i<n+2 := by omega
    change (q36 π)[i]=_
    simp only [q36,List.getElem_ofFn]
    exact (ev ⟨i,lt⟩).trans (q1 hj)

noncomputable def q284 {n : ℕ} (E : Finset (Fin (n+1))) :
    {π : q178 n // E ⊆ q181 π} ≃ q219 E where
  toFun π := ⟨q36 π.val,(q283 n π.val).property,q134.mp π.property⟩
  invFun w := ⟨(q283 n).symm ⟨w.val,w.property.1⟩,by
    have eq := congrArg Subtype.val ((q283 n).apply_symm_apply ⟨w.val,w.property.1⟩)
    change q36 _=w.val at eq
    apply q134.mpr
    rw [eq]; exact w.property.2⟩
  left_inv π := Subtype.ext ((q283 n).symm_apply_apply π.val)
  right_inv w := by
    apply Subtype.ext
    have eq := congrArg Subtype.val ((q283 n).apply_symm_apply ⟨w.val,w.property.1⟩)
    exact eq

theorem q285 {n : ℕ} (π : q178 n) (a : ℕ) : q209 a (q36 π) ↔ entry (q36 π) 0=a := by
  generalize h : q36 π=w
  cases w with
  | nil => have := congrArg List.length h; simp [q36] at this
  | cons x l => simp [entry]

theorem q286 {n : ℕ} (π : q178 n) (a b : ℕ) : q210 a b (q36 π) ↔
    entry (q36 π) 0=a ∧ entry (q36 π) 1=b := by
  generalize h : q36 π=w
  cases w with
  | nil => have := congrArg List.length h; simp [q36] at this
  | cons x xs =>
    cases xs with
    | nil => have := congrArg List.length h; simp [q36] at this
    | cons y ys => simp [entry]

theorem q287 {n : ℕ} {E : Finset (Fin (n+1))} {a : ℕ} :
    a∈q271 E ↔ 0<a ∧ a≤n+2 ∧ ∀ i∈E, i.val+2≠a := by
  rw [q271,q116]
  simp only [q124,List.mem_range',one_mul]
  constructor
  · rintro ⟨⟨j,h,rfl⟩,forb⟩
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    exact (forb _ (q127.mpr ⟨i,hi,rfl⟩)).symm
  · rintro ⟨lo,hi,forb⟩
    refine ⟨⟨a-1,by omega,by omega⟩,?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := q127.mp he
    exact (forb i hi).symm

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def q288 {n : ℕ} (k : Option ℕ) (a : ℕ) (π : q178 n) : Prop :=
  (k=none ∨ k=some (q179 π).1) ∧ (q179 π).2.1=a

noncomputable def q289 {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :=
  ((q138 (@q179 n) k a r).filter fun π => E ⊆ q181 π)

theorem q290 {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (π : q178 n) :
    π∈q289 k a r E ↔ (E ⊆ q181 π) ∧ q288 k a π ∧ (q179 π).2.2.2=r := by
  simp [q289,q138,q288,and_assoc,and_left_comm,and_comm]

private def q291 {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :
    {π // π∈q289 k a r E} ≃
    {v : {u : {π : q178 n // E ⊆ q181 π} // q288 k a u.val} // (q179 v.val.val).2.2.2=r} where
  toFun π := let h := (q290 _ _ _ _ _).mp π.property
             ⟨⟨⟨π.val,h.1⟩,h.2.1⟩,h.2.2⟩
  invFun v := ⟨v.val.val.val,(q290 _ _ _ _ _).mpr ⟨v.val.val.property,v.val.property,v.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem q292 {n : ℕ} (E : Finset (Fin (n+1))) (a : ℕ) (s : Word)
    (sub : ∀ x∈a::s,x∈q271 E) (lo : ∀ x∈s,a≤x) :
    ((q270 (q271 E) (a::s)).filter (·<a)).card = q194 a E := by
  have ha := q287.mp (sub a (by simp))
  rw [q279 (u:=q271 E) (p:=a::s) (q272 _ (List.nodup_range' 1)) a (by simpa using lo)]
  rw [q271,q208 E a (by omega)]
  unfold q194
  congr 2
  apply Finset.filter_congr
  intro i hi
  have forbid := ha.2.2 i hi
  omega

set_option maxHeartbeats 2500000 in
theorem q293 {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈q271 E) (lo : ∀ x∈s,a≤x)
    (obs : ∀ π : {π : q178 n // E ⊆ q181 π}, q288 k a π.val ↔
      (a::s) <+: (q129 E (q284 E π)).val) :
    (q289 k a r E).card = q195 (q193 n E (a::s).length) (q194 a E) r := by
  let A := q270 (q271 E) (a::s)
  let lift := (q284 E).subtypeEquiv (p:=fun π => q288 k a π.val)
    (q:=fun w => (a::s) <+: (q129 E w).val) obs
  let f := lift.trans (q277 E (a::s) pn sub)
  have ok (v : {u : {π : q178 n // E ⊆ q181 π} // q288 k a u.val}) :
      (q179 v.val.val).2.2.2 = 1+(q189 (f v) (q194 a E)).card := by
    have h := q280 E a s pn sub lo (lift v)
    rw [q292 E a s sub lo] at h
    exact h
  have normalized : (q289 k a r E).card = q195 A.card (q194 a E) r := by
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    apply (q291 k a r E).trans
    exact f.subtypeEquiv (fun v => by rw [ok])
  rw [show A.card = q193 n E (a::s).length from q281 E _ pn sub] at normalized
  exact normalized

theorem q294 {a : ℕ} {w : Word} : [a] <+: w ↔ q209 a w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩
theorem q295 {a b : ℕ} {w : Word} : [a,b] <+: w ↔ q210 a b w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩

theorem q296 {n a r : ℕ} (E : Finset (Fin (n+1))) (ha : 0<a) (hi : a≤n+2)
    (forb : ∀ i∈E, i.val+2≠a) :
    (q289 none a r E).card = q195 (q193 n E 1) (q194 a E) r := by
  apply q293 (s:=[]) (pn:=by simp) (lo:=by simp)
  · simpa using (q287 (E:=E)).mpr ⟨ha,hi,forb⟩
  · intro π
    rw [q294,←q217]
    change q288 none a π.val ↔ q209 a (q36 π.val)
    rw [q285]
    simp [q288,leftStats]

theorem q297 {n k a : ℕ} (π : q178 n) (hk : 0<k) :
    q288 (some k) a π ↔ a<n+2-k ∧ k≤n+2 ∧ q210 a (n+2-k) (q36 π) := by
  rw [q286]
  rw [←q96 π hk]
  simp [q288,leftStats,eq_comm]

theorem q298 {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (ab : a<n+2-k) (forb : ∀ i∈E,i.val+2≠a)
    (unmarked : a∉q123 E) (second : ∀ i∈E, i.val+2≠n+2-k) :
    (q289 (some k) a r E).card = q195 (q193 n E 2) (q194 a E) r := by
  let b := n+2-k
  have av : a∈q271 E := q287.mpr ⟨ha,by omega,forb⟩
  have bv : b∈q271 E := q287.mpr ⟨by dsimp [b]; omega,by dsimp [b]; omega,second⟩
  apply q293 (s:=[b]) (pn:=by simp [show a≠b by dsimp [b]; omega])
    (sub:=by simp [av,bv]) (lo:=by simp [b]; omega)
  intro π
  rw [q297 π.val hk,q295]
  have h := q218 E (q284 E π) a b
  simp only [unmarked,if_false] at h
  simp only [ab,hkn,true_and]; exact h

theorem q299 {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (adj : n+2-k=a+1) (forb : ∀ i∈E,i.val+2≠a)
    (marked : a∈q123 E) :
    (q289 (some k) a r E).card = q195 (q193 n E 1) (q194 a E) r := by
  have av : a∈q271 E := q287.mpr ⟨ha,by omega,forb⟩
  apply q293 (s:=[]) (pn:=by simp) (sub:=by simp [av]) (lo:=by simp)
  intro π
  rw [q297 π.val hk,q294]
  have h := q218 E (q284 E π) a (a+1)
  simp only [marked,if_true,true_and] at h
  simp only [adj,hkn,Nat.lt_succ_self,true_and]; exact h

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem q300 {n a r : ℕ} {E : Finset (Fin (n+1))} {k : Option ℕ}
    (h : (q289 k a r E).Nonempty) : 0<a ∧ a≤n+2 ∧ ∀ i∈E,i.val+2≠a := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨q156,obs,_⟩ := (q290 _ _ _ _ _).mp hπ
  have first : q209 a (q36 π) := (q285 _ _).mpr obs.2
  let w := q284 E ⟨π,q156⟩
  have pres := (q217 E w a).mp first
  exact q287.mp ((q129 E w).property.mem_iff.mp (q211 pres))

theorem q301 {n k a r : ℕ} {E : Finset (Fin (n+1))}
    (hk : 0<k) (h : (q289 (some k) a r E).Nonempty) :
    a<n+2-k ∧ k≤n+2 ∧ (if a∈q123 E then n+2-k=a+1 else ∀ i∈E,i.val+2≠n+2-k) := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨q156,obs,_⟩ := (q290 _ _ _ _ _).mp hπ
  obtain ⟨ab,hk',pair⟩ := (q297 _ hk).mp obs
  refine ⟨ab,hk',?_⟩
  let w := q284 E ⟨π,q156⟩
  have pres := (q218 E w a (n+2-k)).mp pair
  split_ifs at pres ⊢ with h
  · exact pres.1
  · exact (q287.mp ((q129 E w).property.mem_iff.mp (q212 pres).2)).2.2

theorem q259 {n a r : ℕ} (E : Finset (Fin (n+1)))
    (forb : ¬∀ i∈E,i.val+2≠a) : (q289 none a r E).card=0 := by
  by_contra nz
  exact forb (q300 (Finset.card_pos.mp (Nat.pos_of_ne_zero nz))).2.2

theorem q260 {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (forb : ¬((∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a))) :
    (q289 (some k) a r E).card=0 := by
  by_contra nz
  have ne := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
  refine forb ⟨(q300 ne).2.2,?_⟩
  have h := (q301 hk ne).2.2
  by_cases active : a∈q123 E
  · simp only [active,if_true] at h
    intro i hi
    omega
  · simp only [active,if_false] at h
    intro i hi
    have miss : i.val+1≠a := fun eq => active (q127.mpr ⟨i,hi,eq.symm⟩)
    simp [miss,h i hi]

end Vincular.Runs
end

section
/-! The answer to FindStat's question and its simultaneous four-statistic refinement.
The upstream definitions and encodings are due to SantaDemolisher. -/
namespace Vincular
theorem q302 : type_of% @OMA.S_mo_290487.main := by
  classical
  apply q186
  intro n k hk a r E
  by_cases valid : q228 n k a
  · cases k with
    | none =>
      obtain ⟨ha,hb⟩ := valid
      change (Runs.q289 none a r E).card =
        (Pins.q249 none a r (E.map (q185 n a).toEmbedding)).card
      by_cases hf : ∀ i∈E, i.val+2≠a
      · rw [Runs.q296 E ha hb hf,q261 E ha hb hf,q197]
      · rw [Runs.q259 E hf,q263 E ha hb hf]
    | some k =>
      have pos : 0<k := by by_contra! h; exact hk (by congr 1; omega)
      obtain ⟨ha,hb⟩ := valid
      change (Runs.q289 (some k) a r E).card =
        (Pins.q249 (some k) a r (E.map (q185 n a).toEmbedding)).card
      by_cases h : (∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a)
      · obtain ⟨hf,ho⟩ := h
        rw [q262 pos E ha hb hf ho]
        by_cases hm : a∈Runs.q123 E
        · obtain ⟨i,hi,he⟩ := Runs.q127.mp hm
          have adj := (ho i hi).mpr he.symm
          rw [if_pos hm,Runs.q299 E pos (by omega) ha (by omega) hf hm,q197]
        · have hs : ∀ i∈E, i.val+2≠n+2-k := by
            intro i hi e
            exact hm (Runs.q127.mpr ⟨i,hi,((ho i hi).mp e).symm⟩)
          rw [if_neg hm,Runs.q298 E pos (by omega) ha hb hf hm hs,q197]
      · rw [Runs.q260 E pos h,q264 pos E ha hb h]
  · exact q231 n k hk a r E valid

end Vincular
end

theorem OMA.solution : type_of% @OMA.S_mo_290487.main := Vincular.q302
