import OMAStatements.S_oeis_a181192
import Mathlib

/-!
# Proof of OEIS A181192

We prove the rational generating function and closed form for OEIS A181192(n), the number of
`n × 5` matrices filled with `0..5n-1` increasing along rows, columns, diagonals, and downwards
antidiagonals.

Method:
1. Biject valid fillings with lattice paths in 5-dimensional column-height space from
   `(0, 0, 0, 0, 0)` to `(n, n, n, n, n)` where adjacent column heights satisfy
   `h (j + 1) ≤ h j ≤ h (j + 1) + 1`.
2. Lift paths to `Fin 5 → ℤ`, where the upper bound `h 0 ≤ n` is the only active constraint and
   transitions are completely translation-invariant.
3. Slice every path by the increments of column `0`, yielding an exact `8 × 8` transfer matrix `M`
   and tail vector `w` such that `(a (m + 1) : ℤ) = (w ᵥ* M ^ m) 0` for all `m : ℕ`.
4. Verify by `decide` that `w ᵥ* (M ^ 3 - 24 • M ^ 2 + 40 • M + 8 • 1) = 0`, giving the
   3-term linear recurrence `a (m + 4) = 24 a (m + 3) - 40 a (m + 2) - 8 a (m + 1)` with initial
   values `a 1 = 1`, `a 2 = 14`, `a 3 = 290`.
5. Deduce both the generating function over `ℚ` and the closed form over `ℝ`.
-/

namespace OMA.A181192Proof

open OMA.S_oeis_a181192
open Matrix

private abbrev ValidFilling (n : ℕ) :=
  {f : Fin n × Fin 5 ≃ Fin (n * 5) // ∀ p q, below p q → f p < f q}

/-! ### Part 1: Bijection between valid fillings and lattice paths in column-height space -/

private def ValidH (n : ℕ) (h : Fin 5 → ℕ) : Prop :=
  (∀ j : Fin 5, h j ≤ n) ∧
  (∀ j : Fin 4, h j.succ ≤ h j.castSucc ∧ h j.castSucc ≤ h j.succ + 1)

private def stepH (h : Fin 5 → ℕ) (j : Fin 5) : Fin 5 → ℕ :=
  Function.update h j (h j + 1)

private def applySteps (h : Fin 5 → ℕ) : List (Fin 5) → (Fin 5 → ℕ)
  | [] => h
  | j :: js => applySteps (stepH h j) js

private def ValidPath (n : ℕ) (h : Fin 5 → ℕ) : List (Fin 5) → Prop
  | [] => ValidH n h
  | j :: js => ValidH n h ∧ ValidPath n (stepH h j) js

private abbrev FullPath (n : ℕ) :=
  {steps : List (Fin 5) // ValidPath n (fun _ => 0) steps ∧ applySteps (fun _ => 0) steps = fun _ => n}

private lemma applySteps_append (h : Fin 5 → ℕ) (l1 l2 : List (Fin 5)) :
    applySteps h (l1 ++ l2) = applySteps (applySteps h l1) l2 := by
  induction l1 generalizing h with
  | nil => rfl
  | cons j js ih => exact ih (stepH h j)

private lemma applySteps_ge (h : Fin 5 → ℕ) (l : List (Fin 5)) (k : Fin 5) :
    h k ≤ applySteps h l k := by
  induction l generalizing h with
  | nil => exact le_rfl
  | cons j js ih =>
    have h1 : h k ≤ stepH h j k := by
      unfold stepH
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    exact h1.trans (ih (stepH h j))

private lemma applySteps_sum (h : Fin 5 → ℕ) (l : List (Fin 5)) :
    ∑ j : Fin 5, applySteps h l j = (∑ j : Fin 5, h j) + l.length := by
  induction l generalizing h with
  | nil => simp [applySteps]
  | cons j js ih =>
    simp only [applySteps, List.length_cons]
    rw [ih (stepH h j)]
    have hsum : ∑ k : Fin 5, stepH h j k = (∑ k : Fin 5, h k) + 1 := by
      unfold stepH
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ h (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase : ∑ x ∈ Finset.univ.erase j, Function.update h j (h j + 1) x =
          ∑ x ∈ Finset.univ.erase j, h x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase]
      omega
    rw [hsum]
    omega

private lemma validPath_append {n : ℕ} {h : Fin 5 → ℕ} {l1 l2 : List (Fin 5)} :
    ValidPath n h (l1 ++ l2) ↔ ValidPath n h l1 ∧ ValidPath n (applySteps h l1) l2 := by
  induction l1 generalizing h with
  | nil =>
    simp only [List.nil_append, ValidPath, applySteps]
    constructor
    · intro h2
      refine ⟨?_, h2⟩
      cases l2 with
      | nil => exact h2
      | cons _ _ => exact h2.1
    · exact And.right
  | cons j js ih =>
    simp only [List.cons_append, ValidPath, applySteps]
    rw [ih]
    tauto

private lemma validPath_take {n : ℕ} {h : Fin 5 → ℕ} {l : List (Fin 5)}
    (hl : ValidPath n h l) (t : ℕ) :
    ValidH n (applySteps h (l.take t)) := by
  have hsplit : l = l.take t ++ l.drop t := (List.take_append_drop t l).symm
  rw [hsplit, validPath_append] at hl
  cases hdrop : l.drop t with
  | nil => rw [hdrop] at hl; exact hl.2
  | cons _ _ => rw [hdrop] at hl; exact hl.2.1

private lemma fullPath_length {n : ℕ} (p : FullPath n) : p.1.length = n * 5 := by
  have h := applySteps_sum (fun _ => 0) p.1
  rw [p.2.2] at h
  simp at h
  omega

private lemma downward_closed_card_iff {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (hdown : ∀ i i' : Fin n, i ≤ i' → P i' → P i) (i : Fin n) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro i' hi'
      simp only [Finset.mem_Iic] at hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdown i' i hi' hi
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hle
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro i' hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      simp only [Finset.mem_Iio]
      by_contra hge
      push Not at hge
      exact hnot (hdown i i' hge hi')
    have hle := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hle
    omega

private lemma filling_col_mono {n : ℕ} (f : ValidFilling n) (j : Fin 5) {i i' : Fin n}
    (h : i ≤ i') : f.1 (i, j) ≤ f.1 (i', j) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, i'.val = i.val + k := Nat.exists_eq_add_of_le h
  induction k generalizing i' with
  | zero =>
    have : i = i' := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ k ih =>
    let mid : Fin n := ⟨i.val + k, by omega⟩
    have hmid : f.1 (i, j) ≤ f.1 (mid, j) := ih (by show i.val ≤ i.val + k; omega) rfl
    have hstep : below (mid, j) (i', j) := Or.inr (Or.inl ⟨by dsimp [mid]; omega, rfl⟩)
    exact hmid.trans (le_of_lt (f.2 _ _ hstep))

private noncomputable def colH {n : ℕ} (f : ValidFilling n) (t : ℕ) (j : Fin 5) : ℕ :=
  open Classical in (Finset.univ.filter fun i : Fin n => (f.1 (i, j)).val < t).card

private lemma lt_colH_iff {n : ℕ} (f : ValidFilling n) (t : ℕ) (i : Fin n) (j : Fin 5) :
    (f.1 (i, j)).val < t ↔ i.val < colH f t j := by
  classical
  unfold colH
  exact downward_closed_card_iff (fun i : Fin n => (f.1 (i, j)).val < t)
    (fun i1 i2 hle hlt => lt_of_le_of_lt (filling_col_mono f j hle) hlt) i

private lemma colH_validH {n : ℕ} (f : ValidFilling n) (t : ℕ) : ValidH n (colH f t) := by
  classical
  refine ⟨fun j => ?_, fun j => ⟨?_, ?_⟩⟩
  · unfold colH
    calc (Finset.univ.filter fun i : Fin n => (f.1 (i, j)).val < t).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Fintype.card_fin n
  · unfold colH
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hb : below (i, j.castSucc) (i, j.succ) := Or.inl ⟨rfl, by simp⟩
    exact lt_trans (f.2 _ _ hb) hi
  · by_contra hgt
    push Not at hgt
    have hle : colH f t j.castSucc ≤ n := by
      unfold colH
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := Fintype.card_fin n
    let i : Fin n := ⟨colH f t j.succ, by omega⟩
    let i' : Fin n := ⟨colH f t j.succ + 1, by omega⟩
    have hi' : (f.1 (i', j.castSucc)).val < t := by
      rw [lt_colH_iff]; show colH f t j.succ + 1 < colH f t j.castSucc; omega
    have hb : below (i, j.succ) (i', j.castSucc) :=
      Or.inr (Or.inr (Or.inr ⟨by simp [i, i'], by simp⟩))
    have hi : (f.1 (i, j.succ)).val < t := lt_trans (f.2 _ _ hb) hi'
    rw [lt_colH_iff] at hi
    exact lt_irrefl _ hi

private lemma colH_zero {n : ℕ} (f : ValidFilling n) : colH f 0 = fun _ => 0 := by
  classical
  ext j; simp [colH]

private lemma colH_end {n : ℕ} (f : ValidFilling n) : colH f (n * 5) = fun _ => n := by
  classical
  ext j
  unfold colH
  have : (Finset.univ.filter fun i : Fin n => (f.1 (i, j)).val < n * 5) = Finset.univ := by
    ext i; simp
  rw [this, Finset.card_univ, Fintype.card_fin]

private lemma colH_succ {n : ℕ} (f : ValidFilling n) (t : Fin (n * 5)) :
    colH f (t.val + 1) = stepH (colH f t.val) (f.1.symm t).2 := by
  classical
  let p := f.1.symm t
  have hfp : f.1 p = t := f.1.apply_symm_apply t
  ext j
  unfold stepH colH
  by_cases hj : j = p.2
  · subst hj
    rw [Function.update_self]
    have hset : (Finset.univ.filter fun i : Fin n => (f.1 (i, p.2)).val < t.val + 1) =
        insert p.1 (Finset.univ.filter fun i : Fin n => (f.1 (i, p.2)).val < t.val) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr h
        · left
          have hfeq : f.1 (i, p.2) = f.1 p := by
            rw [hfp]; exact Fin.ext h
          exact congrArg Prod.fst (f.1.injective hfeq)
      · rintro (rfl | h)
        · rw [show (p.1, p.2) = p from rfl, hfp]; omega
        · omega
    rw [hset, Finset.card_insert_of_notMem]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [show (p.1, p.2) = p from rfl, hfp]
  · rw [Function.update_of_ne hj]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact h
      · exfalso
        have hfeq : f.1 (i, j) = f.1 p := by rw [hfp]; exact Fin.ext h
        exact hj (congrArg Prod.snd (f.1.injective hfeq))
    · intro h; omega

private lemma symm_fst_eq_colH {n : ℕ} (f : ValidFilling n) (t : Fin (n * 5)) :
    (f.1.symm t).1.val = colH f t.val (f.1.symm t).2 := by
  have hfp : f.1 (f.1.symm t) = t := f.1.apply_symm_apply t
  have h1 : ¬ (f.1.symm t).1.val < colH f t.val (f.1.symm t).2 := by
    rw [← lt_colH_iff, Prod.mk.eta, hfp]
    exact lt_irrefl _
  have h2 : (f.1.symm t).1.val < colH f (t.val + 1) (f.1.symm t).2 := by
    rw [← lt_colH_iff, Prod.mk.eta, hfp]
    omega
  rw [colH_succ, stepH, Function.update_self] at h2
  omega

private noncomputable def fillingToPath {n : ℕ} (f : ValidFilling n) : FullPath n := by
  let steps : List (Fin 5) := List.ofFn fun t : Fin (n * 5) => (f.1.symm t).2
  have htake : ∀ t (ht : t ≤ n * 5), applySteps (fun _ => 0) (steps.take t) = colH f t := by
    intro t
    induction t with
    | zero => intro _; simp [applySteps, colH_zero]
    | succ t ih =>
      intro ht
      have hlen : t < steps.length := by simp [steps]; omega
      rw [List.take_succ_eq_append_getElem hlen, applySteps_append, ih (by omega)]
      simp only [applySteps, steps, List.getElem_ofFn]
      exact (colH_succ f ⟨t, ht⟩).symm
  have hvalid : ∀ t (ht : t ≤ n * 5), ValidPath n (colH f t) (steps.drop t) := by
    intro t ht
    obtain ⟨k, hk⟩ : ∃ k, n * 5 - t = k := ⟨_, rfl⟩
    induction k generalizing t with
    | zero =>
      have hge : steps.length ≤ t := by simp [steps]; omega
      rw [List.drop_eq_nil_of_le hge]
      exact colH_validH f t
    | succ k ih =>
      have hlt : t < steps.length := by simp [steps]; omega
      rw [List.drop_eq_getElem_cons hlt]
      refine ⟨colH_validH f t, ?_⟩
      simp only [steps, List.getElem_ofFn]
      rw [← colH_succ f ⟨t, by omega⟩]
      exact ih (t + 1) (by omega) (by omega)
  refine ⟨steps, ?_, ?_⟩
  · have h0 := hvalid 0 (Nat.zero_le _)
    rw [List.drop_zero, colH_zero] at h0
    exact h0
  · have hend := htake (n * 5) le_rfl
    have hlen : steps.length = n * 5 := by simp [steps]
    rw [← hlen, List.take_length] at hend
    rw [hend, hlen, colH_end]

private noncomputable def pathToFilling {n : ℕ} (p : FullPath n) : ValidFilling n := by
  have hlen : p.1.length = n * 5 := fullPath_length p
  let g : Fin (n * 5) → Fin n × Fin 5 := fun t =>
    let j := p.1[t.val]'(by omega)
    let h := applySteps (fun _ => 0) (p.1.take t.val)
    have hlt : h j < n := by
      have hv := validPath_take p.2.1 (t.val + 1)
      have hstep : applySteps (fun _ => 0) (p.1.take (t.val + 1)) = stepH h j := by
        rw [List.take_succ_eq_append_getElem (by omega), applySteps_append]
        rfl
      have hle := hv.1 j
      rw [hstep, stepH, Function.update_self] at hle
      omega
    (⟨h j, hlt⟩, j)
  have hinj : Function.Injective g := by
    intro t1 t2 heq
    by_contra hne
    wlog hlt : t1.val < t2.val generalizing t1 t2
    · exact this heq.symm (Ne.symm hne) (by omega)
    have hj : (p.1[t1.val]'(by omega)) = (p.1[t2.val]'(by omega)) := congrArg Prod.snd heq
    have hi : applySteps (fun _ => 0) (p.1.take t1.val) (p.1[t1.val]'(by omega)) =
        applySteps (fun _ => 0) (p.1.take t2.val) (p.1[t2.val]'(by omega)) :=
      congrArg (fun x => x.1.val) heq
    rw [← hj] at hi
    have hsplit : p.1.take t2.val = p.1.take (t1.val + 1) ++ (p.1.take t2.val).drop (t1.val + 1) := by
      conv_lhs => rw [← List.take_append_drop (t1.val + 1) (p.1.take t2.val)]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hge : applySteps (fun _ => 0) (p.1.take (t1.val + 1)) (p.1[t1.val]'(by omega)) ≤
        applySteps (fun _ => 0) (p.1.take t2.val) (p.1[t1.val]'(by omega)) := by
      rw [hsplit, applySteps_append]
      exact applySteps_ge _ _ _
    have hstep : applySteps (fun _ => 0) (p.1.take (t1.val + 1)) (p.1[t1.val]'(by omega)) =
        applySteps (fun _ => 0) (p.1.take t1.val) (p.1[t1.val]'(by omega)) + 1 := by
      rw [List.take_succ_eq_append_getElem (by omega), applySteps_append]
      simp [applySteps, stepH]
    omega
  have hbij : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  let e : Fin n × Fin 5 ≃ Fin (n * 5) := (Equiv.ofBijective g hbij).symm
  refine ⟨e, ?_⟩
  intro x y hb
  let t1 := e x
  let t2 := e y
  have hg1 : g t1 = x := (Equiv.ofBijective g hbij).apply_symm_apply x
  have hg2 : g t2 = y := (Equiv.ofBijective g hbij).apply_symm_apply y
  show t1 < t2
  by_contra hge
  push Not at hge
  have hne : t1 ≠ t2 := by
    intro heq
    have hxy : x = y := by rw [← hg1, ← hg2, heq]
    subst hxy
    rcases hb with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hlt : t2.val < t1.val := by
    have : t2 ≠ t1 := Ne.symm hne
    have : t2.val ≠ t1.val := fun h => this (Fin.ext h)
    have : t2.val ≤ t1.val := hge
    omega
  let h := applySteps (fun _ => 0) (p.1.take t1.val)
  have hv : ValidH n h := validPath_take p.2.1 t1.val
  have hx1 : h x.2 = x.1.val := by
    have := congrArg (fun z => z.1.val) hg1
    have hxj := congrArg Prod.snd hg1
    dsimp [g] at this hxj
    rw [← hxj]; exact this
  have hy1 : y.1.val + 1 ≤ h y.2 := by
    have hsplit : p.1.take t1.val = p.1.take (t2.val + 1) ++ (p.1.take t1.val).drop (t2.val + 1) := by
      conv_lhs => rw [← List.take_append_drop (t2.val + 1) (p.1.take t1.val)]
      rw [List.take_take, Nat.min_eq_left (by omega)]
    have hge2 : applySteps (fun _ => 0) (p.1.take (t2.val + 1)) y.2 ≤ h y.2 := by
      dsimp [h]; rw [hsplit, applySteps_append]; exact applySteps_ge _ _ _
    have hyj : (p.1[t2.val]'(by omega)) = y.2 := congrArg Prod.snd hg2
    have hyi : applySteps (fun _ => 0) (p.1.take t2.val) y.2 = y.1.val := by
      have := congrArg (fun z => z.1.val) hg2
      dsimp [g] at this
      rw [hyj] at this; exact this
    have hstep : applySteps (fun _ => 0) (p.1.take (t2.val + 1)) y.2 = y.1.val + 1 := by
      rw [List.take_succ_eq_append_getElem (by omega), applySteps_append]
      simp [applySteps, stepH, hyj, hyi]
    omega
  rcases hb with ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩ | ⟨hrow, hcol⟩
  · let j : Fin 4 := ⟨x.2.val, by omega⟩
    have hj1 : j.castSucc = x.2 := Fin.ext rfl
    have hj2 : j.succ = y.2 := Fin.ext (by simp [j, hcol])
    have := (hv.2 j).1
    rw [hj1, hj2] at this
    omega
  · have : x.2 = y.2 := Fin.ext hcol.symm
    rw [this] at hx1; omega
  · let j : Fin 4 := ⟨x.2.val, by omega⟩
    have hj1 : j.castSucc = x.2 := Fin.ext rfl
    have hj2 : j.succ = y.2 := Fin.ext (by simp [j, hcol])
    have := (hv.2 j).1
    rw [hj1, hj2] at this
    omega
  · let j : Fin 4 := ⟨y.2.val, by omega⟩
    have hj1 : j.castSucc = y.2 := Fin.ext rfl
    have hj2 : j.succ = x.2 := Fin.ext (by simp [j, hcol])
    have := (hv.2 j).2
    rw [hj1, hj2] at this
    omega

private noncomputable def fillingEquivFullPath (n : ℕ) : ValidFilling n ≃ FullPath n where
  toFun := fillingToPath
  invFun := pathToFilling
  left_inv f := by
    apply Subtype.ext
    apply Equiv.symm_bijective.injective
    ext t : 1
    dsimp [pathToFilling, fillingToPath]
    apply Prod.ext
    · apply Fin.ext
      simp only [List.getElem_ofFn]
      have htake : applySteps (fun _ => 0)
          ((List.ofFn fun t : Fin (n * 5) => (f.1.symm t).2).take t.val) = colH f t.val := by
        have h : ∀ k (hk : k ≤ n * 5),
            applySteps (fun _ => 0)
              ((List.ofFn fun t : Fin (n * 5) => (f.1.symm t).2).take k) = colH f k := by
          intro k
          induction k with
          | zero => intro _; simp [applySteps, colH_zero]
          | succ k ih =>
            intro hk
            rw [List.take_succ_eq_append_getElem (by simp; omega), applySteps_append, ih (by omega)]
            simp only [applySteps, List.getElem_ofFn]
            exact (colH_succ f ⟨k, hk⟩).symm
        exact h t.val (le_of_lt t.isLt)
      rw [htake]
      exact (symm_fst_eq_colH f t).symm
    · simp
  right_inv p := by
    apply Subtype.ext
    have hlen : p.1.length = n * 5 := fullPath_length p
    apply List.ext_getElem
    · simp [fillingToPath, hlen]
    · intro t ht1 ht2
      simp [fillingToPath, pathToFilling]

/-! ### Part 2: Integer-coordinate paths and translation invariance -/

private def ValidRelZ (h : Fin 5 → ℤ) : Prop :=
  ∀ j : Fin 4, h j.succ ≤ h j.castSucc ∧ h j.castSucc ≤ h j.succ + 1

private def stepZ (h : Fin 5 → ℤ) (j : Fin 5) : Fin 5 → ℤ :=
  Function.update h j (h j + 1)

private def applyStepsZ (h : Fin 5 → ℤ) : List (Fin 5) → (Fin 5 → ℤ)
  | [] => h
  | j :: js => applyStepsZ (stepZ h j) js

private def ValidPathZ (n : ℤ) (h : Fin 5 → ℤ) : List (Fin 5) → Prop
  | [] => h 0 ≤ n ∧ ValidRelZ h
  | j :: js => h 0 ≤ n ∧ ValidRelZ h ∧ ValidPathZ n (stepZ h j) js

private lemma applyStepsZ_append (h : Fin 5 → ℤ) (l1 l2 : List (Fin 5)) :
    applyStepsZ h (l1 ++ l2) = applyStepsZ (applyStepsZ h l1) l2 := by
  induction l1 generalizing h with
  | nil => rfl
  | cons j js ih => exact ih (stepZ h j)

private lemma applyStepsZ_ge (h : Fin 5 → ℤ) (l : List (Fin 5)) (k : Fin 5) :
    h k ≤ applyStepsZ h l k := by
  induction l generalizing h with
  | nil => exact le_rfl
  | cons j js ih =>
    have h1 : h k ≤ stepZ h j k := by
      unfold stepZ
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    exact h1.trans (ih (stepZ h j))

private lemma applyStepsZ_sum (h : Fin 5 → ℤ) (l : List (Fin 5)) :
    ∑ j : Fin 5, applyStepsZ h l j = (∑ j : Fin 5, h j) + l.length := by
  induction l generalizing h with
  | nil => simp [applyStepsZ]
  | cons j js ih =>
    simp only [applyStepsZ, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih (stepZ h j)]
    have hsum : ∑ k : Fin 5, stepZ h j k = (∑ k : Fin 5, h k) + 1 := by
      unfold stepZ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ h (Finset.mem_univ j)]
      simp only [Function.update_self]
      have herase : ∑ x ∈ Finset.univ.erase j, Function.update h j (h j + 1) x =
          ∑ x ∈ Finset.univ.erase j, h x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
      rw [herase]
      omega
    rw [hsum]
    omega

private lemma applyStepsZ_of_not_mem (h : Fin 5 → ℤ) (l : List (Fin 5)) {k : Fin 5} (hk : k ∉ l) :
    applyStepsZ h l k = h k := by
  induction l generalizing h with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at hk
    rw [applyStepsZ, ih (stepZ h j) hk.2, stepZ, Function.update_of_ne hk.1]

private lemma validRelZ_shift (h : Fin 5 → ℤ) (c : ℤ) :
    ValidRelZ (fun j => h j + c) ↔ ValidRelZ h := by
  constructor <;> intro hv j <;> have := hv j <;> dsimp only at this ⊢ <;> omega

private lemma stepZ_shift (h : Fin 5 → ℤ) (c : ℤ) (j : Fin 5) :
    stepZ (fun k => h k + c) j = fun k => stepZ h j k + c := by
  ext k
  unfold stepZ
  by_cases hkj : k = j
  · subst hkj; simp; omega
  · simp [hkj]

private lemma applyStepsZ_shift (h : Fin 5 → ℤ) (c : ℤ) (l : List (Fin 5)) :
    applyStepsZ (fun k => h k + c) l = fun k => applyStepsZ h l k + c := by
  induction l generalizing h with
  | nil => rfl
  | cons j js ih =>
    simp only [applyStepsZ, stepZ_shift, ih]

private lemma validPathZ_shift (n c : ℤ) (h : Fin 5 → ℤ) (l : List (Fin 5)) :
    ValidPathZ (n + c) (fun k => h k + c) l ↔ ValidPathZ n h l := by
  induction l generalizing h with
  | nil =>
    simp only [ValidPathZ, validRelZ_shift]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  | cons j js ih =>
    simp only [ValidPathZ, validRelZ_shift, stepZ_shift, ih]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by omega, h2, h3⟩

private lemma validPathZ_append {n : ℤ} {h : Fin 5 → ℤ} {l1 l2 : List (Fin 5)} :
    ValidPathZ n h (l1 ++ l2) ↔ ValidPathZ n h l1 ∧ ValidPathZ n (applyStepsZ h l1) l2 := by
  induction l1 generalizing h with
  | nil =>
    simp only [List.nil_append, ValidPathZ, applyStepsZ]
    constructor
    · intro h2
      cases l2 with
      | nil => exact ⟨h2, h2⟩
      | cons _ _ => exact ⟨⟨h2.1, h2.2.1⟩, h2⟩
    · exact And.right
  | cons j js ih =>
    simp only [List.cons_append, ValidPathZ, applyStepsZ]
    rw [ih]
    tauto

private lemma validPathZ_bound_of_not_mem_zero {n1 n2 : ℤ} {h : Fin 5 → ℤ} {l : List (Fin 5)}
    (h0 : (0 : Fin 5) ∉ l) (hbound : h 0 ≤ n1) (hv : ValidPathZ n2 h l) :
    ValidPathZ n1 h l := by
  induction l generalizing h with
  | nil => exact ⟨hbound, hv.2⟩
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at h0
    refine ⟨hbound, hv.2.1, ih h0.2 ?_ hv.2.2⟩
    rw [stepZ, Function.update_of_ne h0.1]
    exact hbound

private lemma validPathZ_not_mem_zero_of_zero {h : Fin 5 → ℤ} {l : List (Fin 5)}
    (h0 : h 0 = 0) (hv : ValidPathZ 0 h l) : (0 : Fin 5) ∉ l := by
  induction l generalizing h with
  | nil => simp
  | cons j js ih =>
    simp only [List.mem_cons, not_or]
    have hne : j ≠ 0 := by
      rintro rfl
      have hv2 := hv.2.2
      have h1 : stepZ h 0 0 ≤ 0 := by
        cases js with
        | nil => exact hv2.1
        | cons _ _ => exact hv2.1
      simp [stepZ, h0] at h1
    refine ⟨Ne.symm hne, ih ?_ hv.2.2⟩
    unfold stepZ
    rw [Function.update_of_ne (Ne.symm hne)]
    exact h0

private lemma validH_iff_validRelZ (n : ℕ) (h : Fin 5 → ℕ) :
    ((h 0 : ℤ) ≤ (n : ℤ) ∧ ValidRelZ (fun j => (h j : ℤ))) ↔ ValidH n h := by
  constructor
  · rintro ⟨h0, hrel⟩
    have h0' : h 0 ≤ n := Int.ofNat_le.mp h0
    have hr : ∀ j : Fin 4, h j.succ ≤ h j.castSucc ∧ h j.castSucc ≤ h j.succ + 1 := by
      intro j; have := hrel j; dsimp only at this; omega
    refine ⟨fun j => ?_, hr⟩
    fin_cases j
    · exact h0'
    · exact (hr 0).1.trans h0'
    · exact (hr 1).1.trans ((hr 0).1.trans h0')
    · exact (hr 2).1.trans ((hr 1).1.trans ((hr 0).1.trans h0'))
    · exact (hr 3).1.trans ((hr 2).1.trans ((hr 1).1.trans ((hr 0).1.trans h0')))
  · intro hv
    exact ⟨Int.ofNat_le.mpr (hv.1 0), fun j => by have := hv.2 j; dsimp only; omega⟩

private lemma validPathZ_iff_validPath (n : ℕ) (h : Fin 5 → ℕ) (l : List (Fin 5)) :
    ValidPathZ (n : ℤ) (fun j => (h j : ℤ)) l ↔ ValidPath n h l := by
  induction l generalizing h with
  | nil => exact validH_iff_validRelZ n h
  | cons j js ih =>
    simp only [ValidPathZ, ValidPath]
    have hstep : stepZ (fun k => (h k : ℤ)) j = fun k => (stepH h j k : ℤ) := by
      ext k; unfold stepZ stepH
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    rw [hstep, ih (stepH h j)]
    have hv := validH_iff_validRelZ n h
    tauto

private lemma applyStepsZ_ofNat (h : Fin 5 → ℕ) (l : List (Fin 5)) :
    applyStepsZ (fun k => (h k : ℤ)) l = fun k => (applySteps h l k : ℤ) := by
  induction l generalizing h with
  | nil => rfl
  | cons j js ih =>
    have hstep : stepZ (fun k => (h k : ℤ)) j = fun k => (stepH h j k : ℤ) := by
      ext k; unfold stepZ stepH
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    simp only [applyStepsZ, applySteps, hstep, ih]

/-! ### Part 3: States, slicing by increments of column 0, and transfer matrix -/

private def stateZ (k : ℤ) (s : Fin 8) : Fin 5 → ℤ :=
  let b1 : ℤ := (s.val / 4 : ℕ)
  let b2 : ℤ := ((s.val / 2) % 2 : ℕ)
  let b3 : ℤ := (s.val % 2 : ℕ)
  ![k, k - 1, k - 1 - b1, k - 1 - b1 - b2, k - 1 - b1 - b2 - b3]

private def preStateZ (s : Fin 8) : Fin 5 → ℤ :=
  let b1 : ℤ := (s.val / 4 : ℕ)
  let b2 : ℤ := ((s.val / 2) % 2 : ℕ)
  let b3 : ℤ := (s.val % 2 : ℕ)
  ![0, 0, -b1, -b1 - b2, -b1 - b2 - b3]

private lemma stateZ_shift (k : ℤ) (s : Fin 8) :
    stateZ k s = fun j => stateZ 0 s j + k := by
  ext j; fin_cases j <;> simp [stateZ] <;> ring

private lemma stepZ_preStateZ (s : Fin 8) : stepZ (preStateZ s) 0 = stateZ 1 s := by
  ext j; fin_cases j <;> simp [stepZ, preStateZ, stateZ]

private lemma preStateZ_injective : Function.Injective preStateZ := by
  intro s1 s2 heq
  have h2 := congrFun heq 2
  have h3 := congrFun heq 3
  have h4 := congrFun heq 4
  simp only [preStateZ, Matrix.cons_val] at h2 h3 h4
  apply Fin.ext
  omega

private def preStateOf (h : Fin 5 → ℤ) : Fin 8 :=
  ⟨(4 * (h 1 - h 2).toNat + 2 * (h 2 - h 3).toNat + (h 3 - h 4).toNat) % 8, Nat.mod_lt _ (by decide)⟩

private lemma preStateZ_preStateOf {h : Fin 5 → ℤ} (h0 : h 0 = 0) (h1 : h 1 = 0) (hv : ValidRelZ h) :
    h = preStateZ (preStateOf h) := by
  have r1 : h 2 ≤ h 1 ∧ h 1 ≤ h 2 + 1 := hv 1
  have r2 : h 3 ≤ h 2 ∧ h 2 ≤ h 3 + 1 := hv 2
  have r3 : h 4 ≤ h 3 ∧ h 3 ≤ h 4 + 1 := hv 3
  set b1 : ℕ := (h 1 - h 2).toNat
  set b2 : ℕ := (h 2 - h 3).toNat
  set b3 : ℕ := (h 3 - h 4).toNat
  have hb1 : b1 ≤ 1 := by omega
  have hb2 : b2 ≤ 1 := by omega
  have hb3 : b3 ≤ 1 := by omega
  have hval : (preStateOf h).val = 4 * b1 + 2 * b2 + b3 := by
    simp only [preStateOf, b1, b2, b3]
    exact Nat.mod_eq_of_lt (by omega)
  have hd1 : (preStateOf h).val / 4 = b1 := by rw [hval]; omega
  have hd2 : (preStateOf h).val / 2 % 2 = b2 := by rw [hval]; omega
  have hd3 : (preStateOf h).val % 2 = b3 := by rw [hval]; omega
  ext j
  fin_cases j <;> simp [preStateZ, hd1, hd2, hd3] <;> omega

private abbrev PathsFrom (m : ℕ) (s : Fin 8) :=
  {l : List (Fin 5) // ValidPathZ (m : ℤ) (stateZ 0 s) l ∧
    applyStepsZ (stateZ 0 s) l = fun _ => (m : ℤ)}

private abbrev Seg (h hEnd : Fin 5 → ℤ) :=
  {l : List (Fin 5) // (0 : Fin 5) ∉ l ∧ ValidPathZ 0 h l ∧ applyStepsZ h l = hEnd}

private lemma finite_pathsFrom (m : ℕ) (s : Fin 8) : Finite (PathsFrom m s) := by
  let L : ℕ := (∑ j : Fin 5, ((m : ℤ) - stateZ 0 s j)).toNat
  have hlen : ∀ p : PathsFrom m s, p.1.length = L := by
    intro p
    have hsum := applyStepsZ_sum (stateZ 0 s) p.1
    rw [p.2.2] at hsum
    have hsub : (p.1.length : ℤ) = ∑ j : Fin 5, ((m : ℤ) - stateZ 0 s j) := by
      rw [Finset.sum_sub_distrib]; linarith
    dsimp [L]; omega
  apply Finite.of_injective (fun p : PathsFrom m s => fun i : Fin L => p.1[i.val]'(by rw [hlen p]; exact i.isLt))
  intro p1 p2 heq
  apply Subtype.ext
  apply List.ext_getElem (by rw [hlen p1, hlen p2])
  intro i hi1 hi2
  exact congrFun heq ⟨i, by rw [← hlen p1]; exact hi1⟩

private lemma finite_seg (h hEnd : Fin 5 → ℤ) : Finite (Seg h hEnd) := by
  let L : ℕ := (∑ j : Fin 5, (hEnd j - h j)).toNat
  have hlen : ∀ p : Seg h hEnd, p.1.length = L := by
    intro p
    have hsum := applyStepsZ_sum h p.1
    rw [p.2.2.2] at hsum
    have hsub : (p.1.length : ℤ) = ∑ j : Fin 5, (hEnd j - h j) := by
      rw [Finset.sum_sub_distrib]; linarith
    dsimp [L]; omega
  apply Finite.of_injective (fun p : Seg h hEnd => fun i : Fin L => p.1[i.val]'(by rw [hlen p]; exact i.isLt))
  intro p1 p2 heq
  apply Subtype.ext
  apply List.ext_getElem (by rw [hlen p1, hlen p2])
  intro i hi1 hi2
  exact congrFun heq ⟨i, by rw [← hlen p1]; exact hi1⟩

private lemma fullPath_head_zero {m : ℕ} (p : FullPath (m + 1)) :
    ∃ rest : List (Fin 5), p.1 = 0 :: rest := by
  have hvpZ : ValidPathZ ((m + 1 : ℕ) : ℤ) (fun _ => 0) p.1 :=
    (validPathZ_iff_validPath (m + 1) (fun _ => 0) p.1).mpr p.2.1
  have hapZ : applyStepsZ (fun _ => 0) p.1 = fun _ => ((m + 1 : ℕ) : ℤ) := by
    have := applyStepsZ_ofNat (fun _ => 0) p.1
    rw [p.2.2] at this; exact this
  obtain ⟨l, _, _⟩ := p
  cases l with
  | nil =>
    rw [applyStepsZ] at hapZ
    have := congrFun hapZ 0
    simp at this
    omega
  | cons j js =>
    have hj0 : j = 0 := by
      by_contra hne
      have hv2 := hvpZ.2.2
      have hv1 : ValidRelZ (stepZ (fun _ => 0) j) := by
        cases js with
        | nil => exact hv2.2
        | cons _ _ => exact hv2.2.1
      let k : Fin 4 := ⟨j.val - 1, by omega⟩
      have hk1 : k.succ = j := Fin.ext (by simp [k]; omega)
      have hk2 : k.castSucc ≠ j := by intro heq; have := congrArg Fin.val heq; simp [k] at this; omega
      have := (hv1 k).1
      rw [hk1, stepZ, Function.update_self, Function.update_of_ne hk2] at this
      omega
    subst hj0
    exact ⟨js, rfl⟩

private def fullPathEquivPathsFrom (m : ℕ) : FullPath (m + 1) ≃ PathsFrom m 0 where
  toFun p :=
    let rest := p.1.tail
    have hcons : p.1 = 0 :: rest := by
      obtain ⟨r, hr⟩ := fullPath_head_zero p
      simp [rest, hr]
    have hvpZ : ValidPathZ ((m + 1 : ℕ) : ℤ) (fun _ => 0) (0 :: rest) :=
      hcons ▸ (validPathZ_iff_validPath (m + 1) (fun _ => 0) p.1).mpr p.2.1
    have hapZ : applyStepsZ (fun _ => 0) (0 :: rest) = fun _ => ((m + 1 : ℕ) : ℤ) := by
      have := applyStepsZ_ofNat (fun _ => 0) p.1
      rw [p.2.2, hcons] at this; exact this
    have hs0 : stepZ (fun _ => (0 : ℤ)) 0 = fun k => stateZ 0 0 k + 1 := by
      ext k; fin_cases k <;> simp [stepZ, stateZ]
    ⟨rest,
     by
       have hv2 := hvpZ.2.2
       rw [hs0, Nat.cast_add, Nat.cast_one, validPathZ_shift] at hv2
       exact hv2,
     by
       rw [applyStepsZ, hs0, applyStepsZ_shift] at hapZ
       ext k
       have := congrFun hapZ k
       simp only [Nat.cast_add, Nat.cast_one] at this
       omega⟩
  invFun p :=
    have hs0 : stepZ (fun _ => (0 : ℤ)) 0 = fun k => stateZ 0 0 k + 1 := by
      ext k; fin_cases k <;> simp [stepZ, stateZ]
    have hvpZ : ValidPathZ ((m + 1 : ℕ) : ℤ) (fun _ => 0) (0 :: p.1) := by
      refine ⟨by dsimp; omega, fun j => by simp, ?_⟩
      rw [hs0, Nat.cast_add, Nat.cast_one, validPathZ_shift]
      exact p.2.1
    have hapZ : applyStepsZ (fun _ => 0) (0 :: p.1) = fun _ => ((m + 1 : ℕ) : ℤ) := by
      rw [applyStepsZ, hs0, applyStepsZ_shift, p.2.2]
      ext k; simp
    ⟨0 :: p.1,
     (validPathZ_iff_validPath (m + 1) (fun _ => 0) (0 :: p.1)).mp hvpZ,
     by
       ext k
       have h1 : applyStepsZ (fun _ => (0 : ℤ)) (0 :: p.1) k = (applySteps (fun _ => 0) (0 :: p.1) k : ℤ) :=
         congrFun (applyStepsZ_ofNat (fun _ => 0) (0 :: p.1)) k
       rw [hapZ] at h1
       exact Int.ofNat.inj h1.symm⟩
  left_inv p := by
    apply Subtype.ext
    obtain ⟨r, hr⟩ := fullPath_head_zero p
    simp [hr]
  right_inv p := by
    apply Subtype.ext
    simp

private def pathsFromZeroEquivSeg (s : Fin 8) :
    PathsFrom 0 s ≃ Seg (stateZ 0 s) (fun _ => 0) where
  toFun p := ⟨p.1, validPathZ_not_mem_zero_of_zero (by simp [stateZ]) p.2.1, p.2.1, p.2.2⟩
  invFun p := ⟨p.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma list_split_first_zero : ∀ l : List (Fin 5), (0 : Fin 5) ∈ l →
    ∃ seg rest : List (Fin 5), (0 : Fin 5) ∉ seg ∧ l = seg ++ (0 : Fin 5) :: rest
  | [], h => by simp at h
  | j :: js, h => by
    by_cases hj : j = 0
    · subst hj; exact ⟨[], js, by simp, rfl⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · exact absurd rfl hj
      · obtain ⟨seg, rest, hnot, heq⟩ := list_split_first_zero js hmem
        exact ⟨j :: seg, rest, by simp [Ne.symm hj, hnot], by simp [heq]⟩

private lemma list_split_first_zero_unique {seg1 seg2 rest1 rest2 : List (Fin 5)}
    (h1 : (0 : Fin 5) ∉ seg1) (h2 : (0 : Fin 5) ∉ seg2)
    (heq : seg1 ++ (0 : Fin 5) :: rest1 = seg2 ++ (0 : Fin 5) :: rest2) :
    seg1 = seg2 ∧ rest1 = rest2 := by
  induction seg1 generalizing seg2 with
  | nil =>
    cases seg2 with
    | nil => simp at heq; exact ⟨rfl, heq⟩
    | cons b bs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exfalso; exact h2 (heq.1 ▸ List.mem_cons_self)
  | cons a as ih =>
    cases seg2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exfalso; exact h1 (heq.1.symm ▸ List.mem_cons_self)
    | cons b bs =>
      simp only [List.cons_append, List.cons.injEq] at heq
      simp only [List.mem_cons, not_or] at h1 h2
      obtain ⟨rfl, rfl⟩ := ih h1.2 h2.2 heq.2
      exact ⟨by rw [heq.1], rfl⟩

private noncomputable def pathsFromSuccEquiv (m : ℕ) (s : Fin 8) :
    PathsFrom (m + 1) s ≃ Σ s' : Fin 8, Seg (stateZ 0 s) (preStateZ s') × PathsFrom m s' := by
  classical
  refine
    { toFun := fun p => ?_
      invFun := fun ⟨s', seg, rest⟩ => ?_
      left_inv := fun p => ?_
      right_inv := fun ⟨s', seg, rest⟩ => ?_ }
  · have hmem : (0 : Fin 5) ∈ p.1 := by
      by_contra hnot
      have h0 := applyStepsZ_of_not_mem (stateZ 0 s) p.1 hnot
      rw [p.2.2] at h0
      simp [stateZ] at h0
      omega
    have hsplit := list_split_first_zero p.1 hmem
    let seg := hsplit.choose
    let rest := hsplit.choose_spec.choose
    have hnot : (0 : Fin 5) ∉ seg := hsplit.choose_spec.choose_spec.1
    have heq : p.1 = seg ++ (0 : Fin 5) :: rest := hsplit.choose_spec.choose_spec.2
    have hvp := p.2.1
    have hap := p.2.2
    rw [heq, validPathZ_append] at hvp
    rw [heq, applyStepsZ_append] at hap
    let hMid := applyStepsZ (stateZ 0 s) seg
    have hMid0 : hMid 0 = 0 := by
      dsimp [hMid]
      rw [applyStepsZ_of_not_mem _ _ hnot]
      simp [stateZ]
    have hMidRel : ValidRelZ hMid := hvp.2.2.1
    have hAfterRel : ValidRelZ (stepZ hMid 0) := by
      have hv3 : ValidPathZ ((m + 1 : ℕ) : ℤ) (stepZ hMid 0) rest := hvp.2.2.2
      generalize rest = r at hv3
      cases r with
      | nil => exact hv3.2
      | cons _ _ => exact hv3.2.1
    have hMid1 : hMid 1 = 0 := by
      have ha := (hMidRel 0).1
      have hb := (hAfterRel 0).2
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, stepZ, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 5) ≠ 0), hMid0] at ha hb
      omega
    let s' := preStateOf hMid
    have hs' : hMid = preStateZ s' := preStateZ_preStateOf hMid0 hMid1 hMidRel
    have hsegV : ValidPathZ 0 (stateZ 0 s) seg :=
      validPathZ_bound_of_not_mem_zero hnot (by simp [stateZ]) hvp.1
    have hrestV : ValidPathZ (m : ℤ) (stateZ 0 s') rest := by
      have hv2 := hvp.2.2.2
      change ValidPathZ ((m + 1 : ℕ) : ℤ) (stepZ hMid 0) rest at hv2
      rw [hs', stepZ_preStateZ, stateZ_shift, Nat.cast_add, Nat.cast_one, validPathZ_shift] at hv2
      exact hv2
    have hrestA : applyStepsZ (stateZ 0 s') rest = fun _ => (m : ℤ) := by
      change applyStepsZ (stepZ hMid 0) rest = fun _ => ((m + 1 : ℕ) : ℤ) at hap
      rw [hs', stepZ_preStateZ, stateZ_shift, applyStepsZ_shift] at hap
      ext k
      have := congrFun hap k
      simp only [Nat.cast_add, Nat.cast_one] at this
      omega
    exact ⟨s', ⟨seg, hnot, hsegV, hs'⟩, ⟨rest, hrestV, hrestA⟩⟩
  · refine ⟨seg.1 ++ (0 : Fin 5) :: rest.1, ?_, ?_⟩
    · rw [validPathZ_append]
      refine ⟨validPathZ_bound_of_not_mem_zero seg.2.1 (by simp [stateZ]; omega) seg.2.2.1, ?_⟩
      rw [seg.2.2.2]
      refine ⟨by simp [preStateZ]; omega, ?_, ?_⟩
      · have hrel : ValidRelZ (preStateZ s') := by
          have := seg.2.2.1
          rw [← List.append_nil seg.1, validPathZ_append] at this
          rw [seg.2.2.2] at this
          exact this.2.2
        exact hrel
      · rw [stepZ_preStateZ, stateZ_shift, Nat.cast_add, Nat.cast_one, validPathZ_shift]
        exact rest.2.1
    · rw [applyStepsZ_append, seg.2.2.2, applyStepsZ, stepZ_preStateZ, stateZ_shift,
        applyStepsZ_shift, rest.2.2]
      ext k; simp
  · apply Subtype.ext
    dsimp only
    have hmem : (0 : Fin 5) ∈ p.1 := by
      by_contra hnot
      have h0 := applyStepsZ_of_not_mem (stateZ 0 s) p.1 hnot
      rw [p.2.2] at h0
      simp [stateZ] at h0
      omega
    exact (list_split_first_zero p.1 hmem).choose_spec.choose_spec.2.symm
  · dsimp only
    have hmem : (0 : Fin 5) ∈ seg.1 ++ (0 : Fin 5) :: rest.1 := by simp
    have huniq := list_split_first_zero_unique
      (list_split_first_zero (seg.1 ++ 0 :: rest.1) hmem).choose_spec.choose_spec.1
      seg.2.1
      (list_split_first_zero (seg.1 ++ 0 :: rest.1) hmem).choose_spec.choose_spec.2.symm
    obtain ⟨hseg, hrest⟩ := huniq
    have hs'_eq : preStateOf (applyStepsZ (stateZ 0 s)
        (list_split_first_zero (seg.1 ++ 0 :: rest.1) hmem).choose) = s' := by
      rw [hseg, seg.2.2.2]
      have hrel : ValidRelZ (preStateZ s') := by
        have := seg.2.2.1
        rw [← List.append_nil seg.1, validPathZ_append, seg.2.2.2] at this
        exact this.2.2
      exact preStateZ_injective (preStateZ_preStateOf (by simp [preStateZ]) (by simp [preStateZ]) hrel).symm
    refine Sigma.ext hs'_eq ?_
    have hheq : ∀ {s1 s2 : Fin 8} (hs : s1 = s2)
        (a1 : Seg (stateZ 0 s) (preStateZ s1)) (a2 : Seg (stateZ 0 s) (preStateZ s2))
        (b1 : PathsFrom m s1) (b2 : PathsFrom m s2),
        a1.1 = a2.1 → b1.1 = b2.1 → HEq (a1, b1) (a2, b2) := by
      rintro s1 _ rfl a1 a2 b1 b2 ha hb
      exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))
    exact hheq hs'_eq _ _ _ _ hseg hrest

/-! ### Part 4: Computable DP for segment counts and exact 8 x 8 transfer matrix -/

private def validRelB (h : Fin 5 → ℤ) : Bool :=
  decide (h 1 ≤ h 0) && decide (h 0 ≤ h 1 + 1) &&
  decide (h 2 ≤ h 1) && decide (h 1 ≤ h 2 + 1) &&
  decide (h 3 ≤ h 2) && decide (h 2 ≤ h 3 + 1) &&
  decide (h 4 ≤ h 3) && decide (h 3 ≤ h 4 + 1)

private lemma validRelB_iff (h : Fin 5 → ℤ) : validRelB h = true ↔ ValidRelZ h := by
  unfold validRelB ValidRelZ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h1 j; fin_cases j <;> simp_all
  · intro h1
    have r0 := h1 0; have r1 := h1 1; have r2 := h1 2; have r3 := h1 3
    simp_all

private def leHB (h hEnd : Fin 5 → ℤ) : Bool :=
  decide (h 0 ≤ hEnd 0) && decide (h 1 ≤ hEnd 1) && decide (h 2 ≤ hEnd 2) &&
  decide (h 3 ≤ hEnd 3) && decide (h 4 ≤ hEnd 4)

private lemma leHB_iff (h hEnd : Fin 5 → ℤ) : leHB h hEnd = true ↔ ∀ j : Fin 5, h j ≤ hEnd j := by
  unfold leHB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h1 j; fin_cases j <;> simp_all
  · intro h1; exact ⟨⟨⟨⟨h1 0, h1 1⟩, h1 2⟩, h1 3⟩, h1 4⟩

private def eqHB (h hEnd : Fin 5 → ℤ) : Bool :=
  decide (h 0 = hEnd 0) && decide (h 1 = hEnd 1) && decide (h 2 = hEnd 2) &&
  decide (h 3 = hEnd 3) && decide (h 4 = hEnd 4)

private lemma eqHB_iff (h hEnd : Fin 5 → ℤ) : eqHB h hEnd = true ↔ h = hEnd := by
  unfold eqHB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h1; ext j; fin_cases j <;> simp_all
  · rintro rfl; simp

private def distH (h hEnd : Fin 5 → ℤ) : ℕ :=
  ∑ j : Fin 5, (hEnd j - h j).toNat

private def segDP : ℕ → (Fin 5 → ℤ) → (Fin 5 → ℤ) → ℕ
  | 0, h, hEnd => if validRelB h && eqHB h hEnd then 1 else 0
  | d + 1, h, hEnd =>
    if !validRelB h || !leHB h hEnd then 0
    else if eqHB h hEnd then 1
    else
      (if h 1 < hEnd 1 then segDP d (stepZ h 1) hEnd else 0) +
      (if h 2 < hEnd 2 then segDP d (stepZ h 2) hEnd else 0) +
      (if h 3 < hEnd 3 then segDP d (stepZ h 3) hEnd else 0) +
      (if h 4 < hEnd 4 then segDP d (stepZ h 4) hEnd else 0)

private lemma seg_empty_of_not_valid {h hEnd : Fin 5 → ℤ} (hn : ¬ ValidRelZ h) :
    IsEmpty (Seg h hEnd) := by
  refine ⟨fun ⟨l, _, hv, _⟩ => hn ?_⟩
  cases l with
  | nil => exact hv.2
  | cons _ _ => exact hv.2.1

private lemma seg_empty_of_not_le {h hEnd : Fin 5 → ℤ} (hn : ¬ ∀ j : Fin 5, h j ≤ hEnd j) :
    IsEmpty (Seg h hEnd) := by
  refine ⟨fun p => hn fun j => ?_⟩
  rw [← p.2.2.2]
  exact applyStepsZ_ge h p.1 j

private lemma natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 :=
  Nat.card_eq_zero.mpr (Or.inl h)

private lemma seg_unique_of_eq {h : Fin 5 → ℤ} (h0 : h 0 = 0) (hv : ValidRelZ h) :
    Nat.card (Seg h h) = 1 := by
  have : Unique (Seg h h) :=
    { default := ⟨[], by simp, ⟨by omega, hv⟩, rfl⟩
      uniq := fun p => by
        apply Subtype.ext
        have hsum := applyStepsZ_sum h p.1
        rw [p.2.2.2] at hsum
        have hlen : p.1.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero hlen }
  exact Nat.card_unique

private lemma natCard_seg_eq_segDP : ∀ (d : ℕ) (h hEnd : Fin 5 → ℤ),
    h 0 = 0 → hEnd 0 = 0 → distH h hEnd ≤ d →
    Nat.card (Seg h hEnd) = segDP d h hEnd
  | 0, h, hEnd, h0, hEnd0, hd => by
    unfold segDP
    by_cases hv : ValidRelZ h
    · have hvb : validRelB h = true := (validRelB_iff h).mpr hv
      by_cases hle : ∀ j : Fin 5, h j ≤ hEnd j
      · have heq : h = hEnd := by
          ext j
          have hzero : (hEnd j - h j).toNat = 0 := by
            have := Finset.single_le_sum (f := fun k : Fin 5 => (hEnd k - h k).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            dsimp [distH] at hd
            omega
          have := hle j
          omega
        subst heq
        have heqb : eqHB h h = true := (eqHB_iff h h).mpr rfl
        rw [hvb, heqb]
        exact seg_unique_of_eq h0 hv
      · have hne : h ≠ hEnd := fun heq => hle (fun j => heq ▸ le_rfl)
        have heqb : eqHB h hEnd = false := by
          cases hb : eqHB h hEnd with
          | false => rfl
          | true => exact absurd ((eqHB_iff h hEnd).mp hb) hne
        rw [hvb, heqb]
        exact natCard_eq_zero_of_isEmpty (seg_empty_of_not_le hle)
    · have hvb : validRelB h = false := by
        cases hb : validRelB h with
        | false => rfl
        | true => exact absurd ((validRelB_iff h).mp hb) hv
      rw [hvb]
      exact natCard_eq_zero_of_isEmpty (seg_empty_of_not_valid hv)
  | d + 1, h, hEnd, h0, hEnd0, hd => by
    unfold segDP
    by_cases hv : ValidRelZ h
    · have hvb : validRelB h = true := (validRelB_iff h).mpr hv
      by_cases hle : ∀ j : Fin 5, h j ≤ hEnd j
      · have hleb : leHB h hEnd = true := (leHB_iff h hEnd).mpr hle
        by_cases heq : h = hEnd
        · subst heq
          have heqb : eqHB h h = true := (eqHB_iff h h).mpr rfl
          rw [hvb, hleb, heqb]
          exact seg_unique_of_eq h0 hv
        · have heqb : eqHB h hEnd = false := by
            cases hb : eqHB h hEnd with
            | false => rfl
            | true => exact absurd ((eqHB_iff h hEnd).mp hb) heq
          rw [hvb, hleb, heqb]
          simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
          let e : Seg h hEnd ≃ Σ j : {j : Fin 4 // h j.succ < hEnd j.succ},
              Seg (stepZ h j.1.succ) hEnd :=
            { toFun := fun ⟨l, hnot, hv1, hap⟩ => by
                cases l with
                | nil => exact absurd hap heq
                | cons k ks =>
                  have hk0 : k ≠ 0 := fun hk => hnot (hk ▸ List.mem_cons_self)
                  let j : Fin 4 := ⟨k.val - 1, by omega⟩
                  have hj : j.succ = k := Fin.ext (by simp [j]; omega)
                  have hlt : h j.succ < hEnd j.succ := by
                    have hge := applyStepsZ_ge (stepZ h k) ks k
                    rw [applyStepsZ] at hap
                    rw [hap, stepZ, Function.update_self] at hge
                    rw [hj]; omega
                  refine ⟨⟨j, hlt⟩, ⟨ks, ?_, ?_, ?_⟩⟩
                  · intro hmem; exact hnot (List.mem_cons_of_mem k hmem)
                  · rw [hj]; exact hv1.2.2
                  · rw [hj]; exact hap
              invFun := fun ⟨⟨j, _⟩, q⟩ =>
                ⟨j.succ :: q.1,
                 by simp only [List.mem_cons, not_or]; exact ⟨(Fin.succ_ne_zero j).symm, q.2.1⟩,
                 ⟨by omega, hv, q.2.2.1⟩,
                 q.2.2.2⟩
              left_inv := fun ⟨l, hnot, hv1, hap⟩ => by
                cases l with
                | nil => exact absurd hap heq
                | cons k ks =>
                  apply Subtype.ext
                  have hk0 : k ≠ 0 := fun hk => hnot (hk ▸ List.mem_cons_self)
                  simp only [List.cons.injEq, and_true]
                  exact Fin.ext (by simp only [Fin.val_succ]; omega)
              right_inv := fun ⟨⟨j, hlt⟩, q⟩ => by
                have hj : (⟨j.succ.val - 1, by omega⟩ : Fin 4) = j := Fin.ext (by simp)
                refine Sigma.ext (Subtype.ext hj) ?_
                rw [heq_iff_eq]
                cases hj
                rfl }
          have hcard : Nat.card (Seg h hEnd) =
              ∑ j : Fin 4, if h j.succ < hEnd j.succ then Nat.card (Seg (stepZ h j.succ) hEnd) else 0 := by
            classical
            have : ∀ j : {j : Fin 4 // h j.succ < hEnd j.succ},
                Fintype (Seg (stepZ h j.1.succ) hEnd) := fun j =>
              @Fintype.ofFinite _ (finite_seg _ _)
            rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
            simp only [← Nat.card_eq_fintype_card]
            rw [← Finset.sum_filter,
              ← Finset.sum_subtype (Finset.univ.filter fun j : Fin 4 => h j.succ < hEnd j.succ)
                (by intro x; simp) (fun j => Nat.card (Seg (stepZ h j.succ) hEnd))]
          rw [hcard]
          have hstep : ∀ j : Fin 4, h j.succ < hEnd j.succ →
              Nat.card (Seg (stepZ h j.succ) hEnd) = segDP d (stepZ h j.succ) hEnd := by
            intro j hlt
            apply natCard_seg_eq_segDP d (stepZ h j.succ) hEnd
            · rw [stepZ, Function.update_of_ne (Fin.succ_ne_zero j).symm, h0]
            · exact hEnd0
            · have hdist : distH (stepZ h j.succ) hEnd + 1 = distH h hEnd := by
                unfold distH
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ),
                    ← Finset.add_sum_erase _ (fun k => (hEnd k - h k).toNat) (Finset.mem_univ j.succ)]
                have herase : ∑ x ∈ Finset.univ.erase j.succ, (hEnd x - stepZ h j.succ x).toNat =
                    ∑ x ∈ Finset.univ.erase j.succ, (hEnd x - h x).toNat := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  rw [stepZ, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
                rw [herase, stepZ, Function.update_self]
                have hdiff : (hEnd j.succ - (h j.succ + 1)).toNat + 1 = (hEnd j.succ - h j.succ).toNat := by
                  omega
                linarith
              omega
          rw [Fin.sum_univ_four]
          simp only [Fin.succ_zero_eq_one]
          have h1 : (if h 1 < hEnd 1 then Nat.card (Seg (stepZ h 1) hEnd) else 0) =
              if h 1 < hEnd 1 then segDP d (stepZ h 1) hEnd else 0 := by
            split_ifs with hlt <;> [exact hstep 0 hlt; rfl]
          have h2 : (if h 2 < hEnd 2 then Nat.card (Seg (stepZ h 2) hEnd) else 0) =
              if h 2 < hEnd 2 then segDP d (stepZ h 2) hEnd else 0 := by
            split_ifs with hlt <;> [exact hstep 1 hlt; rfl]
          have h3 : (if h 3 < hEnd 3 then Nat.card (Seg (stepZ h 3) hEnd) else 0) =
              if h 3 < hEnd 3 then segDP d (stepZ h 3) hEnd else 0 := by
            split_ifs with hlt <;> [exact hstep 2 hlt; rfl]
          have h4 : (if h 4 < hEnd 4 then Nat.card (Seg (stepZ h 4) hEnd) else 0) =
              if h 4 < hEnd 4 then segDP d (stepZ h 4) hEnd else 0 := by
            split_ifs with hlt <;> [exact hstep 3 hlt; rfl]
          change (if h 1 < hEnd 1 then Nat.card (Seg (stepZ h 1) hEnd) else 0) +
            (if h 2 < hEnd 2 then Nat.card (Seg (stepZ h 2) hEnd) else 0) +
            (if h 3 < hEnd 3 then Nat.card (Seg (stepZ h 3) hEnd) else 0) +
            (if h 4 < hEnd 4 then Nat.card (Seg (stepZ h 4) hEnd) else 0) = _
          rw [h1, h2, h3, h4]
      · have hleb : leHB h hEnd = false := by
          cases hb : leHB h hEnd with
          | false => rfl
          | true => exact absurd ((leHB_iff h hEnd).mp hb) hle
        rw [hvb, hleb]
        exact natCard_eq_zero_of_isEmpty (seg_empty_of_not_le hle)
    · have hvb : validRelB h = false := by
        cases hb : validRelB h with
        | false => rfl
        | true => exact absurd ((validRelB_iff h).mp hb) hv
      rw [hvb]
      exact natCard_eq_zero_of_isEmpty (seg_empty_of_not_valid hv)

private def M : Matrix (Fin 8) (Fin 8) ℤ :=
  ![![1, 3, 5, 7, 5, 12, 12, 12],
    ![1, 3, 5, 7, 5, 12, 12, 12],
    ![1, 3, 5, 7, 5, 12, 12, 12],
    ![0, 1, 2, 3, 2,  5,  5,  5],
    ![1, 2, 3, 4, 3,  7,  7,  7],
    ![0, 1, 2, 3, 2,  5,  5,  5],
    ![0, 0, 1, 2, 1,  3,  3,  3],
    ![0, 0, 0, 1, 0,  1,  1,  1]]

private def w : Fin 8 → ℤ :=
  ![1, 3, 5, 7, 5, 12, 12, 12]

private lemma segDP_end_eq_w : ∀ s : Fin 8, (segDP 10 (stateZ 0 s) (fun _ => 0) : ℤ) = w s := by
  decide

private lemma segDP_step_eq_M :
    ∀ s s' : Fin 8, (segDP 10 (stateZ 0 s) (preStateZ s') : ℤ) = M s' s := by
  decide

private lemma dist_stateZ_end : ∀ s : Fin 8, distH (stateZ 0 s) (fun _ => 0) ≤ 10 := by
  decide

private lemma dist_stateZ_preStateZ : ∀ s s' : Fin 8, distH (stateZ 0 s) (preStateZ s') ≤ 10 := by
  decide

private lemma natCard_pathsFrom_eq (m : ℕ) :
    ∀ s : Fin 8, (Nat.card (PathsFrom m s) : ℤ) = (w ᵥ* M ^ m) s := by
  induction m with
  | zero =>
    intro s
    rw [pow_zero, Matrix.vecMul_one]
    rw [Nat.card_congr (pathsFromZeroEquivSeg s)]
    rw [natCard_seg_eq_segDP 10 (stateZ 0 s) (fun _ => 0) (by simp [stateZ]) rfl (dist_stateZ_end s)]
    exact segDP_end_eq_w s
  | succ m ih =>
    intro s
    rw [Nat.card_congr (pathsFromSuccEquiv m s)]
    have hcard : Nat.card (Σ s' : Fin 8, Seg (stateZ 0 s) (preStateZ s') × PathsFrom m s') =
        ∑ s' : Fin 8, Nat.card (Seg (stateZ 0 s) (preStateZ s')) * Nat.card (PathsFrom m s') := by
      classical
      have : ∀ s' : Fin 8, Fintype (Seg (stateZ 0 s) (preStateZ s') × PathsFrom m s') := fun s' => by
        have := finite_seg (stateZ 0 s) (preStateZ s')
        have := finite_pathsFrom m s'
        exact Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro s' _
      rw [← Nat.card_eq_fintype_card, Nat.card_prod]
    rw [hcard, Nat.cast_sum]
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    simp only [Matrix.vecMul, dotProduct]
    apply Finset.sum_congr rfl
    intro s' _
    rw [Nat.cast_mul, ih s',
      natCard_seg_eq_segDP 10 (stateZ 0 s) (preStateZ s') (by simp [stateZ]) (by simp [preStateZ])
        (dist_stateZ_preStateZ s s'),
      segDP_step_eq_M s s', mul_comm]
    rfl

private lemma a_succ_eq_vecMul (m : ℕ) : (a (m + 1) : ℤ) = (w ᵥ* M ^ m) 0 := by
  have ha : a (m + 1) = Nat.card (ValidFilling (m + 1)) := by
    unfold a; exact Nat.card_eq_fintype_card.symm
  rw [ha, Nat.card_congr (fillingEquivFullPath (m + 1)),
    Nat.card_congr (fullPathEquivPathsFrom m)]
  exact natCard_pathsFrom_eq m 0

private lemma w_annihilator :
    ∀ j : Fin 8, (w ᵥ* (M ^ 3 - 24 • M ^ 2 + 40 • M + 8 • (1 : Matrix (Fin 8) (Fin 8) ℤ))) j = 0 := by
  decide

private lemma a_init_vals : a 1 = 1 ∧ a 2 = 14 ∧ a 3 = 290 := by
  have h1 : (a 1 : ℤ) = (w ᵥ* M ^ 0) 0 := a_succ_eq_vecMul 0
  have h2 : (a 2 : ℤ) = (w ᵥ* M ^ 1) 0 := a_succ_eq_vecMul 1
  have h3 : (a 3 : ℤ) = (w ᵥ* M ^ 2) 0 := a_succ_eq_vecMul 2
  have v1 : (w ᵥ* M ^ 0) 0 = 1 := by decide
  have v2 : (w ᵥ* M ^ 1) 0 = 14 := by decide
  have v3 : (w ᵥ* M ^ 2) 0 = 290 := by decide
  omega

private lemma a_rec_int (m : ℕ) :
    (a (m + 4) : ℤ) = 24 * (a (m + 3) : ℤ) - 40 * (a (m + 2) : ℤ) - 8 * (a (m + 1) : ℤ) := by
  have hann : w ᵥ* (M ^ 3 - 24 • M ^ 2 + 40 • M + 8 • (1 : Matrix (Fin 8) (Fin 8) ℤ)) = 0 :=
    funext w_annihilator
  have h0 : ((w ᵥ* (M ^ 3 - 24 • M ^ 2 + 40 • M + 8 • (1 : Matrix (Fin 8) (Fin 8) ℤ))) ᵥ* M ^ m) 0 = 0 := by
    rw [hann, Matrix.zero_vecMul]; rfl
  rw [Matrix.vecMul_vecMul] at h0
  have hmul : (M ^ 3 - 24 • M ^ 2 + 40 • M + 8 • (1 : Matrix (Fin 8) (Fin 8) ℤ)) * M ^ m =
      M ^ (m + 3) - 24 • M ^ (m + 2) + 40 • M ^ (m + 1) + 8 • M ^ m := by
    simp only [add_mul, sub_mul, Matrix.smul_mul, one_mul, ← pow_add, ← pow_succ']
    rw [show 3 + m = m + 3 by omega, show 2 + m = m + 2 by omega]
  rw [hmul, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_sub,
      Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_smul] at h0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at h0
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h0
  rw [← a_succ_eq_vecMul (m + 3), ← a_succ_eq_vecMul (m + 2),
      ← a_succ_eq_vecMul (m + 1), ← a_succ_eq_vecMul m] at h0
  change (a (m + 4) : ℤ) - 24 * (a (m + 3) : ℤ) + 40 * (a (m + 2) : ℤ) + 8 * (a (m + 1) : ℤ) = 0 at h0
  omega

/-! ### Part 5: Generating function and closed form -/

open PowerSeries in
lemma gf_identity :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2)) =
    X * (1 - 10 * X - 6 * X ^ 2) := by
  let F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  have hpoly : ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2) : PowerSeries ℚ) =
      1 - 24 * X + 40 * X ^ 2 + 8 * X ^ 3 := by ring
  have hrhs : (X * (1 - 10 * X - 6 * X ^ 2) : PowerSeries ℚ) =
      X - (10 : ℚ) • X ^ 2 - (6 : ℚ) • X ^ 3 := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  show F * ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2)) = X * (1 - 10 * X - 6 * X ^ 2)
  rw [hpoly, hrhs]
  have hexp : F * (1 - 24 * X + 40 * X ^ 2 + 8 * X ^ 3) =
      F - (24 : ℚ) • (X ^ 1 * F) + (40 : ℚ) • (X ^ 2 * F) + (8 : ℚ) • (X ^ 3 * F) := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  rw [hexp]
  have hinit := a_init_vals
  ext n
  simp only [map_add, map_sub, map_smul, smul_eq_mul, coeff_X_pow_mul', coeff_X, coeff_X_pow]
  have hF : ∀ k, coeff k F = if k = 0 then (0 : ℚ) else (a k : ℚ) := fun k => coeff_mk k _
  match n with
  | 0 => simp [hF]
  | 1 => simp [hF, hinit.1]
  | 2 => simp [hF, hinit.1, hinit.2.1]; norm_num
  | 3 => simp [hF, hinit.1, hinit.2.1, hinit.2.2]; norm_num
  | m + 4 =>
    simp only [show ¬ m + 4 = 1 by omega, show ¬ m + 4 = 2 by omega, show ¬ m + 4 = 3 by omega,
      show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
      ↓reduceIte, hF, show ¬ m + 4 = 0 by omega, show ¬ m + 4 - 1 = 0 by omega,
      show ¬ m + 4 - 2 = 0 by omega, show ¬ m + 4 - 3 = 0 by omega]
    have hrec : (a (m + 4) : ℚ) =
        24 * (a (m + 3) : ℚ) - 40 * (a (m + 2) : ℚ) - 8 * (a (m + 1) : ℚ) := by
      exact_mod_cast a_rec_int m
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, hrec]
    ring

private noncomputable def closedForm (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℤ) - 2) +
    ((11 - 5 * Real.sqrt 5) ^ n * (2 + Real.sqrt 5) +
      (-2 + Real.sqrt 5) * (11 + 5 * Real.sqrt 5) ^ n) / (4 * Real.sqrt 5)

private lemma closedForm_rec (m : ℕ) :
    closedForm (m + 4) = 24 * closedForm (m + 3) - 40 * closedForm (m + 2) - 8 * closedForm (m + 1) := by
  unfold closedForm
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [h5]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hp4 : (2 : ℝ) ^ (((m + 4 : ℕ) : ℤ) - 2) = 8 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) := by
    rw [show (((m + 4 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 3 by omega, zpow_add₀ h2ne]
    norm_num; ring
  have hp3 : (2 : ℝ) ^ (((m + 3 : ℕ) : ℤ) - 2) = 4 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) := by
    rw [show (((m + 3 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 2 by omega, zpow_add₀ h2ne]
    norm_num; ring
  have hp2 : (2 : ℝ) ^ (((m + 2 : ℕ) : ℤ) - 2) = 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - 2) := by
    rw [show (((m + 2 : ℕ) : ℤ) - 2) = (((m + 1 : ℕ) : ℤ) - 2) + 1 by omega, zpow_add₀ h2ne]
    norm_num; ring
  have hr1 : (11 - 5 * Real.sqrt 5) ^ 3 =
      24 * (11 - 5 * Real.sqrt 5) ^ 2 - 40 * (11 - 5 * Real.sqrt 5) - 8 := by
    ring_nf; rw [h5_3, h5]; ring
  have hr2 : (11 + 5 * Real.sqrt 5) ^ 3 =
      24 * (11 + 5 * Real.sqrt 5) ^ 2 - 40 * (11 + 5 * Real.sqrt 5) - 8 := by
    ring_nf; rw [h5_3, h5]; ring
  rw [hp4, hp3, hp2]
  have hpow : ∀ (r : ℝ), r ^ (m + 4) = r ^ (m + 1) * r ^ 3 ∧
      r ^ (m + 3) = r ^ (m + 1) * r ^ 2 ∧ r ^ (m + 2) = r ^ (m + 1) * r := fun r =>
    ⟨by rw [← pow_add], by rw [← pow_add], by rw [← pow_succ]⟩
  obtain ⟨a4, a3, a2⟩ := hpow (11 - 5 * Real.sqrt 5)
  obtain ⟨b4, b3, b2⟩ := hpow (11 + 5 * Real.sqrt 5)
  rw [a4, a3, a2, b4, b3, b2, hr1, hr2]
  ring

private lemma closedForm_init :
    closedForm 1 = 1 ∧ closedForm 2 = 14 ∧ closedForm 3 = 290 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
    calc Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 := by ring
      _ = 5 * Real.sqrt 5 := by rw [h5]
  have h5ne : Real.sqrt 5 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold closedForm; norm_num; field_simp; ring_nf
  · unfold closedForm; norm_num; field_simp; ring_nf; rw [h5_3]; ring
  · unfold closedForm; norm_num; field_simp; ring_nf; rw [h5_3]; ring

lemma a_eq_closedForm (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 2) +
      ((11 - 5 * Real.sqrt 5) ^ n * (2 + Real.sqrt 5) +
        (-2 + Real.sqrt 5) * (11 + 5 * Real.sqrt 5) ^ n) / (4 * Real.sqrt 5) := by
  change (a n : ℝ) = closedForm n
  have hall : ∀ m : ℕ, (a (m + 1) : ℝ) = closedForm (m + 1) ∧
      (a (m + 2) : ℝ) = closedForm (m + 2) ∧ (a (m + 3) : ℝ) = closedForm (m + 3) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨h1, h2, h3⟩ := a_init_vals
      obtain ⟨c1, c2, c3⟩ := closedForm_init
      exact ⟨by rw [h1, c1]; norm_num, by rw [h2, c2]; norm_num, by rw [h3, c3]; norm_num⟩
    | succ m ih =>
      refine ⟨ih.2.1, ih.2.2, ?_⟩
      have hrec : (a (m + 4) : ℝ) =
          24 * (a (m + 3) : ℝ) - 40 * (a (m + 2) : ℝ) - 8 * (a (m + 1) : ℝ) := by
        exact_mod_cast a_rec_int m
      rw [hrec, ih.1, ih.2.1, ih.2.2, ← closedForm_rec m]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (hall m).1

end OMA.A181192Proof

open OMA.A181192Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a181192.main :=
  ⟨gf_identity, a_eq_closedForm⟩
