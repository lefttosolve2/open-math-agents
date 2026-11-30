import OMAStatements.S_mo_478459

open scoped BigOperators
open OMA.S_mo_478459

private abbrev Walk (K N T : ℕ) (x : Position N) :=
  {f : Fin (T + 1) → Position N // f 0 = x ∧
    ∀ i : Fin T, close K (f i.castSucc) (f i.succ)}

private def firstStep (K N T : ℕ) (x : Position N) :
    Walk K N (T + 1) x ≃ Σ y : Position N, { _w : Walk K N T y // close K x y } where
  toFun w := ⟨w.1 (0 : Fin (T + 1)).succ, ⟨⟨Fin.tail w.1, by
    constructor
    · rfl
    · intro i
      simpa only [Fin.tail, Fin.succ_castSucc] using w.2.2 i.succ⟩, by
    simpa only [Fin.castSucc_zero, w.2.1] using w.2.2 0⟩⟩
  invFun z := ⟨Fin.cons x z.2.1.1, by
    constructor
    · exact Fin.cons_zero _ _
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, z.2.1.2.1] using z.2.2
      · simpa only [← Fin.succ_castSucc, Fin.cons_succ] using z.2.1.2.2 j⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using w.2.1.symm
    · simp [Fin.tail]
  right_inv := by
    rintro ⟨y, ⟨⟨f, hf, hstep⟩, hy⟩⟩
    subst y
    have hfirst : Fin.cons (α := fun _ => Position N) x f (0 : Fin (T + 1)).succ = f 0 := Fin.cons_succ (α := fun _ => Position N) x f _
    apply Sigma.ext hfirst
    have hp (a b : Position N) (hab : a = b) :
        HEq (fun _ : Walk K N T a => close K x a)
          (fun _ : Walk K N T b => close K x b) := by
      subst b
      rfl
    refine (Subtype.heq_iff_coe_heq (congrArg (Walk K N T) hfirst) (hp _ _ hfirst)).2 ?_
    exact (Subtype.heq_iff_coe_eq (by simp)).2 (Fin.tail_cons (α := fun _ => Position N) x f)

private theorem countWalk (T K N : ℕ) (x : Position N) :
    Nat.card (Walk K N T x) = count K N T x := by
  classical
  induction T generalizing x with
  | zero =>
    let w : Walk K N 0 x := ⟨fun _ => x, rfl, Fin.elim0⟩
    have he : Walk K N 0 x ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => w
        left_inv := fun f => by
          apply Subtype.ext
          funext i
          have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
          simpa [w, hi] using f.2.1.symm
        right_inv := fun _ => rfl }
    simpa [count] using Nat.card_congr he
  | succ T ih =>
    rw [Nat.card_congr (firstStep K N T x), count]
    let (y : Position N) : Fintype (Walk K N T y) := Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : close K x y
    · let e : {w : Walk K N T y // close K x y} ≃ Walk K N T y :=
        ⟨Subtype.val, fun w => ⟨w, hy⟩, fun _ => rfl, fun _ => rfl⟩
      rw [if_pos hy, Fintype.card_congr e, ← Nat.card_eq_fintype_card, ih]
    · have : IsEmpty {w : Walk K N T y // close K x y} := ⟨fun w => hy w.2⟩
      simp [hy]

private theorem stepsIff {K N T : ℕ} (f : Fin (T + 1) → Position N) :
    (∀ i : Fin T, close K (f i.castSucc) (f i.succ)) ↔
      ∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤
        (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)| := by
  constructor
  · intro h
    have forward (k : ℕ) : ∀ i j : Fin (T + 1), i.val ≤ j.val → j.val = k →
        |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * ((j.val : ℤ) - (i.val : ℤ)) := by
      induction k with
      | zero =>
        intro i j hij hj
        have he : i = j := Fin.ext (by omega)
        simp [he]
      | succ k ih =>
        intro i j hij hj
        by_cases he : i = j
        · simp [he]
        have hi : i.val ≤ k := by
          have hn : i.val ≠ j.val := fun hh => he (Fin.ext hh)
          omega
        let p : Fin T := ⟨k, by have := j.isLt; omega⟩
        have hjp : p.succ = j := Fin.ext hj.symm
        have hh := ih i p.castSucc hi rfl
        have hr : (j.val : ℤ) = (p.castSucc.val : ℤ) + 1 := by
          rw [← hjp]
          simp
        calc
          |(f j : ℤ) - (f i : ℤ)| ≤
              |(f j : ℤ) - (f p.castSucc : ℤ)| + |(f p.castSucc : ℤ) - (f i : ℤ)| := by
            rw [show (f j : ℤ) - (f i : ℤ) =
              ((f j : ℤ) - (f p.castSucc : ℤ)) + ((f p.castSucc : ℤ) - (f i : ℤ)) by ring]
            exact abs_add_le _ _
          _ ≤ (K : ℤ) + (K : ℤ) * ((p.castSucc.val : ℤ) - (i.val : ℤ)) :=
            add_le_add (by simpa only [close, hjp] using h p) hh
          _ = _ := by rw [hr]; ring
    intro i j
    rcases le_total i.val j.val with hij | hji
    · rw [abs_of_nonneg (by omega : 0 ≤ (j.val : ℤ) - (i.val : ℤ))]
      exact forward _ i j hij rfl
    · rw [abs_sub_comm (f j : ℤ), abs_sub_comm (j.val : ℤ),
        abs_of_nonneg (by omega : 0 ≤ (i.val : ℤ) - (j.val : ℤ))]
      exact forward _ j i hji rfl
  · intro h i
    have he : (i.succ.val : ℤ) - (i.castSucc.val : ℤ) = 1 := by simp
    simpa only [close, he, abs_one, mul_one] using h i.castSucc i.succ

theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  rw [← countWalk T K N (zeroPosition N)]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun f =>
    and_congr_right (fun _ => (stepsIff f).symm)
