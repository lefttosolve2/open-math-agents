import OMAStatements.S_mo_331279

-- Problem: Minimize number of lattice paths below a given path
-- Upstream: formal-conjectures statements/mo-331279.lean:0 (declaration OMA.S_mo_331279.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo331279

def countMono : (k : ℕ) → (Fin k → ℕ) → ℕ
  | 0, _ => 1
  | k + 1, b =>
    (Finset.range (b (Fin.last k) + 1)).sum fun m =>
      countMono k (fun i => min (b i.castSucc) m)

lemma card_mono_le : ∀ (k a : ℕ) (b : Fin k → ℕ), (∀ i, b i ≤ a) →
    (Finset.univ.filter fun mu : Fin k → Fin (a + 1) =>
      (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, (mu i).val ≤ b i).card = countMono k b
  | 0, a, b, _ => by
    have h : (Finset.univ.filter fun mu : Fin 0 → Fin (a + 1) =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, (mu i).val ≤ b i) = Finset.univ := by
      ext mu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [h, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
    rfl
  | k + 1, a, b, hb => by
    let S : Finset (Fin (k + 1) → Fin (a + 1)) :=
      Finset.univ.filter fun mu =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, (mu i).val ≤ b i
    have hmaps : Set.MapsTo (fun mu : Fin (k + 1) → Fin (a + 1) => (mu (Fin.last k)).val)
        ↑S ↑(Finset.range (b (Fin.last k) + 1)) := by
      intro mu hmu
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (hmu.2 (Fin.last k))
    change S.card = _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    simp only [countMono]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ b (Fin.last k) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_a : m ≤ a := le_trans hm_le (hb (Fin.last k))
    let mFin : Fin (a + 1) := ⟨m, Nat.lt_succ_of_le hm_a⟩
    have hcard :
        ({mu ∈ S | (mu (Fin.last k)).val = m}).card =
        (Finset.univ.filter fun mu' : Fin k → Fin (a + 1) =>
          (∀ i j, i ≤ j → mu' i ≤ mu' j) ∧ ∀ i, (mu' i).val ≤ min (b i.castSucc) m).card := by
      refine Finset.card_bij (fun mu _ => Fin.init mu) ?_ ?_ ?_
      · intro mu hmu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
        rcases hmu with ⟨⟨hmono, hle⟩, hlast⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => hmono i.castSucc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hij), ?_⟩
        intro i
        refine le_min (hle i.castSucc) ?_
        have h1 : mu i.castSucc ≤ mu (Fin.last k) := hmono i.castSucc (Fin.last k) (Fin.le_last _)
        exact le_trans h1 (le_of_eq hlast)
      · intro mu1 hmu1 mu2 hmu2 heq
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmu1 hmu2
        funext x
        refine Fin.lastCases ?_ ?_ x
        · exact Fin.ext (hmu1.2.trans hmu2.2.symm)
        · intro i
          exact congr_fun heq i
      · intro mu' hmu'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmu'
        refine ⟨Fin.snoc mu' mFin, ?_, by funext i; simp [Fin.init, Fin.snoc_castSucc]⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ ?_ j
          · refine Fin.lastCases ?_ ?_ i
            · intro _; exact le_rfl
            · intro i' _
              rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact Fin.le_def.mpr (le_trans (hmu'.2 i') (min_le_right _ _))
          · intro j'
            refine Fin.lastCases ?_ ?_ i
            · intro hij
              exact False.elim (Nat.not_le_of_lt j'.isLt hij)
            · intro i' hij
              rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hmu'.1 i' j' (Fin.castSucc_le_castSucc_iff.mp hij)
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [Fin.snoc_last]
            exact hm_le
          · intro i'
            rw [Fin.snoc_castSucc]
            exact le_trans (hmu'.2 i') (min_le_left _ _)
        · rw [Fin.snoc_last]
    rw [hcard]
    exact card_mono_le k a (fun i => min (b i.castSucc) m)
      (fun i => le_trans (min_le_left _ _) (hb i.castSucc))

lemma card_mono_fin (k a : ℕ) (lam : Fin k → Fin (a + 1))
    [DecidablePred fun mu : Fin k → Fin (a + 1) =>
      (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i] :
    (Finset.univ.filter fun mu : Fin k → Fin (a + 1) =>
      (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i).card =
    countMono k (fun i => (lam i).val) := by
  rw [← card_mono_le k a (fun i => (lam i).val) (fun i => Nat.le_of_lt_succ (lam i).isLt)]
  congr 1
  ext mu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]

def bInt (x i j : ℕ) : ℤ := (OMA.S_mo_331279.bin (x + 1) i j : ℤ)

def det2 (x0 x1 : ℕ) : ℤ :=
  bInt x0 0 0 * bInt x1 1 1 - bInt x0 0 1 * bInt x1 1 0

def det3f (f : Fin 3 → Fin 3 → ℤ) : ℤ :=
  f 0 0 * f 1 1 * f 2 2 - f 0 0 * f 1 2 * f 2 1 - f 0 1 * f 1 0 * f 2 2 +
    f 0 1 * f 1 2 * f 2 0 + f 0 2 * f 1 0 * f 2 1 - f 0 2 * f 1 1 * f 2 0

def det3 (x0 x1 x2 : ℕ) : ℤ :=
  det3f (fun i j => bInt (![x0, x1, x2] i) i.val j.val)

def det4 (x0 x1 x2 x3 : ℕ) : ℤ :=
  let g : Fin 4 → Fin 4 → ℤ := fun i j => bInt (![x0, x1, x2, x3] i) i.val j.val
  g 0 0 * det3f (fun i j => g i.succ ((0 : Fin 4).succAbove j)) -
  g 0 1 * det3f (fun i j => g i.succ ((1 : Fin 4).succAbove j)) +
  g 0 2 * det3f (fun i j => g i.succ ((2 : Fin 4).succAbove j)) -
  g 0 3 * det3f (fun i j => g i.succ ((3 : Fin 4).succAbove j))

lemma check_k1 : ∀ x0 : Fin 4, (countMono 1 ![x0.val] : ℤ) = bInt x0.val 0 0 := by
  decide

lemma check_k2 : ∀ (x0 x1 : Fin 4), x0 ≤ x1 →
    (countMono 2 ![x0.val, x1.val] : ℤ) = det2 x0.val x1.val := by
  decide

lemma check_k3 : ∀ (x0 x1 x2 : Fin 4), x0 ≤ x1 → x1 ≤ x2 →
    (countMono 3 ![x0.val, x1.val, x2.val] : ℤ) = det3 x0.val x1.val x2.val := by
  decide

lemma check_k4 : ∀ (x0 x1 x2 x3 : Fin 4),
    x0 ≤ x1 → x1 ≤ x2 → x2 ≤ x3 →
    (countMono 4 ![x0.val, x1.val, x2.val, x3.val] : ℤ) =
      det4 x0.val x1.val x2.val x3.val := by
  decide

lemma formula_k1 (a : ℕ) (ha : a < 4) : OMA.S_mo_331279.Formula 1 a := by
  intro lam _
  rw [card_mono_fin]
  let x0 : Fin 4 := ⟨(lam 0).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 0).isLt) ha⟩
  have hlam : (fun i : Fin 1 => (lam i).val) = ![x0.val] := by
    funext i; fin_cases i; rfl
  rw [hlam, Matrix.det_fin_one]
  exact check_k1 x0

lemma formula_k2 (a : ℕ) (ha : a < 4) : OMA.S_mo_331279.Formula 2 a := by
  intro lam hmono
  rw [card_mono_fin]
  let x0 : Fin 4 := ⟨(lam 0).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 0).isLt) ha⟩
  let x1 : Fin 4 := ⟨(lam 1).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 1).isLt) ha⟩
  have hlam : (fun i : Fin 2 => (lam i).val) = ![x0.val, x1.val] := by
    funext i; fin_cases i <;> rfl
  have h01 : x0 ≤ x1 := hmono 0 1 (by decide)
  rw [hlam, Matrix.det_fin_two]
  exact check_k2 x0 x1 h01

lemma formula_k3 (a : ℕ) (ha : a < 4) : OMA.S_mo_331279.Formula 3 a := by
  intro lam hmono
  rw [card_mono_fin]
  let x0 : Fin 4 := ⟨(lam 0).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 0).isLt) ha⟩
  let x1 : Fin 4 := ⟨(lam 1).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 1).isLt) ha⟩
  let x2 : Fin 4 := ⟨(lam 2).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 2).isLt) ha⟩
  have hlam : (fun i : Fin 3 => (lam i).val) = ![x0.val, x1.val, x2.val] := by
    funext i; fin_cases i <;> rfl
  have h01 : x0 ≤ x1 := hmono 0 1 (by decide)
  have h12 : x1 ≤ x2 := hmono 1 2 (by decide)
  have hM : (Matrix.of fun i j : Fin 3 =>
      (OMA.S_mo_331279.bin ((lam i).val + 1) i.val j.val : ℤ)) =
      Matrix.of (fun i j : Fin 3 => bInt (![x0.val, x1.val, x2.val] i) i.val j.val) := by
    ext i j; fin_cases i <;> rfl
  rw [hlam, hM, Matrix.det_fin_three]
  exact check_k3 x0 x1 x2 h01 h12

lemma formula_k4 (a : ℕ) (ha : a < 4) : OMA.S_mo_331279.Formula 4 a := by
  intro lam hmono
  rw [card_mono_fin]
  let x0 : Fin 4 := ⟨(lam 0).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 0).isLt) ha⟩
  let x1 : Fin 4 := ⟨(lam 1).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 1).isLt) ha⟩
  let x2 : Fin 4 := ⟨(lam 2).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 2).isLt) ha⟩
  let x3 : Fin 4 := ⟨(lam 3).val, lt_of_le_of_lt (Nat.le_of_lt_succ (lam 3).isLt) ha⟩
  have hlam : (fun i : Fin 4 => (lam i).val) = ![x0.val, x1.val, x2.val, x3.val] := by
    funext i; fin_cases i <;> rfl
  have h01 : x0 ≤ x1 := hmono 0 1 (by decide)
  have h12 : x1 ≤ x2 := hmono 1 2 (by decide)
  have h23 : x2 ≤ x3 := hmono 2 3 (by decide)
  have hM : (Matrix.of fun i j : Fin 4 =>
      (OMA.S_mo_331279.bin ((lam i).val + 1) i.val j.val : ℤ)) =
      Matrix.of (fun i j : Fin 4 => bInt (![x0.val, x1.val, x2.val, x3.val] i) i.val j.val) := by
    ext i j; fin_cases i <;> rfl
  have hdet :
      (Matrix.of fun i j : Fin 4 =>
        bInt (![x0.val, x1.val, x2.val, x3.val] i) i.val j.val).det =
      det4 x0.val x1.val x2.val x3.val := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      det4, det3f, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, pow_zero, pow_one,
      show (-1 : ℤ) ^ 2 = 1 by norm_num, show (-1 : ℤ) ^ 3 = -1 by norm_num,
      one_mul, neg_mul]
    ring
  rw [hlam, hM, hdet]
  exact check_k4 x0 x1 x2 x3 h01 h12 h23

end OMA.Mo331279

theorem OMA.solution : type_of% @OMA.S_mo_331279.main := by
  intro k hk a ha
  have ha' : a < 4 := Finset.mem_range.mp ha
  simp only [Finset.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact OMA.Mo331279.formula_k1 a ha'
  · exact OMA.Mo331279.formula_k2 a ha'
  · exact OMA.Mo331279.formula_k3 a ha'
  · exact OMA.Mo331279.formula_k4 a ha'
