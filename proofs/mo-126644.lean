import OMAStatements.S_mo_126644
import Mathlib

open OMA.S_mo_126644

private def starts {m : ℕ} (l : Fin m) (b : Bool) (x : D m) : Prop :=
  x.1.toWord.head? = some (l,b)

private theorem moved {m : ℕ} (l : Fin m) (x : D m) (h : ¬ starts l false x) :
    starts l true (shift l x) := by
  change ((FreeGroup.of l * x.1).toWord).head? = _
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of]
  simp only [List.singleton_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  unfold starts at h
  cases he : x.1.toWord with
  | nil => rfl
  | cons a t =>
    obtain ⟨j,b⟩ := a
    cases b <;> by_cases hj : l = j <;> simp_all

private noncomputable def partM {m : ℕ} (w : D m → ℝ) (l : Fin m) (b : Bool) (x : D m) :=
  (Set.indicator {y | starts l b y} w) x

private theorem massBound {m : ℕ} (w : D m → ℝ) (hw : ∀ x, 0 ≤ w x) (x : D m) :
    ∑ l, (partM w l false x + partM w l true x) ≤ w x := by
  classical
  cases h : x.1.toWord.head? with
  | none => simp [partM, Set.indicator, starts, h, hw]
  | some p =>
    obtain ⟨j,b⟩ := p
    cases b <;> simp [partM, Set.indicator, starts, h, Finset.sum_ite_eq]

private theorem indicator_mem {m : ℕ} {w : D m → ℝ} {l : Fin m} {b : Bool} {x : D m}
    (hx : starts l b x) : partM w l b x = w x := by
  simp [partM, hx]

theorem OMA.solution : type_of% @OMA.S_mo_126644.main := by
  classical
  intro m hm ε h
  rcases h with ⟨he,k,v,hk,ho,hs,hd,ht⟩
  let w := fun x : D m => ‖kernel v x‖ ^ 2
  have hw (x : D m) : 0 ≤ w x := sq_nonneg _
  have sw : Summable w := hs.summable
  have hp (l : Fin m) (b : Bool) : Summable (partM w l b) := sw.indicator _
  have hn (l : Fin m) (b : Bool) (x : D m) : 0 ≤ partM w l b x := by
    unfold partM
    exact Set.indicator_nonneg (fun y _ => hw y) _
  have hsum (l : Fin m) : (k : ℝ) ≤
      (3/2 : ℝ) * ((∑' x, partM w l false x) + ∑' x, partM w l true x) + 3 * (k : ℝ) * ε ^ 2 := by
    let d := fun x : D m => ‖kernel v x - kernel v (shift l x)‖ ^ 2
    have sd : Summable d := (hd l).1
    have sp : Summable (fun x => partM w l true (shift l x)) := (shift l).summable_iff.mpr (hp l true)
    have point (x : D m) : w x ≤ 3/2 * (partM w l false x + partM w l true (shift l x)) + 3 * d x := by
      by_cases hx : starts l false x
      · rw [indicator_mem hx]
        linarith [hn l true (shift l x), hw x, show 0 ≤ d x from sq_nonneg _]
      · rw [indicator_mem (moved l x hx)]
        have htri : ‖kernel v x‖ ≤ ‖kernel v x - kernel v (shift l x)‖ + ‖kernel v (shift l x)‖ := by
          calc
            ‖kernel v x‖ = ‖(kernel v x - kernel v (shift l x)) + kernel v (shift l x)‖ := by congr 1 <;> ring
            _ ≤ _ := norm_add_le _ _
        have hsquare := mul_self_le_mul_self (norm_nonneg (kernel v x)) htri
        dsimp [w, d]
        nlinarith [hn l false x, sq_nonneg (‖kernel v (shift l x)‖ - 2 * ‖kernel v x - kernel v (shift l x)‖)]
    have hb := sw.tsum_le_tsum point (((hp l false |>.add sp).mul_left (3/2) |>.add (sd.mul_left 3)))
    rw [show (∑' x, w x) = k from hs.tsum_eq, ((hp l false |>.add sp).mul_left (3/2)).tsum_add (sd.mul_left 3), tsum_mul_left, tsum_mul_left, (hp l false).tsum_add sp, (shift l).tsum_eq] at hb
    linarith [(hd l).2]
  have sm := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hsum l)
  have mass : ∑ l, ((∑' x, partM w l false x) + ∑' x, partM w l true x) ≤ (k : ℝ) := by
    have S (s : Finset (Fin m)) : HasSum (fun x => ∑ l ∈ s, (partM w l false x + partM w l true x)) (∑ l ∈ s, ((∑' x, partM w l false x) + ∑' x, partM w l true x)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hp i false).hasSum.add (hp i true).hasSum).add ih
    exact hasSum_le (massBound w hw) (S Finset.univ) hs
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sm
  rw [Finset.sum_add_distrib] at mass
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply Real.sqrt_le_iff.mpr
  refine ⟨he.le, (div_le_iff₀ (by positivity)).mpr ?_⟩
  apply le_of_mul_le_mul_right (a := (k : ℝ)) _ hk'
  nlinarith
