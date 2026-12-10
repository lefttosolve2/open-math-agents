import OMAStatements.S_mo_293235
import Mathlib

open OMA.S_mo_293235

namespace OMA.P_mo_293235

lemma fold_add_zero {R α : Type} [CommRing R] (f : α → R) (l : List α) (s : R)
    (h : ∀ j ∈ l, f j = 0) : l.foldl (fun a j => a + f j) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, h j (by simp), add_zero]
    exact ih s (fun k hk => h k (by simp [hk]))

lemma triangular_det {R : Type} [CommRing R] (n : Nat)
    (M : Fin n → Fin n → R) (h : ∀ i j, i.val < j.val → M i j = 0) :
    matDet M = ∏ i : Fin n, M i i := by
  induction n with
  | zero => simp [matDet]
  | succ n ih =>
    rw [matDet, List.finRange_succ, List.foldl_cons]
    have hn : ∀ j : Fin n, ∀ k : Fin n, j.val < k.val →
        deleteRow0Col (0 : Fin (n+1)) M j k = 0 := by
      intro j k hj
      unfold deleteRow0Col
      change M ⟨j.val + 1, _⟩ (if hh : k.val < 0 then ⟨k.val, _⟩ else ⟨k.val + 1, _⟩) = 0
      rw [dif_neg (Nat.not_lt_zero _)]
      exact h _ _ (by change j.val + 1 < k.val + 1; omega)
    have hf : ∀ j ∈ (List.finRange n).map Fin.succ,
        altSign (R := R) j.val * M 0 j * matDet (deleteRow0Col j M) = 0 := by
      intro j hj
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
      rw [h 0 k.succ (by simp), mul_zero, zero_mul]
    change ((List.finRange n).map Fin.succ).foldl (fun a j => a + (altSign j.val * M 0 j * matDet (deleteRow0Col j M))) (0 + altSign 0 * M 0 0 * matDet (deleteRow0Col 0 M)) = _
    rw [fold_add_zero _ _ _ hf]
    simp only [altSign, Fin.val_zero, Nat.zero_mod, if_true, one_mul, zero_add]
    rw [ih _ hn, Fin.prod_univ_succ]
    congr 1

lemma threshold_prod {R : Type} [CommRing R] (n a : Nat) (u : R) :
    (∏ i : Fin n, if i.val < a then (1 : R) else u) = u ^ (n - a) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    cases a with
    | zero => simp [ih, pow_succ']
    | succ a =>
      simp only [Fin.val_zero, Nat.zero_lt_succ, if_true, one_mul, Fin.val_succ,
        Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub]
      exact ih a

end OMA.P_mo_293235

open OMA.P_mo_293235

theorem OMA.solution : type_of% @OMA.S_mo_293235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kY m d
    simp only [prodCanonClass, pullbackCanonClass, Prod.mk.injEq, true_and,
      hypersurfaceCanonDeg]
    omega
  · intro R _ a b
    refine ⟨?_, ?_, ?_⟩
    · intro v1 v2 h
      funext i
      have hh := congrFun h (⟨i.val, by omega⟩ : Fin (a+b))
      simpa [prodDiffPullback, i.isLt] using hh
    · intro u
      refine ⟨fun i => if h : a ≤ i.val then u ⟨i.val - a, by omega⟩ else 0, ?_⟩
      funext j
      simp [prodDiffRelProj]
    · intro w
      constructor
      · intro hw
        refine ⟨fun i => w ⟨i.val, by omega⟩, ?_⟩
        funext i
        by_cases hi : i.val < a
        · simp [prodDiffPullback, hi]
        · simp [prodDiffPullback, hi]
          have hh := congrFun hw (⟨i.val - a, by omega⟩ : Fin b)
          have he : (⟨a + (i.val - a), by omega⟩ : Fin (a+b)) = i := by
            apply Fin.ext
            change a + (i.val - a) = i.val
            omega
          simpa [prodDiffRelProj, he] using hh.symm
      · rintro ⟨v, rfl⟩
        funext j
        simp [prodDiffRelProj, prodDiffPullback]
  · intro R _ m x h hx
    obtain ⟨i, hi⟩ := hx
    refine ⟨i, fun hz => hi (h _ ?_)⟩
    simpa [fermatGrad] using hz
  · intro R _ a b c d
    simp [matDet, List.finRange_succ, altSign, deleteRow0Col, Fin.succ]
    ring
  · intro R _ n c u t hc hn
    refine ⟨?_, by omega⟩
    rw [triangular_det]
    · have he : (fun i : Fin n => blowupChartJac n c u t i i) =
          (fun i => if i.val < n - c + 1 then 1 else u) := by
        funext i
        simp [blowupChartJac, Nat.lt_succ_iff]
      rw [show (∏ i : Fin n, blowupChartJac n c u t i i) =
        (∏ i : Fin n, if i.val < n - c + 1 then 1 else u) from congrArg _ he,
        threshold_prod]
      congr 1
      omega
    · intro i j hij
      unfold blowupChartJac
      split_ifs <;> first | rfl | omega
  · intro R _ k h hk
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => simpa [powerMapDeriv] using h
      | succ k => simp [powerMapDeriv, zero_pow (Nat.succ_ne_zero _)]
  · intro g1 g2 d ram hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h
      simp [riemannHurwitz] at h
      omega
    · intro _
      simp [riemannHurwitz]
      omega
    · intro hg h
      have hg' : 1 ≤ g2 - 1 := by omega
      have hh : (g1 : Int) = (d : Int) * ((g2 : Int) - 1) + 1 := by
        unfold riemannHurwitz at h
        push_cast at h
        linarith
      have he : g1 = d * (g2 - 1) + 1 := by
        exact_mod_cast (show (g1 : Int) = ((d * (g2 - 1) + 1 : Nat) : Int) by
          push_cast [Nat.cast_sub (show 1 ≤ g2 by omega)]
          exact hh)
      refine ⟨he, ?_, ?_⟩
      · have hm := Nat.mul_le_mul_right (g2 - 1) hd
        omega
      · constructor
        · intro eq
          by_contra hne
          have hm := Nat.mul_le_mul_right (g2 - 1) (show 2 ≤ d by omega)
          omega
        · intro eq
          simp [eq] at he
          omega
    · intro hr h
      unfold riemannHurwitz at h
      omega
  · intro m g d
    simp only [projSpaceCanonDeg, curveCanonDeg, hypersurfaceCanonDeg]
    omega
