-- Adapted from lefttosolve2/open-math-agents#68157 (Apache-2.0); modified.
import OMAStatements.S_mo_258376
import Mathlib

namespace OMA.P258376

open OMA.S_mo_258376
open Filter
open scoped Topology


private theorem criterion {K : Type} [Field K] {N : ℕ} (A B : Matrix.GeneralLinearGroup (Fin N) K)
    (a b : Fin N → K) (s : Finset (Fin N)) :
    success A B a b s ↔ a = b ∧ ∀ i, i ∉ s → a i = 0 := by
  have inj (M : Matrix.GeneralLinearGroup (Fin N) K) : Function.Injective M.val.mulVec := by
    intro x y h
    have h' := congrArg (M⁻¹.val.mulVec) h
    simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using h'
  constructor
  · rintro ⟨r,hr,hA,hB⟩
    obtain rfl := inj A hA
    exact ⟨inj B hB,hr⟩
  · rintro ⟨rfl,hr⟩; exact ⟨a,hr,rfl,rfl⟩

private theorem formula {N : ℕ} (k : ℕ) (a b : Fin N → ℚ) :
    prob k a b = (if a = b ∧ (supp a).card ≤ k then
      (((N - (supp a).card).choose (k - (supp a).card) : ℕ) : ℝ) / N.choose k else 0) := by
  classical
  by_cases e : a = b
  · subst b
    by_cases h : (supp a).card ≤ k
    · simp [prob,h, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) h]
    · have emp : (Finset.univ.powersetCard k).filter (supp a ⊆ ·) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro s hs
        obtain ⟨hs,hsub⟩ := Finset.mem_filter.mp hs
        exact h ((Finset.card_le_card hsub).trans_eq (Finset.mem_powersetCard.mp hs).2)
      simp [prob,h,emp]
  · simp [prob,e]

private theorem small {N k : ℕ} (hn : 0 < N) (hk : k ≤ N) (a b : Fin N → ℚ)
    (hnz : ¬(a = 0 ∧ b = 0)) : prob k a b ≤ (k:ℝ)/N := by
  classical
  by_cases same : a = b
  · subst b
    have ha : a ≠ 0 := fun h => hnz ⟨h,h⟩
    obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by contrapose! ha; funext i; exact ha i
    cases k with
    | zero =>
      have hp : 0 < (supp a).card := Finset.card_pos.mpr ⟨i,by simp [supp,hi]⟩
      simp [formula, hp.ne']
    | succ j =>
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have incl : ((Finset.univ.powersetCard (j+1)).filter (fun s => a = a ∧ supp a ⊆ s)) ⊆
          ((Finset.univ.powersetCard (j+1)).filter (({i}:Finset (Fin (m+1))) ⊆ ·)) := by
        intro s hs
        obtain ⟨hs,_,hsu⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hs,Finset.singleton_subset_iff.mpr (hsu (by simp [supp,hi]))⟩
      have hc := Finset.card_le_card incl
      rw [Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simp)] at hc
      simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton,Nat.add_one_sub_one] at hc
      have he := Nat.add_one_mul_choose_eq m j
      unfold prob
      apply (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk) (by positivity)).mpr
      have e : m.choose j * (m+1) = (j+1)*(m+1).choose (j+1) := by simpa only [mul_comm] using he
      have final := (Nat.mul_le_mul_right (m+1) hc).trans_eq e
      norm_cast
      simpa only [true_and, eq_self] using final
  · simp [formula, same]; positivity

theorem main : (∀ (N k : ℕ) (A B : Matrix.GeneralLinearGroup (Fin N) ℚ) (a b : Fin N → ℚ),
      (∀ s, (success A B a b s ↔ a = b ∧ supp a ⊆ s) ∧
        (success (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) A)
          (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) B) (fun i => (a i : ℝ))
          (fun i => (b i : ℝ)) s ↔ success A B a b s)) ∧
      prob k a b = (if a = b ∧ (supp a).card ≤ k then
        (((N - (supp a).card).choose (k - (supp a).card) : ℕ) : ℝ) / N.choose k else 0)) ∧
    (∀ (N k : ℕ → ℕ) (a b : (n : ℕ) → Fin (N n) → ℚ),
      (∀ᶠ n in atTop, 0 < N n ∧ k n ≤ N n) →
      Tendsto (fun n => (k n : ℝ) / (N n : ℝ)) atTop (𝓝 0) →
      ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ε ≤ prob (k n) (a n) (b n)) ↔
        ∀ᶠ n in atTop, a n = 0 ∧ b n = 0)) := by
  classical
  constructor
  · intro N k A B a b
    refine ⟨fun s => ?_, formula k a b⟩
    have eqr : (fun i => (a i : ℝ)) = (fun i => (b i : ℝ)) ↔ a = b := by
      constructor
      · intro e; funext i; exact_mod_cast congrFun e i
      · rintro rfl; rfl
    rw [criterion, criterion, eqr]
    have sup : (∀ i, i ∉ s → a i = 0) ↔ supp a ⊆ s := by
      simp only [supp, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact forall_congr' fun i => not_imp_comm
    simp [sup]
  · intro N k a b domain rate
    constructor
    · rintro ⟨ε,hε,hp⟩
      filter_upwards [domain,hp,rate.eventually_lt_const hε] with n hn hlo hhi
      by_contra h
      linarith [small hn.1 hn.2 (a n) (b n) h]
    · intro hz
      refine ⟨1,one_pos,?_⟩
      filter_upwards [domain,hz] with n hn h
      rw [h.1,h.2,formula]
      simp [supp, (show (N n).choose (k n) ≠ 0 from (Nat.choose_pos hn.2).ne')]

end OMA.P258376

theorem OMA.solution : type_of% @OMA.S_mo_258376.main := OMA.P258376.main
