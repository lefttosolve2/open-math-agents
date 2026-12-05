import OMAStatements.S_mo_98876
import Mathlib

open OMA.S_mo_98876

theorem OMA.cardsum98876 {t : ℕ} (p : Fin t → Prop) [DecidablePred p] :
    ((Finset.univ.filter p).card : ℚ) = ∑ i, if p i then (1 : ℚ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  rfl

theorem OMA.hist98876 {t : ℕ} (x : Fin t → ℕ) (i : Fin t) (j : ℕ) :
    ((Finset.univ.filter (fun i' => Function.update x i (x i - 1) i' = j)).card : ℚ)
      = move (fun r => ((Finset.univ.filter (fun i' => x i' = r)).card : ℚ)) (x i) j := by
  show ((Finset.univ.filter (fun i' => Function.update x i (x i - 1) i' = j)).card : ℚ)
    = ((Finset.univ.filter (fun i' => x i' = j)).card : ℚ)
      + (if x i - 1 = j then 1 else 0) - (if x i = j then 1 else 0)
  rw [OMA.cardsum98876, OMA.cardsum98876]
  have h : ∀ i' : Fin t, (if Function.update x i (x i - 1) i' = j then (1 : ℚ) else 0)
      = (if x i' = j then 1 else 0)
        + (if i' = i then ((if x i - 1 = j then 1 else 0) - (if x i = j then (1 : ℚ) else 0))
            else 0) := by
    intro i'
    by_cases hi : i' = i
    · subst hi
      rw [Function.update_self, if_pos rfl]
      ring
    · rw [Function.update_of_ne hi, if_neg hi, add_zero]
  rw [Finset.sum_congr rfl (fun i' _ => h i'), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
  ring

theorem OMA.den98876 {t : ℕ} (x : Fin t → ℕ) :
    ((active x).card : ℚ) = (t : ℚ) - ((Finset.univ.filter (fun i => x i = 0)).card : ℚ) := by
  have e1 := OMA.cardsum98876 (fun i : Fin t => 0 < x i)
  have e2 := OMA.cardsum98876 (fun i : Fin t => x i = 0)
  have e3 : (∑ i : Fin t, if 0 < x i then (1 : ℚ) else 0)
      + (∑ i : Fin t, if x i = 0 then (1 : ℚ) else 0) = (t : ℚ) := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin t, (if 0 < x i then (1 : ℚ) else 0) + (if x i = 0 then (1 : ℚ) else 0)
        = 1 := by
      intro i
      by_cases h : x i = 0
      · rw [if_neg (by omega), if_pos h, zero_add]
      · rw [if_pos (by omega), if_neg h, add_zero]
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    simp
  show ((Finset.univ.filter (fun i : Fin t => 0 < x i)).card : ℚ) = _
  linarith

theorem OMA.gen98876 (t s : ℕ) (payoff : ℚ → ℚ) : ∀ (k : ℕ) (x : Fin t → ℕ),
    (∀ i, x i ≤ s) → labeled payoff k x
      = bySize t s payoff k (fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    show payoff ((active x).card : ℚ)
      = payoff ((t : ℚ) - ((Finset.univ.filter (fun i => x i = 0)).card : ℚ))
    rw [OMA.den98876]
  | succ k ih =>
    intro x hx
    show (∑ i ∈ active x, labeled payoff k (Function.update x i (x i - 1)))
        / ((active x).card : ℚ)
      = (∑ r ∈ Finset.Icc 1 s, ((Finset.univ.filter (fun i => x i = r)).card : ℚ)
          * bySize t s payoff k
            (move (fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)) r))
        / ((t : ℚ) - ((Finset.univ.filter (fun i => x i = 0)).card : ℚ))
    rw [OMA.den98876]
    congr 1
    have hi : ∀ i ∈ active x, labeled payoff k (Function.update x i (x i - 1))
        = bySize t s payoff k
          (move (fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)) (x i)) := by
      intro i _
      have hupd : ∀ i', Function.update x i (x i - 1) i' ≤ s := by
        intro i'
        by_cases h : i' = i
        · subst h
          rw [Function.update_self]
          have := hx i'
          omega
        · rw [Function.update_of_ne h]
          exact hx i'
      rw [ih _ hupd]
      congr 1
      funext j
      exact OMA.hist98876 x i j
    rw [Finset.sum_congr rfl hi]
    have hact : ∀ i ∈ active x, 1 ≤ x i := fun i hi => (Finset.mem_filter.1 hi).2
    rw [← Finset.sum_fiberwise_of_maps_to (s := active x) (g := x) (t := Finset.Icc 1 s)
      (fun i hi => Finset.mem_Icc.2 ⟨hact i hi, hx i⟩)]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hc : ∀ i ∈ (active x).filter (fun i => x i = r),
        bySize t s payoff k
          (move (fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)) (x i))
        = bySize t s payoff k
          (move (fun r => ((Finset.univ.filter (fun i => x i = r)).card : ℚ)) r) := by
      intro i hi
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    congr 2
    apply congrArg Finset.card
    ext i
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [h]
      exact (Finset.mem_Icc.1 hr).1

theorem OMA.solution : type_of% @OMA.S_mo_98876.main := by
  intro t s k _ payoff
  rw [OMA.gen98876 t s payoff k (fun _ => s) (fun _ => le_rfl)]
  congr 1
  funext r
  by_cases h : s = r
  · simp [h]
  · simp [h]
