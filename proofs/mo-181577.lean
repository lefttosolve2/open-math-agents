import OMAStatements.S_mo_181577
import Mathlib

open Finset in
theorem OMA.sphere_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (n e : ℕ)
    (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r = e)).card
      = n.choose e * (Fintype.card F - 1) ^ e := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun r : Fin n → F => hammingDist c r = e))
    (t := powersetCard e (univ : Finset (Fin n)))
    (f := fun r : Fin n → F => univ.filter (fun i => c i ≠ r i))
    (by
      intro r hr
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hr
      simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
      exact hr)
  rw [hfib]
  have hS : ∀ S ∈ powersetCard e (univ : Finset (Fin n)),
      ((univ.filter (fun r : Fin n → F => hammingDist c r = e)).filter
        (fun r => univ.filter (fun i => c i ≠ r i) = S)).card = (Fintype.card F - 1) ^ e := by
    intro S hSm
    have hSc : S.card = e := (mem_powersetCard.mp hSm).2
    have hEq : (univ.filter (fun r : Fin n → F => hammingDist c r = e)).filter
        (fun r => univ.filter (fun i => c i ≠ r i) = S)
        = Fintype.piFinset (fun i => if i ∈ S then univ.erase (c i) else {c i}) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, hf⟩ i
        by_cases hi : i ∈ S
        · rw [if_pos hi]
          rw [← hf] at hi
          simp only [mem_filter, mem_univ, true_and] at hi
          simp only [mem_erase, mem_univ, and_true]
          exact fun h => hi h.symm
        · rw [if_neg hi]
          rw [← hf] at hi
          simp only [mem_filter, mem_univ, true_and, not_not] at hi
          simp only [mem_singleton]
          exact hi.symm
      · intro h
        have hf : univ.filter (fun i => c i ≠ r i) = S := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          have hi := h i
          by_cases hiS : i ∈ S
          · rw [if_pos hiS] at hi
            simp only [mem_erase, mem_univ, and_true] at hi
            exact ⟨fun _ => hiS, fun _ h' => hi h'.symm⟩
          · rw [if_neg hiS] at hi
            simp only [mem_singleton] at hi
            exact ⟨fun h' => absurd hi.symm h', fun h' => absurd h' hiS⟩
        refine ⟨?_, hf⟩
        show (univ.filter (fun i => c i ≠ r i)).card = e
        rw [hf, hSc]
    rw [hEq, Fintype.card_piFinset]
    have hterm : ∀ i : Fin n, (if i ∈ S then univ.erase (c i) else ({c i} : Finset F)).card
        = if i ∈ S then (Fintype.card F - 1) else 1 := by
      intro i
      by_cases hi : i ∈ S
      · simp [hi, card_erase_of_mem, Finset.card_univ]
      · simp [hi]
    rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hSc]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

open Finset in
theorem OMA.ball_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (n e : ℕ)
    (c : Fin n → F) :
    (univ.filter (fun r : Fin n → F => hammingDist c r ≤ e)).card
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := univ.filter (fun r : Fin n → F => hammingDist c r ≤ e))
    (t := range (e + 1))
    (f := fun r : Fin n → F => hammingDist c r)
    (by
      intro r hr
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hr
      simp only [mem_coe, mem_range]
      omega)
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← OMA.sphere_card n i c]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and]
  have := mem_range.mp hi
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨by omega, h⟩

theorem OMA.rs_card {F : Type} [Field F] [Fintype F] [DecidableEq F] (n k : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    Set.ncard (OMA.S_mo_181577.RS n k α) = Fintype.card F ^ (k + 1) := by
  classical
  let g : Polynomial.degreeLT F (k + 1) → (Fin n → F) := fun p i => p.1.eval (α i)
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    have hp := Polynomial.mem_degreeLT.mp p.2
    have hq := Polynomial.mem_degreeLT.mp q.2
    have hcard : ((k + 1 : ℕ) : WithBot ℕ) ≤ ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hk
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin n))
      (hα.injOn) (lt_of_lt_of_le hp hcard) (lt_of_lt_of_le hq hcard) ?_
    intro i _
    exact congrFun hpq i
  have hrange : OMA.S_mo_181577.RS n k α = Set.range g := by
    ext c
    change (∃ p : Polynomial F, p.degree < ((k + 1 : ℕ) : WithBot ℕ) ∧ ∀ i, c i = p.eval (α i))
      ↔ c ∈ Set.range g
    rw [Set.mem_range]
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, Polynomial.mem_degreeLT.mpr hp⟩, funext fun i => (hc i).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, Polynomial.mem_degreeLT.mp p.2, fun i => rfl⟩
  rw [hrange, Set.ncard_range_of_injective hg,
    Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

theorem OMA.double_count {F : Type} [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    (C : Set (Fin n → F)) (P : (Fin n → F) → (Fin n → F) → Prop) [∀ c r, Decidable (P c r)]
    (V : ℕ) (hV : ∀ c, (Finset.univ.filter (fun r : Fin n → F => P c r)).card = V) :
    ∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ C ∧ P c r} = Set.ncard C * V := by
  classical
  have h1 : ∀ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ C ∧ P c r}
      = ∑ c : Fin n → F, if c ∈ C then (if P c r then 1 else 0) else 0 := by
    intro r
    have hset : {c : Fin n → F | c ∈ C ∧ P c r}.toFinset
        = Finset.univ.filter (fun c : Fin n → F => c ∈ C ∧ P c r) := by
      ext c
      simp
    rw [Set.ncard_eq_toFinset_card', hset, Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro c _
    by_cases hc : c ∈ C <;> simp [hc]
  rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_comm]
  have h2 : ∀ c : Fin n → F, (∑ r : Fin n → F, if c ∈ C then (if P c r then 1 else 0) else 0)
      = if c ∈ C then V else 0 := by
    intro c
    by_cases hc : c ∈ C
    · simp only [hc, if_true]
      rw [← hV c, Finset.card_eq_sum_ones, Finset.sum_filter]
    · simp [hc]
  rw [Finset.sum_congr rfl (fun c _ => h2 c), ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, Set.ncard_eq_toFinset_card']
  congr 2
  ext c
  simp

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have hB := OMA.double_count n (OMA.S_mo_181577.RS n k α)
    (fun c r : Fin n → F => hammingDist c r ≤ e) _ (fun c => OMA.ball_card n e c)
  have hS := OMA.double_count n (OMA.S_mo_181577.RS n k α)
    (fun c r : Fin n → F => hammingDist c r = e) _ (fun c => OMA.sphere_card n e c)
  rw [OMA.rs_card n k α hα hk] at hB hS
  constructor
  · congr 1
    have := congrArg (fun m : ℕ => (m : ℚ)) hB
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hcast] at this
    exact this
  · congr 1
    have := congrArg (fun m : ℕ => (m : ℚ)) hS
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hcast] at this
    exact this
