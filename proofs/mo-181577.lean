import OMAStatements.S_mo_181577
import Mathlib

open Finset in
lemma OMA_sphere {F : Type} [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    #{r : Fin n → F | hammingDist c r = e} = n.choose e * (Fintype.card F - 1) ^ e := by
  classical
  have hmaps : ((univ.filter (fun r : Fin n → F => hammingDist c r = e) :
      Finset (Fin n → F)) : Set (Fin n → F)).MapsTo
      (fun r => univ.filter (fun i => c i ≠ r i)) (powersetCard e (univ : Finset (Fin n))) := by
    intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    exact hr
  rw [card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ s ∈ powersetCard e (univ : Finset (Fin n)),
      #{r ∈ (univ.filter (fun r : Fin n → F => hammingDist c r = e)) |
        univ.filter (fun i => c i ≠ r i) = s} = (Fintype.card F - 1) ^ e := by
    intro s hs
    rw [mem_powersetCard] at hs
    have hEq : {r ∈ (univ.filter (fun r : Fin n → F => hammingDist c r = e)) |
        univ.filter (fun i => c i ≠ r i) = s}
        = Fintype.piFinset (fun i => if i ∈ s then univ.erase (c i) else {c i}) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, h2⟩ i
        by_cases hi : i ∈ s
        · rw [if_pos hi]
          rw [← h2] at hi
          simp only [mem_filter, mem_univ, true_and] at hi
          simp only [mem_erase, mem_univ, and_true]
          exact fun h => hi h.symm
        · rw [if_neg hi]
          rw [← h2] at hi
          simp only [mem_filter, mem_univ, true_and, not_not] at hi
          simp only [mem_singleton]
          exact hi.symm
      · intro h
        have h2 : univ.filter (fun i => c i ≠ r i) = s := by
          ext i
          simp only [mem_filter, mem_univ, true_and]
          have := h i
          by_cases hi : i ∈ s
          · rw [if_pos hi] at this
            simp only [mem_erase, mem_univ, and_true] at this
            exact ⟨fun _ => hi, fun _ h' => this h'.symm⟩
          · rw [if_neg hi] at this
            simp only [mem_singleton] at this
            exact ⟨fun h' => absurd this.symm h', fun h' => absurd h' hi⟩
        refine ⟨?_, h2⟩
        unfold hammingDist
        rw [h2]; exact hs.2
    rw [hEq, Fintype.card_piFinset]
    have hc : ∀ i : Fin n, #(if i ∈ s then univ.erase (c i) else ({c i} : Finset F))
        = if i ∈ s then (Fintype.card F - 1) else 1 := by
      intro i
      split_ifs
      · rw [card_erase_of_mem (mem_univ _), card_univ]
      · rw [card_singleton]
    rw [prod_congr rfl (fun i _ => hc i), prod_ite, prod_const, prod_const_one, mul_one]
    congr 1
    rw [← hs.2]; congr 1; ext i; simp
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

open Finset in
lemma OMA_ball {F : Type} [Fintype F] [DecidableEq F] (n e : ℕ) (c : Fin n → F) :
    #{r : Fin n → F | hammingDist c r ≤ e}
      = ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  have hmaps : ((univ.filter (fun r : Fin n → F => hammingDist c r ≤ e) :
      Finset (Fin n → F)) : Set (Fin n → F)).MapsTo
      (fun r => hammingDist c r) (range (e + 1)) := by
    intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hr
    simp only [mem_coe, mem_range]
    omega
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← OMA_sphere n i c]
  congr 1
  ext r
  simp only [mem_filter, mem_univ, true_and]
  rw [mem_range] at hi
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

lemma OMA_card_RS {F : Type} [Field F] [Fintype F] (n k : ℕ) (α : Fin n → F)
    (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    (OMA.S_mo_181577.RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  classical
  have h1 : OMA.S_mo_181577.RS n k α = (fun (p : Polynomial F) => fun i => p.eval (α i)) ''
      (Polynomial.degreeLT F (k + 1) : Set (Polynomial F)) := by
    ext c
    simp only [OMA.S_mo_181577.RS, Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe,
      Polynomial.mem_degreeLT]
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨p, hp, funext (fun i => (hc i).symm)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, fun i => rfl⟩
  have hinj : Set.InjOn (fun (p : Polynomial F) => fun i => p.eval (α i))
      (Polynomial.degreeLT F (k + 1) : Set (Polynomial F)) := by
    intro p hp q hq hpq
    simp only [SetLike.mem_coe, Polynomial.mem_degreeLT] at hp hq
    have hcard : ((k + 1 : ℕ) : WithBot ℕ) ≤ ((Finset.univ : Finset (Fin n)).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]; exact_mod_cast hk
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.univ : Finset (Fin n)) (v := α)
      (hα.injOn) (lt_of_lt_of_le hp hcard) (lt_of_lt_of_le hq hcard) ?_
    intro i _
    exact congrFun hpq i
  rw [h1, Set.InjOn.ncard_image hinj, ← Nat.card_coe_set_eq]
  have h2 : Nat.card (Polynomial.degreeLT F (k + 1)) = Nat.card (Fin (k + 1) → F) :=
    Nat.card_congr (Polynomial.degreeLTEquiv F (k + 1)).toEquiv
  have h3 : Nat.card (Fin (k + 1) → F) = Fintype.card F ^ (k + 1) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact h2.trans h3

lemma OMA_double_count {V : Type} [Fintype V] (S : Set V) (P : V → V → Prop)
    [∀ c r, Decidable (P c r)] (N : ℕ)
    (h : ∀ c, (Finset.univ.filter (fun r => P c r)).card = N) :
    ∑ r : V, Set.ncard {c : V | c ∈ S ∧ P c r} = S.ncard * N := by
  classical
  have h1 : ∀ r : V, Set.ncard {c : V | c ∈ S ∧ P c r}
      = ∑ c ∈ S.toFinset, if P c r then 1 else 0 := by
    intro r
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext c
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ c ∈ S.toFinset, (∑ r : V, if P c r then 1 else 0) = N := by
    intro c _
    rw [← Finset.card_filter]; exact h c
  rw [Finset.sum_congr rfl h2, Finset.sum_const, Set.ncard_eq_toFinset_card', smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcast : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub hq, Nat.cast_one]
  have hRS := OMA_card_RS n k α hα hk
  constructor
  · congr 1
    have hd : ∑ r : Fin n → F, Set.ncard {c : Fin n → F |
        c ∈ OMA.S_mo_181577.RS n k α ∧ hammingDist c r ≤ e} = _ :=
      OMA_double_count (OMA.S_mo_181577.RS n k α) (fun c r => hammingDist c r ≤ e) _
        (fun c => OMA_ball n e c)
    rw [← Nat.cast_sum, hd, hRS]
    push_cast [hcast]
    rfl
  · congr 1
    have hd : ∑ r : Fin n → F, Set.ncard {c : Fin n → F |
        c ∈ OMA.S_mo_181577.RS n k α ∧ hammingDist c r = e} = _ :=
      OMA_double_count (OMA.S_mo_181577.RS n k α) (fun c r => hammingDist c r = e) _
        (fun c => OMA_sphere n e c)
    rw [← Nat.cast_sum, hd, hRS]
    push_cast [hcast]
    rfl
