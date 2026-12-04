import OMAStatements.S_mo_181577
namespace OMA.X_mo_181577
open OMA.S_mo_181577 Finset Polynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

theorem sphere (c : Fin n → F) (e : ℕ) :
    #{r : Fin n → F | hammingDist c r = e} = n.choose e * (Fintype.card F - 1) ^ e := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun r => ({i | c i ≠ r i} : Finset (Fin n)))
    (t := powersetCard e univ)]
  · have hfib : ∀ s ∈ powersetCard e (univ : Finset (Fin n)),
        #{r ∈ ({r : Fin n → F | hammingDist c r = e} : Finset _) |
          ({i | c i ≠ r i} : Finset (Fin n)) = s} = (Fintype.card F - 1) ^ e := by
      intro s hs
      rw [mem_powersetCard] at hs
      have heq : ({r ∈ ({r : Fin n → F | hammingDist c r = e} : Finset _) |
          ({i | c i ≠ r i} : Finset (Fin n)) = s}) =
          Fintype.piFinset (fun i => if i ∈ s then univ.erase (c i) else {c i}) := by
        ext r
        simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨-, hs'⟩ i
          have hi : i ∈ s ↔ c i ≠ r i := by rw [← hs']; simp
          split_ifs with h
          · rw [mem_erase]; exact ⟨fun h' => (hi.mp h) h'.symm, mem_univ _⟩
          · rw [mem_singleton]; by_contra h'; exact h (hi.mpr (Ne.symm h'))
        · intro h
          have hs' : ({i | c i ≠ r i} : Finset (Fin n)) = s := by
            ext i
            simp only [mem_filter, mem_univ, true_and]
            have := h i
            split_ifs at this with hi
            · rw [mem_erase] at this; exact ⟨fun _ => hi, fun _ => Ne.symm this.1⟩
            · rw [mem_singleton] at this; exact ⟨fun h' => absurd this.symm h', fun h' => absurd h' hi⟩
          refine ⟨?_, hs'⟩
          change #({i | c i ≠ r i} : Finset (Fin n)) = e
          rw [hs', hs.2]
      rw [heq, Fintype.card_piFinset]
      have : ∀ i, #(if i ∈ s then univ.erase (c i) else ({c i} : Finset F)) =
          if i ∈ s then Fintype.card F - 1 else 1 := by
        intro i; split_ifs
        · rw [card_erase_of_mem (mem_univ _), card_univ]
        · rfl
      simp only [this]
      rw [prod_ite_mem, univ_inter, prod_const, hs.2]
    rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
    rw [mem_coe, mem_powersetCard]
    exact ⟨subset_univ _, hr⟩

theorem ball (c : Fin n → F) (e : ℕ) :
    #{r : Fin n → F | hammingDist c r ≤ e} =
      ∑ i ∈ range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun r => hammingDist c r) (t := range (e + 1))]
  · apply sum_congr rfl
    intro i hi
    rw [← sphere c i, filter_filter]
    congr 1
    ext r
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_range] at hi
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ Nat.lt_succ_iff.mp hi, h⟩
  · intro r hr
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hr
    simp only [coe_range, Set.mem_Iio]
    omega

theorem dc (A : Set (Fin n → F)) (Q : (Fin n → F) → (Fin n → F) → Prop) [∀ c r, Decidable (Q c r)]
    (K : ℕ) (hK : ∀ c, #{r : Fin n → F | Q c r} = K) :
    ∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ A ∧ Q c r} = A.ncard * K := by
  classical
  have h1 : ∀ r, Set.ncard {c : Fin n → F | c ∈ A ∧ Q c r} =
      ∑ c : Fin n → F, if c ∈ A ∧ Q c r then 1 else 0 := by
    intro r
    rw [← card_filter, ← Set.ncard_coe_finset]
    congr 1; ext c; simp
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ c : Fin n → F, (∑ r : Fin n → F, if c ∈ A ∧ Q c r then 1 else 0) =
      if c ∈ A then K else 0 := by
    intro c
    by_cases h : c ∈ A
    · simp only [h, true_and, if_true]; rw [← hK c, card_filter]
    · simp [h]
  simp only [h2]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
  congr 1
  rw [← Set.ncard_coe_finset]; congr 1; ext c; simp

theorem rs_card (k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hk : k + 1 ≤ n) :
    (RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  classical
  let g : degreeLT F (k + 1) → (Fin n → F) := fun p i => (p : F[X]).eval (α i)
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    apply eq_of_degree_sub_lt_of_eval_index_eq (s := (univ : Finset (Fin n))) (v := α)
    · exact hα.injOn
    · have hp := mem_degreeLT.mp p.2
      have hq := mem_degreeLT.mp q.2
      calc ((p : F[X]) - q).degree ≤ max (p : F[X]).degree (q : F[X]).degree := degree_sub_le _ _
        _ < ((k + 1 : ℕ) : WithBot ℕ) := max_lt hp hq
        _ ≤ (#(univ : Finset (Fin n)) : WithBot ℕ) := by
          rw [card_univ, Fintype.card_fin]; exact_mod_cast hk
    · intro i _; exact congrFun hpq i
  have hrange : RS n k α = Set.range g := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      exact ⟨⟨p, mem_degreeLT.mpr hp⟩, funext fun i => (hc i).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, mem_degreeLT.mp p.2, fun i => rfl⟩
  rw [hrange, Set.ncard_range_of_injective hg,
    Nat.card_congr (degreeLTEquiv F (k + 1)).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

end OMA.X_mo_181577

open OMA.X_mo_181577 in
theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hk
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  constructor
  · rw [← Nat.cast_sum, dc _ _ _ (fun c => ball c e), rs_card k α hα hk]
    push_cast [Nat.cast_sub hq]
    rfl
  · rw [← Nat.cast_sum, dc _ _ _ (fun c => sphere c e), rs_card k α hα hk]
    push_cast [Nat.cast_sub hq]
    rfl
