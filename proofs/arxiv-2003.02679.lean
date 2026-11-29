import OMAStatements.S_arxiv_2003_02679

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_02679.main := by
  intro k n c hc hn
  split_ifs with hT
  · set s := (∑ i, c i) - n with hs
    have hlast : (∑ i, c i) = (∑ i : Fin k, c i.castSucc) + c (Fin.last k) :=
      Fin.sum_univ_castSucc c
    have hsc : ∀ i, s ≤ c i := by
      intro i
      have : c (Fin.last k) ≤ c i := hc (Fin.le_last i)
      omega
    have key1 : ∀ a : Fin (k + 1) → ℕ, (∀ i, a i ≤ c i) →
        ∑ i, (c i - a i) = (∑ i, c i) - ∑ i, a i :=
      fun a ha => Finset.sum_tsub_distrib _ (fun i _ => ha i)
    have hb_le : ∀ b : Fin (k + 1) → ℕ, ∑ i, b i = s → ∀ i, b i ≤ c i := by
      intro b hb i
      have : b i ≤ ∑ j, b j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (b j)) (Finset.mem_univ i)
      exact le_trans (hb ▸ this) (hsc i)
    let e : {a : Fin (k + 1) → ℕ // (∀ i, a i ≤ c i) ∧ ∑ i, a i = n} ≃
        {b : Fin (k + 1) → ℕ // ∑ i, b i = s} :=
      { toFun := fun a => ⟨fun i => c i - a.1 i, by rw [key1 a.1 a.2.1, a.2.2]⟩
        invFun := fun b => ⟨fun i => c i - b.1 i, fun i => Nat.sub_le _ _, by
          rw [key1 b.1 (hb_le b.1 b.2), b.2]; omega⟩
        left_inv := fun a => by
          apply Subtype.ext; funext i; exact Nat.sub_sub_self (a.2.1 i)
        right_inv := fun b => by
          apply Subtype.ext; funext i; exact Nat.sub_sub_self (hb_le b.1 b.2 i) }
    rw [Nat.card_congr (e.trans (Sym.equivNatSumOfFintype (Fin (k + 1)) s).symm),
      Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin,
      show k + 1 + s - 1 = k + s by omega, Nat.choose_symm_add]
  · rw [Nat.card_eq_zero]
    left
    constructor
    rintro ⟨a, ha, hsum⟩
    apply hT
    rw [← hsum]
    exact Finset.sum_le_sum (fun i _ => ha i)
