import OMAStatements.S_mo_181577

namespace OMA.P_mo_181577

open OMA.S_mo_181577 Polynomial
open scoped BigOperators

private lemma card_RS {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    (RS n k α).ncard = Fintype.card F ^ (k + 1) := by
  let ev : (Fin (k + 1) → F) → (Fin n → F) := fun coeff i =>
    ∑ j : Fin (k + 1), coeff j * α i ^ j.val
  have hrange : Set.range ev = RS n k α := by
    ext c
    constructor
    · rintro ⟨coeff, rfl⟩
      let p : F[X] := ∑ j : Fin (k + 1), C (coeff j) * X ^ j.val
      refine ⟨p, ?_, ?_⟩
      · refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        have hle : (Finset.univ : Finset (Fin (k + 1))).sup
            (fun j => (C (coeff j) * X ^ j.val).degree) ≤ (k : WithBot ℕ) :=
          Finset.sup_le fun j _ => le_trans (Polynomial.degree_C_mul_X_pow_le j.val (coeff j))
            (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt))
        exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
      · intro i
        simp only [ev, p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
    · rintro ⟨p, hdeg, heval⟩
      refine ⟨fun j => p.coeff j.val, ?_⟩
      funext i
      rw [heval i]
      have hlen : p.natDegree < k + 1 ∨ p = 0 := by
        by_cases hp : p = 0
        · exact Or.inr hp
        · left
          rw [Polynomial.degree_eq_natDegree hp] at hdeg
          exact WithBot.coe_lt_coe.mp hdeg
      rcases hlen with hlt | rfl
      · simp only [ev]
        rw [Polynomial.eval_eq_sum_range' hlt]
        exact Fin.sum_univ_eq_sum_range (fun j => p.coeff j * α i ^ j) (k + 1)
      · simp [ev]
  have hinj : Function.Injective ev := by
    intro c₁ c₂ heq
    let p : F[X] := ∑ j : Fin (k + 1), C (c₁ j - c₂ j) * X ^ j.val
    have hdeg : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      have hle : (Finset.univ : Finset (Fin (k + 1))).sup
          (fun j => (C (c₁ j - c₂ j) * X ^ j.val).degree) ≤ (k : WithBot ℕ) :=
        Finset.sup_le fun j _ => le_trans (Polynomial.degree_C_mul_X_pow_le j.val _)
          (WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp j.isLt))
      exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self k))
    have hzero : p = 0 := by
      by_contra hp
      have hroots : ∀ i : Fin n, α i ∈ p.roots := by
        intro i
        rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def]
        have hi := congrFun heq i
        simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hi
      have hcard_le : n ≤ p.roots.card := by
        have hsub : Finset.univ.image α ⊆ p.roots.toFinset := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Multiset.mem_toFinset.mpr (hroots i)
        calc
          n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
          _ = (Finset.univ.image α).card := (Finset.card_image_of_injective _ hα).symm
          _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ p.roots.card := Multiset.toFinset_card_le _
      have hdeg_lt : p.natDegree < k + 1 := by
        rw [Polynomial.degree_eq_natDegree hp] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
      have hcard_roots : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
      omega
    funext j
    have hcoeff := congrArg (fun q : F[X] => q.coeff j.val) hzero
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hcoeff
    have hsum : (∑ x : Fin (k + 1), if j.val = x.val then c₁ x - c₂ x else 0) =
        c₁ j - c₂ j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        rw [if_neg (fun h => hxj (Fin.ext h.symm))]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    rw [hsum] at hcoeff
    exact sub_eq_zero.mp hcoeff
  rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin]

private lemma card_hamming_sphere {F : Type} [Fintype F] [DecidableEq F]
    (n e : ℕ) (c : Fin n → F) :
    (Finset.univ.filter fun r : Fin n → F => hammingDist c r = e).card =
      n.choose e * (Fintype.card F - 1) ^ e := by
  let supp : (Fin n → F) → Finset (Fin n) := fun r =>
    Finset.univ.filter fun i => c i ≠ r i
  have hpart : (Finset.univ.filter fun r : Fin n → F => hammingDist c r = e) =
      ((Finset.univ : Finset (Fin n)).powersetCard e).biUnion fun s =>
        Finset.univ.filter fun r : Fin n → F => supp r = s := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro h
      refine ⟨supp r, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
  rw [hpart, Finset.card_biUnion]
  · have heach : ∀ s ∈ (Finset.univ : Finset (Fin n)).powersetCard e,
        (Finset.univ.filter fun r : Fin n → F => supp r = s).card =
          (Fintype.card F - 1) ^ e := by
      intro s hs
      have hscard : s.card = e := (Finset.mem_powersetCard.mp hs).2
      let equiv : {r : Fin n → F // supp r = s} ≃ ((i : s) → {x : F // x ≠ c i.val}) :=
        { toFun := fun r i => ⟨r.1 i.val, by
            have hi : i.val ∈ supp r.1 := by rw [r.2]; exact i.2
            exact Ne.symm (Finset.mem_filter.mp hi).2⟩
          invFun := fun g => ⟨fun i => if h : i ∈ s then (g ⟨i, h⟩).1 else c i, by
            ext i
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ s
            · simp only [hi, iff_true]
              exact Ne.symm (g ⟨i, hi⟩).2
            · simp [hi]⟩
          left_inv := fun r => by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ s
            · simp [dif_pos hi]
            · simp only [dif_neg hi]
              have hnot : i ∉ supp r.1 := by rw [r.2]; exact hi
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              exact hnot
          right_inv := fun g => by
            funext i
            apply Subtype.ext
            simp }
      rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_pi]
      have hterm : ∀ i : s, Fintype.card {x : F // x ≠ c i.val} = Fintype.card F - 1 := by
        intro i
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hscard]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [Finset.mem_filter] at hr₁ hr₂
    exact hne (hr₁.2.symm.trans hr₂.2)

theorem solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hkn
  classical
  let RSfin : Finset (Fin n → F) := Finset.univ.filter fun c => c ∈ RS n k α
  have hRS_card : RSfin.card = Fintype.card F ^ (k + 1) := by
    have hcoe : (RSfin : Set (Fin n → F)) = RS n k α := by
      ext c
      simp [RSfin]
    rw [← Set.ncard_coe_finset, hcoe]
    exact card_RS n k α hα hkn
  have hsphere : ∀ i : ℕ,
      (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = i} : ℚ)) =
        (Fintype.card F : ℚ) ^ (k + 1) * ((n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i) := by
    intro i
    have hnat : (∑ r : Fin n → F,
          (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card) =
        Fintype.card F ^ (k + 1) * (n.choose i * (Fintype.card F - 1) ^ i) := by
      have h1 : (∑ r : Fin n → F,
            (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card) =
          ∑ r : Fin n → F, ∑ c ∈ RSfin, if hammingDist c r = i then 1 else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext c
        simp [RSfin]
      rw [h1, Finset.sum_comm]
      have h2 : ∀ c ∈ RSfin, (∑ r : Fin n → F, if hammingDist c r = i then 1 else 0) =
          n.choose i * (Fintype.card F - 1) ^ i := by
        intro c _
        rw [Finset.sum_boole, Nat.cast_id]
        exact card_hamming_sphere n i c
      rw [Finset.sum_congr rfl h2, Finset.sum_const, hRS_card, smul_eq_mul]
    have hrew : ∀ r : Fin n → F,
        Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = i} =
          (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card := by
      intro r
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp
    simp_rw [hrew]
    have hq_ge : 1 ≤ Fintype.card F := Fintype.card_pos
    have hcast : ((∑ r : Fin n → F,
          (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card : ℕ) : ℚ) =
        ((Fintype.card F ^ (k + 1) * (n.choose i * (Fintype.card F - 1) ^ i) : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hq_ge] at hcast
    exact hcast
  constructor
  · congr 1
    have hball : ∀ r : Fin n → F,
        (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r ≤ e} : ℚ) =
          ∑ i ∈ Finset.range (e + 1),
            (Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = i} : ℚ) := by
      intro r
      have hnat : (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r ≤ e).card =
          ∑ i ∈ Finset.range (e + 1),
            (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card := by
        have hunion : (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r ≤ e) =
            (Finset.range (e + 1)).biUnion fun i =>
              Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_range]
          constructor
          · rintro ⟨hc, hle⟩
            exact ⟨hammingDist c r, Nat.lt_succ_of_le hle, hc, rfl⟩
          · rintro ⟨i, hi, hc, heq⟩
            exact ⟨hc, by omega⟩
        rw [hunion, Finset.card_biUnion]
        intro i₁ _ i₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro c hc₁ hc₂
        simp only [Finset.mem_filter] at hc₁ hc₂
        exact hne (hc₁.2.2.symm.trans hc₂.2.2)
      have hrew1 : Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r ≤ e} =
          (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r ≤ e).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
      have hrew2 : ∀ i : ℕ,
          Set.ncard {c : Fin n → F | c ∈ RS n k α ∧ hammingDist c r = i} =
            (Finset.univ.filter fun c : Fin n → F => c ∈ RS n k α ∧ hammingDist c r = i).card := by
        intro i; rw [← Set.ncard_coe_finset]; congr 1; ext c; simp
      rw [hrew1]
      simp_rw [hrew2]
      exact_mod_cast hnat
    simp_rw [hball]
    rw [Finset.sum_comm]
    simp_rw [hsphere]
    rw [← Finset.mul_sum]
  · rw [hsphere e]

end OMA.P_mo_181577

theorem OMA.solution : type_of% @OMA.S_mo_181577.main :=
  OMA.P_mo_181577.solution
