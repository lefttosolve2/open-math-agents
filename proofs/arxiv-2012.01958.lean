import OMAStatements.S_arxiv_2012_01958

open MvPolynomial OMA.S_arxiv_2012_01958

private lemma egz_prime {p : ℕ} (hp : p.Prime) (a : Fin (2 * p - 1) → ℕ) :
    ∃ S : Finset (Fin (2 * p - 1)), S.card = p ∧ p ∣ ∑ i ∈ S, a i := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  let f₁ : MvPolynomial (Fin (2 * p - 1)) (ZMod p) :=
    ∑ i : Fin (2 * p - 1), (X i) ^ (p - 1)
  let f₂ : MvPolynomial (Fin (2 * p - 1)) (ZMod p) :=
    ∑ i : Fin (2 * p - 1), C (a i : ZMod p) * (X i) ^ (p - 1)
  have hf₁_deg : f₁.totalDegree ≤ p - 1 := by
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    calc ((X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)) ^ (p - 1)).totalDegree
        ≤ (p - 1) * (X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)).totalDegree := totalDegree_pow _ _
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (by rw [totalDegree_X])
      _ = p - 1 := mul_one _
  have hf₂_deg : f₂.totalDegree ≤ p - 1 := by
    refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => ?_)
    calc (C (a i : ZMod p) * (X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)) ^ (p - 1)).totalDegree
        ≤ (C (a i : ZMod p)).totalDegree + ((X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)) ^ (p - 1)).totalDegree :=
          totalDegree_mul _ _
      _ = ((X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)) ^ (p - 1)).totalDegree := by
          rw [totalDegree_C, zero_add]
      _ ≤ (p - 1) * (X i : MvPolynomial (Fin (2 * p - 1)) (ZMod p)).totalDegree := totalDegree_pow _ _
      _ ≤ (p - 1) * 1 := Nat.mul_le_mul_left _ (by rw [totalDegree_X])
      _ = p - 1 := mul_one _
  have hdeg : f₁.totalDegree + f₂.totalDegree < Fintype.card (Fin (2 * p - 1)) := by
    rw [Fintype.card_fin]
    omega
  have hdvd : p ∣ Fintype.card { x : Fin (2 * p - 1) → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0 } :=
    char_dvd_card_solutions_of_add_lt p hdeg
  have h0_sol : eval (0 : Fin (2 * p - 1) → ZMod p) f₁ = 0 ∧
      eval (0 : Fin (2 * p - 1) → ZMod p) f₂ = 0 := by
    constructor
    · simp [f₁, map_sum, zero_pow (show p - 1 ≠ 0 by omega)]
    · simp [f₂, map_sum, zero_pow (show p - 1 ≠ 0 by omega)]
  have hcard_pos : 0 < Fintype.card { x : Fin (2 * p - 1) → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0 } :=
    Fintype.card_pos_iff.mpr ⟨⟨0, h0_sol⟩⟩
  have hcard_ge : p ≤ Fintype.card { x : Fin (2 * p - 1) → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0 } :=
    Nat.le_of_dvd hcard_pos hdvd
  have hcard_gt1 : 1 < Fintype.card { x : Fin (2 * p - 1) → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0 } := by
    omega
  obtain ⟨⟨x, hx₁, hx₂⟩, hxne⟩ :=
    Fintype.exists_ne_of_one_lt_card hcard_gt1
      (⟨0, h0_sol⟩ : { x : Fin (2 * p - 1) → ZMod p // eval x f₁ = 0 ∧ eval x f₂ = 0 })
  have hx_ne0 : x ≠ 0 := fun h => hxne (Subtype.ext h)
  let S : Finset (Fin (2 * p - 1)) := Finset.univ.filter (fun i => x i ≠ 0)
  have hpow_ind : ∀ i : Fin (2 * p - 1), (x i) ^ (p - 1) = if i ∈ S then 1 else 0 := by
    intro i
    by_cases hi : x i = 0
    · have hnot : i ∉ S := by simp [S, hi]
      rw [if_neg hnot, hi, zero_pow (by omega)]
    · have hmem : i ∈ S := by simp [S, hi]
      rw [if_pos hmem]
      exact ZMod.pow_card_sub_one_eq_one hi
  have hsum1 : (S.card : ZMod p) = 0 := by
    have h1 : eval x f₁ = ∑ i : Fin (2 * p - 1), (x i) ^ (p - 1) := by
      simp [f₁, map_sum]
    rw [h1] at hx₁
    simp_rw [hpow_ind] at hx₁
    simpa [Finset.sum_ite_mem, Finset.univ_inter] using hx₁
  have hsum2 : ((∑ i ∈ S, a i : ℕ) : ZMod p) = 0 := by
    have h2 : eval x f₂ = ∑ i : Fin (2 * p - 1), (a i : ZMod p) * (x i) ^ (p - 1) := by
      simp [f₂, map_sum]
    rw [h2] at hx₂
    simp_rw [hpow_ind] at hx₂
    simpa [Finset.sum_ite_mem, Finset.univ_inter, Nat.cast_sum] using hx₂
  have hdvd_card : p ∣ S.card := (ZMod.natCast_eq_zero_iff S.card p).mp hsum1
  have hdvd_sum : p ∣ ∑ i ∈ S, a i := (ZMod.natCast_eq_zero_iff (∑ i ∈ S, a i) p).mp hsum2
  have hS_pos : 0 < S.card := by
    rw [Finset.card_pos]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx_ne0
    ext i
    by_contra hne
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [hemp] at this
    exact Finset.notMem_empty i this
  have hS_le : S.card ≤ 2 * p - 1 := by
    calc S.card ≤ (Finset.univ : Finset (Fin (2 * p - 1))).card := Finset.card_le_univ S
      _ = 2 * p - 1 := Fintype.card_fin _
  have hS_lt : S.card < 2 * p := by omega
  rcases hdvd_card with ⟨c, hc⟩
  have hc1 : c = 1 := by nlinarith
  exact ⟨S, by rw [hc, hc1, mul_one], hdvd_sum⟩

private lemma egz_of_prime_ge {p n : ℕ} (hp : p.Prime) (hn : 2 * p - 1 ≤ n) (a : Fin n → ℕ) :
    ∃ S : Finset (Fin n), S.card = p ∧ p ∣ ∑ i ∈ S, a i := by
  let emb : Fin (2 * p - 1) ↪ Fin n := (Fin.castLEOrderEmb hn).toEmbedding
  obtain ⟨T, hTcard, hTdvd⟩ := egz_prime hp (fun i => a (emb i))
  refine ⟨T.map emb, by rw [Finset.card_map, hTcard], ?_⟩
  rw [Finset.sum_map]
  exact hTdvd

private lemma egz : ∀ d : ℕ, 0 < d →
    ∀ (n : ℕ) (a : Fin n → ℕ), 2 * d - 1 ≤ n →
      ∃ S : Finset (Fin n), S.card = d ∧ d ∣ ∑ i ∈ S, a i := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd n a hn
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨{⟨0, by omega⟩}, by simp, one_dvd _⟩
    · have hp : d.minFac.Prime := Nat.minFac_prime hd1
      set p := d.minFac
      have hpdvd : p ∣ d := Nat.minFac_dvd d
      obtain ⟨q, hq_eq⟩ := hpdvd
      have hq_pos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq_eq
        omega
      have hq_lt : q < d := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hblocks : ∀ k : ℕ, k ≤ 2 * q - 1 →
          ∃ B : Fin k → Finset (Fin n),
            (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂)) ∧
            (∀ j, (B j).card = p) ∧
            (∀ j, p ∣ ∑ i ∈ B j, a i) := by
        intro k
        induction k with
        | zero =>
          intro _
          exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
        | succ k ihk =>
          intro hk
          obtain ⟨B, hBdisj, hBcard, hBdvd⟩ := ihk (by omega)
          let used : Finset (Fin n) := Finset.univ.biUnion B
          have hused_card : used.card = k * p := by
            rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hBdisj j₁ j₂ hne)]
            simp [hBcard]
          let rem : Finset (Fin n) := Finset.univ \ used
          have hrem_card : rem.card = n - k * p := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ,
              Fintype.card_fin, hused_card]
          have hrem_ge : 2 * p - 1 ≤ rem.card := by
            have hp2 : 2 ≤ p := hp.two_le
            have hkp : k * p ≤ (2 * q - 2) * p := Nat.mul_le_mul_right p (by omega)
            have h2q : 2 * q = (2 * q - 2) + 2 := by omega
            have h2d : 2 * d = (2 * q - 2) * p + 2 * p := by nlinarith [hq_eq, h2q]
            omega
          let e : Fin rem.card ≃ rem := rem.equivFin.symm
          obtain ⟨T, hTcard, hTdvd⟩ := egz_of_prime_ge hp hrem_ge (fun r => a (e r).1)
          let emb : Fin rem.card ↪ Fin n :=
            ⟨fun r => (e r).1, fun r₁ r₂ h => e.injective (Subtype.ext h)⟩
          let Bnew : Finset (Fin n) := T.map emb
          have hBnew_sub : Bnew ⊆ rem := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨r, _, rfl⟩
            exact (e r).2
          have hBnew_disj : ∀ j : Fin k, Disjoint (B j) Bnew := by
            intro j
            rw [Finset.disjoint_left]
            intro x hxj hxnew
            have hxrem := hBnew_sub hxnew
            have hxused : x ∈ used := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxj⟩
            exact (Finset.mem_sdiff.mp hxrem).2 hxused
          refine ⟨Fin.snoc B Bnew, ?_, ?_, ?_⟩
          · intro j₁ j₂
            refine Fin.lastCases ?_ (fun i₁ => ?_) j₁ <;> refine Fin.lastCases ?_ (fun i₂ => ?_) j₂ <;> intro hne
            · exact absurd rfl hne
            · rw [Fin.snoc_last, Fin.snoc_castSucc]
              exact (hBnew_disj i₂).symm
            · rw [Fin.snoc_castSucc, Fin.snoc_last]
              exact hBnew_disj i₁
            · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hBdisj i₁ i₂ (fun h => hne (congrArg Fin.castSucc h))
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · rw [Fin.snoc_last, Finset.card_map, hTcard]
            · rw [Fin.snoc_castSucc]; exact hBcard i
          · intro j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · rw [Fin.snoc_last, Finset.sum_map]; exact hTdvd
            · rw [Fin.snoc_castSucc]; exact hBdvd i
      obtain ⟨B, hBdisj, hBcard, hBdvd⟩ := hblocks (2 * q - 1) le_rfl
      let b : Fin (2 * q - 1) → ℕ := fun j => (∑ i ∈ B j, a i) / p
      obtain ⟨J, hJcard, hJdvd⟩ := ih q hq_lt hq_pos (2 * q - 1) b le_rfl
      refine ⟨J.biUnion B, ?_, ?_⟩
      · rw [Finset.card_biUnion (fun j₁ _ j₂ _ hne => hBdisj j₁ j₂ hne)]
        simp [hBcard, hJcard, hq_eq, mul_comm]
      · rw [Finset.sum_biUnion (fun j₁ _ j₂ _ hne => hBdisj j₁ j₂ hne)]
        have hsum_eq : ∑ j ∈ J, ∑ i ∈ B j, a i = p * ∑ j ∈ J, b j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (hBdvd j)).symm
        rw [hsum_eq, hq_eq]
        exact mul_dvd_mul_left p hJdvd

private lemma diagAct_monomial {k : Type*} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) →₀ ℕ) (c : k) :
    diagAct e w (monomial s c) = monomial s (c * e ^ ∑ i : Fin (n + 1), s i * w i) := by
  unfold diagAct
  rw [aeval_monomial]
  have hprod : (s.prod fun i m => (C (e ^ w i) * X i : MvPolynomial (Fin (n + 1)) k) ^ m) =
      C (e ^ ∑ i : Fin (n + 1), s i * w i) *
        (s.prod fun i m => (X i : MvPolynomial (Fin (n + 1)) k) ^ m) := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 2
    have hsum : ∑ i ∈ s.support, w i * s i = ∑ i : Fin (n + 1), s i * w i := by
      rw [← Finset.sum_subset (Finset.subset_univ s.support)]
      · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      · intro i _ hi
        have hs0 : s i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [hs0]
    rw [hsum]
  rw [algebraMap_eq, hprod, ← mul_assoc, ← map_mul, monomial_eq]

private lemma coeff_diagAct {k : Type*} [Field k] {n : ℕ} (e : k) (w : Fin (n + 1) → ℕ)
    (p : MvPolynomial (Fin (n + 1)) k) (s : Fin (n + 1) →₀ ℕ) :
    coeff s (diagAct e w p) = coeff s p * e ^ ∑ i : Fin (n + 1), s i * w i := by
  classical
  conv_lhs => rw [p.as_sum, map_sum, coeff_sum]
  simp_rw [diagAct_monomial, coeff_monomial]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs; simp [hbs]
    · intro h; exact absurd hs h
  · have h0 : coeff s p = 0 := notMem_support_iff.mp hs
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ s := fun h => hs (h ▸ hb)
    simp [hne]

private lemma diagAct_eq_self_iff {k : Type*} [Field k] {n d : ℕ} {e : k}
    (he : IsPrimitiveRoot e d) (w : Fin (n + 1) → ℕ) (p : MvPolynomial (Fin (n + 1)) k) :
    diagAct e w p = p ↔ ∀ s ∈ p.support, d ∣ ∑ i : Fin (n + 1), s i * w i := by
  constructor
  · intro h s hs
    have hc : coeff s (diagAct e w p) = coeff s p := congrArg (coeff s) h
    rw [coeff_diagAct] at hc
    have hne : coeff s p ≠ 0 := mem_support_iff.mp hs
    have he1 : e ^ ∑ i : Fin (n + 1), s i * w i = 1 :=
      mul_left_cancel₀ hne (hc.trans (mul_one _).symm)
    exact he.dvd_of_pow_eq_one _ he1
  · intro h
    ext s
    rw [coeff_diagAct]
    by_cases hs : s ∈ p.support
    · obtain ⟨q, hq⟩ := h s hs
      rw [hq, pow_mul, he.pow_eq_one, one_pow, mul_one]
    · have h0 : coeff s p = 0 := notMem_support_iff.mp hs
      rw [h0, zero_mul]

private lemma finsupp_egz_split {n d : ℕ} (hd : 0 < d) (α : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) →₀ ℕ) (hdeg : 2 * d - 1 ≤ ∑ i : Fin (n + 1), s i) :
    ∃ t : Fin (n + 1) →₀ ℕ,
      (∀ i, t i ≤ s i) ∧ (∑ i : Fin (n + 1), t i = d) ∧ d ∣ ∑ i : Fin (n + 1), t i * α i := by
  let Idx := (i : Fin (n + 1)) × Fin (s i)
  have hcardIdx : Fintype.card Idx = ∑ i : Fin (n + 1), s i := by
    simp [Idx, Fintype.card_sigma, Fintype.card_fin]
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  obtain ⟨U, hUcard, hUdvd⟩ := egz d hd (Fintype.card Idx) (fun r => α (eIdx r).1) (by omega)
  let t : Fin (n + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (U.filter (fun r => (eIdx r).1 = i)).card
  have ht_apply : ∀ i : Fin (n + 1), t i = (U.filter (fun r => (eIdx r).1 = i)).card := fun _ => rfl
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    rw [ht_apply]
    have hsub : U.filter (fun r => (eIdx r).1 = i) ⊆ Finset.univ.filter (fun r => (eIdx r).1 = i) :=
      Finset.filter_subset_filter _ (Finset.subset_univ U)
    calc (U.filter (fun r => (eIdx r).1 = i)).card
        ≤ (Finset.univ.filter (fun r => (eIdx r).1 = i)).card := Finset.card_le_card hsub
      _ = s i := by
        have hbij : (Finset.univ : Finset (Fin (s i))).card =
            (Finset.univ.filter (fun r : Fin (Fintype.card Idx) => (eIdx r).1 = i)).card := by
          refine Finset.card_bij (fun (j : Fin (s i)) _ => eIdx.symm ⟨i, j⟩) ?_ ?_ ?_
          · intro j _
            simp [eIdx]
          · intro j₁ _ j₂ _ h
            have h' : (⟨i, j₁⟩ : Idx) = ⟨i, j₂⟩ := by
              have := congrArg eIdx h
              simpa only [Equiv.apply_symm_apply] using this
            exact eq_of_heq (Sigma.mk.inj h').2
          · intro r hr
            have hi : (eIdx r).1 = i := (Finset.mem_filter.mp hr).2
            rcases h : eIdx r with ⟨i', j'⟩
            rw [h] at hi
            dsimp only at hi
            subst hi
            refine ⟨j', Finset.mem_univ _, ?_⟩
            rw [← h, Equiv.symm_apply_apply]
        rw [← hbij, Finset.card_univ, Fintype.card_fin]
  · simp_rw [ht_apply]
    rw [← Finset.card_biUnion]
    · have hunion : Finset.univ.biUnion (fun i : Fin (n + 1) => U.filter (fun r => (eIdx r).1 = i)) = U := by
        ext r; simp
      rw [hunion, hUcard]
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro r h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  · have hsum_eq : ∑ i : Fin (n + 1), t i * α i = ∑ r ∈ U, α (eIdx r).1 := by
      calc ∑ i : Fin (n + 1), t i * α i
          = ∑ i : Fin (n + 1), ∑ _ ∈ U.filter (fun r => (eIdx r).1 = i), α i := by
            refine Finset.sum_congr rfl fun i _ => by rw [ht_apply, Finset.sum_const, smul_eq_mul]
        _ = ∑ i : Fin (n + 1), ∑ r ∈ U.filter (fun r => (eIdx r).1 = i), α (eIdx r).1 := by
            refine Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
        _ = ∑ r ∈ Finset.univ.biUnion (fun i : Fin (n + 1) => U.filter (fun r => (eIdx r).1 = i)),
              α (eIdx r).1 := by
            rw [Finset.sum_biUnion]
            intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro r h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = ∑ r ∈ U, α (eIdx r).1 := by
            congr 1; ext r; simp
    rw [hsum_eq]
    exact hUdvd

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_01958.main := by
  classical
  intro k _ n d e α hn hnd he _ _ _
  have hd : 0 < d := by omega
  let S : Set (MvPolynomial (Fin (n + 1)) k) :=
    {m | ∃ s : Fin (n + 1) →₀ ℕ, m = monomial s 1 ∧ ∑ i, s i = d ∧ diagAct e α m = m}
  let invSub : Subalgebra k (MvPolynomial (Fin (n + 1)) k) :=
    { carrier := {p | diagAct e α p = p ∧ diagAct e (fun _ => 1) p = p}
      mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1], by rw [map_mul, ha.2, hb.2]⟩
      one_mem' := ⟨map_one _, map_one _⟩
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1], by rw [map_add, ha.2, hb.2]⟩
      zero_mem' := ⟨map_zero _, map_zero _⟩
      algebraMap_mem' := fun c => ⟨AlgHom.commutes _ c, AlgHom.commutes _ c⟩ }
  change (invSub : Set (MvPolynomial (Fin (n + 1)) k)) = (Algebra.adjoin k S : Set _)
  apply Set.Subset.antisymm
  · intro p hp
    have hpα : ∀ s ∈ p.support, d ∣ ∑ i : Fin (n + 1), s i * α i :=
      (diagAct_eq_self_iff he α p).mp hp.1
    have hp1 : ∀ s ∈ p.support, d ∣ ∑ i : Fin (n + 1), s i := by
      have h := (diagAct_eq_self_iff he (fun _ => 1) p).mp hp.2
      intro s hs
      simpa using h s hs
    have hmon_mem : ∀ (q : ℕ) (s : Fin (n + 1) →₀ ℕ),
        ∑ i : Fin (n + 1), s i = q * d → (d ∣ ∑ i : Fin (n + 1), s i * α i) →
        monomial s (1 : k) ∈ Algebra.adjoin k S := by
      intro q
      induction q with
      | zero =>
        intro s hs0 _
        have hzero : s = 0 := by
          ext i
          have hle : s i ≤ ∑ j : Fin (n + 1), s j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simp only [zero_mul] at hs0
          simp only [Finsupp.zero_apply]
          omega
        rw [hzero, monomial_zero']
        exact Subalgebra.algebraMap_mem _ 1
      | succ q ihq =>
        intro s hsq hsα
        by_cases hq0 : q = 0
        · subst hq0
          apply Algebra.subset_adjoin
          refine ⟨s, rfl, by simpa using hsq, ?_⟩
          rw [diagAct_monomial]
          obtain ⟨c, hc⟩ := hsα
          rw [hc, pow_mul, he.pow_eq_one, one_pow, mul_one]
        · have hge : 2 * d - 1 ≤ ∑ i : Fin (n + 1), s i := by
            rw [hsq]
            have h2d : 2 * d ≤ (q + 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          obtain ⟨t, htle, htdeg, htα⟩ := finsupp_egz_split hd α s hge
          have ht_mem : monomial t (1 : k) ∈ Algebra.adjoin k S := by
            apply Algebra.subset_adjoin
            refine ⟨t, rfl, htdeg, ?_⟩
            rw [diagAct_monomial]
            obtain ⟨c, hc⟩ := htα
            rw [hc, pow_mul, he.pow_eq_one, one_pow, mul_one]
          let s' : Fin (n + 1) →₀ ℕ := s - t
          have hs_eq : t + s' = s := by
            ext i
            simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            exact Nat.add_sub_of_le (htle i)
          have hs'_deg : ∑ i : Fin (n + 1), s' i = q * d := by
            have hadd : ∑ i : Fin (n + 1), t i + ∑ i : Fin (n + 1), s' i = ∑ i : Fin (n + 1), s i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i) hs_eq
              simpa using this
            rw [htdeg, hsq, add_mul, one_mul, add_comm (q * d) d] at hadd
            exact Nat.add_left_cancel hadd
          have hs'_α : d ∣ ∑ i : Fin (n + 1), s' i * α i := by
            have hadd : ∑ i : Fin (n + 1), t i * α i + ∑ i : Fin (n + 1), s' i * α i =
                ∑ i : Fin (n + 1), s i * α i := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              have := congrArg (fun f : Fin (n + 1) →₀ ℕ => f i) hs_eq
              simp only [Finsupp.coe_add, Pi.add_apply] at this
              rw [← add_mul, this]
            exact (Nat.dvd_add_right htα).mp (hadd.symm ▸ hsα)
          have hs'_mem := ihq s' hs'_deg hs'_α
          have hmul : monomial s (1 : k) = monomial t (1 : k) * monomial s' (1 : k) := by
            rw [monomial_mul, mul_one, hs_eq]
          rw [hmul]
          exact Subalgebra.mul_mem _ ht_mem hs'_mem
    rw [p.as_sum]
    refine Subalgebra.sum_mem _ fun s hs => ?_
    obtain ⟨q, hq⟩ := hp1 s hs
    have hm : monomial s (coeff s p) = algebraMap k _ (coeff s p) * monomial s 1 := by
      rw [algebraMap_eq, C_mul_monomial, mul_one]
    rw [hm]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (hmon_mem q s (by rw [hq, mul_comm]) (hpα s hs))
  · refine SetLike.coe_subset_coe.mpr (Algebra.adjoin_le ?_)
    rintro m ⟨s, rfl, hsdeg, hsm⟩
    refine ⟨hsm, ?_⟩
    rw [diagAct_monomial]
    have hsum1 : ∑ i : Fin (n + 1), s i * 1 = d := by simpa using hsdeg
    rw [hsum1, he.pow_eq_one, mul_one]
