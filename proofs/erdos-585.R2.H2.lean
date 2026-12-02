import OMAReductions.R_erdos_585_R2

open scoped BigOperators

private lemma two_pow_pred_le_factorial : ∀ r : ℕ, 2 ^ (r - 1) ≤ r.factorial
  | 0 => by decide
  | 1 => by decide
  | r + 2 => by
    have ih := two_pow_pred_le_factorial (r + 1)
    rw [Nat.factorial_succ]
    have hpow : 2 ^ (r + 2 - 1) = 2 * 2 ^ (r + 1 - 1) := by
      rw [show r + 2 - 1 = (r + 1 - 1) + 1 by omega, pow_succ']
    nlinarith

private lemma succ_pow_le_three_mul_pow (k : ℕ) : (k + 1) ^ k ≤ 3 * k ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  have hsum : 2 ^ k * (k + 1) ^ k =
      ∑ r ∈ Finset.range (k + 1), 2 ^ k * (Nat.choose k r * k ^ (k - r)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [add_comm k 1, add_pow 1 k k, add_comm 1 k]
    simp [Nat.cast_id, mul_comm]
  have hterm : ∀ r ∈ Finset.range (k + 1),
      2 ^ k * (Nat.choose k r * k ^ (k - r)) ≤ (if r = 0 then 2 ^ k else 2 ^ (k + 1 - r)) * k ^ k := by
    intro r hr
    rw [Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp only [hr0, ↓reduceIte]
      have h1 : Nat.choose k r * r.factorial ≤ k ^ r := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow k r
      have h2 : 2 ^ (r - 1) * Nat.choose k r ≤ k ^ r :=
        le_trans (Nat.mul_le_mul_right _ (two_pow_pred_le_factorial r)) (by linarith)
      have hpow : 2 ^ k = 2 ^ (k + 1 - r) * 2 ^ (r - 1) := by
        rw [← pow_add, show k + 1 - r + (r - 1) = k by omega]
      have hkpow : k ^ r * k ^ (k - r) = k ^ k := by
        rw [← pow_add, show r + (k - r) = k by omega]
      calc 2 ^ k * (Nat.choose k r * k ^ (k - r))
          = 2 ^ (k + 1 - r) * (2 ^ (r - 1) * Nat.choose k r) * k ^ (k - r) := by rw [hpow]; ring
        _ ≤ 2 ^ (k + 1 - r) * k ^ r * k ^ (k - r) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
        _ = 2 ^ (k + 1 - r) * k ^ k := by rw [mul_assoc, hkpow]
  have hsum2 : ∑ r ∈ Finset.range (k + 1),
      (if r = 0 then 2 ^ k else 2 ^ (k + 1 - r)) ≤ 3 * 2 ^ k := by
    have hsplit : ∑ r ∈ Finset.range (k + 1), (if r = 0 then 2 ^ k else 2 ^ (k + 1 - r)) =
        2 ^ k + ∑ r ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - r) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp only [↓reduceIte, add_left_cancel_iff]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      simp [show r ≠ 0 by omega]
    rw [hsplit]
    have hgeom : ∑ r ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - r) ≤ 2 * 2 ^ k := by
      have hbij : ∑ r ∈ Finset.Ico 1 (k + 1), 2 ^ (k + 1 - r) =
          ∑ j ∈ Finset.range k, 2 ^ (j + 1) := by
        refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Ico] at hr; rw [Finset.mem_range]; omega
        · intro r₁ hr₁ r₂ hr₂ h; rw [Finset.mem_Ico] at hr₁ hr₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨k - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; rw [Finset.mem_Ico] at hr; congr 1; omega
      rw [hbij]
      clear hk hbij hsum hterm hsplit
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have : 2 * 2 ^ (k + 1) = 2 * (2 * 2 ^ k) := by rw [pow_succ']
        nlinarith
    omega
  have hle : 2 ^ k * (k + 1) ^ k ≤ 2 ^ k * (3 * k ^ k) := by
    calc 2 ^ k * (k + 1) ^ k
        = ∑ r ∈ Finset.range (k + 1), 2 ^ k * (Nat.choose k r * k ^ (k - r)) := hsum
      _ ≤ ∑ r ∈ Finset.range (k + 1),
          (if r = 0 then 2 ^ k else 2 ^ (k + 1 - r)) * k ^ k := Finset.sum_le_sum hterm
      _ = (∑ r ∈ Finset.range (k + 1),
          (if r = 0 then 2 ^ k else 2 ^ (k + 1 - r))) * k ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * 2 ^ k) * k ^ k := Nat.mul_le_mul_right _ hsum2
      _ = 2 ^ k * (3 * k ^ k) := by ring
  exact Nat.le_of_mul_le_mul_left hle (by positivity)

private lemma pow_le_three_pow_mul_factorial : ∀ k : ℕ, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by decide
  | k + 1 => by
    have ih := pow_le_three_pow_mul_factorial k
    have hs := succ_pow_le_three_mul_pow k
    calc (k + 1) ^ (k + 1) = (k + 1) * (k + 1) ^ k := pow_succ' _ _
      _ ≤ (k + 1) * (3 * k ^ k) := Nat.mul_le_mul_left _ hs
      _ ≤ (k + 1) * (3 * (3 ^ k * k.factorial)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (k + 1) * (k + 1).factorial := by rw [pow_succ', Nat.factorial_succ]; ring

private lemma pow_mul_choose_le (n k : ℕ) : k ^ k * Nat.choose n k ≤ (3 * n) ^ k := by
  calc k ^ k * Nat.choose n k
      ≤ (3 ^ k * k.factorial) * Nat.choose n k :=
        Nat.mul_le_mul_right _ (pow_le_three_pow_mul_factorial k)
    _ = 3 ^ k * (k.factorial * Nat.choose n k) := by ring
    _ = 3 ^ k * Nat.descFactorial n k := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 3 ^ k * n ^ k := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k)
    _ = (3 * n) ^ k := by rw [mul_pow]

private lemma exists_sub_tuple_sum {j : ℕ} : ∀ (c : Fin j → ℕ) (K : ℕ),
    K ≤ ∑ i : Fin j, c i → ∃ k : Fin j → ℕ, (∀ i, k i ≤ c i) ∧ ∑ i : Fin j, k i = K := by
  induction j with
  | zero =>
    intro c K hK
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hK
    obtain rfl : K = 0 := by omega
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  | succ j ih =>
    intro c K hK
    rw [Fin.sum_univ_castSucc] at hK
    set kl := min (c (Fin.last j)) K
    have hrem : K - kl ≤ ∑ i : Fin j, c (Fin.castSucc i) := by omega
    obtain ⟨k', hk'1, hk'2⟩ := ih (fun i => c (Fin.castSucc i)) (K - kl) hrem
    refine ⟨Fin.snoc k' kl, fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ i
      · simp [kl]
      · intro i'; simpa using hk'1 i'
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hk'2]
      omega

private lemma pow_four_mul_le_factorial : ∀ k : ℕ, k ^ (4 * k) ≤ (4 * k).factorial
  | 0 => by decide
  | 1 => by decide
  | k' + 2 => by
    set k := k' + 1
    have ih := pow_four_mul_le_factorial k
    have h1 : (k + 1) ^ (4 * k) ≤ 81 * k ^ (4 * k) := by
      calc (k + 1) ^ (4 * k)
          = ((k + 1) ^ k) ^ 4 := by rw [← pow_mul, mul_comm 4 k]
        _ ≤ (3 * k ^ k) ^ 4 := Nat.pow_le_pow_left (succ_pow_le_three_mul_pow k) 4
        _ = 81 * k ^ (4 * k) := by rw [mul_pow, ← pow_mul, mul_comm k 4]; norm_num
    have h2 : 81 * (k + 1) ^ 4 ≤ (4 * k + 1) * (4 * k + 2) * (4 * k + 3) * (4 * k + 4) := by
      dsimp [k]
      calc 81 * (k' + 1 + 1) ^ 4
          ≤ 81 * (k' + 1 + 1) ^ 4 + (175 * k' ^ 4 + 1016 * k' ^ 3 + 2072 * k' ^ 2 + 1672 * k' + 384) :=
            Nat.le_add_right _ _
        _ = (4 * (k' + 1) + 1) * (4 * (k' + 1) + 2) * (4 * (k' + 1) + 3) * (4 * (k' + 1) + 4) := by ring
    have hfac : (4 * (k + 1)).factorial =
        (4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1) * (4 * k).factorial := by
      rw [show 4 * (k + 1) = 4 * k + 4 by ring]
      simp only [Nat.factorial_succ]
      ring
    rw [hfac]
    calc (k + 1) ^ (4 * (k + 1))
        = (k + 1) ^ 4 * (k + 1) ^ (4 * k) := by rw [← pow_add, show 4 + 4 * k = 4 * (k + 1) by ring]
      _ ≤ (k + 1) ^ 4 * (81 * k ^ (4 * k)) := Nat.mul_le_mul_left _ h1
      _ = (81 * (k + 1) ^ 4) * k ^ (4 * k) := by ring
      _ ≤ ((4 * k + 4) * (4 * k + 3) * (4 * k + 2) * (4 * k + 1)) * (4 * k).factorial :=
          Nat.mul_le_mul (by linarith) ih

private lemma factorial_sum_le_pow_mul_prod : ∀ {j : ℕ} (k : Fin j → ℕ),
    (∑ i : Fin j, k i).factorial ≤ j ^ (∑ i : Fin j, k i) * ∏ i : Fin j, (k i).factorial
  | 0, k => by simp
  | j + 1, k => by
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    set S' := ∑ i : Fin j, k (Fin.castSucc i)
    set kl := k (Fin.last j)
    have ih := factorial_sum_le_pow_mul_prod (fun i : Fin j => k (Fin.castSucc i))
    have hchoose_fac : Nat.choose (S' + kl) kl * (S'.factorial * kl.factorial) = (S' + kl).factorial := by
      have h := Nat.add_choose_mul_factorial_mul_factorial S' kl
      linarith
    have hbin : Nat.choose (S' + kl) kl * j ^ S' ≤ (j + 1) ^ (S' + kl) := by
      have hpow : (j + 1) ^ (S' + kl) =
          ∑ r ∈ Finset.range (S' + kl + 1), Nat.choose (S' + kl) r * 1 ^ r * j ^ (S' + kl - r) := by
        rw [add_comm j 1, add_pow]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Nat.cast_id]
        ring
      rw [hpow]
      have hmem : kl ∈ Finset.range (S' + kl + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum
        (fun r _ => Nat.zero_le (Nat.choose (S' + kl) r * 1 ^ r * j ^ (S' + kl - r))) hmem
      simpa [show S' + kl - kl = S' by omega] using hle
    calc (S' + kl).factorial
        = Nat.choose (S' + kl) kl * S'.factorial * kl.factorial := by linarith [hchoose_fac]
      _ ≤ Nat.choose (S' + kl) kl * (j ^ S' * ∏ i : Fin j, (k (Fin.castSucc i)).factorial) * kl.factorial :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = (Nat.choose (S' + kl) kl * j ^ S') * ((∏ i : Fin j, (k (Fin.castSucc i)).factorial) * kl.factorial) := by
          ring
      _ ≤ (j + 1) ^ (S' + kl) * ((∏ i : Fin j, (k (Fin.castSucc i)).factorial) * kl.factorial) :=
          Nat.mul_le_mul_right _ hbin

private lemma exists_fun_card_eq : ∀ {j K : ℕ} (k : Fin j → ℕ),
    (∑ i : Fin j, k i = K) →
    ∃ a : Fin K → Fin j, ∀ i : Fin j, (Finset.univ.filter fun x => a x = i).card = k i
  | 0, K, k, hK => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hK
    subst hK
    exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | j + 1, K, k, hK => by
    rw [Fin.sum_univ_castSucc] at hK
    set K' := ∑ i : Fin j, k (Fin.castSucc i)
    set kl := k (Fin.last j)
    obtain ⟨a', ha'⟩ := exists_fun_card_eq (fun i : Fin j => k (Fin.castSucc i)) rfl
    let a : Fin K → Fin (j + 1) := fun x =>
      if hx : x.val < K' then Fin.castSucc (a' ⟨x.val, hx⟩) else Fin.last j
    refine ⟨a, fun i => ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · have hbij : (Finset.univ.filter fun x : Fin K => a x = Fin.last j).card =
          (Finset.univ : Finset (Fin kl)).card := by
        refine Finset.card_bij (fun x hx => ⟨x.val - K', by
            rw [Finset.mem_filter] at hx
            have hnot : ¬ x.val < K' := by
              intro hlt
              have heq := hx.2
              simp only [a, dif_pos hlt] at heq
              exact Fin.castSucc_ne_last _ heq
            omega⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_filter] at hx₁ hx₂
          have hnot1 : ¬ x₁.val < K' := by
            intro hlt
            have heq := hx₁.2
            simp only [a, dif_pos hlt] at heq
            exact Fin.castSucc_ne_last _ heq
          have hnot2 : ¬ x₂.val < K' := by
            intro hlt
            have heq := hx₂.2
            simp only [a, dif_pos hlt] at heq
            exact Fin.castSucc_ne_last _ heq
          ext
          have := congrArg Fin.val h
          dsimp at this
          omega
        · intro y _
          refine ⟨⟨K' + y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [a, show ¬ K' + y.val < K' by omega]
          · ext; simp
      simpa using hbij
    · intro i'
      have hbij : (Finset.univ.filter fun x : Fin K => a x = Fin.castSucc i').card =
          (Finset.univ.filter fun y : Fin K' => a' y = i').card := by
        refine Finset.card_bij (fun x hx => ⟨x.val, by
            rw [Finset.mem_filter] at hx
            by_contra hnot
            have heq := hx.2
            simp only [a, dif_neg hnot] at heq
            exact Fin.castSucc_ne_last _ heq.symm⟩) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hlt : x.val < K' := by
            by_contra hnot
            have heq := hx.2
            simp only [a, dif_neg hnot] at heq
            exact Fin.castSucc_ne_last _ heq.symm
          have heq := hx.2
          simp only [a, dif_pos hlt] at heq
          exact Fin.castSucc_inj.mp heq
        · intro x₁ _ x₂ _ h
          exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro y hy
          rw [Finset.mem_filter] at hy
          refine ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · simp [a, y.2, hy.2]
          · ext; rfl
      rw [hbij, ha' i']

private lemma card_bad_single {N S m k : ℕ} (hS : 0 < S) (A : Finset (Fin N)) (hAm : A.card = m)
    (h4k : 4 * k ≤ m) :
    (Finset.univ.filter fun g : Fin N → Fin S =>
      k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
        S ^ (3 * k) * k.factorial ≤
      m ^ (4 * k) * S ^ N := by
  have hmN : m ≤ N := hAm ▸ le_trans (Finset.card_le_univ A) (by simp)
  let Bs := (Finset.univ : Finset (Fin S)).powersetCard k
  let Us := A.powersetCard (4 * k)
  let W := (B : Bs) × (U : Us) × (U.1 → B.1) × ({x : Fin N // x ∉ U.1} → Fin S)
  let toFun : W → (Fin N → Fin S) := fun ⟨B, U, f₁, f₂⟩ x =>
    if hx : x ∈ U.1 then (f₁ ⟨x, hx⟩).1 else f₂ ⟨x, hx⟩
  have hsub : (Finset.univ.filter fun g : Fin N → Fin S =>
      k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card) ⊆
      Finset.univ.image toFun := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hg.2
    have hchoose : ∀ b : B, ∃ T : Finset (Fin N),
        T ⊆ A.filter (fun a => g a = b.1) ∧ T.card = 4 := by
      intro b
      have hb := (Finset.mem_filter.mp (hBsub b.2)).2
      exact Finset.exists_subset_card_eq hb
    choose T hTsub hTcard using hchoose
    let U : Finset (Fin N) := Finset.univ.biUnion T
    have hTdisj : Set.PairwiseDisjoint (Finset.univ : Finset B) T := by
      intro b₁ _ b₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      have hg1 := (Finset.mem_filter.mp (hTsub b₁ ha1)).2
      have hg2 := (Finset.mem_filter.mp (hTsub b₂ ha2)).2
      exact hne (Subtype.ext (hg1.symm.trans hg2))
    have hUcard : U.card = 4 * k := by
      rw [Finset.card_biUnion (fun b₁ _ b₂ _ hne => hTdisj (Finset.mem_coe.mpr (Finset.mem_univ b₁))
        (Finset.mem_coe.mpr (Finset.mem_univ b₂)) hne)]
      simp only [hTcard, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hBcard, smul_eq_mul]
      ring
    have hUsub : U ⊆ A := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨b, _, hab⟩ := ha
      exact (Finset.mem_filter.mp (hTsub b hab)).1
    have hgU : ∀ a (ha : a ∈ U), g a ∈ B := by
      intro a ha
      rw [Finset.mem_biUnion] at ha
      obtain ⟨b, _, hab⟩ := ha
      have hga := (Finset.mem_filter.mp (hTsub b hab)).2
      rw [hga]
      exact b.2
    rw [Finset.mem_image]
    refine ⟨⟨⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBcard⟩⟩,
      ⟨U, Finset.mem_powersetCard.mpr ⟨hUsub, hUcard⟩⟩,
      fun ⟨a, ha⟩ => ⟨g a, hgU a ha⟩,
      fun ⟨a, _⟩ => g a⟩, Finset.mem_univ _, ?_⟩
    funext x
    by_cases hx : x ∈ U <;> simp [toFun, hx]
  have hcard_le : (Finset.univ.filter fun g : Fin N → Fin S =>
      k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card ≤
      Fintype.card W :=
    (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
  have hWcard : Fintype.card W =
      Nat.choose S k * Nat.choose m (4 * k) * k ^ (4 * k) * S ^ (N - 4 * k) := by
    simp only [W, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hterm : ∀ (B : Bs) (U : Us),
        Fintype.card B.1 ^ Fintype.card U.1 * S ^ Fintype.card {x : Fin N // x ∉ U.1} =
          k ^ (4 * k) * S ^ (N - 4 * k) := by
      intro B U
      have hBc : B.1.card = k := (Finset.mem_powersetCard.mp B.2).2
      have hUc : U.1.card = 4 * k := (Finset.mem_powersetCard.mp U.2).2
      have hcompl : Fintype.card {x : Fin N // x ∉ U.1} = N - 4 * k := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hUc]
      rw [Fintype.card_coe, Fintype.card_coe, hBc, hUc, hcompl]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
    have hBs : Bs.card = Nat.choose S k := by
      simp [Bs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hUs : Us.card = Nat.choose m (4 * k) := by
      simp [Us, Finset.card_powersetCard, hAm]
    rw [hBs, hUs]
    ring
  have hbound : (Finset.univ.filter fun g : Fin N → Fin S =>
      k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
        S ^ (4 * k) * k.factorial * (4 * k).factorial ≤
      S ^ k * m ^ (4 * k) * (4 * k).factorial * S ^ N := by
    have hc := Nat.mul_le_mul_right (S ^ (4 * k) * k.factorial * (4 * k).factorial)
      (hcard_le.trans_eq hWcard)
    have hc1 : k.factorial * Nat.choose S k ≤ S ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow S k
    have hc2 : (4 * k).factorial * Nat.choose m (4 * k) ≤ m ^ (4 * k) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m (4 * k)
    have hS4k : S ^ (N - 4 * k) * S ^ (4 * k) = S ^ N := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc (Finset.univ.filter fun g : Fin N → Fin S =>
          k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
            S ^ (4 * k) * k.factorial * (4 * k).factorial
        = (Finset.univ.filter fun g : Fin N → Fin S =>
          k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
            (S ^ (4 * k) * k.factorial * (4 * k).factorial) := by ring
      _ ≤ (Nat.choose S k * Nat.choose m (4 * k) * k ^ (4 * k) * S ^ (N - 4 * k)) *
            (S ^ (4 * k) * k.factorial * (4 * k).factorial) := hc
      _ = (k.factorial * Nat.choose S k) * ((4 * k).factorial * Nat.choose m (4 * k)) *
            k ^ (4 * k) * (S ^ (N - 4 * k) * S ^ (4 * k)) := by ring
      _ ≤ S ^ k * m ^ (4 * k) * (4 * k).factorial * S ^ N := by
          rw [hS4k]
          refine Nat.mul_le_mul_right _ ?_
          refine Nat.mul_le_mul (Nat.mul_le_mul hc1 hc2) (pow_four_mul_le_factorial k)
  have hSpow : S ^ (4 * k) = S ^ (3 * k) * S ^ k := by
    rw [← pow_add, show 3 * k + k = 4 * k by ring]
  have hpos : 0 < S ^ k * (4 * k).factorial :=
    Nat.mul_pos (pow_pos hS k) (Nat.factorial_pos _)
  have hre : ((Finset.univ.filter fun g : Fin N → Fin S =>
      k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
        S ^ (3 * k) * k.factorial) * (S ^ k * (4 * k).factorial) ≤
      (m ^ (4 * k) * S ^ N) * (S ^ k * (4 * k).factorial) := by
    calc _ = (Finset.univ.filter fun g : Fin N → Fin S =>
          k ≤ (Finset.univ.filter fun b : Fin S => 4 ≤ (A.filter fun a => g a = b).card).card).card *
            S ^ (4 * k) * k.factorial * (4 * k).factorial := by rw [hSpow]; ring
      _ ≤ S ^ k * m ^ (4 * k) * (4 * k).factorial * S ^ N := hbound
      _ = (m ^ (4 * k) * S ^ N) * (S ^ k * (4 * k).factorial) := by ring
  exact Nat.le_of_mul_le_mul_right hre hpos

private lemma two_mul_four_pow_ge_lin : ∀ t : ℕ, 2 ≤ t → 16 + 4 * t ≤ 2 * 4 ^ t
  | 0, ht => by omega
  | 1, ht => by omega
  | 2, _ => by norm_num
  | t + 3, _ => by
    have ih := two_mul_four_pow_ge_lin (t + 2) (by omega)
    rw [pow_succ']
    omega

private lemma exists_good_g {L t N : ℕ} (ht_ge : 2 ≤ t) (hL_ge : 256 ≤ L)
    (hN : N = 2 ^ (L - 1)) (d s : Fin t → ℕ)
    (hd_ge : ∀ i : Fin t, 2 * 4 ^ t ≤ d i) (hd_le : ∀ i : Fin t, d i ≤ L / 2)
    (hd_step : ∀ (i : ℕ) (hi : i + 1 < t), 4 * d ⟨i, by omega⟩ ≤ d ⟨i + 1, hi⟩)
    (hs_eq : ∀ i : Fin t, s i = 2 ^ (L - d i)) (hs_pos : ∀ i : Fin t, 0 < s i)
    (hs_anti : ∀ {a b : Fin t}, a.val ≤ b.val → s b ≤ s a)
    (hs_tail_le : ∀ (j : ℕ) (hj : j < t),
      (∑ i ∈ Finset.univ.filter (fun i : Fin t => j ≤ i.val), s i) + s ⟨t - 1, by omega⟩ ≤
        2 * s ⟨j, hj⟩) :
    ∃ g : (i : Fin t) → Fin N → Fin (s i),
      ∀ (A : Finset (Fin N)),
        4 ≤ A.card → A.card < 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i →
        ∃ j : ℕ, ∃ hj : j < t,
          2 * ∑ i : Fin j,
            (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj⟩) =>
              4 ≤ (A.filter fun a => g ⟨i.val, lt_trans i.2 hj⟩ a = b).card).card ≤ A.card ∧
          8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => j < i.val), s i ≤ A.card := by
  have hN_ge_8 : 8 ≤ N := by
    rw [hN]
    exact le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by omega))
  let G := (i : Fin t) → Fin N → Fin (s i)
  let badAt (m : ℕ) : Finset G :=
    (Finset.univ.powersetCard m).biUnion fun A =>
      if hlt : 4 ≤ m ∧ m < 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i then
        let hexm : ∃ j, j < t ∧ 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => j < i.val), s i ≤ m :=
          ⟨t - 1, by omega, by
            simp [show Finset.univ.filter (fun i : Fin t => t - 1 < i.val) = ∅ by
              ext i; simp; omega]⟩
        let j : ℕ := Nat.find hexm
        Finset.univ.filter fun g : G =>
          m < 2 * ∑ i : Fin j,
            (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 (Nat.find_spec hexm).1⟩) =>
              4 ≤ (A.filter fun a => g ⟨i.val, lt_trans i.2 (Nat.find_spec hexm).1⟩ a = b).card).card
      else ∅
  have hbad_m_bound : ∀ m ∈ Finset.Icc 4 N, 2 ^ (m + 2) * (badAt m).card ≤ ∏ i : Fin t, s i ^ N := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    by_cases hlt : 4 ≤ m ∧ m < 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i
    · have hex : ∃ j, j < t ∧ 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => j < i.val), s i ≤ m :=
        ⟨t - 1, by omega, by
          simp [show Finset.univ.filter (fun i : Fin t => t - 1 < i.val) = ∅ by
            ext i; simp; omega]⟩
      set j : ℕ := Nat.find hex
      have hj_spec := Nat.find_spec hex
      have hj_lt : j < t := hj_spec.1
      have hj_pos : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        have hbad0 := hj_spec.2
        rw [show Nat.find hex = 0 from hj0] at hbad0
        omega
      have hj_min : m < 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => j - 1 < i.val), s i := by
        by_contra hle
        push Not at hle
        exact Nat.find_min hex (by omega : j - 1 < j) ⟨by omega, hle⟩
      have hm_lt_16sj : m < 16 * s ⟨j, hj_lt⟩ := by
        have hfilt : Finset.univ.filter (fun i : Fin t => j - 1 < i.val) =
            Finset.univ.filter (fun i : Fin t => j ≤ i.val) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfilt] at hj_min
        have htail := hs_tail_le j hj_lt
        omega
      set K := m / 2 + 1
      set S_prev := s ⟨j - 1, by omega⟩
      have hSprev_pos : 0 < S_prev := hs_pos _
      have hSprev_le : ∀ i : Fin j, S_prev ≤ s ⟨i.val, by omega⟩ :=
        fun i => hs_anti (by dsimp; omega)
      -- Bound for a single A with A.card = m
      have hsingle_A : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
          (Finset.univ.filter fun g : G =>
            m < 2 * ∑ i : Fin j,
              (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                4 ≤ (A.filter fun a => g ⟨i.val, lt_trans i.2 hj_lt⟩ a = b).card).card).card *
              S_prev ^ (3 * K) ≤
            (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
        intro A hA
        have hAm : A.card = m := (Finset.mem_powersetCard.mp hA).2
        let k_of (a : Fin K → Fin j) (i : Fin j) : ℕ :=
          (Finset.univ.filter fun x => a x = i).card
        let piece (a : Fin K → Fin j) : Finset G :=
          Finset.univ.filter fun g : G =>
            (∀ i : Fin j, k_of a i ≤ (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
              4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card) ∧
            (∀ i : Fin j, 4 * k_of a i ≤ m)
        have hsub_union : (Finset.univ.filter fun g : G =>
            m < 2 * ∑ i : Fin j,
              (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card) ⊆
            (Finset.univ : Finset (Fin K → Fin j)).biUnion piece := by
          intro g hg
          rw [Finset.mem_filter] at hg
          let c : Fin j → ℕ := fun i =>
            (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
              4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card
          have hc4 : ∀ i : Fin j, 4 * c i ≤ m := by
            intro i
            let B := Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
              4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card
            have hdisj : Set.PairwiseDisjoint (B : Set (Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩)))
                (fun b => A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b) := by
              intro b₁ _ b₂ _ hne
              dsimp [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rw [Finset.mem_filter] at hx1 hx2
              exact hne (hx1.2.symm.trans hx2.2)
            have hbiU_sub : B.biUnion (fun b => A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b) ⊆ A := by
              intro x hx
              rw [Finset.mem_biUnion] at hx
              obtain ⟨b, _, hxb⟩ := hx
              exact (Finset.mem_filter.mp hxb).1
            have h4B : 4 * B.card ≤ (B.biUnion (fun b => A.filter fun x =>
                g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b)).card := by
              rw [Finset.card_biUnion hdisj]
              calc 4 * B.card = ∑ _ ∈ B, 4 := by simp [smul_eq_mul, mul_comm]
                _ ≤ ∑ b ∈ B, (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card :=
                    Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
            have hleA := h4B.trans (Finset.card_le_card hbiU_sub)
            change 4 * B.card ≤ m
            rw [← hAm]
            omega
          have hK_le : K ≤ ∑ i : Fin j, c i := by
            have := hg.2
            change m < 2 * ∑ i : Fin j, c i at this
            omega
          obtain ⟨k, hk_le, hk_sum⟩ := exists_sub_tuple_sum c K hK_le
          obtain ⟨a, ha⟩ := exists_fun_card_eq k hk_sum
          rw [Finset.mem_biUnion]
          refine ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
          · intro i; dsimp [k_of]; rw [ha i]; exact hk_le i
          · intro i; dsimp [k_of]; rw [ha i]; exact Nat.le_trans (Nat.mul_le_mul_left 4 (hk_le i)) (hc4 i)
        have hpiece_bound : ∀ a : Fin K → Fin j,
            (piece a).card * S_prev ^ (3 * K) ≤
              (6 * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
          intro a
          by_cases h4k : ∀ i : Fin j, 4 * k_of a i ≤ m
          · have hk_sum : ∑ i : Fin j, k_of a i = K := by
              have hfib := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
                (t := Finset.univ) (f := a) (fun x _ => Finset.mem_univ _)
              simpa [k_of] using hfib.symm
            -- Embed piece a into product over Fin j × {i : Fin t // j ≤ i.val}
            let P1 := (i : Fin j) → {gi : Fin N → Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) //
              k_of a i ≤ (Finset.univ.filter fun b => 4 ≤ (A.filter fun x => gi x = b).card).card}
            let P2 := (i : {i : Fin t // j ≤ i.val}) → Fin N → Fin (s i.1)
            let toG : P1 × P2 → G := fun ⟨p1, p2⟩ i =>
              if hi : i.val < j then (p1 ⟨i.val, hi⟩).1 else p2 ⟨i, by omega⟩
            have hpiece_sub : piece a ⊆ Finset.univ.image toG := by
              intro g hg
              rw [Finset.mem_filter] at hg
              rw [Finset.mem_image]
              refine ⟨⟨fun i => ⟨g ⟨i.val, lt_trans i.2 hj_lt⟩, hg.2.1 i⟩,
                fun i => g i.1⟩, Finset.mem_univ _, ?_⟩
              funext i
              by_cases hi : i.val < j
              · simp [toG, hi]
              · simp [toG, hi]
            have hpiece_card : (piece a).card ≤ Fintype.card P1 * Fintype.card P2 :=
              ((Finset.card_le_card hpiece_sub).trans Finset.card_image_le).trans
                (by simp [Fintype.card_prod])
            have hP1 : Fintype.card P1 = ∏ i : Fin j,
                (Finset.univ.filter fun gi : Fin N → Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                  k_of a i ≤ (Finset.univ.filter fun b => 4 ≤ (A.filter fun x => gi x = b).card).card).card := by
              simp only [P1, Fintype.card_pi, Fintype.card_subtype]
            have hP2 : Fintype.card P2 = ∏ i : {i : Fin t // j ≤ i.val}, s i.1 ^ N := by
              simp [P2, Fintype.card_pi, Fintype.card_fin]
            have hprod_split : (∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) * Fintype.card P2 =
                ∏ i : Fin t, s i ^ N := by
              rw [hP2]
              have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin t))
                (fun i : Fin t => i.val < j) (fun i => s i ^ N)
              have hl : (∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin t => i.val < j), s i ^ N := by
                refine Finset.prod_bij (fun i _ => ⟨i.val, lt_trans i.2 hj_lt⟩) ?_ ?_ ?_ ?_
                · intro i _; simp [i.2]
                · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
                · intro i hi; rw [Finset.mem_filter] at hi
                  exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, by ext; rfl⟩
                · intro i _; rfl
              have hr : (∏ i : {i : Fin t // j ≤ i.val}, s i.1 ^ N) =
                  ∏ i ∈ Finset.univ.filter (fun i : Fin t => ¬ i.val < j), s i ^ N := by
                refine Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_
                · intro i _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.not_lt.mpr i.2
                · intro i₁ _ i₂ _ h; exact Subtype.ext h
                · intro i hi; rw [Finset.mem_filter] at hi
                  exact ⟨⟨i, Nat.not_lt.mp hi.2⟩, Finset.mem_univ _, rfl⟩
                · intro i _; rfl
              rw [hl, hr, hsplit]
            -- Multiply card_bad_single over Fin j
            have hprod_single : (∏ i : Fin j,
                (Finset.univ.filter fun gi : Fin N → Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                  k_of a i ≤ (Finset.univ.filter fun b => 4 ≤ (A.filter fun x => gi x = b).card).card).card *
                    s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ (3 * k_of a i) * (k_of a i).factorial) ≤
                ∏ i : Fin j, (m ^ (4 * k_of a i) * s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) :=
              Finset.prod_le_prod' fun i _ =>
                card_bad_single (hs_pos _) A hAm (h4k i)
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hP1, Finset.prod_mul_distrib] at hprod_single
            have hSprev_prod : S_prev ^ (3 * K) ≤ ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ (3 * k_of a i) := by
              calc S_prev ^ (3 * K) = S_prev ^ (∑ i : Fin j, 3 * k_of a i) := by
                    congr 1; rw [← Finset.mul_sum, hk_sum]
                _ = ∏ i : Fin j, S_prev ^ (3 * k_of a i) := by rw [Finset.prod_pow_eq_pow_sum]
                _ ≤ ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ (3 * k_of a i) :=
                    Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (hSprev_le i) _
            have hm4K : (∏ i : Fin j, m ^ (4 * k_of a i)) = m ^ (4 * K) := by
              rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hk_sum]
            rw [hm4K] at hprod_single
            have h1 : Fintype.card P1 * S_prev ^ (3 * K) * (∏ i : Fin j, (k_of a i).factorial) ≤
                m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by
              calc Fintype.card P1 * S_prev ^ (3 * K) * (∏ i : Fin j, (k_of a i).factorial)
                  ≤ Fintype.card P1 * (∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ (3 * k_of a i)) *
                      (∏ i : Fin j, (k_of a i).factorial) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hSprev_prod)
                _ ≤ m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := hprod_single
            have h2 : Fintype.card P1 * S_prev ^ (3 * K) * K.factorial ≤
                j ^ K * m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by
              have hfac := factorial_sum_le_pow_mul_prod (k_of a)
              rw [hk_sum] at hfac
              calc Fintype.card P1 * S_prev ^ (3 * K) * K.factorial
                  ≤ Fintype.card P1 * S_prev ^ (3 * K) * (j ^ K * ∏ i : Fin j, (k_of a i).factorial) :=
                    Nat.mul_le_mul_left _ hfac
                _ = j ^ K * (Fintype.card P1 * S_prev ^ (3 * K) * ∏ i : Fin j, (k_of a i).factorial) := by ring
                _ ≤ j ^ K * (m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) :=
                    Nat.mul_le_mul_left _ h1
                _ = j ^ K * m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by ring
            have hmK : m ^ K ≤ 6 ^ K * K.factorial := by
              calc m ^ K ≤ (2 * K) ^ K := Nat.pow_le_pow_left (by omega) K
                _ = 2 ^ K * K ^ K := mul_pow 2 K K
                _ ≤ 2 ^ K * (3 ^ K * K.factorial) := Nat.mul_le_mul_left _ (pow_le_three_pow_mul_factorial K)
                _ = 6 ^ K * K.factorial := by rw [← mul_assoc, ← mul_pow]; norm_num
            have h3 : Fintype.card P1 * S_prev ^ (3 * K) * m ^ K ≤
                (6 * j) ^ K * m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by
              calc Fintype.card P1 * S_prev ^ (3 * K) * m ^ K
                  ≤ Fintype.card P1 * S_prev ^ (3 * K) * (6 ^ K * K.factorial) :=
                    Nat.mul_le_mul_left _ hmK
                _ = 6 ^ K * (Fintype.card P1 * S_prev ^ (3 * K) * K.factorial) := by ring
                _ ≤ 6 ^ K * (j ^ K * m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) :=
                    Nat.mul_le_mul_left _ h2
                _ = (6 * j) ^ K * m ^ (4 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by
                    rw [mul_pow]; ring
            have hm4K_split : m ^ (4 * K) = m ^ (3 * K) * m ^ K := by
              rw [← pow_add, show 3 * K + K = 4 * K by ring]
            rw [hm4K_split] at h3
            have h3_cancel : Fintype.card P1 * S_prev ^ (3 * K) ≤
                (6 * j) ^ K * m ^ (3 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N := by
              have hmpos : 0 < m ^ K := pow_pos (by omega) K
              have : (Fintype.card P1 * S_prev ^ (3 * K)) * m ^ K ≤
                  ((6 * j) ^ K * m ^ (3 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) * m ^ K := by
                linarith [h3]
              exact Nat.le_of_mul_le_mul_right this hmpos
            calc (piece a).card * S_prev ^ (3 * K)
                ≤ (Fintype.card P1 * Fintype.card P2) * S_prev ^ (3 * K) :=
                  Nat.mul_le_mul_right _ hpiece_card
              _ = (Fintype.card P1 * S_prev ^ (3 * K)) * Fintype.card P2 := by ring
              _ ≤ ((6 * j) ^ K * m ^ (3 * K) * ∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) * Fintype.card P2 :=
                  Nat.mul_le_mul_right _ h3_cancel
              _ = (6 * j) ^ K * m ^ (3 * K) *
                    ((∏ i : Fin j, s ⟨i.val, lt_trans i.2 hj_lt⟩ ^ N) * Fintype.card P2) := by ring
              _ = (6 * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by rw [hprod_split]
          · have hempty : piece a = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro g hg
              exact h4k (Finset.mem_filter.mp hg).2.2
            simp [hempty]
        have hsum_pieces : (Finset.univ.filter fun g : G =>
            m < 2 * ∑ i : Fin j,
              (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card).card *
              S_prev ^ (3 * K) ≤
            (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
          have h1 := (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
          have h2 := Nat.mul_le_mul_right (S_prev ^ (3 * K)) h1
          rw [Finset.sum_mul] at h2
          calc _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin K → Fin j)),
                ((6 * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N)) :=
              h2.trans (Finset.sum_le_sum fun a _ => hpiece_bound a)
            _ = j ^ K * ((6 * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N)) := by
              simp [Finset.card_univ, Fintype.card_fin]
            _ = (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
              rw [mul_pow, mul_pow]; ring
        exact hsum_pieces
      -- Sum over all A of size m
      have hbad_def : badAt m = (Finset.univ.powersetCard m).biUnion fun A =>
          Finset.univ.filter fun g : G =>
            m < 2 * ∑ i : Fin j,
              (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card := by
        dsimp [badAt]
        refine Finset.biUnion_congr rfl fun A _ => ?_
        rw [if_pos hlt]
      have hsum_A : (badAt m).card * S_prev ^ (3 * K) ≤
          Nat.choose N m * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
        rw [hbad_def]
        have h1 := Nat.mul_le_mul_right (S_prev ^ (3 * K))
          (Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin N)).powersetCard m)
            (t := fun A : Finset (Fin N) => Finset.univ.filter fun g : G =>
              m < 2 * ∑ i : Fin j,
                (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                  4 ≤ (A.filter fun x => g ⟨i.val, lt_trans i.2 hj_lt⟩ x = b).card).card))
        rw [Finset.sum_mul] at h1
        calc _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
              ((6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N)) :=
            h1.trans (Finset.sum_le_sum hsingle_A)
          _ = Nat.choose N m * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
            simp [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, mul_assoc]
      have hm_le_3K : m ≤ 3 * K := by omega
      have h_cancel_mm : (badAt m).card * m ^ m * S_prev ^ (3 * K) ≤
          (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by
        calc (badAt m).card * m ^ m * S_prev ^ (3 * K)
            = ((badAt m).card * S_prev ^ (3 * K)) * m ^ m := by ring
          _ ≤ (Nat.choose N m * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N)) * m ^ m :=
              Nat.mul_le_mul_right _ hsum_A
          _ = (m ^ m * Nat.choose N m) * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) := by ring
          _ ≤ (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K) * (∏ i : Fin t, s i ^ N) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (pow_mul_choose_le N m)))
      have hm_split : m ^ (3 * K) = m ^ (3 * K - m) * m ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le_3K]
      rw [hm_split] at h_cancel_mm
      have h_no_mm : (badAt m).card * S_prev ^ (3 * K) ≤
          (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m) * (∏ i : Fin t, s i ^ N) := by
        have hmpos : 0 < m ^ m := pow_pos (by omega) m
        have : ((badAt m).card * S_prev ^ (3 * K)) * m ^ m ≤
            ((3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m) * (∏ i : Fin t, s i ^ N)) * m ^ m := by
          linarith [h_cancel_mm]
        exact Nat.le_of_mul_le_mul_right this hmpos
      -- Now multiply by 2^(m+2) and compare exponents of 2
      have hd_step_j : 4 * d ⟨j - 1, by omega⟩ ≤ d ⟨j, hj_lt⟩ := by
        convert hd_step (j - 1) (by omega) using 2
        ext; simp; omega
      have hd_prev_ge : 2 * 4 ^ t ≤ d ⟨j - 1, by omega⟩ := hd_ge ⟨j - 1, by omega⟩
      have h_lin_exp : 16 + 4 * t ≤ d ⟨j - 1, by omega⟩ :=
        (two_mul_four_pow_ge_lin t ht_ge).trans hd_prev_ge
      have h_exp_cmp : 2 + (15 + 4 * t) * K + 3 * K * d ⟨j - 1, by omega⟩ ≤
          (3 * K - m) * d ⟨j, hj_lt⟩ := by
        have hK3 : 3 ≤ K := by omega
        have h_1 : 2 + (15 + 4 * t) * K ≤ (16 + 4 * t) * K := by nlinarith
        have h_2 : (16 + 4 * t) * K ≤ K * d ⟨j - 1, by omega⟩ :=
          Nat.mul_le_mul_right K h_lin_exp |>.trans_eq (mul_comm _ _)
        have h_3 : K + 3 * K ≤ 4 * (3 * K - m) := by omega
        calc 2 + (15 + 4 * t) * K + 3 * K * d ⟨j - 1, by omega⟩
            ≤ K * d ⟨j - 1, by omega⟩ + 3 * K * d ⟨j - 1, by omega⟩ := by omega
          _ = (K + 3 * K) * d ⟨j - 1, by omega⟩ := by ring
          _ ≤ 4 * (3 * K - m) * d ⟨j - 1, by omega⟩ := Nat.mul_le_mul_right _ h_3
          _ = (3 * K - m) * (4 * d ⟨j - 1, by omega⟩) := by ring
          _ ≤ (3 * K - m) * d ⟨j, hj_lt⟩ := Nat.mul_le_mul_left _ hd_step_j
      have h_num_le : 2 ^ (m + 2) * (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m) ≤
          S_prev ^ (3 * K) := by
        have h_6jj : 6 * j * j ≤ 2 ^ (3 + 4 * t) := by
          have hj4t : j ≤ 4 ^ t :=
            le_trans (by omega) (Nat.lt_pow_self (by norm_num : 1 < 4)).le
          calc 6 * j * j ≤ 8 * 4 ^ t * 4 ^ t :=
                Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hj4t) hj4t
            _ = 2 ^ 3 * (2 ^ 2) ^ t * (2 ^ 2) ^ t := by norm_num
            _ = 2 ^ (3 + 4 * t) := by
                rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
        have hm16 : m ≤ 2 ^ 4 * s ⟨j, hj_lt⟩ := by
          have : 16 = 2 ^ 4 := by norm_num
          omega
        have h3N : 2 ^ (m + 2) * (3 * N) ^ m ≤ 2 ^ (2 + 4 * K) * 2 ^ (m * L) := by
          have h3m : 3 ^ m ≤ 2 ^ (2 * m) := by
            calc 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
              _ = (2 ^ 2) ^ m := by norm_num
              _ = 2 ^ (2 * m) := by rw [← pow_mul]
          have hpowL : m + m * (L - 1) = m * L := by
            calc m + m * (L - 1) = m * (1 + (L - 1)) := by ring
              _ = m * L := by congr 1; omega
          calc 2 ^ (m + 2) * (3 * N) ^ m
              = 2 ^ (m + 2) * 3 ^ m * (2 ^ (L - 1)) ^ m := by rw [hN, mul_pow]; ring
            _ ≤ 2 ^ (m + 2) * 2 ^ (2 * m) * 2 ^ ((L - 1) * m) := by
                rw [← pow_mul]
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3m)
            _ = 2 ^ (2 + 2 * m) * 2 ^ (m + m * (L - 1)) := by
                rw [← pow_add, ← pow_add, ← pow_add, mul_comm (L - 1) m]
                congr 1; omega
            _ = 2 ^ (2 + 2 * m) * 2 ^ (m * L) := by rw [hpowL]
            _ ≤ 2 ^ (2 + 4 * K) * 2 ^ (m * L) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have h_jjK : (6 * j * j) ^ K ≤ 2 ^ ((3 + 4 * t) * K) := by
          calc (6 * j * j) ^ K ≤ (2 ^ (3 + 4 * t)) ^ K := Nat.pow_le_pow_left h_6jj K
            _ = 2 ^ ((3 + 4 * t) * K) := by rw [← pow_mul]
        have hm_pow : m ^ (3 * K - m) ≤
            2 ^ (8 * K) * 2 ^ ((3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩) := by
          have hd_j_le : d ⟨j, hj_lt⟩ ≤ L := (hd_le _).trans (Nat.div_le_self L 2)
          have hsub_mul : (3 * K - m) * (L - d ⟨j, hj_lt⟩) =
              (3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩ := Nat.mul_sub_left_distrib _ _ _
          have hm16' : m ≤ 2 ^ 4 * 2 ^ (L - d ⟨j, hj_lt⟩) := by
            simpa [hs_eq ⟨j, hj_lt⟩] using hm16
          calc m ^ (3 * K - m)
              ≤ (2 ^ 4 * 2 ^ (L - d ⟨j, hj_lt⟩)) ^ (3 * K - m) := Nat.pow_le_pow_left hm16' _
            _ = 2 ^ (4 * (3 * K - m)) * 2 ^ ((L - d ⟨j, hj_lt⟩) * (3 * K - m)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
            _ ≤ 2 ^ (8 * K) * 2 ^ ((3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩) := by
                rw [mul_comm (L - d ⟨j, hj_lt⟩), hsub_mul]
                exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hSprev_eq : S_prev ^ (3 * K) =
            2 ^ (3 * K * L - 3 * K * d ⟨j - 1, by omega⟩) := by
          dsimp [S_prev]
          rw [hs_eq ⟨j - 1, by omega⟩, ← pow_mul, mul_comm (L - d ⟨j - 1, by omega⟩),
            Nat.mul_sub_left_distrib]
        have h_exp_total :
            2 + 4 * K + (3 + 4 * t) * K + 8 * K +
              (m * L + ((3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩)) ≤
            3 * K * L - 3 * K * d ⟨j - 1, by omega⟩ := by
          have hd_j_le : d ⟨j, hj_lt⟩ ≤ L := (hd_le _).trans (Nat.div_le_self L 2)
          have h_le1 : (3 * K - m) * d ⟨j, hj_lt⟩ ≤ (3 * K - m) * L :=
            Nat.mul_le_mul_left _ hd_j_le
          have h_le2 : 3 * K * d ⟨j - 1, by omega⟩ ≤ 3 * K * L :=
            Nat.mul_le_mul_left _ ((hd_le _).trans (Nat.div_le_self L 2))
          have h_sumL : m * L + (3 * K - m) * L = 3 * K * L := by
            rw [← add_mul, Nat.add_sub_cancel' hm_le_3K]
          have h_lin : 2 + 4 * K + (3 + 4 * t) * K + 8 * K = 2 + (15 + 4 * t) * K := by ring
          rw [h_lin]
          omega
        calc 2 ^ (m + 2) * (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m)
            = (2 ^ (m + 2) * (3 * N) ^ m) * (6 * j * j) ^ K * m ^ (3 * K - m) := by ring
          _ ≤ (2 ^ (2 + 4 * K) * 2 ^ (m * L)) * 2 ^ ((3 + 4 * t) * K) *
                (2 ^ (8 * K) * 2 ^ ((3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩)) := by
              refine Nat.mul_le_mul (Nat.mul_le_mul h3N h_jjK) hm_pow
          _ = 2 ^ (2 + 4 * K + (3 + 4 * t) * K + 8 * K +
                (m * L + ((3 * K - m) * L - (3 * K - m) * d ⟨j, hj_lt⟩))) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
              congr 1; ring
          _ ≤ 2 ^ (3 * K * L - 3 * K * d ⟨j - 1, by omega⟩) :=
              Nat.pow_le_pow_right (by norm_num) h_exp_total
          _ = S_prev ^ (3 * K) := hSprev_eq.symm
      have h_mul_all : (2 ^ (m + 2) * (badAt m).card) * S_prev ^ (3 * K) ≤
          (∏ i : Fin t, s i ^ N) * S_prev ^ (3 * K) := by
        calc (2 ^ (m + 2) * (badAt m).card) * S_prev ^ (3 * K)
            = 2 ^ (m + 2) * ((badAt m).card * S_prev ^ (3 * K)) := by ring
          _ ≤ 2 ^ (m + 2) * ((3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m) *
                (∏ i : Fin t, s i ^ N)) := Nat.mul_le_mul_left _ h_no_mm
          _ = (2 ^ (m + 2) * (3 * N) ^ m * (6 * j * j) ^ K * m ^ (3 * K - m)) *
                (∏ i : Fin t, s i ^ N) := by ring
          _ ≤ S_prev ^ (3 * K) * (∏ i : Fin t, s i ^ N) := Nat.mul_le_mul_right _ h_num_le
          _ = (∏ i : Fin t, s i ^ N) * S_prev ^ (3 * K) := by ring
      exact Nat.le_of_mul_le_mul_right h_mul_all (pow_pos hSprev_pos _)
    · have hempty : (((Finset.univ : Finset (Fin N)).powersetCard m).biUnion fun _ => (∅ : Finset G)) = ∅ := by
        ext; simp
      simp [badAt, hlt, hempty]
  let badTotal : Finset G := (Finset.Icc 4 N).biUnion badAt
  have hbadTotal_lt : badTotal.card < Fintype.card G := by
    have hsum_geom : ∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m) < 2 ^ (N + 2) := by
      have hbij : ∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m) = ∑ r ∈ Finset.range (N - 3), 2 ^ r := by
        refine Finset.sum_bij (fun m _ => N - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
        · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨N - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have hgeom : ∀ k : ℕ, ∑ r ∈ Finset.range k, 2 ^ r < 2 ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
      rw [hbij]
      exact (hgeom (N - 3)).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hmul_total : 2 ^ (N + 2) * badTotal.card ≤
        (∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m)) * (∏ i : Fin t, s i ^ N) := by
      have h1 := Nat.mul_le_mul_right (2 ^ (N + 2)) (Finset.card_biUnion_le (s := Finset.Icc 4 N) (t := badAt))
      rw [Finset.sum_mul] at h1
      calc 2 ^ (N + 2) * badTotal.card
          ≤ ∑ m ∈ Finset.Icc 4 N, (badAt m).card * 2 ^ (N + 2) := by
              simpa [mul_comm (2 ^ (N + 2)) badTotal.card] using h1
        _ = ∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m) * (2 ^ (m + 2) * (badAt m).card) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_Icc] at hm
            have hpow : 2 ^ (N + 2) = 2 ^ (N - m) * 2 ^ (m + 2) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]; ring
        _ ≤ ∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m) * (∏ i : Fin t, s i ^ N) :=
            Finset.sum_le_sum fun m hm => Nat.mul_le_mul_left _ (hbad_m_bound m hm)
        _ = (∑ m ∈ Finset.Icc 4 N, 2 ^ (N - m)) * (∏ i : Fin t, s i ^ N) := (Finset.sum_mul _ _ _).symm
    have hprod_pos : 0 < ∏ i : Fin t, s i ^ N := Finset.prod_pos fun i _ => pow_pos (hs_pos i) N
    have hlt_mul : 2 ^ (N + 2) * badTotal.card < 2 ^ (N + 2) * (∏ i : Fin t, s i ^ N) :=
      hmul_total.trans_lt (Nat.mul_lt_mul_of_pos_right hsum_geom hprod_pos)
    have hlt := Nat.lt_of_mul_lt_mul_left hlt_mul
    have hGcard : Fintype.card G = ∏ i : Fin t, s i ^ N := by
      simp [G, Fintype.card_pi, Fintype.card_fin]
    omega
  have hnonempty : (Finset.univ \ badTotal).Nonempty := by
    have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badTotal)
    rw [Finset.card_univ] at hadd
    rw [← Finset.card_pos]
    omega
  obtain ⟨g, hg⟩ := hnonempty
  rw [Finset.mem_sdiff] at hg
  have hg_good : g ∉ badTotal := hg.2
  refine ⟨g, fun A hm4 hm8 => ?_⟩
  set m := A.card
  have hm_le_N : m ≤ N := (Finset.card_le_univ A).trans_eq (by simp)
  have hlt : 4 ≤ m ∧ m < 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i :=
    ⟨hm4, hm8⟩
  let hex : ∃ j, j < t ∧ 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => j < i.val), s i ≤ m :=
    ⟨t - 1, by omega, by
      simp [show Finset.univ.filter (fun i : Fin t => t - 1 < i.val) = ∅ by
        ext i; simp; omega]⟩
  set j := Nat.find hex
  have hj_spec := Nat.find_spec hex
  have hj_lt : j < t := hj_spec.1
  refine ⟨j, hj_lt, ?_, hj_spec.2⟩
  have hg_not_m : g ∉ badAt m := fun h =>
    hg_good (Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm4, hm_le_N⟩, h⟩)
  by_contra hbad
  push Not at hbad
  apply hg_not_m
  dsimp [badAt]
  refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
  rw [if_pos hlt]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩

theorem OMA.solution : OMA.R_erdos_585_R2.H2 := by
  refine ⟨1 / 32, by norm_num, Filter.eventually_atTop.mpr ⟨2 ^ 256, fun n hn => ?_⟩⟩
  set L := Nat.log 2 n
  have hL_ge : 256 ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have h2L_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set t := Nat.log 4 L / 2
  have hlog4L_ge : 4 ≤ Nat.log 4 L := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have ht_ge : 2 ≤ t := by omega
  have h4_2t_le : 4 ^ (2 * t) ≤ L :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 2 * t ≤ Nat.log 4 L)).trans
      (Nat.pow_log_le_self 4 (by omega))
  have hL_lt_4 : L < 4 ^ (2 * t + 2) :=
    (Nat.lt_pow_succ_log_self (by norm_num) L).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega : Nat.log 4 L + 1 ≤ 2 * t + 2))
  set N := 2 ^ (L - 1)
  let d : Fin t → ℕ := fun i => L / (2 * 4 ^ (t - 1 - i.val))
  let s : Fin t → ℕ := fun i => 2 ^ (L - d i)
  set M := ∑ i : Fin t, s i
  have hd_ge : ∀ i : Fin t, 2 * 4 ^ t ≤ d i := by
    intro i
    have hpow_le : 4 ^ (t - 1 - i.val) ≤ 4 ^ (t - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hden_le : 2 * 4 ^ (t - 1 - i.val) ≤ 2 * 4 ^ (t - 1) := Nat.mul_le_mul_left 2 hpow_le
    have hmul : 2 * 4 ^ (t - 1) * (2 * 4 ^ t) = 4 ^ (2 * t) := by
      calc 2 * 4 ^ (t - 1) * (2 * 4 ^ t)
          = (4 * 4 ^ (t - 1)) * 4 ^ t := by ring
        _ = 4 ^ t * 4 ^ t := by
            congr 1
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        _ = 4 ^ (2 * t) := by rw [← pow_add, two_mul]
    have h1 : 2 * 4 ^ t ≤ L / (2 * 4 ^ (t - 1)) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by rw [mul_comm, hmul]; exact h4_2t_le)
    exact h1.trans (Nat.div_le_div_left hden_le (by positivity))
  have hd_le : ∀ i : Fin t, d i ≤ L / 2 := by
    intro i
    have hden : 2 ≤ 2 * 4 ^ (t - 1 - i.val) :=
      Nat.le_mul_of_pos_right 2 (by positivity)
    exact Nat.div_le_div_left hden (by positivity)
  have hd_step : ∀ (i : ℕ) (hi : i + 1 < t),
      4 * d ⟨i, by omega⟩ ≤ d ⟨i + 1, hi⟩ := by
    intro i hi
    have hpow : 4 ^ (t - 1 - i) = 4 * 4 ^ (t - 1 - (i + 1)) := by
      rw [show t - 1 - i = (t - 1 - (i + 1)) + 1 by omega, pow_succ']
    dsimp [d]
    rw [hpow, show 2 * (4 * 4 ^ (t - 1 - (i + 1))) = 2 * 4 ^ (t - 1 - (i + 1)) * 4 by ring,
      ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ 4
  have hd_mono : ∀ {a b : Fin t}, a.val ≤ b.val → d a ≤ d b := by
    intro a b hab
    have hpow : 4 ^ (t - 1 - b.val) ≤ 4 ^ (t - 1 - a.val) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    exact Nat.div_le_div_left (Nat.mul_le_mul_left 2 hpow) (by positivity)
  have hs_pos : ∀ i : Fin t, 0 < s i := fun i => by positivity
  have hs_step : ∀ (i : ℕ) (hi : i + 1 < t),
      2 * s ⟨i + 1, hi⟩ ≤ s ⟨i, by omega⟩ := by
    intro i hi
    have h4 := hd_step i hi
    have hdi := hd_ge ⟨i, by omega⟩
    have hdi1 := hd_le ⟨i + 1, hi⟩
    have h4t : 4 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht_ge)
    dsimp [s]
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs_anti : ∀ {a b : Fin t}, a.val ≤ b.val → s b ≤ s a := by
    intro a b hab
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_left (hd_mono hab) L)
  have hs_tail_le : ∀ (j : ℕ) (hj : j < t),
      (∑ i ∈ Finset.univ.filter (fun i : Fin t => j ≤ i.val), s i) + s ⟨t - 1, by omega⟩ ≤
        2 * s ⟨j, hj⟩ := by
    intro j hj
    set r := t - 1 - j
    have hjr : r + j = t - 1 := by omega
    clear_value r
    induction r generalizing j with
    | zero =>
      have hjlast : j = t - 1 := by omega
      subst hjlast
      have hfilt : Finset.univ.filter (fun i : Fin t => t - 1 ≤ i.val) = {⟨t - 1, hj⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      omega
    | succ r ih =>
      have hj1 : j + 1 < t := by omega
      have hih := ih (j + 1) hj1 (by omega)
      have hsplit : Finset.univ.filter (fun i : Fin t => j ≤ i.val) =
          insert ⟨j, hj⟩ (Finset.univ.filter (fun i : Fin t => j + 1 ≤ i.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : ⟨j, hj⟩ ∉ Finset.univ.filter (fun i : Fin t => j + 1 ≤ i.val) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hst := hs_step j hj1
      omega
  have hM_le_N : M ≤ N := by
    have h0 := hs_tail_le 0 (by omega)
    have hall : Finset.univ.filter (fun i : Fin t => 0 ≤ i.val) = Finset.univ := by
      ext i; simp
    rw [hall] at h0
    have hd0 := hd_ge ⟨0, by omega⟩
    have h4t : 16 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) ht_ge)
    have h2s0 : 2 * s ⟨0, by omega⟩ ≤ N := by
      dsimp [s, N]
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNM_le_n : N + M ≤ n := by
    have h2N : N + N = 2 ^ L := by
      dsimp [N]
      rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
    omega
  let u : Fin N ↪ Fin n := ⟨fun a => ⟨a.val, by omega⟩, fun a b h =>
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  let v : Fin M ↪ Fin n := ⟨fun b => ⟨N + b.val, by omega⟩, fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; change N + a.val = N + b.val at this; omega)⟩
  have huv : ∀ a b, u a ≠ v b := by
    intro a b h
    have := congrArg Fin.val h
    change a.val = N + b.val at this
    omega
  obtain ⟨g, hg_prop⟩ := exists_good_g ht_ge hL_ge rfl d s hd_ge hd_le hd_step (fun _ => rfl)
    hs_pos hs_anti hs_tail_le
  let e : (i : Fin t) × Fin (s i) ≃ Fin M := finSigmaFinEquiv
  let f : Fin N → Fin t → Fin M := fun a i => e ⟨i, g i a⟩
  let ℓ : Fin M → Fin t := fun b => (e.symm b).1
  refine ⟨N, M, t, u, v, huv, f, ℓ, ?_, ?_, ?_⟩
  · intro a i
    dsimp [f, ℓ]
    simp
  · intro A hAne
    set m := A.card
    have hm_pos : 1 ≤ m := Finset.Nonempty.card_pos hAne
    have hm_le_N : m ≤ N := (Finset.card_le_univ A).trans_eq (by simp)
    by_cases hm4 : m < 4
    · refine ⟨t, ?_, ?_⟩
      · have hempty : Finset.univ.filter (fun b : Fin M => (ℓ b).val < t ∧
            4 ≤ (A.filter fun a => f a (ℓ b) = b).card) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          rw [Finset.mem_filter] at hb
          have hle := Finset.card_filter_le A (fun a => f a (ℓ b) = b)
          omega
        rw [hempty]; simp
      · have hempty : Finset.univ.filter (fun b : Fin M => t < (ℓ b).val) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro b hb
          rw [Finset.mem_filter] at hb
          exact absurd hb.2 (Nat.not_lt.mpr (ℓ b).2.le)
        rw [hempty]; simp
    · have hm4_ge : 4 ≤ m := by omega
      by_cases h0 : 8 * ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i ≤ m
      · refine ⟨0, ?_, ?_⟩
        · have hempty : Finset.univ.filter (fun b : Fin M => (ℓ b).val < 0 ∧
              4 ≤ (A.filter fun a => f a (ℓ b) = b).card) = ∅ := by
            ext b; simp
          rw [hempty]; simp
        · have hcard : (Finset.univ.filter fun b : Fin M => 0 < (ℓ b).val).card =
              ∑ i ∈ Finset.univ.filter (fun i : Fin t => 0 < i.val), s i := by
            have hbij : (Finset.univ.filter fun b : Fin M => 0 < (ℓ b).val).card =
                (Finset.univ.filter fun p : (i : Fin t) × Fin (s i) => 0 < p.1.val).card := by
              refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
              · intro b hb; rw [Finset.mem_filter] at hb ⊢; exact ⟨Finset.mem_univ _, hb.2⟩
              · intro b₁ _ b₂ _ h; exact e.symm.injective h
              · intro p hp; rw [Finset.mem_filter] at hp
                exact ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ℓ] using hp.2⟩, by simp⟩
            rw [hbij]
            have hsig : Finset.univ.filter (fun p : (i : Fin t) × Fin (s i) => 0 < p.1.val) =
                (Finset.univ.filter fun i : Fin t => 0 < i.val).sigma (fun i => Finset.univ) := by
              ext ⟨i, x⟩; simp
            rw [hsig, Finset.card_sigma]
            simp [Fintype.card_fin]
          rw [hcard]
          exact h0
      · obtain ⟨j, hj_lt, hg_j1, hg_j2⟩ := hg_prop A hm4_ge (by omega)
        refine ⟨j, ?_, ?_⟩
        · have hcard : (Finset.univ.filter fun b : Fin M => (ℓ b).val < j ∧
              4 ≤ (A.filter fun a => f a (ℓ b) = b).card).card =
              ∑ i : Fin j,
                (Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                  4 ≤ (A.filter fun a => g ⟨i.val, lt_trans i.2 hj_lt⟩ a = b).card).card := by
            have hbij : (Finset.univ.filter fun b : Fin M => (ℓ b).val < j ∧
                4 ≤ (A.filter fun a => f a (ℓ b) = b).card).card =
                ((Finset.univ : Finset (Fin j)).sigma (fun i : Fin j =>
                  Finset.univ.filter fun b : Fin (s ⟨i.val, lt_trans i.2 hj_lt⟩) =>
                    4 ≤ (A.filter fun a => g ⟨i.val, lt_trans i.2 hj_lt⟩ a = b).card)).card := by
              have hstep1 : (Finset.univ.filter fun b : Fin M => (ℓ b).val < j ∧
                  4 ≤ (A.filter fun a => f a (ℓ b) = b).card).card =
                  (Finset.univ.filter fun p : (i : Fin t) × Fin (s i) =>
                    p.1.val < j ∧ 4 ≤ (A.filter fun a => g p.1 a = p.2).card).card := by
                refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
                · intro b hb
                  rw [Finset.mem_filter] at hb ⊢
                  refine ⟨Finset.mem_univ _, hb.2.1, ?_⟩
                  have hfilt : (A.filter fun a => g (e.symm b).1 a = (e.symm b).2) =
                      (A.filter fun a => f a (ℓ b) = b) := by
                    ext a
                    simp only [Finset.mem_filter, f, ℓ]
                    constructor
                    · rintro ⟨ha, hga⟩
                      refine ⟨ha, ?_⟩
                      have hsig : (⟨(e.symm b).1, g (e.symm b).1 a⟩ : (i : Fin t) × Fin (s i)) =
                          e.symm b := Sigma.ext rfl (by simpa using hga)
                      rw [hsig, e.apply_symm_apply]
                    · rintro ⟨ha, hfa⟩
                      refine ⟨ha, ?_⟩
                      have hsig := congrArg e.symm hfa
                      rw [e.symm_apply_apply] at hsig
                      exact eq_of_heq (Sigma.ext_iff.mp hsig).2
                  rw [hfilt]
                  exact hb.2.2
                · intro b₁ _ b₂ _ h; exact e.symm.injective h
                · intro p hp
                  rw [Finset.mem_filter] at hp
                  refine ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.symm_apply_apply p⟩
                  · simpa [ℓ] using hp.2.1
                  · have hfilt : (A.filter fun a => f a (ℓ (e p)) = e p) =
                        (A.filter fun a => g p.1 a = p.2) := by
                      ext a
                      simp only [Finset.mem_filter, f, ℓ, Equiv.symm_apply_apply]
                      constructor
                      · rintro ⟨ha, hfa⟩
                        exact ⟨ha, eq_of_heq (Sigma.ext_iff.mp (e.injective hfa)).2⟩
                      · rintro ⟨ha, hga⟩
                        exact ⟨ha, congrArg e (Sigma.ext rfl (by simpa using hga))⟩
                    rw [hfilt]
                    exact hp.2.2
              rw [hstep1]
              refine Finset.card_bij (fun p hp =>
                  ⟨⟨p.1.val, (Finset.mem_filter.mp hp).2.1⟩, p.2⟩) ?_ ?_ ?_
              · intro p hp
                rw [Finset.mem_filter] at hp
                simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
                exact hp.2.2
              · intro p₁ hp₁ p₂ hp₂ h
                have h1 := Sigma.ext_iff.mp h
                have hidx : p₁.1 = p₂.1 := Fin.ext (by simpa using congrArg Fin.val h1.1)
                exact Sigma.ext hidx h1.2
              · intro q hq
                rw [Finset.mem_sigma, Finset.mem_filter] at hq
                refine ⟨⟨⟨q.1.val, lt_trans q.1.2 hj_lt⟩, q.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.2, hq.2.2⟩, rfl⟩
            rw [hbij, Finset.card_sigma]
          rw [hcard]
          omega
        · have hcard : (Finset.univ.filter fun b : Fin M => j < (ℓ b).val).card =
              ∑ i ∈ Finset.univ.filter (fun i : Fin t => j < i.val), s i := by
            have hbij : (Finset.univ.filter fun b : Fin M => j < (ℓ b).val).card =
                (Finset.univ.filter fun p : (i : Fin t) × Fin (s i) => j < p.1.val).card := by
              refine Finset.card_bij (fun b _ => e.symm b) ?_ ?_ ?_
              · intro b hb; rw [Finset.mem_filter] at hb ⊢; exact ⟨Finset.mem_univ _, hb.2⟩
              · intro b₁ _ b₂ _ h; exact e.symm.injective h
              · intro p hp; rw [Finset.mem_filter] at hp
                exact ⟨e p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ℓ] using hp.2⟩, by simp⟩
            rw [hbij]
            have hsig : Finset.univ.filter (fun p : (i : Fin t) × Fin (s i) => j < p.1.val) =
                (Finset.univ.filter fun i : Fin t => j < i.val).sigma (fun i => Finset.univ) := by
              ext ⟨i, x⟩; simp
            rw [hsig, Finset.card_sigma]
            simp [Fintype.card_fin]
          rw [hcard]
          exact hg_j2
  · have hn_le_4N : (n : ℝ) ≤ 4 * (N : ℝ) := by
      have h1 : n ≤ 4 * N := by
        have h4N : 4 * N = 2 ^ (L + 1) := by
          dsimp [N]
          calc 4 * 2 ^ (L - 1) = 2 ^ 2 * 2 ^ (L - 1) := by norm_num
            _ = 2 ^ (2 + (L - 1)) := by rw [← pow_add]
            _ = 2 ^ (L + 1) := by congr 1; omega
        omega
      exact_mod_cast h1
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      have hn1 : (1 : ℝ) < (n : ℝ) := by
        have : 1 < n := by
          have : 2 ^ 1 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
          omega
        exact_mod_cast this
      exact Real.log_pos hn1
    have hlogn_le : Real.log (n : ℝ) ≤ (4 : ℝ) ^ (2 * t + 2) := by
      have hn_le_2 : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast hn_lt.le
      have hlog_2 : Real.log ((n : ℝ)) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
              Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_2
          _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L + 1)
      have hlog2_le : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
      have hL1 : ((L + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (2 * t + 2) := by exact_mod_cast hL_lt_4
      calc Real.log (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * Real.log 2 := hlog_2
        _ ≤ ((L + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (by positivity)
        _ ≤ (4 : ℝ) ^ (2 * t + 2) := by simpa using hL1
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 8 * (t : ℝ) := by
      have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
        have : Real.log (4 : ℝ) = Real.log ((2 : ℝ) ^ 2) := by norm_num
        rw [this, Real.log_pow]
        push_cast
        have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
        linarith
      calc Real.log (Real.log (n : ℝ))
          ≤ Real.log ((4 : ℝ) ^ (2 * t + 2)) := Real.log_le_log hlogn_pos hlogn_le
        _ = ((2 * t + 2 : ℕ) : ℝ) * Real.log 4 := Real.log_pow 4 (2 * t + 2)
        _ ≤ ((2 * t + 2 : ℕ) : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (by positivity)
        _ = 4 * (t : ℝ) + 4 := by push_cast; ring
        _ ≤ 8 * (t : ℝ) := by
            have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
            linarith
    have hloglog_nonneg : 0 ≤ Real.log (Real.log (n : ℝ)) := by
      have hexp_le : Real.exp 1 ≤ (n : ℝ) := by
        have hexp3 : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
        have h3n : (3 : ℝ) ≤ (n : ℝ) := by
          have : 3 ≤ n := by
            have : 2 ^ 2 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
            omega
          exact_mod_cast this
        linarith
      have h1log : 1 ≤ Real.log (n : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
      exact Real.log_nonneg h1log
    calc (1 / 32 : ℝ) * (n : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ (1 / 32 : ℝ) * (4 * (N : ℝ)) * (8 * (t : ℝ)) := by
          refine mul_le_mul ?_ hloglog_le hloglog_nonneg (by positivity)
          exact mul_le_mul_of_nonneg_left hn_le_4N (by norm_num)
      _ = (N : ℝ) * (t : ℝ) := by ring
