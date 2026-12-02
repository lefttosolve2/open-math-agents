import OMAStatements.S_arxiv_2307_01356

namespace OMA.X_arxiv_2307_01356

open OMA.S_arxiv_2307_01356 Finset

private noncomputable def block {k : ℕ} (p : ℝ) (s : Finset (Fin k)) : ℝ :=
  p^s.card * (1-p)^(k-s.card)

private noncomputable def pick {k : ℕ} (p : ℝ) (j : Fin k) (s : Finset (Fin k)) : ℝ :=
  if j ∈ s then block p s / s.card else 0

private theorem block_nonneg {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (s : Finset (Fin k)) : 0 ≤ block p s := by
  unfold block
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.2 hp₁) _)

private theorem pick_nonneg {k : ℕ} {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (j : Fin k) (s : Finset (Fin k)) : 0 ≤ pick p j s := by
  unfold pick
  split
  · exact div_nonneg (block_nonneg hp hp₁ _) (by positivity)
  · rfl

private theorem sum_pick {k : ℕ} (p : ℝ) (s : Finset (Fin k)) :
    (∑ j, pick p j s) = if s.Nonempty then block p s else 0 := by
  classical
  unfold pick
  rw [← sum_filter]
  have he : univ.filter (fun j => j ∈ s) = s := by ext j; simp
  rw [he, sum_const, nsmul_eq_mul]
  by_cases hs : s.Nonempty
  · rw [if_pos hs]
    field_simp [show (s.card : ℝ) ≠ 0 by exact_mod_cast (card_pos.2 hs).ne']
  · have he := not_nonempty_iff_eq_empty.1 hs
    simp [he]

private theorem nonempty_blocks {k : ℕ} (p : ℝ) :
    (∑ s : Finset (Fin k), if s.Nonempty then block p s else 0) = 1-(1-p)^k := by
  classical
  have hAll : (∑ s : Finset (Fin k), block p s) = 1 := by
    simpa [block] using (Fintype.sum_pow_mul_eq_add_pow (Fin k) p (1-p))
  rw [← sum_filter]
  have he : univ.filter (fun s : Finset (Fin k) => s.Nonempty) = univ.erase ∅ := by
    ext s
    simp [nonempty_iff_ne_empty]
  rw [he]
  have hpart := (univ : Finset (Finset (Fin k))).add_sum_erase (block p) (mem_univ ∅)
  rw [hAll] at hpart
  have hempty : block p (∅ : Finset (Fin k)) = (1-p)^k := by simp [block]
  rw [hempty] at hpart
  linarith only [hpart]

private theorem pick_uniform {k : ℕ} (p : ℝ) (j l : Fin k) :
    (∑ s : Finset (Fin k), pick p j s) = ∑ s : Finset (Fin k), pick p l s := by
  let e := Equiv.swap j l
  apply Fintype.sum_equiv e.finsetCongr
  intro s
  rw [Equiv.finsetCongr_apply]
  have he : l ∈ s.map e.toEmbedding ↔ j ∈ s := by
    have h : e j = l := Equiv.swap_apply_left _ _
    rw [← h]
    exact mem_map' e.toEmbedding
  simp only [pick, he, card_map, block]

private theorem pick_mass {k : ℕ} (hk : 0 < k) (p : ℝ) (j : Fin k) :
    (∑ s : Finset (Fin k), pick p j s) = (1-(1-p)^k)/(k : ℝ) := by
  apply (eq_div_iff (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')).2
  calc
    _ = ∑ l : Fin k, ∑ s : Finset (Fin k), pick p j s := by simp [nsmul_eq_mul, mul_comm]
    _ = ∑ l : Fin k, ∑ s : Finset (Fin k), pick p l s := sum_congr rfl fun l _ => pick_uniform p j l
    _ = _ := by rw [sum_comm]; simp only [sum_pick, nonempty_blocks]

private theorem block_product {n k : ℕ} (p : ℝ) (x : Fin n → Finset (Fin k)) :
    (∏ i, block p (x i)) = p^(∑ i, (x i).card) * (1-p)^(n*k-∑ i, (x i).card) := by
  have hs : (∑ i, (k-(x i).card)) + ∑ i, (x i).card = n*k := by
    rw [← sum_add_distrib]
    have h (i : Fin n) : (x i).card ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin _)
    simp [Nat.sub_add_cancel (h _)]
  have he : (∑ i, (k-(x i).card)) = n*k-∑ i, (x i).card := by omega
  simp only [block, prod_mul_distrib, prod_pow_eq_pow_sum, he]

set_option maxHeartbeats 2000000 in
private theorem positive_k (k n : ℕ) (hk : 0 < k) (p : ℝ) (hp : 0 < p) (hp₁ : p ≤ 1)
    (A : Finset (Fin n → Fin k)) :
    (A.card : ℝ)/(k : ℝ)^n ≤ muP n k p (upClosure (embed A))/(1-(1-p)^k)^n := by
  classical
  let B := upClosure (embed A)
  let U := 1-(1-p)^k
  have hU : 0 < U :=
    sub_pos.2 (pow_lt_one₀ (sub_nonneg.2 hp₁) (by linarith) hk.ne')
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hmem (x : Fin n → Finset (Fin k)) :
      x ∈ B ↔ ∃ z ∈ A, ∀ i, z i ∈ x i := by
    simp only [B,upClosure,embed,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,hy⟩
      exact ⟨z,hz,fun i => hy i (mem_singleton_self _)⟩
    · rintro ⟨z,hz,hz'⟩
      exact ⟨fun i => {z i},⟨z,hz,rfl⟩,fun i => singleton_subset_iff.2 (hz' i)⟩
  have hchoose (z : Fin n → Fin k) :
      (∑ x : Fin n → Finset (Fin k), ∏ i, pick p (z i) (x i)) = (U/(k : ℝ))^n := by
    rw [← Fintype.prod_sum]
    simp only [pick_mass hk, U, prod_const, card_univ, Fintype.card_fin]
  have hrow (x : Fin n → Finset (Fin k)) :
      (∑ z ∈ A, ∏ i, pick p (z i) (x i)) ≤ if x ∈ B then ∏ i, block p (x i) else 0 := by
    by_cases hx : x ∈ B
    · rw [if_pos hx]
      calc
        _ ≤ ∑ z : Fin n → Fin k, ∏ i, pick p (z i) (x i) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ =>
            prod_nonneg fun i _ => pick_nonneg hp.le hp₁ (z i) (x i))
        _ = ∏ i, ∑ j, pick p j (x i) :=
          (Fintype.prod_sum (fun i : Fin n => fun j : Fin k => pick p j (x i))).symm
        _ ≤ _ := by
          apply prod_le_prod
          · exact fun i _ => sum_nonneg fun j _ => pick_nonneg hp.le hp₁ j (x i)
          · intro i _
            rw [sum_pick]
            split
            · exact le_rfl
            · exact block_nonneg hp.le hp₁ _
    · rw [if_neg hx]
      apply le_of_eq
      apply sum_eq_zero
      intro z hz
      have h : ∃ i, z i ∉ x i := by
        by_contra! h
        exact hx ((hmem x).2 ⟨z,hz,h⟩)
      obtain ⟨i,hi⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [pick,hi])
  have hmass : (A.card : ℝ)*(U/(k : ℝ))^n ≤ muP n k p B := by
    calc
      _ = ∑ z ∈ A, ∑ x : Fin n → Finset (Fin k), ∏ i, pick p (z i) (x i) := by
        simp [hchoose,nsmul_eq_mul]
      _ = ∑ x : Fin n → Finset (Fin k), ∑ z ∈ A, ∏ i, pick p (z i) (x i) := sum_comm
      _ ≤ ∑ x : Fin n → Finset (Fin k), if x ∈ B then ∏ i, block p (x i) else 0 :=
        sum_le_sum fun x _ => hrow x
      _ = _ := by
        rw [← sum_filter]
        have he : univ.filter (fun x => x ∈ B) = B := by ext x; simp
        rw [he]
        simp only [muP, block_product]
  apply (div_le_div_iff₀ (pow_pos hkR _) (pow_pos hU _)).2
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hkR _)] at hmass
  exact hmass

theorem result : type_of% @OMA.S_arxiv_2307_01356.main := by
  intro k n p hp hp₁ A
  by_cases hk : 0 < k
  · exact positive_k k n hk p hp hp₁ A
  have he : k = 0 := by omega
  subst k
  cases n with
  | zero =>
    classical
    by_cases hA : A.Nonempty
    · have he : A = univ := by
        obtain ⟨x,hx⟩ := hA
        apply eq_univ_iff_forall.2
        intro y
        simpa only [Subsingleton.elim y x] using hx
      rw [he]
      simp [muP,upClosure,embed]
    · simp [not_nonempty_iff_eq_empty.1 hA,muP,upClosure,embed]
  | succ n => simp [pow_succ]

end OMA.X_arxiv_2307_01356

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01356.main := OMA.X_arxiv_2307_01356.result
