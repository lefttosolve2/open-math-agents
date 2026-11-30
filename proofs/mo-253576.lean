import OMAStatements.S_mo_253576

-- Problem: mo-253576 (statement written in this run, statements/mo-253576.lean)
-- Credit: @julianibarz

namespace OMA.Mo253576Proof

open S_mo_253576 Filter

abbrev Word (n a : ℕ) := Fin n → Fin a

abbrev Occurring (n k a : ℕ) :=
  {p : Word n a × Word k a // IsSubstring p.2 p.1}

abbrev Missing (n k a : ℕ) :=
  {p : Word n a × Word k a // ¬ IsSubstring p.2 p.1}

lemma card_occurring (n k a : ℕ) : Nat.card (Occurring n k a) = N n k a := by
  classical
  rw [Nat.card_eq_fintype_card, N, Fintype.card_subtype]

lemma count_partition (n k a : ℕ) :
    N n k a + Nat.card (Missing n k a) = a ^ n * a ^ k := by
  classical
  rw [← card_occurring, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  rw [Nat.add_sub_of_le (Fintype.card_subtype_le (fun p : Word n a × Word k a =>
    IsSubstring p.2 p.1))]
  simp

def window {n k a : ℕ} (s : Word n a) (j : ℕ) (hj : j + k ≤ n) : Word k a :=
  fun i => s ⟨j + i.1, (Nat.add_lt_add_left i.2 j).trans_le hj⟩

lemma at_full_length {n a : ℕ} {s t : Word n a} : IsSubstring t s ↔ t = s := by
  constructor
  · rintro ⟨j, hj, h⟩
    have : j = 0 := by omega
    subst j
    funext i
    simpa using h i
  · rintro rfl
    exact ⟨0, by simp, fun i => by simp⟩

lemma count_full_length (n a : ℕ) : N n n a = a ^ n := by
  rw [← card_occurring]
  let e : Occurring n n a ≃ Word n a :=
    { toFun := fun p => p.1.1
      invFun := fun s => ⟨(s, s), at_full_length.mpr rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (at_full_length.mp p.2).symm)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp

lemma count_le_total (n k a : ℕ) : N n k a ≤ a ^ n * a ^ k := by
  have h := count_partition n k a
  omega

lemma count_upper (n k a : ℕ) (hkn : k ≤ n) :
    N n k a ≤ a ^ n * min (a ^ k) (n - k + 1) := by
  classical
  let f : Word n a × Fin (n - k + 1) → Occurring n k a := fun p =>
    ⟨(p.1, window p.1 p.2 (by have := p.2.isLt; omega)), ⟨p.2, by
      have := p.2.isLt
      omega, fun _ => rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨s, t⟩, j, hj, h⟩
    refine ⟨(s, ⟨j, by omega⟩), Subtype.ext (Prod.ext rfl ?_)⟩
    exact (funext h).symm
  have hw := Fintype.card_le_of_surjective f hf
  rw [← Nat.card_eq_fintype_card (α := Occurring n k a), card_occurring] at hw
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hw
  rcases le_total (a ^ k) (n - k + 1) with h | h
  · simpa only [min_eq_left h] using count_le_total n k a
  · simpa only [min_eq_right h] using hw

-- Choose the pattern first, then choose each block from its complement.
lemma count_avoiding {ι β γ : Type} [Fintype ι] [Fintype β] [Fintype γ] :
    Nat.card {p : ((ι → β) × γ) × β // ∀ i, p.1.1 i ≠ p.2} =
      Fintype.card β * ((Fintype.card β - 1) ^ Fintype.card ι * Fintype.card γ) := by
  classical
  let e : {p : ((ι → β) × γ) × β // ∀ i, p.1.1 i ≠ p.2} ≃
      (Σ t : β, (ι → {b : β // b ≠ t}) × γ) :=
    { toFun := fun p => ⟨p.1.2, (fun i => ⟨p.1.1.1 i, p.2 i⟩), p.1.1.2⟩
      invFun := fun p => ⟨((fun i => (p.2.1 i).1, p.2.2), p.1), fun i => (p.2.1 i).2⟩
      left_inv := by rintro ⟨⟨⟨f, g⟩, t⟩, h⟩; rfl
      right_inv := by rintro ⟨t, f, g⟩; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

-- Complete blocks are indexed by block number and offset. The tail is indexed separately.
def blockIndices (n k : ℕ) : ((Fin (n / k) × Fin k) ⊕ Fin (n % k)) ≃ Fin n :=
  ((Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans
    (finCongr (by simpa [Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div n k))

lemma block_index_val {n k : ℕ} (b : Fin (n / k)) (i : Fin k) :
    (blockIndices n k (Sum.inl (b, i))).val = b.val * k + i.val := by
  change i.val + k * b.val = b.val * k + i.val
  ac_rfl

def wordParts (n k a : ℕ) :
    Word n a ≃ (Fin (n / k) → Word k a) × Word (n % k) a :=
  ((Equiv.arrowCongr (blockIndices n k).symm (Equiv.refl (Fin a))).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

lemma block_end {n k : ℕ} (b : Fin (n / k)) : b.val * k + k ≤ n := by
  rw [← Nat.succ_mul]
  exact (Nat.mul_le_mul_right k b.isLt).trans (Nat.div_mul_le_self n k)

lemma block_eq_window {n k a : ℕ} (s : Word n a) (b : Fin (n / k)) :
    (wordParts n k a s).1 b = window s (b.val * k) (block_end b) := by
  funext i
  change s (blockIndices n k (Sum.inl (b, i))) = _
  exact congrArg s (Fin.ext (block_index_val b i))

abbrev AvoidsAligned (n k a : ℕ) (p : Word n a × Word k a) :=
  ∀ b : Fin (n / k), (wordParts n k a p.1).1 b ≠ p.2

lemma missing_avoids_aligned {n k a : ℕ} {p : Word n a × Word k a}
    (h : ¬ IsSubstring p.2 p.1) : AvoidsAligned n k a p := by
  intro b hb
  rw [block_eq_window] at hb
  exact h ⟨b.val * k, block_end b, fun i => congrFun hb.symm i⟩

lemma avoiding_one_is_missing {n a : ℕ} {p : Word n a × Word 1 a}
    (h : AvoidsAligned n 1 a p) : ¬ IsSubstring p.2 p.1 := by
  rintro ⟨j, hj, ht⟩
  let b : Fin (n / 1) := ⟨j, by simpa using (show j < n by omega)⟩
  apply h b
  rw [block_eq_window]
  funext i
  change p.1 ⟨b.val * 1 + i.val, _⟩ = p.2 i
  exact (congrArg p.1 (Fin.ext (by simp [b]))).trans (ht i).symm

lemma count_aligned_missing (n k a : ℕ) :
    Nat.card {p // AvoidsAligned n k a p} =
      a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) := by
  classical
  let e := Equiv.prodCongr (wordParts n k a) (Equiv.refl (Word k a))
  have e' : {p // AvoidsAligned n k a p} ≃
      {p : ((Fin (n / k) → Word k a) × Word (n % k) a) × Word k a //
        ∀ b, p.1.1 b ≠ p.2} := e.subtypeEquiv fun _ => Iff.rfl
  rw [Nat.card_congr e', count_avoiding]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_add]
  ac_rfl

lemma count_missing_le (n k a : ℕ) :
    Nat.card (Missing n k a) ≤ a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) := by
  rw [← count_aligned_missing]
  exact Nat.card_le_card_of_injective (fun p : Missing n k a =>
    (⟨p.1, missing_avoids_aligned p.2⟩ : {p // AvoidsAligned n k a p}))
    (fun _ _ h => Subtype.ext (congrArg (fun q : {p // AvoidsAligned n k a p} => q.val) h))

lemma count_lower (n k a : ℕ) :
    a ^ (n + k) - a ^ (k + n % k) * (a ^ k - 1) ^ (n / k) ≤ N n k a := by
  rw [pow_add]
  have h := count_partition n k a
  have hm := count_missing_le n k a
  omega

lemma count_one (n a : ℕ) : N n 1 a = a * (a ^ n - (a - 1) ^ n) := by
  have he : Nat.card (Missing n 1 a) = Nat.card {p // AvoidsAligned n 1 a p} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
      ⟨missing_avoids_aligned, avoiding_one_is_missing⟩)
  have h := count_partition n 1 a
  rw [he, count_aligned_missing] at h
  simp only [pow_one, Nat.mod_one, Nat.add_zero, Nat.div_one] at h
  rw [Nat.mul_sub_left_distrib, mul_comm a (a ^ n)]
  omega

-- The normalized count is at most the number of patterns. The missing fraction decays geometrically.
lemma count_limit (k a : ℕ) (hk : 1 ≤ k) (ha : 1 ≤ a) :
    Tendsto (fun n : ℕ => (N n k a : ℝ) / (a : ℝ) ^ n) atTop (nhds ((a : ℝ) ^ k)) := by
  let A : ℝ := a
  let q : ℝ := (A ^ k - 1) / A ^ k
  have haNat : 0 < a := ha
  have haReal : 0 < A := (Nat.cast_pos (α := ℝ)).2 haNat
  have hBaseNat : 1 ≤ a ^ k := pow_pos haNat k
  have hBase : (1 : ℝ) ≤ A ^ k := by
    simpa only [Nat.cast_one, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).2 hBaseNat
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hBase) (pow_pos haReal _).le
  have hq1 : q < 1 := (div_lt_iff₀ (pow_pos haReal _)).2 (by
    simpa only [one_mul] using sub_lt_self (A ^ k) zero_lt_one)
  have hdiv : Tendsto (fun n : ℕ => n / k) atTop atTop := by
    refine tendsto_atTop.2 (fun m => eventually_atTop.2 ⟨m * k, fun n hn => ?_⟩)
    exact (Nat.le_div_iff_mul_le hk).2 hn
  have hdecay : Tendsto (fun n : ℕ => q ^ (n / k)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hdiv
  have hlimit : Tendsto (fun n : ℕ => A ^ k - A ^ k * q ^ (n / k))
      atTop (nhds (A ^ k)) := by
    simpa only [mul_zero, sub_zero] using (hdecay.const_mul (A ^ k)).const_sub (A ^ k)
  change Tendsto (fun n : ℕ => (N n k a : ℝ) / A ^ n) atTop (nhds (A ^ k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlimit tendsto_const_nhds ?_ ?_
  · intro n
    have hsplit : A ^ n = A ^ (n % k) * (A ^ k) ^ (n / k) := by
      calc
        A ^ n = A ^ (n % k + k * (n / k)) :=
          congrArg (fun m : ℕ => A ^ m) (Nat.mod_add_div n k).symm
        _ = _ := by rw [pow_add, pow_mul]
    have hgap : (A ^ k * q ^ (n / k)) * A ^ n =
        A ^ (k + n % k) * (A ^ k - 1) ^ (n / k) := by
      have hcancel : q * A ^ k = A ^ k - 1 :=
        div_mul_cancel₀ _ (pow_ne_zero _ haReal.ne')
      rw [hsplit, pow_add, ← hcancel, mul_pow]
      ac_rfl
    have hmissing : (Nat.card (Missing n k a) : ℝ) ≤
        A ^ (k + n % k) * (A ^ k - 1) ^ (n / k) := by
      have h := (Nat.cast_le (α := ℝ)).2 (count_missing_le n k a)
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hBaseNat, Nat.cast_one] using h
    have htotal : (N n k a : ℝ) + (Nat.card (Missing n k a) : ℝ) = A ^ n * A ^ k := by
      have h := congrArg (fun m : ℕ => (m : ℝ)) (count_partition n k a)
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
    apply (le_div_iff₀ (pow_pos haReal n)).2
    change (A ^ k - A ^ k * q ^ (n / k)) * A ^ n ≤ (N n k a : ℝ)
    rw [sub_mul, mul_comm (A ^ k) (A ^ n), hgap]
    linarith only [hmissing, htotal]
  · intro n
    apply (div_le_iff₀ (pow_pos haReal n)).2
    change (N n k a : ℝ) ≤ A ^ k * A ^ n
    rw [mul_comm]
    have h := (Nat.cast_le (α := ℝ)).2 (count_le_total n k a)
    simpa only [Nat.cast_mul, Nat.cast_pow] using h

end OMA.Mo253576Proof

theorem OMA.solution : type_of% @OMA.S_mo_253576.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun n a _ => Mo253576Proof.count_one n a
  · exact fun n a _ _ => Mo253576Proof.count_full_length n a
  · exact fun n k a _ hkn _ => Mo253576Proof.count_upper n k a hkn
  · exact fun n k a _ _ _ => Mo253576Proof.count_lower n k a
  · exact Mo253576Proof.count_limit
