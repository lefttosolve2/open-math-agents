import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1

-- Credit: @NathanNT
-- Window incidence and coding lemmas adapted from my earlier arguments
-- https://github.com/lefttosolve2/open-math-agents/pull/270498
-- https://github.com/lefttosolve2/open-math-agents/pull/270894
open Finset

-- Sample the positions t + i*d - N. Using t in [1,2N] lets every
-- element of A occur at every internal index, including at the boundary.
private def sample (N M : ℕ) (A : Finset ℕ) (p : ℕ × ℕ) : Finset ℕ :=
  (Icc 1 M).filter fun i => ∃ a ∈ A, a + N = p.2 + i * p.1

private def windows (N M : ℕ) := Icc 1 (N / M) ×ˢ Icc 1 (2 * N)

private lemma incidences (N M : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    (N / M) * M * A.card ≤ ∑ p ∈ windows N M, (sample N M A p).card := by
  let T := (Icc 1 (N / M) ×ˢ Icc 1 M) ×ˢ A
  let encode : (ℕ × ℕ) × ℕ → (Σ _ : ℕ × ℕ, ℕ) :=
    fun z => ⟨(z.1.1,z.2 + N - z.1.2 * z.1.1), z.1.2⟩
  have info {d i a : ℕ} (h : ((d,i),a) ∈ T) :
      d ∈ Icc 1 (N/M) ∧ i ∈ Icc 1 M ∧ a ∈ A ∧ i*d ≤ N := by
    obtain ⟨hdi,ha⟩ := mem_product.mp h
    obtain ⟨hd,hi⟩ := mem_product.mp hdi
    refine ⟨hd,hi,ha,?_⟩
    exact (Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp hd).2).trans (Nat.mul_div_le N M)
  rw [← card_sigma]
  have hc : T.card = (N/M) * M * A.card := by simp [T, Nat.card_Icc]
  rw [← hc]
  apply card_le_card_of_injOn encode
  · rintro ⟨⟨d,i⟩,a⟩ h
    obtain ⟨hd,hi,ha,hle⟩ := info h
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA ha)
    exact mem_sigma.mpr ⟨mem_product.mpr ⟨hd,mem_Icc.mpr
      (show 1 ≤ a+N-i*d ∧ a+N-i*d ≤ 2*N by omega)⟩,
      mem_filter.mpr ⟨hi,a,ha,by dsimp [encode]; omega⟩⟩
  · rintro ⟨⟨d,i⟩,a⟩ h ⟨⟨e,j⟩,b⟩ g he
    have hu := (info h).2.2.2
    have hv := (info g).2.2.2
    have hp := congrArg Sigma.fst he
    have hi := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ => z.2) he
    simp only [encode, Prod.mk.injEq] at hp hi
    obtain ⟨rfl,hp⟩ := hp
    subst j
    have : a = b := by omega
    rw [this]


private def progressions (k N : ℕ) (A : Finset ℕ) :=
  (A ×ˢ range (N+1)).filter (fun p => ∀ i ∈ range k, p.1 + i * p.2 ∈ A)

-- A code consists of the starting index and step of a local progression,
-- together with the starting point and step of its image in A.
private lemma dense_windows (k M N : ℕ) (hk : 3 ≤ k) (δ : ℝ)
    (localBound : ∀ B : Finset ℕ, B ⊆ Icc 1 M → δ * M < B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ B) (A : Finset ℕ) (ha : A ⊆ Icc 1 N) :
    ((windows N M).filter fun p => δ * M < (sample N M A p).card).card ≤
      M ^ 2 * (progressions k N A).card := by
  let R := (windows N M).filter fun p => δ * M < (sample N M A p).card
  let T := progressions k N A
  let I := Icc 1 M
  have exists_code (p) (hp : p ∈ R) :
      ∃ z ∈ (I ×ˢ I) ×ˢ T, 0 < z.1.2 ∧
        z.2.1 + N = p.2 + z.1.1 * p.1 ∧ z.2.2 = z.1.2 * p.1 := by
    obtain ⟨_,hr⟩ := mem_filter.mp hp
    obtain ⟨x,d,hd,hs⟩ := localBound (sample N M A p) (filter_subset _ _) hr
    have hx : x ∈ sample N M A p := by simpa using hs 0 (by omega)
    have hxd : x+d ∈ sample N M A p := by simpa using hs 1 (by omega)
    obtain ⟨hxi,a,ha',he⟩ := mem_filter.mp hx
    have hdM : x+d ≤ M := (mem_Icc.mp (mem_filter.mp hxd).1).2
    have hseq (i : ℕ) (hi : i < k) : a + i * (d*p.1) ∈ A := by
      obtain ⟨_,b,hb,hb'⟩ := mem_filter.mp (hs i hi)
      rw [add_mul, mul_assoc] at hb'
      rw [show a + i * (d * p.1) = b by omega]
      exact hb
    have hbound : a + d*p.1 ≤ N := by
      simpa using (mem_Icc.mp (ha (hseq 1 (by omega)))).2
    exact ⟨((x,d),(a,d*p.1)), mem_product.mpr ⟨mem_product.mpr ⟨hxi,mem_Icc.mpr
      ⟨hd,by dsimp; omega⟩⟩,mem_filter.mpr ⟨mem_product.mpr
      ⟨ha',mem_range.mpr (by dsimp; omega)⟩,fun i hi => hseq i (mem_range.mp hi)⟩⟩,hd,he,rfl⟩
  choose! code hmem hpos ha' hb using exists_code
  have inj : Set.InjOn code (↑R : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have hp₁ := ha' p hp
    have hp₂ := hb p hp
    rw [he] at hp₁ hp₂
    have hd := Nat.eq_of_mul_eq_mul_left (hpos q hq) (hp₂.symm.trans (hb q hq))
    rw [hd] at hp₁
    exact Prod.ext hd (Nat.add_right_cancel (hp₁.symm.trans (ha' q hq)))
  have hc := card_le_card_of_injOn code hmem inj
  simpa only [card_product, show I.card = M by simp [I,Nat.card_Icc], ← sq] using hc


theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R1_H2_R2_H1_R1.H2 := by
  intro k M t hk ht htM htest N A hA hden
  let T := progressions k N A
  change (N : ℝ)^2 ≤ (M : ℝ)^8 * T.card
  have ht0 : 0 < t := by linarith
  have hm2 : 2 ≤ M := by exact_mod_cast ht.trans htM
  have hm : 0 < M := by omega
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  by_cases hN : N = 0
  · rw [hN]
    norm_num
    positivity
  have hn : (0 : ℝ) < N := by positivity
  by_cases hMN : M ≤ N
  case neg =>
    -- A single constant progression suffices for short intervals.
    have hne : A.Nonempty := by
      by_contra he
      simp [not_nonempty_iff_eq_empty.mp he] at hden
      exact hN hden
    obtain ⟨a,ha⟩ := hne
    have hc : 1 ≤ (T.card : ℝ) := by
      have hh : T.Nonempty := ⟨(a,0), mem_filter.mpr
        ⟨mem_product.mpr ⟨ha,mem_range.mpr (by omega)⟩,by simp [ha]⟩⟩
      exact_mod_cast (show 1 ≤ T.card from hh.card_pos)
    calc
      _ ≤ (M : ℝ)^2 := by gcongr;omega
      _ ≤ (M : ℝ)^8 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hc
  let D := N / M
  let P := windows N M
  let δ := 1 / (4*t)
  let R := P.filter fun p => δ * M < (sample N M A p).card
  have hD : 0 < D := Nat.div_pos hMN hm
  have htest' : ∀ B : Finset ℕ, B ⊆ Icc 1 M → δ * M < B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ B := by
    intro B hB hb
    unfold δ at hb
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm (B.card : ℝ)] at hb
    obtain ⟨x,d,hd,hs⟩ := htest B hB hb.le
    exact ⟨x,d,hd,fun i hi => hs i (mem_range.mpr hi)⟩
  have rich : R.card ≤ M ^ 2 * T.card := dense_windows k M N hk δ htest' A hA
  -- Pay M for each window and an additional 4tM only for rich ones.
  -- This estimate remains valid even when M/(4t) is less than one.
  have hc : P.card = D * (2*N) := by simp [P,windows,D,Nat.card_Icc]
  have budget : 4*t*((D : ℝ)*M*A.card) ≤
      (D : ℝ) * (2 * N) * (M : ℝ) + R.card * (4*t*M) := by
    calc
      _ ≤ 4*t*∑ p ∈ P, ((sample N M A p).card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast incidences N M A hA) (by positivity)
      _ ≤ ∑ p ∈ P, ((M : ℝ) +
          if δ * M < (sample N M A p).card then 4*t*M else 0) := by
        rw [mul_sum]
        apply sum_le_sum
        intro p _
        split
        · have hs : (sample N M A p).card ≤ M := by
            simpa [Nat.card_Icc] using card_le_card
              (show sample N M A p ⊆ Icc 1 M from filter_subset _ _)
          have hs' : ((sample N M A p).card : ℝ) ≤ M := by exact_mod_cast hs
          exact (mul_le_mul_of_nonneg_left hs' (by positivity)).trans (le_add_of_nonneg_left hm'.le)
        · rename_i h
          have h' := le_of_not_gt h
          unfold δ at h'
          rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),mul_comm] at h'
          simpa using h'
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hc]
        simp [R]
  have lower : (D : ℝ)*N ≤ 2*t*R.card := by
    have hh := mul_le_mul_of_nonneg_left hden (show 0 ≤ (D : ℝ)*M by positivity)
    apply le_of_mul_le_mul_right _ hm'
    linarith
  have cover : N ≤ 2 * D * M := by
    have he : N = N % M + M * D := (Nat.mod_add_div N M).symm
    have hu := Nat.mod_lt N hm
    have hl := Nat.mul_le_mul_left M (show 1 ≤ D from hD)
    rw [mul_one] at hl
    rw [mul_assoc, mul_comm D M]
    omega
  have rich' : (R.card : ℝ) ≤ (M : ℝ)^2 * T.card := by exact_mod_cast rich
  have h4 : 4 ≤ (M : ℝ)^4 := by
    have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (ht.trans htM) 4
    norm_num at hs
    linarith
  calc
    (N : ℝ)^2 ≤ 2 * (D : ℝ) * (M : ℝ) * N := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast cover) hn.le
    _ = 2 * (M : ℝ) * ((D : ℝ) * N) := by ring
    _ ≤ 2 * (M : ℝ) * (2 * t * R.card) := mul_le_mul_of_nonneg_left lower (by positivity)
    _ ≤ 2 * (M : ℝ) * (2 * (M : ℝ) * ((M : ℝ)^2 * T.card)) := by gcongr
    _ = 4 * (M : ℝ)^4 * T.card := by ring
    _ ≤ (M : ℝ)^4 * (M : ℝ)^4 * T.card := by gcongr
    _ = _ := by ring
