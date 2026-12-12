import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1

-- Credit: @NathanNT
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

-- A dense window is determined by the first two points of a progression
-- and their two internal indices. In particular there are at most M²
-- windows for any given ordered pair of points.
private lemma dense_windows (M N : ℕ) (δ : ℝ)
    (localBound : ∀ B : Finset ℕ, B ⊆ Icc 1 M → δ * M < B.card →
      ∃ x ∈ B, ∃ y ∈ B, x < y ∧ 2 * y - x ∈ B) (A : Finset ℕ) :
    ((windows N M).filter fun p => δ * M < (sample N M A p).card).card ≤
      M ^ 2 * ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card := by
  let R := (windows N M).filter fun p => δ * M < (sample N M A p).card
  let T := (A ×ˢ A).filter fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A
  let I := Icc 1 M
  have exists_code (p) (hp : p ∈ R) :
      ∃ z ∈ (I ×ˢ I) ×ˢ T, z.1.1 < z.1.2 ∧
        z.2.1 + N = p.2 + z.1.1 * p.1 ∧ z.2.2 + N = p.2 + z.1.2 * p.1 := by
    obtain ⟨hwin,hr⟩ := mem_filter.mp hp
    have hd : 0 < p.1 := (mem_Icc.mp (mem_product.mp hwin).1).1
    obtain ⟨x,hx,y,hy,hxy,hz⟩ :=
      localBound (sample N M A p) (filter_subset _ _) hr
    obtain ⟨hxi,a,ha,he⟩ := mem_filter.mp hx
    obtain ⟨hyi,b,hb,hf⟩ := mem_filter.mp hy
    obtain ⟨_,c,hc,hg⟩ := mem_filter.mp hz
    have hlt := Nat.mul_lt_mul_of_pos_right hxy hd
    rw [Nat.sub_mul, mul_assoc] at hg
    have hab : a < b := by omega
    have hthird : 2 * b - a ∈ A := by rw [show 2*b-a=c by omega]; exact hc
    exact ⟨((x,y),(a,b)), mem_product.mpr ⟨mem_product.mpr ⟨hxi,hyi⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hab,hthird⟩⟩,hxy,he,hf⟩
  choose! code hmem hlt ha hb using exists_code
  have inj : Set.InjOn code (↑R : Set (ℕ × ℕ)) := by
    intro p hp q hq he
    have h1 := ha p hp
    have h2 := hb p hp
    have h3 := ha q hq
    have h4 := hb q hq
    rw [he] at h1 h2
    have hd : p.1 = q.1 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt (hlt q hq))
      rw [Nat.sub_mul,Nat.sub_mul]
      omega
    rw [hd] at h1
    exact Prod.ext hd (by omega)
  have hc := card_le_card_of_injOn code hmem inj
  simpa only [card_product, show I.card = M by simp [I,Nat.card_Icc], ← sq] using hc

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2_H1_R1_H1_R1.H2 := by
  intro M N δ hMN hsize hlocal A ha hdensity
  have hm : 0 < M := by
    by_contra! h
    norm_num [show M = 0 by omega] at hsize
  have hn := hm.trans_le hMN
  let D := N / M
  have hd : 0 < D := Nat.div_pos hMN hm
  let P := windows N M
  let R := P.filter fun p => δ * M < (sample N M A p).card
  let T := (A ×ˢ A).filter fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A
  have count : (D : ℝ) * M * A.card ≤
      (D : ℝ) * (2 * N) * (δ * M) + R.card * (M : ℝ) := by
    have hc : P.card = D * (2*N) := by simp [P,windows,D,Nat.card_Icc]
    calc
      _ ≤ ∑ p ∈ P, ((sample N M A p).card : ℝ) := by exact_mod_cast incidences N M A ha
      _ ≤ ∑ p ∈ P, (δ * M + if δ * M < (sample N M A p).card then (M : ℝ) else 0) := by
        apply sum_le_sum
        intro p _
        split
        · have hs : (sample N M A p).card ≤ M := by
            simpa [Nat.card_Icc] using card_le_card
              (show sample N M A p ⊆ Icc 1 M from filter_subset _ _)
          have hs' : ((sample N M A p).card : ℝ) ≤ M := by exact_mod_cast hs
          linarith
        · rename_i h
          simpa using le_of_not_gt h
      _ = _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, hc]
        simp [R]
  have hN : (0 : ℝ) < N := by positivity
  have hD : (0 : ℝ) < D := by positivity
  have hd' := (lt_div_iff₀ hN).mp hdensity
  have lower : 2 * D * N < R.card * M := by
    have h1 := mul_lt_mul_of_pos_left hd' (show 0 < (D : ℝ) * M by positivity)
    have h2 := mul_le_mul_of_nonneg_left hsize (show 0 ≤ (D : ℝ) * N by positivity)
    have h3 : 2 * (D : ℝ) * N < R.card * (M : ℝ) := by
      linarith [show 0 < (D : ℝ) * N by positivity]
    exact_mod_cast h3
  have cover : N ≤ 2 * D * M := by
    have he : N = N % M + M * D := (Nat.mod_add_div N M).symm
    have hu := Nat.mod_lt N hm
    have hl := Nat.mul_le_mul_left M (show 1 ≤ D from hd)
    rw [mul_one] at hl
    rw [mul_assoc, mul_comm D M]
    omega
  have rich : R.card ≤ M ^ 2 * T.card := dense_windows M N δ hlocal A
  calc
    N ^ 2 ≤ 2 * D * M * N := by rw [sq]; exact Nat.mul_le_mul_right _ cover
    _ = 2 * D * N * M := by ring
    _ < R.card * M * M := Nat.mul_lt_mul_of_pos_right lower hm
    _ ≤ (M ^ 2 * T.card) * M * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rich)
    _ = M ^ 4 * T.card := by ring
    _ ≤ M ^ 6 * T.card := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm (by decide))
