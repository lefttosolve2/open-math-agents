import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1

-- Credit: @NathanNT
-- The incidence estimate is adapted from my three-term argument in
-- https://github.com/lefttosolve2/open-math-agents/pull/270498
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
  ((Icc 1 N) ×ˢ range (N+1)).filter (fun p => ∀ i < k, p.1 + i * p.2 ∈ A)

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
      ⟨ha ha',mem_range.mpr (by dsimp; omega)⟩,hseq⟩⟩,hd,he,rfl⟩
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

private lemma many (k M N : ℕ) (hk : 3 ≤ k) (δ : ℝ)
    (hMN : M ≤ N) (hsize : 100 ≤ δ * M)
    (hlocal : ∀ B : Finset ℕ, B ⊆ Icc 1 M → δ * M < B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ B)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 N)
    (hdensity : 8 * δ < (A.card : ℝ) / N) :
    N ^ 2 < M ^ 4 * (progressions k N A).card := by
  have hm : 0 < M := by
    by_contra! h
    norm_num [show M = 0 by omega] at hsize
  have hn := hm.trans_le hMN
  let D := N / M
  have hd : 0 < D := Nat.div_pos hMN hm
  let P := windows N M
  let R := P.filter fun p => δ * M < (sample N M A p).card
  let T := progressions k N A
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
  have rich : R.card ≤ M ^ 2 * T.card := dense_windows k M N hk δ hlocal A ha
  calc
    N ^ 2 ≤ 2 * D * M * N := by rw [sq]; exact Nat.mul_le_mul_right _ cover
    _ = 2 * D * N * M := by ring
    _ < R.card * M * M := Nat.mul_lt_mul_of_pos_right lower hm
    _ ≤ (M ^ 2 * T.card) * M * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rich)
    _ = M ^ 4 * T.card := by ring

open Filter Real

-- Take the integral eighth root. The factor M⁴ in the counting bound
-- is small enough, while log M remains comparable with log N.
private lemma scale (L : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ M : ℕ,
    L ≤ M ∧ 2 ≤ M ∧ M ^ 8 ≤ N ∧
    100 * log (M : ℝ) ^ 5 ≤ M ∧ 8 * log (N : ℝ) ^ 4 < log (M : ℝ) ^ 5 := by
  obtain ⟨T,hT⟩ := exists_nat_gt (exp 600000)
  let U := max T (max L 2)
  filter_upwards [eventually_ge_atTop (U ^ 8)] with N hN
  have hex : ∃ m : ℕ, N < (m+1)^8 :=
    ⟨N, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  let M := Nat.find hex
  have hhi : N < (M+1)^8 := Nat.find_spec hex
  have hu : U ≤ M := by
    by_contra! h
    exact hhi.not_ge ((Nat.pow_le_pow_left (by omega : M+1 ≤ U) 8).trans hN)
  have ht : T ≤ M := le_trans (le_max_left _ _) hu
  have hml : max L 2 ≤ M := le_trans (le_max_right _ _) hu
  obtain ⟨hl, hm⟩ := max_le_iff.mp hml
  have hlo : M ^ 8 ≤ N := by
    have he := Nat.find_min hex (show M-1 < M by omega)
    rw [Nat.sub_add_cancel (by omega)] at he
    exact le_of_not_gt he
  have hmn : M ≤ N := (Nat.le_self_pow (by decide) M).trans hlo
  have hm' : (2 : ℝ) ≤ M := by exact_mod_cast hm
  have hm0 : 0 < (M : ℝ) := by linarith
  have hn' : (2 : ℝ) ≤ N := by exact_mod_cast hm.trans hmn
  have hlm : 600000 < log (M : ℝ) := by
    apply (lt_log_iff_exp_lt hm0).mpr
    exact hT.trans_le (by exact_mod_cast ht)
  have hlm0 : 0 < log (M : ℝ) := by linarith
  have hln : log (N : ℝ) ≤ 16 * log (M : ℝ) := by
    have h : (N : ℝ) ≤ (M : ℝ) ^ 16 := by
      calc
        _ ≤ ((M : ℝ) + 1)^8 := by exact_mod_cast hhi.le
        _ ≤ ((M : ℝ)^2)^8 := by gcongr; nlinarith
        _ = _ := by rw [← pow_mul]
    have he := Real.log_le_log (by linarith : 0 < (N : ℝ)) h
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  refine ⟨M,hl,hm,hlo,?_,?_⟩
  · have he := Real.pow_div_factorial_le_exp _ hlm0.le 6
    rw [Real.exp_log hm0] at he
    norm_num [Nat.factorial] at he
    have hp := mul_le_mul_of_nonneg_right hlm.le (show 0 ≤ log (M : ℝ) ^ 5 by positivity)
    linarith [show 0 < log (M : ℝ) ^ 5 by positivity]
  · have h := pow_le_pow_left₀ (Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)) hln 4
    have hp := mul_lt_mul_of_pos_right hlm (show 0 < log (M : ℝ) ^ 4 by positivity)
    linarith [show 0 < log (M : ℝ) ^ 4 by positivity]

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1_H2_R1.H2 := by
  intro k hk L
  filter_upwards [scale L] with N hN
  obtain ⟨M,hL,hm,hpow,hsize,hr⟩ := hN
  have hMN := (Nat.le_self_pow (by decide) M).trans hpow
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog := Real.log_pos (by exact_mod_cast (show 1 < M by omega) : (1 : ℝ) < M)
  let δ := 1 / log (M : ℝ) ^ 5
  have hδ : 100 ≤ δ * M := by
    unfold δ
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact hsize
  intro A hA hd hs
  by_contra! h
  have hlocal : ∀ B : Finset ℕ, B ⊆ Icc 1 M → δ * M < B.card →
      ∃ x d : ℕ, 0 < d ∧ ∀ i < k, x + i * d ∈ B := by
    intro B hB hb
    unfold δ at hb
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity),mul_comm (B.card : ℝ)] at hb
    exact h M hL B hB hb.le
  have hpos : (0 : ℝ) < A.card := by
    by_contra! hzero
    rw [le_antisymm hzero (Nat.cast_nonneg _), mul_zero] at hd
    exact hn.not_ge hd
  have hdensity : 8 * δ < (A.card : ℝ) / N := by
    unfold δ
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) hn]
    linarith [mul_lt_mul_of_pos_right hr hpos]
  have hc := many k M N hk δ hMN hδ hlocal A hA hdensity
  change (progressions k N A).card ^ 2 < N ^ 3 at hs
  have hle : (N ^ 2)^2 < (N ^ 2)^2 := by
    calc
      _ ≤ (M ^ 4 * (progressions k N A).card)^2 := Nat.pow_le_pow_left hc.le _
      _ = M ^ 8 * (progressions k N A).card ^ 2 := by ring
      _ ≤ N * (progressions k N A).card ^ 2 := Nat.mul_le_mul_right _ hpow
      _ < N * N ^ 3 := Nat.mul_lt_mul_of_pos_left hs (by omega)
      _ = _ := by ring
  exact hle.false
