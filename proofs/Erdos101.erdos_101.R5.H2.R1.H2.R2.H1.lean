import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R5.H2.R1.H2.R2
-- Credit: @k-sandhu
-- Proof: bucket the abscissas by left-rank into O(1/delta) blocks of at most 4B points each,
-- discard the lines with two points in one block (at most half of them), pigeonhole the rest
-- by their 4-set of blocks, colour by rank inside that 4-set, and keep one triple per line.

namespace OMAStripAux

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

lemma lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma card_on_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma vertical_le_four {U : Finset ℝ²} (hnc : NonCollinearFor 5 (U : Set ℝ²)) (c : ℝ) :
    (U.filter (fun q => q 0 = c)).card ≤ 4 := by
  by_contra h
  have h5 : 5 ≤ (U.filter (fun q => q 0 = c)).card := by omega
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq h5
  apply hnc (A : Set ℝ²) (fun x hx => (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hx))).1)
    A.finite_toSet (by rw [Set.ncard_coe_finset]; exact hAcard)
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have ha0 : a 0 = c := (Finset.mem_filter.mp (hAsub ha)).2
  rw [collinear_iff_of_mem (p₀ := a) (Finset.mem_coe.mpr ha)]
  refine ⟨EuclideanSpace.single 1 (1 : ℝ), fun p hp => ⟨p 1 - a 1, ?_⟩⟩
  have hp0 : p 0 = c := (Finset.mem_filter.mp (hAsub (Finset.mem_coe.mp hp))).2
  ext i
  fin_cases i
  · simp [hp0, ha0]
  · simp

/-- Number of points of `U` strictly to the left of the abscissa `x`. -/
noncomputable def lft (U : Finset ℝ²) (x : ℝ) : ℕ := (U.filter (fun q => q 0 < x)).card

lemma lft_mono (U : Finset ℝ²) : Monotone (lft U) := by
  intro x y hxy
  unfold lft
  apply Finset.card_le_card
  intro q hq
  simp only [Finset.mem_filter] at hq ⊢
  exact ⟨hq.1, lt_of_lt_of_le hq.2 hxy⟩

lemma lft_le (U : Finset ℝ²) (x : ℝ) : lft U x ≤ U.card := Finset.card_filter_le _ _

lemma lft_strict {U : Finset ℝ²} {p q : ℝ²} (hp : p ∈ U) (h : p 0 < q 0) :
    lft U (p 0) < lft U (q 0) := by
  unfold lft
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, Finset.mem_filter.mpr ⟨hp, h⟩, fun hp' => lt_irrefl _ (Finset.mem_filter.mp hp').2⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hx.2.trans h⟩

lemma bucket_card {U : Finset ℝ²} (hnc : NonCollinearFor 5 (U : Set ℝ²)) {B : ℕ} (hB : 0 < B)
    (k : ℕ) : (U.filter (fun q => lft U (q 0) / B = k)).card ≤ 4 * B := by
  have h := Finset.card_le_mul_card_image_of_maps_to
    (s := U.filter (fun q => lft U (q 0) / B = k))
    (t := Finset.Ico (B * k) (B * k + B)) (f := fun q => lft U (q 0)) ?_ 4 ?_
  · simpa using h
  · intro q hq
    have hk := (Finset.mem_filter.mp hq).2
    have h1 := Nat.div_add_mod (lft U (q 0)) B
    have h2 := Nat.mod_lt (lft U (q 0)) hB
    rw [hk] at h1
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro r _
    by_cases hne : ((U.filter (fun q => lft U (q 0) / B = k)).filter
        (fun q => lft U (q 0) = r)).Nonempty
    · obtain ⟨q₀, hq₀⟩ := hne
      calc _ ≤ (U.filter (fun q => q 0 = q₀ 0)).card := by
            apply Finset.card_le_card
            intro q hq
            simp only [Finset.mem_filter] at hq hq₀ ⊢
            refine ⟨hq.1.1, ?_⟩
            rcases lt_trichotomy (q 0) (q₀ 0) with h | h | h
            · have := lft_strict hq.1.1 h
              omega
            · exact h
            · have := lft_strict hq₀.1.1 h
              omega
        _ ≤ 4 := vertical_le_four hnc _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

lemma rank_surj (S : Finset ℕ) (h : S.card = 4) (j : ℕ) (hj : j < 4) :
    ∃ k ∈ S, (S.filter (fun x => x < k)).card = j := by
  have hlt : ∀ k ∈ S, (S.filter (fun x => x < k)).card < 4 := by
    intro k hk
    rw [← h]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨k, hk, fun hk' => lt_irrefl _ (Finset.mem_filter.mp hk').2⟩
  have hstrict : ∀ k ∈ S, ∀ k' ∈ S, k < k' →
      (S.filter (fun x => x < k)).card < (S.filter (fun x => x < k')).card := by
    intro k hk k' _ hkk
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkk⟩,
        fun hk'' => lt_irrefl _ (Finset.mem_filter.mp hk'').2⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hkk⟩
  have hsurj := Finset.surjOn_of_injOn_of_card_le (s := S) (t := Finset.range 4)
    (fun k => (S.filter (fun x => x < k)).card)
    (fun k hk => Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt k (Finset.mem_coe.mp hk))))
    (by
      intro k hk k' hk' heq
      have hk1 := Finset.mem_coe.mp hk
      have hk2 := Finset.mem_coe.mp hk'
      rcases lt_trichotomy k k' with hkk | hkk | hkk
      · exact absurd heq (hstrict k hk1 k' hk2 hkk).ne
      · exact hkk
      · exact absurd heq (hstrict k' hk2 k hk1 hkk).ne')
    (by rw [Finset.card_range, h])
  obtain ⟨k, hk, hkj⟩ := hsurj (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))
  exact ⟨k, Finset.mem_coe.mp hk, hkj⟩

theorem strip_main (δ : ℝ) (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ,
    ∀ U : Finset ℝ², N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    ∃ χ : ℝ → Fin 4, Monotone χ ∧ ∃ T : Finset (U × U × U),
      κ * (U.card : ℝ) ^ 2 ≤ T.card ∧ ExplicitDisjoint T ∧
      ∀ a b c : U, (a, b, c) ∈ T →
        χ (a.val 0) = 0 ∧ χ (b.val 0) = 1 ∧ χ (c.val 0) = 2 ∧
        ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²),
          a.val ∈ L ∧ b.val ∈ L ∧ c.val ∈ L ∧
          ∀ i : Fin 4, ∃ p : U, χ (p.val 0) = i ∧ p.val ∈ L := by
  classical
  obtain ⟨D, hD_def⟩ : ∃ D : ℕ, D = ⌈8 / δ⌉₊ := ⟨_, rfl⟩
  have hDδ : 8 / δ ≤ (D : ℝ) := by rw [hD_def]; exact Nat.le_ceil _
  have hD1 : 1 ≤ D := by
    have h8 : (0 : ℝ) < 8 / δ := by positivity
    have : (0 : ℝ) < D := lt_of_lt_of_le h8 hDδ
    exact_mod_cast this
  obtain ⟨M, hM_def⟩ : ∃ M : ℕ, M = 2 * D := ⟨_, rfl⟩
  refine ⟨δ / (2 * 2 ^ M), by positivity, 2 * D, ?_⟩
  intro U hUN hnc hdense
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = U.card := ⟨_, rfl⟩
  rw [← hn] at hUN hdense ⊢
  obtain ⟨B, hB_def⟩ : ∃ B : ℕ, B = n / D := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB_def]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hBpos : 0 < B := by omega
  -- every bucket index is below `M`
  have hbk : ∀ p ∈ U, lft U (p 0) / B < M := by
    intro p _
    have h1 : lft U (p 0) / B ≤ n / B :=
      Nat.div_le_div_right (by rw [hn]; exact lft_le U (p 0))
    have h2 : n / B < M := by
      rw [Nat.div_lt_iff_lt_mul hBpos]
      have hda := Nat.div_add_mod n D
      have hml := Nat.mod_lt n (show 0 < D by omega)
      rw [← hB_def] at hda
      have hDB : D ≤ D * B := Nat.le_mul_of_pos_right D hBpos
      rw [hM_def, mul_assoc]
      omega
    omega
  -- the finite set of four-point lines
  set Fs := (lines_finite U).toFinset with hFs_def
  have hFs_card : (Fs.card : ℝ) = ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ (lines_finite U)]
  have hmemFs : ∀ L, L ∈ Fs ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun L => Set.Finite.mem_toFinset _
  set img : AffineSubspace ℝ ℝ² → Finset ℕ :=
    fun L => (U.filter (fun p => p ∈ L)).image (fun p => lft U (p 0) / B) with himg_def
  set Good := Fs.filter (fun L => (img L).card = 4) with hGood_def
  set Bad := Fs.filter (fun L => ¬ (img L).card = 4) with hBad_def
  set P := U.offDiag.filter (fun pq => lft U (pq.1 0) / B = lft U (pq.2 0) / B) with hP_def
  -- same-bucket pairs
  have hP : P.card ≤ 4 * B * n := by
    have h := Finset.card_le_mul_card_image_of_maps_to (s := P) (t := U) (f := Prod.fst)
      (fun pq hpq => (Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1).1) (4 * B) ?_
    · rw [hn]; exact h
    intro p _
    calc (P.filter (fun pq => pq.1 = p)).card
        ≤ (U.filter (fun q => lft U (q 0) / B = lft U (p 0) / B)).card := by
          apply Finset.card_le_card_of_injOn Prod.snd
          · intro pq hpq
            obtain ⟨hpqP, hfst⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hpq)
            obtain ⟨hoff, hbkt⟩ := Finset.mem_filter.mp hpqP
            obtain ⟨-, h2, -⟩ := Finset.mem_offDiag.mp hoff
            refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h2, ?_⟩)
            rw [← hbkt, hfst]
          · intro pq hpq pq' hpq' heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq)).2
            have h1' := (Finset.mem_filter.mp (Finset.mem_coe.mp hpq')).2
            exact Prod.ext (h1.trans h1'.symm) heq
      _ ≤ 4 * B := bucket_card hnc hBpos _
  -- bad lines inject into same-bucket pairs
  have hexpair : ∀ L ∈ Bad, ∃ pq : ℝ² × ℝ², pq ∈ P ∧ pq.1 ∈ L ∧ pq.2 ∈ L := by
    intro L hL
    obtain ⟨hLF, hL4⟩ := Finset.mem_filter.mp hL
    have hcard4 := card_on_line ((hmemFs L).mp hLF)
    have hninj : ¬ Set.InjOn (fun p : ℝ² => lft U (p 0) / B)
        ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
      intro hinj
      apply hL4
      show ((U.filter (fun p => p ∈ L)).image (fun p => lft U (p 0) / B)).card = 4
      rw [Finset.card_image_of_injOn hinj, hcard4]
    simp only [Set.InjOn, not_forall] at hninj
    obtain ⟨p, hp, q, hq, hpq, hne⟩ := hninj
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    obtain ⟨hqU, hqL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpU, hqU, hne⟩, hpq⟩, hpL, hqL⟩
  obtain ⟨pr, hpr⟩ : ∃ pr : AffineSubspace ℝ ℝ² → ℝ² × ℝ²,
      ∀ L ∈ Bad, pr L ∈ P ∧ (pr L).1 ∈ L ∧ (pr L).2 ∈ L :=
    ⟨fun L => Classical.epsilon (fun pq : ℝ² × ℝ² => pq ∈ P ∧ pq.1 ∈ L ∧ pq.2 ∈ L),
      fun L hL => Classical.epsilon_spec (hexpair L hL)⟩
  have hBad : Bad.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn pr
    · intro L hL
      exact Finset.mem_coe.mpr (hpr L (Finset.mem_coe.mp hL)).1
    · intro L hL L' hL' heq
      have hL1 := Finset.mem_coe.mp hL
      have hL2 := Finset.mem_coe.mp hL'
      obtain ⟨hPL, h1L, h2L⟩ := hpr L hL1
      obtain ⟨_, h1L', h2L'⟩ := hpr L' hL2
      have hne : (pr L).1 ≠ (pr L).2 :=
        (Finset.mem_offDiag.mp (Finset.mem_filter.mp hPL).1).2.2
      have hLl := (hmemFs L).mp (Finset.mem_filter.mp hL1).1
      have hLl' := (hmemFs L').mp (Finset.mem_filter.mp hL2).1
      rw [heq] at h1L h2L hne
      calc L = line[ℝ, (pr L').1, (pr L').2] := (line_eq hLl h1L h2L hne).symm
        _ = L' := line_eq hLl' h1L' h2L' hne
  -- many good lines
  have hsplit : Good.card + Bad.card = Fs.card :=
    Finset.card_filter_add_card_filter_not _
  have hBle : (B : ℝ) ≤ δ * n / 8 := by
    have h1 : (B : ℝ) ≤ (n : ℝ) / D := by rw [hB_def]; exact Nat.cast_div_le
    have h2 : (n : ℝ) / D ≤ (n : ℝ) / (8 / δ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hDδ
    have h3 : (n : ℝ) / (8 / δ) = δ * n / 8 := by
      rw [div_div_eq_mul_div]
      ring
    linarith
  have hGood : δ * (n : ℝ) ^ 2 / 2 ≤ Good.card := by
    have hs : (Good.card : ℝ) + Bad.card = Fs.card := by exact_mod_cast hsplit
    have hb1 : (Bad.card : ℝ) ≤ 4 * B * n := by exact_mod_cast hBad.trans hP
    have hb2 : (4 * B * n : ℝ) ≤ 4 * (δ * n / 8) * n := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_right hBle hn0
      nlinarith
    rw [hFs_card] at hs
    nlinarith
  -- pigeonhole over the bucket patterns
  have ht_ne : ((Finset.range M).powerset).Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hmaps : ∀ L ∈ Good, img L ∈ (Finset.range M).powerset := by
    intro L _
    rw [Finset.mem_powerset]
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (hbk p (Finset.mem_filter.mp hp).1)
  have hb : ((Finset.range M).powerset).card • (δ / (2 * 2 ^ M) * (n : ℝ) ^ 2) ≤
      (Good.card : ℝ) := by
    rw [Finset.card_powerset, Finset.card_range, nsmul_eq_mul]
    have h2M : (0 : ℝ) < 2 ^ M := by positivity
    have : ((2 ^ M : ℕ) : ℝ) * (δ / (2 * 2 ^ M) * (n : ℝ) ^ 2) = δ * (n : ℝ) ^ 2 / 2 := by
      push_cast
      field_simp
    rw [this]
    exact hGood
  obtain ⟨S, _, hSfib⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps ht_ne hb
  set Fib := Good.filter (fun L => img L = S) with hFib_def
  have hn2 : (2 : ℝ) ≤ n := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hFib_pos : 0 < Fib.card := by
    have hpos : (0 : ℝ) < δ / (2 * 2 ^ M) * (n : ℝ) ^ 2 := by positivity
    have : (0 : ℝ) < Fib.card := lt_of_lt_of_le hpos hSfib
    exact_mod_cast this
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hFib_pos
  have hS4 : S.card = 4 := by
    obtain ⟨hL₀G, hL₀S⟩ := Finset.mem_filter.mp hL₀
    rw [← hL₀S]
    exact (Finset.mem_filter.mp hL₀G).2
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos, ← hn]
    omega
  obtain ⟨u₀, hu₀⟩ := hUne
  haveI : Nonempty U := ⟨⟨u₀, hu₀⟩⟩
  -- the monotone colouring
  obtain ⟨χ, hχmono, hχval⟩ : ∃ χ : ℝ → Fin 4, Monotone χ ∧
      ∀ x, (χ x).val = min 3 ((S.filter (fun k => k < lft U x / B)).card) := by
    refine ⟨fun x => ⟨min 3 ((S.filter (fun k => k < lft U x / B)).card), by omega⟩, ?_,
      fun x => rfl⟩
    intro x y hxy
    rw [Fin.mk_le_mk]
    apply min_le_min_left
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, lt_of_lt_of_le hk.2 (Nat.div_le_div_right (lft_mono U hxy))⟩
  have hFibL4 : ∀ L ∈ Fib, L ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun L hL =>
    (hmemFs L).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1
  have hex : ∀ L ∈ Fib, ∀ j : Fin 4, ∃ p : U, χ (p.val 0) = j ∧ p.val ∈ L := by
    intro L hL j
    obtain ⟨k, hkS, hrk⟩ := rank_surj S hS4 j.val j.isLt
    have hLimg : img L = S := (Finset.mem_filter.mp hL).2
    rw [← hLimg] at hkS
    obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hkS
    obtain ⟨hpU, hpL⟩ := Finset.mem_filter.mp hp
    refine ⟨⟨p, hpU⟩, ?_, hpL⟩
    apply Fin.ext
    rw [hχval]
    simp only
    rw [hpk, hrk]
    have := j.isLt
    omega
  obtain ⟨pt, hpt⟩ : ∃ pt : AffineSubspace ℝ ℝ² → Fin 4 → U,
      ∀ L ∈ Fib, ∀ j, χ ((pt L j).val 0) = j ∧ (pt L j).val ∈ L :=
    ⟨fun L j => Classical.epsilon (fun p : U => χ (p.val 0) = j ∧ p.val ∈ L),
      fun L hL j => Classical.epsilon_spec (hex L hL j)⟩
  have hne_of_col : ∀ p q : U, χ (p.val 0) ≠ χ (q.val 0) → p.val ≠ q.val := by
    intro p q h e
    exact h (by rw [e])
  have hsame : ∀ L ∈ Fib, ∀ L' ∈ Fib, ∀ i j : Fin 4, i ≠ j →
      pt L i = pt L' i → pt L j = pt L' j → L = L' := by
    intro L hL L' hL' i j hij hi hj
    have hne : (pt L i).val ≠ (pt L j).val :=
      hne_of_col _ _ (by rw [(hpt L hL i).1, (hpt L hL j).1]; exact hij)
    have h1 := (hpt L' hL' i).2
    have h2 := (hpt L' hL' j).2
    rw [← hi] at h1
    rw [← hj] at h2
    calc L = line[ℝ, (pt L i).val, (pt L j).val] :=
          (line_eq (hFibL4 L hL) (hpt L hL i).2 (hpt L hL j).2 hne).symm
      _ = L' := line_eq (hFibL4 L' hL') h1 h2 hne
  refine ⟨χ, hχmono, Fib.image (fun L => (pt L 0, pt L 1, pt L 2)), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hSfib
    · intro L hL L' hL' heq
      simp only [Prod.mk.injEq] at heq
      exact hsame L (Finset.mem_coe.mp hL) L' (Finset.mem_coe.mp hL') 0 1 (by decide)
        heq.1 heq.2.1
  · refine ⟨?_, ?_, ?_⟩
    · intro a b c a' h1 h2
      obtain ⟨L, hL, hLe⟩ := Finset.mem_image.mp h1
      obtain ⟨L', hL', hLe'⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at hLe hLe'
      obtain ⟨ha, hb, hc⟩ := hLe
      obtain ⟨ha', hb', hc'⟩ := hLe'
      have hLL := hsame L hL L' hL' 1 2 (by decide) (hb.trans hb'.symm) (hc.trans hc'.symm)
      subst hLL
      exact ha.symm.trans ha'
    · intro a b c b' h1 h2
      obtain ⟨L, hL, hLe⟩ := Finset.mem_image.mp h1
      obtain ⟨L', hL', hLe'⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at hLe hLe'
      obtain ⟨ha, hb, hc⟩ := hLe
      obtain ⟨ha', hb', hc'⟩ := hLe'
      have hLL := hsame L hL L' hL' 0 2 (by decide) (ha.trans ha'.symm) (hc.trans hc'.symm)
      subst hLL
      exact hb.symm.trans hb'
    · intro a b c c' h1 h2
      obtain ⟨L, hL, hLe⟩ := Finset.mem_image.mp h1
      obtain ⟨L', hL', hLe'⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at hLe hLe'
      obtain ⟨ha, hb, hc⟩ := hLe
      obtain ⟨ha', hb', hc'⟩ := hLe'
      have hLL := hsame L hL L' hL' 0 1 (by decide) (ha.trans ha'.symm) (hb.trans hb'.symm)
      subst hLL
      exact hc.symm.trans hc'
  · intro a b c h
    obtain ⟨L, hL, hLe⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hLe
    obtain ⟨rfl, rfl, rfl⟩ := hLe
    exact ⟨(hpt L hL 0).1, (hpt L hL 1).1, (hpt L hL 2).1, L, hFibL4 L hL, (hpt L hL 0).2,
      (hpt L hL 1).2, (hpt L hL 2).2, fun i => ⟨pt L i, hpt L hL i⟩⟩

end OMAStripAux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R2.H1 := by
  intro δ hδ
  exact OMAStripAux.strip_main δ hδ
