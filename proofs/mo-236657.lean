import OMAStatements.S_mo_236657

open scoped BigOperators
open Finset

namespace OMA.GraphThinning

private lemma sum_weighted_incidence {V : Type*} [DecidableEq V] (U B : Finset V)
    (N : V → Finset V) (w : V → ℝ) :
    (∑ v ∈ B, ∑ u ∈ U, if v ∈ N u then w u else 0) =
      ∑ u ∈ U, (((N u ∩ B).card : ℕ) : ℝ) * w u := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_filter]
  have h : B.filter (· ∈ N u) = N u ∩ B := by
    ext v
    simp [and_comm]
  rw [h, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
private lemma greedy_cover {V : Type*} [DecidableEq V]
    (U B : Finset V) (N : V → Finset V) (m q : ℕ) (A : ℝ)
    (hU : U.card ≤ 2 ^ m) (hB : B.card ≤ 2 ^ m)
    (hA : 0 < A) (hq : (q : ℝ) ≤ A / 2)
    (hN : ∀ u ∈ U, N u ⊆ B ∧ A ≤ ((N u).card : ℝ)) :
    ∃ S ⊆ B, (S.card : ℝ) ≤ 4 * (2 : ℝ) ^ m / A * (q + m + 1) + 1 ∧
      ∀ u ∈ U, q ≤ (N u ∩ S).card := by
  classical
  let M : ℝ := 2 ^ m
  let c : ℝ := A / (4 * M)
  let w (S : Finset V) (u : V) : ℝ := 2 ^ (q - (N u ∩ S).card) - 1
  let pot (S : Finset V) : ℝ := ∑ u ∈ U, w S u
  have hM : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hw (S : Finset V) (u : V) : 0 ≤ w S u := by
    dsimp [w]
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hp (S : Finset V) : 0 ≤ pot S := Finset.sum_nonneg fun u _ ↦ hw S u
  have hcut : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  have hstep (S : Finset V) (hS : S ⊆ B) :
      ∃ S' ⊆ B, S'.card ≤ S.card + 1 ∧ pot S' ≤ Real.exp (-c) * pot S := by
    by_cases hzero : pot S = 0
    · exact ⟨S, hS, Nat.le_succ _, by rw [hzero, mul_zero]⟩
    have hpos := lt_of_le_of_ne (hp S) (Ne.symm hzero)
    let score (v : V) : ℝ := ∑ u ∈ U, if v ∈ N u then w S u else 0
    have htot : A / 2 * pot S ≤ ∑ v ∈ B \ S, score v := by
      dsimp only [score, pot]
      rw [sum_weighted_incidence, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u hu
      by_cases hful : q ≤ (N u ∩ S).card
      · simp [w, Nat.sub_eq_zero_of_le hful]
      have hh : N u ∩ (B \ S) = N u \ S := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hN u hu).1 h.1, h.2⟩⟩
      rw [hh]
      have hsplit := Finset.card_sdiff_add_card_inter (N u) S
      have hsplit' : ((N u \ S).card : ℝ) + ((N u ∩ S).card : ℝ) = (N u).card := by
        exact_mod_cast hsplit
      have he : ((N u ∩ S).card : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hful))
      exact mul_le_mul_of_nonneg_right (by linarith [(hN u hu).2]) (hw S u)
    have hb : ((B \ S).card : ℝ) ≤ M := by
      dsimp [M]
      exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset : B \ S ⊆ B)).trans hB
    have hex : ∃ v ∈ B \ S, A / (2 * M) * pot S ≤ score v := by
      by_contra! hnone
      have hne : (B \ S).Nonempty := by
        by_contra! he
        rw [he, Finset.sum_empty] at htot
        exact (not_le_of_gt (by positivity : 0 < A / 2 * pot S)) htot
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun v hv ↦ hnone v hv)
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have hbd := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A / (2 * M) * pot S)
      have heq : M * (A / (2 * M) * pot S) = A / 2 * pot S := by
        field_simp
      linarith
    obtain ⟨v, hv, hscore⟩ := hex
    have hvB := (Finset.mem_sdiff.mp hv).1
    have hvS := (Finset.mem_sdiff.mp hv).2
    refine ⟨insert v S, Finset.insert_subset_iff.mpr ⟨hvB, hS⟩,
      Finset.card_insert_le _ _, ?_⟩
    have hpot : pot (insert v S) ≤ pot S - score v / 2 := by
      dsimp only [pot, score]
      rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro u _
      by_cases hvNu : v ∈ N u
      · have hinter : N u ∩ insert v S = insert v (N u ∩ S) := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          aesop
        have hcinter : (N u ∩ insert v S).card = (N u ∩ S).card + 1 := by
          rw [hinter, Finset.card_insert_of_notMem]
          simp [hvS]
        simp only [w, hcinter, hvNu, if_true]
        by_cases hd : q ≤ (N u ∩ S).card
        · rw [Nat.sub_eq_zero_of_le hd, Nat.sub_eq_zero_of_le (by omega : q ≤ (N u ∩ S).card + 1)]
          norm_num
        · have hsub : q - (N u ∩ S).card = (q - ((N u ∩ S).card + 1)) + 1 := by omega
          conv_rhs => rw [hsub, pow_succ]
          linarith
      · have hinter : N u ∩ insert v S = N u ∩ S := by
          ext z
          simp only [Finset.mem_inter, Finset.mem_insert]
          aesop
        simp [w, hinter, hvNu]
    have heq : A / (2 * M) * pot S / 2 = c * pot S := by dsimp [c]; ring
    calc
      pot (insert v S) ≤ pot S - score v / 2 := hpot
      _ ≤ (1 - c) * pot S := by linarith
      _ ≤ Real.exp (-c) * pot S := mul_le_mul_of_nonneg_right hcut (hp S)
  have hbase : pot ∅ ≤ Real.exp (q + m : ℝ) := by
    have huint : (U.card : ℝ) ≤ M := by dsimp [M]; exact_mod_cast hU
    have twoExp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hexp (j : ℕ) : (2 : ℝ) ^ j ≤ Real.exp (j : ℝ) := by
      have hh := Real.exp_nat_mul 1 j
      rw [mul_one] at hh
      rw [hh]
      gcongr
    calc
      pot ∅ ≤ (U.card : ℝ) * 2 ^ q := by
        dsimp only [pot, w]
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun u _ ↦ by simp
      _ ≤ M * 2 ^ q := by gcongr
      _ ≤ Real.exp (m : ℝ) * Real.exp (q : ℝ) :=
        mul_le_mul (hexp m) (hexp q) (by positivity) (by positivity)
      _ = Real.exp (q + m : ℝ) := by rw [Real.exp_add, mul_comm]
  have hbuild (k : ℕ) : ∃ S ⊆ B, S.card ≤ k ∧ pot S ≤ Real.exp (q + m - c * k : ℝ) := by
    induction k with
    | zero =>
        exact ⟨∅, Finset.empty_subset _, by simp, by simpa using hbase⟩
    | succ k ih =>
        obtain ⟨S, hS, hsc, hsp⟩ := ih
        obtain ⟨S', hS', hsc', hsp'⟩ := hstep S hS
        refine ⟨S', hS', by omega, hsp'.trans ?_⟩
        grw [hsp, ← Real.exp_add]
        push_cast
        ring_nf
        exact le_rfl
  let z : ℝ := 4 * M / A * (q + m + 1)
  let k := ⌈z⌉₊
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzk : z ≤ (k : ℝ) := Nat.le_ceil _
  have hcz : c * z = q + m + 1 := by
    dsimp [c, z]
    field_simp
  have hk : q + m + 1 ≤ c * (k : ℝ) := by rw [← hcz]; exact mul_le_mul_of_nonneg_left hzk hc.le
  obtain ⟨S, hS, hSc, hSp⟩ := hbuild k
  have hus : ∀ u ∈ U, q ≤ (N u ∩ S).card := by
    intro u hu
    by_contra! h
    have h1 : (1 : ℝ) ≤ w S u := by
      have hpow : (2 : ℝ) ^ 1 ≤ 2 ^ (q - (N u ∩ S).card) := by
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num [w] at *
      linarith
    have h2 : w S u ≤ pot S := Finset.single_le_sum (fun v _ ↦ hw S v) hu
    have h3 : Real.exp (q + m - c * k : ℝ) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  exact ⟨S, hS, (Nat.cast_le.mpr hSc).trans (Nat.ceil_lt_add_one hz).le, hus⟩


private lemma choose_bucket {V : Type*} [DecidableEq V] (U B : Finset V)
    (N : V → Finset V) (m : ℕ) (A D R : ℝ)
    (hU : U.card ≤ 2 ^ m) (hB : B.card ≤ 2 ^ m)
    (hA : 0 < A) (hD : 0 < D) (hR : 0 ≤ R)
    (hRD : B.Nonempty → R ≤ D)
    (hN : ∀ u ∈ U, N u ⊆ B ∧ A ≤ ((N u).card : ℝ)) :
    ∃ S ⊆ B, (S.card : ℝ) ≤ 3 * (2 : ℝ) ^ m * (m + 2) * R / D ∧
      ∀ u ∈ U, ⌊A * R / (2 * D)⌋₊ ≤ (N u ∩ S).card := by
  let M : ℝ := 2 ^ m
  let z : ℝ := A * R / (2 * D)
  let q := ⌊z⌋₊
  have hM : 0 < M := by dsimp [M]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  change ∃ S ⊆ B, (S.card : ℝ) ≤ 3 * M * (m + 2) * R / D ∧
    ∀ u ∈ U, q ≤ (N u ∩ S).card
  by_cases hne : U.Nonempty
  swap
  · exact ⟨∅, empty_subset _, by simp; positivity,
      fun u hu ↦ False.elim (hne ⟨u, hu⟩)⟩
  by_cases hq0 : q = 0
  · exact ⟨∅, empty_subset _, by simp; positivity, by simp [hq0]⟩
  obtain ⟨u, hu⟩ := hne
  have hnpos : 0 < (N u).card := by
    have := hA.trans_le (hN u hu).2
    exact_mod_cast this
  have hRD' := hRD ((Finset.card_pos.mp hnpos).mono (hN u hu).1)
  have hAM : A ≤ M := by
    refine (hN u hu).2.trans ?_
    dsimp [M]
    exact_mod_cast (Finset.card_le_card (hN u hu).1).trans hB
  have hqz : (q : ℝ) ≤ z := Nat.floor_le hz
  have hz1 : 1 ≤ z := le_trans (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hq0)) hqz
  have hqA : (q : ℝ) ≤ A / 2 := by
    apply hqz.trans
    dsimp [z]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left hRD' hA.le]
  obtain ⟨S, hSb, hSc, hS⟩ := greedy_cover U B N m q A hU hB hA hqA hN
  refine ⟨S, hSb, hSc.trans ?_, hS⟩
  change 4 * M / A * ((q : ℝ) + m + 1) + 1 ≤ _
  have hfactor : (q : ℝ) + m + 1 ≤ (m + 2 : ℝ) * z := by
    nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity) (sub_nonneg.mpr hz1)]
  have hUnit : 1 ≤ M * R / D := by
    apply (le_div_iff₀ hD).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * D)).mp hz1
    linarith [mul_le_mul_of_nonneg_right hAM hR]
  calc
    4 * M / A * ((q : ℝ) + m + 1) + 1
      ≤ 4 * M / A * ((m + 2 : ℝ) * z) + 1 := by gcongr
    _ = 2 * (m + 2 : ℝ) * (M * R / D) + 1 := by
      dsimp [z]
      field_simp
      ring
    _ ≤ 3 * (m + 2 : ℝ) * (M * R / D) := by
      have hh := mul_le_mul_of_nonneg_left hUnit (show 0 ≤ (m : ℝ) + 2 by positivity)
      nlinarith only [hh, Nat.cast_nonneg (α := ℝ) m]
    _ = 3 * M * (m + 2) * R / D := by ring

private lemma incidence_bound {V : Type*} [DecidableEq V] (U B : Finset V)
    (N : V → Finset V) (hN : ∀ u v, v ∈ N u ↔ u ∈ N v) (A C : ℝ)
    (hU : ∀ u ∈ U, A ≤ ((N u ∩ B).card : ℝ))
    (hB : ∀ v ∈ B, ((N v ∩ U).card : ℝ) ≤ C) :
    A * U.card ≤ C * B.card := by
  have he : (∑ u ∈ U, ((N u ∩ B).card : ℝ)) = ∑ v ∈ B, ((N v ∩ U).card : ℝ) := by
    have h₁ := sum_weighted_incidence U B N fun _ ↦ 1
    have h₂ := sum_weighted_incidence B U N fun _ ↦ 1
    simp only [mul_one] at h₁ h₂
    rw [← h₁, ← h₂, Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      by_cases h : v ∈ N u
      · simp [h, (hN u v).mp h]
      · simp [h, (hN u v).not.mp h]
  calc
    A * U.card = ∑ _u ∈ U, A := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ U, ((N u ∩ B).card : ℝ) := Finset.sum_le_sum hU
    _ = ∑ v ∈ B, ((N v ∩ U).card : ℝ) := he
    _ ≤ ∑ _v ∈ B, C := Finset.sum_le_sum hB
    _ = C * B.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

set_option maxHeartbeats 1800000 in
private lemma thin_graph {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Finset V) (hN : ∀ u v, v ∈ N u ↔ u ∈ N v)
    (m : ℕ) (hV : Fintype.card V = 2 ^ m) (D A : ℝ) (hD : 0 < D) (hA : 0 < A)
    (hDmax : ∀ v, ((N v).card : ℝ) ≤ D) :
    ∃ W : Finset V,
      (∀ v, A * (m + 2) ≤ ((N v).card : ℝ) → v ∈ W) ∧
      ∀ T : ℝ, 1 < T →
        ((W.filter fun v ↦ ((N v ∩ W).card : ℝ) ≤ T).card : ℝ)
          ≤ 3 * (2 : ℝ) ^ m * (m + 2) * (m + 1) * T / D
              + (2 : ℝ) ^ m * T / A + 8 * (2 : ℝ) ^ m * D * T / A ^ 2 := by
  classical
  let M : ℝ := 2 ^ m
  have hM : 0 < M := by dsimp [M]; positivity
  have hCard (C : Finset V) : C.card ≤ 2 ^ m := hV ▸ Finset.card_le_univ C
  have hCardR (C : Finset V) : (C.card : ℝ) ≤ M := by
    dsimp [M]
    exact_mod_cast hCard C
  let H : Finset V := Finset.univ.filter fun v ↦ A * (m + 2) ≤ ((N v).card : ℝ)
  let r (v : V) := (N v ∩ H).card
  let J := Finset.range (m + 1)
  let R (j : ℕ) : ℝ := 2 ^ j
  let B (j : ℕ) : Finset V :=
    Finset.univ.filter fun v ↦ v ∉ H ∧ 2 ^ j ≤ r v ∧ r v < 2 ^ (j + 1)
  let q (j : ℕ) := ⌊A * R j / (2 * D)⌋₊
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hB (j : ℕ) (v : V) (hv : v ∈ B j) :
      R j ≤ (r v : ℝ) ∧ (r v : ℝ) < 2 * R j := by
    obtain ⟨_, lo, hi⟩ := (Finset.mem_filter.mp hv).2
    constructor
    · dsimp [R]
      exact_mod_cast lo
    · have hi' : (r v : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hi
      rw [pow_succ, mul_comm] at hi'
      exact hi'
  have hbucket (v : V) (hvo : v ∉ H) (hvr : 0 < r v) : ∃ j ∈ J, v ∈ B j := by
    let j := Nat.log 2 (r v)
    have hlo : 2 ^ j ≤ r v := Nat.pow_log_le_self 2 hvr.ne'
    have hhi : r v < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hj : j ≤ m := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      (hlo.trans (hCard (N v ∩ H)))
    refine ⟨j, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ?_⟩
    exact ⟨Finset.mem_univ _, hvo, hlo, hhi⟩
  have hchoose (j : ℕ) :
      ∃ S ⊆ B j, (S.card : ℝ) ≤ 3 * M * (m + 2) * R j / D ∧
        ∀ u ∈ H, A ≤ ((N u ∩ B j).card : ℝ) → q j ≤ (N u ∩ S).card := by
    let U := H.filter fun u ↦ A ≤ ((N u ∩ B j).card : ℝ)
    have hRD (hne : (B j).Nonempty) : R j ≤ D := by
      obtain ⟨v, hv⟩ := hne
      exact ((hB j v hv).1.trans (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)).trans
        (hDmax v)
    have hNB (u : V) (hu : u ∈ U) : N u ∩ B j ⊆ B j ∧ A ≤ ((N u ∩ B j).card : ℝ) :=
      ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨S, hS, hSc, hSu⟩ := choose_bucket U (B j) (fun u ↦ N u ∩ B j) m A D (R j)
      (hCard U) (hCard _) hA hD (hR j).le hRD hNB
    refine ⟨S, hS, hSc, fun u hu ha ↦ (hSu u (Finset.mem_filter.mpr ⟨hu, ha⟩)).trans ?_⟩
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv₁).1, hv₂⟩
  choose S hSB hSc hSu using hchoose
  let W : Finset V := H ∪ J.biUnion S
  have hHW : H ⊆ W := Finset.subset_union_left
  have hSW (j : ℕ) (hj : j ∈ J) : S j ⊆ W := by
    intro v hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
  refine ⟨W, fun v hv ↦ hHW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), ?_⟩
  intro T hT
  let K := W.filter fun v ↦ ((N v ∩ W).card : ℝ) ≤ T
  let U := K ∩ H
  let JL := J.filter fun j ↦ R j ≤ T
  let L := JL.biUnion S
  have hderiv (v : V) (hv : v ∈ K) : ((N v ∩ W).card : ℝ) ≤ T :=
    (Finset.mem_filter.mp hv).2
  have hmon (v : V) (C : Finset V) (hCW : C ⊆ W) :
      ((N v ∩ C).card : ℝ) ≤ ((N v ∩ W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hCW)
  have hKL : K ⊆ U ∪ L := by
    intro v hv
    by_cases hvH : v ∈ H
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvH⟩)
    have hvW := (Finset.mem_filter.mp hv).1
    have hvS : v ∈ J.biUnion S := (Finset.mem_union.mp hvW).resolve_left hvH
    obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hvS
    have hRT := ((hB j v (hSB j hvj)).1.trans (hmon v H hHW)).trans (hderiv v hv)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_filter.mpr ⟨hj, hRT⟩, hvj⟩)
  have hLc : (L.card : ℝ) ≤ 3 * M * (m + 2) * (m + 1) * T / D := by
    have hJL : JL.card ≤ m + 1 := by
      simpa [J] using Finset.card_le_card (Finset.filter_subset (fun j ↦ R j ≤ T) J)
    have hb (j : ℕ) (hj : j ∈ JL) : ((S j).card : ℝ) ≤ 3 * M * (m + 2) * T / D :=
      (hSc j).trans (by gcongr; exact (Finset.mem_filter.mp hj).2)
    calc
      (L.card : ℝ) ≤ ∑ j ∈ JL, ((S j).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le : L.card ≤ ∑ j ∈ JL, (S j).card)
      _ ≤ ∑ _j ∈ JL, 3 * M * (m + 2) * T / D := Finset.sum_le_sum hb
      _ ≤ 3 * M * (m + 2) * (m + 1) * T / D := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hJL' : (JL.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hJL
        calc
          (JL.card : ℝ) * (3 * M * (m + 2) * T / D)
            ≤ (m + 1 : ℝ) * (3 * M * (m + 2) * T / D) :=
                mul_le_mul_of_nonneg_right hJL' (by positivity)
          _ = _ := by ring
  have hUc : (U.card : ℝ) ≤ M * T / A + 8 * M * D * T / A ^ 2 := by
    by_cases hTA : A ≤ T
    · have hMT : M ≤ M * T / A := by
        apply (le_div_iff₀ hA).mpr
        gcongr
      exact (hCardR U).trans (hMT.trans (le_add_of_nonneg_right (by positivity)))
    have hTA' : T < A := lt_of_not_ge hTA
    let JQ := J.filter fun j ↦ (q j : ℝ) ≤ T
    let BQ := JQ.biUnion B
    have hBQr (v : V) (hv : v ∈ BQ) : (r v : ℝ) ≤ 8 * D * T / A := by
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hv
      have hqj := (Finset.mem_filter.mp hj).2
      have hfl := Nat.lt_floor_add_one (A * R j / (2 * D))
      change A * R j / (2 * D) < (q j : ℝ) + 1 at hfl
      have hz : A * R j / (2 * D) < 2 * T := by linarith
      have hz' := (div_lt_iff₀ (show 0 < 2 * D by positivity)).mp hz
      have hvz := mul_lt_mul_of_pos_left (hB j v hvj).2 hA
      apply (le_div_iff₀ hA).mpr
      nlinarith only [hvz, hz']
    have hUBQ (u : V) (hu : u ∈ U) : A ≤ ((N u ∩ BQ).card : ℝ) := by
      obtain ⟨huK, huH⟩ := Finset.mem_inter.mp hu
      have hex : ∃ j ∈ J, A ≤ ((N u ∩ B j).card : ℝ) := by
        by_contra! hfail
        have hsub : N u ⊆ (N u ∩ H) ∪ J.biUnion (fun j ↦ N u ∩ B j) := by
          intro v hv
          by_cases hvH : v ∈ H
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv, hvH⟩)
          have huv : u ∈ N v ∩ H := Finset.mem_inter.mpr ⟨(hN u v).mp hv, huH⟩
          obtain ⟨j, hj, hvj⟩ := hbucket v hvH (Finset.card_pos.mpr ⟨u, huv⟩)
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, hj, Finset.mem_inter.mpr ⟨hv, hvj⟩⟩)
        have hsum : ((N u).card : ℝ) ≤ ((N u ∩ H).card : ℝ) +
            ∑ j ∈ J, ((N u ∩ B j).card : ℝ) := by
          exact_mod_cast ((Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left Finset.card_biUnion_le _)))
        have hsumA : (∑ j ∈ J, ((N u ∩ B j).card : ℝ)) ≤ A * (m + 1) := by
          calc
            _ ≤ ∑ _j ∈ J, A := Finset.sum_le_sum fun j hj ↦ (hfail j hj).le
            _ = _ := by simp [J, nsmul_eq_mul, mul_comm]
        have hhH := (hmon u H hHW).trans (hderiv u huK)
        have hhdeg := (Finset.mem_filter.mp huH).2
        linarith
      obtain ⟨j, hj, hAdeg⟩ := hex
      have hqdeg : (q j : ℝ) ≤ ((N u ∩ S j).card : ℝ) := by
        exact_mod_cast hSu j u huH hAdeg
      have hqT := (hqdeg.trans (hmon u (S j) (hSW j hj))).trans (hderiv u huK)
      have hb : B j ⊆ BQ := fun v hv ↦
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hqT⟩, hv⟩
      exact hAdeg.trans (by
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hb))
    have hcharge := incidence_bound U BQ N hN A (8 * D * T / A) hUBQ (fun v hv ↦
      (by
        have hsub : U ⊆ H := Finset.inter_subset_right
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Subset.rfl hsub) :
          ((N v ∩ U).card : ℝ) ≤ (r v : ℝ)).trans (hBQr v hv))
    have hcharge' := hcharge.trans (mul_le_mul_of_nonneg_left (hCardR BQ) (by positivity :
      0 ≤ 8 * D * T / A))
    have hh : (U.card : ℝ) ≤ 8 * M * D * T / A ^ 2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hb := mul_le_mul_of_nonneg_right hcharge' hA.le
      convert hb using 1 <;> field_simp
    linarith [show 0 ≤ M * T / A by positivity]
  have hKc : (K.card : ℝ) ≤ (U.card : ℝ) + (L.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hKL).trans (Finset.card_union_le U L)
  change (K.card : ℝ) ≤ 3 * M * (m + 2) * (m + 1) * T / D
      + M * T / A + 8 * M * D * T / A ^ 2
  linarith

private lemma power_budget (x d : ℝ) (hx : 2 ≤ x) (hd : 0 < d) :
    2 * (3 * (x + 3) * (x + 2) + x ^ d * (x + 3) + 8 * (x ^ d) ^ 2 * (x + 3) ^ 2)
      ≤ x ^ (2 * d + 20) := by
  let P := x ^ d
  have hx0 : 0 < x := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow (by linarith) hd.le
  have hx2 : x ≤ x ^ 2 := by nlinarith [mul_nonneg hx0.le (show 0 ≤ x - 1 by linarith)]
  have hP2 : P ≤ P ^ 2 := by nlinarith [mul_nonneg (show 0 ≤ P by linarith) (sub_nonneg.mpr hP)]
  have hxx : x ^ 2 ≤ P ^ 2 * x ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) hP) (sq_nonneg x)
  have hpx : P * x ≤ P ^ 2 * x ^ 2 := mul_le_mul hP2 hx2 hx0.le (by positivity)
  have h3 : x + 3 ≤ 3 * x := by linarith
  have h2 : x + 2 ≤ 2 * x := by linarith
  have h18 : (256 : ℝ) ≤ x ^ (18 : ℕ) :=
    (by norm_num : (256 : ℝ) ≤ 2 ^ (18 : ℕ)).trans
      (pow_le_pow_left₀ (by norm_num) hx _)
  have hxpow : x ^ (2 * d + 20) = P ^ 2 * x ^ (2 : ℕ) * x ^ (18 : ℕ) := by
    rw [show 2 * d + 20 = d + d + ((2 : ℕ) : ℝ) + ((18 : ℕ) : ℝ) by norm_num; ring]
    simp only [Real.rpow_add hx0, Real.rpow_natCast]
    dsimp [P]
    ring
  change 2 * (3 * (x + 3) * (x + 2) + P * (x + 3) + 8 * P ^ 2 * (x + 3) ^ 2) ≤ _
  calc
    _ ≤ 2 * (3 * (3 * x) * (2 * x) + P * (3 * x) + 8 * P ^ 2 * (3 * x) ^ 2) := by
      gcongr
    _ ≤ (P ^ 2 * x ^ 2) * 256 := by
      nlinarith only [hxx, hpx, show 0 ≤ P ^ 2 * x ^ 2 by positivity]
    _ ≤ (P ^ 2 * x ^ 2) * x ^ (18 : ℕ) := by gcongr
    _ = _ := hxpow.symm

end OMA.GraphThinning

open OMA.GraphThinning

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_236657.main := by
  classical
  intro d hd
  refine ⟨2 * d + 20, ?_⟩
  intro n hn t G _ hmax
  let N (v : OMA.S_mo_236657.Vertices n) : Finset (OMA.S_mo_236657.Vertices n) :=
    G.neighborFinset v
  have hN (u v : OMA.S_mo_236657.Vertices n) : v ∈ N u ↔ u ∈ N v := by
    simpa only [N, SimpleGraph.mem_neighborFinset] using G.adj_comm (u := u) (v := v)
  have hV : Fintype.card (OMA.S_mo_236657.Vertices n) = 2 ^ (n + 1) := by
    simp [OMA.S_mo_236657.Vertices, pow_succ, Nat.mul_two]
  let D : ℝ := (2 : ℝ) ^ t
  let P : ℝ := (n : ℝ) ^ d
  let A : ℝ := D / (P * ((n : ℝ) + 3))
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < D := by dsimp [D]; positivity
  have hP : 0 < P := by dsimp [P]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have ha : 0 < (n : ℝ) + 3 := by linarith
  have hDmax (v : OMA.S_mo_236657.Vertices n) : ((N v).card : ℝ) ≤ D := by
    simpa only [N, SimpleGraph.card_neighborFinset_eq_degree, D] using hmax v
  obtain ⟨W, hW, hthin⟩ := thin_graph N hN (n + 1) hV D A hD hA hDmax
  let G₁ : G.Subgraph := (⊤ : G.Subgraph).induce (↑W : Set _)
  letI : DecidableRel G₁.Adj := fun _ _ ↦ Classical.propDecidable _
  have hVert (v : OMA.S_mo_236657.Vertices n) : v ∈ G₁.verts ↔ v ∈ W := Iff.rfl
  refine ⟨G₁, ?_, ?_⟩
  · intro v hv
    apply (hVert v).mpr
    apply hW
    have heq : A * ((↑(n + 1) : ℝ) + 2) = (2 : ℝ) ^ t / (n : ℝ) ^ d := by
      push_cast
      dsimp [A, P, D]
      field_simp
      <;> ring
    simpa only [heq, N, SimpleGraph.card_neighborFinset_eq_degree] using hv
  intro s hs
  let T : ℝ := (2 : ℝ) ^ (t - s)
  have hT : 1 < T := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hs)
  have hTpos : 0 < T := by linarith
  have hDeg (v : OMA.S_mo_236657.Vertices n) (hv : v ∈ W) :
      G₁.degree v = (N v ∩ W).card := by
    let e : G₁.neighborSet v ≃ (N v ∩ W : Finset _) :=
      Equiv.subtypeEquivRight fun w ↦ by
        simp only [Finset.mem_inter, N, SimpleGraph.mem_neighborFinset]
        change (v ∈ W ∧ w ∈ W ∧ G.Adj v w) ↔ G.Adj v w ∧ w ∈ W
        simp [hv, and_comm]
    exact (Fintype.card_congr e).trans (Fintype.card_coe _)
  have hFilter :
      (Finset.univ.filter fun v : OMA.S_mo_236657.Vertices n =>
        v ∈ G₁.verts ∧ (G₁.degree v : ℝ) ≤ T) =
      W.filter (fun v ↦ ((N v ∩ W).card : ℝ) ≤ T) := by
    ext v
    by_cases hv : v ∈ W <;> simp [hVert, hv, hDeg]
  have hEquation :
      3 * (2 : ℝ) ^ (n + 1) * ((n + 1 : ℕ) + (2 : ℝ)) * ((n + 1 : ℕ) + (1 : ℝ)) * T / D
        + (2 : ℝ) ^ (n + 1) * T / A + 8 * (2 : ℝ) ^ (n + 1) * D * T / A ^ 2
      = ((2 : ℝ) ^ n * (T / D)) *
        (2 * (3 * ((n : ℝ) + 3) * ((n : ℝ) + 2) + P * ((n : ℝ) + 3) +
          8 * P ^ 2 * ((n : ℝ) + 3) ^ 2)) := by
    rw [pow_succ]
    push_cast
    dsimp [A]
    field_simp [hD.ne', hP.ne', ha.ne']
    <;> ring
  have hScale : (2 : ℝ) ^ n * (T / D) = (2 : ℝ) ^ ((n : ℝ) - s) := by
    dsimp [T, D]
    rw [← Real.rpow_sub (by norm_num : 0 < (2 : ℝ)), ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    ring
  change ((Finset.univ.filter fun v : OMA.S_mo_236657.Vertices n =>
    v ∈ G₁.verts ∧ (G₁.degree v : ℝ) ≤ T).card : ℝ) ≤ _
  rw [hFilter]
  refine (hthin T hT).trans ?_
  rw [hEquation, ← hScale]
  exact mul_le_mul_of_nonneg_left (power_budget n d hx hd) (by positivity)
