import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R12.H1.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R12.H1.R2.H1.R1.H1.R1
-- Credit: @simonchenjh98

private lemma no_step_of_free {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hA : A.IsAPOfLengthFree k)
    (a d : ℕ) (hd : 0 < d) (h : ∀ i < k, a + i * d ∈ A) : False := by
  have hsub : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} ⊆ A := by
    rintro x ⟨n, hn, rfl⟩
    have hnk : n < k := by exact_mod_cast hn
    simpa [smul_eq_mul] using h n hnk
  have hset : {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} =
      (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, smul_eq_mul]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, by exact_mod_cast hn, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro m n hmn
    have h1 : m * d = n * d := by simpa using hmn
    exact Nat.eq_of_mul_eq_mul_right hd h1
  have hcard : ENat.card {a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))} = k := by
    show Set.encard _ = k
    rw [hset, Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj]
    simp
  have := hA _ hsub ⟨a, d, hcard, rfl⟩
  have : k ≤ 1 := by exact_mod_cast this
  omega

private lemma free_of_no_step {A : Set ℕ} {k : ℕ} (hk : 1 < k)
    (h : ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ A) → False) : A.IsAPOfLengthFree k := by
  intro t ht hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  exfalso
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : t ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, _, rfl⟩
      simp
    have hle : t.encard ≤ 1 := by
      have := Set.encard_le_encard hsub
      simpa using this
    have hk' : t.encard = (k : ℕ∞) := hcard
    rw [hk'] at hle
    have : k ≤ 1 := by exact_mod_cast hle
    omega
  · apply h a d hd
    intro i hi
    apply ht
    rw [heq]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

private lemma sq_lt_two_pow : ∀ q : ℕ, 5 ≤ q → q * q < 2 ^ q
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | q + 1, h => by
    have hq5 : 5 ≤ q := by omega
    have ih : q * q < 2 ^ q := sq_lt_two_pow q hq5
    have hstep : (q + 1) * (q + 1) ≤ 2 * (q * q) := by nlinarith
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by ring
    omega

private lemma exists_pow_lt_two_pow_pred (C : ℕ) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ t : ℕ, T ≤ t → t ^ C < 2 ^ (t - 1) := by
  by_cases hC : C = 0
  · subst hC
    refine ⟨2, le_rfl, fun t ht => ?_⟩
    have h1 : 2 ^ 1 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using lt_of_lt_of_le (show 1 < 2 ^ 1 by decide) h1
  · let Q : ℕ := max 5 (2 * (C + 2) + 1)
    let T : ℕ := (C + 2) * Q
    have hT2 : 2 ≤ T := by
      have hQ5 : 5 ≤ Q := le_max_left _ _
      nlinarith
    refine ⟨T, hT2, fun t ht => ?_⟩
    let q : ℕ := t / (C + 2)
    have hqQ : Q ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < C + 2)).mpr (by simpa [T, Nat.mul_comm] using ht)
    have hq5 : 5 ≤ q := le_trans (le_max_left _ _) hqQ
    have hAq : 2 * (C + 2) < q := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) hqQ)
    have hdm : (C + 2) * q + t % (C + 2) = t := Nat.div_add_mod t (C + 2)
    have hmod : t % (C + 2) < C + 2 := Nat.mod_lt t (by omega)
    have ht_lt_sq : t < q * q := by nlinarith
    have ht_lt : t < 2 ^ q := lt_trans ht_lt_sq (sq_lt_two_pow q hq5)
    have hpow : t ^ C < (2 ^ q) ^ C := Nat.pow_lt_pow_left ht_lt hC
    rw [← pow_mul] at hpow
    have hexp : q * C ≤ t - 1 := by
      have hle : (C + 2) * q ≤ t := by omega
      have h1 : q * C + 2 * q ≤ t := by nlinarith
      omega
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by omega) hexp)

private lemma bernoulli_aux (k : ℕ) : ∀ n : ℕ, (k + n) * k ^ n ≤ (k + 1) ^ (n + 1)
  | 0 => by simp
  | n + 1 => by
    have ih := bernoulli_aux k n
    have h1 : (k + 1) * ((k + n) * k ^ n) ≤ (k + 1) * (k + 1) ^ (n + 1) :=
      Nat.mul_le_mul_left (k + 1) ih
    have h2 : (k + (n + 1)) * k ^ (n + 1) ≤ (k + 1) * ((k + n) * k ^ n) := by
      have heq1 : (k + (n + 1)) * k ^ (n + 1) = (k * (k + n + 1)) * k ^ n := by ring
      have heq2 : (k + 1) * ((k + n) * k ^ n) = (k * (k + n + 1) + n) * k ^ n := by ring
      rw [heq1, heq2]
      exact Nat.mul_le_mul_right (k ^ n) (by omega)
    have h3 : (k + 1) * (k + 1) ^ (n + 1) = (k + 1) ^ (n + 2) := by ring
    omega

private lemma two_mul_pred_pow_le {M : ℕ} (hM : 2 ≤ M) : 2 * (M - 1) ^ M ≤ M ^ M := by
  let k : ℕ := M - 1
  have hMk : M = k + 1 := by omega
  rw [hMk]
  have hb := bernoulli_aux k k
  have hlhs : 2 * k ^ (k + 1) = (k + k) * k ^ k := by ring
  rw [hlhs]
  exact hb

private lemma greedy_translate_step {N t : ℕ} (hN : 1 ≤ N) {A U : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hU : U ⊆ Finset.Icc 1 N) (hdens : N < A.card * 2 ^ t) :
    ∃ s : ℤ, 2 ^ (t + 1) * (U.filter (fun x => ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + s)).card ≤
      (2 ^ (t + 1) - 1) * U.card := by
  classical
  let P : ℕ → ℕ → Prop := fun j x => ∃ a ∈ A, (x : ℤ) = (a : ℤ) + ((j : ℤ) - (N : ℤ))
  have hrow : ∀ x ∈ U, A.card ≤ ((Finset.range (2 * N)).filter (fun j => P j x)).card := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hU hx)
    have hinj : Set.InjOn (fun a : ℕ => x + N - a) (A : Set ℕ) := by
      intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Finset.mem_Icc.mp (hA ha₁)
      have h2 := Finset.mem_Icc.mp (hA ha₂)
      omega
    have hsub : A.image (fun a : ℕ => x + N - a) ⊆ (Finset.range (2 * N)).filter (fun j => P j x) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨a, haA, rfl⟩
      have haI := Finset.mem_Icc.mp (hA haA)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, a, haA, ?_⟩
      have hle : a ≤ x + N := by omega
      have hcast : ((x + N - a : ℕ) : ℤ) = (x : ℤ) + (N : ℤ) - (a : ℤ) := by
        rw [Nat.cast_sub hle, Nat.cast_add]
      rw [hcast]
      ring
    calc
      A.card = (A.image (fun a : ℕ => x + N - a)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range (2 * N)).filter (fun j => P j x)).card := Finset.card_le_card hsub
  have hsum_ge : U.card * A.card ≤ ∑ j ∈ Finset.range (2 * N), (U.filter (fun x => P j x)).card := by
    calc
      U.card * A.card = ∑ _x ∈ U, A.card := by simp [Finset.sum_const]
      _ ≤ ∑ x ∈ U, ((Finset.range (2 * N)).filter (fun j => P j x)).card :=
            Finset.sum_le_sum hrow
      _ = ∑ x ∈ U, ∑ j ∈ Finset.range (2 * N), if P j x then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            rw [← Finset.sum_filter]
            simp [Finset.sum_const]
      _ = ∑ j ∈ Finset.range (2 * N), ∑ x ∈ U, if P j x then (1 : ℕ) else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range (2 * N), (U.filter (fun x => P j x)).card := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_filter]
            simp [Finset.sum_const]
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.range (2 * N))
    (fun j => (U.filter (fun x => P j x)).card) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hsum_le : ∑ j ∈ Finset.range (2 * N), (U.filter (fun x => P j x)).card ≤
      (2 * N) * (U.filter (fun x => P j₀ x)).card := by
    have h := Finset.sum_le_card_nsmul (Finset.range (2 * N))
      (fun j => (U.filter (fun x => P j x)).card) (U.filter (fun x => P j₀ x)).card hj₀
    simpa [Finset.card_range] using h
  have hApos : 0 < A.card := by
    by_contra h0
    have hAe : A.card = 0 := by omega
    rw [hAe] at hdens
    omega
  have h2N : 2 * N ≤ A.card * 2 ^ (t + 1) := by
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    rw [hpow]
    nlinarith
  have hcov : U.card ≤ 2 ^ (t + 1) * (U.filter (fun x => P j₀ x)).card := by
    have hmul : U.card * A.card ≤ (2 ^ (t + 1) * (U.filter (fun x => P j₀ x)).card) * A.card := by
      calc
        U.card * A.card ≤ (2 * N) * (U.filter (fun x => P j₀ x)).card := le_trans hsum_ge hsum_le
        _ ≤ (A.card * 2 ^ (t + 1)) * (U.filter (fun x => P j₀ x)).card :=
              Nat.mul_le_mul_right _ h2N
        _ = (2 ^ (t + 1) * (U.filter (fun x => P j₀ x)).card) * A.card := by ring
    exact Nat.le_of_mul_le_mul_right hmul hApos
  refine ⟨(j₀ : ℤ) - (N : ℤ), ?_⟩
  have hpart : (U.filter (fun x => P j₀ x)).card + (U.filter (fun x => ¬ P j₀ x)).card = U.card :=
    Finset.card_filter_add_card_filter_not (fun x => P j₀ x)
  have h2pos : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow (t + 1) 2 (by omega)
  have hsplit : (2 ^ (t + 1) - 1) * U.card + U.card = 2 ^ (t + 1) * U.card := by
    rw [Nat.sub_mul, one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left U.card (by omega))
  have hcomb : 2 ^ (t + 1) * (U.filter (fun x => ¬ P j₀ x)).card +
      2 ^ (t + 1) * (U.filter (fun x => P j₀ x)).card = 2 ^ (t + 1) * U.card := by
    rw [← Nat.mul_add, add_comm (U.filter (fun x => ¬ P j₀ x)).card, hpart]
  omega

private lemma exists_greedy_translates {N t : ℕ} (hN : 1 ≤ N) {A : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 N) (hdens : N < A.card * 2 ^ t) :
    ∀ m : ℕ, ∃ S : Fin m → ℤ,
      (2 ^ (t + 1)) ^ m *
          ((Finset.Icc 1 N).filter (fun x => ∀ i : Fin m, ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + S i)).card ≤
        (2 ^ (t + 1) - 1) ^ m * N := by
  classical
  intro m
  induction m with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    have hfilt : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin 0, ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + Fin.elim0 i) = Finset.Icc 1 N := by
      ext x
      simp
    rw [hfilt, pow_zero, pow_zero, one_mul, one_mul]
    simp
  | succ m ih =>
    obtain ⟨S, hS⟩ := ih
    let U : Finset ℕ :=
      (Finset.Icc 1 N).filter (fun x => ∀ i : Fin m, ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + S i)
    obtain ⟨s, hs⟩ := greedy_translate_step hN hA (Finset.filter_subset _ _) hdens
    let S' : Fin (m + 1) → ℤ := fun i => if h : i.val < m then S ⟨i.val, h⟩ else s
    have hUeq : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (m + 1), ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + S' i) =
        U.filter (fun x => ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + s) := by
      ext x
      simp only [U, Finset.mem_filter]
      constructor
      · rintro ⟨hxI, hall⟩
        refine ⟨⟨hxI, fun i => ?_⟩, ?_⟩
        · have hi := hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          simpa [S', i.isLt] using hi
        · have hm := hall ⟨m, Nat.lt_succ_self m⟩
          simpa [S'] using hm
      · rintro ⟨⟨hxI, hall⟩, hnot⟩
        refine ⟨hxI, fun i => ?_⟩
        by_cases hlt : i.val < m
        · simpa [S', hlt] using hall ⟨i.val, hlt⟩
        · simpa [S', hlt] using hnot
    refine ⟨S', ?_⟩
    rw [hUeq]
    calc
      (2 ^ (t + 1)) ^ (m + 1) * (U.filter (fun x => ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + s)).card
          = (2 ^ (t + 1)) ^ m * (2 ^ (t + 1) *
              (U.filter (fun x => ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + s)).card) := by ring
      _ ≤ (2 ^ (t + 1)) ^ m * ((2 ^ (t + 1) - 1) * U.card) := Nat.mul_le_mul_left _ hs
      _ = (2 ^ (t + 1) - 1) * ((2 ^ (t + 1)) ^ m * U.card) := by ring
      _ ≤ (2 ^ (t + 1) - 1) * ((2 ^ (t + 1) - 1) ^ m * N) := Nat.mul_le_mul_left _ hS
      _ = (2 ^ (t + 1) - 1) ^ (m + 1) * N := by ring

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro k C hk3
  obtain ⟨T, hT2, hT⟩ := exists_pow_lt_two_pow_pred C
  rw [Filter.eventually_atTop]
  refine ⟨T, fun t ht => ?_⟩
  intro A hA hdens hAfree
  let N : ℕ := 2 ^ (t ^ C)
  have hN1 : 1 ≤ N := Nat.one_le_pow _ 2 (by omega)
  have ht2 : 2 ≤ t := le_trans hT2 ht
  obtain ⟨S, hS⟩ := exists_greedy_translates hN1 hA hdens (2 ^ (2 * t))
  let U : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun x => ∀ i : Fin (2 ^ (2 * t)), ¬ ∃ a ∈ A, (x : ℤ) = (a : ℤ) + S i)
  have hM2 : 2 ≤ 2 ^ (t + 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using h1
  let M : ℕ := 2 ^ (t + 1)
  let B : ℕ := 2 ^ (t - 1)
  have hm_eq : 2 ^ (2 * t) = M * B := by
    dsimp [M, B]
    rw [← pow_add]
    congr 1
    omega
  have hber : 2 ^ B * (M - 1) ^ (2 ^ (2 * t)) ≤ M ^ (2 ^ (2 * t)) := by
    rw [hm_eq, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le hM2) B
  have hU_bound : 2 ^ B * U.card ≤ N := by
    have hMm_pos : 0 < M ^ (2 ^ (2 * t)) := Nat.pos_of_ne_zero (by positivity)
    have hmul : (2 ^ B * U.card) * M ^ (2 ^ (2 * t)) ≤ N * M ^ (2 ^ (2 * t)) := by
      calc
        (2 ^ B * U.card) * M ^ (2 ^ (2 * t))
            = 2 ^ B * (M ^ (2 ^ (2 * t)) * U.card) := by ring
        _ ≤ 2 ^ B * ((M - 1) ^ (2 ^ (2 * t)) * N) := Nat.mul_le_mul_left _ hS
        _ = (2 ^ B * (M - 1) ^ (2 ^ (2 * t))) * N := by ring
        _ ≤ M ^ (2 ^ (2 * t)) * N := Nat.mul_le_mul_right N hber
        _ = N * M ^ (2 ^ (2 * t)) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hMm_pos
  have hN_lt_B : N < 2 ^ B := Nat.pow_lt_pow_right (by omega : 1 < 2) (hT t ht)
  have hU0 : U.card = 0 := by
    by_contra hne
    have h1 : 1 ≤ U.card := by omega
    have h2 : 2 ^ B ≤ 2 ^ B * U.card := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hcov : ∀ x ∈ Finset.Icc 1 N, ∃ i : Fin (2 ^ (2 * t)), ∃ a ∈ A, (x : ℤ) = (a : ℤ) + S i := by
    intro x hx
    by_contra hnot
    have hxU : x ∈ U := Finset.mem_filter.mpr ⟨hx, fun i hi => hnot ⟨i, hi⟩⟩
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨x, hxU⟩
    omega
  have hcol_pos : 0 < 2 ^ (2 * t) := Nat.pos_of_ne_zero (by positivity)
  let f : ℕ → Fin (2 ^ (2 * t)) := fun x =>
    if hx : x ∈ Finset.Icc 1 N then Classical.choose (hcov x hx) else ⟨0, hcol_pos⟩
  refine ⟨f, fun i => free_of_no_step (by omega) (fun a d hd hap => ?_)⟩
  have h0 := hap 0 (by omega)
  have haI : a ∈ Finset.Icc 1 N := by simpa using h0.1
  have hfa : f a = i := by simpa using h0.2
  have hex0 : ∃ b₀ ∈ A, (a : ℤ) = (b₀ : ℤ) + S i := by
    have hc := Classical.choose_spec (hcov a haI)
    have hch : Classical.choose (hcov a haI) = i := by
      simpa [f, haI] using hfa
    simpa [hch] using hc
  obtain ⟨b₀, _, hb₀⟩ := hex0
  refine no_step_of_free (by omega) hAfree b₀ d hd (fun j hj => ?_)
  have hji := hap j hj
  have hxI : a + j * d ∈ Finset.Icc 1 N := hji.1
  have hfx : f (a + j * d) = i := hji.2
  have hexj : ∃ bj ∈ A, ((a + j * d : ℕ) : ℤ) = (bj : ℤ) + S i := by
    have hc := Classical.choose_spec (hcov (a + j * d) hxI)
    have hch : Classical.choose (hcov (a + j * d) hxI) = i := by
      simpa [f, hxI] using hfx
    simpa [hch] using hc
  obtain ⟨bj, hbjA, hbj⟩ := hexj
  have hbj_eq : bj = b₀ + j * d := by
    have hz : (bj : ℤ) = ((b₀ + j * d : ℕ) : ℤ) := by
      push_cast at hbj ⊢
      omega
    exact_mod_cast hz
  rw [Finset.mem_coe, ← hbj_eq]
  exact hbjA
