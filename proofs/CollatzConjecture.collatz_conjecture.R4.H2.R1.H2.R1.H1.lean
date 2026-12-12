import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1
import Mathlib

/-!
Harmonic weight transfer from all elements of a Collatz-invariant set to elements coprime to six.
-/

open scoped Classical

private lemma halve_iter {S : ℕ → Prop} (hhalve : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) :
    ∀ k r : ℕ, 1 ≤ r → S (2 ^ k * r) → S r := by
  intro k
  induction k with
  | zero =>
    intro r _ hr
    simpa using hr
  | succ k ih =>
    intro r hr hkr
    apply ih r hr
    have hpos : 1 ≤ 2 ^ k * r := Nat.mul_pos (pow_pos (by decide) k) hr
    have heq : 2 ^ (k + 1) * r = 2 * (2 ^ k * r) := by rw [pow_succ]; ring
    exact hhalve (2 ^ k * r) hpos (heq ▸ hkr)

private lemma harmonic_le_two_odd (S : ℕ → Prop) (X : ℕ)
    (hhalve : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) :
    ∑ n ∈ (Finset.Ico 1 X).filter S, (1 : ℚ) / (n : ℚ) ≤
      (2 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter (fun m => Odd m ∧ S m), (1 : ℚ) / (m : ℚ) := by
  set A := (Finset.Ico 1 X).filter S
  set O := (Finset.Ico 1 X).filter (fun m => Odd m ∧ S m)
  set E := (Finset.Ico 1 X).filter (fun n => Even n ∧ S n)
  have hdisj : Disjoint O E := by
    rw [Finset.disjoint_left]
    intro n hO hE
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hO).2.1) (Finset.mem_filter.mp hE).2.1
  have hunion : O ∪ E = A := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, O, E, A]
    constructor
    · rintro (⟨h1, _, h2⟩ | ⟨h1, _, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases Nat.even_or_odd n with he | ho
      · exact Or.inr ⟨h1, he, h2⟩
      · exact Or.inl ⟨h1, ho, h2⟩
  have hE_le : ∑ n ∈ E, (1 : ℚ) / (n : ℚ) ≤ (∑ k ∈ A, (1 : ℚ) / (k : ℚ)) / 2 := by
    have hE_sub : E ⊆ A.image (fun k => 2 * k) := by
      intro n hn
      obtain ⟨hIco, he, hSn⟩ := Finset.mem_filter.mp hn
      obtain ⟨k, hk⟩ := he
      have hk2 : n = 2 * k := by omega
      have h1 : 1 ≤ k := by have := (Finset.mem_Ico.mp hIco).1; omega
      have h2 : k < X := by have := (Finset.mem_Ico.mp hIco).2; omega
      exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩,
        hhalve k h1 (hk2 ▸ hSn)⟩, hk2.symm⟩
    calc
      ∑ n ∈ E, (1 : ℚ) / (n : ℚ)
          ≤ ∑ n ∈ A.image (fun k : ℕ => 2 * k), (1 : ℚ) / (n : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hE_sub (fun _ _ _ => by positivity)
      _ = ∑ k ∈ A, (1 : ℚ) / ((2 * k : ℕ) : ℚ) :=
            Finset.sum_image (fun x _ y _ h => by omega)
      _ = ∑ k ∈ A, ((1 : ℚ) / (k : ℚ)) / 2 := by
            apply Finset.sum_congr rfl
            intro k _
            push_cast
            ring
      _ = (∑ k ∈ A, (1 : ℚ) / (k : ℚ)) / 2 := by rw [Finset.sum_div]
  have hsplit : ∑ n ∈ A, (1 : ℚ) / (n : ℚ) =
      (∑ m ∈ O, (1 : ℚ) / (m : ℚ)) + ∑ n ∈ E, (1 : ℚ) / (n : ℚ) := by
    rw [← hunion, Finset.sum_union hdisj]
  linarith

private lemma sum_geom_half (M : ℕ) :
    ∑ k ∈ Finset.range M, (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) ≤ 1 := by
  have h : ∑ k ∈ Finset.range M, (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) =
      1 - (1 : ℚ) / ((2 ^ M : ℕ) : ℚ) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      have hne : (2 : ℚ) ^ M ≠ 0 := by positivity
      field_simp
      ring
  rw [h]
  have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / ((2 ^ M : ℕ) : ℚ) := by positivity
  linarith

private lemma odd_three_le_four_coprime (S : ℕ → Prop) (X : ℕ)
    (hhalve : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n)
    (h3u1 : ∀ u : ℕ, 3 ≤ u → Odd u → S u → S (3 * u + 1)) :
    ∑ u ∈ (Finset.Ico 1 X).filter (fun u => u % 6 = 3 ∧ S u), (1 : ℚ) / (u : ℚ) ≤
      (4 : ℚ) * ∑ r ∈ (Finset.Ico 1 (2 * X)).filter
        (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r), (1 : ℚ) / (r : ℚ) := by
  set U := (Finset.Ico 1 X).filter (fun u => u % 6 = 3 ∧ S u)
  set R := (Finset.Ico 1 (2 * X)).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r)
  let rOf (u : ℕ) : ℕ := (3 * u + 1) / 2 ^ ((3 * u + 1).factorization 2)
  let kOf (u : ℕ) : ℕ := (3 * u + 1).factorization 2
  have hfact (u : ℕ) (hu : u ∈ U) :
      2 ^ kOf u * rOf u = 3 * u + 1 ∧ 1 ≤ kOf u ∧ rOf u ∈ R ∧ kOf u ≤ 3 * X + 1 := by
    obtain ⟨hIco, hmod, hSu⟩ := Finset.mem_filter.mp hu
    have hu1 : 1 ≤ u := (Finset.mem_Ico.mp hIco).1
    have huX : u < X := (Finset.mem_Ico.mp hIco).2
    have hu3 : 3 ≤ u := by omega
    have huOdd : Odd u := ⟨u / 2, by omega⟩
    have hm_ne : 3 * u + 1 ≠ 0 := by omega
    have hdvd : 2 ^ kOf u ∣ 3 * u + 1 := Nat.ordProj_dvd (3 * u + 1) 2
    have hmul : 2 ^ kOf u * rOf u = 3 * u + 1 := Nat.mul_div_cancel' hdvd
    have heven : 2 ∣ 3 * u + 1 := by omega
    have hk1 : 1 ≤ kOf u := by
      have hpos : 0 < (3 * u + 1).factorization 2 :=
        Nat.Prime.factorization_pos_of_dvd Nat.prime_two hm_ne heven
      exact hpos
    have hnot2 : ¬ 2 ∣ rOf u := by
      intro h2r
      have h2k : 2 ^ (kOf u + 1) ∣ 3 * u + 1 := by
        obtain ⟨t, ht⟩ := h2r
        refine ⟨t, ?_⟩
        rw [← hmul, ht, pow_succ]
        ring
      exact Nat.pow_succ_factorization_not_dvd hm_ne Nat.prime_two h2k
    have hnot3 : ¬ 3 ∣ rOf u := by
      intro h3r
      have h3m : 3 ∣ 3 * u + 1 := hmul ▸ dvd_mul_of_dvd_right h3r _
      omega
    have hr_mod : rOf u % 6 = 1 ∨ rOf u % 6 = 5 := by omega
    have hr1 : 1 ≤ rOf u := by
      by_contra h0
      have hr0 : rOf u = 0 := by omega
      rw [hr0, mul_zero] at hmul
      omega
    have hr_lt : rOf u < 2 * X := by
      have h2ge : 2 ≤ 2 ^ kOf u := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ kOf u := Nat.pow_le_pow_right (by decide) hk1
      have : 2 * rOf u ≤ 3 * u + 1 := by
        calc
          2 * rOf u ≤ 2 ^ kOf u * rOf u := Nat.mul_le_mul_right _ h2ge
          _ = 3 * u + 1 := hmul
      omega
    have hSr : S (rOf u) := halve_iter hhalve (kOf u) (rOf u) hr1 (hmul.symm ▸ h3u1 u hu3 huOdd hSu)
    have hk_le : kOf u ≤ 3 * X + 1 := by
      have hlt1 : kOf u < 2 ^ kOf u := Nat.lt_two_pow_self
      have hle2 : 2 ^ kOf u ≤ 3 * u + 1 := by
        calc
          2 ^ kOf u = 2 ^ kOf u * 1 := by ring
          _ ≤ 2 ^ kOf u * rOf u := Nat.mul_le_mul_left _ hr1
          _ = 3 * u + 1 := hmul
      omega
    exact ⟨hmul, hk1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hr_mod, hSr⟩, hk_le⟩
  have hterm (u : ℕ) (hu : u ∈ U) :
      (1 : ℚ) / (u : ℚ) ≤ (4 : ℚ) / (((2 ^ kOf u : ℕ) : ℚ) * (rOf u : ℚ)) := by
    have hmod := (Finset.mem_filter.mp hu).2.1
    have hu3 : 3 ≤ u := by omega
    have hmul := (hfact u hu).1
    have hu_pos : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (show 0 < u by omega)
    have hden_pos : (0 : ℚ) < ((2 ^ kOf u : ℕ) : ℚ) * (rOf u : ℚ) := by
      have hpos_nat : 0 < 2 ^ kOf u * rOf u := by omega
      exact_mod_cast hpos_nat
    rw [div_le_div_iff₀ hu_pos hden_pos]
    have hnat : 2 ^ kOf u * rOf u ≤ 4 * u := by omega
    have hq : ((2 ^ kOf u : ℕ) : ℚ) * (rOf u : ℚ) ≤ 4 * (u : ℚ) := by exact_mod_cast hnat
    linarith
  let M := 3 * X + 2
  let f : ℕ → ℕ × ℕ := fun u => (rOf u, kOf u - 1)
  have hf_maps : ∀ u ∈ U, f u ∈ R ×ˢ Finset.range M := by
    intro u hu
    obtain ⟨_, hk1, hrR, hkle⟩ := hfact u hu
    exact Finset.mem_product.mpr ⟨hrR, Finset.mem_range.mpr (by dsimp [f, M]; omega)⟩
  have hf_inj : Set.InjOn f U := by
    intro u1 hu1 u2 hu2 heq
    have h1 := (hfact u1 hu1).1
    have hk1 := (hfact u1 hu1).2.1
    have h2 := (hfact u2 hu2).1
    have hk2 := (hfact u2 hu2).2.1
    have hr_eq : rOf u1 = rOf u2 := congrArg Prod.fst heq
    have hk_sub : kOf u1 - 1 = kOf u2 - 1 := congrArg Prod.snd heq
    have hk_eq : kOf u1 = kOf u2 := by omega
    rw [hr_eq, hk_eq] at h1
    omega
  calc
    ∑ u ∈ U, (1 : ℚ) / (u : ℚ)
        ≤ ∑ u ∈ U, (4 : ℚ) / (((2 ^ kOf u : ℕ) : ℚ) * (rOf u : ℚ)) :=
          Finset.sum_le_sum hterm
    _ = ∑ u ∈ U, (4 : ℚ) * ((1 : ℚ) / ((f u).1 : ℚ)) *
          ((1 : ℚ) / ((2 ^ ((f u).2 + 1) : ℕ) : ℚ)) := by
          apply Finset.sum_congr rfl
          intro u hu
          have hk1 := (hfact u hu).2.1
          have hkeq : (f u).2 + 1 = kOf u := by dsimp [f]; omega
          rw [hkeq]
          dsimp [f]
          ring
    _ = ∑ p ∈ U.image f, (4 : ℚ) * ((1 : ℚ) / (p.1 : ℚ)) *
          ((1 : ℚ) / ((2 ^ (p.2 + 1) : ℕ) : ℚ)) := by
          rw [Finset.sum_image hf_inj]
    _ ≤ ∑ p ∈ R ×ˢ Finset.range M, (4 : ℚ) * ((1 : ℚ) / (p.1 : ℚ)) *
          ((1 : ℚ) / ((2 ^ (p.2 + 1) : ℕ) : ℚ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
            exact hf_maps u hu
          · intro p _ _
            positivity
    _ = ∑ r ∈ R, ∑ k ∈ Finset.range M,
          (4 : ℚ) * ((1 : ℚ) / (r : ℚ)) * ((1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ)) := by
          rw [Finset.sum_product]
    _ = ∑ r ∈ R, ((4 : ℚ) * ((1 : ℚ) / (r : ℚ))) *
          ∑ k ∈ Finset.range M, (1 : ℚ) / ((2 ^ (k + 1) : ℕ) : ℚ) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]
    _ ≤ ∑ r ∈ R, ((4 : ℚ) * ((1 : ℚ) / (r : ℚ))) * 1 := by
          apply Finset.sum_le_sum
          intro r _
          exact mul_le_mul_of_nonneg_left (sum_geom_half M) (by positivity)
    _ = (4 : ℚ) * ∑ r ∈ R, (1 : ℚ) / (r : ℚ) := by
          simp only [mul_one, ← Finset.mul_sum]

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1.H1 := by
  intro S X _ hhalve h3u1
  have h1 := harmonic_le_two_odd S X hhalve
  set O := (Finset.Ico 1 X).filter (fun m => Odd m ∧ S m)
  set R1 := (Finset.Ico 1 X).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r)
  set U := (Finset.Ico 1 X).filter (fun u => u % 6 = 3 ∧ S u)
  set R := (Finset.Ico 1 (2 * X)).filter (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ S r)
  have hdisj : Disjoint R1 U := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2.1
    have hm2 := (Finset.mem_filter.mp h2).2.1
    omega
  have hunion : R1 ∪ U = O := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, R1, U, O]
    constructor
    · rintro (⟨hI, hmod, hS⟩ | ⟨hI, hmod, hS⟩)
      · exact ⟨hI, ⟨n / 2, by omega⟩, hS⟩
      · exact ⟨hI, ⟨n / 2, by omega⟩, hS⟩
    · rintro ⟨hI, ⟨k, hk⟩, hS⟩
      have hmod : n % 6 = 1 ∨ n % 6 = 5 ∨ n % 6 = 3 := by omega
      rcases hmod with h | h | h
      · exact Or.inl ⟨hI, Or.inl h, hS⟩
      · exact Or.inl ⟨hI, Or.inr h, hS⟩
      · exact Or.inr ⟨hI, h, hS⟩
  have hR1_le : ∑ r ∈ R1, (1 : ℚ) / (r : ℚ) ≤ ∑ r ∈ R, (1 : ℚ) / (r : ℚ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro r hr
    obtain ⟨hI, hmod, hS⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hI).1, by have := (Finset.mem_Ico.mp hI).2; omega⟩, hmod, hS⟩
  have hU_le := odd_three_le_four_coprime S X hhalve h3u1
  have hsplit : ∑ m ∈ O, (1 : ℚ) / (m : ℚ) =
      (∑ r ∈ R1, (1 : ℚ) / (r : ℚ)) + ∑ u ∈ U, (1 : ℚ) / (u : ℚ) := by
    rw [← hunion, Finset.sum_union hdisj]
  linarith
