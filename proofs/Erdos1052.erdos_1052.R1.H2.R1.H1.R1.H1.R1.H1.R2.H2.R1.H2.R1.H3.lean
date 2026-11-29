import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H3`:
In the finite 80-bit support gap with `23, 137, 547 ∉ X`, `5 ∉ X`, and `7 ∈ X`,
split `X` into `X1 = {p ∈ X | p % 3 = 1}` and `X2 = {p ∈ X | p % 3 = 2}`.
Applying `ledger_tail` to `X1` splits its leaves into Mersenne primes `M` (peeling off `7`, `31`,
`127` and using `mersenne_tail` at `8191`, giving `∏_{m ∈ M} (m+1)/(m-1) ≤ (4/3)*(16/15)*(64/63)*(2048/2047)`)
and non-Mersenne leaves `C2`, each injecting into `X2` via a prime divisor `r ∣ c + 1` with `4*r - 1 ≤ c`.
Pairing `C2` with `X2` yields
`∏_{p ∈ X} (p+1)/p ≤ (∏_{r ∈ X2} (2*r + 2)/(2*r - 1)) * ((4/3)*(16/15)*(64/63)*(2048/2047))`.
With `5 ∉ X`, `23 ∉ X`, `v₃(18) = 2`, and `∑_{r ∈ X2} (r+1).factorization 3 ≤ 4`, the `X2` product
is at most `(8/7) * (12/11) * (20/19)`, giving `∏_{p ∈ X} (p+1)/p < 1.8965 < 243/128 * 2^80/(2^80+1)`.
-/

namespace ProofFiveSevenH3

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

private lemma one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self _ _)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma prod_le_prod_of_subset_of_one_le_rat {s t : Finset ℕ} {f : ℕ → ℚ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) : ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx => le_trans zero_le_one (hf x (hst hx))
  have hd_ge1 : 1 ≤ ∏ x ∈ t \ s, f x := one_le_prod_rat fun x hx => hf x (Finset.mem_sdiff.mp hx).1
  nlinarith

private lemma prod_X_le_X2_mul_M {X : Finset ℕ}
    (hpX : ∀ p ∈ X, p.Prime ∧ 3 < p)
    (lX : ∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) :
    ∃ M : Finset ℕ, M ⊆ X ∧ (∀ p ∈ M, ∃ i : ℕ, p + 1 = 2 ^ i) ∧
      (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤
        (∏ r ∈ X.filter (fun p => p % 3 = 2), (2 * (r : ℚ) + 2) / (2 * r - 1)) *
        (∏ m ∈ M, ((m : ℚ) + 1) / (m - 1)) := by
  classical
  let X1 := X.filter (fun p => p % 3 = 1)
  let X2 := X.filter (fun p => p % 3 = 2)
  have hX_split : X = X1 ∪ X2 := by
    ext p; simp only [Finset.mem_union, X1, X2, Finset.mem_filter]
    constructor
    · intro hp
      obtain ⟨hpr, hgt⟩ := hpX p hp
      have hne3 : p % 3 ≠ 0 := fun h0 => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      have h12 : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases h12 with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint X1 X2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  have hX1_sub : X1 ⊆ X := Finset.filter_subset _ _
  have hX2_sub : X2 ⊆ X := Finset.filter_subset _ _
  let L1 := X1.filter (fun p => ∀ r ∈ X1, ¬ r ∣ p + 1)
  let M := L1.filter (fun p => ∃ i : ℕ, p + 1 = 2 ^ i)
  let C2 := L1.filter (fun p => ¬ ∃ i : ℕ, p + 1 = 2 ^ i)
  let C (p : ℕ) : ℚ := ((p : ℚ) + 1) / (p - 1)
  have hL1_X1 : L1 ⊆ X1 := Finset.filter_subset _ _
  have hpath : (∏ p ∈ X1, ((p : ℚ) + 1) / p) ≤ ∏ p ∈ L1, C p :=
    ledger_tail hX1_sub hpX lX
  have hL1_split : (∏ m ∈ M, C m) * (∏ c ∈ C2, C c) = ∏ p ∈ L1, C p :=
    Finset.prod_filter_mul_prod_filter_not L1 (fun p => ∃ i : ℕ, p + 1 = 2 ^ i) C
  have has_par : ∀ c ∈ C2, ∃ r ∈ X2, r.Prime ∧ 3 < r ∧ r ∣ c + 1 := by
    intro c hc
    obtain ⟨hcL1, hnm⟩ := Finset.mem_filter.mp hc
    obtain ⟨hcX1, hnoX1⟩ := Finset.mem_filter.mp hcL1
    obtain ⟨hcX, hcmod⟩ := Finset.mem_filter.mp hcX1
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (c + 1) with hpow | ⟨r, hrp, hrd, hrodd⟩
    · exact (hnm hpow).elim
    have hr2 : r ≠ 2 := by rintro rfl; exact absurd hrodd (by decide)
    have hr3 : r ≠ 3 := by rintro rfl; omega
    have hrgt : 3 < r := by have := hrp.two_le; omega
    have hrX : r ∈ X := (label_facts lX hrp hrgt).1 c hcX hrd
    have hrX2 : r ∈ X2 := by
      have hr_notX1 : r ∉ X1 := fun h => hnoX1 r h hrd
      have hr_u : r ∈ X1 ∪ X2 := hX_split ▸ hrX
      exact (Finset.mem_union.mp hr_u).resolve_left hr_notX1
    exact ⟨r, hrX2, hrp, hrgt, hrd⟩
  let par (c : ℕ) : ℕ := if hc : c ∈ C2 then (has_par c hc).choose else 0
  have hpar_spec : ∀ c ∈ C2, par c ∈ X2 ∧ (par c).Prime ∧ 3 < par c ∧ par c ∣ c + 1 := fun c hc => by
    simpa only [par, dif_pos hc] using (has_par c hc).choose_spec
  have hpar_inj : Set.InjOn par (C2 : Set ℕ) := by
    intro c1 hc1 c2 hc2 heq
    obtain ⟨_, hrp, hrgt, hd1⟩ := hpar_spec c1 hc1
    have hd2 : par c1 ∣ c2 + 1 := heq ▸ (hpar_spec c2 hc2).2.2.2
    exact (label_facts lX hrp hrgt).2 c1 (hX1_sub (hL1_X1 (Finset.mem_filter.mp hc1).1))
      c2 (hX1_sub (hL1_X1 (Finset.mem_filter.mp hc2).1)) hd1 hd2
  have hC_le_par : ∀ c ∈ C2, C c ≤ (2 * (par c : ℚ)) / (2 * (par c : ℚ) - 1) := by
    intro c hc
    obtain ⟨hrX2, hrp, hrgt, hrd⟩ := hpar_spec c hc
    have hcX1 : c ∈ X1 := hL1_X1 (Finset.mem_filter.mp hc).1
    have hcmod : c % 3 = 1 := (Finset.mem_filter.mp hcX1).2
    have hrmod : par c % 3 = 2 := (Finset.mem_filter.mp hrX2).2
    have hc_pr := (hpX c (hX1_sub hcX1)).1
    have hc_even : 2 ∣ c + 1 := by
      have := hc_pr.odd_of_ne_two (by have := (hpX c (hX1_sub hcX1)).2; omega)
      obtain ⟨k, hk⟩ := this; exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime 2 (par c) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hrp).mp h; omega
    have h2r : 2 * par c ∣ c + 1 := hcop.mul_dvd_of_dvd_of_dvd hc_even hrd
    obtain ⟨k, hk⟩ := h2r
    have hk_ne0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk_ne1 : k ≠ 1 := by rintro rfl; omega
    have hk_ge2 : 2 ≤ k := by omega
    have h4r : 4 * par c ≤ c + 1 := by nlinarith
    have hrq : (4 : ℚ) ≤ par c := by exact_mod_cast hrgt
    have hcq : (4 * (par c : ℚ)) ≤ (c : ℚ) + 1 := by exact_mod_cast h4r
    dsimp [C]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hC2_le : ∏ c ∈ C2, C c ≤ ∏ r ∈ X2, (2 * (r : ℚ)) / (2 * r - 1) := by
    have h1 : ∏ c ∈ C2, C c ≤ ∏ c ∈ C2, (2 * (par c : ℚ)) / (2 * (par c : ℚ) - 1) :=
      Finset.prod_le_prod (fun c hc => by
        have := (hpX c (hX1_sub (hL1_X1 (Finset.mem_filter.mp hc).1))).2
        have : (4 : ℚ) ≤ c := by exact_mod_cast this
        exact div_nonneg (by linarith) (by linarith)) hC_le_par
    have h2 : ∏ c ∈ C2, (2 * (par c : ℚ)) / (2 * (par c : ℚ) - 1) =
        ∏ r ∈ C2.image par, (2 * (r : ℚ)) / (2 * r - 1) :=
      (Finset.prod_image (f := fun r : ℕ => (2 * (r : ℚ)) / (2 * r - 1))
        (fun x hx y hy h => hpar_inj hx hy h)).symm
    have himg : C2.image par ⊆ X2 := Finset.image_subset_iff.mpr fun c hc => (hpar_spec c hc).1
    have h3 : ∏ r ∈ C2.image par, (2 * (r : ℚ)) / (2 * r - 1) ≤
        ∏ r ∈ X2, (2 * (r : ℚ)) / (2 * r - 1) :=
      prod_le_prod_of_subset_of_one_le_rat himg fun r hr => by
        have hrq : (4 : ℚ) ≤ r := by exact_mod_cast (hpX r (hX2_sub hr)).2
        exact (one_le_div (by linarith)).mpr (by linarith)
    exact (h1.trans_eq h2).trans h3
  have hX2_comb : (∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ r ∈ X2, (2 * (r : ℚ)) / (2 * r - 1)) =
      ∏ r ∈ X2, (2 * (r : ℚ) + 2) / (2 * r - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    have hrq : (4 : ℚ) ≤ r := by exact_mod_cast (hpX r (hX2_sub hr)).2
    have hr0 : (r : ℚ) ≠ 0 := by linarith
    have hd0 : (2 * (r : ℚ) - 1) ≠ 0 := by linarith
    field_simp [hr0, hd0]
  have hM_nn : 0 ≤ ∏ m ∈ M, C m := Finset.prod_nonneg fun m hm => by
    have : (4 : ℚ) ≤ m := by exact_mod_cast (hpX m (hX1_sub (hL1_X1 (Finset.mem_filter.mp hm).1))).2
    exact div_nonneg (by linarith) (by linarith)
  have hX2_nn : 0 ≤ ∏ r ∈ X2, ((r : ℚ) + 1) / r := Finset.prod_nonneg fun r hr => by
    have : (4 : ℚ) ≤ r := by exact_mod_cast (hpX r (hX2_sub hr)).2
    exact div_nonneg (by linarith) (by linarith)
  have hM_sub : M ⊆ X := ((Finset.filter_subset _ _).trans hL1_X1).trans hX1_sub
  have hX_prod : (∏ p ∈ X, ((p : ℚ) + 1) / p) =
      (∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ p ∈ X1, ((p : ℚ) + 1) / p) := by
    rw [hX_split, Finset.prod_union hdisj, mul_comm]
  refine ⟨M, hM_sub, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  calc (∏ p ∈ X, ((p : ℚ) + 1) / p)
      = (∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ p ∈ X1, ((p : ℚ) + 1) / p) := hX_prod
    _ ≤ (∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ p ∈ L1, C p) :=
        mul_le_mul_of_nonneg_left hpath hX2_nn
    _ = (∏ r ∈ X2, ((r : ℚ) + 1) / r) * ((∏ c ∈ C2, C c) * (∏ m ∈ M, C m)) := by
        rw [← hL1_split, mul_comm (∏ m ∈ M, C m)]
    _ = ((∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ c ∈ C2, C c)) * (∏ m ∈ M, C m) := by ring
    _ ≤ ((∏ r ∈ X2, ((r : ℚ) + 1) / r) * (∏ r ∈ X2, (2 * (r : ℚ)) / (2 * r - 1))) * (∏ m ∈ M, C m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2_le hX2_nn) hM_nn
    _ = (∏ r ∈ X2, (2 * (r : ℚ) + 2) / (2 * r - 1)) * (∏ m ∈ M, C m) := by rw [hX2_comb]

private lemma mersenne_ge7_bound {M : Finset ℕ}
    (hM_pr : ∀ p ∈ M, p.Prime ∧ 3 < p)
    (hM_pow : ∀ p ∈ M, ∃ i : ℕ, p + 1 = 2 ^ i) :
    ∏ m ∈ M, ((m : ℚ) + 1) / (m - 1) ≤ (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047) := by
  classical
  let C (m : ℕ) : ℚ := ((m : ℚ) + 1) / (m - 1)
  let M' := ((M.erase 7).erase 31).erase 127
  have hM'_ge8191 : ∀ p ∈ M', 8191 ≤ p := by
    intro p hp
    have hne127 : p ≠ 127 := (Finset.mem_erase.mp hp).1
    have hne31 : p ≠ 31 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    have hne7 : p ≠ 7 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
    have hpM : p ∈ M := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
    obtain ⟨hpr, hgt⟩ := hM_pr p hpM
    obtain ⟨i, hi⟩ := hM_pow p hpM
    have hnotp : ∀ k : ℕ, p + 1 = k → ¬ Nat.Prime (k - 1) → False := fun k hk hnp =>
      hnp (by rwa [show k - 1 = p by omega])
    have hi13 : 13 ≤ i := by
      by_contra hlt
      interval_cases i <;> norm_num at hi <;> first | omega | exact hnotp _ hi (by norm_num)
    have hpow : 2 ^ 13 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi13
    omega
  have hM'_le : ∏ m ∈ M', C m ≤ 2048 / 2047 := by
    have hm := mersenne_tail M' 8191 (by decide) hM'_ge8191
      (fun p hp => hM_pow p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
    have hval : (((8191 : ℕ) : ℚ) + 1) / ((8191 : ℕ) - 3) = 2048 / 2047 := by norm_num
    exact hm.trans_eq hval
  have hsub : M ⊆ ({7, 31, 127} : Finset ℕ) ∪ M' := by
    intro p hp
    by_cases h7 : p = 7
    · subst h7; simp
    · by_cases h31 : p = 31
      · subst h31; simp
      · by_cases h127 : p = 127
        · subst h127; simp
        · exact Finset.mem_union_right _
            (Finset.mem_erase.mpr ⟨h127, Finset.mem_erase.mpr ⟨h31, Finset.mem_erase.mpr ⟨h7, hp⟩⟩⟩)
  have hdisj : Disjoint ({7, 31, 127} : Finset ℕ) M' := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).2).1 rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp h2).2).1 rfl
    · exact (Finset.mem_erase.mp h2).1 rfl
  have hge1 : ∀ p ∈ ({7, 31, 127} : Finset ℕ) ∪ M', 1 ≤ C p := fun p hp => by
    have hp4 : (4 : ℚ) ≤ p := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl <;> norm_num
      · exact_mod_cast le_trans (by decide : 4 ≤ 8191) (hM'_ge8191 p h2)
    dsimp [C]; exact (one_le_div (by linarith)).mpr (by linarith)
  have h1 : ∏ m ∈ M, C m ≤ ∏ m ∈ ({7, 31, 127} : Finset ℕ) ∪ M', C m :=
    prod_le_prod_of_subset_of_one_le_rat hsub hge1
  rw [Finset.prod_union hdisj, Finset.prod_insert (by decide : (7 : ℕ) ∉ ({31, 127} : Finset ℕ)),
    Finset.prod_pair (by decide : (31 : ℕ) ≠ 127)] at h1
  have h7v : C 7 = 4 / 3 := by dsimp [C]; norm_num
  have h31v : C 31 = 16 / 15 := by dsimp [C]; norm_num
  have h127v : C 127 = 64 / 63 := by dsimp [C]; norm_num
  rw [h7v, h31v, h127v] at h1
  calc ∏ m ∈ M, C m ≤ (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (∏ m ∈ M', C m) := by linarith
    _ ≤ (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047) :=
        mul_le_mul_of_nonneg_left hM'_le (by norm_num)

theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H3 := by
  classical
  intro X hpX bX lX h23 _ _ h5 _ _
  have hpX' : ∀ p ∈ X, p.Prime ∧ 3 < p := fun p hp => ⟨(hpX p hp).1, (hpX p hp).2.1⟩
  let X2 := X.filter (fun p => p % 3 = 2)
  let f (r : ℕ) : ℚ := (2 * (r : ℚ) + 2) / (2 * r - 1)
  obtain ⟨M, hM_sub, hM_pow, hmain⟩ := prod_X_le_X2_mul_M hpX' lX
  change (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤ (∏ r ∈ X2, f r) * (∏ m ∈ M, ((m : ℚ) + 1) / (m - 1)) at hmain
  have hM_le : ∏ m ∈ M, ((m : ℚ) + 1) / (m - 1) ≤ (4 / 3 : ℚ) * (16 / 15) * (64 / 63) * (2048 / 2047) :=
    mersenne_ge7_bound (fun p hp => hpX' p (hM_sub hp)) hM_pow
  have hM_nn : 0 ≤ ∏ m ∈ M, ((m : ℚ) + 1) / (m - 1) := Finset.prod_nonneg fun m hm => by
    have : (4 : ℚ) ≤ m := by exact_mod_cast (hpX' m (hM_sub hm)).2
    exact div_nonneg (by linarith) (by linarith)
  have hX2_sub : X2 ⊆ X := Finset.filter_subset _ _
  have hX2_sum : ∑ r ∈ X2, (r + 1).factorization 3 ≤ 4 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hX2_sub (fun _ _ _ => Nat.zero_le _)).trans bX
  have hX2_3dvd : ∀ r ∈ X2, 3 ∣ r + 1 := fun r hr => by
    have := (Finset.mem_filter.mp hr).2; omega
  have hv17 : (17 + 1).factorization 3 = 2 := by
    rw [show (17 + 1 : ℕ) = 2 * 3 ^ 2 by decide, Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Nat.prime_two.factorization, Nat.prime_three.factorization_pow]
    simp
  have hf_nn : ∀ r ∈ X2, 0 ≤ f r := fun r hr => by
    have : (4 : ℚ) ≤ r := by exact_mod_cast (hpX' r (hX2_sub hr)).2
    exact div_nonneg (by linarith) (by linarith)
  have hf_mono : ∀ r ∈ X2, ∀ a : ℕ, 4 ≤ a → a ≤ r → f r ≤ (2 * (a : ℚ) + 2) / (2 * a - 1) := by
    intro r _ a ha har
    have haq : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have harq : (a : ℚ) ≤ r := by exact_mod_cast har
    dsimp [f]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hX2_ge11 : ∀ r ∈ X2, 11 ≤ r := fun r hr => by
    have hpr := (hpX' r (hX2_sub hr)).1
    have hgt := (hpX' r (hX2_sub hr)).2
    have hmod := (Finset.mem_filter.mp hr).2
    have hne5 : r ≠ 5 := fun h => h5 (hX2_sub (h ▸ hr))
    by_contra hlt
    interval_cases r <;> first | exact hne5 rfl | exact absurd hpr (by decide) | omega
  have hX2_ge29 : ∀ r ∈ X2, r ≠ 11 → r ≠ 17 → 29 ≤ r := fun r hr h11 h17 => by
    have hge11 := hX2_ge11 r hr
    have hpr := (hpX' r (hX2_sub hr)).1
    have hmod := (Finset.mem_filter.mp hr).2
    have hne23 : r ≠ 23 := fun h => h23 (hX2_sub (h ▸ hr))
    by_contra hlt
    interval_cases r <;> first | exact h11 rfl | exact h17 rfl | exact hne23 rfl |
      exact absurd hpr (by decide) | omega
  have hX2_ge41 : ∀ r ∈ X2, r ≠ 11 → r ≠ 17 → r ≠ 29 → 41 ≤ r := fun r hr h11 h17 h29 => by
    have hge29 := hX2_ge29 r hr h11 h17
    have hpr := (hpX' r (hX2_sub hr)).1
    have hmod := (Finset.mem_filter.mp hr).2
    by_contra hlt
    interval_cases r <;> first | exact h29 rfl | exact absurd hpr (by decide) | omega
  have hX2_bound : ∏ r ∈ X2, f r ≤ (8 / 7 : ℚ) * (12 / 11) * (20 / 19) := by
    by_cases h17 : 17 ∈ X2
    · have hrest_sum : ∑ r ∈ X2.erase 17, (r + 1).factorization 3 ≤ 2 := by
        have hsp := Finset.add_sum_erase X2 (fun r => (r + 1).factorization 3) h17
        omega
      have hrest_card : (X2.erase 17).card ≤ 2 := by
        calc (X2.erase 17).card = ∑ _r ∈ X2.erase 17, 1 := by simp
          _ ≤ ∑ r ∈ X2.erase 17, (r + 1).factorization 3 :=
              Finset.sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd (by omega)
                (hX2_3dvd r (Finset.mem_of_mem_erase hr))
          _ ≤ 2 := hrest_sum
      rw [← Finset.mul_prod_erase X2 f h17]
      have hf17 : f 17 = 12 / 11 := by dsimp [f]; norm_num
      rw [hf17]
      by_cases h11 : 11 ∈ X2.erase 17
      · have hrest2_card : ((X2.erase 17).erase 11).card ≤ 1 := by
          have := Finset.card_erase_of_mem h11; omega
        rw [← Finset.mul_prod_erase (X2.erase 17) f h11]
        have hf11 : f 11 = 8 / 7 := by dsimp [f]; norm_num
        rw [hf11]
        have hrest2_le : ∏ r ∈ (X2.erase 17).erase 11, f r ≤ (20 / 19 : ℚ) := by
          calc ∏ r ∈ (X2.erase 17).erase 11, f r
              ≤ ∏ _r ∈ (X2.erase 17).erase 11, (20 / 19 : ℚ) := Finset.prod_le_prod
                  (fun r hr => hf_nn r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
                  (fun r hr => by
                    have h := hf_mono r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)) 29
                      (by decide) (hX2_ge29 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
                        (Finset.ne_of_mem_erase hr) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)))
                    norm_num at h; exact h)
            _ = (20 / 19 : ℚ) ^ ((X2.erase 17).erase 11).card := Finset.prod_const _
            _ ≤ (20 / 19 : ℚ) ^ 1 := pow_le_pow_right₀ (by norm_num) hrest2_card
            _ = 20 / 19 := pow_one _
        nlinarith
      · have hrest_le : ∏ r ∈ X2.erase 17, f r ≤ (20 / 19 : ℚ) ^ 2 := by
          calc ∏ r ∈ X2.erase 17, f r
              ≤ ∏ _r ∈ X2.erase 17, (20 / 19 : ℚ) := Finset.prod_le_prod
                  (fun r hr => hf_nn r (Finset.mem_of_mem_erase hr))
                  (fun r hr => by
                    have h := hf_mono r (Finset.mem_of_mem_erase hr) 29 (by decide)
                      (hX2_ge29 r (Finset.mem_of_mem_erase hr) (fun h => h11 (h ▸ hr)) (Finset.ne_of_mem_erase hr))
                    norm_num at h; exact h)
            _ = (20 / 19 : ℚ) ^ (X2.erase 17).card := Finset.prod_const _
            _ ≤ (20 / 19 : ℚ) ^ 2 := pow_le_pow_right₀ (by norm_num) hrest_card
        nlinarith
    · have hX2_card : X2.card ≤ 4 := by
        calc X2.card = ∑ _r ∈ X2, 1 := by simp
          _ ≤ ∑ r ∈ X2, (r + 1).factorization 3 :=
              Finset.sum_le_sum fun r hr => Nat.prime_three.factorization_pos_of_dvd (by omega)
                (hX2_3dvd r hr)
          _ ≤ 4 := hX2_sum
      -- 17 ∉ X2: peel off 11 (if present) and 29 (if present), rest ≥ 41 (f ≤ 28/27)!
      let X2a := X2.erase 11
      have h11_step : ∏ r ∈ X2, f r ≤ (8 / 7 : ℚ) * (∏ r ∈ X2a, f r) ∨
          (∏ r ∈ X2, f r = ∏ r ∈ X2a, f r ∧ X2a.card ≤ 4) := by
        by_cases h11 : 11 ∈ X2
        · left; rw [← Finset.mul_prod_erase X2 f h11]
          have hf11 : f 11 = 8 / 7 := by dsimp [f]; norm_num
          rw [hf11]
        · right; exact ⟨by simp [X2a, Finset.erase_eq_of_notMem h11], by simp [X2a, Finset.erase_eq_of_notMem h11, hX2_card]⟩
      have hX2a_le : ∀ (c : ℕ), c ≤ 4 → X2a.card ≤ c → ∏ r ∈ X2a, f r ≤
          if c = 3 then (20 / 19 : ℚ) * (28 / 27) ^ 2 else (20 / 19 : ℚ) * (28 / 27) ^ 3 := by
        intro c hc4 hc
        by_cases h29 : 29 ∈ X2a
        · have hrc : (X2a.erase 29).card ≤ c - 1 := by have := Finset.card_erase_of_mem h29; omega
          rw [← Finset.mul_prod_erase X2a f h29]
          have hf29 : f 29 = 20 / 19 := by dsimp [f]; norm_num
          rw [hf29]
          have htail : ∏ r ∈ X2a.erase 29, f r ≤ (28 / 27 : ℚ) ^ (c - 1) := by
            calc ∏ r ∈ X2a.erase 29, f r
                ≤ ∏ _r ∈ X2a.erase 29, (28 / 27 : ℚ) := Finset.prod_le_prod
                    (fun r hr => hf_nn r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
                    (fun r hr => by
                      have h := hf_mono r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)) 41
                        (by decide) (hX2_ge41 r (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
                          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr))
                          (fun h => h17 (h ▸ Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)))
                          (Finset.ne_of_mem_erase hr))
                      norm_num at h; exact h)
              _ = (28 / 27 : ℚ) ^ (X2a.erase 29).card := Finset.prod_const _
              _ ≤ (28 / 27 : ℚ) ^ (c - 1) := pow_le_pow_right₀ (by norm_num) hrc
          split_ifs with hc3
          · subst hc3; norm_num at htail ⊢; nlinarith
          · have htail3 : (28 / 27 : ℚ) ^ (c - 1) ≤ (28 / 27 : ℚ) ^ 3 := by
              have : c - 1 ≤ 3 := by omega
              exact pow_le_pow_right₀ (by norm_num) this
            nlinarith
        · have htail : ∏ r ∈ X2a, f r ≤ (28 / 27 : ℚ) ^ c := by
            calc ∏ r ∈ X2a, f r
                ≤ ∏ _r ∈ X2a, (28 / 27 : ℚ) := Finset.prod_le_prod
                    (fun r hr => hf_nn r (Finset.mem_of_mem_erase hr))
                    (fun r hr => by
                      have h := hf_mono r (Finset.mem_of_mem_erase hr) 41 (by decide)
                        (hX2_ge41 r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
                          (fun h => h17 (h ▸ Finset.mem_of_mem_erase hr)) (fun h => h29 (h ▸ hr)))
                      norm_num at h; exact h)
              _ = (28 / 27 : ℚ) ^ X2a.card := Finset.prod_const _
              _ ≤ (28 / 27 : ℚ) ^ c := pow_le_pow_right₀ (by norm_num) hc
          split_ifs with hc3
          · subst hc3; norm_num at htail ⊢; linarith
          · have htail4 : (28 / 27 : ℚ) ^ c ≤ (28 / 27 : ℚ) ^ 4 :=
              pow_le_pow_right₀ (by norm_num) hc4
            have hcmp : (28 / 27 : ℚ) ^ 4 ≤ (20 / 19 : ℚ) * (28 / 27) ^ 3 := by norm_num
            linarith
      by_cases h11 : 11 ∈ X2
      · have h3c : X2a.card ≤ 3 := by
          have hce : X2a.card = X2.card - 1 := Finset.card_erase_of_mem h11
          omega
        have ha := hX2a_le 3 (by decide) h3c
        simp only [↓reduceIte] at ha
        rw [← Finset.mul_prod_erase X2 f h11]
        have hf11 : f 11 = 8 / 7 := by dsimp [f]; norm_num
        rw [hf11]
        change (8 / 7 : ℚ) * (∏ r ∈ X2a, f r) ≤ _
        nlinarith
      · have heq : X2a = X2 := Finset.erase_eq_of_notMem h11
        have h4c : X2a.card ≤ 4 := by rw [heq]; exact hX2_card
        have ha := hX2a_le 4 (by decide) h4c
        simp only [show ¬ (4 : ℕ) = 3 by decide, ↓reduceIte] at ha
        rw [← heq]; norm_num at ha ⊢; linarith
  have hprod_ub : (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤
      ((8 / 7 : ℚ) * (12 / 11) * (20 / 19)) * ((4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047)) :=
    hmain.trans (mul_le_mul hX2_bound hM_le hM_nn (by norm_num))
  have hnum : (2 ^ 80 + 1 : ℚ) * 128 *
      (((8 / 7 : ℚ) * (12 / 11) * (20 / 19)) * ((4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047))) <
      2 ^ 80 * 243 := by norm_num
  have hmul : (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) ≤
      (2 ^ 80 + 1 : ℚ) * 128 *
        (((8 / 7 : ℚ) * (12 / 11) * (20 / 19)) * ((4 / 3) * (16 / 15) * (64 / 63) * (2048 / 2047))) := by
    gcongr
  exact hmul.trans_lt hnum

end ProofFiveSevenH3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H3 :=
  ProofFiveSevenH3.main_proof
