import OMAReductions.R_oeis_a203526_R1_H2_R2_H2_R1
import Mathlib

open Finset
open OMA.S_oeis_a203526 (d f)

private def divisors : List ℕ := [2, 3, 5, 7, 11, 13]

private def sieve (m : ℕ) : Bool :=
  divisors.all (fun r => decide (m = r ∨ ¬ r ∣ m)) && decide (1 < m)

private theorem sieve_of_prime {m : ℕ} (hm : m.Prime) : sieve m = true := by
  unfold sieve
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr (fun r hr => decide_eq_true ?_), decide_eq_true hm.one_lt⟩
  by_cases hd : r ∣ m
  · have hnot : r ≠ 1 := by
      intro h
      simpa [divisors, h] using hr
    exact Or.inl (((Nat.dvd_prime hm).mp hd).resolve_left hnot).symm
  · exact Or.inr hd

private theorem small_prime {r : ℕ} (hp : r.Prime) (hr : r < 17) : r ∈ divisors := by
  have hr2 := hp.two_le
  interval_cases r <;> first | decide | norm_num at hp

private theorem prime_of_sieve {m : ℕ} (hm : m ≤ 251) (h : sieve m = true) : m.Prime := by
  unfold sieve at h
  rw [Bool.and_eq_true] at h
  have h1 : 1 < m := of_decide_eq_true h.2
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (show 0 < m by omega) hp
  have hlt : m.minFac < 17 := by
    by_contra! hge
    have hbig : 289 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  have hprime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hr := small_prime hprime hlt
  have helim : m = m.minFac ∨ ¬ m.minFac ∣ m :=
    of_decide_eq_true (List.all_eq_true.mp h.1 _ hr)
  rcases helim with he | hd
  · exact hp (he.symm ▸ hprime)
  · exact hd (Nat.minFac_dvd m)

private noncomputable def indices (p n : ℕ) : Finset ℕ := (Icc 1 n).filter (fun i => ¬ p ∣ f i)

private noncomputable def pairs (p n : ℕ) : ℕ :=
  ∑ i ∈ indices p n, ((indices p n).filter (fun j => p ∣ f i + f j)).card

private def poolPairs (p : ℕ) (pool : Finset ℕ) : ℕ :=
  let t := pool.filter fun q => ¬ p ∣ q
  ∑ q ∈ t, (t.filter fun v => p ∣ q + v).card

private theorem poolPairs_le (p n cap : ℕ) (pool : Finset ℕ) (hcap : cap ≤ 251)
    (hcount : Nat.count (fun q => sieve q = true) (cap + 1) ≤ n + 1)
    (hpool : ∀ q ∈ pool, 2 < q ∧ q ≤ cap ∧ sieve q = true) :
    poolPairs p pool ≤ pairs p n := by
  let t := pool.filter fun q => ¬ p ∣ q
  let rank := Nat.count Nat.Prime
  have hprime (q : ℕ) (hq : q ∈ t) : q.Prime := by
    have h := hpool q (mem_filter.mp hq).1
    exact prime_of_sieve (h.2.1.trans hcap) h.2.2
  have hval (q : ℕ) (hq : q ∈ t) : f (rank q) = q :=
    Nat.nth_count (p := Nat.Prime) (hprime q hq)
  have hinj : Set.InjOn rank (↑t : Set ℕ) := by
    intro a ha b hb he
    exact Nat.count_injective (hprime a ha) (hprime b hb) he
  have hb : rank (cap + 1) ≤ n + 1 :=
    (Nat.count_mono_left (p := Nat.Prime) (q := fun q => sieve q = true)
      (fun _ _ hp => sieve_of_prime hp)).trans hcount
  have hsub : t.image rank ⊆ indices p n := by
    intro i hi
    rcases mem_image.mp hi with ⟨q, hq, rfl⟩
    have h := hpool q (mem_filter.mp hq).1
    have hlower : rank 2 < rank q := Nat.count_strict_mono Nat.prime_two h.1
    have hupper : rank q < rank (cap + 1) :=
      Nat.count_strict_mono (hprime q hq) (by omega)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      by simpa only [hval q hq] using (mem_filter.mp hq).2⟩
  calc
    poolPairs p pool = ∑ i ∈ t.image rank, ((t.image rank).filter fun j => p ∣ f i + f j).card := by
      unfold poolPairs
      rw [sum_image hinj]
      apply sum_congr rfl
      intro q hq
      have hset : ((t.image rank).filter fun j => p ∣ f (rank q) + f j) =
          (t.filter fun v => p ∣ q + v).image rank := by
        ext i
        simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨⟨v, hv, rfl⟩, hh⟩
          exact ⟨v, ⟨hv, by simpa only [hval q hq, hval v hv] using hh⟩, rfl⟩
        · rintro ⟨v, ⟨hv, hh⟩, rfl⟩
          exact ⟨⟨v, hv, rfl⟩, by simpa only [hval q hq, hval v hv] using hh⟩
      rw [hset, card_image_of_injOn (hinj.mono (filter_subset _ _))]
    _ ≤ pairs p n := by
      unfold pairs
      refine (sum_le_sum_of_subset hsub).trans (sum_le_sum fun i _ => ?_)
      exact card_le_card (filter_subset_filter _ hsub)

private def floors (p n : ℕ) : ℕ := ∑ i ∈ range n, i / p

private theorem val_eq (p n : ℕ) (hp : p.Prime) (hn : n < p ^ 2) :
    (d n).factorization p = floors p n := by
  unfold d floors
  rw [Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero i)]
  apply sum_congr rfl
  intro i hi
  have hlog : Nat.log p i < 2 := Nat.log_lt_of_lt_pow' (by decide)
    ((mem_range.mp hi).trans hn)
  rw [Nat.factorization_factorial hp hlog, show (Ico 1 2 : Finset ℕ) = {1} by decide]
  simp

private def pool239 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239}

private theorem count239 : Nat.count (fun q => sieve q = true) 240 ≤ 52 := by
  decide +kernel

private theorem valid239 : ∀ q ∈ pool239, 2 < q ∧ q ≤ 239 ∧ sieve q = true := by
  decide +kernel

private theorem checked239_11 : 2 * floors 11 58 ≤ poolPairs 11 pool239 := by
  decide +kernel

private theorem checked239_13 : 2 * floors 13 58 ≤ poolPairs 13 pool239 := by
  decide +kernel

private theorem checked239_17 : 2 * floors 17 58 ≤ poolPairs 17 pool239 := by
  decide +kernel

private theorem checked239_19 : 2 * floors 19 58 ≤ poolPairs 19 pool239 := by
  decide +kernel

private theorem checked239_23 : 2 * floors 23 58 ≤ poolPairs 23 pool239 := by
  decide +kernel

private theorem checked239_29 : 2 * floors 29 58 ≤ poolPairs 29 pool239 := by
  decide +kernel

private theorem checked239_31 : 2 * floors 31 58 ≤ poolPairs 31 pool239 := by
  decide +kernel

private theorem checked239_37 : 2 * floors 37 58 ≤ poolPairs 37 pool239 := by
  decide +kernel

private theorem checked239_41 : 2 * floors 41 58 ≤ poolPairs 41 pool239 := by
  decide +kernel

private theorem checked239_43 : 2 * floors 43 58 ≤ poolPairs 43 pool239 := by
  decide +kernel

private theorem checked239_47 : 2 * floors 47 58 ≤ poolPairs 47 pool239 := by
  decide +kernel

private theorem checked239_53 : 2 * floors 53 58 ≤ poolPairs 53 pool239 := by
  decide +kernel

private theorem finite239 (n p : ℕ) (hl : 51 ≤ n) (hu : n ≤ 58)
    (hp : p.Prime) (hsq : n < p ^ 2) (hpn : p < n) :
    2 * (d n).factorization p ≤ pairs p n := by
  have hp7 : 7 < p := by
    by_contra! h
    have hs : p ^ 2 ≤ 49 := Nat.pow_le_pow_left h 2
    omega
  have hpmax : p ≤ 57 := by omega
  have hcnt : Nat.count (fun q => sieve q = true) 240 ≤ n + 1 := count239.trans (by omega)
  have hlower := poolPairs_le p n 239 pool239 (by decide) hcnt valid239
  have hfloor : floors p n ≤ floors p 58 := sum_le_sum_of_subset (range_mono hu)
  rw [val_eq p n hp hsq]
  refine (Nat.mul_le_mul_left 2 hfloor).trans (le_trans ?_ hlower)
  interval_cases p
  · exact False.elim ((by decide : ¬ (8 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (9 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (10 : ℕ).Prime) hp)
  · exact checked239_11
  · exact False.elim ((by decide : ¬ (12 : ℕ).Prime) hp)
  · exact checked239_13
  · exact False.elim ((by decide : ¬ (14 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (15 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (16 : ℕ).Prime) hp)
  · exact checked239_17
  · exact False.elim ((by decide : ¬ (18 : ℕ).Prime) hp)
  · exact checked239_19
  · exact False.elim ((by decide : ¬ (20 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (21 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (22 : ℕ).Prime) hp)
  · exact checked239_23
  · exact False.elim ((by decide : ¬ (24 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (25 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (26 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (27 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (28 : ℕ).Prime) hp)
  · exact checked239_29
  · exact False.elim ((by decide : ¬ (30 : ℕ).Prime) hp)
  · exact checked239_31
  · exact False.elim ((by decide : ¬ (32 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (33 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (34 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (35 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (36 : ℕ).Prime) hp)
  · exact checked239_37
  · exact False.elim ((by decide : ¬ (38 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (39 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (40 : ℕ).Prime) hp)
  · exact checked239_41
  · exact False.elim ((by decide : ¬ (42 : ℕ).Prime) hp)
  · exact checked239_43
  · exact False.elim ((by decide : ¬ (44 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (45 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (46 : ℕ).Prime) hp)
  · exact checked239_47
  · exact False.elim ((by decide : ¬ (48 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (49 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (50 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (51 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (52 : ℕ).Prime) hp)
  · exact checked239_53
  · exact False.elim ((by decide : ¬ (54 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (55 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (56 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (57 : ℕ).Prime) hp)

private def pool251 : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
  101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251}

private theorem count251 : Nat.count (fun q => sieve q = true) 252 ≤ 60 := by
  decide +kernel

private theorem valid251 : ∀ q ∈ pool251, 2 < q ∧ q ≤ 251 ∧ sieve q = true := by
  decide +kernel

private theorem checked251_11 : 2 * floors 11 60 ≤ poolPairs 11 pool251 := by
  decide +kernel

private theorem checked251_13 : 2 * floors 13 60 ≤ poolPairs 13 pool251 := by
  decide +kernel

private theorem checked251_17 : 2 * floors 17 60 ≤ poolPairs 17 pool251 := by
  decide +kernel

private theorem checked251_19 : 2 * floors 19 60 ≤ poolPairs 19 pool251 := by
  decide +kernel

private theorem checked251_23 : 2 * floors 23 60 ≤ poolPairs 23 pool251 := by
  decide +kernel

private theorem checked251_29 : 2 * floors 29 60 ≤ poolPairs 29 pool251 := by
  decide +kernel

private theorem checked251_31 : 2 * floors 31 60 ≤ poolPairs 31 pool251 := by
  decide +kernel

private theorem checked251_37 : 2 * floors 37 60 ≤ poolPairs 37 pool251 := by
  decide +kernel

private theorem checked251_41 : 2 * floors 41 60 ≤ poolPairs 41 pool251 := by
  decide +kernel

private theorem checked251_43 : 2 * floors 43 60 ≤ poolPairs 43 pool251 := by
  decide +kernel

private theorem checked251_47 : 2 * floors 47 60 ≤ poolPairs 47 pool251 := by
  decide +kernel

private theorem checked251_53 : 2 * floors 53 60 ≤ poolPairs 53 pool251 := by
  decide +kernel

private theorem checked251_59 : 2 * floors 59 60 ≤ poolPairs 59 pool251 := by
  decide +kernel

private theorem finite251 (n p : ℕ) (hl : 59 ≤ n) (hu : n ≤ 60)
    (hp : p.Prime) (hsq : n < p ^ 2) (hpn : p < n) :
    2 * (d n).factorization p ≤ pairs p n := by
  have hp7 : 7 < p := by
    by_contra! h
    have hs : p ^ 2 ≤ 49 := Nat.pow_le_pow_left h 2
    omega
  have hpmax : p ≤ 59 := by omega
  have hcnt : Nat.count (fun q => sieve q = true) 252 ≤ n + 1 := count251.trans (by omega)
  have hlower := poolPairs_le p n 251 pool251 (by decide) hcnt valid251
  have hfloor : floors p n ≤ floors p 60 := sum_le_sum_of_subset (range_mono hu)
  rw [val_eq p n hp hsq]
  refine (Nat.mul_le_mul_left 2 hfloor).trans (le_trans ?_ hlower)
  interval_cases p
  · exact False.elim ((by decide : ¬ (8 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (9 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (10 : ℕ).Prime) hp)
  · exact checked251_11
  · exact False.elim ((by decide : ¬ (12 : ℕ).Prime) hp)
  · exact checked251_13
  · exact False.elim ((by decide : ¬ (14 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (15 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (16 : ℕ).Prime) hp)
  · exact checked251_17
  · exact False.elim ((by decide : ¬ (18 : ℕ).Prime) hp)
  · exact checked251_19
  · exact False.elim ((by decide : ¬ (20 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (21 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (22 : ℕ).Prime) hp)
  · exact checked251_23
  · exact False.elim ((by decide : ¬ (24 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (25 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (26 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (27 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (28 : ℕ).Prime) hp)
  · exact checked251_29
  · exact False.elim ((by decide : ¬ (30 : ℕ).Prime) hp)
  · exact checked251_31
  · exact False.elim ((by decide : ¬ (32 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (33 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (34 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (35 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (36 : ℕ).Prime) hp)
  · exact checked251_37
  · exact False.elim ((by decide : ¬ (38 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (39 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (40 : ℕ).Prime) hp)
  · exact checked251_41
  · exact False.elim ((by decide : ¬ (42 : ℕ).Prime) hp)
  · exact checked251_43
  · exact False.elim ((by decide : ¬ (44 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (45 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (46 : ℕ).Prime) hp)
  · exact checked251_47
  · exact False.elim ((by decide : ¬ (48 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (49 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (50 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (51 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (52 : ℕ).Prime) hp)
  · exact checked251_53
  · exact False.elim ((by decide : ¬ (54 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (55 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (56 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (57 : ℕ).Prime) hp)
  · exact False.elim ((by decide : ¬ (58 : ℕ).Prime) hp)
  · exact checked251_59

theorem OMA.solution : OMA.R_oeis_a203526_R1_H2_R2_H2_R1.H1 := by
  intro n p hn h60 hp _ hsq hpn
  change 2 * (d n).factorization p ≤ pairs p n
  rcases le_or_gt n 58 with h | h
  · exact finite239 n p (by omega) h hp hsq hpn
  · exact finite251 n p h h60 hp hsq hpn
