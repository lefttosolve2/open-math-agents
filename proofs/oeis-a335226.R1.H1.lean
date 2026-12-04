import OMAReductions.R_oeis_a335226_R1
import Mathlib

/-!
# The Goldbach counts at the proposed last term of A335226

At 22,564 the counts are 293 and 588. The original filter is converted to a
balanced sum over possible lower summands. A list of trial primes through 293
decides primality below 301 squared, with both directions checked in Lean.
Each full block of 512 candidates is checked by kernel reduction. A short
addition tree joins the counts. Intervals above the midpoint contribute zero.

Source: Craig J. Beisel, OEIS A335226, https://oeis.org/A335226 .
Credit: @romius
-/

namespace Goldbach22564
open Finset OMA.S_oeis_a335226

/-- Trial divisors sufficient for numbers strictly below 301 squared. -/
def trialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
   103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

lemma trialDivisors_spec :
    (∀ d ∈ trialDivisors, 2 ≤ d) ∧ (∀ d : Fin 301, d.val.Prime → d.val ∈ trialDivisors) := by
  decide +kernel

def primeTest (n : ℕ) : Bool :=
  decide (2≤n) && trialDivisors.all (fun d => decide (n=d ∨ n%d≠0))

lemma primeTest_iff {n : ℕ} (bound : n<90601) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨two,ok⟩
    by_contra nonprime
    let d := n.minFac
    have prime : d.Prime := Nat.minFac_prime (by omega)
    have dvd : d∣n := Nat.minFac_dvd n
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) nonprime
    have small : d<301 := by
      change d^2≤n at sq
      by_contra! large
      nlinarith only [sq,bound, Nat.mul_le_mul large large]
    have r := ok d (trialDivisors_spec.2 ⟨d,small⟩ prime)
    rcases r with eq|nd
    · exact nonprime (eq.symm ▸ prime)
    · exact nd (Nat.mod_eq_zero_of_dvd dvd)
  · intro prime
    refine ⟨prime.two_le,?_⟩
    intro d hd
    by_cases dvd : d∣n
    · rcases (Nat.dvd_prime prime).mp dvd with eq|eq
      · have := trialDivisors_spec.1 d hd
        omega
      · exact Or.inl eq.symm
    · exact Or.inr (fun hz => dvd (Nat.dvd_of_mod_eq_zero hz))

def hit (n p : ℕ) : Bool :=
  decide (p≤n/2 ∧ 2<p ∧ 2<n-p) && primeTest p && primeTest (n-p)

lemma hit_iff {n p : ℕ} (bn : n<90601) :
    hit n p = true ↔ p.Prime ∧ p≠2 ∧ (n-p).Prime ∧ n-p≠2 ∧ p≤n-p := by
  by_cases half : p≤n/2
  · have pb : p<90601 := by omega
    have qb : n-p<90601 := by omega
    simp only [hit,Bool.and_eq_true,decide_eq_true_eq, primeTest_iff pb,primeTest_iff qb]
    constructor
    · rintro ⟨⟨⟨_,gt,gt'⟩,pp⟩,pq⟩
      exact ⟨pp,by omega,pq,by omega,by omega⟩
    · rintro ⟨pp,ne,pq,nf,_⟩
      have := pp.two_le
      have := pq.two_le
      exact ⟨⟨⟨half,by omega,by omega⟩,pp⟩,pq⟩
  · simp only [hit,half,false_and,decide_false,Bool.false_and,Bool.false_eq_true,false_iff]
    rintro ⟨pp,_,_,_,le⟩
    have := pp.two_le
    omega

/-- Count accepted lower summands in a half-open interval of length a power of two. -/
def block (n start : ℕ) : ℕ → ℕ
  | 0 => if hit n start then 1 else 0
  | h+1 => block n start h + block n (start+2^h) h

lemma block_spec (n start h : ℕ) : block n start h =
    ∑ i ∈ range (2^h), if hit n (start+i) then 1 else 0 := by
  induction h generalizing start with
  | zero => simp only [block,pow_zero,Finset.sum_range_one,Nat.add_zero]
  | succ h ih =>
    rw [block,ih,ih,show 2^(h+1)=2^h+2^h by ring,Finset.sum_range_add]
    simp only [Nat.add_assoc]

lemma count_eq_block {n h : ℕ} (bn : n<90601) (lo : n/2<2^h) (hi : 2^h≤n+1) :
    G n = block n 0 h := by
  have eq : (range (n+1)).filter (fun p => p.Prime ∧ p≠2 ∧ (n-p).Prime ∧ n-p≠2 ∧ p≤n-p) =
      (range (2^h)).filter (fun p => hit n p = true) := by
    ext p
    simp only [mem_filter,mem_range,hit_iff bn]
    constructor
    · rintro ⟨_,hp⟩
      have := hp.1.two_le
      exact ⟨by obtain ⟨_,_,_,_,le⟩ := hp; omega,hp⟩
    · rintro ⟨lt,hp⟩
      exact ⟨by omega,hp⟩
  rw [G,eq,Finset.card_filter,block_spec]
  simp only [zero_add]


lemma join_blocks {n a h x y : ℕ} (l : block n a h = x)
    (r : block n (a+2^h) h = y) : block n a (h+1) = x+y := by
  rw [block,l,r]

lemma block_past {n a : ℕ} (ha : n/2<a) (h : ℕ) : block n a h = 0 := by
  induction h generalizing a with
  | zero =>
    have nh : ¬ a≤n/2 := by omega
    simp [block, hit, nh]
  | succ h ih =>
    have hab : n/2<a+2^h := lt_of_lt_of_le ha (Nat.le_add_right _ _)
    rw [block, ih ha, ih hab, Nat.add_zero]

lemma lower_0 : block 45128 0 9 = 8 := by decide +kernel

lemma lower_512 : block 45128 512 9 = 8 := by decide +kernel

lemma lower_1024 : block 45128 1024 9 = 7 := by decide +kernel

lemma lower_1536 : block 45128 1536 9 = 4 := by decide +kernel

lemma lower_2048 : block 45128 2048 9 = 8 := by decide +kernel

lemma lower_2560 : block 45128 2560 9 = 9 := by decide +kernel

lemma lower_3072 : block 45128 3072 9 = 10 := by decide +kernel

lemma lower_3584 : block 45128 3584 9 = 7 := by decide +kernel

lemma lower_4096 : block 45128 4096 9 = 8 := by decide +kernel

lemma lower_4608 : block 45128 4608 9 = 5 := by decide +kernel

lemma lower_5120 : block 45128 5120 9 = 5 := by decide +kernel

lemma lower_5632 : block 45128 5632 9 = 2 := by decide +kernel

lemma lower_6144 : block 45128 6144 9 = 9 := by decide +kernel

lemma lower_6656 : block 45128 6656 9 = 4 := by decide +kernel

lemma lower_7168 : block 45128 7168 9 = 9 := by decide +kernel

lemma lower_7680 : block 45128 7680 9 = 7 := by decide +kernel

lemma lower_8192 : block 45128 8192 9 = 7 := by decide +kernel

lemma lower_8704 : block 45128 8704 9 = 6 := by decide +kernel

lemma lower_9216 : block 45128 9216 9 = 8 := by decide +kernel

lemma lower_9728 : block 45128 9728 9 = 7 := by decide +kernel

lemma lower_10240 : block 45128 10240 9 = 6 := by decide +kernel

lemma lower_10752 : block 45128 10752 9 = 11 := by decide +kernel

lemma lower_11264 : block 45128 11264 9 = 7 := by decide +kernel

lemma lower_11776 : block 45128 11776 9 = 7 := by decide +kernel

lemma lower_12288 : block 45128 12288 9 = 8 := by decide +kernel

lemma lower_12800 : block 45128 12800 9 = 5 := by decide +kernel

lemma lower_13312 : block 45128 13312 9 = 4 := by decide +kernel

lemma lower_13824 : block 45128 13824 9 = 2 := by decide +kernel

lemma lower_14336 : block 45128 14336 9 = 7 := by decide +kernel

lemma lower_14848 : block 45128 14848 9 = 6 := by decide +kernel

lemma lower_15360 : block 45128 15360 9 = 7 := by decide +kernel

lemma lower_15872 : block 45128 15872 9 = 10 := by decide +kernel

lemma lower_16384 : block 45128 16384 9 = 5 := by decide +kernel

lemma lower_16896 : block 45128 16896 9 = 9 := by decide +kernel

lemma lower_17408 : block 45128 17408 9 = 6 := by decide +kernel

lemma lower_17920 : block 45128 17920 9 = 8 := by decide +kernel

lemma lower_18432 : block 45128 18432 9 = 5 := by decide +kernel

lemma lower_18944 : block 45128 18944 9 = 5 := by decide +kernel

lemma lower_19456 : block 45128 19456 9 = 8 := by decide +kernel

lemma lower_19968 : block 45128 19968 9 = 8 := by decide +kernel

lemma lower_20480 : block 45128 20480 9 = 6 := by decide +kernel

lemma lower_20992 : block 45128 20992 9 = 7 := by decide +kernel

lemma lower_21504 : block 45128 21504 9 = 7 := by decide +kernel

lemma lower_22016 : block 45128 22016 9 = 1 := by decide +kernel

lemma lower_22528 : block 45128 22528 9 = 0 := by decide +kernel

lemma upper_0 : block 90256 0 9 = 17 := by decide +kernel

lemma upper_512 : block 90256 512 9 = 12 := by decide +kernel

lemma upper_1024 : block 90256 1024 9 = 6 := by decide +kernel

lemma upper_1536 : block 90256 1536 9 = 7 := by decide +kernel

lemma upper_2048 : block 90256 2048 9 = 6 := by decide +kernel

lemma upper_2560 : block 90256 2560 9 = 7 := by decide +kernel

lemma upper_3072 : block 90256 3072 9 = 4 := by decide +kernel

lemma upper_3584 : block 90256 3584 9 = 7 := by decide +kernel

lemma upper_4096 : block 90256 4096 9 = 5 := by decide +kernel

lemma upper_4608 : block 90256 4608 9 = 8 := by decide +kernel

lemma upper_5120 : block 90256 5120 9 = 7 := by decide +kernel

lemma upper_5632 : block 90256 5632 9 = 7 := by decide +kernel

lemma upper_6144 : block 90256 6144 9 = 7 := by decide +kernel

lemma upper_6656 : block 90256 6656 9 = 10 := by decide +kernel

lemma upper_7168 : block 90256 7168 9 = 7 := by decide +kernel

lemma upper_7680 : block 90256 7680 9 = 9 := by decide +kernel

lemma upper_8192 : block 90256 8192 9 = 6 := by decide +kernel

lemma upper_8704 : block 90256 8704 9 = 6 := by decide +kernel

lemma upper_9216 : block 90256 9216 9 = 11 := by decide +kernel

lemma upper_9728 : block 90256 9728 9 = 5 := by decide +kernel

lemma upper_10240 : block 90256 10240 9 = 9 := by decide +kernel

lemma upper_10752 : block 90256 10752 9 = 8 := by decide +kernel

lemma upper_11264 : block 90256 11264 9 = 8 := by decide +kernel

lemma upper_11776 : block 90256 11776 9 = 7 := by decide +kernel

lemma upper_12288 : block 90256 12288 9 = 5 := by decide +kernel

lemma upper_12800 : block 90256 12800 9 = 7 := by decide +kernel

lemma upper_13312 : block 90256 13312 9 = 7 := by decide +kernel

lemma upper_13824 : block 90256 13824 9 = 6 := by decide +kernel

lemma upper_14336 : block 90256 14336 9 = 10 := by decide +kernel

lemma upper_14848 : block 90256 14848 9 = 7 := by decide +kernel

lemma upper_15360 : block 90256 15360 9 = 10 := by decide +kernel

lemma upper_15872 : block 90256 15872 9 = 5 := by decide +kernel

lemma upper_16384 : block 90256 16384 9 = 8 := by decide +kernel

lemma upper_16896 : block 90256 16896 9 = 4 := by decide +kernel

lemma upper_17408 : block 90256 17408 9 = 4 := by decide +kernel

lemma upper_17920 : block 90256 17920 9 = 5 := by decide +kernel

lemma upper_18432 : block 90256 18432 9 = 6 := by decide +kernel

lemma upper_18944 : block 90256 18944 9 = 5 := by decide +kernel

lemma upper_19456 : block 90256 19456 9 = 2 := by decide +kernel

lemma upper_19968 : block 90256 19968 9 = 7 := by decide +kernel

lemma upper_20480 : block 90256 20480 9 = 6 := by decide +kernel

lemma upper_20992 : block 90256 20992 9 = 7 := by decide +kernel

lemma upper_21504 : block 90256 21504 9 = 8 := by decide +kernel

lemma upper_22016 : block 90256 22016 9 = 4 := by decide +kernel

lemma upper_22528 : block 90256 22528 9 = 6 := by decide +kernel

lemma upper_23040 : block 90256 23040 9 = 8 := by decide +kernel

lemma upper_23552 : block 90256 23552 9 = 10 := by decide +kernel

lemma upper_24064 : block 90256 24064 9 = 6 := by decide +kernel

lemma upper_24576 : block 90256 24576 9 = 5 := by decide +kernel

lemma upper_25088 : block 90256 25088 9 = 7 := by decide +kernel

lemma upper_25600 : block 90256 25600 9 = 4 := by decide +kernel

lemma upper_26112 : block 90256 26112 9 = 8 := by decide +kernel

lemma upper_26624 : block 90256 26624 9 = 11 := by decide +kernel

lemma upper_27136 : block 90256 27136 9 = 5 := by decide +kernel

lemma upper_27648 : block 90256 27648 9 = 6 := by decide +kernel

lemma upper_28160 : block 90256 28160 9 = 6 := by decide +kernel

lemma upper_28672 : block 90256 28672 9 = 4 := by decide +kernel

lemma upper_29184 : block 90256 29184 9 = 8 := by decide +kernel

lemma upper_29696 : block 90256 29696 9 = 5 := by decide +kernel

lemma upper_30208 : block 90256 30208 9 = 4 := by decide +kernel

lemma upper_30720 : block 90256 30720 9 = 7 := by decide +kernel

lemma upper_31232 : block 90256 31232 9 = 6 := by decide +kernel

lemma upper_31744 : block 90256 31744 9 = 7 := by decide +kernel

lemma upper_32256 : block 90256 32256 9 = 3 := by decide +kernel

lemma upper_32768 : block 90256 32768 9 = 11 := by decide +kernel

lemma upper_33280 : block 90256 33280 9 = 7 := by decide +kernel

lemma upper_33792 : block 90256 33792 9 = 7 := by decide +kernel

lemma upper_34304 : block 90256 34304 9 = 7 := by decide +kernel

lemma upper_34816 : block 90256 34816 9 = 6 := by decide +kernel

lemma upper_35328 : block 90256 35328 9 = 6 := by decide +kernel

lemma upper_35840 : block 90256 35840 9 = 6 := by decide +kernel

lemma upper_36352 : block 90256 36352 9 = 6 := by decide +kernel

lemma upper_36864 : block 90256 36864 9 = 5 := by decide +kernel

lemma upper_37376 : block 90256 37376 9 = 5 := by decide +kernel

lemma upper_37888 : block 90256 37888 9 = 5 := by decide +kernel

lemma upper_38400 : block 90256 38400 9 = 7 := by decide +kernel

lemma upper_38912 : block 90256 38912 9 = 4 := by decide +kernel

lemma upper_39424 : block 90256 39424 9 = 3 := by decide +kernel

lemma upper_39936 : block 90256 39936 9 = 5 := by decide +kernel

lemma upper_40448 : block 90256 40448 9 = 8 := by decide +kernel

lemma upper_40960 : block 90256 40960 9 = 5 := by decide +kernel

lemma upper_41472 : block 90256 41472 9 = 9 := by decide +kernel

lemma upper_41984 : block 90256 41984 9 = 6 := by decide +kernel

lemma upper_42496 : block 90256 42496 9 = 5 := by decide +kernel

lemma upper_43008 : block 90256 43008 9 = 8 := by decide +kernel

lemma upper_43520 : block 90256 43520 9 = 4 := by decide +kernel

lemma upper_44032 : block 90256 44032 9 = 4 := by decide +kernel

lemma upper_44544 : block 90256 44544 9 = 12 := by decide +kernel

lemma upper_45056 : block 90256 45056 9 = 2 := by decide +kernel

/-- The exact number of unordered odd-prime representations of 45128. -/
theorem lower_count : G 45128 = 293 := by
  rw [count_eq_block (h:=15) (by decide) (by decide) (by decide)]
  exact (join_blocks
    (join_blocks
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks lower_0 lower_512)
            (join_blocks lower_1024 lower_1536))
          (join_blocks
            (join_blocks lower_2048 lower_2560)
            (join_blocks lower_3072 lower_3584)))
        (join_blocks
          (join_blocks
            (join_blocks lower_4096 lower_4608)
            (join_blocks lower_5120 lower_5632))
          (join_blocks
            (join_blocks lower_6144 lower_6656)
            (join_blocks lower_7168 lower_7680))))
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks lower_8192 lower_8704)
            (join_blocks lower_9216 lower_9728))
          (join_blocks
            (join_blocks lower_10240 lower_10752)
            (join_blocks lower_11264 lower_11776)))
        (join_blocks
          (join_blocks
            (join_blocks lower_12288 lower_12800)
            (join_blocks lower_13312 lower_13824))
          (join_blocks
            (join_blocks lower_14336 lower_14848)
            (join_blocks lower_15360 lower_15872)))))
    (join_blocks
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks lower_16384 lower_16896)
            (join_blocks lower_17408 lower_17920))
          (join_blocks
            (join_blocks lower_18432 lower_18944)
            (join_blocks lower_19456 lower_19968)))
        (join_blocks
          (join_blocks
            (join_blocks lower_20480 lower_20992)
            (join_blocks lower_21504 lower_22016))
          (join_blocks
            (join_blocks
              lower_22528
              (block_past (n:=45128) (a:=23040) (by decide) 9))
            (block_past (n:=45128) (a:=23552) (by decide) 10))))
      (block_past (n:=45128) (a:=24576) (by decide) 13)))

/-- The exact number of unordered odd-prime representations of 90256. -/
theorem upper_count : G 90256 = 588 := by
  rw [count_eq_block (h:=16) (by decide) (by decide) (by decide)]
  exact (join_blocks
    (join_blocks
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_0 upper_512)
              (join_blocks upper_1024 upper_1536))
            (join_blocks
              (join_blocks upper_2048 upper_2560)
              (join_blocks upper_3072 upper_3584)))
          (join_blocks
            (join_blocks
              (join_blocks upper_4096 upper_4608)
              (join_blocks upper_5120 upper_5632))
            (join_blocks
              (join_blocks upper_6144 upper_6656)
              (join_blocks upper_7168 upper_7680))))
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_8192 upper_8704)
              (join_blocks upper_9216 upper_9728))
            (join_blocks
              (join_blocks upper_10240 upper_10752)
              (join_blocks upper_11264 upper_11776)))
          (join_blocks
            (join_blocks
              (join_blocks upper_12288 upper_12800)
              (join_blocks upper_13312 upper_13824))
            (join_blocks
              (join_blocks upper_14336 upper_14848)
              (join_blocks upper_15360 upper_15872)))))
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_16384 upper_16896)
              (join_blocks upper_17408 upper_17920))
            (join_blocks
              (join_blocks upper_18432 upper_18944)
              (join_blocks upper_19456 upper_19968)))
          (join_blocks
            (join_blocks
              (join_blocks upper_20480 upper_20992)
              (join_blocks upper_21504 upper_22016))
            (join_blocks
              (join_blocks upper_22528 upper_23040)
              (join_blocks upper_23552 upper_24064))))
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_24576 upper_25088)
              (join_blocks upper_25600 upper_26112))
            (join_blocks
              (join_blocks upper_26624 upper_27136)
              (join_blocks upper_27648 upper_28160)))
          (join_blocks
            (join_blocks
              (join_blocks upper_28672 upper_29184)
              (join_blocks upper_29696 upper_30208))
            (join_blocks
              (join_blocks upper_30720 upper_31232)
              (join_blocks upper_31744 upper_32256))))))
    (join_blocks
      (join_blocks
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_32768 upper_33280)
              (join_blocks upper_33792 upper_34304))
            (join_blocks
              (join_blocks upper_34816 upper_35328)
              (join_blocks upper_35840 upper_36352)))
          (join_blocks
            (join_blocks
              (join_blocks upper_36864 upper_37376)
              (join_blocks upper_37888 upper_38400))
            (join_blocks
              (join_blocks upper_38912 upper_39424)
              (join_blocks upper_39936 upper_40448))))
        (join_blocks
          (join_blocks
            (join_blocks
              (join_blocks upper_40960 upper_41472)
              (join_blocks upper_41984 upper_42496))
            (join_blocks
              (join_blocks upper_43008 upper_43520)
              (join_blocks upper_44032 upper_44544)))
          (join_blocks
            (join_blocks
              (join_blocks
                upper_45056
                (block_past (n:=90256) (a:=45568) (by decide) 9))
              (block_past (n:=90256) (a:=46080) (by decide) 10))
            (block_past (n:=90256) (a:=47104) (by decide) 11))))
      (block_past (n:=90256) (a:=49152) (by decide) 14)))

end Goldbach22564

open OMA.S_oeis_a335226 Goldbach22564 in
theorem OMA.solution : OMA.R_oeis_a335226_R1.H1 := by
  unfold OMA.R_oeis_a335226_R1.H1
  rw [Set.mem_ofPred_eq]
  constructor
  · decide
  · rw [show 2*(22564:ℕ)=45128 by decide, show 4*(22564:ℕ)=90256 by decide,
      lower_count, upper_count]
    decide


